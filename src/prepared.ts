// Prepared decision-tree policy routers built on patrun@11.0.0 mirroring
// spec/SenecaAccess/Prepared.lean and FastPath.lean (`Policy.checkPrepared`).
//
// Theorem citations (OPTIMISATION_MANIFEST.preparedRouter):
//   - Policy.allows_iff_collect
//   - Policy.allowsEntity_iff_collect
//   - Policy.checkPrepared_eq_decide
//   - StoredPolicy.allows_iff_collect_of_build
//   - StoredPolicy.allowsEntity_iff_collect_of_build

import { createRequire } from "node:module";
import {
  allowsEntity,
  allowsMessage,
  answerable,
  gather,
  gatherMessage,
  leftOut,
  type EntityOperation,
} from "./entity.ts";
import {
  allows,
  buildStoredPolicy,
  clauses,
  definePolicy,
  fillStoredPattern,
  policyPatterns,
  storedPolicyHasOpen,
  type Clause,
  type Policy,
  type StoredPattern,
  type StoredPolicy,
} from "./policy.ts";
import {
  STAR,
  matches,
  permits,
  valuesEqual,
  type AccessValue,
  type KeyValuePair,
  type Pattern,
  type Permission,
  type Query,
} from "./value.ts";

/** Structural interface matching patrun@11.0.0's router API. */
export interface PatrunRouterLike<Data> {
  add(pattern: Record<string, AccessValue>, data: Data): this;
  get(pattern: Record<string, AccessValue>): Data | null;
  find(query: Record<string, unknown>): Data | null;
  collect(query: Record<string, unknown>): Data[];
}

type PatrunMakerLike = <Data>(options?: { readonly order?: readonly string[] } | null) => PatrunRouterLike<Data>;

const require = createRequire(import.meta.url);
let nativePatrunMaker: PatrunMakerLike | undefined;
try {
  const mod = require("patrun") as {
    Patrun?: PatrunMakerLike;
    default?: PatrunMakerLike | { Patrun?: PatrunMakerLike };
  };
  if (typeof mod.Patrun === "function") {
    nativePatrunMaker = mod.Patrun;
  } else if (typeof mod.default === "function") {
    nativePatrunMaker = mod.default;
  } else if (mod.default && typeof mod.default.Patrun === "function") {
    nativePatrunMaker = mod.default.Patrun;
  } else if (typeof mod === "function") {
    nativePatrunMaker = mod as unknown as PatrunMakerLike;
  }
} catch {
  nativePatrunMaker = undefined;
}

/** True when real `patrun@11` from node_modules is active (enforced in CI). */
export function isUsingNativePatrun(): boolean {
  return nativePatrunMaker !== undefined;
}

function patternToObject(pattern: Pattern): Record<string, AccessValue> {
  const obj: Record<string, AccessValue> = Object.create(null);
  for (const [k, v] of pattern) {
    obj[k] = v;
  }
  return obj;
}

function queryToObject(query: Query): Record<string, AccessValue> {
  const obj: Record<string, AccessValue> = Object.create(null);
  for (const [k, v] of query) {
    obj[k] = v;
  }
  return obj;
}

/**
 * Exact offline fallback implementing patrun@11's typed-value + `*` decision
 * tree semantics when `node_modules/patrun` is not installed in an offline VM.
 */
class FallbackRouter<Data> implements PatrunRouterLike<Data> {
  private readonly entries: Array<{
    readonly canonicalKey: string;
    readonly pairs: readonly KeyValuePair[];
    data: Data;
  }> = [];
  private readonly byKey = new Map<string, number>();

  private canonicalize(pattern: Record<string, AccessValue>): {
    canonicalKey: string;
    pairs: KeyValuePair[];
  } {
    const keys = Object.keys(pattern).sort();
    const pairs: KeyValuePair[] = keys.map((k) => [k, pattern[k]!]);
    const canonicalKey = JSON.stringify(
      pairs.map(([k, v]) => [
        k,
        typeof v,
        typeof v === "number" ? (Object.is(v, -0) ? "0" : String(v)) : v,
      ]),
    );
    return { canonicalKey, pairs };
  }

  add(pattern: Record<string, AccessValue>, data: Data): this {
    const { canonicalKey, pairs } = this.canonicalize(pattern);
    const existingIdx = this.byKey.get(canonicalKey);
    if (existingIdx !== undefined) {
      this.entries[existingIdx]!.data = data;
    } else {
      this.byKey.set(canonicalKey, this.entries.length);
      this.entries.push({ canonicalKey, pairs, data });
    }
    return this;
  }

  get(pattern: Record<string, AccessValue>): Data | null {
    const { canonicalKey } = this.canonicalize(pattern);
    const idx = this.byKey.get(canonicalKey);
    return idx === undefined ? null : this.entries[idx]!.data;
  }

  find(query: Record<string, unknown>): Data | null {
    const matches = this.collect(query);
    return matches.length > 0 ? matches[0]! : null;
  }

  collect(query: Record<string, unknown>): Data[] {
    const q = new Map<string, AccessValue>();
    for (const k of Object.keys(query)) {
      const v = query[k];
      if (
        typeof v === "string" ||
        typeof v === "boolean" ||
        (typeof v === "number" && Number.isFinite(v))
      ) {
        q.set(k, v);
      }
    }
    const out: Data[] = [];
    for (const entry of this.entries) {
      if (matches(entry.pairs, q)) {
        out.push(entry.data);
      }
    }
    return out;
  }
}

/** Create a patrun@11 router (or exact fallback when offline). */
export function createRouter<Data>(
  order?: readonly string[],
): PatrunRouterLike<Data> {
  if (nativePatrunMaker !== undefined) {
    return order !== undefined && order.length > 0
      ? nativePatrunMaker<Data>({ order })
      : nativePatrunMaker<Data>();
  }
  return new FallbackRouter<Data>();
}

// --- Pattern & policy key helpers (`Prepared.lean`) ---

/** `withoutKeys`: strip pairs whose key is in `keys` (`Prepared.withoutKeys`). */
export function withoutKeys(
  keys: readonly string[],
  pattern: Pattern,
): Pattern {
  const drop = new Set(keys);
  return pattern.filter(([k]) => !drop.has(k));
}

/** `Policy.keys`: deduplicated list of all keys appearing in `policy`. */
export function policyKeys(policy: Policy): string[] {
  const out: string[] = [];
  const seen = new Set<string>();
  for (const pat of policyPatterns(policy)) {
    for (const [k] of pat) {
      if (!seen.has(k)) {
        seen.add(k);
        out.push(k);
      }
    }
  }
  return out;
}

/** `Policy.leftOutKeys`: keys of `policy` that `query` left out (`Prepared.Policy.leftOutKeys`). */
export function leftOutKeys(policy: Policy, query: Query): string[] {
  return policyKeys(policy).filter((k) => leftOut(query, k));
}

/**
 * `indexRouter`: build a router storing every mark given for each pattern
 * (`Prepared.indexRouter`, `Prepared.mem_collect_indexRouter`).
 */
export function indexRouter<Data>(
  pairs: readonly (readonly [pattern: Pattern, mark: Data])[],
  order?: readonly string[],
): PatrunRouterLike<Data[]> {
  const router = createRouter<Data[]>(order);
  for (const [pattern, mark] of pairs) {
    const obj = patternToObject(pattern);
    const existing = router.get(obj);
    router.add(obj, existing === null ? [mark] : [mark, ...existing]);
  }
  return router;
}

/** `grantedAt`: flatten policy clauses into `[grantedPattern, clauseIndex]` pairs. */
export function grantedAt(clauseList: readonly Clause[]): Array<readonly [Pattern, number]> {
  const out: Array<readonly [Pattern, number]> = [];
  for (let i = 0; i < clauseList.length; i += 1) {
    const [granted] = clauseList[i]!;
    for (const pat of granted) {
      out.push([pat, i]);
    }
  }
  return out;
}

// --- Prepared Policy (`Prepared.lean` & `FastPath.Policy.checkPrepared`) ---

export interface PreparedPolicy {
  readonly policy: Policy;
  readonly definable: boolean;
  readonly clauses: readonly Clause[];
  readonly grantRouter: PatrunRouterLike<number[]> | undefined;
  readonly keys: readonly string[];
  readonly order?: readonly string[];
  /** Per-clause exclusion routers cached by `leftOutKeys` signature. */
  readonly exclusionCache: Map<string, PatrunRouterLike<true>>;
}

/**
 * Compile a `Policy` into a prepared `patrun@11` grant router.
 * Enforces `Policy.Definable` (`Prepared.lean`): undefinable policies fall back
 * to the plain check rather than risking router divergence.
 */
export function preparePolicy(
  policy: Policy,
  order?: readonly string[],
): PreparedPolicy {
  const definable = definePolicy(policy).ok;
  const clauseList = clauses(policy);
  const router = definable ? indexRouter(grantedAt(clauseList), order) : undefined;
  return {
    policy,
    definable,
    clauses: clauseList,
    grantRouter: router,
    keys: policyKeys(policy),
    ...(order !== undefined ? { order } : {}),
    exclusionCache: new Map(),
  };
}

function exclusionRouterFor(
  prepared: PreparedPolicy,
  clauseIdx: number,
  excluded: Permission,
  droppedKeys: readonly string[],
): PatrunRouterLike<true> {
  const cacheKey = `${clauseIdx}|${droppedKeys.join("\0")}`;
  const cached = prepared.exclusionCache.get(cacheKey);
  if (cached !== undefined) return cached;
  const router = createRouter<true>(prepared.order);
  for (const pat of excluded) {
    router.add(patternToObject(withoutKeys(droppedKeys, pat)), true);
  }
  prepared.exclusionCache.set(cacheKey, router);
  return router;
}

/**
 * `Policy.allows_iff_collect`: check a gathered query against a prepared policy.
 * Falls back to plain `allows` when `!prepared.definable`.
 */
export function checkPreparedQuery(
  prepared: PreparedPolicy,
  query: Query,
): boolean {
  if (!prepared.definable || prepared.grantRouter === undefined) {
    return allows(prepared.policy, query);
  }
  const obj = queryToObject(query);
  const groups = prepared.grantRouter.collect(obj);
  for (const places of groups) {
    for (const place of places) {
      const clause = prepared.clauses[place];
      if (clause === undefined) continue;
      if (clause[1].length === 0) return true;
      const exclRouter = exclusionRouterFor(prepared, place, clause[1], []);
      if (exclRouter.find(obj) === null) {
        return true;
      }
    }
  }
  return false;
}

/**
 * `Policy.checkPrepared` (`FastPath.lean`): entity check via prepared `patrun@11`
 * grant router + cached fail-closed exclusion routers (`Policy.checkPrepared_eq_decide`).
 */
export function checkPreparedEntity(
  prepared: PreparedPolicy,
  message: Query,
  actor: Query,
  entity: Query,
): boolean {
  if (!prepared.definable || prepared.grantRouter === undefined) {
    return allowsEntity(prepared.policy, message, actor, entity);
  }
  const q = gather(message, actor, entity);
  const obj = queryToObject(q);
  const groups = prepared.grantRouter.collect(obj);
  let dropped: string[] | undefined;
  for (const places of groups) {
    for (const place of places) {
      const clause = prepared.clauses[place];
      if (clause === undefined) continue;
      if (clause[1].length === 0) return true;
      if (dropped === undefined) {
        dropped = prepared.keys.filter((k) => leftOut(q, k));
      }
      const exclRouter = exclusionRouterFor(prepared, place, clause[1], dropped);
      if (exclRouter.find(obj) === null) {
        return true;
      }
    }
  }
  return false;
}

/** `Policy.allows_iff_collect` for non-entity messages. */
export function checkPreparedMessage(
  prepared: PreparedPolicy,
  message: Query,
  actor: Query,
): boolean {
  if (!prepared.definable || prepared.grantRouter === undefined) {
    return allowsMessage(prepared.policy, message, actor);
  }
  return checkPreparedQuery(prepared, gatherMessage(message, actor));
}

/** Prepared operation check mirroring `Policy.AllowsOperation`. */
export function checkPreparedOperation(
  prepared: PreparedPolicy,
  message: Query,
  actor: Query,
  operation: EntityOperation,
): boolean {
  switch (operation.kind) {
    case "load":
    case "remove":
      return checkPreparedEntity(prepared, message, actor, operation.stored);
    case "create":
      return checkPreparedEntity(prepared, message, actor, operation.written);
    case "update":
      return (
        checkPreparedEntity(prepared, message, actor, operation.stored) &&
        checkPreparedEntity(prepared, message, actor, operation.written)
      );
  }
}

// --- Prepared StoredPolicy (`Prepared.lean`: prepared ONCE for every user) ---

export type StoredGrantMark = readonly [place: number, openKeys: readonly string[]];

export interface PreparedStoredPolicy {
  readonly stored: StoredPolicy;
  readonly hasOpen: boolean;
  readonly definableTemplate: boolean;
  readonly grantRouter: PatrunRouterLike<StoredGrantMark[]> | undefined;
}

function splitStoredPattern(pattern: StoredPattern): {
  closed: Pattern;
  openKeys: string[];
} {
  const closed: KeyValuePair[] = [];
  const openKeys: string[] = [];
  for (const [k, v] of pattern) {
    if (v.kind === "open") {
      openKeys.push(k);
    } else {
      closed.push([k, v.value]);
    }
  }
  return { closed, openKeys };
}

/**
 * `StoredPolicy.grantRouter`: prepare a `StoredPolicy` ONCE for every user
 * (`StoredPolicy.allowsEntity_iff_collect_of_build`).
 */
export function prepareStoredPolicy(
  stored: StoredPolicy,
  order?: readonly string[],
): PreparedStoredPolicy {
  const hasOpen = storedPolicyHasOpen(stored);
  // Definability of the template is independent of userId (as long as userId !== '*').
  const definableTemplate = buildStoredPolicy(stored, "u").ok;
  if (!definableTemplate) {
    return { stored, hasOpen, definableTemplate: false, grantRouter: undefined };
  }
  const pairs: Array<readonly [Pattern, StoredGrantMark]> = [];
  for (let i = 0; i < stored.length; i += 1) {
    const [granted] = stored[i]!;
    for (const pat of granted) {
      const { closed, openKeys } = splitStoredPattern(pat);
      pairs.push([closed, [i, openKeys]]);
    }
  }
  return {
    stored,
    hasOpen,
    definableTemplate: true,
    grantRouter: indexRouter(pairs, order),
  };
}

/**
 * Check an entity against a user-independent `PreparedStoredPolicy` for `userId`
 * (`StoredPolicy.allowsEntity_iff_collect_of_build`).
 */
export function checkPreparedStoredEntity(
  prepared: PreparedStoredPolicy,
  userId: AccessValue,
  message: Query,
  actor: Query,
  entity: Query,
): boolean {
  if (!prepared.definableTemplate || prepared.grantRouter === undefined) {
    return false;
  }
  if (prepared.hasOpen && userId === STAR) {
    return false;
  }
  const q = gather(message, actor, entity);
  const groups = prepared.grantRouter.collect(queryToObject(q));
  for (const marks of groups) {
    for (const [place, openKeys] of marks) {
      const openOk = openKeys.every((k) => {
        const val = q.get(k);
        return val !== undefined && valuesEqual(val, userId);
      });
      if (!openOk) continue;
      const clause = prepared.stored[place];
      if (clause === undefined) continue;
      const filledExcl = clause[1].map((p) => answerable(q, fillStoredPattern(p, userId)));
      if (!permits(filledExcl, q)) {
        return true;
      }
    }
  }
  return false;
}

/** Check a message against a user-independent `PreparedStoredPolicy` for `userId`. */
export function checkPreparedStoredMessage(
  prepared: PreparedStoredPolicy,
  userId: AccessValue,
  message: Query,
  actor: Query,
): boolean {
  if (!prepared.definableTemplate || prepared.grantRouter === undefined) {
    return false;
  }
  if (prepared.hasOpen && userId === STAR) {
    return false;
  }
  const q = gatherMessage(message, actor);
  const groups = prepared.grantRouter.collect(queryToObject(q));
  for (const marks of groups) {
    for (const [place, openKeys] of marks) {
      const openOk = openKeys.every((k) => {
        const val = q.get(k);
        return val !== undefined && valuesEqual(val, userId);
      });
      if (!openOk) continue;
      const clause = prepared.stored[place];
      if (clause === undefined) continue;
      const filledExcl = clause[1].map((p) => fillStoredPattern(p, userId));
      if (!permits(filledExcl, q)) {
        return true;
      }
    }
  }
  return false;
}
