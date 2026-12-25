// K-way ordered merge (`mergeTwo`, `mergeMany`), ID deduplication (`dedupById`),
// early-stopping `takePassing`, multi-branch keyed paging (`limitedPlan`,
// `readPlanPage`, `planPages`, `pageLoop`), and switchable end-to-end master
// pipelines (`fastVisibleBounded`, `fastLimitedBounded`, `fastKeyedLimitedBounded`)
// mirroring spec/SenecaAccess/PagedPlan.lean and spec/SenecaAccess/FastPath.lean.
//
// Theorem citations (OPTIMISATION_MANIFEST.kwayPagedPlan):
//   - mergeTwo_filter, mergeMany_filter, mergeMany_readPlan, strictRank_mergeMany_readPlan
//   - dedupById_of_uniqueIds, dedupById_mergeMany_readPlan
//   - takePassing_eq_limited, limitedPlan_eq_limited
//   - filter_readPlanPage, planPages_eq_pages, pageLoop_eq_limited
//   - Directory.fastVisibleBounded_eq_visibleBounded,
//     Directory.fastLimitedBounded_eq_limited,
//     Directory.fastKeyedLimitedBounded_eq_limited

import {
  entityPlaces,
  placesOf,
  visibleBounded,
  type Identification,
  type Limits,
} from "./bounds.ts";
import {
  conditionParts,
  countConditionParts,
  holdsCondition,
  isConditionWellNamed,
  storeRead,
  type Condition,
  type ConditionStore as Store,
} from "./condition.ts";
import { completed, isPlacedChosen, type EntityKind } from "./context.ts";
import { holdsDeclaration, type Declaration } from "./declared.ts";
import { prepareEntityRequest } from "./fast-check.ts";
import { FORBIDDEN_ACTOR_ID } from "./gen/index.ts";
import { UncapturedSnapshotActorError, policiesEqual } from "./kept.ts";
import { isFieldName, markField } from "./key.ts";
import {
  keyedReadGives,
  keysCarries,
  keysPlan,
  type KeyedRead,
  type StoreKeys,
} from "./keyed.ts";
import { isKnownOf, type Known } from "./known.ts";
import { listingLimited } from "./limited.ts";
import { isKindsWellNamed, noStarId, statesNoField } from "./pinned.ts";
import type { Policy } from "./policy.ts";
import { conditionWithQuery } from "./pushdown.ts";
import {
  covers,
  reachActors,
  scopeEq,
  type Actor,
  type Directory,
  type Kinds,
  type Scope,
} from "./reach.ts";
import {
  helperAddAll,
  helperCarries,
  isMirrorSynced,
  isMirrorWellNamed,
  mirroredConditionBounded,
  valueTag,
  type Helper,
  type Mirror,
} from "./special-fields.ts";
import type { AccessValue, Query } from "./value.ts";

/** Strict global rank function (`PagedPlan.lean`: `rank : Query → Nat`). */
export type RankFn = (entity: Query) => number;

function clampNat(n: number): number {
  if (!Number.isFinite(n) || n <= 0) return 0;
  return Math.floor(n);
}

// --- Generic iterative K-way merge & dedup for both `Query` and raw Seneca objects ---

/** Check whether `items` is non-decreasing under `compare` (`O(n)`). */
export function isSortedBy<T>(
  items: readonly T[],
  compare: (a: T, b: T) => number,
): boolean {
  for (let i = 0; i < items.length - 1; i++) {
    if (compare(items[i]!, items[i + 1]!) > 0) return false;
  }
  return true;
}

/**
 * Iterative two-pointer ordered merge with left tie-breaking (when `compare(a, b) === 0`,
 * emits `a` and advances both pointers — exact lift of `PagedPlan.mergeTwo`).
 */
export function mergeTwoBy<T>(
  compare: (a: T, b: T) => number,
  as: readonly T[],
  bs: readonly T[],
): T[] {
  const out: T[] = [];
  let i = 0;
  let j = 0;
  while (i < as.length && j < bs.length) {
    const a = as[i]!;
    const b = bs[j]!;
    const cmp = compare(a, b);
    if (cmp < 0) {
      out.push(a);
      i++;
    } else if (cmp > 0) {
      out.push(b);
      j++;
    } else {
      out.push(a);
      i++;
      j++;
    }
  }
  while (i < as.length) {
    out.push(as[i]!);
    i++;
  }
  while (j < bs.length) {
    out.push(bs[j]!);
    j++;
  }
  return out;
}

/**
 * Right-fold K-way ordered merge (`PagedPlan.mergeMany`: `streams.foldr mergeTwo []`).
 */
export function mergeManyBy<T>(
  compare: (a: T, b: T) => number,
  streams: readonly (readonly T[])[],
): T[] {
  if (streams.length === 0) return [];
  let acc: T[] = [...streams[streams.length - 1]!];
  for (let i = streams.length - 2; i >= 0; i--) {
    acc = mergeTwoBy(compare, streams[i]!, acc);
  }
  return acc;
}

/**
 * Stable non-dropping two-way merge for runtime store streams where distinct entities
 * may share a sort key (`compare(a, b) === 0`). Pair with `dedupRawById` so true
 * duplicates across overlapping keyed branches are removed without ever dropping
 * distinct entities that tie on sort key.
 */
export function mergeTwoOrdered<T>(
  compare: (a: T, b: T) => number,
  as: readonly T[],
  bs: readonly T[],
): T[] {
  const out: T[] = [];
  let i = 0;
  let j = 0;
  while (i < as.length && j < bs.length) {
    const a = as[i]!;
    const b = bs[j]!;
    if (compare(a, b) <= 0) {
      out.push(a);
      i++;
    } else {
      out.push(b);
      j++;
    }
  }
  while (i < as.length) {
    out.push(as[i]!);
    i++;
  }
  while (j < bs.length) {
    out.push(bs[j]!);
    j++;
  }
  return out;
}

/** Stable non-dropping K-way ordered merge (paired with `dedupRawById`). */
export function mergeManyOrdered<T>(
  compare: (a: T, b: T) => number,
  streams: readonly (readonly T[])[],
): T[] {
  if (streams.length === 0) return [];
  let acc: T[] = [...streams[streams.length - 1]!];
  for (let i = streams.length - 2; i >= 0; i--) {
    acc = mergeTwoOrdered(compare, streams[i]!, acc);
  }
  return acc;
}

/**
 * Iterative type-tagged ID deduplication (`PagedPlan.dedupById`):
 * preserves first occurrence of each scalar `id` (keyed by `valueTag(id)` so `"1"` and `1`
 * never collide), and always keeps items with `undefined` ID.
 */
export function dedupRawById<T>(
  items: readonly T[],
  getId: (item: T) => AccessValue | undefined,
  initialSeen?: readonly AccessValue[],
): T[] {
  const seen = new Set<string>();
  if (initialSeen !== undefined) {
    for (const id of initialSeen) {
      seen.add(valueTag(id));
    }
  }
  const out: T[] = [];
  for (const item of items) {
    const id = getId(item);
    if (id === undefined) {
      out.push(item);
      continue;
    }
    const tag = valueTag(id);
    if (!seen.has(tag)) {
      seen.add(tag);
      out.push(item);
    }
  }
  return out;
}

// --- Spec-level `Query` K-way merge, dedup, and paging (`PagedPlan.lean`) ---

/** `StrictRank` (`PagedPlan.lean`): strictly increasing `rank` across `entities`. */
export function hasStrictRank(rank: RankFn, entities: readonly Query[]): boolean {
  for (let i = 0; i < entities.length - 1; i++) {
    if (!(rank(entities[i]!) < rank(entities[i + 1]!))) return false;
  }
  return true;
}

/** `mergeTwo` (`PagedPlan.lean`, `mergeTwo_filter`): merge two rank-ordered `Query` streams. */
export function mergeTwo(
  rank: RankFn,
  as: readonly Query[],
  bs: readonly Query[],
): Query[] {
  return mergeTwoBy((a, b) => rank(a) - rank(b), as, bs);
}

/** `mergeMany` (`PagedPlan.lean`, `mergeMany_readPlan`): K-way merge of rank-ordered `Query` streams. */
export function mergeMany(
  rank: RankFn,
  streams: readonly (readonly Query[])[],
): Query[] {
  return mergeManyBy((a, b) => rank(a) - rank(b), streams);
}

/** `entityId` (`PagedPlan.lean`): extract `@id` from `entity`. */
export function entityId(entity: Query): AccessValue | undefined {
  return entity.get(markField("id"));
}

/** `UniqueIds` (`PagedPlan.lean`): every entity carries a distinct scalar `@id`. */
export function hasUniqueIds(entities: readonly Query[]): boolean {
  const seen = new Set<string>();
  for (const e of entities) {
    const id = entityId(e);
    if (id === undefined) return false;
    const tag = valueTag(id);
    if (seen.has(tag)) return false;
    seen.add(tag);
  }
  return true;
}

/** `dedupById` (`PagedPlan.lean`, `dedupById_mergeMany_readPlan`). */
export function dedupById(
  entities: readonly Query[],
  seen?: readonly AccessValue[],
): Query[] {
  return dedupRawById(entities, entityId, seen);
}

/**
 * `takePassing` (`PagedPlan.lean`, `takePassing_eq_limited`):
 * iterative early-stopping filter+take — stops immediately once `limit` passing
 * items are collected (never calls `check` on remaining items; `limit = 0` calls `check` 0 times).
 */
export function takePassing<T>(
  check: (entity: T) => boolean,
  limit: number,
  entities: readonly T[],
): T[] {
  const cap = clampNat(limit);
  if (cap === 0) return [];
  const out: T[] = [];
  for (const e of entities) {
    if (check(e)) {
      out.push(e);
      if (out.length === cap) break;
    }
  }
  return out;
}

/**
 * `limitedPlan` (`PagedPlan.lean`, `limitedPlan_eq_limited`):
 * execute `reads`, K-way merge by `rank`, and early-stop after `limit` authorized entities.
 */
export function limitedPlan(
  rank: RankFn,
  keys: StoreKeys,
  store: Store,
  entities: readonly Query[],
  reads: readonly KeyedRead[],
  check: (entity: Query) => boolean,
  limit: number,
): Query[] {
  const branches = reads.map((r) =>
    entities.filter((e) => keyedReadGives(keys, store, r, e)),
  );
  return takePassing(check, limit, mergeMany(rank, branches));
}

/**
 * `readPlanPage` (`PagedPlan.lean`, `filter_readPlanPage`):
 * execute `reads` over global store window `[start, stop)` and K-way merge by `rank`.
 */
export function readPlanPage(
  rank: RankFn,
  keys: StoreKeys,
  store: Store,
  entities: readonly Query[],
  reads: readonly KeyedRead[],
  start: number,
  stop: number,
): Query[] {
  const s = clampNat(start);
  const t = clampNat(stop);
  if (t <= s) return [];
  const window = entities.slice(s, t);
  const branches = reads.map((r) =>
    window.filter((e) => keyedReadGives(keys, store, r, e)),
  );
  return mergeMany(rank, branches);
}

/** `planPages` (`PagedPlan.lean`, `planPages_eq_pages`): sequential checked K-way pages. */
export function planPages(
  rank: RankFn,
  keys: StoreKeys,
  store: Store,
  entities: readonly Query[],
  reads: readonly KeyedRead[],
  check: (entity: Query) => boolean,
  start: number,
  stops: readonly number[],
): Query[][] {
  const out: Query[][] = [];
  let cur = clampNat(start);
  for (const stop of stops) {
    const next = clampNat(stop);
    out.push(readPlanPage(rank, keys, store, entities, reads, cur, next).filter(check));
    cur = next;
  }
  return out;
}

/**
 * `pageLoop` (`PagedPlan.lean`, `pageLoop_eq_limited`):
 * adaptive multi-branch paging loop that stops reading further pages as soon as
 * `acc.length >= limit`, returning `acc.slice(0, limit)`.
 */
export function pageLoop(
  rank: RankFn,
  keys: StoreKeys,
  store: Store,
  entities: readonly Query[],
  reads: readonly KeyedRead[],
  check: (entity: Query) => boolean,
  limit: number,
  stops: readonly number[],
  start = 0,
  initialAcc: readonly Query[] = [],
): Query[] {
  const cap = clampNat(limit);
  const acc: Query[] = [...initialAcc];
  let cur = clampNat(start);
  for (const stop of stops) {
    if (acc.length >= cap) break;
    const next = clampNat(stop);
    const page = readPlanPage(rank, keys, store, entities, reads, cur, next);
    for (const e of page) {
      if (check(e)) {
        acc.push(e);
      }
    }
    cur = next;
  }
  return acc.slice(0, cap);
}

// --- End-to-end switchable master pipelines (`FastPath.lean`, `OptimisationExamples §10`) ---

function optScopeEq(a: Scope | undefined, b: Scope | undefined): boolean {
  if (a === undefined && b === undefined) return true;
  if (a === undefined || b === undefined) return false;
  return scopeEq(a, b);
}

function isKeptFreshForPipeline(params: {
  readonly dir: Directory;
  readonly keptDir?: Directory;
  readonly owned: (target: Actor) => Policy;
  readonly keptOwned?: (target: Actor) => Policy;
  readonly kinds: Kinds;
  readonly who: Identification;
  readonly context: Scope;
  readonly entityKind: EntityKind;
  readonly entities: readonly Query[];
}): boolean {
  const { dir, keptDir, owned, keptOwned, kinds, who, context, entityKind, entities } = params;
  const activeDir = keptDir ?? dir;
  const activeOwned = keptOwned ?? owned;
  if (activeDir === dir && activeOwned === owned) {
    return true;
  }
  if (activeDir !== dir) {
    try {
      if (!covers(dir, who.user, activeDir.memberships)) return false;
      // Check `sameScope` transitively on all relevant actors (user reach, context places,
      // credential scopes, entity places, carried actors, and their transitive scope ancestors).
      const queue: Actor[] = [
        ...reachActors(dir, who.user),
        ...reachActors(activeDir, who.user),
        ...placesOf(kinds, completed(dir, context)),
        ...placesOf(kinds, completed(activeDir, context)),
        who.user,
      ];
      if (who.staff !== undefined) queue.push(who.staff);
      if (who.credential !== undefined) {
        for (const [sc] of who.credential) {
          for (const [k, id] of sc) {
            queue.push({ kind: k, id });
          }
        }
      }
      for (const [k, id] of context) {
        queue.push({ kind: k, id });
      }
      const carries = entityKind.carries ?? [];
      for (const e of entities) {
        queue.push(...entityPlaces(dir, kinds, entityKind, e));
        queue.push(...entityPlaces(activeDir, kinds, entityKind, e));
        for (const kindName of carries) {
          const kd = kinds.find((k) => k.name === kindName);
          if (kd?.sort.kind === "carried") {
            const val = e.get(markField(kd.sort.field));
            if (val !== undefined) queue.push({ kind: kindName, id: val });
          }
        }
      }
      const seen = new Set<string>();
      while (queue.length > 0) {
        const a = queue.pop()!;
        const k = `${a.kind}\0${typeof a.id}\0${String(a.id)}`;
        if (seen.has(k)) continue;
        seen.add(k);
        const ds = dir.scope(a);
        const as = activeDir.scope(a);
        if (!optScopeEq(as, ds)) return false;
        if (ds !== undefined) {
          for (const [sk, sid] of ds) {
            queue.push({ kind: sk, id: sid });
          }
        }
      }
    } catch (err) {
      if (err instanceof UncapturedSnapshotActorError) {
        return false;
      }
      throw err;
    }
  }
  if (activeOwned !== owned) {
    for (const reached of reachActors(dir, who.user)) {
      if (!policiesEqual(activeOwned(reached), owned(reached))) {
        return false;
      }
    }
  }
  return true;
}

function canRunFastBoundedPipeline(params: {
  readonly dir: Directory;
  readonly keptDir?: Directory;
  readonly owned: (target: Actor) => Policy;
  readonly keptOwned?: (target: Actor) => Policy;
  readonly kinds: Kinds;
  readonly who: Identification;
  readonly context: Scope;
  readonly entityKind: EntityKind;
  readonly known: Known;
  readonly appQuery: Condition;
  readonly entities: readonly Query[];
}): boolean {
  const { dir, keptDir, kinds, who, context, entityKind, known, appQuery, entities } = params;
  if (!isConditionWellNamed(appQuery) || !isKindsWellNamed(kinds)) return false;
  if (!noStarId(dir, who.user)) return false;
  if (
    who.credential !== undefined &&
    !who.credential.every(([scope]) =>
      scope.every(([, id]) => id !== FORBIDDEN_ACTOR_ID),
    )
  ) {
    return false;
  }
  const activeDir = keptDir ?? dir;
  if (!isKeptFreshForPipeline(params)) return false;
  let comp: Scope;
  try {
    if (activeDir !== dir && !noStarId(activeDir, who.user)) return false;
    comp = completed(activeDir, context);
  } catch (err) {
    if (err instanceof UncapturedSnapshotActorError) {
      return false;
    }
    throw err;
  }
  if (!isPlacedChosen(kinds, comp, known.actor)) return false;
  if (!statesNoField(kinds, entityKind, known.actor)) return false;
  return entities.every((e) => isKnownOf(known, e));
}

function selectValidPipelineExtras(
  entities: readonly Query[],
  declared?: readonly Declaration[],
  mirrors?: readonly Mirror[],
): {
  readonly validDeclared: Declaration[];
  readonly syncedMirrors: Mirror[];
} {
  const validDeclared = (declared ?? []).filter(
    (d) => isConditionWellNamed(d.condition) && entities.every((e) => holdsDeclaration(d, e)),
  );
  const syncedMirrors = (mirrors ?? []).filter(
    (m) => isMirrorWellNamed(m) && entities.every((e) => isMirrorSynced(m, e)),
  );
  return { validDeclared, syncedMirrors };
}

/**
 * `Directory.fastVisibleBounded` (`FastPath.lean`, `Directory.fastVisibleBounded_eq_visibleBounded`):
 * switchable end-to-end bounded list pipeline (`useFastPath = false` runs plain check on
 * `(dir, owned)`; `true` runs mirrored condition pushdown + query conjunction + `.never`
 * short-circuit + prepared entity check on `(keptDir ?? dir, keptOwned ?? owned)`).
 */
export function fastVisibleBounded(params: {
  readonly useFastPath: boolean;
  readonly dir: Directory;
  readonly keptDir?: Directory;
  readonly kinds: Kinds;
  readonly owned: (target: Actor) => Policy;
  readonly keptOwned?: (target: Actor) => Policy;
  readonly limits: Limits;
  readonly who: Identification;
  readonly context: Scope;
  readonly entityKind: EntityKind;
  readonly known: Known;
  readonly declared?: readonly Declaration[];
  readonly mirrors?: readonly Mirror[];
  readonly appQuery: Condition;
  readonly store: Store;
  readonly entities: readonly Query[];
}): Query[] {
  const {
    useFastPath,
    dir,
    kinds,
    owned,
    limits,
    who,
    context,
    entityKind,
    known,
    appQuery,
    store,
    entities,
  } = params;
  if (!useFastPath || !canRunFastBoundedPipeline(params)) {
    return visibleBounded(
      dir,
      kinds,
      owned,
      limits,
      who,
      context,
      entityKind,
      known.message,
      known.actor,
      entities.filter((e) => holdsCondition(appQuery, e)),
    );
  }
  const activeDir = params.keptDir ?? dir;
  const activeOwned = params.keptOwned ?? owned;
  const { validDeclared, syncedMirrors } = selectValidPipelineExtras(
    entities,
    params.declared,
    params.mirrors,
  );
  const cond = mirroredConditionBounded(
    activeDir,
    kinds,
    activeOwned,
    limits,
    who,
    context,
    entityKind,
    known,
    validDeclared,
    syncedMirrors,
    true,
  );
  const combined = conditionWithQuery(appQuery, cond, true);
  if (combined.kind === "never") return [];
  const prepared = prepareEntityRequest(
    activeDir,
    kinds,
    activeOwned,
    limits,
    who,
    context,
    entityKind,
    known.message,
    known.actor,
  );
  return storeRead(store, entities, combined).filter(
    (e) => holdsCondition(appQuery, e) && prepared.check(e),
  );
}

/**
 * `Directory.fastLimitedBounded` (`FastPath.lean`, `Directory.fastLimitedBounded_eq_limited`):
 * switchable end-to-end bounded limited pipeline with early-stopping `takePassing`.
 */
export function fastLimitedBounded(params: {
  readonly useFastPath: boolean;
  readonly dir: Directory;
  readonly keptDir?: Directory;
  readonly kinds: Kinds;
  readonly owned: (target: Actor) => Policy;
  readonly keptOwned?: (target: Actor) => Policy;
  readonly limits: Limits;
  readonly who: Identification;
  readonly context: Scope;
  readonly entityKind: EntityKind;
  readonly known: Known;
  readonly declared?: readonly Declaration[];
  readonly mirrors?: readonly Mirror[];
  readonly appQuery: Condition;
  readonly store: Store;
  readonly entities: readonly Query[];
  readonly limit: number;
}): Query[] {
  const {
    useFastPath,
    dir,
    kinds,
    owned,
    limits,
    who,
    context,
    entityKind,
    known,
    appQuery,
    store,
    entities,
    limit,
  } = params;
  if (!useFastPath || !canRunFastBoundedPipeline(params)) {
    const plainVisible = visibleBounded(
      dir,
      kinds,
      owned,
      limits,
      who,
      context,
      entityKind,
      known.message,
      known.actor,
      entities.filter((e) => holdsCondition(appQuery, e)),
    );
    return plainVisible.slice(0, clampNat(limit));
  }
  const activeDir = params.keptDir ?? dir;
  const activeOwned = params.keptOwned ?? owned;
  const { validDeclared, syncedMirrors } = selectValidPipelineExtras(
    entities,
    params.declared,
    params.mirrors,
  );
  const cond = mirroredConditionBounded(
    activeDir,
    kinds,
    activeOwned,
    limits,
    who,
    context,
    entityKind,
    known,
    validDeclared,
    syncedMirrors,
    true,
  );
  const combined = conditionWithQuery(appQuery, cond, true);
  if (combined.kind === "never") return [];
  const prepared = prepareEntityRequest(
    activeDir,
    kinds,
    activeOwned,
    limits,
    who,
    context,
    entityKind,
    known.message,
    known.actor,
  );
  return takePassing(
    (e) => holdsCondition(appQuery, e) && prepared.check(e),
    limit,
    storeRead(store, entities, combined),
  );
}

/**
 * `Directory.fastKeyedLimitedBounded` (`FastPath.lean`,
 * `Directory.fastKeyedLimitedBounded_eq_limited`):
 * switchable end-to-end keyed K-way limited pipeline with automatic plain fallback
 * when `keysPlan` returns `undefined`.
 */
export function fastKeyedLimitedBounded(params: {
  readonly useFastPath: boolean;
  readonly rank: RankFn;
  readonly keys: StoreKeys;
  readonly helpers?: readonly Helper[];
  readonly dir: Directory;
  readonly keptDir?: Directory;
  readonly kinds: Kinds;
  readonly owned: (target: Actor) => Policy;
  readonly keptOwned?: (target: Actor) => Policy;
  readonly limits: Limits;
  readonly who: Identification;
  readonly context: Scope;
  readonly entityKind: EntityKind;
  readonly known: Known;
  readonly declared?: readonly Declaration[];
  readonly mirrors?: readonly Mirror[];
  readonly appQuery: Condition;
  readonly store: Store;
  readonly entities: readonly Query[];
  readonly limit: number;
}): Query[] {
  const {
    useFastPath,
    rank,
    keys,
    dir,
    kinds,
    owned,
    limits,
    who,
    context,
    entityKind,
    known,
    appQuery,
    store,
    entities,
    limit,
  } = params;
  if (!useFastPath || !canRunFastBoundedPipeline(params)) {
    return fastLimitedBounded({ ...params, useFastPath: false });
  }
  const activeDir = params.keptDir ?? dir;
  const activeOwned = params.keptOwned ?? owned;
  const { validDeclared, syncedMirrors } = selectValidPipelineExtras(
    entities,
    params.declared,
    params.mirrors,
  );
  const cond = mirroredConditionBounded(
    activeDir,
    kinds,
    activeOwned,
    limits,
    who,
    context,
    entityKind,
    known,
    validDeclared,
    syncedMirrors,
    true,
  );
  const combined = conditionWithQuery(appQuery, cond, true);
  if (combined.kind === "never") return [];
  if (!hasStrictRank(rank, entities)) {
    return fastLimitedBounded({ ...params, useFastPath: false });
  }
  const MAX_KEYED_PLAN_CLAUSES = 256;
  if (countConditionParts(combined, MAX_KEYED_PLAN_CLAUSES) > MAX_KEYED_PLAN_CLAUSES) {
    return fastLimitedBounded({ ...params, useFastPath: false });
  }
  const allCarryKeys = entities.every((e) => keysCarries(keys, e));
  const helpers = (params.helpers ?? []).filter(
    (h) => isFieldName(h.name) && entities.every((e) => helperCarries(h, e)),
  );
  const clauses =
    helpers.length > 0
      ? conditionParts(combined).map((p) => helperAddAll(helpers, p))
      : conditionParts(combined);
  const reads = keysPlan(keys, clauses, allCarryKeys);
  if (reads === undefined) {
    // Plain fallback when no keyed plan serves all clauses!
    return fastLimitedBounded({ ...params, useFastPath: false });
  }
  const prepared = prepareEntityRequest(
    activeDir,
    kinds,
    activeOwned,
    limits,
    who,
    context,
    entityKind,
    known.message,
    known.actor,
  );
  return limitedPlan(
    rank,
    keys,
    store,
    entities,
    reads,
    (e) => holdsCondition(appQuery, e) && prepared.check(e),
    limit,
  );
}
