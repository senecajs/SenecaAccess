// Request-known partial evaluation (`Known`) and policy-to-condition compilation
// (`Policy.condition`, `Policy.sufficient`, `Directory.conditionIn`, `Directory.sufficientIn`)
// mirroring spec/SenecaAccess/Known.lean.
//
// Theorem citations:
//   - Policy.holds_condition_of_allowsEntity
//   - Policy.allowsEntity_of_holds_sufficient
//   - Policy.allowsEntity_iff_holds_condition
//   - Policy.wellNamed_condition
//   - Policy.visible_read_condition, Policy.visible_eq_nil_of_never, Policy.visible_eq_self_of_always
//   - Directory.holds_conditionIn_of_allowsEntityIn
//   - Directory.allowsEntityIn_iff_holds_conditionIn
//   - Directory.visibleIn_read_conditionIn, Directory.visibleBounded_read_conditionIn

import {
  ALWAYS,
  NEVER,
  condAll,
  condAnd,
  condAny,
  condNot,
  condOfPair,
  condOr,
  conditionFixed,
  givenCondition,
  simplifyCondition,
  withinCondition,
  type Condition,
} from "./condition.ts";
import { withinContext, type EntityKind } from "./context.ts";
import { gather, leftOut } from "./entity.ts";
import {
  checkedFacts,
  ownField,
  recordOf,
  requestFacts,
  sourceOf,
  type NamedRecord,
} from "./key.ts";
import { directoryPinnedEntity } from "./pinned.ts";
import type { Policy } from "./policy.ts";
import type { Actor, Directory, Kinds, Scope } from "./reach.ts";
import {
  STAR,
  queryOf,
  valuesEqual,
  type AccessValue,
  type KeyValuePair,
  type Pattern,
  type Query,
} from "./value.ts";

/**
 * `Known` (`Known.lean`): facts already available for a request before reading
 * entities from a store (message, actor/system facts, and any named records
 * passed once per request).
 */
export interface Known {
  readonly message: Query;
  readonly actor: Query;
  readonly records: Query;
  readonly passed: readonly string[];
}

export type KnownFact =
  | { readonly kind: "known" }
  | { readonly kind: "field"; readonly name: string }
  | { readonly kind: "unread" };

/** `Known.settles`: whether `known` settles every key of named record `record`. */
export function knownSettles(known: Known, record: string): boolean {
  return record === "actor" || known.passed.includes(record);
}

/** `Known.stand`: retain only keys belonging to named records settled by `known.passed`. */
export function knownStand(known: Known): Query {
  const out = new Map<string, AccessValue>();
  for (const [k, v] of known.records) {
    const rec = recordOf(k);
    if (rec !== undefined && rec !== "actor" && known.passed.includes(rec)) {
      out.set(k, v);
    }
  }
  return out;
}

/** `Known.query`: gathered request-known query (message + actor/system + passed records). */
export function knownQuery(known: Known): Query {
  return gather(known.message, known.actor, knownStand(known));
}

/**
 * `Known.Of` (`Known.lean`): every key belonging to a record settled by `known`
 * (`"actor"` or any record in `known.passed`) has the exact same value on `entity`
 * as on `knownStand(known)`.
 */
export function isKnownOf(known: Known, entity: Query): boolean {
  const stand = knownStand(known);
  for (const [key, expected] of stand) {
    const rec = recordOf(key);
    if (rec !== undefined && knownSettles(known, rec)) {
      const actual = entity.get(key);
      if (actual === undefined || !valuesEqual(actual, expected)) {
        return false;
      }
    }
  }
  for (const [key, actual] of entity) {
    const rec = recordOf(key);
    if (rec !== undefined && knownSettles(known, rec)) {
      const expected = stand.get(key);
      if (expected === undefined || !valuesEqual(actual, expected)) {
        return false;
      }
    }
  }
  return true;
}

/**
 * `Known.ofPassed` (`Known.lean`): construct a `Known` from raw message, system,
 * actor fields, and once-per-request named records (including `@rec.` presence marks).
 */
export function knownOfPassed(
  message: Query,
  system: readonly KeyValuePair[],
  actorFields: readonly KeyValuePair[],
  once: readonly NamedRecord[] = [],
): Known {
  return {
    message,
    actor: queryOf(requestFacts(system, actorFields)),
    records: queryOf(checkedFacts([], once, [])),
    passed: once.map(([name]) => name),
  };
}

/** Construct a `Known` from an already-assembled `acting` query plus optional once-records. */
export function knownFromActing(
  message: Query,
  acting: Query,
  once: readonly NamedRecord[] = [],
): Known {
  return {
    message,
    actor: acting,
    records: queryOf(checkedFacts([], once, [])),
    passed: once.map(([name]) => name),
  };
}

/** `Known.factOf`: classify whether a pattern key is settled up front, an entity field, or unread. */
export function factOf(known: Known, key: string): KnownFact {
  switch (sourceOf(key)) {
    case "message":
    case "system":
      return { kind: "known" };
    case "derived":
      return { kind: "unread" };
    case "stored": {
      if (known.actor.has(key)) {
        return { kind: "known" };
      }
      const field = ownField(key);
      if (field !== undefined) {
        return { kind: "field", name: field };
      }
      const rec = recordOf(key);
      if (rec !== undefined) {
        return knownSettles(known, rec) ? { kind: "known" } : { kind: "unread" };
      }
      return { kind: "unread" };
    }
  }
}

/** `meets` (`Known.lean`): whether a present value satisfies pattern value `asked` (with `*`). */
export function meets(found: AccessValue | undefined, asked: AccessValue): boolean {
  return found !== undefined && (asked === STAR || valuesEqual(asked, found));
}

/** `Known.left`: every known key in `pattern` is met by `knownQuery(known)`. */
export function patternLeft(known: Known, pattern: Pattern): boolean {
  const kq = knownQuery(known);
  return pattern.every(([k, v]) =>
    factOf(known, k).kind === "known" ? meets(kq.get(k), v) : true,
  );
}

/**
 * `Known.bites`: every known key in `pattern` either is `leftOut` (fail-closed!)
 * or is met by `knownQuery(known)`.
 */
export function patternBites(known: Known, pattern: Pattern): boolean {
  const kq = knownQuery(known);
  return pattern.every(([k, v]) =>
    factOf(known, k).kind === "known" ? leftOut(kq, k) || meets(kq.get(k), v) : true,
  );
}

/** `Known.covers`: `pattern` mentions no `unread` keys. */
export function patternCovers(known: Known, pattern: Pattern): boolean {
  return pattern.every(([k]) => factOf(known, k).kind !== "unread");
}

/** `Known.tests`: entity-field conditions contributed by `pattern`. */
export function patternTests(known: Known, pattern: Pattern): Condition[] {
  const out: Condition[] = [];
  for (const [k, v] of pattern) {
    const f = factOf(known, k);
    if (f.kind === "field") {
      out.push(condOfPair(f.name, v));
    }
  }
  return out;
}

/** `Known.granted`: compile a granted pattern (`sure = false` sound superset; `sure = true` sufficient subset). */
export function compileGranted(
  known: Known,
  sure: boolean,
  pattern: Pattern,
): Condition {
  if (patternLeft(known, pattern) && (!sure || patternCovers(known, pattern))) {
    return condAll(patternTests(known, pattern));
  }
  return NEVER;
}

/** `Known.excluded`: compile an excluded pattern (`sure = false` sound superset; `sure = true` sufficient subset). */
export function compileExcluded(
  known: Known,
  sure: boolean,
  pattern: Pattern,
): Condition {
  if (patternBites(known, pattern) && (sure || patternCovers(known, pattern))) {
    return condNot(condAll(patternTests(known, pattern)));
  }
  return ALWAYS;
}

/** `Policy.conditionOf`: structural fold of a `Policy` into a `Condition`. */
export function policyConditionOf(
  policy: Policy,
  grantFn: (p: Pattern) => Condition,
  excludeFn: (p: Pattern) => Condition,
): Condition {
  switch (policy.kind) {
    case "grant":
      return condAny(policy.permission.map(grantFn));
    case "union":
      return condOr(
        policyConditionOf(policy.first, grantFn, excludeFn),
        policyConditionOf(policy.second, grantFn, excludeFn),
      );
    case "excluding":
      return condAnd(
        policyConditionOf(policy.base, grantFn, excludeFn),
        condAll(policy.excluded.map(excludeFn)),
      );
  }
}

/**
 * `Policy.condition` (`Known.lean`): simplified sound store condition for `policy`
 * (`Policy.holds_condition_of_allowsEntity`, `Policy.visible_read_condition`).
 */
export function policyCondition(policy: Policy, known: Known): Condition {
  return simplifyCondition(
    policyConditionOf(
      policy,
      (p) => compileGranted(known, false, p),
      (p) => compileExcluded(known, false, p),
    ),
  );
}

/**
 * `Policy.sufficient` (`Known.lean`): simplified sufficient store condition
 * (`Policy.allowsEntity_of_holds_sufficient`).
 */
export function policySufficient(policy: Policy, known: Known): Condition {
  return simplifyCondition(
    policyConditionOf(
      policy,
      (p) => compileGranted(known, true, p),
      (p) => compileExcluded(known, true, p),
    ),
  );
}

/** `Policy.Covered`: every pattern in `policy` is covered by `known` (no unread keys). */
export function isPolicyCovered(policy: Policy, known: Known): boolean {
  switch (policy.kind) {
    case "grant":
      return policy.permission.every((p) => patternCovers(known, p));
    case "union":
      return isPolicyCovered(policy.first, known) && isPolicyCovered(policy.second, known);
    case "excluding":
      return (
        isPolicyCovered(policy.base, known) &&
        policy.excluded.every((p) => patternCovers(known, p))
      );
  }
}

/**
 * `Directory.conditionIn` (`Known.lean`): sound store condition for a user in a context
 * (`Directory.holds_conditionIn_of_allowsEntityIn`, `Directory.visibleIn_read_conditionIn`).
 */
export function conditionIn(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  known: Known,
): Condition {
  const within = withinCondition(kinds, withinContext(dir, context), entityKind);
  const pinned = directoryPinnedEntity(dir, kinds, owned, user, entityKind);
  return simplifyCondition(
    condAnd(within, givenCondition(conditionFixed(within), policyCondition(pinned, known))),
  );
}

/** `Directory.sufficientIn` (`Known.lean`): sufficient store condition for a user in a context. */
export function sufficientIn(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  known: Known,
): Condition {
  const within = withinCondition(kinds, withinContext(dir, context), entityKind);
  const pinned = directoryPinnedEntity(dir, kinds, owned, user, entityKind);
  return simplifyCondition(
    givenCondition(conditionFixed(within), policySufficient(pinned, known)),
  );
}
