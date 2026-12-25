// Application query conjunction (`Condition.withQuery`), bounds pushdown
// (`Directory.conditionBounded`, `Directory.sufficientBounded`), exactness
// detection under `Kinds.ContextFixesPlaces`, and static column projection
// (`Directory.staticBoundedKeys`) mirroring spec/SenecaAccess/Pushdown.lean.
//
// Theorem citations (OPTIMISATION_MANIFEST.queryBoundsPushdown, fieldProjection):
//   - Condition.holds_withQuery_iff, Store.filter_read_withQuery
//   - Directory.holds_conditionBounded_of_allowsEntityBounded
//   - Directory.not_allowsEntityBounded_of_conditionBounded_never
//   - Directory.visibleBounded_eq_nil_of_conditionBounded_never
//   - Directory.visibleBounded_read_conditionBounded
//   - Directory.allowsEntityBounded_iff_holds_conditionBounded
//   - Directory.read_conditionBounded_eq_visibleBounded
//   - Directory.visibleBounded_onlyKeys_context, Directory.visibleBounded_onlyKeys_of_superset

import {
  guarded,
  placeBound,
  staffBounds,
  type Identification,
  type Limits,
} from "./bounds.ts";
import {
  condAll,
  condAnd,
  condEquals,
  conditionFixed,
  givenCondition,
  simplifyCondition,
  withinCondition,
  type Condition,
} from "./condition.ts";
import { withinContext, type EntityKind } from "./context.ts";
import {
  declaredConditionIn,
  isPolicyCoveredWith,
  policyDeclaredCondition,
  policyDeclaredSufficient,
  type Declaration,
} from "./declared.ts";
import {
  contextFixesPlaces,
  contextPlaces,
  ownershipKeys,
  requestBounds,
} from "./fast-check.ts";
import { isFieldName } from "./key.ts";
import type { Known } from "./known.ts";
import { normalizeCondition } from "./normalize.ts";
import { directoryPinnedEntity } from "./pinned.ts";
import type { Policy } from "./policy.ts";
import { reach, type Actor, type Directory, type Kinds, type Scope } from "./reach.ts";
import { ownFieldsOfKeys, policyReads } from "./reads.ts";
import { readValue } from "./value.ts";

/**
 * `Condition.withQuery` (`Pushdown.lean`): conjoin an application query with an
 * access condition, propagating top-level fixed equalities and normalizing
 * (`Condition.holds_withQuery_iff`, `Store.filter_read_withQuery`).
 */
export function conditionWithQuery(
  appQuery: Condition,
  accessCond: Condition,
  normalize = true,
): Condition {
  const combined = condAnd(appQuery, givenCondition(conditionFixed(appQuery), accessCond));
  return normalize ? normalizeCondition(combined) : simplifyCondition(combined);
}

/**
 * Extract top-level scalar equality conditions from a Seneca entity query object `msg.q`.
 * Ignores `$`-suffixed directives (`sort$`, `limit$`, `skip$`, `fields$`, `native$`)
 * and operator objects (`{ gt$: 5 }`). `full` is true iff every non-directive key
 * in `q` was represented as an exact `condEquals`.
 */
export function appQueryToCondition(
  q: Record<string, unknown> | undefined,
): { readonly condition: Condition; readonly full: boolean } {
  if (q === undefined || q === null || typeof q !== "object") {
    return { condition: condAll([]), full: true };
  }
  const parts: Condition[] = [];
  let full = true;
  for (const key of Object.getOwnPropertyNames(q)) {
    if (key.endsWith("$")) continue;
    const raw = q[key];
    const val = readValue(raw);
    if (val !== undefined && isFieldName(key)) {
      parts.push(condEquals(key, val));
    } else {
      full = false;
    }
  }
  return { condition: simplifyCondition(condAll(parts)), full };
}

/**
 * `Directory.conditionBounded` (`Pushdown.lean`): sound store condition combining
 * `withinCondition`, guarded pinned reach policy, `requestBounds` (place, user,
 * staff, credential bounds), and `declared`, normalized (`Directory.visibleBounded_read_conditionBounded`).
 *
 * When this folds to `NEVER`, zero entities can be allowed and the store read can
 * be skipped completely (`Directory.visibleBounded_eq_nil_of_conditionBounded_never`)!
 */
export function conditionBounded(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  known: Known,
  declared: readonly Declaration[] = [],
  normalize = true,
): Condition {
  const within = withinCondition(kinds, withinContext(dir, context), entityKind);
  const fixed = conditionFixed(within);
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, known.message);
  const base = declaredConditionIn(
    dir,
    kinds,
    guardedOwned,
    who.user,
    context,
    entityKind,
    known,
    declared,
  );
  const boundConds = requestBounds(dir, kinds, limits, who, context, entityKind).map((b) =>
    givenCondition(fixed, policyDeclaredCondition(b, known, declared)),
  );
  const combined = condAnd(base, condAll(boundConds));
  return normalize ? normalizeCondition(combined) : simplifyCondition(combined);
}

/**
 * `Directory.sufficientBounded` (`Pushdown.lean`): sufficient store condition under
 * `ContextFixesPlaces` (`Directory.allowsEntityBounded_of_holds_sufficientBounded`).
 */
export function sufficientBounded(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  known: Known,
  declared: readonly Declaration[] = [],
  normalize = true,
): Condition {
  const within = withinCondition(kinds, withinContext(dir, context), entityKind);
  const fixed = conditionFixed(within);
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, known.message);
  const pinned = directoryPinnedEntity(dir, kinds, guardedOwned, who.user, entityKind);
  const base = givenCondition(fixed, policyDeclaredSufficient(pinned, known, declared));
  const boundConds = requestBounds(dir, kinds, limits, who, context, entityKind).map((b) =>
    givenCondition(fixed, policyDeclaredSufficient(b, known, declared)),
  );
  const combined = condAnd(within, condAnd(base, condAll(boundConds)));
  return normalize ? normalizeCondition(combined) : simplifyCondition(combined);
}

/**
 * Exactness detector (`Directory.allowsEntityBounded_iff_holds_conditionBounded`):
 * true when `contextFixesPlaces` holds AND both the guarded pinned reach policy and
 * every bound in `requestBounds` are covered by `(known, declared)`.
 */
export function isConditionBoundedExact(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  known: Known,
  declared: readonly Declaration[] = [],
): boolean {
  const within = withinContext(dir, context);
  if (!contextFixesPlaces(kinds, within, entityKind)) {
    return false;
  }
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, known.message);
  const pinned = directoryPinnedEntity(dir, kinds, guardedOwned, who.user, entityKind);
  if (!isPolicyCoveredWith(pinned, known, declared)) {
    return false;
  }
  return requestBounds(dir, kinds, limits, who, context, entityKind).every((b) =>
    isPolicyCoveredWith(b, known, declared),
  );
}

/**
 * `Directory.staticBoundedKeys` (`Pushdown.lean`): static superset of every key read
 * by `AllowsEntityBounded` before querying the store (`Directory.visibleBounded_onlyKeys_context`,
 * `Directory.visibleBounded_onlyKeys_of_superset`).
 */
export function staticBoundedKeys(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  extraBoundKeys: readonly string[] = [],
): string[] {
  const out: string[] = [...ownershipKeys(kinds, entityKind)];

  for (const [target] of reach(dir, who.user)) {
    out.push(...policyReads(owned(target)));
  }

  for (const p of contextPlaces(dir, kinds, context, entityKind)) {
    const pb = placeBound(dir, limits.bound, () => true, p);
    if (pb !== undefined) out.push(...policyReads(pb));
  }

  const userBound = limits.bound?.(who.user);
  if (userBound !== undefined) out.push(...policyReads(userBound));

  for (const sb of staffBounds(dir, limits.bound, who.staff)) {
    out.push(...policyReads(sb));
  }

  if (who.credential !== undefined) {
    for (const [, pol] of who.credential) {
      out.push(...policyReads(pol));
    }
  }

  out.push(...extraBoundKeys);
  return [...new Set(out)];
}

/**
 * Compute deduplicated own entity field names safe to pass via `fields$` when
 * `ContextFixesPlaces` holds (or when caller supplies an explicit `extraBoundKeys`
 * superset covering unfixed place bounds). Returns `undefined` when static projection
 * is not guaranteed sound so callers fall back safely to full entities.
 */
export function computeStaticProjectedFields(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  extraBoundKeys?: readonly string[],
): string[] | undefined {
  const within = withinContext(dir, context);
  const fixedAll = contextFixesPlaces(kinds, within, entityKind);
  if (!fixedAll && extraBoundKeys === undefined) {
    return undefined;
  }
  return ownFieldsOfKeys(
    staticBoundedKeys(
      dir,
      kinds,
      owned,
      limits,
      who,
      context,
      entityKind,
      extraBoundKeys ?? [],
    ),
  );
}
