// Application declarations (`Declaration`) for compiling derived `%name` grant
// tests into store conditions mirroring spec/SenecaAccess/Declared.lean (lines 1-790).
// (`Helper` is implemented in Stage 5.)
//
// Theorem citations:
//   - Policy.holds_declaredCondition_of_allowsEntity
//   - Policy.allowsEntity_of_holds_declaredSufficient
//   - Policy.allowsEntity_iff_holds_declaredCondition
//   - Policy.wellNamed_declaredCondition
//   - Directory.holds_declaredConditionIn_of_allowsEntityIn
//   - Directory.visibleIn_read_declaredConditionIn
//   - Directory.visibleBounded_read_declaredConditionIn

import {
  NEVER,
  condAll,
  condAnd,
  conditionFixed,
  givenCondition,
  holdsCondition,
  isConditionWellNamed,
  simplifyCondition,
  withinCondition,
  type Condition,
} from "./condition.ts";
import { withinContext, type EntityKind } from "./context.ts";
import { markDerived } from "./key.ts";
import {
  compileExcluded,
  factOf,
  meets,
  patternCovers,
  patternLeft,
  patternTests,
  policyConditionOf,
  type Known,
} from "./known.ts";
import { directoryPinnedEntity } from "./pinned.ts";
import type { Policy } from "./policy.ts";
import type { Actor, Directory, Kinds, Scope } from "./reach.ts";
import { valuesEqual, type AccessValue, type KeyValuePair, type Pattern, type Query } from "./value.ts";

/**
 * `Declaration` (`Declared.lean`): application promise relating a derived `%name`
 * pair to a stored-field `Condition`.
 * - `exactly = false` (default): `%name = value → condition` ("only if").
 * - `exactly = true`: `%name = value ↔ condition` ("if and only if").
 */
export interface Declaration {
  readonly name: string;
  readonly value: AccessValue;
  readonly condition: Condition;
  readonly exactly?: boolean;
}

/** `Declaration.pair`: marked derived pair `[markDerived(name), value]`. */
export function declarationPair(decl: Declaration): KeyValuePair {
  return [markDerived(decl.name), decl.value];
}

/** Check that every declaration's condition is `Condition.WellNamed`. */
export function areDeclarationsWellNamed(declared: readonly Declaration[]): boolean {
  return declared.every((d) => isConditionWellNamed(d.condition));
}

/** `Declaration.Holds` (`Declared.lean`): verify whether `decl` holds on `entity`. */
export function holdsDeclaration(decl: Declaration, entity: Query): boolean {
  const m = meets(entity.get(markDerived(decl.name)), decl.value);
  const h = holdsCondition(decl.condition, entity);
  return (!m || h) && (decl.exactly !== true || !h || m);
}

/** `Declaration.tests`: collect every `decl.condition` matching a pair in `pattern`. */
export function declaredTests(
  declared: readonly Declaration[],
  pattern: Pattern,
): Condition[] {
  const out: Condition[] = [];
  for (const decl of declared) {
    const targetKey = markDerived(decl.name);
    if (pattern.some(([k, v]) => k === targetKey && valuesEqual(v, decl.value))) {
      out.push(decl.condition);
    }
  }
  return out;
}

/**
 * `Known.coversWith` (`Declared.lean`): every pair in `pattern` is either settled/field
 * in `known`, or matched by an `exactly: true` declaration.
 */
export function patternCoversWith(
  known: Known,
  declared: readonly Declaration[],
  pattern: Pattern,
): boolean {
  return pattern.every(([k, v]) => {
    if (factOf(known, k).kind !== "unread") return true;
    return declared.some(
      (d) => d.exactly === true && markDerived(d.name) === k && valuesEqual(d.value, v),
    );
  });
}

/**
 * `Known.grantedWith` (`Declared.lean`): compile a granted pattern enriching it
 * with `declaredTests`. Note: declarations NEVER alter excluded patterns!
 */
export function compileGrantedWith(
  known: Known,
  declared: readonly Declaration[],
  sure: boolean,
  pattern: Pattern,
): Condition {
  if (patternLeft(known, pattern) && (!sure || patternCoversWith(known, declared, pattern))) {
    return condAll([...patternTests(known, pattern), ...declaredTests(declared, pattern)]);
  }
  return NEVER;
}

/** `Policy.declaredCondition` (`Declared.lean`): sound store condition using declarations. */
export function policyDeclaredCondition(
  policy: Policy,
  known: Known,
  declared: readonly Declaration[],
): Condition {
  return simplifyCondition(
    policyConditionOf(
      policy,
      (p) => compileGrantedWith(known, declared, false, p),
      (p) => compileExcluded(known, false, p),
    ),
  );
}

/** `Policy.declaredSufficient` (`Declared.lean`): sufficient store condition using declarations. */
export function policyDeclaredSufficient(
  policy: Policy,
  known: Known,
  declared: readonly Declaration[],
): Condition {
  return simplifyCondition(
    policyConditionOf(
      policy,
      (p) => compileGrantedWith(known, declared, true, p),
      (p) => compileExcluded(known, true, p),
    ),
  );
}

/**
 * `Policy.CoveredWith` (`Declared.lean`): grants covered with exact declarations,
 * exclusions covered by `known` alone (declarations never cover excluded patterns).
 */
export function isPolicyCoveredWith(
  policy: Policy,
  known: Known,
  declared: readonly Declaration[],
): boolean {
  switch (policy.kind) {
    case "grant":
      return policy.permission.every((p) => patternCoversWith(known, declared, p));
    case "union":
      return (
        isPolicyCoveredWith(policy.first, known, declared) &&
        isPolicyCoveredWith(policy.second, known, declared)
      );
    case "excluding":
      return (
        isPolicyCoveredWith(policy.base, known, declared) &&
        policy.excluded.every((p) => patternCovers(known, p))
      );
  }
}

/** `Directory.declaredConditionIn` (`Declared.lean`): context-pinned declared store condition. */
export function declaredConditionIn(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  known: Known,
  declared: readonly Declaration[],
): Condition {
  const within = withinCondition(kinds, withinContext(dir, context), entityKind);
  const pinned = directoryPinnedEntity(dir, kinds, owned, user, entityKind);
  return simplifyCondition(
    condAnd(
      within,
      givenCondition(conditionFixed(within), policyDeclaredCondition(pinned, known, declared)),
    ),
  );
}
