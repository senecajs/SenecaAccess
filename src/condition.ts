// Store query condition AST, ability weakening, simplification, partial evaluation
// under fixed equalities, and abstract Store protocol mirroring
// spec/SenecaAccess/{Condition,Known,Keyed}.lean.
//
// Theorem citations:
//   - Condition.weaken_weaker, Condition.fits_weaken, Condition.WellNamed.weaken
//   - Condition.holds_iff_parts, Condition.shared_weaker
//   - Store.filter_read, Store.filter_readParts, Store.keeps_ofTests
//   - Kinds.holds_withinCondition_iff, Directory.sound_withinCondition
//   - Condition.holds_simplify_iff, Condition.holds_given_iff, Condition.holds_fixed

import { fieldOf, type EntityKind } from "./context.ts";
import type { StoreProfileSpec } from "./gen/stores.ts";
import type { StoreAbility } from "./gen/vocab.ts";
import { isFieldName, markField } from "./key.ts";
import type { Kinds, Scope } from "./reach.ts";
import {
  STAR,
  valuesEqual,
  type AccessValue,
  type KeyValuePair,
  type Query,
} from "./value.ts";

// --- Condition AST (`Condition.lean`) ---

export type Condition =
  | { readonly kind: "always" }
  | { readonly kind: "never" }
  | { readonly kind: "equals"; readonly field: string; readonly value: AccessValue }
  | { readonly kind: "oneOf"; readonly field: string; readonly values: readonly AccessValue[] }
  | { readonly kind: "present"; readonly field: string }
  | { readonly kind: "and"; readonly first: Condition; readonly second: Condition }
  | { readonly kind: "or"; readonly first: Condition; readonly second: Condition }
  | { readonly kind: "not"; readonly inner: Condition };

/** Mirrors `Abilities` in `Condition.lean`. */
export interface ConditionAbilities {
  readonly oneOf: boolean;
  readonly or: boolean;
  readonly not: boolean;
}

/** Mirrors `Store` in `Condition.lean`. */
export interface ConditionStore {
  readonly abilities: ConditionAbilities;
  readonly test: (condition: Condition, entity: Query) => boolean;
}

/** Mirrors `StoreTests` in `Condition.lean`. */
export interface StoreTests {
  readonly equals: (entity: Query, field: string, value: AccessValue) => boolean;
  readonly oneOf: (entity: Query, field: string, values: readonly AccessValue[]) => boolean;
  readonly present: (entity: Query, field: string) => boolean;
}

// Keep runtime constants plain objects (not Object.freeze) for Seneca 3.37 `Nua` compatibility.
export const ALWAYS: Condition = { kind: "always" };
export const NEVER: Condition = { kind: "never" };

export function condEquals(field: string, value: AccessValue): Condition {
  return { kind: "equals", field, value };
}

export function condOneOf(field: string, values: readonly AccessValue[]): Condition {
  return { kind: "oneOf", field, values };
}

export function condPresent(field: string): Condition {
  return { kind: "present", field };
}

export function condAnd(first: Condition, second: Condition): Condition {
  return { kind: "and", first, second };
}

export function condOr(first: Condition, second: Condition): Condition {
  return { kind: "or", first, second };
}

export function condNot(inner: Condition): Condition {
  return { kind: "not", inner };
}

/** `Condition.all`: right-fold conjunction (`[]` -> `ALWAYS`). */
export function condAll(conditions: readonly Condition[]): Condition {
  let acc: Condition = ALWAYS;
  for (let i = conditions.length - 1; i >= 0; i -= 1) {
    acc = condAnd(conditions[i]!, acc);
  }
  return acc;
}

/** `Condition.any`: right-fold disjunction (`[]` -> `NEVER`). */
export function condAny(conditions: readonly Condition[]): Condition {
  let acc: Condition = NEVER;
  for (let i = conditions.length - 1; i >= 0; i -= 1) {
    acc = condOr(conditions[i]!, acc);
  }
  return acc;
}

/** `Condition.ofPair`: `*` compiles to `present(field)`, concrete value to `equals`. */
export function condOfPair(field: string, asked: AccessValue): Condition {
  return asked === STAR ? condPresent(field) : condEquals(field, asked);
}

/** Structural equality on `Condition` (mirrors Lean `DecidableEq Condition`). */
export function conditionsEqual(a: Condition, b: Condition): boolean {
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "always":
    case "never":
      return true;
    case "equals": {
      const bb = b as Extract<Condition, { kind: "equals" }>;
      return a.field === bb.field && valuesEqual(a.value, bb.value);
    }
    case "oneOf": {
      const bb = b as Extract<Condition, { kind: "oneOf" }>;
      return (
        a.field === bb.field &&
        a.values.length === bb.values.length &&
        a.values.every((v, i) => valuesEqual(v, bb.values[i]!))
      );
    }
    case "present": {
      const bb = b as Extract<Condition, { kind: "present" }>;
      return a.field === bb.field;
    }
    case "and": {
      const bb = b as Extract<Condition, { kind: "and" }>;
      return conditionsEqual(a.first, bb.first) && conditionsEqual(a.second, bb.second);
    }
    case "or": {
      const bb = b as Extract<Condition, { kind: "or" }>;
      return conditionsEqual(a.first, bb.first) && conditionsEqual(a.second, bb.second);
    }
    case "not": {
      const bb = b as Extract<Condition, { kind: "not" }>;
      return conditionsEqual(a.inner, bb.inner);
    }
  }
}

// --- Evaluation & well-namedness (`Condition.lean`) ---

/** `Condition.Holds` / `Condition.holds`: exact two-valued semantics on an entity `Query`. */
export function holdsCondition(condition: Condition, entity: Query): boolean {
  switch (condition.kind) {
    case "always":
      return true;
    case "never":
      return false;
    case "equals": {
      const actual = entity.get(markField(condition.field));
      return actual !== undefined && valuesEqual(actual, condition.value);
    }
    case "oneOf": {
      const actual = entity.get(markField(condition.field));
      return actual !== undefined && condition.values.some((v) => valuesEqual(actual, v));
    }
    case "present":
      return entity.has(markField(condition.field));
    case "and":
      return holdsCondition(condition.first, entity) && holdsCondition(condition.second, entity);
    case "or":
      return holdsCondition(condition.first, entity) || holdsCondition(condition.second, entity);
    case "not":
      return !holdsCondition(condition.inner, entity);
  }
}

/** `Condition.fields`: every field name mentioned in `condition`. */
export function conditionFields(condition: Condition): string[] {
  switch (condition.kind) {
    case "always":
    case "never":
      return [];
    case "equals":
    case "oneOf":
    case "present":
      return [condition.field];
    case "and":
    case "or":
      return [...conditionFields(condition.first), ...conditionFields(condition.second)];
    case "not":
      return conditionFields(condition.inner);
  }
}

/** `Condition.WellNamed`: every field mentioned in `condition` satisfies `isFieldName`. */
export function isConditionWellNamed(condition: Condition): boolean {
  return conditionFields(condition).every(isFieldName);
}

// --- Store abilities & polarity-aware weakening (`Condition.lean`) ---

export function abilitiesFromList(list: readonly StoreAbility[]): ConditionAbilities {
  return {
    oneOf: list.includes("oneOf"),
    or: list.includes("or"),
    not: list.includes("not"),
  };
}

export function abilitiesFromStoreProfile(profile: StoreProfileSpec): ConditionAbilities {
  return abilitiesFromList(profile.abilities);
}

/** `Condition.fits`: whether `condition` uses only operators supported by `abilities`. */
export function fitsAbilities(abilities: ConditionAbilities, condition: Condition): boolean {
  switch (condition.kind) {
    case "always":
    case "never":
    case "equals":
    case "present":
      return true;
    case "oneOf":
      return abilities.oneOf;
    case "and":
      return fitsAbilities(abilities, condition.first) && fitsAbilities(abilities, condition.second);
    case "or":
      return (
        abilities.or &&
        fitsAbilities(abilities, condition.first) &&
        fitsAbilities(abilities, condition.second)
      );
    case "not":
      return abilities.not && fitsAbilities(abilities, condition.inner);
  }
}

/**
 * `Condition.adapt` (`Condition.lean`): polarity-aware approximation into `abilities`.
 * When `up === true`, weakens (over-approximates); when `up === false`, strengthens.
 * Polarity flips under `not` so `weaken(not(c))` stays soundly weaker than `not(c)`!
 */
export function adaptCondition(
  abilities: ConditionAbilities,
  up: boolean,
  condition: Condition,
): Condition {
  switch (condition.kind) {
    case "always":
    case "never":
    case "equals":
    case "present":
      return condition;
    case "oneOf":
      if (abilities.oneOf) return condition;
      if (abilities.or) {
        return condAny(condition.values.map((v) => condEquals(condition.field, v)));
      }
      return up ? condPresent(condition.field) : NEVER;
    case "and":
      return condAnd(
        adaptCondition(abilities, up, condition.first),
        adaptCondition(abilities, up, condition.second),
      );
    case "or":
      if (abilities.or) {
        return condOr(
          adaptCondition(abilities, up, condition.first),
          adaptCondition(abilities, up, condition.second),
        );
      }
      return up ? ALWAYS : NEVER;
    case "not":
      if (abilities.not) {
        return condNot(adaptCondition(abilities, !up, condition.inner));
      }
      return up ? ALWAYS : NEVER;
  }
}

/**
 * `Condition.weaken`: weaken `condition` so it fits `abilities` without ever
 * dropping an entity that satisfies `condition` (`Condition.weaken_weaker`, `Condition.fits_weaken`).
 */
export function weakenCondition(abilities: ConditionAbilities, condition: Condition): Condition {
  return adaptCondition(abilities, true, condition);
}

// --- Parts, conjuncts, shared, fixed (`Condition.lean`, `Keyed.lean`) ---

/** `Condition.parts`: distribute `and` over `or` into disjunctive branches (`Condition.holds_iff_parts`). */
export function conditionParts(condition: Condition): Condition[] {
  switch (condition.kind) {
    case "or":
      return [...conditionParts(condition.first), ...conditionParts(condition.second)];
    case "and": {
      const left = conditionParts(condition.first);
      const right = conditionParts(condition.second);
      const out: Condition[] = [];
      for (const l of left) {
        for (const r of right) {
          out.push(condAnd(l, r));
        }
      }
      return out;
    }
    case "never":
      return [];
    default:
      return [condition];
  }
}

/**
 * Compute the exact number of disjunctive clauses `conditionParts(cond)` would emit,
 * capped at `limit + 1`, in O(|AST|) time with zero array allocations.
 */
export function countConditionParts(cond: Condition, limit: number): number {
  switch (cond.kind) {
    case "never":
      return 0;
    case "always":
    case "equals":
    case "present":
    case "oneOf":
    case "not":
      return 1;
    case "or": {
      const a = countConditionParts(cond.first, limit);
      if (a > limit) return limit + 1;
      const b = countConditionParts(cond.second, limit - a);
      return a + b > limit ? limit + 1 : a + b;
    }
    case "and": {
      const a = countConditionParts(cond.first, limit);
      if (a === 0) return 0;
      if (a > limit) return limit + 1;
      const b = countConditionParts(cond.second, limit);
      if (b === 0) return 0;
      if (b > limit || a > Math.floor(limit / b)) return limit + 1;
      return a * b;
    }
  }
}

/** `Condition.conjuncts`: flatten `and`, dropping `always`. */
export function conditionConjuncts(condition: Condition): Condition[] {
  switch (condition.kind) {
    case "and":
      return [...conditionConjuncts(condition.first), ...conditionConjuncts(condition.second)];
    case "always":
      return [];
    default:
      return [condition];
  }
}

/** `Condition.shared`: conjuncts common to every disjunctive part (`Condition.shared_weaker`). */
export function conditionShared(condition: Condition): Condition {
  const parts = conditionParts(condition);
  if (parts.length === 0) return NEVER;
  const firstConjuncts = conditionConjuncts(parts[0]!);
  const restLists = parts.slice(1).map(conditionConjuncts);
  const common = firstConjuncts.filter((c) =>
    restLists.every((list) => list.some((d) => conditionsEqual(c, d))),
  );
  return condAll(common);
}

/** `Condition.fixed` (`Keyed.lean`): top-level `equals` pairs fixed by `condition`. */
export function conditionFixed(condition: Condition): KeyValuePair[] {
  switch (condition.kind) {
    case "equals":
      return [[condition.field, condition.value]];
    case "and":
      return [...conditionFixed(condition.first), ...conditionFixed(condition.second)];
    default:
      return [];
  }
}

// --- Simplification & partial evaluation under fixed equalities (`Known.lean`) ---

function simplifyAnd(first: Condition, second: Condition): Condition {
  if (first.kind === "never" || second.kind === "never") return NEVER;
  if (first.kind === "always") return second;
  if (second.kind === "always") return first;
  return condAnd(first, second);
}

function simplifyOr(first: Condition, second: Condition): Condition {
  if (first.kind === "always" || second.kind === "always") return ALWAYS;
  if (first.kind === "never") return second;
  if (second.kind === "never") return first;
  return condOr(first, second);
}

function simplifyNot(inner: Condition): Condition {
  if (inner.kind === "always") return NEVER;
  if (inner.kind === "never") return ALWAYS;
  return condNot(inner);
}

/** `Condition.simplify` (`Known.lean`): fold `always`/`never` constants (`Condition.holds_simplify_iff`). */
export function simplifyCondition(condition: Condition): Condition {
  switch (condition.kind) {
    case "and":
      return simplifyAnd(simplifyCondition(condition.first), simplifyCondition(condition.second));
    case "or":
      return simplifyOr(simplifyCondition(condition.first), simplifyCondition(condition.second));
    case "not":
      return simplifyNot(simplifyCondition(condition.inner));
    default:
      return condition;
  }
}

/** `Condition.plain`: contains neither `always` nor `never`. */
export function isPlainCondition(condition: Condition): boolean {
  switch (condition.kind) {
    case "always":
    case "never":
      return false;
    case "equals":
    case "oneOf":
    case "present":
      return true;
    case "and":
    case "or":
      return isPlainCondition(condition.first) && isPlainCondition(condition.second);
    case "not":
      return isPlainCondition(condition.inner);
  }
}

function lookupFixed(fixed: readonly KeyValuePair[], field: string): AccessValue | undefined {
  for (const [k, v] of fixed) {
    if (k === field) return v;
  }
  return undefined;
}

/**
 * `Condition.given` (`Known.lean`): partially evaluate `condition` assuming every
 * `(field, value)` pair in `fixed` holds (`Condition.holds_given_iff`).
 * First matching pair in `fixed` wins (matching Lean `List.lookup`).
 */
export function givenCondition(
  fixed: readonly KeyValuePair[],
  condition: Condition,
): Condition {
  switch (condition.kind) {
    case "always":
    case "never":
      return condition;
    case "equals": {
      const held = lookupFixed(fixed, condition.field);
      if (held === undefined) return condition;
      return valuesEqual(condition.value, held) ? ALWAYS : NEVER;
    }
    case "oneOf": {
      const held = lookupFixed(fixed, condition.field);
      if (held === undefined) return condition;
      return condition.values.some((v) => valuesEqual(v, held)) ? ALWAYS : NEVER;
    }
    case "present":
      return lookupFixed(fixed, condition.field) !== undefined ? ALWAYS : condition;
    case "and":
      return condAnd(givenCondition(fixed, condition.first), givenCondition(fixed, condition.second));
    case "or":
      return condOr(givenCondition(fixed, condition.first), givenCondition(fixed, condition.second));
    case "not":
      return condNot(givenCondition(fixed, condition.inner));
  }
}

/** `Kinds.withinCondition` (`Condition.lean`): context-enforced equality condition on an entity kind. */
export function withinCondition(
  kinds: Kinds,
  context: Scope,
  entityKind: EntityKind,
): Condition {
  const parts: Condition[] = [];
  for (const [kindName, id] of context) {
    const f = fieldOf(kinds, entityKind, kindName);
    if (f !== undefined) {
      parts.push(condEquals(f, id));
    }
  }
  return condAll(parts);
}

// --- Abstract Store protocol (`Condition.lean`) ---

/** `Store.sent`: condition weakened to the store's abilities. */
export function storeSent(store: ConditionStore, condition: Condition): Condition {
  return weakenCondition(store.abilities, condition);
}

/** `Store.read`: filter `entities` using `store.test` on the weakened condition (`Store.filter_read`). */
export function storeRead(
  store: ConditionStore,
  entities: readonly Query[],
  condition: Condition,
): Query[] {
  const sent = storeSent(store, condition);
  return entities.filter((e) => store.test(sent, e));
}

/** `Store.readParts`: evaluate each disjunctive part through `store.test` (`Store.filter_readParts`). */
export function storeReadParts(
  store: ConditionStore,
  entities: readonly Query[],
  condition: Condition,
): Query[] {
  const parts = conditionParts(condition).map((p) => storeSent(store, p));
  return entities.filter((e) => parts.some((p) => store.test(p, e)));
}

/** `Store.ofTests`: build a `ConditionStore` from primitive field tests (`Store.keeps_ofTests`). */
export function storeOfTests(
  abilities: ConditionAbilities,
  tests: StoreTests,
): ConditionStore {
  const evalCond = (c: Condition, e: Query): boolean => {
    switch (c.kind) {
      case "always":
        return true;
      case "never":
        return false;
      case "equals":
        return tests.equals(e, c.field, c.value);
      case "oneOf":
        return tests.oneOf(e, c.field, c.values);
      case "present":
        return tests.present(e, c.field);
      case "and":
        return evalCond(c.first, e) && evalCond(c.second, e);
      case "or":
        return evalCond(c.first, e) || evalCond(c.second, e);
      case "not":
        return !evalCond(c.inner, e);
    }
  };
  return { abilities, test: evalCond };
}

/** Exact reference store (`Store.exact`) supporting all abilities. */
export const EXACT_STORE: ConditionStore = {
  abilities: { oneOf: true, or: true, not: true },
  test: holdsCondition,
};
