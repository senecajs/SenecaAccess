// Condition normalisation (`Condition.normalize`) and polarity-aware SQL
// three-valued NULL compilation (`SqlCondition.ofCondition`, `SqlStore.toStore`)
// mirroring spec/SenecaAccess/Normalize.lean.
//
// Theorem citations (OPTIMISATION_MANIFEST.conditionNormalizeSqlNull):
//   - Condition.holds_normalize_iff
//   - Condition.WellNamed.normalize
//   - Condition.Sound.normalize, Condition.Exact.normalize
//   - Store.filter_read_normalize
//   - SqlCondition.not_holds_naive_not_of_none
//   - SqlCondition.eval3_compile, SqlCondition.eval3_ofCondition
//   - SqlCondition.holds_ofCondition_iff, SqlCondition.WellNamed.ofCondition
//   - SqlStore.keeps_toStore, SqlStore.filter_read_toStore

import {
  ALWAYS,
  NEVER,
  condAnd,
  condEquals,
  condNot,
  condOneOf,
  condOr,
  conditionConjuncts,
  conditionsEqual,
  type Condition,
  type ConditionStore,
} from "./condition.ts";
import { isFieldName, markField } from "./key.ts";
import { valuesEqual, type AccessValue, type Query } from "./value.ts";

// --- Part 1: Condition Normalisation (`Normalize.lean`) ---

function dedupValues(values: readonly AccessValue[]): AccessValue[] {
  const out: AccessValue[] = [];
  for (const v of values) {
    if (!out.some((w) => valuesEqual(w, v))) {
      out.push(v);
    }
  }
  return out;
}

function dedupConditions(conds: readonly Condition[]): Condition[] {
  const out: Condition[] = [];
  for (const c of conds) {
    if (!out.some((d) => conditionsEqual(d, c))) {
      out.push(c);
    }
  }
  return out;
}

/** `Condition.normOneOf`: dedup values, fold `[]` -> `never` and `[v]` -> `equals`. */
export function normOneOf(field: string, values: readonly AccessValue[]): Condition {
  const uniq = dedupValues(values);
  if (uniq.length === 0) return NEVER;
  if (uniq.length === 1) return condEquals(field, uniq[0]!);
  return condOneOf(field, uniq);
}

/** `Condition.hasContradiction`: detect contradictory conjunct pairs (`Normalize.lean`). */
export function hasContradiction(cs: readonly Condition[]): boolean {
  for (const c of cs) {
    if (c.kind === "never") return true;
    for (const d of cs) {
      if (d.kind === "not" && conditionsEqual(d.inner, c)) {
        return true;
      }
      if (c.kind === "equals") {
        if (d.kind === "equals" && d.field === c.field && !valuesEqual(d.value, c.value)) {
          return true;
        }
        if (d.kind === "not" && d.inner.kind === "present" && d.inner.field === c.field) {
          return true;
        }
        if (
          d.kind === "oneOf" &&
          d.field === c.field &&
          !d.values.some((w) => valuesEqual(w, c.value))
        ) {
          return true;
        }
      }
    }
  }
  return false;
}

function impliesPresent(cs: readonly Condition[], field: string): boolean {
  return cs.some(
    (c) =>
      (c.kind === "equals" && c.field === field) ||
      (c.kind === "oneOf" && c.field === field && c.values.length > 0),
  );
}

function dropRedundantPresent(cs: readonly Condition[]): Condition[] {
  return cs.filter((c) => !(c.kind === "present" && impliesPresent(cs, c.field)));
}

function mkAnd(cs: readonly Condition[]): Condition {
  if (cs.length === 0) return ALWAYS;
  if (cs.length === 1) return cs[0]!;
  let acc = cs[cs.length - 1]!;
  for (let i = cs.length - 2; i >= 0; i -= 1) {
    acc = condAnd(cs[i]!, acc);
  }
  return acc;
}

/** `Condition.normAnd`: flatten, dedup, fold contradictions to `never`, drop redundant `present`. */
export function normAnd(first: Condition, second: Condition): Condition {
  const flat = dedupConditions([...conditionConjuncts(first), ...conditionConjuncts(second)]);
  if (hasContradiction(flat)) return NEVER;
  return mkAnd(dropRedundantPresent(flat));
}

/** `Condition.disjuncts`: flatten `or`, dropping `never`. */
export function conditionDisjuncts(condition: Condition): Condition[] {
  switch (condition.kind) {
    case "or":
      return [...conditionDisjuncts(condition.first), ...conditionDisjuncts(condition.second)];
    case "never":
      return [];
    default:
      return [condition];
  }
}

/** `Condition.subsumes`: every conjunct of `s` appears structurally in `d`. */
export function subsumes(s: Condition, d: Condition): boolean {
  const dConjs = conditionConjuncts(d);
  return conditionConjuncts(s).every((c) => dConjs.some((dc) => conditionsEqual(dc, c)));
}

/**
 * `Condition.strictlySubsumes`: strictly fewer conjuncts and `subsumes(s, d)`
 * (prevents mutual drop of `a ∧ b` and `b ∧ a`).
 */
export function strictlySubsumes(s: Condition, d: Condition): boolean {
  return conditionConjuncts(s).length < conditionConjuncts(d).length && subsumes(s, d);
}

function dropStrictlySubsumed(ds: readonly Condition[]): Condition[] {
  return ds.filter((d) => !ds.some((s) => strictlySubsumes(s, d)));
}

function splitEquals(
  c: Condition,
): readonly [common: Condition[], field: string, value: AccessValue] | undefined {
  if (c.kind === "equals") {
    return [[], c.field, c.value];
  }
  if (c.kind === "and" && c.second.kind === "equals") {
    return [conditionConjuncts(c.first), c.second.field, c.second.value];
  }
  return undefined;
}

function conditionListsEqual(a: readonly Condition[], b: readonly Condition[]): boolean {
  return a.length === b.length && a.every((c, i) => conditionsEqual(c, b[i]!));
}

function collectGroup(
  common: readonly Condition[],
  field: string,
  ds: readonly Condition[],
): readonly [values: AccessValue[], remaining: Condition[]] {
  const values: AccessValue[] = [];
  const remaining: Condition[] = [];
  for (const d of ds) {
    const split = splitEquals(d);
    if (split !== undefined && split[1] === field && conditionListsEqual(split[0], common)) {
      values.push(split[2]);
    } else {
      remaining.push(d);
    }
  }
  return [values, remaining];
}

function mkGroup(
  common: readonly Condition[],
  field: string,
  values: readonly AccessValue[],
): Condition {
  const grouped = normOneOf(field, values);
  return common.length === 0 ? grouped : condAnd(mkAnd(common), grouped);
}

function groupOneOf(ds: readonly Condition[]): Condition[] {
  const out: Condition[] = [];
  let rest = [...ds];
  while (rest.length > 0) {
    const head = rest.shift()!;
    const split = splitEquals(head);
    if (split === undefined) {
      out.push(head);
      continue;
    }
    const [common, field, firstVal] = split;
    const [moreVals, remaining] = collectGroup(common, field, rest);
    out.push(mkGroup(common, field, [firstVal, ...moreVals]));
    rest = remaining;
  }
  return out;
}

function mkOr(ds: readonly Condition[]): Condition {
  if (ds.length === 0) return NEVER;
  if (ds.length === 1) return ds[0]!;
  let acc = ds[ds.length - 1]!;
  for (let i = ds.length - 2; i >= 0; i -= 1) {
    acc = condOr(ds[i]!, acc);
  }
  return acc;
}

/** `Condition.normOr`: flatten, dedup, absorb `always`, drop strictly subsumed, group into `oneOf`. */
export function normOr(first: Condition, second: Condition): Condition {
  const flat = dedupConditions([...conditionDisjuncts(first), ...conditionDisjuncts(second)]);
  if (flat.some((d) => d.kind === "always")) return ALWAYS;
  return mkOr(groupOneOf(dropStrictlySubsumed(flat)));
}

/** `Condition.normNot`: fold `not(always)`, `not(never)`, and double negation `not(not(c))`. */
export function normNot(inner: Condition): Condition {
  if (inner.kind === "always") return NEVER;
  if (inner.kind === "never") return ALWAYS;
  if (inner.kind === "not") return inner.inner;
  return condNot(inner);
}

/**
 * `Condition.normalize` (`Normalize.lean`): bottom-up equivalence-preserving
 * normaliser (`Condition.holds_normalize_iff`, `Condition.WellNamed.normalize`).
 */
export function normalizeCondition(condition: Condition): Condition {
  switch (condition.kind) {
    case "always":
    case "never":
    case "equals":
    case "present":
      return condition;
    case "oneOf":
      return normOneOf(condition.field, condition.values);
    case "and":
      return normAnd(normalizeCondition(condition.first), normalizeCondition(condition.second));
    case "or":
      return normOr(normalizeCondition(condition.first), normalizeCondition(condition.second));
    case "not":
      return normNot(normalizeCondition(condition.inner));
  }
}

// --- Part 2: SQL Three-Valued NULL Compilation (`Normalize.lean`) ---

/** Three-valued SQL Kleene logic: `true` = TRUE, `false` = FALSE, `undefined` = UNKNOWN (`NULL`). */
export type SqlVal = boolean | undefined;

export type SqlCondition =
  | { readonly kind: "true" }
  | { readonly kind: "false" }
  | { readonly kind: "eq"; readonly field: string; readonly value: AccessValue }
  | { readonly kind: "neq"; readonly field: string; readonly value: AccessValue }
  | { readonly kind: "inList"; readonly field: string; readonly values: readonly AccessValue[] }
  | { readonly kind: "notInList"; readonly field: string; readonly values: readonly AccessValue[] }
  | { readonly kind: "isNull"; readonly field: string }
  | { readonly kind: "isNotNull"; readonly field: string }
  | { readonly kind: "and"; readonly first: SqlCondition; readonly second: SqlCondition }
  | { readonly kind: "or"; readonly first: SqlCondition; readonly second: SqlCondition }
  | { readonly kind: "not"; readonly inner: SqlCondition };

export interface SqlStore {
  readonly testSql: (sql: SqlCondition, entity: Query) => boolean;
}

export const SQL_TRUE: SqlCondition = { kind: "true" };
export const SQL_FALSE: SqlCondition = { kind: "false" };

/** Kleene strong 3-valued AND (`false` dominates `UNKNOWN`). */
export function sqlAnd3(a: SqlVal, b: SqlVal): SqlVal {
  if (a === false || b === false) return false;
  if (a === true && b === true) return true;
  return undefined;
}

/** Kleene strong 3-valued OR (`true` dominates `UNKNOWN`). */
export function sqlOr3(a: SqlVal, b: SqlVal): SqlVal {
  if (a === true || b === true) return true;
  if (a === false && b === false) return false;
  return undefined;
}

/** Kleene strong 3-valued NOT. */
export function sqlNot3(a: SqlVal): SqlVal {
  return a === undefined ? undefined : !a;
}

/**
 * `SqlCondition.eval3` (`Normalize.lean`): exact SQL three-valued evaluation
 * where absent/`NULL` entity columns yield `undefined` (`UNKNOWN`) on value comparisons
 * and two-valued booleans on `isNull` / `isNotNull`.
 */
export function eval3SqlCondition(sql: SqlCondition, entity: Query): SqlVal {
  switch (sql.kind) {
    case "true":
      return true;
    case "false":
      return false;
    case "eq": {
      const actual = entity.get(markField(sql.field));
      if (actual === undefined) return undefined;
      return valuesEqual(actual, sql.value);
    }
    case "neq": {
      const actual = entity.get(markField(sql.field));
      if (actual === undefined) return undefined;
      return !valuesEqual(actual, sql.value);
    }
    case "inList": {
      const actual = entity.get(markField(sql.field));
      if (actual === undefined) return undefined;
      return sql.values.some((v) => valuesEqual(actual, v));
    }
    case "notInList": {
      const actual = entity.get(markField(sql.field));
      if (actual === undefined) return undefined;
      return !sql.values.some((v) => valuesEqual(actual, v));
    }
    case "isNull":
      return !entity.has(markField(sql.field));
    case "isNotNull":
      return entity.has(markField(sql.field));
    case "and":
      return sqlAnd3(eval3SqlCondition(sql.first, entity), eval3SqlCondition(sql.second, entity));
    case "or":
      return sqlOr3(eval3SqlCondition(sql.first, entity), eval3SqlCondition(sql.second, entity));
    case "not":
      return sqlNot3(eval3SqlCondition(sql.inner, entity));
  }
}

/** `SqlCondition.holds`: SQL `WHERE` clause passes iff `eval3 === true`. */
export function holdsSqlCondition(sql: SqlCondition, entity: Query): boolean {
  return eval3SqlCondition(sql, entity) === true;
}

/** `SqlCondition.fields`: every column name referenced in `sql`. */
export function sqlConditionFields(sql: SqlCondition): string[] {
  switch (sql.kind) {
    case "true":
    case "false":
      return [];
    case "eq":
    case "neq":
    case "inList":
    case "notInList":
    case "isNull":
    case "isNotNull":
      return [sql.field];
    case "and":
    case "or":
      return [...sqlConditionFields(sql.first), ...sqlConditionFields(sql.second)];
    case "not":
      return sqlConditionFields(sql.inner);
  }
}

/** `SqlCondition.WellNamed`: every column name satisfies `isFieldName`. */
export function isSqlConditionWellNamed(sql: SqlCondition): boolean {
  return sqlConditionFields(sql).every(isFieldName);
}

/**
 * `SqlCondition.compile` (`Normalize.lean`): polarity-aware compilation emitting
 * explicit `IS NOT NULL` (positive) and `IS NULL OR !=` (negative) guards so
 * `eval3SqlCondition(sqlOfCondition(c), e)` is ALWAYS two-valued and identical
 * to `holdsCondition(c, e)` (`SqlCondition.eval3_compile`, `SqlCondition.holds_ofCondition_iff`).
 */
export function compileSqlCondition(pos: boolean, condition: Condition): SqlCondition {
  switch (condition.kind) {
    case "always":
      return pos ? SQL_TRUE : SQL_FALSE;
    case "never":
      return pos ? SQL_FALSE : SQL_TRUE;
    case "equals":
      return pos
        ? {
            kind: "and",
            first: { kind: "isNotNull", field: condition.field },
            second: { kind: "eq", field: condition.field, value: condition.value },
          }
        : {
            kind: "or",
            first: { kind: "isNull", field: condition.field },
            second: { kind: "neq", field: condition.field, value: condition.value },
          };
    case "oneOf":
      return pos
        ? {
            kind: "and",
            first: { kind: "isNotNull", field: condition.field },
            second: { kind: "inList", field: condition.field, values: condition.values },
          }
        : {
            kind: "or",
            first: { kind: "isNull", field: condition.field },
            second: { kind: "notInList", field: condition.field, values: condition.values },
          };
    case "present":
      return pos
        ? { kind: "isNotNull", field: condition.field }
        : { kind: "isNull", field: condition.field };
    case "and":
      return pos
        ? {
            kind: "and",
            first: compileSqlCondition(true, condition.first),
            second: compileSqlCondition(true, condition.second),
          }
        : {
            kind: "or",
            first: compileSqlCondition(false, condition.first),
            second: compileSqlCondition(false, condition.second),
          };
    case "or":
      return pos
        ? {
            kind: "or",
            first: compileSqlCondition(true, condition.first),
            second: compileSqlCondition(true, condition.second),
          }
        : {
            kind: "and",
            first: compileSqlCondition(false, condition.first),
            second: compileSqlCondition(false, condition.second),
          };
    case "not":
      return compileSqlCondition(!pos, condition.inner);
  }
}

/** `SqlCondition.ofCondition`: compile a `Condition` to NULL-safe SQL (`SqlCondition.holds_ofCondition_iff`). */
export function sqlOfCondition(condition: Condition): SqlCondition {
  return compileSqlCondition(true, condition);
}

/** `SqlStore.toStore` (`SqlStore.keeps_toStore`): lift a `SqlStore` into a `ConditionStore`. */
export function sqlStoreToStore(sqlStore: SqlStore): ConditionStore {
  return {
    abilities: { oneOf: true, or: true, not: true },
    test: (condition, entity) => sqlStore.testSql(sqlOfCondition(condition), entity),
  };
}

/** Exact reference SQL three-valued store (`SqlStore.exact`). */
export const EXACT_SQL_STORE: SqlStore = {
  testSql: holdsSqlCondition,
};
