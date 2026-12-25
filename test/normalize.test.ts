import test from "node:test";
import assert from "node:assert/strict";

import {
  ALWAYS,
  EXACT_SQL_STORE,
  NEVER,
  condAnd,
  condEquals,
  condNot,
  condOneOf,
  condOr,
  condPresent,
  conditionsEqual,
  eval3SqlCondition,
  holdsCondition,
  holdsSqlCondition,
  isConditionWellNamed,
  isSqlConditionWellNamed,
  normalizeCondition,
  queryOf,
  sqlAnd3,
  sqlNot3,
  sqlOfCondition,
  sqlOr3,
  sqlStoreToStore,
  storeRead,
  type Condition,
  type SqlCondition,
} from "../src/index.ts";

test("Condition.normalize: contradictions, redundant present, double negation, strict subsumption, and oneOf grouping (OptimisationExamples §1)", () => {
  // 1. Conflicting equalities fold to NEVER
  assert.equal(
    conditionsEqual(
      normalizeCondition(condAnd(condEquals("org", "acme"), condEquals("org", "initech"))),
      NEVER,
    ),
    true,
  );
  // Typed conflict: 1 vs "1"
  assert.equal(
    conditionsEqual(
      normalizeCondition(condAnd(condEquals("tier", 1), condEquals("tier", "1"))),
      NEVER,
    ),
    true,
  );
  // equals + not(present) folds to NEVER
  assert.equal(
    conditionsEqual(
      normalizeCondition(condAnd(condEquals("org", "acme"), condNot(condPresent("org")))),
      NEVER,
    ),
    true,
  );
  // equals + disjoint oneOf folds to NEVER
  assert.equal(
    conditionsEqual(
      normalizeCondition(condAnd(condEquals("status", "draft"), condOneOf("status", ["open", "closed"]))),
      NEVER,
    ),
    true,
  );
  // c && !c folds to NEVER
  assert.equal(
    conditionsEqual(
      normalizeCondition(condAnd(condPresent("owner"), condNot(condPresent("owner")))),
      NEVER,
    ),
    true,
  );

  // 2. Redundant present dropped when equals/non-empty oneOf implies it
  assert.equal(
    conditionsEqual(
      normalizeCondition(condAnd(condPresent("org"), condEquals("org", "acme"))),
      condEquals("org", "acme"),
    ),
    true,
  );

  // 3. Double negation & empty/singleton oneOf
  assert.equal(
    conditionsEqual(normalizeCondition(condNot(condNot(condEquals("org", "acme")))), condEquals("org", "acme")),
    true,
  );
  assert.equal(conditionsEqual(normalizeCondition(condOneOf("org", [])), NEVER), true);
  assert.equal(
    conditionsEqual(normalizeCondition(condOneOf("org", ["acme", "acme"])), condEquals("org", "acme")),
    true,
  );

  // 4. Strict subsumption: (a) || (a && b) -> a, while (a && b) || (b && a) does NOT drop both!
  const a = condEquals("org", "acme");
  const b = condEquals("project", "p1");
  assert.equal(conditionsEqual(normalizeCondition(condOr(a, condAnd(a, b))), a), true);
  const commOr = normalizeCondition(condOr(condAnd(a, b), condAnd(b, a)));
  assert.equal(holdsCondition(commOr, queryOf([["@org", "acme"], ["@project", "p1"]])), true);
  assert.equal(holdsCondition(commOr, queryOf([["@org", "acme"]])), false);

  // 5. Grouping sibling equalities into oneOf: (org=acme && project=p1) || (org=acme && project=p2)
  const grouped = normalizeCondition(
    condOr(
      condAnd(condEquals("org", "acme"), condEquals("project", "p1")),
      condAnd(condEquals("org", "acme"), condEquals("project", "p2")),
    ),
  );
  assert.equal(
    conditionsEqual(grouped, condAnd(condEquals("org", "acme"), condOneOf("project", ["p1", "p2"]))),
    true,
  );
  assert.equal(isConditionWellNamed(grouped), true);
});

test("SqlCondition: Kleene 3-valued NULL logic, naive NOT unsoundness, and exact polarity-aware sqlOfCondition (OptimisationExamples §3)", () => {
  // Kleene 3-valued truth table checks
  assert.equal(sqlAnd3(false, undefined), false);
  assert.equal(sqlAnd3(true, undefined), undefined);
  assert.equal(sqlOr3(true, undefined), true);
  assert.equal(sqlOr3(false, undefined), undefined);
  assert.equal(sqlNot3(undefined), undefined);

  // Entity with NULL/absent `@archived` column
  const missingArchived = queryOf([["@org", "acme"]]);
  const archivedFalse = queryOf([["@org", "acme"], ["@archived", false]]);
  const archivedTrue = queryOf([["@org", "acme"], ["@archived", true]]);

  // Demonstrate WHY naive `NOT (archived = true)` is unsound (`SqlCondition.not_holds_naive_not_of_none`):
  const naiveNot: SqlCondition = {
    kind: "not",
    inner: { kind: "eq", field: "archived", value: true },
  };
  assert.equal(eval3SqlCondition(naiveNot, missingArchived), undefined);
  assert.equal(holdsSqlCondition(naiveNot, missingArchived), false); // WRONG — drops NULL row!

  // Polarity-aware `sqlOfCondition` compiles `not(equals(archived, true))` to `IS NULL OR != true`:
  const cond: Condition = condAnd(
    condEquals("org", "acme"),
    condNot(condEquals("archived", true)),
  );
  const compiled = sqlOfCondition(cond);
  assert.equal(isSqlConditionWellNamed(compiled), true);

  for (const e of [missingArchived, archivedFalse, archivedTrue, queryOf([])]) {
    const eval3 = eval3SqlCondition(compiled, e);
    assert.notEqual(eval3, undefined, "sqlOfCondition must ALWAYS evaluate two-valued (never UNKNOWN)");
    assert.equal(eval3, holdsCondition(cond, e));
    assert.equal(holdsSqlCondition(compiled, e), holdsCondition(cond, e));
  }

  // Test complex nested negations, De Morgan, oneOf, notInList, present across NULL & typed rows!
  const complex = condAnd(
    condOr(condOneOf("status", ["open", 1]), condPresent("owner")),
    condNot(
      condAnd(
        condEquals("org", "acme"),
        condOr(condOneOf("tag", ["secret", "draft"]), condNot(condPresent("public"))),
      ),
    ),
  );
  const normComplex = normalizeCondition(complex);
  const sqlComplex = sqlOfCondition(normComplex);
  const sqlStore = sqlStoreToStore(EXACT_SQL_STORE);

  const pool = [
    queryOf([]),
    queryOf([["@status", "open"]]),
    queryOf([["@status", 1], ["@org", "acme"]]),
    queryOf([["@status", "1"], ["@org", "acme"], ["@public", true]]),
    queryOf([["@owner", "alice"], ["@org", "acme"], ["@public", true], ["@tag", "secret"]]),
    queryOf([["@owner", "alice"], ["@org", "acme"], ["@public", true], ["@tag", "ok"]]),
    queryOf([["@owner", "alice"], ["@org", "acme"], ["@public", false]]),
    queryOf([["@owner", "alice"], ["@org", "initech"]]),
  ];

  for (const e of pool) {
    const plain = holdsCondition(complex, e);
    assert.equal(holdsCondition(normComplex, e), plain);
    assert.equal(eval3SqlCondition(sqlComplex, e), plain);
  }
  assert.deepEqual(
    storeRead(sqlStore, pool, normComplex),
    pool.filter((e) => holdsCondition(complex, e)),
  );
  assert.equal(conditionsEqual(normalizeCondition(condOr(ALWAYS, condEquals("a", 1))), ALWAYS), true);
});
