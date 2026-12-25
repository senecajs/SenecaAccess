import test from "node:test";
import assert from "node:assert/strict";

import {
  ALWAYS,
  EXACT_STORE,
  NEVER,
  STORE_PROFILES,
  abilitiesFromStoreProfile,
  allowsEntity,
  condAll,
  condAny,
  condEquals,
  condNot,
  condOfPair,
  condOneOf,
  condOr,
  condAnd,
  condPresent,
  conditionFixed,
  conditionParts,
  conditionShared,
  conditionsEqual,
  cutDerived,
  cutFields,
  cutRecords,
  excluding,
  fitsAbilities,
  givenCondition,
  grant,
  holdsCondition,
  isConditionWellNamed,
  isPlainCondition,
  onlyKeys,
  ownFieldsOfKeys,
  policyReads,
  queryOf,
  simplifyCondition,
  storeRead,
  storeReadParts,
  weakenCondition,
  withinCondition,
  carried,
  PLAIN,
  type Condition,
  type ConditionAbilities,
  type Kinds,
} from "../src/index.ts";
import { STAR } from "../src/value.ts";

test("Reads: policyReads, onlyKeys, cutFields/cutDerived/cutRecords preserve entity answers (ReadsExamples.lean)", () => {
  const pol = excluding(
    grant([
      [["cmd", "load"], ["@org", "acme"], ["%tier", "pro"]],
    ]),
    [[["@parent.frozen", true]]],
  );

  const keys = policyReads(pol);
  assert.ok(keys.includes("@org"));
  assert.ok(keys.includes("%tier"));
  assert.ok(keys.includes("@parent.frozen"));
  assert.ok(keys.includes("@parent."));
  assert.ok(!keys.includes("cmd")); // message key, not entity key
  assert.deepEqual(ownFieldsOfKeys(keys), ["org"]);

  const msg = queryOf([["cmd", "load"]]);
  const act = queryOf([]);
  const fullEnt = queryOf([
    ["@org", "acme"],
    ["@title", "Extra ignored"],
    ["%tier", "pro"],
    ["%extra", 99],
    ["@parent.", true],
    ["@parent.frozen", false],
    ["@other.", true],
  ]);
  const cutEnt = onlyKeys(keys, fullEnt);
  assert.equal(allowsEntity(pol, msg, act, fullEnt), true);
  assert.equal(allowsEntity(pol, msg, act, cutEnt), true);

  // Cutting fields, derived, and records keeps only referenced facts.
  assert.deepEqual(
    cutFields(keys, [["org", "acme"], ["title", "x"]]),
    [["org", "acme"]],
  );
  assert.deepEqual(
    cutDerived(keys, [["tier", "pro"], ["extra", 99]]),
    [["tier", "pro"]],
  );
  assert.deepEqual(
    cutRecords(keys, [
      ["parent", [["frozen", false]]],
      ["other", [["x", 1]]],
    ]),
    [["parent", [["frozen", false]]]],
  );
});

test("Condition: holds, WellNamed, polarity-aware weaken across all 8 ability subsets, parts, shared, simplify, given (ConditionExamples.lean)", () => {
  const cond = condAnd(
    condOr(
      condAnd(condEquals("org", "acme"), condOneOf("status", ["open", 1])),
      condAnd(condEquals("org", "acme"), condPresent("owner")),
    ),
    condNot(condOr(condEquals("archived", true), condEquals("status", "1"))),
  );

  assert.equal(isConditionWellNamed(cond), true);
  assert.equal(isConditionWellNamed(condEquals("BadName", "x")), false);

  const entities = [
    queryOf([["@org", "acme"], ["@status", "open"], ["@archived", false]]),
    queryOf([["@org", "acme"], ["@status", 1]]), // missing @archived: not(equals(archived,true)) MUST hold!
    queryOf([["@org", "acme"], ["@status", "1"]]), // string "1" != number 1; excluded by not(status="1")
    queryOf([["@org", "acme"], ["@owner", "alice"], ["@archived", true]]), // excluded by archived=true
    queryOf([["@org", "acme"], ["@owner", "alice"]]), // allowed via second disjunct
    queryOf([["@org", "initech"], ["@owner", "alice"]]), // wrong org
    queryOf([]),
  ];

  // Test weaken across ALL 8 subsets of {oneOf, or, not} abilities!
  const allAbilities: ConditionAbilities[] = [];
  for (const oneOf of [false, true]) {
    for (const or of [false, true]) {
      for (const not of [false, true]) {
        allAbilities.push({ oneOf, or, not });
      }
    }
  }

  for (const ab of allAbilities) {
    const weak = weakenCondition(ab, cond);
    assert.equal(fitsAbilities(ab, weak), true);
    assert.equal(isConditionWellNamed(weak), true);
    for (const e of entities) {
      if (holdsCondition(cond, e)) {
        assert.equal(
          holdsCondition(weak, e),
          true,
          `weaken dropped an allowed entity for abilities=${JSON.stringify(ab)}`,
        );
      }
    }
    // Store.read + final check equals exact filter!
    const store = { abilities: ab, test: holdsCondition };
    const read = storeRead(store, entities, cond).filter((e) => holdsCondition(cond, e));
    const exact = entities.filter((e) => holdsCondition(cond, e));
    assert.deepEqual(read, exact);
  }

  // Condition.parts equivalence (`Condition.holds_iff_parts`)
  const parts = conditionParts(cond);
  assert.equal(parts.length, 2);
  for (const e of entities) {
    assert.equal(
      parts.some((p) => holdsCondition(p, e)),
      holdsCondition(cond, e),
    );
  }
  assert.deepEqual(storeReadParts(EXACT_STORE, entities, cond), entities.filter((e) => holdsCondition(cond, e)));

  // Condition.shared extracts `@org = acme` common to both disjuncts (`Condition.shared_weaker`)
  const shared = conditionShared(cond);
  assert.ok(conditionFixed(shared).some(([f, v]) => f === "org" && v === "acme"));
  for (const e of entities) {
    if (holdsCondition(cond, e)) {
      assert.equal(holdsCondition(shared, e), true);
    }
  }

  // Polarity-flip regression check: not(or(a, b)) with {not: true, or: false} MUST weaken to not(never) (always), NOT not(always) (never)!
  const negOr = condNot(condOr(condEquals("a", 1), condEquals("b", 2)));
  const weakNegOr = weakenCondition({ oneOf: false, or: false, not: true }, negOr);
  assert.equal(holdsCondition(weakNegOr, queryOf([])), true);

  // simplifyCondition & isPlainCondition
  const messy: Condition = condAnd(ALWAYS, condOr(NEVER, condNot(NEVER)));
  assert.equal(conditionsEqual(simplifyCondition(messy), ALWAYS), true);
  assert.equal(isPlainCondition(condEquals("org", "acme")), true);
  assert.equal(isPlainCondition(ALWAYS), false);

  // givenCondition uses first matching fixed value and folds equals/oneOf/present
  const given = simplifyCondition(
    givenCondition(
      [["org", "acme"], ["org", "initech"], ["status", 1]],
      condAnd(
        condEquals("org", "acme"),
        condAnd(condOneOf("status", ["1", 1]), condPresent("org")),
      ),
    ),
  );
  assert.equal(conditionsEqual(given, ALWAYS), true);

  const givenConflict = simplifyCondition(
    givenCondition([["status", "1"]], condEquals("status", 1)),
  );
  assert.equal(conditionsEqual(givenConflict, NEVER), true);

  // condOfPair with STAR -> present
  assert.equal(conditionsEqual(condOfPair("owner", STAR), condPresent("owner")), true);

  // withinCondition & STORE_PROFILES abilities mapping
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "team", sort: PLAIN },
  ];
  const wc = withinCondition(kinds, [["org", "acme"], ["team", "eng"]], { carries: ["org"] });
  assert.equal(holdsCondition(wc, queryOf([["@org_id", "acme"]])), true);
  assert.equal(holdsCondition(wc, queryOf([["@org_id", "initech"]])), false);

  assert.deepEqual(abilitiesFromStoreProfile(STORE_PROFILES.dynamoStore), {
    oneOf: true,
    or: false,
    not: false,
  });
  assert.deepEqual(abilitiesFromStoreProfile(STORE_PROFILES.postgresStore), {
    oneOf: true,
    or: true,
    not: true,
  });
  assert.equal(conditionsEqual(condAll([]), ALWAYS), true);
  assert.equal(conditionsEqual(condAny([]), NEVER), true);
});
