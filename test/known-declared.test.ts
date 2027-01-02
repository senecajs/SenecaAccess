import test from "node:test";
import assert from "node:assert/strict";

import {
  ALWAYS,
  EXACT_STORE,
  NEVER,
  NOTHING,
  PLAIN,
  actor,
  actorEq,
  allowsEntity,
  allowsEntityIn,
  carried,
  completed,
  condEquals,
  condOr,
  conditionIn,
  conditionsEqual,
  declaredConditionIn,
  directoryOfRecords,
  excluding,
  grant,
  holdsCondition,
  holdsDeclaration,
  isConditionWellNamed,
  isPolicyCovered,
  isPolicyCoveredWith,
  knownFromActing,
  knownOfPassed,
  lookupActorMap,
  placeValues,
  policyCondition,
  policyDeclaredCondition,
  policyDeclaredSufficient,
  policySufficient,
  queryOf,
  requestFacts,
  storeRead,
  sufficientIn,
  union,
  visible,
  type Declaration,
  type EntityKind,
  type Kinds,
} from "../src/index.ts";

test("Known: Policy.condition, Policy.sufficient, passed once-records, and fail-closed exclusions (KnownExamples.lean)", () => {
  // Policy with message, actor, once-record (@org.plan), per-entity derived (%risk), and exclusion
  const pol = excluding(
    union(
      grant([[["cmd", "load"], ["@org_id", "acme"], ["@org.plan", "enterprise"]]]),
      grant([[["cmd", "load"], ["@org_id", "acme"], ["%risk", "low"]]]),
    ),
    [[["@archived", true]], [["@parent.locked", true]]],
  );

  // Case 1: once-record `org` passed with plan="enterprise"; `parent` NOT passed once.
  const knownEnt = knownOfPassed(
    queryOf([["cmd", "load"]]),
    [],
    [],
    [["org", [["plan", "enterprise"]]]],
  );
  const cond1 = policyCondition(pol, knownEnt);
  assert.equal(isConditionWellNamed(cond1), true);
  // Exclusion on `@parent.locked` is unread (not in once) -> compileExcluded returns ALWAYS in sound condition,
  // while `@archived = true` IS a field -> compiled as `not(equals(archived, true))`.
  assert.equal(isPolicyCovered(pol, knownEnt), false);

  const entities = [
    queryOf([["@org_id", "acme"], ["@archived", false], ["@org.", true], ["@org.plan", "enterprise"], ["@parent.", true], ["@parent.locked", false]]),
    queryOf([["@org_id", "acme"], ["@archived", true], ["@org.", true], ["@org.plan", "enterprise"], ["@parent.", true], ["@parent.locked", false]]),
    queryOf([["@org_id", "acme"], ["@archived", false], ["@org.", true], ["@org.plan", "enterprise"], ["@parent.", true], ["@parent.locked", true]]),
    queryOf([["@org_id", "initech"], ["@archived", false], ["@org.", true], ["@org.plan", "enterprise"], ["@parent.", true], ["@parent.locked", false]]),
    queryOf([["@org_id", "acme"], ["@archived", false], ["%risk", "low"], ["@org.", true], ["@org.plan", "enterprise"], ["@parent.", true], ["@parent.locked", false]]),
  ];

  // Store read + plain check equals plain visible identically!
  const read1 = storeRead(EXACT_STORE, entities, cond1).filter((e) =>
    allowsEntity(pol, knownEnt.message, knownEnt.actor, e),
  );
  const plain1 = visible(pol, knownEnt.message, knownEnt.actor, entities);
  assert.deepEqual(read1, plain1);

  // Case 2: wrong cmd ("save") folds Policy.condition directly to NEVER (zero-read short-circuit!).
  const knownSave = knownOfPassed(queryOf([["cmd", "save"]]), [], [], [["org", [["plan", "enterprise"]]]]);
  assert.equal(conditionsEqual(policyCondition(pol, knownSave), NEVER), true);

  // Case 3: covered policy -> policyCondition === policySufficient and exact!
  const coveredPol = excluding(
    grant([[["cmd", "load"], ["@org_id", "acme"]]]),
    [[["@archived", true]]],
  );
  assert.equal(isPolicyCovered(coveredPol, knownEnt), true);
  const cCov = policyCondition(coveredPol, knownEnt);
  const sCov = policySufficient(coveredPol, knownEnt);
  assert.equal(conditionsEqual(cCov, sCov), true);
  for (const e of entities) {
    assert.equal(
      holdsCondition(cCov, e),
      allowsEntity(coveredPol, knownEnt.message, knownEnt.actor, e),
    );
  }

  // Case 4: fail-closed exclusion on once-record with EMPTY fields still carries `@org.` mark!
  const emptyOrgPol = excluding(grant([[["cmd", "load"], ["@org_id", "acme"]]]), [[["@org.frozen", true]]]);
  const knownEmptyOrg = knownOfPassed(queryOf([["cmd", "load"]]), [], [], [["org", []]]);
  // `@org.` IS present so `@org.frozen` is NOT leftOut; exclusion does NOT bite!
  assert.equal(holdsCondition(policyCondition(emptyOrgPol, knownEmptyOrg), queryOf([["@org_id", "acme"]])), true);

  // Whereas a system key `$maintenance` absent from known IS leftOut -> exclusion DOES bite -> NEVER!
  const sysExclPol = excluding(grant([[["cmd", "load"], ["@org_id", "acme"]]]), [[["$maintenance", true]]]);
  assert.equal(conditionsEqual(policyCondition(sysExclPol, knownEmptyOrg), NEVER), true);
});

test("Declared: Declaration enriches grant conditions, preserves exclusions, and enables exactness when exactly=true (DeclaredExamples.lean)", () => {
  const pol = excluding(
    grant([[["cmd", "load"], ["%tier", "gold"]]]),
    [[["@archived", true]]],
  );

  // Exact declaration: `%tier = "gold" <-> @org_id = "acme" || @org_id = "globex"`
  const goldDecl: Declaration = {
    name: "tier",
    value: "gold",
    condition: condOr(condEquals("org_id", "acme"), condEquals("org_id", "globex")),
    exactly: true,
  };

  const known = knownOfPassed(queryOf([["cmd", "load"]]), [], []);
  assert.equal(isPolicyCovered(pol, known), false);
  assert.equal(isPolicyCoveredWith(pol, known, [goldDecl]), true);

  const dc = policyDeclaredCondition(pol, known, [goldDecl]);
  const ds = policyDeclaredSufficient(pol, known, [goldDecl]);
  assert.equal(conditionsEqual(dc, ds), true);

  const entities = [
    queryOf([["@org_id", "acme"], ["@archived", false], ["%tier", "gold"]]),
    queryOf([["@org_id", "globex"], ["@archived", true], ["%tier", "gold"]]),
    queryOf([["@org_id", "initech"], ["@archived", false], ["%tier", "silver"]]),
  ];
  for (const e of entities) {
    assert.equal(holdsDeclaration(goldDecl, e), true);
    assert.equal(holdsCondition(dc, e), allowsEntity(pol, known.message, known.actor, e));
  }

  // Declarations NEVER cover an excluded pattern mentioning a derived key!
  const exclDerivedPol = excluding(grant([[["cmd", "load"]]]), [[["%tier", "gold"]]]);
  assert.equal(isPolicyCoveredWith(exclDerivedPol, known, [goldDecl]), false);
  // Sound declaredCondition must NOT drop entities on excluded derived key -> ALWAYS!
  assert.equal(conditionsEqual(policyDeclaredCondition(exclDerivedPol, known, [goldDecl]), ALWAYS), true);
  // Sufficient declaredSufficient conservatively rejects -> NEVER!
  assert.equal(conditionsEqual(policyDeclaredSufficient(exclDerivedPol, known, [goldDecl]), NEVER), true);
});

test("Directory.conditionIn, sufficientIn, and declaredConditionIn match plain allowsEntityIn", () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const p1 = actor("project", "p1");
  const acmeRole = actor("role", "editor");
  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [p1, [["org_id", "acme"]]],
      [acmeRole, [["org_id", "acme"]]],
    ]),
    [[alice, acmeRole], [acmeRole, acme]],
  );
  const taskKind: EntityKind = { carries: ["org", "project"] };
  const owned = (t: typeof alice) =>
    actorEq(t, acmeRole)
      ? grant([[["cmd", "load"], ["%public", true]]])
      : NOTHING;

  const ctx = [["project", "p1"]] as const;
  const acting = queryOf(requestFacts(placeValues(kinds, completed(dir, ctx)), []));
  const msg = queryOf([["cmd", "load"]]);
  const known = knownFromActing(msg, acting);

  const publicDecl: Declaration = {
    name: "public",
    value: true,
    condition: condEquals("visibility", "public"),
    exactly: true,
  };

  const cIn = conditionIn(dir, kinds, owned, alice, ctx, taskKind, known);
  const sIn = sufficientIn(dir, kinds, owned, alice, ctx, taskKind, known);
  const dIn = declaredConditionIn(dir, kinds, owned, alice, ctx, taskKind, known, [publicDecl]);

  // Without declaration: sufficientIn is NEVER (derived %public is unread), conditionIn is within (org_id=acme & project_id=p1).
  assert.equal(conditionsEqual(sIn, NEVER), true);
  assert.equal(isConditionWellNamed(cIn), true);
  assert.equal(isConditionWellNamed(dIn), true);

  const ents = [
    queryOf([["@org_id", "acme"], ["@project_id", "p1"], ["@visibility", "public"], ["%public", true]]),
    queryOf([["@org_id", "acme"], ["@project_id", "p1"], ["@visibility", "private"], ["%public", false]]),
    queryOf([["@org_id", "initech"], ["@project_id", "x1"], ["@visibility", "public"], ["%public", true]]),
  ];
  for (const e of ents) {
    const plain = allowsEntityIn(dir, kinds, owned, alice, ctx, taskKind, msg, acting, e);
    if (plain) assert.equal(holdsCondition(cIn, e), true);
    assert.equal(holdsCondition(dIn, e), plain);
  }
});
