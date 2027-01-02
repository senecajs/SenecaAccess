import test from "node:test";
import assert from "node:assert/strict";

import {
  EXACT_STORE,
  NEVER,
  NOTHING,
  PLAIN,
  actor,
  actorEq,
  allowsEntityBounded,
  appQueryToCondition,
  carried,
  completed,
  computeStaticProjectedFields,
  condEquals,
  conditionBounded,
  conditionWithQuery,
  conditionsEqual,
  directoryOfRecords,
  excluding,
  grant,
  holdsCondition,
  isConditionBoundedExact,
  isConditionWellNamed,
  knownFromActing,
  lookupActorMap,
  onlyKeys,
  placeValues,
  queryOf,
  requestFacts,
  staticBoundedKeys,
  storeRead,
  sufficientBounded,
  visibleBounded,
  type EntityKind,
  type Identification,
  type Kinds,
  type Limits,
} from "../src/index.ts";

test("Pushdown: conditionBounded, zero-read NEVER on frozen bound, exactness under ContextFixesPlaces, withQuery, and staticBoundedKeys (OptimisationExamples §4)", () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "team", sort: PLAIN, requires: ["org"] },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ];

  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const frozen = actor("project", "frozen");
  const x1 = actor("project", "x1");
  const eng = actor("team", "eng");
  const acmeEditor = actor("role", "acmeEditor");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [initech, []],
      [p1, [["org_id", "acme"]]],
      [frozen, [["org_id", "acme"]]],
      [x1, [["org_id", "initech"]]],
      [eng, [["org_id", "acme"]]],
      [acmeEditor, [["org_id", "acme"]]],
    ]),
    [[alice, eng], [eng, acmeEditor], [acmeEditor, acme]],
  );

  const taskKind: EntityKind = { carries: ["org", "project"] };
  const editorPol = excluding(
    grant([
      [["cmd", "load"]],
      [["cmd", "save"]],
    ]),
    [[["@archived", true]]],
  );
  const owned = (t: typeof alice) => (actorEq(t, acmeEditor) ? editorPol : NOTHING);
  const noWrites = excluding(grant([[]]), [[["cmd", "save"]]]);
  const limits: Limits = {
    bound: (t) => (actorEq(t, frozen) ? noWrites : undefined),
  };
  const who: Identification = { user: alice };

  const entities = [
    queryOf([["@id", "t1"], ["@org_id", "acme"], ["@project_id", "p1"], ["@archived", false], ["@status", "open"], ["@secret_note", "ignored"]]),
    queryOf([["@id", "t2"], ["@org_id", "acme"], ["@project_id", "p1"], ["@archived", true], ["@status", "open"], ["@secret_note", "ignored"]]),
    queryOf([["@id", "t3"], ["@org_id", "acme"], ["@project_id", "frozen"], ["@archived", false], ["@status", "closed"], ["@secret_note", "ignored"]]),
    queryOf([["@id", "t4"], ["@org_id", "initech"], ["@project_id", "x1"], ["@archived", false], ["@status", "open"], ["@secret_note", "ignored"]]),
  ];

  // 1. Frozen project save -> conditionBounded folds directly to NEVER (zero-read short-circuit!).
  const frozenCtx = [["project", "frozen"]] as const;
  const frozenActing = queryOf(requestFacts(placeValues(kinds, completed(dir, frozenCtx)), []));
  const saveMsg = queryOf([["cmd", "save"]]);
  const frozenSaveCond = conditionBounded(
    dir,
    kinds,
    owned,
    limits,
    who,
    frozenCtx,
    taskKind,
    knownFromActing(saveMsg, frozenActing),
  );
  assert.equal(conditionsEqual(frozenSaveCond, NEVER), true);
  assert.deepEqual(
    visibleBounded(dir, kinds, owned, limits, who, frozenCtx, taskKind, saveMsg, frozenActing, entities),
    [],
  );

  // 2. ContextFixesPlaces (`project = p1` completes `org = acme`) -> exact conditionBounded === sufficientBounded!
  const p1Ctx = [["project", "p1"]] as const;
  const p1Acting = queryOf(requestFacts(placeValues(kinds, completed(dir, p1Ctx)), []));
  const loadMsg = queryOf([["cmd", "load"]]);
  const p1Known = knownFromActing(loadMsg, p1Acting);

  assert.equal(isConditionBoundedExact(dir, kinds, owned, limits, who, p1Ctx, taskKind, p1Known), true);
  const cP1 = conditionBounded(dir, kinds, owned, limits, who, p1Ctx, taskKind, p1Known);
  const sP1 = sufficientBounded(dir, kinds, owned, limits, who, p1Ctx, taskKind, p1Known);
  assert.equal(isConditionWellNamed(cP1), true);
  assert.equal(conditionsEqual(cP1, sP1), true);
  assert.deepEqual(
    storeRead(EXACT_STORE, entities, cP1),
    visibleBounded(dir, kinds, owned, limits, who, p1Ctx, taskKind, loadMsg, p1Acting, entities),
  );

  // 3. Application query conjunction (`Condition.withQuery`):
  //    appQuery `{ status: "open" }` conjoins cleanly; contradictory `{ org_id: "initech" }` folds to NEVER!
  const appOpen = appQueryToCondition({ status: "open", sort$: { id: 1 } });
  assert.equal(appOpen.full, true);
  const withOpen = conditionWithQuery(appOpen.condition, cP1);
  assert.deepEqual(
    storeRead(EXACT_STORE, entities, withOpen).map((e) => e.get("@id")),
    ["t1"],
  );

  const appInitech = appQueryToCondition({ org_id: "initech" });
  assert.equal(conditionsEqual(conditionWithQuery(appInitech.condition, cP1), NEVER), true);

  // Non-scalar operator marks `full = false` while still extracting scalar equalities.
  const appOp = appQueryToCondition({ status: "open", score: { gt$: 10 } });
  assert.equal(appOp.full, false);
  assert.equal(conditionsEqual(appOp.condition, condEquals("status", "open")), true);

  // 4. Static column projection (`staticBoundedKeys`, `Directory.visibleBounded_onlyKeys_context`):
  const keys = staticBoundedKeys(dir, kinds, owned, limits, who, p1Ctx, taskKind);
  assert.ok(keys.includes("@org_id"));
  assert.ok(keys.includes("@project_id"));
  assert.ok(keys.includes("@archived"));
  assert.ok(!keys.includes("@secret_note"));

  const projFields = computeStaticProjectedFields(dir, kinds, owned, limits, who, p1Ctx, taskKind);
  assert.deepEqual(projFields?.sort(), ["archived", "org_id", "project_id"]);

  // Partial context (`org = acme`, project NOT fixed) returns undefined unless extraBoundKeys provided!
  const orgOnlyCtx = [["org", "acme"]] as const;
  assert.equal(
    computeStaticProjectedFields(dir, kinds, owned, limits, who, orgOnlyCtx, taskKind),
    undefined,
  );
  assert.ok(
    computeStaticProjectedFields(dir, kinds, owned, limits, who, orgOnlyCtx, taskKind, []) !== undefined,
  );

  // Verify `allowsEntityBounded` on projected entities matches full entities identically!
  for (const e of entities) {
    assert.equal(
      allowsEntityBounded(dir, kinds, owned, limits, who, p1Ctx, taskKind, loadMsg, p1Acting, onlyKeys(keys, e)),
      allowsEntityBounded(dir, kinds, owned, limits, who, p1Ctx, taskKind, loadMsg, p1Acting, e),
    );
  }

  // 5. Missing directory record for a context place -> placeBound returns NOTHING -> conditionBounded folds to NEVER!
  const ghostCtx = [["project", "ghost"]] as const;
  const ghostActing = queryOf(requestFacts(placeValues(kinds, completed(dir, ghostCtx)), []));
  const ghostCond = conditionBounded(
    dir,
    kinds,
    owned,
    limits,
    who,
    ghostCtx,
    taskKind,
    knownFromActing(loadMsg, ghostActing),
  );
  assert.equal(conditionsEqual(ghostCond, NEVER), true);
  for (const e of entities) {
    assert.equal(holdsCondition(ghostCond, e), false);
  }
});
