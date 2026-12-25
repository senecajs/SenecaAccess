import test from "node:test";
import assert from "node:assert/strict";
import {
  EXACT_SQL_STORE,
  EXACT_STORE,
  NO_LIMITS,
  PLAIN,
  actor,
  actorEq,
  allowsEntityBounded,
  carried,
  condEquals,
  dedupById,
  directoryOfRecords,
  excluding,
  fastKeyedLimitedBounded,
  fastLimitedBounded,
  fastVisibleBounded,
  grant,
  hasStrictRank,
  hasUniqueIds,
  keyedReadGives,
  keysPlan,
  knownFromActing,
  limitedPlan,
  listingLimited,
  lookupActorMap,
  markField,
  mergeMany,
  mergeTwo,
  pageLoop,
  planPages,
  queryOf,
  sqlStoreToStore,
  takePassing,
  type EntityKind,
  type Identification,
  type Kinds,
  type Mirror,
  type Policy,
  type Scope,
  type StoreKeys,
} from "../src/index.ts";

test("Stage 6C: K-way ordered merge, type-tagged ID dedup, limitedPlan, and pageLoop (OptimisationExamples §9)", () => {
  const t1 = queryOf([["@id", "t1"], ["@org_id", "acme"], ["@assignee_id", "alice"]]);
  const t2 = queryOf([["@id", "t2"], ["@org_id", "acme"], ["@assignee_id", "bob"]]);
  const t3 = queryOf([["@id", "t3"], ["@org_id", "acme"], ["@assignee_id", "alice"]]);
  const t4 = queryOf([["@id", "t4"], ["@org_id", "acme"], ["@assignee_id", "alice"]]);
  const t5 = queryOf([["@id", "t5"], ["@org_id", "initech"], ["@assignee_id", "alice"]]);
  const allTasks = [t1, t2, t3, t4, t5];

  const rank = (e: typeof t1) => {
    const id = e.get(markField("id"));
    return id === "t1" ? 1 : id === "t2" ? 2 : id === "t3" ? 3 : id === "t4" ? 4 : id === "t5" ? 5 : 99;
  };
  assert.equal(hasStrictRank(rank, allTasks), true);
  assert.equal(hasUniqueIds(allTasks), true);

  const keys: StoreKeys = {
    indexes: [{ partition: ["org_id"] }, { partition: ["assignee_id"] }],
    required: ["id"],
  };
  const overlapClauses = [condEquals("org_id", "acme"), condEquals("assignee_id", "alice")];
  const reads = keysPlan(keys, overlapClauses);
  assert.ok(reads !== undefined);
  assert.equal(reads.length, 2);

  // Both branches match t1, t3, t4; mergeMany returns each entity ONCE in exact global rank order!
  const branches = reads.map((r) => allTasks.filter((e) => keyedReadGives(keys, EXACT_STORE, r, e)));
  const merged = mergeMany(rank, branches);
  assert.deepEqual(
    merged.map((e) => e.get("@id")),
    ["t1", "t2", "t3", "t4", "t5"],
  );
  assert.deepEqual(
    dedupById(merged).map((e) => e.get("@id")),
    ["t1", "t2", "t3", "t4", "t5"],
  );

  // Type-tagged ID dedup: text "1" and number 1 MUST remain distinct, and missing-id items stay!
  const idText1 = queryOf([["@id", "1"]]);
  const idNum1 = queryOf([["@id", 1]]);
  const idNoId1 = queryOf([["@x", "a"]]);
  const idNoId2 = queryOf([["@x", "b"]]);
  const deduped = dedupById([idText1, idNum1, idText1, idNoId1, idNoId2]);
  assert.equal(deduped.length, 4);
  assert.equal(deduped[0]!.get("@id"), "1");
  assert.equal(deduped[1]!.get("@id"), 1);

  // Early-stopping observability on `takePassing` and `pageLoop`!
  let checkCalls = 0;
  const check = (e: typeof t1) => {
    checkCalls++;
    return e.get("@assignee_id") === "alice";
  };
  const took0 = takePassing(check, 0, allTasks);
  assert.deepEqual(took0, []);
  assert.equal(checkCalls, 0);

  const lim = limitedPlan(rank, keys, EXACT_STORE, allTasks, reads, check, 2);
  assert.deepEqual(
    lim.map((e) => e.get("@id")),
    ["t1", "t3"],
  );
  assert.equal(checkCalls, 3, "takePassing must stop right after t3 without checking t4/t5");

  // `pageLoop` and `planPages` match `listingLimited`!
  const plain = listingLimited((e) => e.get("@assignee_id") === "alice", 2, allTasks);
  const looped = pageLoop(rank, keys, EXACT_STORE, allTasks, reads, (e) => e.get("@assignee_id") === "alice", 2, [2, 4, 5]);
  assert.deepEqual(
    looped.map((e) => e.get("@id")),
    plain.map((e) => e.get("@id")),
  );
  const pages = planPages(rank, keys, EXACT_STORE, allTasks, reads, (e) => e.get("@assignee_id") === "alice", 0, [2, 4, 5]);
  assert.deepEqual(
    pages.flat().map((e) => e.get("@id")),
    ["t1", "t3", "t4", "t5"],
  );

  // mergeTwo left tie-break
  const left = queryOf([["@id", "t1"], ["@src", "left"]]);
  const right = queryOf([["@id", "t1"], ["@src", "right"]]);
  assert.equal(mergeTwo(rank, [left], [right])[0]!.get("@src"), "left");
});

test("Stage 6C: switchable end-to-end FastPath master pipelines match plain check (OptimisationExamples §10)", () => {
  const kinds: Kinds = [
    { name: "user", sort: PLAIN },
    { name: "role", sort: PLAIN },
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id") },
  ];
  const taskKind: EntityKind = { carries: ["org", "project"], closed: false };
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const p1 = actor("project", "p1");
  const acmeEditor = actor("role", "acme_editor");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [p1, [["org_id", "acme"]]],
      [acmeEditor, [["org_id", "acme"]]],
    ]),
    [[alice, acmeEditor]],
  );

  const ownedMirrored = (a: typeof alice): Policy =>
    actorEq(a, acmeEditor)
      ? excluding(
          grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"]]]),
          [
            [["@confidential", true]],
            [["@project.archived", true]],
          ],
        )
      : grant([]);

  const archivedMirror: Mirror = {
    field: "_sa_proj_archived",
    record: "project",
    sourceField: "archived",
  };
  const p1Ctx: Scope = [["org", "acme"], ["project", "p1"]];
  const whoAlice: Identification = { user: alice };
  const loadTask = queryOf([["sys", "entity"], ["cmd", "load"], ["name", "task"]]);
  const actorFacts = queryOf([["@actor.user", "alice"]]);
  const knownTask = knownFromActing(loadTask, actorFacts);
  const appQuery = condEquals("assignee_id", "alice");
  const sqlStore = sqlStoreToStore(EXACT_SQL_STORE);

  const t1 = queryOf([
    ["@id", "t1"], ["@org_id", "acme"], ["@project_id", "p1"], ["@assignee_id", "alice"],
    ["@project.", true], ["@project.archived", false], ["@_sa_proj_archived", false],
  ]);
  const t2 = queryOf([
    ["@id", "t2"], ["@org_id", "acme"], ["@project_id", "p1"], ["@assignee_id", "alice"],
    ["@confidential", true], ["@project.", true], ["@project.archived", false], ["@_sa_proj_archived", false],
  ]);
  const t4 = queryOf([
    ["@id", "t4"], ["@org_id", "acme"], ["@project_id", "p1"], ["@assignee_id", "alice"],
    ["@project.", true], ["@project.archived", true], ["@_sa_proj_archived", true],
  ]);
  const t5 = queryOf([
    ["@id", "t5"], ["@org_id", "acme"], ["@project_id", "p1"], ["@assignee_id", "alice"],
    ["@project.", true], ["@project.archived", false], ["@_sa_proj_archived", false],
  ]);
  const tasks = [t1, t2, t4, t5];
  const rank = (e: typeof t1) => Number(String(e.get("@id")).slice(1));
  const assigneeKeys: StoreKeys = {
    indexes: [{ partition: ["assignee_id"] }],
    required: ["id"],
  };

  assert.equal(
    allowsEntityBounded(dir, kinds, ownedMirrored, NO_LIMITS, whoAlice, p1Ctx, taskKind, loadTask, actorFacts, t1),
    true,
  );

  const baseParams = {
    dir,
    kinds,
    owned: ownedMirrored,
    limits: NO_LIMITS,
    who: whoAlice,
    context: p1Ctx,
    entityKind: taskKind,
    known: knownTask,
    mirrors: [archivedMirror],
    appQuery,
    store: sqlStore,
    entities: tasks,
  };

  const visTrue = fastVisibleBounded({ ...baseParams, useFastPath: true });
  const visFalse = fastVisibleBounded({ ...baseParams, useFastPath: false });
  assert.deepEqual(visTrue.map((e) => e.get("@id")), ["t1", "t5"]);
  assert.deepEqual(visTrue.map((e) => e.get("@id")), visFalse.map((e) => e.get("@id")));

  const limTrue = fastLimitedBounded({ ...baseParams, useFastPath: true, limit: 1 });
  const limFalse = fastLimitedBounded({ ...baseParams, useFastPath: false, limit: 1 });
  assert.deepEqual(limTrue.map((e) => e.get("@id")), ["t1"]);
  assert.deepEqual(limTrue.map((e) => e.get("@id")), limFalse.map((e) => e.get("@id")));

  const keyedTrue = fastKeyedLimitedBounded({
    ...baseParams,
    useFastPath: true,
    rank,
    keys: assigneeKeys,
    limit: 1,
  });
  const keyedFalse = fastKeyedLimitedBounded({
    ...baseParams,
    useFastPath: false,
    rank,
    keys: assigneeKeys,
    limit: 1,
  });
  assert.deepEqual(keyedTrue.map((e) => e.get("@id")), ["t1"]);
  assert.deepEqual(keyedTrue.map((e) => e.get("@id")), keyedFalse.map((e) => e.get("@id")));

  // Unplannable keys gracefully fall back to plain check!
  const unplannableFallback = fastKeyedLimitedBounded({
    ...baseParams,
    useFastPath: true,
    rank,
    keys: { indexes: [{ partition: ["nonexistent"] }], required: ["id"] },
    limit: 2,
  });
  assert.deepEqual(unplannableFallback.map((e) => e.get("@id")), ["t1", "t5"]);
});
