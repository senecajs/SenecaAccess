import test from "node:test";
import assert from "node:assert/strict";
import {
  ALWAYS,
  EXACT_STORE,
  NEVER,
  PLAIN,
  actor,
  actorEq,
  carried,
  condAnd,
  condEquals,
  condOr,
  declaredConditionIn,
  directoryOfRecords,
  grant,
  holdsCondition,
  indexServeNeedsRequired,
  isKeyedRead,
  keysCanServe,
  keysKeyOf,
  keysList,
  keysListParts,
  keysListWithQuery,
  keysPlan,
  keysReadOf,
  keysSortKey,
  knownFromActing,
  lookupActorMap,
  markField,
  queryOf,
  rawStoreCountExact,
  rawStoreFilterRead,
  rawStoreLimitedExact,
  rawStoreRead,
  visibleIn,
  type EntityKind,
  type Kinds,
  type RawStore,
  type StoreKeys,
} from "../src/index.ts";

test("Stage 6A: Keyed index planning, sortKey prefix stop, non-keyable values, and sparse GSI safety (KeyedExamples.lean)", () => {
  const keys: StoreKeys = {
    indexes: [
      { partition: ["id"] },
      { partition: ["org", "project"], sort: ["status", "priority"] },
      { partition: ["assignee"], sort: ["due"] },
      { partition: ["archived"] },
    ],
    required: ["id", "status"],
    // DynamoDB-style keyable rule: booleans cannot be key attributes!
    keyable: (v) => typeof v === "string" || typeof v === "number",
  };

  // Empty partition never serves anything.
  assert.equal(keysCanServe(keys, { partition: [] }, condEquals("id", "t1")), false);

  // Boolean equality on `archived` is NOT keyable -> refused!
  assert.equal(keysReadOf(keys, condEquals("archived", true)), undefined);
  assert.equal(keysPlan(keys, [condEquals("archived", true)]), undefined);

  // Sparse GSI safety: `byAssignee` has sort `["due"]`, which is NOT in `required` ->
  // cannot serve `equals("assignee", "alice")` without fixing `due`!
  assert.equal(keysReadOf(keys, condEquals("assignee", "alice")), undefined);
  // Once `due` IS fixed, `byAssignee` CAN serve it!
  const dueRead = keysReadOf(
    keys,
    condAnd(condEquals("assignee", "alice"), condEquals("due", "2026-01-01")),
  );
  assert.ok(dueRead !== undefined);
  assert.equal(isKeyedRead(dueRead), true);
  assert.deepEqual(dueRead.key, [
    ["assignee", "alice"],
    ["due", "2026-01-01"],
  ]);

  // sortKey prefix stop: `priority` is fixed but `status` is NOT fixed -> sortKey stops at `status` (`[]`)!
  const projClause = condAnd(
    condAnd(condEquals("org", "acme"), condEquals("project", "p1")),
    condEquals("priority", 1),
  );
  assert.deepEqual(keysSortKey(keys, projClause, ["status", "priority"]), []);
  assert.deepEqual(keysKeyOf(keys, keys.indexes[1]!, projClause), [
    ["org", "acme"],
    ["project", "p1"],
  ]);
  // Because `status` is in `required` and `priority` IS fixed, index 1 CAN serve `projClause`
  // when `allowRequiredSort = true`, and is skipped when `allowRequiredSort = false`!
  assert.equal(indexServeNeedsRequired(keys, keys.indexes[1]!, projClause), true);
  assert.ok(keysReadOf(keys, projClause, true) !== undefined);
  assert.equal(keysReadOf(keys, projClause, false), undefined);

  // Empty clauses (`NEVER.parts = []`) -> zero-read plan `[]` (NOT `undefined`)!
  assert.deepEqual(keysPlan(keys, []), []);
  assert.deepEqual(keysListParts(keys, EXACT_STORE, [], NEVER, () => true), []);
  // `ALWAYS` -> refused (`undefined`).
  assert.equal(keysPlan(keys, [ALWAYS]), undefined);

  // Multi-clause plan & `keysList` match plain filter.
  const e1 = queryOf([["@id", "t1"], ["@org", "acme"], ["@project", "p1"], ["@status", "open"], ["@priority", 1]]);
  const e2 = queryOf([["@id", "t2"], ["@org", "acme"], ["@project", "p1"], ["@status", "closed"], ["@priority", 2]]);
  const e3 = queryOf([["@id", "t3"], ["@org", "initech"], ["@project", "x1"], ["@status", "open"], ["@priority", 1]]);
  const cond = condOr(
    condAnd(
      condEquals("org", "acme"),
      condAnd(condEquals("project", "p1"), condAnd(condEquals("status", "open"), condEquals("priority", 1))),
    ),
    condEquals("id", "t3"),
  );
  const check = (e: typeof e1) => holdsCondition(cond, e);
  const listed = keysListParts(keys, EXACT_STORE, [e1, e2, e3], cond, check);
  assert.deepEqual(
    listed?.map((e) => e.get(markField("id"))),
    ["t1", "t3"],
  );
});

test("Stage 6A: keysListWithQuery plans cross-org app query on assignee_id index (OptimisationExamples §3)", () => {
  const kinds: Kinds = [
    { name: "user", sort: PLAIN },
    { name: "role", sort: PLAIN },
    { name: "org", sort: carried("org_id") },
  ];
  const taskKind: EntityKind = { carries: ["org"], closed: false };
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const acmeEditor = actor("role", "acme_editor");
  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [acmeEditor, [["org_id", "acme"]]],
    ]),
    [[alice, acmeEditor]],
  );
  const owned = (t: typeof alice) =>
    actorEq(t, acmeEditor)
      ? grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"]]])
      : grant([]);

  const loadTask = queryOf([["sys", "entity"], ["cmd", "load"], ["name", "task"]]);
  const actorFacts = queryOf([["@actor.user", "alice"]]);
  const knownTask = knownFromActing(loadTask, actorFacts);
  const accessCond = declaredConditionIn(dir, kinds, owned, alice, [], taskKind, knownTask, []);
  const appQuery = condEquals("assignee_id", "alice");

  const assigneeKeys: StoreKeys = {
    indexes: [{ partition: ["assignee_id"] }],
    required: ["id"],
  };

  // Without appQuery, accessCond only fixes org_id -> refused!
  assert.equal(keysPlan(assigneeKeys, [accessCond]), undefined);

  const entities = [
    queryOf([["@id", "t1"], ["@org_id", "acme"], ["@assignee_id", "alice"]]),
    queryOf([["@id", "t2"], ["@org_id", "acme"], ["@assignee_id", "bob"]]),
    queryOf([["@id", "t3"], ["@org_id", "initech"], ["@assignee_id", "alice"]]),
  ];

  const plainCheck = (e: (typeof entities)[number]) =>
    visibleIn(dir, kinds, owned, alice, [], taskKind, loadTask, actorFacts, [e]).length === 1;

  const fast = keysListWithQuery(
    assigneeKeys,
    EXACT_STORE,
    entities,
    appQuery,
    accessCond,
    [],
    plainCheck,
  );
  const plain = visibleIn(
    dir,
    kinds,
    owned,
    alice,
    [],
    taskKind,
    loadTask,
    actorFacts,
    entities.filter((e) => holdsCondition(appQuery, e)),
  );
  assert.deepEqual(
    fast?.map((e) => e.get(markField("id"))),
    plain.map((e) => e.get(markField("id"))),
  );
  assert.deepEqual(
    fast?.map((e) => e.get(markField("id"))),
    ["t1"],
  );
});

test("Stage 6A: RawStore filters raw items before materializing Query (PagedPlan.lean)", () => {
  interface RawRow {
    readonly id: string;
    readonly org: string;
    readonly status: string;
  }

  let materializedIds: string[] = [];
  const rstore: RawStore<RawRow> = {
    abilities: EXACT_STORE.abilities,
    reading(row) {
      materializedIds.push(row.id);
      return queryOf([
        ["@id", row.id],
        ["@org", row.org],
        ["@status", row.status],
      ]);
    },
    test(cond, row) {
      // Evaluate directly on raw row without invoking `reading`!
      const q = queryOf([
        ["@id", row.id],
        ["@org", row.org],
        ["@status", row.status],
      ]);
      return holdsCondition(cond, q);
    },
  };

  const rows: RawRow[] = [
    { id: "r1", org: "acme", status: "open" },
    { id: "r2", org: "initech", status: "open" },
    { id: "r3", org: "acme", status: "closed" },
    { id: "r4", org: "acme", status: "open" },
  ];
  const cond = condAnd(condEquals("org", "acme"), condEquals("status", "open"));

  // rawStoreRead does NOT invoke reading at all!
  assert.deepEqual(
    rawStoreRead(rstore, rows, cond).map((r) => r.id),
    ["r1", "r4"],
  );
  assert.deepEqual(materializedIds, []);

  // rawStoreCountExact counts without materializing!
  assert.equal(rawStoreCountExact(rstore, rows, cond), 2);
  assert.deepEqual(materializedIds, []);

  // rawStoreLimitedExact materializes ONLY the `limit` kept rows!
  const lim = rawStoreLimitedExact(rstore, rows, cond, 1);
  assert.deepEqual(
    lim.map((e) => e.get(markField("id"))),
    ["r1"],
  );
  assert.deepEqual(materializedIds, ["r1"]);

  // rawStoreFilterRead materializes only matching rows then applies plain check!
  materializedIds = [];
  const filtered = rawStoreFilterRead(rstore, rows, cond, (e) => e.get("@id") === "r4");
  assert.deepEqual(
    filtered.map((e) => e.get(markField("id"))),
    ["r4"],
  );
  assert.deepEqual(materializedIds, ["r1", "r4"]);
});
