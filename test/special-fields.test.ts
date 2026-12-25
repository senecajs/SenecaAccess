import test from "node:test";
import assert from "node:assert/strict";
import {
  NO_LIMITS,
  PLAIN,
  actor,
  allowsSaveWithHelpers,
  areHelpersDisjointFromSave,
  areHelpersIndependent,
  carried,
  clearKey,
  condAnd,
  condEquals,
  condNot,
  condOneOf,
  condPresent,
  directoryOfRecords,
  grant,
  helperAdd,
  helperAddAll,
  helperCarries,
  helperExact,
  helperTokenFor,
  helperValueOf,
  holdsCondition,
  isHelperSelfIndependent,
  keysCanServe,
  keysCarries,
  keysHolds,
  lookupActorMap,
  markField,
  queryOf,
  rewriteWithExactHelper,
  toStoreWithHelpers,
  writeAllHelpers,
  writeHelper,
  type EntityKind,
  type Helper,
  type Identification,
  type Kinds,
  type Policy,
  type Save,
  type Scope,
  type StoreKeys,
} from "../src/index.ts";

// Shared fixture matching OptimisationExamples.lean §5-§6.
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
    [p1, [["org", "acme"]]],
    [acmeEditor, [["org", "acme"]]],
  ]),
  [[alice, acmeEditor]],
);

const owned = (a: { kind: string; id: unknown }): Policy => {
  if (a.kind === "role" && a.id === "acme_editor") {
    return grant([
      [
        ["sys", "entity"],
        ["cmd", "save"],
        ["name", "task"],
      ],
    ]);
  }
  return grant([]);
};

const whoAlice: Identification = { user: alice };
const p1Ctx: Scope = [
  ["org", "acme"],
  ["project", "p1"],
];
const saveTask = queryOf([
  ["sys", "entity"],
  ["cmd", "save"],
  ["name", "task"],
]);
const actorFacts = queryOf([["@actor.user", "alice"]]);

test("Stage 5A: save-side Helper overwrite, client-spoofing erasure, and Keys.required enforcement (OptimisationExamples §5)", () => {
  const orgStatusHelper: Helper = {
    name: "_sa_org_status",
    fields: ["org_id", "status"],
    token(vals) {
      if (typeof vals[0] === "string" && typeof vals[1] === "string") {
        return `${vals[0]}#${vals[1]}`;
      }
      return undefined;
    },
  };

  const assigneeKeys: StoreKeys = {
    indexes: [{ partition: ["assignee_id"] }, { partition: ["_sa_org_status"] }],
    required: ["id"],
  };

  assert.equal(isHelperSelfIndependent(orgStatusHelper), true);
  assert.equal(areHelpersIndependent([orgStatusHelper]), true);
  assert.equal(areHelpersDisjointFromSave(kinds, taskKind, [orgStatusHelper]), true);

  // Client sends SPOOFED @_sa_org_status = "fake"; toStoreWithHelpers overwrites it to "acme#open".
  const spoofedCreate: Save = {
    kind: "create",
    sent: queryOf([
      ["@id", "t_new"],
      ["@org_id", "acme"],
      ["@project_id", "p1"],
      ["@status", "open"],
      ["@_sa_org_status", "fake"],
    ]),
  };

  const stored = toStoreWithHelpers(
    dir,
    kinds,
    alice,
    p1Ctx,
    taskKind,
    [orgStatusHelper],
    spoofedCreate,
  );
  assert.equal(stored.get(markField("_sa_org_status")), "acme#open");
  assert.equal(helperExact(orgStatusHelper, stored), true);
  assert.equal(helperCarries(orgStatusHelper, stored), true);
  assert.equal(keysCarries(assigneeKeys, stored), true);
  assert.equal(keysHolds(assigneeKeys, { partition: ["_sa_org_status"] }, stored), true);
  assert.equal(
    allowsSaveWithHelpers(
      dir,
      kinds,
      owned,
      NO_LIMITS,
      () => undefined,
      assigneeKeys,
      [orgStatusHelper],
      whoAlice,
      p1Ctx,
      taskKind,
      saveTask,
      actorFacts,
      spoofedCreate,
    ),
    true,
  );

  // Client spoofs helper field when an input field is missing -> writeHelper CLEARS it!
  const missingInput = queryOf([
    ["@id", "t_missing_status"],
    ["@org_id", "acme"],
    ["@_sa_org_status", "spoofed_when_absent"],
  ]);
  const cleaned = writeHelper(orgStatusHelper, missingInput);
  assert.equal(cleaned.get(markField("_sa_org_status")), undefined);
  assert.equal(helperValueOf(orgStatusHelper, cleaned), undefined);
  assert.equal(helperExact(orgStatusHelper, cleaned), true);
  assert.equal(clearKey(stored, markField("_sa_org_status")).has(markField("_sa_org_status")), false);

  // Missing Keys.required ("id") MUST refuse save (Directory.not_allowsSaveWithHelpers_of_not_carries_keys).
  const missingIdCreate: Save = {
    kind: "create",
    sent: queryOf([
      ["@org_id", "acme"],
      ["@project_id", "p1"],
      ["@status", "open"],
    ]),
  };
  assert.equal(
    allowsSaveWithHelpers(
      dir,
      kinds,
      owned,
      NO_LIMITS,
      () => undefined,
      assigneeKeys,
      [orgStatusHelper],
      whoAlice,
      p1Ctx,
      taskKind,
      saveTask,
      actorFacts,
      missingIdCreate,
    ),
    false,
  );

  // Helper.add / Helper.addAll enrich a clause so an index on the helper field can serve it (Helper.canServe_add).
  const clause = condAnd(condEquals("org_id", "acme"), condEquals("status", "open"));
  assert.equal(helperTokenFor(orgStatusHelper, clause), "acme#open");
  assert.equal(keysCanServe(assigneeKeys, { partition: ["_sa_org_status"] }, clause), false);
  const enriched = helperAdd(orgStatusHelper, clause);
  assert.equal(keysCanServe(assigneeKeys, { partition: ["_sa_org_status"] }, enriched), true);
  assert.equal(holdsCondition(enriched, stored), holdsCondition(clause, stored));
  assert.equal(holdsCondition(helperAddAll([orgStatusHelper], clause), stored), true);

  // Independence & DisjointFromSave reject invalid helper declarations.
  const selfDep: Helper = { name: "_sa_loop", fields: ["_sa_loop"], token: (v) => v[0] };
  assert.equal(isHelperSelfIndependent(selfDep), false);
  assert.equal(areHelpersIndependent([selfDep]), false);
  assert.equal(areHelpersIndependent([orgStatusHelper, orgStatusHelper]), false);
  const chainA: Helper = { name: "_sa_a", fields: ["org_id"], token: (v) => v[0] };
  const chainB: Helper = { name: "_sa_b", fields: ["_sa_a"], token: (v) => v[0] };
  assert.equal(areHelpersIndependent([chainA, chainB]), false);

  const overwritesId: Helper = { name: "id", fields: ["status"], token: (v) => v[0] };
  const overwritesOwner: Helper = { name: "org_id", fields: ["status"], token: (v) => v[0] };
  const overwritesNaming: Helper = { name: "policy_id", fields: ["status"], token: (v) => v[0] };
  assert.equal(areHelpersDisjointFromSave(kinds, taskKind, [overwritesId]), false);
  assert.equal(areHelpersDisjointFromSave(kinds, taskKind, [overwritesOwner]), false);
  assert.equal(
    areHelpersDisjointFromSave(kinds, { closed: false, names: ["policy_id"] }, [overwritesNaming]),
    false,
  );
});

test("Stage 5A: exact/injective/total helper rewriting vs colliding/partial counterexamples (OptimisationExamples §6)", () => {
  const tierHelper: Helper = {
    name: "_sa_tier_tok",
    fields: ["tier"],
    injective: true,
    total: false, // only strings return a token
    token(vals) {
      return typeof vals[0] === "string" ? `T:${vals[0]}` : undefined;
    },
  };

  const totalTierHelper: Helper = {
    name: "_sa_tier_all",
    fields: ["tier"],
    injective: true,
    total: true,
    token(vals) {
      const v = vals[0];
      return `${typeof v}:${String(v)}`;
    },
  };

  // Colliding helper: maps both "std" and "secret" to "bucket1" -> NOT injective!
  const collidingHelper: Helper = {
    name: "_sa_bucket",
    fields: ["tier"],
    injective: false,
    token() {
      return "bucket1";
    },
  };

  const eStd = writeAllHelpers(
    [tierHelper, totalTierHelper, collidingHelper],
    queryOf([
      ["@id", "t1"],
      ["@tier", "std"],
    ]),
  );
  const eSecret = writeAllHelpers(
    [tierHelper, totalTierHelper, collidingHelper],
    queryOf([
      ["@id", "t2"],
      ["@tier", "secret"],
    ]),
  );
  const eNum = writeAllHelpers(
    [tierHelper, totalTierHelper, collidingHelper],
    queryOf([
      ["@id", "t3"],
      ["@tier", 7],
    ]),
  );
  const eAbsent = writeAllHelpers(
    [tierHelper, totalTierHelper, collidingHelper],
    queryOf([["@id", "t4"]]),
  );
  const all = [eStd, eSecret, eNum, eAbsent];

  // Injective helper rewrites equals, not(equals), oneOf, not(oneOf) preserving exact semantics.
  const condNotSecret = condNot(condEquals("tier", "secret"));
  const rwNotSecret = rewriteWithExactHelper(tierHelper, condNotSecret);
  assert.deepEqual(rwNotSecret, condNot(condEquals("_sa_tier_tok", "T:secret")));
  for (const e of all) {
    assert.equal(holdsCondition(rwNotSecret, e), holdsCondition(condNotSecret, e));
  }

  const condIn = condOneOf("tier", ["std", "vip"]);
  const rwIn = rewriteWithExactHelper(tierHelper, condIn);
  assert.deepEqual(rwIn, condOneOf("_sa_tier_tok", ["T:std", "T:vip"]));
  for (const e of all) {
    assert.equal(holdsCondition(rwIn, e), holdsCondition(condIn, e));
  }

  const condNotIn = condNot(condOneOf("tier", ["secret", "vip"]));
  const rwNotIn = rewriteWithExactHelper(tierHelper, condNotIn);
  assert.deepEqual(rwNotIn, condNot(condOneOf("_sa_tier_tok", ["T:secret", "T:vip"])));
  for (const e of all) {
    assert.equal(holdsCondition(rwNotIn, e), holdsCondition(condNotIn, e));
  }

  // Non-total helper MUST NOT rewrite present("tier") because eNum has @tier=7 but @_sa_tier_tok=none!
  const condPres = condPresent("tier");
  assert.deepEqual(rewriteWithExactHelper(tierHelper, condPres), condPres);
  assert.equal(holdsCondition(condPresent("_sa_tier_tok"), eNum), false);
  assert.equal(holdsCondition(condPres, eNum), true);

  // Total helper safely rewrites present("tier") -> present("_sa_tier_all").
  const rwPres = rewriteWithExactHelper(totalTierHelper, condPres);
  assert.deepEqual(rwPres, condPresent("_sa_tier_all"));
  for (const e of all) {
    assert.equal(holdsCondition(rwPres, e), holdsCondition(condPres, e));
  }

  // Colliding helper MUST NOT rewrite equals / not(equals) / oneOf!
  assert.deepEqual(rewriteWithExactHelper(collidingHelper, condNotSecret), condNotSecret);
  assert.deepEqual(rewriteWithExactHelper(collidingHelper, condIn), condIn);
  // Prove why: naive rewrite of not(equals("tier", "secret")) onto colliding bucket1 would FALSELY drop eStd!
  assert.equal(holdsCondition(condNotSecret, eStd), true);
  assert.equal(holdsCondition(condNot(condEquals("_sa_bucket", "bucket1")), eStd), false);
});
