import test from "node:test";
import assert from "node:assert/strict";
import {
  GLOBAL_SCOPE_TOKEN,
  NO_LIMITS,
  PLAIN,
  actor,
  allowsEntityBounded,
  allowsSaveWithHelpers,
  areHelpersDisjointFromSave,
  areHelpersIndependent,
  areMirrorsWellNamed,
  carried,
  clearKey,
  condAnd,
  condEquals,
  condNot,
  condOneOf,
  condPresent,
  directoryOfRecords,
  entityScopeTokens,
  excluding,
  EXACT_SQL_STORE,
  flagCarries,
  grant,
  helperAdd,
  helperAddAll,
  helperCarries,
  helperExact,
  helperTokenFor,
  helperValueOf,
  holdsCondition,
  isFlagHelperValid,
  isHelperSelfIndependent,
  isMirrorSynced,
  isMirrorWellNamed,
  isMirroredConditionBoundedExact,
  keysCanServe,
  keysCarries,
  keysHolds,
  knownFromActing,
  lookupActorMap,
  makeExactTokenStore,
  markField,
  mirrorSourceKey,
  mirroredConditionBounded,
  pairScopeToken,
  queryOf,
  readTokens,
  requestScopeTokens,
  requestScopeTokensBounded,
  rewriteWithExactHelper,
  rewriteWithFlagHelper,
  scopeRepresentativeToken,
  sqlStoreToStore,
  storeRead,
  toStoreWithHelpers,
  valueTag,
  visibleBounded,
  writeAllFlagHelpers,
  writeAllHelpers,
  writeAllMirrors,
  writeFlagHelper,
  writeHelper,
  writeMirror,
  type EntityKind,
  type FlagHelper,
  type Helper,
  type Identification,
  type Kinds,
  type Mirror,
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
    [p1, [["org_id", "acme"]]],
    [acmeEditor, [["org_id", "acme"]]],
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

test("Stage 5B: FlagHelper write, Carries, validation, rewrite, and partition-key canServe (OptimisationExamples §6)", () => {
  const notConfFlag: FlagHelper = {
    name: "_sa_not_conf",
    flagValue: "yes",
    predicate: condNot(condEquals("confidential", true)),
  };
  const notConfWithAbsent: FlagHelper = {
    name: "_sa_not_conf_explicit",
    flagValue: "yes",
    absentValue: "no",
    predicate: condNot(condEquals("confidential", true)),
  };

  assert.equal(isFlagHelperValid(notConfFlag), true);
  assert.equal(isFlagHelperValid(notConfWithAbsent), true);
  // Self-referencing flag is invalid.
  assert.equal(
    isFlagHelperValid({
      name: "_sa_self",
      flagValue: "yes",
      predicate: condEquals("_sa_self", "yes"),
    }),
    false,
  );
  // absentValue === flagValue is invalid.
  assert.equal(
    isFlagHelperValid({
      name: "_sa_bad",
      flagValue: "yes",
      absentValue: "yes",
      predicate: condEquals("status", "open"),
    }),
    false,
  );

  // t1 has NO @confidential (missing -> not(equals("confidential", true)) is TRUE!)
  const t1 = writeAllFlagHelpers(
    [notConfFlag, notConfWithAbsent],
    queryOf([
      ["@id", "t1"],
      ["@org_id", "acme"],
      ["@_sa_not_conf", "spoofed_bad"],
    ]),
  );
  // t2 has @confidential = true (excluded -> flag cleared / absentValue="no")
  const t2 = writeAllFlagHelpers(
    [notConfFlag, notConfWithAbsent],
    queryOf([
      ["@id", "t2"],
      ["@org_id", "acme"],
      ["@confidential", true],
      ["@_sa_not_conf", "yes"], // client spoofed "yes"!
    ]),
  );
  // t3 has @confidential = false
  const t3 = writeAllFlagHelpers(
    [notConfFlag, notConfWithAbsent],
    queryOf([
      ["@id", "t3"],
      ["@org_id", "acme"],
      ["@confidential", false],
    ]),
  );

  assert.equal(t1.get(markField("_sa_not_conf")), "yes");
  assert.equal(t2.get(markField("_sa_not_conf")), undefined);
  assert.equal(t2.get(markField("_sa_not_conf_explicit")), "no");
  assert.equal(t3.get(markField("_sa_not_conf")), "yes");

  const tasks = [t1, t2, t3];
  for (const e of tasks) {
    assert.equal(flagCarries(notConfFlag, e), true);
    assert.equal(flagCarries(notConfWithAbsent, e), true);
  }

  // FlagHelper.rewrite turns an unindexable exclusion into a direct partition-key lookup!
  const flagKeys: StoreKeys = {
    indexes: [{ partition: ["_sa_not_conf"] }],
    required: ["id"],
  };
  const rewritten = rewriteWithFlagHelper(notConfFlag, notConfFlag.predicate);
  assert.deepEqual(rewritten, condEquals("_sa_not_conf", "yes"));
  assert.equal(keysCanServe(flagKeys, { partition: ["_sa_not_conf"] }, notConfFlag.predicate), false);
  assert.equal(keysCanServe(flagKeys, { partition: ["_sa_not_conf"] }, rewritten), true);

  // Nested rewrite inside compound condition preserves exact semantics across all tasks.
  const compound = condAnd(condEquals("org_id", "acme"), notConfFlag.predicate);
  const rewrittenCompound = rewriteWithFlagHelper(notConfFlag, compound);
  assert.deepEqual(
    rewrittenCompound,
    condAnd(condEquals("org_id", "acme"), condEquals("_sa_not_conf", "yes")),
  );
  for (const e of tasks) {
    assert.equal(holdsCondition(rewrittenCompound, e), holdsCondition(compound, e));
  }

  // writeFlagHelper with explicit absentValue override
  const overridden = writeFlagHelper(notConfFlag, t2, "blocked");
  assert.equal(overridden.get(markField("_sa_not_conf")), "blocked");
  assert.equal(flagCarries(notConfFlag, overridden), true);
});

test("Stage 5B: multi-valued scope tokens prune unrelated global roles and match visibleBounded (OptimisationExamples §7)", () => {
  assert.equal(valueTag("acme"), "t:acme");
  assert.equal(valueTag(42), "n:42");
  assert.equal(valueTag(true), "b:true");
  assert.equal(pairScopeToken("org", "acme"), "org:t:acme");

  const initech = actor("org", "initech");
  const globNotesAdmin = actor("role", "global_notes_admin");
  const initechReader = actor("role", "initech_reader");

  const tokDir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [initech, []],
      [p1, [["org_id", "acme"]]],
      [acmeEditor, [["org_id", "acme"]]],
      [initechReader, [["org_id", "initech"]]],
      [globNotesAdmin, []],
    ]),
    [
      [alice, acmeEditor],
      [alice, initechReader],
      [alice, globNotesAdmin],
    ],
  );

  const tokOwned = (a: { kind: string; id: unknown }): Policy => {
    if (a.kind === "role" && a.id === "acme_editor") {
      return excluding(
        grant([
          [
            ["sys", "entity"],
            ["cmd", "load"],
            ["name", "task"],
          ],
        ]),
        [[["@confidential", true]]],
      );
    }
    if (a.kind === "role" && a.id === "initech_reader") {
      return grant([
        [
          ["sys", "entity"],
          ["cmd", "load"],
          ["name", "task"],
          ["@status", "open"],
        ],
      ]);
    }
    if (a.kind === "role" && a.id === "global_notes_admin") {
      // Global role (scope []) ONLY grants on name=note, NOT name=task!
      return grant([
        [
          ["sys", "entity"],
          ["cmd", "load"],
          ["name", "note"],
        ],
      ]);
    }
    return grant([]);
  };

  const loadTask = queryOf([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  const knownTask = knownFromActing(loadTask, actorFacts);

  assert.equal(scopeRepresentativeToken(kinds, taskKind, []), GLOBAL_SCOPE_TOKEN);
  assert.equal(
    scopeRepresentativeToken(kinds, taskKind, [["org", "acme"]]),
    pairScopeToken("org", "acme"),
  );

  // requestScopeTokens prunes global_notes_admin because its policy folds to NEVER on load task!
  const reqTokens = requestScopeTokens(
    tokDir,
    kinds,
    tokOwned,
    alice,
    taskKind,
    knownTask,
    [],
  );
  assert.equal(reqTokens.includes(GLOBAL_SCOPE_TOKEN), false);
  assert.equal(reqTokens.includes(pairScopeToken("org", "acme")), true);
  assert.equal(reqTokens.includes(pairScopeToken("org", "initech")), true);

  // Bounded variant also prunes org-scoped roles when Limits.guard matches the message!
  const reqTokensGuarded = requestScopeTokensBounded(
    tokDir,
    kinds,
    tokOwned,
    {
      guard: [[["sys", "entity"], ["cmd", "load"], ["name", "task"]]],
    },
    whoAlice,
    taskKind,
    knownTask,
    [],
  );
  assert.deepEqual(reqTokensGuarded, []);

  const e1 = queryOf([
    ["@id", "t1"],
    ["@org_id", "acme"],
    ["@project_id", "p1"],
    ["@status", "open"],
  ]);
  const e2 = queryOf([
    ["@id", "t2"],
    ["@org_id", "acme"],
    ["@project_id", "p1"],
    ["@confidential", true],
  ]);
  const e3 = queryOf([
    ["@id", "t3"],
    ["@org_id", "initech"],
    ["@status", "open"],
  ]);
  const eOtherOrg = queryOf([
    ["@id", "t4"],
    ["@org_id", "globex"],
    ["@status", "open"],
  ]);
  const all = [e1, e2, e3, eOtherOrg];

  assert.deepEqual(entityScopeTokens(kinds, taskKind, e1), [
    "*",
    "org:t:acme",
    "project:t:p1",
  ]);

  const tstore = makeExactTokenStore((e) => entityScopeTokens(kinds, taskKind, e));
  const candidates = readTokens(tstore, all, reqTokens);
  // eOtherOrg ("globex") is pruned at the store level!
  assert.deepEqual(
    candidates.map((e) => e.get("@id")),
    ["t1", "t2", "t3"],
  );

  // Post-filtering candidates with visibleBounded equals plain visibleBounded over all entities!
  const fastVisible = visibleBounded(
    tokDir,
    kinds,
    tokOwned,
    NO_LIMITS,
    whoAlice,
    [],
    taskKind,
    loadTask,
    actorFacts,
    candidates,
  );
  const plainVisible = visibleBounded(
    tokDir,
    kinds,
    tokOwned,
    NO_LIMITS,
    whoAlice,
    [],
    taskKind,
    loadTask,
    actorFacts,
    all,
  );
  assert.deepEqual(
    fastVisible.map((e) => e.get("@id")),
    plainVisible.map((e) => e.get("@id")),
  );
  assert.deepEqual(
    fastVisible.map((e) => e.get("@id")),
    ["t1", "t3"],
  );
});

test("Stage 5C: cross-record Mirror pushdown, exactness, save-side stamping, and stale-mirror counterexample (OptimisationExamples §8)", () => {
  const archivedMirror: Mirror = {
    field: "_sa_proj_archived",
    record: "project",
    sourceField: "archived",
  };

  assert.equal(mirrorSourceKey(archivedMirror), "@project.archived");
  assert.equal(isMirrorWellNamed(archivedMirror), true);
  assert.equal(areMirrorsWellNamed([archivedMirror]), true);
  assert.equal(
    isMirrorWellNamed({ field: "__bad", record: "project", sourceField: "archived" }),
    false,
  );

  const ownedMirrored = (a: { kind: string; id: unknown }): Policy => {
    if (a.kind === "role" && a.id === "acme_editor") {
      return excluding(
        grant([
          [
            ["sys", "entity"],
            ["cmd", "load"],
            ["name", "task"],
          ],
        ]),
        [
          [["@confidential", true]],
          [["@project.archived", true]],
        ],
      );
    }
    return grant([]);
  };

  const loadTask = queryOf([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  const knownTask = knownFromActing(loadTask, actorFacts);

  // Synced entities: t1 (open, archived=false), t2 (confidential=true), t4 (archived=true).
  const t1 = writeAllMirrors(
    [archivedMirror],
    queryOf([
      ["@id", "t1"],
      ["@org_id", "acme"],
      ["@project_id", "p1"],
      ["@status", "open"],
      ["@project.", true],
      ["@project.archived", false],
      ["@_sa_proj_archived", true], // spoofed by client -> overwritten to false!
    ]),
  );
  const t2 = writeMirror(
    archivedMirror,
    queryOf([
      ["@id", "t2"],
      ["@org_id", "acme"],
      ["@project_id", "p1"],
      ["@confidential", true],
      ["@project.", true],
      ["@project.archived", false],
    ]),
    [["project", [["archived", false]]]],
  );
  const t4 = writeMirror(
    archivedMirror,
    queryOf([
      ["@id", "t4"],
      ["@org_id", "acme"],
      ["@project_id", "p1"],
      ["@status", "open"],
      ["@project.", true],
      ["@project.archived", true],
    ]),
    [["project", [["archived", true]]]],
  );
  const syncedTasks = [t1, t2, t4];

  assert.equal(t1.get(markField("_sa_proj_archived")), false);
  for (const e of syncedTasks) {
    assert.equal(isMirrorSynced(archivedMirror, e), true);
  }

  // Missing @project. record mark -> NOT synced even if values match!
  const missingRecordMark = queryOf([
    ["@id", "t_no_mark"],
    ["@org_id", "acme"],
    ["@project_id", "p1"],
    ["@project.archived", false],
    ["@_sa_proj_archived", false],
  ]);
  assert.equal(isMirrorSynced(archivedMirror, missingRecordMark), false);

  const mirCond = mirroredConditionBounded(
    dir,
    kinds,
    ownedMirrored,
    NO_LIMITS,
    whoAlice,
    p1Ctx,
    taskKind,
    knownTask,
    [],
    [archivedMirror],
  );

  // Under synced mirrors + ContextFixesPlaces, mirroredConditionBounded is EXACT!
  assert.equal(
    isMirroredConditionBoundedExact(
      dir,
      kinds,
      ownedMirrored,
      NO_LIMITS,
      whoAlice,
      p1Ctx,
      taskKind,
      knownTask,
      [],
      [archivedMirror],
    ),
    true,
  );

  // SQL store pushdown with mirCond excludes t4 (archived=true) and t2 (confidential=true) at the store level!
  const sqlRead = storeRead(sqlStoreToStore(EXACT_SQL_STORE), syncedTasks, mirCond);
  const plainVis = visibleBounded(
    dir,
    kinds,
    ownedMirrored,
    NO_LIMITS,
    whoAlice,
    p1Ctx,
    taskKind,
    loadTask,
    actorFacts,
    syncedTasks,
  );
  assert.deepEqual(
    sqlRead.map((e) => e.get("@id")),
    ["t1"],
  );
  assert.deepEqual(
    plainVis.map((e) => e.get("@id")),
    ["t1"],
  );

  // Stale mirror counterexample (OptimisationExamples §8):
  // @project.archived = true (excluded!) while @_sa_proj_archived = false (stale!).
  const tStale = queryOf([
    ["@id", "t_stale"],
    ["@org_id", "acme"],
    ["@project_id", "p1"],
    ["@status", "open"],
    ["@project.", true],
    ["@project.archived", true],
    ["@_sa_proj_archived", false],
  ]);
  assert.equal(isMirrorSynced(archivedMirror, tStale), false);
  // Stale mirrored condition would wrongly admit tStale...
  assert.equal(holdsCondition(mirCond, tStale), true);
  // ...whereas the plain check refuses it!
  assert.equal(
    allowsEntityBounded(
      dir,
      kinds,
      ownedMirrored,
      NO_LIMITS,
      whoAlice,
      p1Ctx,
      taskKind,
      loadTask,
      actorFacts,
      tStale,
    ),
    false,
  );
});
