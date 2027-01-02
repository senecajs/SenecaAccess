import assert from "node:assert/strict";
import test from "node:test";
import {
  ALWAYS,
  AccessDeniedError,
  EXACT_STORE,
  NO_LIMITS,
  NOTHING,
  SenecaAccess,
  actor,
  actorEq,
  buildKeyedReadQuery,
  canPushExactPagination,
  carried,
  checkedFacts,
  comparatorFromSortQuery,
  compileDirectPushdown,
  compileDomainPushdown,
  condAll,
  condEquals,
  condNot,
  condOr,
  directoryOfRecords,
  excluding,
  fastKeyedLimitedBounded,
  fastLimitedBounded,
  fastVisibleBounded,
  grant,
  isFixedOnlyCondition,
  knownOfPassed,
  lookupActorMap,
  parseListPagination,
  queryOf,
  resolveStoreProfile,
  type AccessDomainConfig,
  type AccessRequestContext,
  type EntityKind,
  type EntitySpecialFieldsConfig,
  type FlagHelper,
  type Kinds,
  type Mirror,
  type Policy,
  type SenecaLike,
  type SenecaPriorHandler,
  type StoreKeys,
} from "../src/index.ts";

interface InspectableMockSeneca extends SenecaLike {
  readonly seenListQueries: Record<string, unknown>[];
  readonly listCallCount: () => number;
  call(msg: Record<string, unknown>): Promise<unknown>;
}

function createInspectableStore(
  rows: readonly Record<string, unknown>[],
  options?: {
    /** Simulate a store that does NOT honor `sort$` natively so we can test `isSortedBy` fallback. */
    readonly ignoreSort?: boolean;
    /** Simulate a projecting store that honors `fields$` natively. */
    readonly honorFields?: boolean;
    /** Optional predicate for custom `applyConditionToQuery` exact store queries. */
    readonly customFilter?: (row: Record<string, unknown>, q: Record<string, unknown>) => boolean;
  },
): InspectableMockSeneca {
  const seenListQueries: Record<string, unknown>[] = [];
  const handlers = new Map<string, SenecaPriorHandler[]>();

  const keyOf = (pat: string | Record<string, unknown>): string => {
    if (typeof pat === "string") {
      return pat
        .split(",")
        .map((s) => s.trim())
        .sort()
        .join(",");
    }
    return Object.entries(pat)
      .map(([k, v]) => `${k}:${String(v)}`)
      .sort()
      .join(",");
  };

  const baseList: SenecaPriorHandler = function baseList(msg, reply) {
    const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
    seenListQueries.push({ ...q });

    let out = rows.filter((row) => {
      if (options?.customFilter !== undefined && !options.customFilter(row, q)) {
        return false;
      }
      for (const [k, v] of Object.entries(q)) {
        if (k.endsWith("$")) continue;
        if (v !== null && typeof v === "object") {
          const op = v as Record<string, unknown>;
          if ("ne$" in op && row[k] === op["ne$"]) return false;
          continue;
        }
        if (row[k] !== v) return false;
      }
      return true;
    });

    if (!options?.ignoreSort && q["sort$"] !== undefined) {
      const cmp = comparatorFromSortQuery(q);
      if (cmp !== undefined) {
        out = [...out].sort(cmp);
      }
    }

    const rawSkip = q["skip$"];
    const rawLimit = q["limit$"];
    if (typeof rawSkip === "number" && Number.isInteger(rawSkip) && rawSkip >= 0) {
      out = out.slice(rawSkip);
    }
    if (typeof rawLimit === "number" && Number.isInteger(rawLimit) && rawLimit >= 0) {
      out = out.slice(0, rawLimit);
    }

    if (options?.honorFields && Array.isArray(q["fields$"])) {
      const keep = new Set<string>(["id", ...(q["fields$"] as string[])]);
      out = out.map((row) => {
        const copy: Record<string, unknown> = {};
        for (const [k, v] of Object.entries(row)) {
          if (keep.has(k)) copy[k] = v;
        }
        return copy;
      });
    } else {
      out = out.map((r) => ({ ...r }));
    }

    reply(null, out);
  };

  handlers.set(keyOf("sys:entity,cmd:list"), [baseList]);
  handlers.set(keyOf("sys:entity,cmd:load"), [
    function baseLoad(msg, reply) {
      const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
      const found = rows.find((r) => r["id"] === q["id"]);
      reply(null, found !== undefined ? { ...found } : null);
    },
  ]);

  const dispatch = (
    k: string,
    idx: number,
    msg: Record<string, unknown>,
    reply: (err: Error | null, res?: unknown) => void,
  ) => {
    const stack = handlers.get(k);
    if (stack === undefined || idx < 0 || idx >= stack.length) {
      return reply(new Error(`No handler for ${k}`));
    }
    const fn = stack[idx]!;
    const ctx: SenecaLike = {
      add: api.add,
      act: api.act,
      prior(pMsg, pReply) {
        dispatch(k, idx - 1, pMsg, pReply);
      },
    };
    fn.call(ctx, msg, reply, {});
  };

  const api: InspectableMockSeneca = {
    seenListQueries,
    listCallCount: () => seenListQueries.length,
    add(pat, fn) {
      const k = keyOf(pat);
      const stack = handlers.get(k) ?? [];
      stack.push(fn);
      handlers.set(k, stack);
      return api;
    },
    prior(_msg, reply) {
      reply(new Error("prior called outside action"));
    },
    act(msg, reply) {
      const k = keyOf({ sys: msg["sys"], cmd: msg["cmd"] });
      const stack = handlers.get(k) ?? [];
      dispatch(k, stack.length - 1, msg, reply);
    },
    call(msg) {
      return new Promise((resolve, reject) => {
        api.act!(msg, (err, res) => (err ? reject(err) : resolve(res)));
      });
    },
  };
  return api;
}

function makeMultiOrgDomain(
  specialFields?: EntitySpecialFieldsConfig,
): {
  readonly domain: AccessDomainConfig;
  readonly entityKind: EntityKind;
  readonly aliceCtx: AccessRequestContext;
} {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "team", sort: carried("team_id") },
    { name: "user", sort: carried("user_id") },
  ];
  const entityKind: EntityKind = {
    carries: ["org", "team"],
    closed: false,
  };
  const alice = actor("user", "alice");
  const orgA = actor("org", "a");
  const orgB = actor("org", "b");
  const orgC = actor("org", "c");
  const teamT0 = actor("team", "t0");
  const teamT1 = actor("team", "t1");
  const teamT2 = actor("team", "t2");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [orgA, []],
      [orgB, []],
      [orgC, []],
      [teamT0, []],
      [teamT1, []],
      [teamT2, []],
    ]),
    [
      [alice, orgA],
      [alice, orgB],
      [alice, teamT1],
    ],
  );

  const orgRead = (orgId: string): Policy =>
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", orgId]]]);
  const teamRead = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@team_id", "t1"]],
  ]);
  const domain: AccessDomainConfig = {
    directory: dir,
    kinds,
    entityKindFor: (msg) => (msg["name"] === "task" ? entityKind : undefined),
    ownedFor: () => (target) => {
      if (actorEq(target, orgA)) return orgRead("a");
      if (actorEq(target, orgB)) return orgRead("b");
      if (actorEq(target, teamT1)) return teamRead;
      return NOTHING;
    },
    limits: NO_LIMITS,
    ...(specialFields !== undefined ? { specialFieldsFor: () => specialFields } : {}),
  };
  const aliceCtx: AccessRequestContext = {
    origin: "identified",
    identification: { user: alice },
    context: [],
  };
  return { domain, entityKind, aliceCtx };
}

test("Stage 6D: 3-way skip$/limit$ pagination parity across plain, noKway, and withKway (domain & direct)", async () => {
  const rows: Record<string, unknown>[] = [
    { id: "d1", org_id: "x", priority: 1, title: "denied-1" },
    { id: "a1", org_id: "a", priority: 2, title: "allowed-1" },
    { id: "d2", org_id: "y", priority: 3, title: "denied-2" },
    { id: "a2", org_id: "a", priority: 4, title: "allowed-2" },
    { id: "d3", org_id: "z", priority: 5, title: "denied-3" },
    { id: "a3", org_id: "a", priority: 6, title: "allowed-3" },
    { id: "a4", org_id: "a", priority: 7, title: "allowed-4" },
  ];
  const directPol = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]],
  ]);

  const queries: Record<string, unknown>[] = [
    { limit$: 0 },
    { skip$: 0, limit$: 0 },
    { limit$: 1 },
    { limit$: 2 },
    { limit$: 10 },
    { skip$: 0 },
    { skip$: 1 },
    { skip$: 2 },
    { skip$: 10 },
    { skip$: 1, limit$: 2 },
    { skip$: 2, limit$: 2 },
    { skip$: 3, limit$: 5 },
    { sort$: { priority: -1 }, skip$: 1, limit$: 2 },
    { sort$: { priority: 1 }, skip$: 1, limit$: 2, fields$: ["title"] },
    { limit$: -1 }, // non-standard pagination falls back cleanly
    { skip$: 1.5 }, // non-standard pagination falls back cleanly
  ];

  const modes = [
    { label: "plain", fastPath: false, kway: false },
    { label: "noKway", fastPath: true, kway: false },
    { label: "withKway", fastPath: true, kway: true },
  ] as const;

  // Direct mode parity
  for (const q of queries) {
    const results: Record<string, unknown> = {};
    for (const mode of modes) {
      const s = createInspectableStore(rows, { honorFields: true });
      SenecaAccess.call(s, {
        fastPath: mode.fastPath,
        switches: { kwayPagedPlan: mode.kway },
        storeProfile: "memStore",
        policy: directPol,
      });
      results[mode.label] = await s.call({ sys: "entity", cmd: "list", name: "task", q });
      if (q["limit$"] === 0) {
        assert.equal(s.listCallCount(), 0, `limit$: 0 must do 0 prior calls (${mode.label})`);
      }
    }
    assert.deepEqual(results["noKway"], results["plain"], `direct noKway mismatch for ${JSON.stringify(q)}`);
    assert.deepEqual(results["withKway"], results["plain"], `direct withKway mismatch for ${JSON.stringify(q)}`);
  }

  // Verify { limit$: 1 } does NOT under-fill on leading denied row!
  const sCheck = createInspectableStore(rows);
  SenecaAccess.call(sCheck, { fastPath: false, policy: directPol });
  const firstOne = (await sCheck.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { limit$: 1 },
  })) as Record<string, unknown>[];
  assert.deepEqual(
    firstOne.map((r) => r["id"]),
    ["a1"],
  );

  // Verify limit$: 0 still enforces actorFields name_error on BOTH plain and fast paths
  for (const fastPath of [false, true]) {
    const sErr = createInspectableStore(rows);
    SenecaAccess.call(sErr, {
      fastPath,
      policy: directPol,
      resolveContext: () => ({
        origin: "identified",
        policy: directPol,
        actorFields: [["$bad", "x"]],
      }),
    });
    await assert.rejects(
      sErr.call({ sys: "entity", cmd: "list", name: "task", q: { limit$: 0 } }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "name_error",
    );
  }

  // Domain mode parity
  const { domain, aliceCtx } = makeMultiOrgDomain();
  const domainRows: Record<string, unknown>[] = [
    { id: "d1", org_id: "x", team_id: "t9", priority: 1, title: "denied" },
    { id: "a1", org_id: "a", team_id: "t0", priority: 2, title: "org-a-1" },
    { id: "b1", org_id: "b", team_id: "t0", priority: 3, title: "org-b-1" },
    { id: "d2", org_id: "y", team_id: "t9", priority: 4, title: "denied-2" },
    { id: "c1", org_id: "c", team_id: "t1", priority: 5, title: "team-t1" },
    { id: "a2", org_id: "a", team_id: "t0", priority: 6, title: "org-a-2" },
  ];
  for (const q of queries) {
    const results: Record<string, unknown> = {};
    for (const mode of modes) {
      const s = createInspectableStore(domainRows, { honorFields: true });
      SenecaAccess.call(s, {
        fastPath: mode.fastPath,
        switches: { kwayPagedPlan: mode.kway },
        storeProfile: "memStore",
        domain,
        resolveContext: () => aliceCtx,
      });
      results[mode.label] = await s.call({ sys: "entity", cmd: "list", name: "task", q });
    }
    assert.deepEqual(results["noKway"], results["plain"], `domain noKway mismatch for ${JSON.stringify(q)}`);
    assert.deepEqual(results["withKway"], results["plain"], `domain withKway mismatch for ${JSON.stringify(q)}`);
  }
});

test("Stage 6D: exact pagination pushdown gate (sentIsFixedOnly, storeQueryExact, FlagHelper, non-exact exclusion, native$)", async () => {
  const rows: Record<string, unknown>[] = [
    { id: "d1", org_id: "b", confidential: false, _sa_not_conf: "yes", title: "other-org" },
    { id: "d2", org_id: "a", confidential: true, title: "conf" },
    { id: "a1", org_id: "a", confidential: false, _sa_not_conf: "yes", title: "ok-1" },
    { id: "a2", org_id: "a", confidential: false, _sa_not_conf: "yes", title: "ok-2" },
    { id: "a3", org_id: "a", confidential: false, _sa_not_conf: "yes", title: "ok-3" },
  ];

  // 1. Fixed-only exact policy on memStore pushes org_id + skip$ + limit$ directly to prior!
  const fixedPol = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]],
  ]);
  const sExact = createInspectableStore(rows);
  SenecaAccess.call(sExact, {
    fastPath: true,
    storeProfile: "memStore",
    policy: fixedPol,
  });
  const resExact = (await sExact.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { skip$: 1, limit$: 2 },
  })) as Record<string, unknown>[];
  assert.deepEqual(
    resExact.map((r) => r["id"]),
    ["a1", "a2"],
  );
  assert.equal(sExact.seenListQueries[0]!["org_id"], "a");
  assert.equal(sExact.seenListQueries[0]!["skip$"], 1);
  assert.equal(sExact.seenListQueries[0]!["limit$"], 2);

  // 2. Non-fixed-only OR policy on memStore WITHOUT custom applyConditionToQuery MUST NOT push skip$/limit$!
  const orPol = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]],
    [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "b"]],
  ]);
  const sOrDefault = createInspectableStore(rows);
  SenecaAccess.call(sOrDefault, {
    fastPath: true,
    storeProfile: "memStore",
    policy: orPol,
    // Even if caller mistakenly passes storeQueryExact: true WITHOUT applyConditionToQuery,
    // canPushExactPagination refuses because default translator only pushes fixed equalities!
    storeQueryExact: true,
  });
  await sOrDefault.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { skip$: 1, limit$: 2 },
  });
  assert.equal(sOrDefault.seenListQueries[0]!["limit$"], undefined);
  assert.equal(sOrDefault.seenListQueries[0]!["skip$"], undefined);

  // 3. Same OR policy WITH custom applyConditionToQuery + storeQueryExact: true DOES push skip$/limit$!
  const sOrCustom = createInspectableStore(rows, {
    customFilter: (row, q) => {
      const orgs = q["$orgs"] as string[] | undefined;
      return orgs === undefined || orgs.includes(String(row["org_id"]));
    },
  });
  SenecaAccess.call(sOrCustom, {
    fastPath: true,
    storeProfile: "memStore",
    policy: orPol,
    storeQueryExact: true,
    applyConditionToQuery: (origQ) => ({ ...origQ, $orgs: ["a", "b"] }),
  });
  const resOrCustom = (await sOrCustom.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { skip$: 1, limit$: 2 },
  })) as Record<string, unknown>[];
  assert.deepEqual(
    resOrCustom.map((r) => r["id"]),
    ["d2", "a1"],
  );
  assert.equal(sOrCustom.seenListQueries[0]!["limit$"], 2);
  assert.equal(sOrCustom.seenListQueries[0]!["skip$"], 1);

  // 4. Exclusion policy (@org_id=a AND NOT @confidential=true):
  //    (a) Without backfilled FlagHelper: NOT fixed-only -> strips skip$/limit$ (never under-fills!)
  //    (b) With backfilled FlagHelper (_sa_not_conf): becomes fixed-only -> pushes skip$/limit$ exact-for-exact!
  const exclPol = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]]]),
    [[["@confidential", true]]],
  );
  const notConfFlag: FlagHelper = {
    name: "_sa_not_conf",
    flagValue: "yes",
    predicate: condNot(condEquals("confidential", true)),
  };
  const sNoFlag = createInspectableStore(rows);
  SenecaAccess.call(sNoFlag, { fastPath: true, storeProfile: "memStore", policy: exclPol });
  const resNoFlag = (await sNoFlag.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { limit$: 2 },
  })) as Record<string, unknown>[];
  assert.deepEqual(
    resNoFlag.map((r) => r["id"]),
    ["a1", "a2"],
  );
  assert.equal(sNoFlag.seenListQueries[0]!["limit$"], undefined);

  const sWithFlag = createInspectableStore(rows);
  SenecaAccess.call(sWithFlag, {
    fastPath: true,
    storeProfile: "memStore",
    policy: exclPol,
    specialFieldsFor: () => ({
      flags: [notConfFlag],
      isFlagBackfilled: () => true,
    }),
  });
  const resWithFlag = (await sWithFlag.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { limit$: 2 },
  })) as Record<string, unknown>[];
  assert.deepEqual(
    resWithFlag.map((r) => r["id"]),
    ["a1", "a2"],
  );
  assert.equal(sWithFlag.seenListQueries[0]!["_sa_not_conf"], "yes");
  assert.equal(sWithFlag.seenListQueries[0]!["limit$"], 2);

  // 5. `native$` directive disables exact pagination pushdown
  const sNative = createInspectableStore(rows);
  SenecaAccess.call(sNative, { fastPath: true, storeProfile: "memStore", policy: fixedPol });
  await sNative.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { native$: "SELECT * FROM task", limit$: 1 },
  });
  assert.equal(sNative.seenListQueries[0]!["limit$"], undefined);
});

test("Stage 6D: K-way KeyedRead merge on dynamoStore preserves sort-key ties, deduplicates overlapping branches & typed IDs, handles fields$/rankEntity/unsorted branches", async () => {
  const keys: StoreKeys = {
    keyable: (v) => typeof v === "string" || typeof v === "number",
    required: [],
    indexes: [{ partition: ["org_id"] }, { partition: ["team_id"] }],
  };
  const sf: EntitySpecialFieldsConfig = { keys };
  const { domain, aliceCtx } = makeMultiOrgDomain(sf);

  // Overlapping branches (`org_id = "a"` and `team_id = "t1"` share row `overlap`!),
  // distinct entities tying on `priority = 10` (`tie1`, `tie2`, `1`, `"1"`),
  // plus denied rows (`d1`, `d2`) and unsorted store behavior.
  const rows: Record<string, unknown>[] = [
    { id: "d1", org_id: "x", team_id: "t9", priority: 1, rank_score: 5, title: "denied" },
    { id: "tie2", org_id: "b", team_id: "t0", priority: 10, rank_score: 20, title: "tie-b" },
    { id: "tie1", org_id: "a", team_id: "t0", priority: 10, rank_score: 10, title: "tie-a" },
    { id: "overlap", org_id: "a", team_id: "t1", priority: 5, rank_score: 1, title: "in-both" },
    { id: 1, org_id: "a", team_id: "t0", priority: 10, rank_score: 15, title: "num-id" },
    { id: "1", org_id: "b", team_id: "t0", priority: 10, rank_score: 16, title: "str-id" },
    { id: "t1only", org_id: "c", team_id: "t1", priority: 20, rank_score: 30, title: "team-only" },
    { id: "d2", org_id: "z", team_id: "t8", priority: 2, rank_score: 2, title: "denied-2" },
  ];

  // 1. K-way merge with sort$: { priority: 1, id: 1 } and fields$: ["title"] on an unsorted store!
  const sDynamo = createInspectableStore(rows, { ignoreSort: true, honorFields: true });
  SenecaAccess.call(sDynamo, {
    fastPath: true,
    storeProfile: "dynamoStore",
    domain,
    resolveContext: () => aliceCtx,
  });
  const resDynamo = (await sDynamo.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { sort$: { priority: 1, id: 1 }, fields$: ["title"] },
  })) as Record<string, unknown>[];

  // Must dispatch 3 keyed reads (org_id="a", org_id="b", team_id="t1")!
  assert.equal(sDynamo.listCallCount(), 3);
  assert.equal(
    resDynamo.length,
    6,
    "All 6 distinct authorized entities (including priority=10 ties & typed IDs 1 vs '1') must be preserved",
  );
  // `overlap` must appear exactly ONCE (deduped across org_id="a" and team_id="t1")!
  assert.equal(resDynamo.filter((r) => r["id"] === "overlap").length, 1);
  // Both numeric 1 and string "1" must survive type-tagged ID dedup!
  assert.ok(resDynamo.some((r) => r["id"] === 1));
  assert.ok(resDynamo.some((r) => r["id"] === "1"));
  // Sorted by priority ascending: overlap (5), then four priority=10 ties, then t1only (20)
  assert.equal(resDynamo[0]!["id"], "overlap");
  assert.equal(resDynamo[5]!["id"], "t1only");
  // Output projected strictly to ["id", "title"] even though sort$ needed "priority" and auth needed "org_id"/"team_id"
  for (const r of resDynamo) {
    assert.deepEqual(Object.keys(r).sort(), ["id", "title"]);
  }

  // 2. K-way merge with opaque `rankEntity` + `fields$` + `skip$`/`limit$`
  const sRanked = createInspectableStore(rows, { ignoreSort: true, honorFields: true });
  SenecaAccess.call(sRanked, {
    fastPath: true,
    storeProfile: "dynamoStore",
    domain,
    resolveContext: () => aliceCtx,
    rankEntity: (ent) => Number((ent as Record<string, unknown>)["rank_score"] ?? 999),
  });
  const resRanked = (await sRanked.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { skip$: 1, limit$: 3, fields$: ["title"] },
  })) as Record<string, unknown>[];
  assert.equal(sRanked.listCallCount(), 3);
  // rank_score order: overlap(1), tie1(10), 1(15), "1"(16), tie2(20), t1only(30) -> slice(1,4) = [tie1, 1, "1"]
  assert.deepEqual(
    resRanked.map((r) => r["id"]),
    ["tie1", 1, "1"],
  );
  // `fields$` was stripped on branch queries so opaque rankEntity saw `rank_score`, then projected back!
  for (const q of sRanked.seenListQueries) {
    assert.equal(q["fields$"], undefined);
  }
  for (const r of resRanked) {
    assert.deepEqual(Object.keys(r).sort(), ["id", "title"]);
  }

  // 3. Operator conflict on origQ (`org_id: { ne$: "b" }`) falls back cleanly without clobbering origQ
  const sConflict = createInspectableStore(rows);
  SenecaAccess.call(sConflict, {
    fastPath: true,
    storeProfile: "dynamoStore",
    domain,
    resolveContext: () => aliceCtx,
  });
  const resConflict = (await sConflict.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { org_id: { ne$: "b" }, sort$: { priority: 1 } },
  })) as Record<string, unknown>[];
  assert.equal(sConflict.listCallCount(), 1, "conflicting operator query must fall back to single stream");
  assert.equal(resConflict.some((r) => r["org_id"] === "b"), false);
});

test("Stage 6D: strictKeyedStore refusal, sparse sort-key backfill guard, and early-stopping takePassing", async () => {
  // 1. Sparse sort key backfill guard (`isKeysRequiredBackfilled`)
  const sparseKeys: StoreKeys = {
    keyable: (v) => typeof v === "string" || typeof v === "number",
    required: ["priority"],
    indexes: [{ partition: ["org_id"], sort: ["priority"] }],
  };
  const pol = grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]]]);
  const dynamoProfile = resolveStoreProfile({ storeProfile: "dynamoStore" });

  // Without backfill oracle: unfixed sort key `priority` cannot be assumed present on legacy rows -> refused!
  const unbackfilled = compileDirectPushdown({
    policy: pol,
    message: new Map([["sys", "entity"], ["cmd", "load"], ["name", "task"]]),
    specialFields: { keys: sparseKeys },
    normalize: true,
    projectFields: false,
    store: dynamoProfile,
  });
  assert.equal(unbackfilled?.keyedPlanRefused, true);
  assert.equal(unbackfilled?.keyedPlan, undefined);

  // If `origQ` fixes `priority` itself, no backfill is needed -> planned cleanly!
  const fixedSort = compileDirectPushdown({
    policy: pol,
    message: new Map([["sys", "entity"], ["cmd", "load"], ["name", "task"]]),
    origQ: { priority: 5 },
    specialFields: { keys: sparseKeys },
    normalize: true,
    projectFields: false,
    store: dynamoProfile,
  });
  assert.equal(fixedSort?.keyedPlanRefused, false);
  assert.equal(fixedSort?.keyedPlan?.length, 1);

  // With `isKeysRequiredBackfilled: () => true`: unfixed sort key IS planned cleanly!
  const backfilled = compileDirectPushdown({
    policy: pol,
    message: new Map([["sys", "entity"], ["cmd", "load"], ["name", "task"]]),
    specialFields: { keys: sparseKeys, isKeysRequiredBackfilled: () => true },
    normalize: true,
    projectFields: false,
    store: dynamoProfile,
  });
  assert.equal(backfilled?.keyedPlanRefused, false);
  assert.equal(backfilled?.keyedPlan?.length, 1);

  // 2. strictKeyedStore: true refuses unplannable query with 0 prior calls; switch-off runs plain!
  const rows: Record<string, unknown>[] = [
    { id: "r1", org_id: "a", title: "legacy-missing-priority" },
  ];
  const sStrict = createInspectableStore(rows);
  SenecaAccess.call(sStrict, {
    fastPath: true,
    storeProfile: "dynamoStore",
    strictKeyedStore: true,
    policy: pol,
    specialFieldsFor: () => ({ keys: sparseKeys }),
  });
  await assert.rejects(
    sStrict.call({ sys: "entity", cmd: "list", name: "task", q: {} }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "keyed_plan_refused",
  );
  assert.equal(sStrict.listCallCount(), 0, "strictKeyedStore refusal must do 0 prior calls");

  const sSwitchOff = createInspectableStore(rows);
  SenecaAccess.call(sSwitchOff, {
    fastPath: true,
    switches: { kwayPagedPlan: false },
    storeProfile: "dynamoStore",
    strictKeyedStore: true,
    policy: pol,
    specialFieldsFor: () => ({ keys: sparseKeys }),
  });
  const resOff = (await sSwitchOff.call({ sys: "entity", cmd: "list", name: "task", q: {} })) as Record<
    string,
    unknown
  >[];
  assert.deepEqual(
    resOff.map((r) => r["id"]),
    ["r1"],
  );

  // 3. Early-stopping observability: 50 rows with { limit$: 2 } stops checking after 2 passing rows!
  const fiftyRows: Record<string, unknown>[] = [];
  for (let i = 0; i < 50; i++) {
    fiftyRows.push({ id: `e${i}`, org_id: i % 2 === 0 ? "b" : "a", idx: i });
  }
  for (const [boundsPushdown, expectedChecks] of [
    [false, 4], // e0 (denied), e1 (#1), e2 (denied), e3 (#2) -> stops at 4, NOT 50!
    [true, 2], // store pre-filters org_id="a" -> e1 (#1), e3 (#2) -> stops at 2, NOT 25!
  ] as const) {
    let derivedChecks = 0;
    const sEarly = createInspectableStore(fiftyRows);
    SenecaAccess.call(sEarly, {
      fastPath: true,
      switches: { boundsPushdown },
      policy: pol,
      resolveContext: () => ({
        origin: "identified",
        policy: pol,
        derivedFor: () => {
          derivedChecks++;
          return [];
        },
      }),
    });
    const earlyRes = (await sEarly.call({
      sys: "entity",
      cmd: "list",
      name: "task",
      q: { limit$: 2 },
    })) as Record<string, unknown>[];
    assert.deepEqual(
      earlyRes.map((r) => r["id"]),
      ["e1", "e3"],
    );
    assert.equal(derivedChecks, expectedChecks);
  }
});

test("Stage 6D fuzz (200 cases): 3-way parity across random multi-branch datasets, sort$ ties, skip$/limit$, fields$, memStore & dynamoStore", async () => {
  let seed = 0x5eed6d01;
  const nextRand = (): number => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed;
  };
  const pick = <T>(arr: readonly T[]): T => arr[nextRand() % arr.length]!;

  const sf: EntitySpecialFieldsConfig = {
    keys: {
      keyable: (v) => typeof v === "string" || typeof v === "number",
      required: [],
      indexes: [{ partition: ["org_id"] }, { partition: ["team_id"] }],
    },
  };
  const { domain, entityKind, aliceCtx } = makeMultiOrgDomain(sf);
  const orgPool = ["a", "b", "c", "x", "y"] as const;
  const teamPool = ["t0", "t1", "t2"] as const;
  const sortDirs = [1, -1] as const;

  for (let c = 0; c < 200; c++) {
    const n = 2 + (nextRand() % 14);
    const rows: Record<string, unknown>[] = [];
    for (let i = 0; i < n; i++) {
      rows.push({
        id: i % 5 === 0 ? i : `id_${i}`,
        org_id: pick(orgPool),
        team_id: pick(teamPool),
        priority: nextRand() % 5, // deliberate frequent ties!
        title: `t_${i}`,
      });
    }
    const dir = pick(sortDirs);
    const q: Record<string, unknown> = {
      sort$: { priority: dir, id: 1 }, // deterministic total order for exact array parity!
    };
    if (nextRand() % 2 === 0) q["skip$"] = nextRand() % 5;
    if (nextRand() % 2 === 0) q["limit$"] = nextRand() % 5;
    if (nextRand() % 2 === 0) q["fields$"] = ["title"];

    const run = async (opts: {
      fastPath: boolean;
      kway: boolean;
      profile: "memStore" | "dynamoStore";
    }) => {
      const s = createInspectableStore(rows, { honorFields: true });
      SenecaAccess.call(s, {
        fastPath: opts.fastPath,
        switches: { kwayPagedPlan: opts.kway },
        storeProfile: opts.profile,
        domain,
        resolveContext: () => aliceCtx,
      });
      return s.call({ sys: "entity", cmd: "list", name: "task", q });
    };

    const plain = await run({ fastPath: false, kway: false, profile: "memStore" });
    const noKway = await run({ fastPath: true, kway: false, profile: "memStore" });
    const memKway = await run({ fastPath: true, kway: true, profile: "memStore" });
    const dynKway = await run({ fastPath: true, kway: true, profile: "dynamoStore" });

    assert.deepEqual(noKway, plain, `case ${c}: noKway diverged for q=${JSON.stringify(q)}`);
    assert.deepEqual(memKway, plain, `case ${c}: memKway diverged for q=${JSON.stringify(q)}`);
    assert.deepEqual(dynKway, plain, `case ${c}: dynKway diverged for q=${JSON.stringify(q)}`);
  }

  // Sanity-check exported helpers directly
  assert.equal(isFixedOnlyCondition({ kind: "always" }), true);
  assert.equal(parseListPagination({ skip$: 2, limit$: 5 }).standard, true);
  assert.equal(parseListPagination({ skip$: -1 }).standard, false);
  const compiledNoProj = compileDomainPushdown({
    dir: domain.directory,
    kinds: domain.kinds,
    owned: domain.ownedFor(actor("user", "alice")),
    limits: NO_LIMITS,
    who: { user: actor("user", "alice") },
    context: [],
    entityKind,
    message: new Map([["sys", "entity"], ["cmd", "load"], ["name", "task"]]),
    acting: new Map(),
    specialFields: sf,
    normalize: true,
    projectFields: true,
    store: resolveStoreProfile({ storeProfile: "dynamoStore" }),
  });
  assert.ok(compiledNoProj !== undefined);
  assert.equal(compiledNoProj.keyedPlan?.length, 3);
  assert.equal(canPushExactPagination(compiledNoProj, { limit$: 2 }), false);
  // Without static projectedFields, buildKeyedReadQuery safely strips `fields$`.
  const bqStripped = buildKeyedReadQuery(
    { sort$: { priority: 1 }, fields$: ["title"], limit$: 2 },
    compiledNoProj.keyedPlan![0]!,
    compiledNoProj,
    resolveStoreProfile({ storeProfile: "dynamoStore" }).abilities,
    { extraRequiredFields: ["priority"] },
  );
  assert.equal(bqStripped["limit$"], undefined);
  assert.equal(bqStripped["fields$"], undefined);

  // With static projectedFields (`extraBoundKeys: []`), buildKeyedReadQuery merges `id`, auth fields & `priority`.
  const compiledWithProj = compileDomainPushdown({
    dir: domain.directory,
    kinds: domain.kinds,
    owned: domain.ownedFor(actor("user", "alice")),
    limits: NO_LIMITS,
    who: { user: actor("user", "alice") },
    context: [],
    entityKind,
    message: new Map([["sys", "entity"], ["cmd", "load"], ["name", "task"]]),
    acting: new Map(),
    extraBoundKeys: [],
    specialFields: sf,
    normalize: true,
    projectFields: true,
    store: resolveStoreProfile({ storeProfile: "dynamoStore" }),
  });
  assert.ok(compiledWithProj?.projectedFields !== undefined);
  const bqMerged = buildKeyedReadQuery(
    { sort$: { priority: 1 }, fields$: ["title"], limit$: 2 },
    compiledWithProj!.keyedPlan![0]!,
    compiledWithProj!,
    resolveStoreProfile({ storeProfile: "dynamoStore" }).abilities,
    { extraRequiredFields: ["priority"] },
  );
  assert.equal(bqMerged["limit$"], undefined);
  assert.ok(Array.isArray(bqMerged["fields$"]) && (bqMerged["fields$"] as string[]).includes("priority"));
});

test("Stage 6D regression: cross-branch tied sort$ preserves plain-path store order on pagination", async () => {
  const sf: EntitySpecialFieldsConfig = {
    keys: {
      keyable: (v) => typeof v === "string" || typeof v === "number",
      required: [],
      indexes: [{ partition: ["org_id"] }, { partition: ["team_id"] }],
    },
  };
  const { domain, aliceCtx } = makeMultiOrgDomain(sf);
  // Plain store order puts `b1` (org_id=b) BEFORE `a1` (org_id=a), both sharing priority=10.
  const rows: Record<string, unknown>[] = [
    { id: "b1", org_id: "b", team_id: "t0", priority: 10, title: "first-in-store" },
    { id: "a1", org_id: "a", team_id: "t0", priority: 10, title: "second-in-store" },
  ];

  const plainS = createInspectableStore(rows);
  SenecaAccess.call(plainS, {
    fastPath: false,
    storeProfile: "dynamoStore",
    domain,
    resolveContext: () => aliceCtx,
  });
  const dynS = createInspectableStore(rows);
  SenecaAccess.call(dynS, {
    fastPath: true,
    storeProfile: "dynamoStore",
    domain,
    resolveContext: () => aliceCtx,
  });

  const plainRes = (await plainS.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { sort$: { priority: 1 }, limit$: 1 },
  })) as Record<string, unknown>[];
  const dynRes = (await dynS.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { sort$: { priority: 1 }, limit$: 1 },
  })) as Record<string, unknown>[];

  assert.deepEqual(
    plainRes.map((r) => r["id"]),
    ["b1"],
  );
  assert.deepEqual(dynRes, plainRes);
});

test("Stage 6D regression: strictKeyedStore refuses non-standard pagination with zero prior calls", async () => {
  const sf: EntitySpecialFieldsConfig = {
    keys: {
      keyable: (v) => typeof v === "string" || typeof v === "number",
      required: [],
      indexes: [{ partition: ["org_id"] }, { partition: ["team_id"] }],
    },
  };
  const { domain, aliceCtx } = makeMultiOrgDomain(sf);
  const rows: Record<string, unknown>[] = [
    { id: "a1", org_id: "a", team_id: "t0", priority: 1 },
    { id: "b1", org_id: "b", team_id: "t0", priority: 2 },
  ];

  for (const badQ of [{ limit$: -1 }, { skip$: 1.5 }] as const) {
    const sStrict = createInspectableStore(rows);
    SenecaAccess.call(sStrict, {
      fastPath: true,
      storeProfile: "dynamoStore",
      strictKeyedStore: true,
      domain,
      resolveContext: () => aliceCtx,
    });
    await assert.rejects(
      sStrict.call({ sys: "entity", cmd: "list", name: "task", q: badQ }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "keyed_plan_refused",
    );
    assert.equal(
      sStrict.listCallCount(),
      0,
      `strictKeyedStore must do 0 prior calls for non-standard q=${JSON.stringify(badQ)}`,
    );
  }
});

test("Stage 6D regression: fastKeyedLimitedBounded checks Keys.Carries so legacy rows missing required sort key are never dropped", () => {
  const { domain, entityKind } = makeMultiOrgDomain();
  const alice = actor("user", "alice");
  const sparseKeys: StoreKeys = {
    keyable: (v) => typeof v === "string" || typeof v === "number",
    required: ["priority"],
    indexes: [{ partition: ["org_id"], sort: ["priority"] }],
  };
  const legacyEntity = queryOf(checkedFacts([["id", "legacy"], ["org_id", "a"], ["team_id", "t0"]], [], []));
  const fullEntity = queryOf(
    checkedFacts([["id", "full"], ["org_id", "a"], ["team_id", "t0"], ["priority", 5]], [], []),
  );
  const entities = [legacyEntity, fullEntity];
  const rank = (e: ReadonlyMap<string, unknown>) => (e.get("@id") === "legacy" ? 1 : 2);
  const msg = new Map<string, string>([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  const known = knownOfPassed(msg, [], [], []);

  const commonParams = {
    rank,
    keys: sparseKeys,
    dir: domain.directory,
    kinds: domain.kinds,
    owned: domain.ownedFor(alice),
    limits: NO_LIMITS,
    who: { user: alice },
    context: [["org", "a"]] as const,
    entityKind,
    known,
    appQuery: ALWAYS,
    store: EXACT_STORE,
    entities,
    limit: 5,
  };

  const plainOut = fastKeyedLimitedBounded({ ...commonParams, useFastPath: false });
  const fastOut = fastKeyedLimitedBounded({ ...commonParams, useFastPath: true });
  assert.deepEqual(
    plainOut.map((e) => e.get("@id")),
    ["legacy", "full"],
  );
  assert.deepEqual(fastOut, plainOut);
});

test("Stage 6D regression: exported master pipelines verify Mirror.Synced so stale mirrors never drop plain-allowed rows", () => {
  const { domain, entityKind } = makeMultiOrgDomain();
  const alice = actor("user", "alice");
  const orgA = actor("org", "a");
  const ownedWithProject = (target: ReturnType<typeof actor>): Policy =>
    actorEq(target, orgA)
      ? excluding(
          grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]]]),
          [[["@project.archived", true]]],
        )
      : NOTHING;
  const staleMirror: Mirror = {
    field: "_sa_proj_archived",
    record: "project",
    sourceField: "archived",
  };
  // Stale mirror: source `@project.archived` is false (allowed!), but stale `@_sa_proj_archived` is true!
  const staleEnt = queryOf(
    checkedFacts(
      [["id", "t1"], ["org_id", "a"], ["team_id", "t0"], ["_sa_proj_archived", true]],
      [["project", [["archived", false]]]],
      [],
    ),
  );
  const entities = [staleEnt];
  const rank = () => 1;
  const keys: StoreKeys = {
    keyable: (v) => typeof v === "string" || typeof v === "number",
    required: [],
    indexes: [{ partition: ["org_id"] }],
  };
  const msg = new Map<string, string>([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  const known = knownOfPassed(msg, [], [], []);
  const base = {
    dir: domain.directory,
    kinds: domain.kinds,
    owned: ownedWithProject,
    limits: NO_LIMITS,
    who: { user: alice },
    context: [["org", "a"]] as const,
    entityKind,
    known,
    mirrors: [staleMirror],
    appQuery: ALWAYS,
    store: EXACT_STORE,
    entities,
  };

  assert.deepEqual(
    fastVisibleBounded({ ...base, useFastPath: true }).map((e) => e.get("@id")),
    ["t1"],
  );
  assert.deepEqual(
    fastVisibleBounded({ ...base, useFastPath: true }),
    fastVisibleBounded({ ...base, useFastPath: false }),
  );
  assert.deepEqual(
    fastLimitedBounded({ ...base, limit: 5, useFastPath: true }),
    fastLimitedBounded({ ...base, limit: 5, useFastPath: false }),
  );
  assert.deepEqual(
    fastKeyedLimitedBounded({ ...base, rank, keys, limit: 5, useFastPath: true }),
    fastKeyedLimitedBounded({ ...base, rank, keys, limit: 5, useFastPath: false }),
  );
});

test("Stage 6D regression: stripping pagination preserves non-enumerable own query filters on plain and fast paths", async () => {
  const rows: Record<string, unknown>[] = [
    { id: "b1", org_id: "b", title: "other" },
    { id: "a1", org_id: "a", title: "target" },
  ];
  const openPol = grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"]]]);

  // Custom own-property-honoring store matching `Object.getOwnPropertyNames(q)`
  const makeOwnPropStore = () => {
    const seen: Record<string, unknown>[] = [];
    const handlers = new Map<string, SenecaPriorHandler[]>();
    handlers.set("cmd:list,sys:entity", [
      function baseList(msg, reply) {
        const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
        seen.push(q);
        const filtered = rows.filter((row) => {
          for (const key of Object.getOwnPropertyNames(q)) {
            if (key.endsWith("$")) continue;
            if (row[key] !== q[key]) return false;
          }
          return true;
        });
        const limit = typeof q["limit$"] === "number" ? q["limit$"] : undefined;
        reply(null, limit !== undefined ? filtered.slice(0, limit) : filtered);
      },
    ]);
    const dispatch = (
      k: string,
      idx: number,
      msg: Record<string, unknown>,
      reply: (err: Error | null, res?: unknown) => void,
    ) => {
      const fn = handlers.get(k)![idx]!;
      const ctx: SenecaLike = {
        add: api.add,
        act: api.act,
        prior: (pMsg, pReply) => dispatch(k, idx - 1, pMsg, pReply),
      };
      fn.call(ctx, msg, reply, {});
    };
    const api: SenecaLike & {
      call: (m: Record<string, unknown>) => Promise<unknown>;
      seen: Record<string, unknown>[];
    } = {
      seen,
      add(pat, fn) {
        const k =
          typeof pat === "string"
            ? pat.split(",").map((s) => s.trim()).sort().join(",")
            : Object.entries(pat).map(([a, b]) => `${a}:${String(b)}`).sort().join(",");
        const stack = handlers.get(k) ?? [];
        stack.push(fn);
        handlers.set(k, stack);
        return api;
      },
      prior(_m, r) {
        r(new Error("prior"));
      },
      act(msg, reply) {
        const k = `cmd:${String(msg["cmd"])},sys:${String(msg["sys"])}`;
        dispatch(k, handlers.get(k)!.length - 1, msg, reply);
      },
      call(msg) {
        return new Promise((res, rej) =>
          api.act!(msg, (e, v) => (e ? rej(e) : res(v))),
        );
      },
    };
    return api;
  };

  const q: Record<string, unknown> = { limit$: 1 };
  Object.defineProperty(q, "org_id", { value: "a", enumerable: false, configurable: true });

  for (const fastPath of [false, true]) {
    const s = makeOwnPropStore();
    SenecaAccess.call(s, { fastPath, policy: openPol });
    const res = (await s.call({ sys: "entity", cmd: "list", name: "task", q })) as Record<
      string,
      unknown
    >[];
    assert.deepEqual(
      res.map((r) => r["id"]),
      ["a1"],
      `non-enumerable org_id='a' filter must be preserved under fastPath=${String(fastPath)}`,
    );
  }

  // Frozen query with `fields$` and `limit$` must not throw TypeError during query translation!
  const frozenQ = Object.freeze({ fields$: ["org_id"], limit$: 1 });
  const frozenPlain = createInspectableStore(rows, { honorFields: true });
  SenecaAccess.call(frozenPlain, { fastPath: false, policy: openPol });
  const frozenFast = createInspectableStore(rows, { honorFields: true });
  SenecaAccess.call(frozenFast, { fastPath: true, storeProfile: "memStore", policy: openPol });
  const fpRes = await frozenPlain.call({ sys: "entity", cmd: "list", name: "task", q: frozenQ });
  const ffRes = await frozenFast.call({ sys: "entity", cmd: "list", name: "task", q: frozenQ });
  assert.deepEqual(ffRes, fpRes);

  // Null-prototype query with a valid field named `constructor` (exists on Object.prototype!)
  // must still insert `constructor: "good"` as an own property before exact pagination!
  const protoRows: Record<string, unknown>[] = [
    { id: "denied", constructor: "bad" },
    { id: "allowed", constructor: "good" },
  ];
  const ctorPol = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@constructor", "good"]],
  ]);
  const nullProtoQ = Object.assign(Object.create(null) as Record<string, unknown>, { limit$: 1 });
  const pPlain = createInspectableStore(protoRows);
  SenecaAccess.call(pPlain, { fastPath: false, storeProfile: "memStore", policy: ctorPol });
  const pFast = createInspectableStore(protoRows);
  SenecaAccess.call(pFast, { fastPath: true, storeProfile: "memStore", policy: ctorPol });
  const pPlainRes = (await pPlain.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: nullProtoQ,
  })) as Record<string, unknown>[];
  const pFastRes = (await pFast.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: nullProtoQ,
  })) as Record<string, unknown>[];
  assert.deepEqual(
    pPlainRes.map((r) => r["id"]),
    ["allowed"],
  );
  assert.deepEqual(pFastRes, pPlainRes);
  assert.equal(Object.hasOwn(pFast.seenListQueries[0]!, "constructor"), true);
  assert.equal(pFast.seenListQueries[0]!["constructor"], "good");
});

test("Stage 6D regression: fastKeyedLimitedBounded bounds disjunctive clause expansion before planning", () => {
  const { domain, entityKind } = makeMultiOrgDomain();
  const alice = actor("user", "alice");
  // 18 independent OR conjuncts -> 2^18 = 262,144 clauses if expanded eagerly!
  const disjuncts = [];
  const entFields: Array<[string, number | string]> = [
    ["id", "e1"],
    ["org_id", "a"],
    ["team_id", "t0"],
  ];
  for (let i = 0; i < 18; i++) {
    disjuncts.push(condOr(condEquals(`f_${i}`, 1), condEquals(`g_${i}`, 1)));
    entFields.push([`f_${i}`, 1]);
  }
  const bigAppQuery = condAll(disjuncts);
  const ent = queryOf(checkedFacts(entFields, [], []));
  const unservedKeys: StoreKeys = {
    keyable: (v) => typeof v === "string" || typeof v === "number",
    required: [],
    indexes: [{ partition: ["unserved_pk"] }],
  };
  const msg = new Map<string, string>([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  const known = knownOfPassed(msg, [], [], []);
  const t0 = performance.now();
  const fastOut = fastKeyedLimitedBounded({
    useFastPath: true,
    rank: () => 1,
    keys: unservedKeys,
    dir: domain.directory,
    kinds: domain.kinds,
    owned: domain.ownedFor(alice),
    limits: NO_LIMITS,
    who: { user: alice },
    context: [["org", "a"]],
    entityKind,
    known,
    appQuery: bigAppQuery,
    store: EXACT_STORE,
    entities: [ent],
    limit: 5,
  });
  const elapsedMs = performance.now() - t0;
  assert.deepEqual(
    fastOut.map((e) => e.get("@id")),
    ["e1"],
  );
  assert.ok(elapsedMs < 200, `Expected bounded fallback in <200ms, took ${elapsedMs.toFixed(1)}ms`);
});

test("Stage 6D regression: exported master pipelines verify Known.Of when known.records disagrees with entity records", () => {
  const { domain, entityKind } = makeMultiOrgDomain();
  const alice = actor("user", "alice");
  const orgA = actor("org", "a");
  const ownedWithProject = (target: ReturnType<typeof actor>): Policy =>
    actorEq(target, orgA)
      ? grant([
          [
            ["sys", "entity"],
            ["cmd", "load"],
            ["name", "task"],
            ["@org_id", "a"],
            ["@project.archived", false],
          ],
        ])
      : NOTHING;
  const ent = queryOf(
    checkedFacts(
      [["id", "e1"], ["org_id", "a"], ["team_id", "t0"]],
      [["project", [["archived", false]]]],
      [],
    ),
  );
  const msg = new Map<string, string>([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  // Disagrees with `ent`! `known` says project.archived=true while `ent` carries project.archived=false!
  const staleKnown = knownOfPassed(msg, [], [], [["project", [["archived", true]]]]);
  const keys: StoreKeys = {
    keyable: (v) => typeof v === "string" || typeof v === "number",
    required: [],
    indexes: [{ partition: ["org_id"] }],
  };
  const base = {
    dir: domain.directory,
    kinds: domain.kinds,
    owned: ownedWithProject,
    limits: NO_LIMITS,
    who: { user: alice },
    context: [["org", "a"]] as const,
    entityKind,
    known: staleKnown,
    appQuery: ALWAYS,
    store: EXACT_STORE,
    entities: [ent],
  };

  assert.deepEqual(
    fastVisibleBounded({ ...base, useFastPath: true }).map((e) => e.get("@id")),
    ["e1"],
  );
  assert.deepEqual(
    fastVisibleBounded({ ...base, useFastPath: true }),
    fastVisibleBounded({ ...base, useFastPath: false }),
  );
  assert.deepEqual(
    fastLimitedBounded({ ...base, limit: 5, useFastPath: true }),
    fastLimitedBounded({ ...base, limit: 5, useFastPath: false }),
  );
  assert.deepEqual(
    fastKeyedLimitedBounded({ ...base, rank: () => 1, keys, limit: 5, useFastPath: true }),
    fastKeyedLimitedBounded({ ...base, rank: () => 1, keys, limit: 5, useFastPath: false }),
  );
});




