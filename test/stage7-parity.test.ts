import assert from "node:assert/strict";
import test from "node:test";
import {
  ALWAYS,
  AccessDeniedError,
  KeptAccessCache,
  NO_LIMITS,
  NOTHING,
  PLAIN,
  SenecaAccess,
  StampedCounter,
  actor,
  actorEq,
  carried,
  directoryOfRecords,
  fastVisibleBounded,
  grant,
  lookupActorMap,
  markField,
  queryOf,
  visibleBounded,
  type AccessDomainConfig,
  type AccessRequestContext,
  type Actor,
  type Directory,
  type EntityKind,
  type Kinds,
  type Limits,
  type Membership,
  type Policy,
  type RevisionStamps,
  type SenecaLike,
  type SenecaPriorHandler,
} from "../src/index.ts";

interface FullMockSeneca extends SenecaLike {
  call(msg: Record<string, unknown>, meta?: Record<string, unknown>): Promise<unknown>;
}

function createFullMockSeneca(initialRows: readonly Record<string, unknown>[]): FullMockSeneca {
  const rows = initialRows.map((r) => ({ ...r }));
  const handlers = new Map<string, SenecaPriorHandler[]>();
  const inwardHooks: Array<
    (spec: {
      ctx: Record<string, unknown>;
      data: {
        msg: Record<string, unknown>;
        meta?: Record<string, unknown>;
        reply?: (err: Error | null, res?: unknown) => void;
      };
    }) => unknown
  > = [];

  const keyOf = (pat: string | Record<string, unknown>): string => {
    if (typeof pat === "string") {
      return pat
        .split(",")
        .map((s) => s.trim())
        .sort()
        .join(",");
    }
    const parts: string[] = [];
    if ("sys" in pat && "cmd" in pat) {
      parts.push(`cmd:${String(pat["cmd"])}`, `sys:${String(pat["sys"])}`);
    } else if ("role" in pat && "cmd" in pat) {
      parts.push(`cmd:${String(pat["cmd"])}`, `role:${String(pat["role"])}`);
    } else {
      for (const [k, v] of Object.entries(pat)) {
        if (!k.endsWith("$")) parts.push(`${k}:${String(v)}`);
      }
      parts.sort();
    }
    return parts.join(",");
  };

  handlers.set(keyOf("sys:entity,cmd:load"), [
    function baseLoad(msg, reply) {
      const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
      const found = rows.find((r) => r["id"] === q["id"]);
      reply(null, found !== undefined ? { ...found } : null);
    },
  ]);
  handlers.set(keyOf("sys:entity,cmd:list"), [
    function baseList(msg, reply) {
      const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
      const out = rows
        .filter((row) =>
          Object.entries(q).every(([k, v]) => (k.endsWith("$") ? true : row[k] === v)),
        )
        .map((r) => ({ ...r }));
      reply(null, out);
    },
  ]);
  handlers.set(keyOf("sys:entity,cmd:save"), [
    function baseSave(msg, reply) {
      const ent = { ...((msg["ent"] as Record<string, unknown> | undefined) ?? {}) };
      const idx = rows.findIndex((r) => r["id"] === ent["id"]);
      if (idx >= 0) rows[idx] = ent;
      else rows.push(ent);
      reply(null, { ...ent });
    },
  ]);
  handlers.set(keyOf("sys:entity,cmd:remove"), [
    function baseRemove(msg, reply) {
      const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
      const idx = rows.findIndex((r) => r["id"] === q["id"]);
      if (idx >= 0) rows.splice(idx, 1);
      reply(null, null);
    },
  ]);
  handlers.set(keyOf("role:report,cmd:run"), [
    function runReport(_msg, reply) {
      reply(null, { ok: true, generated: true });
    },
  ]);

  const dispatch = (
    k: string,
    idx: number,
    msg: Record<string, unknown>,
    reply: (err: Error | null, res?: unknown) => void,
    meta?: Record<string, unknown>,
  ) => {
    const stack = handlers.get(k);
    if (stack === undefined || idx < 0 || idx >= stack.length) {
      return reply(new Error(`No handler for ${k}`));
    }
    const fn = stack[idx]!;
    const ctx: SenecaLike = {
      add: api.add,
      act: api.act,
      inward: api.inward,
      prior(pMsg, pReply) {
        dispatch(k, idx - 1, pMsg, pReply, meta);
      },
    };
    fn.call(ctx, msg, reply, meta);
  };

  const api: FullMockSeneca = {
    add(pat, fn) {
      const k = keyOf(pat);
      const stack = handlers.get(k) ?? [];
      stack.push(fn);
      handlers.set(k, stack);
      return api;
    },
    inward(hook) {
      inwardHooks.push(hook);
      return api;
    },
    prior(_m, r) {
      r(new Error("prior called outside action"));
    },
    act(msg, reply) {
      const k = keyOf(msg);
      const data: {
        msg: Record<string, unknown>;
        meta?: Record<string, unknown>;
        reply: (err: Error | null, res?: unknown) => void;
      } = { msg: { ...msg }, meta: {}, reply };
      for (const hook of inwardHooks) {
        const res = hook({ ctx: { actdef: { pattern: k }, seneca: api }, data }) as
          | { op?: string; out?: { kind?: string; error?: Error; result?: unknown } }
          | undefined;
        if (res?.op === "stop") {
          if (res.out?.kind === "error") {
            return data.reply(res.out.error ?? new Error("stopped"));
          }
          return data.reply(null, res.out?.result);
        }
      }
      const stack = handlers.get(k) ?? [];
      dispatch(k, stack.length - 1, data.msg, data.reply, data.meta);
    },
    call(msg) {
      return new Promise((resolve, reject) => {
        api.act!(msg, (err, res) => (err ? reject(err) : resolve(res)));
      });
    },
  };
  return api;
}

function createMutableDomainFixture() {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const issueKind: EntityKind = { carries: ["org", "project"], closed: false };
  const membershipKind: EntityKind = { carries: ["org"], closed: false };

  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const website = actor("project", "website");
  const api = actor("project", "api");
  const acmeMembers = actor("group", "acme_members");
  const websiteDevs = actor("group", "website_developers");

  const records = lookupActorMap([
    [alice, []],
    [acme, []],
    [website, [["org_id", "acme"]]],
    [api, [["org_id", "acme"]]],
    [acmeMembers, [["org_id", "acme"]]],
    [websiteDevs, [["org_id", "acme"], ["project_id", "website"]]],
  ]);

  const reachCounter = new StampedCounter(1);
  const recordsCounter = new StampedCounter(1);
  const boundsCounter = new StampedCounter(1);

  let memberships: Membership[] = [
    [alice, acmeMembers],
    [alice, websiteDevs],
  ];
  let membersPolicy: Policy = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "issue"]],
    [["sys", "entity"], ["cmd", "save"], ["name", "issue"]],
    [["sys", "entity"], ["cmd", "remove"], ["name", "issue"]],
    [["sys", "entity"], ["cmd", "save"], ["name", "membership"]],
    [["role", "report"], ["cmd", "run"]],
  ]);
  let websiteBound: Policy | undefined = undefined;
  let domainBuilds = 0;

  const getStamps = (includeBounds = true): RevisionStamps => ({
    reach: reachCounter.current,
    records: recordsCounter.current,
    ...(includeBounds ? { bounds: boundsCounter.current } : {}),
  });

  const buildDomain = (): AccessDomainConfig => {
    domainBuilds += 1;
    const snapMemberships = [...memberships];
    const snapMembersPol = membersPolicy;
    const snapWebsiteBound = websiteBound;
    const limits: Limits =
      snapWebsiteBound !== undefined
        ? { bound: (t) => (actorEq(t, website) ? snapWebsiteBound : undefined) }
        : NO_LIMITS;
    return {
      directory: directoryOfRecords(kinds, records, snapMemberships),
      kinds,
      entityKindFor: (msg) =>
        msg["name"] === "issue"
          ? issueKind
          : msg["name"] === "membership"
            ? membershipKind
            : undefined,
      ownedFor: () => (t) => (actorEq(t, acmeMembers) ? snapMembersPol : NOTHING),
      limits,
    };
  };

  return {
    alice,
    acme,
    website,
    api,
    acmeMembers,
    websiteDevs,
    reachCounter,
    recordsCounter,
    boundsCounter,
    getStamps,
    buildDomain,
    getDomainBuilds: () => domainBuilds,
    resetDomainBuilds: () => {
      domainBuilds = 0;
    },
    setMemberships: (next: Membership[], bump = true) => {
      if (bump) {
        reachCounter.applyWrite(() => {
          memberships = [...next];
        });
      } else {
        memberships = [...next];
      }
    },
    setMembersPolicy: (next: Policy, bump = true) => {
      if (bump) {
        recordsCounter.applyWrite(() => {
          membersPolicy = next;
        });
      } else {
        membersPolicy = next;
      }
    },
    setWebsiteBound: (next: Policy | undefined, bump = true) => {
      if (bump) {
        boundsCounter.applyWrite(() => {
          websiteBound = next;
        });
      } else {
        websiteBound = next;
      }
    },
  };
}

test("Stage 7D: 3-way parity across load/list/save/remove/inward, warm reuse, stamp bumps, and unstamped bound changes", async () => {
  const initialRows = [
    { id: "i1", org_id: "acme", project_id: "website", title: "web-issue" },
    { id: "i2", org_id: "acme", project_id: "api", title: "api-issue" },
  ];

  const runScenario = async (mode: {
    readonly label: string;
    readonly fastPath: boolean;
    readonly keptReachStamps: boolean;
  }) => {
    const f = createMutableDomainFixture();
    let nowMs = 1_000;
    let includeBoundsStamp = true;
    const cache = new KeptAccessCache<AccessDomainConfig>();
    const si = createFullMockSeneca(initialRows);

    SenecaAccess.call(si, {
      fastPath: mode.fastPath,
      switches: { keptReachStamps: mode.keptReachStamps },
      storeProfile: "memStore",
      domain: () => f.buildDomain(),
      readStamps: () => f.getStamps(includeBoundsStamp),
      keptCache: cache,
      keptMaxAgeMs: 60_000,
      now: () => nowMs,
      guardMessage: (msg) => msg["role"] === "report",
      resolveContext: () => ({
        origin: "identified",
        identification: { user: f.alice },
        context: [["org", "acme"]],
        stamps: f.getStamps(includeBoundsStamp),
      }),
    });

    const probe = async () => {
      const list = (await si.call({
        sys: "entity",
        cmd: "list",
        name: "issue",
        q: {},
      })) as Record<string, unknown>[];
      const loadI1 = (await si.call({
        sys: "entity",
        cmd: "load",
        name: "issue",
        q: { id: "i1" },
      })) as Record<string, unknown> | null;
      let reportAllowed = false;
      try {
        await si.call({ role: "report", cmd: "run" });
        reportAllowed = true;
      } catch {
        reportAllowed = false;
      }
      return {
        ids: list.map((r) => r["id"]),
        loadI1: loadI1?.["id"] ?? null,
        reportAllowed,
      };
    };

    // Phase 1: Warm reuse (multiple calls at same stamp should reuse keptCache when keptReachStamps=true!)
    const p1a = await probe();
    const buildsAfterFirst = f.getDomainBuilds();
    const p1b = await probe();
    const buildsAfterSecond = f.getDomainBuilds();
    if (mode.label === "withKept") {
      assert.equal(buildsAfterFirst, 1, "first request builds domain once");
      assert.equal(buildsAfterSecond, 1, "warm cache hits must perform 0 additional domain builds");
      assert.ok(cache.metrics.hits >= 5);
    } else if (mode.label === "noKept" || mode.label === "plain") {
      assert.ok(buildsAfterSecond > buildsAfterFirst, "plain/noKept must read live domain every time");
      assert.ok(cache.metrics.plainFallbacks >= 6);
    }

    // Phase 2: Freeze `website` project bound WITH bounds stamp bump -> i1 hidden, i2 visible!
    f.setWebsiteBound(NOTHING, true);
    const p2 = await probe();

    // Phase 3: Unfreeze `website` WITHOUT bounds stamp in request (`reqStamps.bounds === undefined`)!
    // Even without a bounds stamp, unstamped bound changes must take effect immediately!
    includeBoundsStamp = false;
    await probe(); // caches snapshot without boundsStamp
    f.setWebsiteBound(undefined, false); // mutate limits WITHOUT bumping any stamp!
    const p3 = await probe();
    includeBoundsStamp = true;

    // Phase 4: Revoke `acmeMembers` policy (records stamp bumps) -> all refused!
    f.setMembersPolicy(NOTHING, true);
    const p4 = await probe();

    // Phase 5: Restore policy, then remove alice from `acmeMembers` (`afterLeaving`, reach stamp bumps) -> all refused!
    f.setMembersPolicy(
      grant([
        [["sys", "entity"], ["cmd", "load"], ["name", "issue"]],
        [["role", "report"], ["cmd", "run"]],
      ]),
      true,
    );
    const p5a = await probe();
    f.setMemberships([[f.alice, f.websiteDevs]], true);
    const p5b = await probe();

    // Phase 6: `stopped` writer (restores membership WITHOUT bumping stamp!) -> maxAge expires at +61s!
    f.setMemberships(
      [
        [f.alice, f.acmeMembers],
        [f.alice, f.websiteDevs],
      ],
      false,
    );
    nowMs += 61_000;
    const p6 = await probe();
    if (mode.label === "withKept") {
      assert.ok(cache.metrics.ageExpirations >= 1, "stopped writer must expire after keptMaxAgeMs");
    }

    return { p1a, p1b, p2, p3, p4, p5a, p5b, p6 };
  };

  const plain = await runScenario({ label: "plain", fastPath: false, keptReachStamps: false });
  const noKept = await runScenario({ label: "noKept", fastPath: true, keptReachStamps: false });
  const withKept = await runScenario({ label: "withKept", fastPath: true, keptReachStamps: true });

  assert.deepEqual(plain.p1a, { ids: ["i1", "i2"], loadI1: "i1", reportAllowed: true });
  assert.deepEqual(plain.p2, { ids: ["i2"], loadI1: null, reportAllowed: true });
  assert.deepEqual(plain.p3, { ids: ["i1", "i2"], loadI1: "i1", reportAllowed: true });
  assert.deepEqual(plain.p4, { ids: [], loadI1: null, reportAllowed: false });
  assert.deepEqual(plain.p5a, { ids: ["i1", "i2"], loadI1: "i1", reportAllowed: true });
  assert.deepEqual(plain.p5b, { ids: [], loadI1: null, reportAllowed: false });
  assert.deepEqual(plain.p6, { ids: ["i1", "i2"], loadI1: "i1", reportAllowed: true });

  assert.deepEqual(noKept, plain);
  assert.deepEqual(withKept, plain);
});

test("Stage 7D: gateway cmd:warm, cmd:invalidate, async loadDomainForUser cold divert, direct$ refusal, lagging stamp, and membership-save auto-invalidation", async () => {
  const f = createMutableDomainFixture();
  let nowMs = 5_000;
  let laggingReplica = false;
  let asyncLoads = 0;
  const cache = new KeptAccessCache<AccessDomainConfig>();
  const rows = [{ id: "i1", org_id: "acme", project_id: "website", title: "web" }];
  const si = createFullMockSeneca(rows);

  SenecaAccess.call(si, {
    fastPath: true,
    storeProfile: "memStore",
    // Async-only domain mode (no sync `domain` — must warm via gateway `cmd:warm` or `cmd:divert`!)
    loadDomainForUser: async () => {
      asyncLoads += 1;
      await Promise.resolve();
      return f.buildDomain();
    },
    readStamps: () =>
      laggingReplica ? { reach: 0, records: 0, bounds: 0 } : f.getStamps(true),
    keptCache: cache,
    keptMaxAgeMs: 60_000,
    now: () => nowMs,
    guardMessage: (msg) => msg["role"] === "report",
    resolveContext: (msg): AccessRequestContext => ({
      origin: "identified",
      identification: { user: f.alice },
      context: [["org", "acme"]],
      stamps: f.getStamps(true),
      ...(msg["name"] === "membership" ? { joined: f.acmeMembers } : {}),
    }),
  });

  // 1. Cold `direct$: true` inward message fails closed with `cold_cache_direct_refused`!
  await assert.rejects(
    si.call({ role: "report", cmd: "run", direct$: true }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "cold_cache_direct_refused",
  );
  assert.equal(asyncLoads, 0);

  // 2. Cold async inward message automatically diverts via `sys:access,cmd:divert` and succeeds!
  const reportRes = (await si.call({ role: "report", cmd: "run" })) as Record<string, unknown>;
  assert.equal(reportRes["generated"], true);
  assert.equal(asyncLoads, 1);

  // 3. Subsequent `direct$: true` message NOW hits warm cache synchronously without diverting!
  const directRes = (await si.call({ role: "report", cmd: "run", direct$: true })) as Record<
    string,
    unknown
  >;
  assert.equal(directRes["generated"], true);
  assert.equal(asyncLoads, 1);

  // 4. `sys:access,cmd:invalidate` evicts alice; `sys:access,cmd:warm` pre-warms cleanly with returned stamps!
  const invRes = (await si.call({
    sys: "access",
    cmd: "invalidate",
    user: f.alice,
  })) as Record<string, unknown>;
  assert.equal(invRes["removed"], true);
  assert.equal(cache.size, 0);

  const warmRes = (await si.call({
    sys: "access",
    cmd: "warm",
    user: f.alice,
  })) as Record<string, unknown>;
  assert.equal(warmRes["warmed"], true);
  assert.deepEqual(warmRes["stamps"], f.getStamps(true));
  assert.equal(asyncLoads, 2);

  // 5. Membership save (`ctx.joined`) automatically invalidates `keptCache` after store write succeeds!
  await si.call({
    sys: "entity",
    cmd: "save",
    name: "membership",
    ent: { id: "m1", org_id: "acme" },
  });
  assert.equal(cache.size, 0, "successful membership save must invalidate local keptCache");

  // 6. Replica lag (`readStamps` < gateway `ctx.stamps`) fails closed with `cold_cache_still_cold`!
  laggingReplica = true;
  await assert.rejects(
    si.call({ sys: "entity", cmd: "list", name: "issue", q: {} }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "cold_cache_still_cold",
  );
  // Sync lagging replica fails closed with `stale_stamp_after_refresh`!
  const syncSi = createFullMockSeneca(rows);
  SenecaAccess.call(syncSi, {
    fastPath: true,
    domain: () => f.buildDomain(),
    readStamps: () => ({ reach: 0, records: 0, bounds: 0 }),
    resolveContext: () => ({
      origin: "identified",
      identification: { user: f.alice },
      context: [["org", "acme"]],
      stamps: { reach: 5, records: 5, bounds: 5 },
    }),
  });
  await assert.rejects(
    syncSi.call({ sys: "entity", cmd: "list", name: "issue", q: {} }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "stale_stamp_after_refresh",
  );
});

test("Stage 7D fuzz (200 cases): mutating memberships/policies/bounds with monotonic stamps maintains 3-way parity", async () => {
  let seed = 0x5eed7d01;
  const nextRand = (): number => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed;
  };

  const rows = [
    { id: "i1", org_id: "acme", project_id: "website", title: "w1" },
    { id: "i2", org_id: "acme", project_id: "api", title: "a1" },
  ];
  const f = createMutableDomainFixture();
  let nowMs = 1_000;
  const cache = new KeptAccessCache<AccessDomainConfig>();

  const makeHarness = (fastPath: boolean, keptReachStamps: boolean) => {
    const si = createFullMockSeneca(rows);
    SenecaAccess.call(si, {
      fastPath,
      switches: { keptReachStamps },
      storeProfile: "memStore",
      domain: () => f.buildDomain(),
      readStamps: () => f.getStamps(true),
      ...(keptReachStamps ? { keptCache: cache } : {}),
      keptMaxAgeMs: 10_000,
      now: () => nowMs,
      guardMessage: (msg) => msg["role"] === "report",
      resolveContext: () => ({
        origin: "identified",
        identification: { user: f.alice },
        context: [],
        stamps: f.getStamps(true),
      }),
    });
    return si;
  };

  const plainS = makeHarness(false, false);
  const noKeptS = makeHarness(true, false);
  const withKeptS = makeHarness(true, true);

  const policyPool: Policy[] = [
    NOTHING,
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "issue"]]]),
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "issue"]],
      [["role", "report"], ["cmd", "run"]],
    ]),
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "issue"], ["@project_id", "website"]],
      [["role", "report"], ["cmd", "run"]],
    ]),
  ];

  for (let i = 0; i < 200; i++) {
    const op = nextRand() % 5;
    if (op === 0) {
      // Toggle membership with stamp bump
      const inMembers = nextRand() % 2 === 0;
      f.setMemberships(
        inMembers
          ? [
              [f.alice, f.acmeMembers],
              [f.alice, f.websiteDevs],
            ]
          : [[f.alice, f.websiteDevs]],
        true,
      );
    } else if (op === 1) {
      // Mutate policy with stamp bump
      f.setMembersPolicy(policyPool[nextRand() % policyPool.length]!, true);
    } else if (op === 2) {
      // Mutate website bound with stamp bump
      f.setWebsiteBound(nextRand() % 2 === 0 ? undefined : NOTHING, true);
    } else if (op === 3) {
      // Advance clock (sometimes past maxAge = 10s, sometimes within)
      nowMs += (nextRand() % 3 === 0 ? 12_000 : 1_500);
    }
    // op === 4: no mutation -> tests warm cache hit!

    const evalMode = async (si: FullMockSeneca) => {
      const list = (await si.call({
        sys: "entity",
        cmd: "list",
        name: "issue",
        q: {},
      })) as Record<string, unknown>[];
      const load1 = (await si.call({
        sys: "entity",
        cmd: "load",
        name: "issue",
        q: { id: "i1" },
      })) as Record<string, unknown> | null;
      let rep = false;
      try {
        await si.call({ role: "report", cmd: "run" });
        rep = true;
      } catch {
        rep = false;
      }
      return { ids: list.map((r) => r["id"]), load1: load1?.["id"] ?? null, rep };
    };

    const pOut = await evalMode(plainS);
    const nOut = await evalMode(noKeptS);
    const kOut = await evalMode(withKeptS);
    assert.deepEqual(nOut, pOut, `case ${i}: noKept diverged`);
    assert.deepEqual(kOut, pOut, `case ${i}: withKept diverged`);
  }
  assert.ok(cache.metrics.hits > 100, `expected >100 warm hits across 200 cases, got ${cache.metrics.hits}`);
  assert.ok(cache.metrics.staleRejections > 20);
  assert.ok(cache.metrics.ageExpirations > 5);
});

test("Stage 7D regression: KeptAccessCache freezes live owned/scope closures so in-flight requests cannot see torn (old reach, new grant)", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const secretGroup = actor("group", "secret");

  // Mutable backing stores behind live closures (both sync and async paths!)
  const liveScopes = new Map<string, readonly (readonly [string, string])[]>([
    ["user:alice", []],
    ["org:acme", []],
    ["group:secret", [["org", "acme"]]],
  ]);
  const livePolicies = new Map<string, Policy>([["group:secret", NOTHING]]);
  let liveMemberships: Membership[] = [[alice, secretGroup]];
  const reachCounter = new StampedCounter(1);
  const recordsCounter = new StampedCounter(1);
  const boundsCounter = new StampedCounter(1);

  const liveDomain: AccessDomainConfig = {
    directory: {
      scope: (a) => liveScopes.get(`${a.kind}:${String(a.id)}`),
      get memberships() {
        return liveMemberships;
      },
    },
    kinds,
    entityKindFor: () => ({ carries: ["org"], closed: false }),
    ownedFor: () => (a) => livePolicies.get(`${a.kind}:${String(a.id)}`) ?? NOTHING,
    limits: NO_LIMITS,
  };

  for (const asyncMode of [false, true]) {
    // Reset mutable state for each run
    liveScopes.set("group:secret", [["org", "acme"]]);
    livePolicies.set("group:secret", NOTHING);
    liveMemberships = [[alice, secretGroup]];
    const cache = new KeptAccessCache<AccessDomainConfig>();
    const si = createFullMockSeneca([]);

    let reqStamps: RevisionStamps = {
      reach: reachCounter.current,
      records: recordsCounter.current,
      bounds: boundsCounter.current,
    };

    SenecaAccess.call(si, {
      fastPath: true,
      storeProfile: "memStore",
      ...(asyncMode
        ? { loadDomainForUser: async () => liveDomain }
        : { domain: () => liveDomain }),
      readStamps: () => ({
        reach: reachCounter.current,
        records: recordsCounter.current,
        bounds: boundsCounter.current,
      }),
      keptCache: cache,
      guardMessage: (msg) => msg["role"] === "report",
      resolveContext: () => ({
        origin: "identified",
        identification: { user: alice },
        context: [["org", "acme"]],
        stamps: reqStamps,
      }),
    });

    // Warm snapshot while Alice is in `secretGroup` (which owns `NOTHING`) -> refused!
    await assert.rejects(
      si.call({ role: "report", cmd: "run" }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
    );

    // Now remove Alice from `secretGroup` AND grant `secretGroup` access to `report/run`!
    const earlierStamps = { ...reqStamps };
    reachCounter.applyWrite(() => {
      liveMemberships = [];
    });
    recordsCounter.applyWrite(() => {
      livePolicies.set("group:secret", grant([[["role", "report"], ["cmd", "run"]]]));
    });

    // In-flight request carrying earlier stamps MUST NOT combine old membership with new grant!
    reqStamps = earlierStamps;
    await assert.rejects(
      si.call({ role: "report", cmd: "run" }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
      `asyncMode=${String(asyncMode)}: frozen snapshot must not leak later live grant`,
    );

    // Request with latest stamps also sees denial (Alice is no longer a member).
    reqStamps = {
      reach: reachCounter.current,
      records: recordsCounter.current,
      bounds: boundsCounter.current,
    };
    await assert.rejects(
      si.call({ role: "report", cmd: "run" }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
    );
  }
});

test("Stage 7D regression: async-only loadDomainForUser refreshes unstamped limits immediately when bounds stamp is omitted", async () => {
  const f = createMutableDomainFixture();
  let asyncLoads = 0;
  let userBound: Policy | undefined = undefined;
  const cache = new KeptAccessCache<AccessDomainConfig>();
  const rows = [{ id: "i1", org_id: "acme", project_id: "website", title: "web" }];
  const si = createFullMockSeneca(rows);

  SenecaAccess.call(si, {
    fastPath: true,
    storeProfile: "memStore",
    loadDomainForUser: async () => {
      asyncLoads += 1;
      const base = f.buildDomain();
      const snapBound = userBound;
      return {
        ...base,
        limits:
          snapBound !== undefined
            ? { bound: (t) => (actorEq(t, f.alice) ? snapBound : undefined) }
            : NO_LIMITS,
      };
    },
    // Omit `bounds` stamp (`{ reach, records }` only)!
    readStamps: () => f.getStamps(false),
    keptCache: cache,
    guardMessage: (msg) => msg["role"] === "report",
    resolveContext: () => ({
      origin: "identified",
      identification: { user: f.alice },
      context: [["org", "acme"]],
      stamps: f.getStamps(false),
    }),
  });

  // 1. Initially allowed (warms keptCache for reach/records, uses fresh limits).
  const okReport = (await si.call({ role: "report", cmd: "run" })) as Record<string, unknown>;
  assert.equal(okReport["generated"], true);
  const okList = (await si.call({
    sys: "entity",
    cmd: "list",
    name: "issue",
    q: {},
  })) as Record<string, unknown>[];
  assert.deepEqual(
    okList.map((r) => r["id"]),
    ["i1"],
  );

  // 2. Apply a denying user bound WITHOUT bumping reach/records stamps!
  userBound = NOTHING;

  // 3. `direct$: true` with unstamped bounds MUST fail closed (cannot refresh limits synchronously).
  await assert.rejects(
    si.call({ role: "report", cmd: "run", direct$: true }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "cold_cache_direct_refused",
  );

  // 4. Async inward message and entity list MUST reload limits and immediately deny!
  await assert.rejects(
    si.call({ role: "report", cmd: "run" }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );
  const deniedList = (await si.call({
    sys: "entity",
    cmd: "list",
    name: "issue",
    q: {},
  })) as Record<string, unknown>[];
  assert.deepEqual(deniedList, []);
  assert.ok(asyncLoads >= 4, `expected async limits refresh on each unstamped request, got ${asyncLoads}`);
});

test("Stage 7D regression: async-only loadDomainForUser preserves uncached plain path when fastPath or keptReachStamps is disabled", async () => {
  const initialRows = [
    { id: "i1", org_id: "acme", project_id: "website", title: "web" },
    { id: "i2", org_id: "acme", project_id: "api", title: "api" },
  ];

  const runMode = async (mode: {
    readonly fastPath: boolean;
    readonly keptReachStamps: boolean;
  }) => {
    const f = createMutableDomainFixture();
    let asyncLoads = 0;
    const cache = new KeptAccessCache<AccessDomainConfig>();
    const si = createFullMockSeneca(initialRows);

    SenecaAccess.call(si, {
      fastPath: mode.fastPath,
      switches: { keptReachStamps: mode.keptReachStamps },
      storeProfile: "memStore",
      loadDomainForUser: async () => {
        asyncLoads += 1;
        await Promise.resolve();
        return f.buildDomain();
      },
      readStamps: () => f.getStamps(true),
      keptCache: cache,
      guardMessage: (msg) => msg["role"] === "report",
      resolveContext: () => ({
        origin: "identified",
        identification: { user: f.alice },
        context: [["org", "acme"]],
        stamps: f.getStamps(true),
      }),
    });

    const report = (await si.call({ role: "report", cmd: "run" })) as Record<string, unknown>;
    const list = (await si.call({
      sys: "entity",
      cmd: "list",
      name: "issue",
      q: {},
    })) as Record<string, unknown>[];
    const load1 = (await si.call({
      sys: "entity",
      cmd: "load",
      name: "issue",
      q: { id: "i1" },
    })) as Record<string, unknown> | null;
    await si.call({
      sys: "entity",
      cmd: "save",
      name: "issue",
      ent: { id: "i1", org_id: "acme", project_id: "website", title: "updated" },
    });
    await si.call({
      sys: "entity",
      cmd: "remove",
      name: "issue",
      q: { id: "i2" },
    });
    const listAfter = (await si.call({
      sys: "entity",
      cmd: "list",
      name: "issue",
      q: {},
    })) as Record<string, unknown>[];

    return {
      generated: report["generated"],
      listIds: list.map((r) => r["id"]),
      load1Id: load1?.["id"] ?? null,
      listAfterIds: listAfter.map((r) => r["id"]),
      asyncLoads,
      cacheSize: cache.size,
    };
  };

  const plainOut = await runMode({ fastPath: false, keptReachStamps: false });
  const noKeptOut = await runMode({ fastPath: true, keptReachStamps: false });
  const withKeptOut = await runMode({ fastPath: true, keptReachStamps: true });

  assert.equal(plainOut.generated, true);
  assert.deepEqual(plainOut.listIds, ["i1", "i2"]);
  assert.equal(plainOut.load1Id, "i1");
  assert.deepEqual(plainOut.listAfterIds, ["i1"]);
  assert.equal(plainOut.cacheSize, 0, "plain mode must not populate keptCache");
  assert.equal(plainOut.asyncLoads, 6, "plain mode must load domain uncached on every operation");

  assert.equal(noKeptOut.cacheSize, 0, "keptReachStamps:false must not populate keptCache");
  assert.equal(noKeptOut.asyncLoads, 6, "keptReachStamps:false must load domain uncached on every operation");

  assert.deepEqual(
    {
      generated: noKeptOut.generated,
      listIds: noKeptOut.listIds,
      load1Id: noKeptOut.load1Id,
      listAfterIds: noKeptOut.listAfterIds,
    },
    {
      generated: plainOut.generated,
      listIds: plainOut.listIds,
      load1Id: plainOut.load1Id,
      listAfterIds: plainOut.listAfterIds,
    },
  );
  assert.deepEqual(
    {
      generated: withKeptOut.generated,
      listIds: withKeptOut.listIds,
      load1Id: withKeptOut.load1Id,
      listAfterIds: withKeptOut.listAfterIds,
    },
    {
      generated: plainOut.generated,
      listIds: plainOut.listIds,
      load1Id: plainOut.load1Id,
      listAfterIds: plainOut.listAfterIds,
    },
  );
  assert.equal(withKeptOut.asyncLoads, 1, "keptReachStamps:true warms once and reuses across all 6 ops");
});

test("Stage 7D regression: fastVisibleBounded rejects keptDir when a group's live actor record was deleted", () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const deletedGroup = actor("group", "deleted");
  const issueKind: EntityKind = { carries: ["org"], closed: false };

  const memberships: Membership[] = [[alice, deletedGroup]];
  // Live directory: `deletedGroup` actor record was deleted (`scope` returns `undefined`).
  const liveDir: Directory = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
    ]),
    memberships,
  );
  // Stale kept directory: still retains `deletedGroup` record with scope `[org: "acme"]`!
  const staleKeptDir: Directory = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [deletedGroup, [["org_id", "acme"]]],
    ]),
    memberships,
  );
  const owned = (a: Actor): Policy =>
    actorEq(a, deletedGroup)
      ? grant([[["sys", "entity"], ["cmd", "load"], ["name", "issue"]]])
      : NOTHING;
  const loadMsg = queryOf([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "issue"],
  ]);
  const entities = [
    queryOf([
      [markField("id"), "i1"],
      [markField("org_id"), "acme"],
    ]),
  ];

  const plainRes = visibleBounded(
    liveDir,
    kinds,
    owned,
    NO_LIMITS,
    { user: alice },
    [["org", "acme"]],
    issueKind,
    loadMsg,
    queryOf([]),
    entities,
  );
  const fastRes = fastVisibleBounded({
    useFastPath: true,
    dir: liveDir,
    keptDir: staleKeptDir,
    kinds,
    owned,
    limits: NO_LIMITS,
    who: { user: alice },
    context: [["org", "acme"]],
    entityKind: issueKind,
    loadMsg,
    acting: queryOf([]),
    known: { message: loadMsg, actor: queryOf([]), records: () => undefined },
    appQuery: ALWAYS,
    entities,
  });

  assert.deepEqual(plainRes, []);
  assert.deepEqual(fastRes, plainRes, "stale keptDir with deleted group must fall back to plain check");
});

test("Stage 7D regression: KeptAccessCache freezes stamped limits so mutable limits.bound closures cannot cause torn (old reach, relaxed bound) reads", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const reporters = actor("group", "reporters");

  const liveScopes = new Map<string, readonly (readonly [string, string])[]>([
    ["user:alice", []],
    ["org:acme", []],
    ["group:reporters", [["org", "acme"]]],
  ]);
  const liveBounds = new Map<string, Policy>();
  let liveMemberships: Membership[] = [[alice, reporters]];

  const liveDomain: AccessDomainConfig = {
    directory: {
      scope: (a) => liveScopes.get(`${a.kind}:${String(a.id)}`),
      get memberships() {
        return liveMemberships;
      },
    },
    kinds,
    entityKindFor: () => ({ carries: ["org"], closed: false }),
    ownedFor: () => (a) =>
      actorEq(a, reporters)
        ? grant([[["role", "report"], ["cmd", "run"]]])
        : NOTHING,
    limits: {
      // Live closure over mutable `liveBounds`!
      bound: (a) => liveBounds.get(`${a.kind}:${String(a.id)}`),
    },
  };

  for (const asyncMode of [false, true]) {
    for (const withReadStamps of [false, true]) {
      liveMemberships = [[alice, reporters]];
      // Initially: group grants report/run, BUT Alice's user bound denies everything (`NOTHING`).
      liveBounds.set("user:alice", NOTHING);
      const reachCounter = new StampedCounter(1);
      const recordsCounter = new StampedCounter(1);
      const boundsCounter = new StampedCounter(1);
      const cache = new KeptAccessCache<AccessDomainConfig>();
      const si = createFullMockSeneca([]);

      let reqStamps: RevisionStamps = {
        reach: reachCounter.current,
        records: recordsCounter.current,
        bounds: boundsCounter.current,
      };

      SenecaAccess.call(si, {
        fastPath: true,
        storeProfile: "memStore",
        ...(asyncMode
          ? { loadDomainForUser: async () => liveDomain }
          : { domain: () => liveDomain }),
        ...(withReadStamps
          ? {
              readStamps: () => ({
                reach: reachCounter.current,
                records: recordsCounter.current,
                bounds: boundsCounter.current,
              }),
            }
          : {}),
        keptCache: cache,
        guardMessage: (msg) => msg["role"] === "report",
        resolveContext: () => ({
          origin: "identified",
          identification: { user: alice },
          context: [["org", "acme"]],
          stamps: reqStamps,
        }),
      });

      // 1. Warm snapshot while group grants report/run but Alice's bound denies -> denied!
      await assert.rejects(
        si.call({ role: "report", cmd: "run" }),
        (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
      );

      // 2. Remove Alice's membership AND relax Alice's bound, bumping both stamps!
      const earlierStamps = { ...reqStamps };
      reachCounter.applyWrite(() => {
        liveMemberships = [];
      });
      boundsCounter.applyWrite(() => {
        liveBounds.delete("user:alice");
      });

      // 3. In-flight request with earlier stamps MUST STILL BE DENIED (no torn old-reach + relaxed-bound)!
      reqStamps = earlierStamps;
      await assert.rejects(
        si.call({ role: "report", cmd: "run" }),
        (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
        `asyncMode=${String(asyncMode)} withReadStamps=${String(withReadStamps)}: must not combine old reach with newly relaxed bound`,
      );
      if (!withReadStamps) {
        assert.ok(cache.metrics.hits >= 1, "without readStamps, in-flight request hits frozen snapshot");
      }

      // 4. Request with latest stamps is also denied (Alice is no longer in reporters).
      reqStamps = {
        reach: reachCounter.current,
        records: recordsCounter.current,
        bounds: boundsCounter.current,
      };
      await assert.rejects(
        si.call({ role: "report", cmd: "run" }),
        (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
      );
    }
  }
});

test("Stage 7D regression: KeptAccessCache preserves limits.guard in frozen snapshots", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const orgReporters = actor("group", "org_reporters");
  const records = lookupActorMap([
    [alice, []],
    [acme, []],
    [orgReporters, [["org_id", "acme"]]],
  ]);
  // Guard list requires `role: "report", cmd: "run"` to be granted by an actor held in the EMPTY scope (`[]`).
  // `orgReporters` is held in `[org: "acme"]` (NOT empty scope!), so plain check MUST refuse!
  const guardPerm = [[["role", "report"], ["cmd", "run"]] as const];
  const domain: AccessDomainConfig = {
    directory: directoryOfRecords(kinds, records, [[alice, orgReporters]]),
    kinds,
    entityKindFor: () => ({ carries: ["org"], closed: false }),
    ownedFor: () => (a) =>
      actorEq(a, orgReporters)
        ? grant([[["role", "report"], ["cmd", "run"]]])
        : NOTHING,
    limits: {
      guard: guardPerm,
    },
  };

  for (const mode of [
    { fastPath: false, keptReachStamps: false },
    { fastPath: true, keptReachStamps: true },
  ]) {
    const si = createFullMockSeneca([]);
    SenecaAccess.call(si, {
      fastPath: mode.fastPath,
      switches: { keptReachStamps: mode.keptReachStamps },
      storeProfile: "memStore",
      domain: () => domain,
      readStamps: () => ({ reach: 1, records: 1, bounds: 1 }),
      guardMessage: (msg) => msg["role"] === "report",
      resolveContext: () => ({
        origin: "identified",
        identification: { user: alice },
        context: [["org", "acme"]],
        stamps: { reach: 1, records: 1, bounds: 1 },
      }),
    });

    await assert.rejects(
      si.call({ role: "report", cmd: "run" }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
      `fastPath=${String(mode.fastPath)}: guarded message must be denied when group is not held in empty scope`,
    );
  }
});

test("Stage 7D regression: late live scope reads cannot enter kept snapshots when an entity-carried project is created after warming", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const acmeReaders = actor("group", "acme_readers");
  const docKind: EntityKind = { carries: ["project"], closed: false };

  for (const asyncMode of [false, true]) {
    // Opaque mutable scope map (NOT closed-world `lookupActorMap`): `project:p1` is initially MISSING!
    const liveScopes = new Map<string, readonly (readonly [string, string])[]>([
      ["user:alice", []],
      ["org:acme", []],
      ["group:acme_readers", [["org", "acme"]]],
    ]);
    let liveMemberships: Membership[] = [[alice, acmeReaders]];

    const liveDomain: AccessDomainConfig = {
      directory: {
        scope: (a) => liveScopes.get(`${a.kind}:${String(a.id)}`),
        get memberships() {
          return liveMemberships;
        },
      },
      kinds,
      entityKindFor: (msg) => (msg["name"] === "doc" ? docKind : undefined),
      ownedFor: () => (a) =>
        actorEq(a, acmeReaders)
          ? grant([[["sys", "entity"], ["cmd", "load"], ["name", "doc"]]])
          : NOTHING,
      limits: NO_LIMITS,
    };

    const cache = new KeptAccessCache<AccessDomainConfig>();
    const si = createFullMockSeneca([{ id: "d1", project_id: "p1", title: "secret" }]);
    let reqStamps: RevisionStamps = { reach: 1, records: 1, bounds: 1 };

    SenecaAccess.call(si, {
      fastPath: true,
      storeProfile: "memStore",
      ...(asyncMode
        ? { loadDomainForUser: async () => liveDomain }
        : { domain: () => liveDomain }),
      keptCache: cache,
      resolveContext: () => ({
        origin: "identified",
        identification: { user: alice },
        context: [["org", "acme"]],
        stamps: reqStamps,
      }),
    });

    // 1. Warm snapshot while Alice IS in `acmeReaders` and `project:p1` is MISSING -> denied (returns [] / null)!
    const beforeList = (await si.call({
      sys: "entity",
      cmd: "list",
      name: "doc",
      q: {},
    })) as Record<string, unknown>[];
    assert.deepEqual(beforeList, []);

    // 2. Remove Alice from `acmeReaders` AND create `project:p1` under `org:acme`!
    liveMemberships = [];
    liveScopes.set("project:p1", [["org", "acme"]]);

    // 3. In-flight requests carrying EARLIER stamps {1, 1, 1} MUST NOT combine old membership
    //    with newly created `project:p1` scope! Both `list` and `load` must deny!
    const afterList = (await si.call({
      sys: "entity",
      cmd: "list",
      name: "doc",
      q: {},
    })) as Record<string, unknown>[];
    assert.deepEqual(
      afterList,
      [],
      `asyncMode=${String(asyncMode)}: list must not mix old membership with late live project scope`,
    );

    const afterLoad = await si.call({
      sys: "entity",
      cmd: "load",
      name: "doc",
      q: { id: "d1" },
    });
    assert.equal(
      afterLoad,
      null,
      `asyncMode=${String(asyncMode)}: load must not mix old membership with late live project scope`,
    );
  }
});

test("Stage 7D regression: omitting bounds stamp evaluates the complete live domain rather than mixing cached membership with relaxed live bounds", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const reporters = actor("group", "reporters");
  const records = lookupActorMap([
    [alice, []],
    [acme, []],
    [reporters, [["org_id", "acme"]]],
  ]);

  for (const asyncMode of [false, true]) {
    let liveMemberships: Membership[] = [[alice, reporters]];
    let aliceBound: Policy | undefined = NOTHING;
    const cache = new KeptAccessCache<AccessDomainConfig>();
    const si = createFullMockSeneca([]);

    const buildLive = (): AccessDomainConfig => ({
      directory: directoryOfRecords(kinds, records, [...liveMemberships]),
      kinds,
      entityKindFor: () => ({ carries: ["org"], closed: false }),
      ownedFor: () => (a) =>
        actorEq(a, reporters)
          ? grant([[["role", "report"], ["cmd", "run"]]])
          : NOTHING,
      limits: {
        bound: (a) => (actorEq(a, alice) ? aliceBound : undefined),
      },
    });

    // 1. Pre-warm snapshot while Alice is in `reporters` and Alice's bound denies (`NOTHING`).
    let stamps: RevisionStamps = { reach: 1, records: 1, bounds: 1 };
    SenecaAccess.call(si, {
      fastPath: true,
      storeProfile: "memStore",
      ...(asyncMode
        ? { loadDomainForUser: async () => buildLive() }
        : { domain: () => buildLive() }),
      keptCache: cache,
      guardMessage: (msg) => msg["role"] === "report",
      resolveContext: () => ({
        origin: "identified",
        identification: { user: alice },
        context: [["org", "acme"]],
        stamps,
      }),
    });

    await assert.rejects(
      si.call({ role: "report", cmd: "run" }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
    );
    assert.equal(cache.size, 1);

    // 2. Remove Alice from `reporters` AND relax Alice's bound!
    liveMemberships = [];
    aliceBound = undefined;

    // 3. In-flight request with earlier reach/records stamps and OMITTED `bounds` stamp
    //    must evaluate the complete live domain (denied!), never old membership + relaxed bound!
    stamps = { reach: 1, records: 1 };
    await assert.rejects(
      si.call({ role: "report", cmd: "run" }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
      `asyncMode=${String(asyncMode)}: unstamped bounds must not mix cached membership with fresh relaxed bound`,
    );
  }
});

test("Stage 7D regression: lookupActorMap preserves live in-place table updates on plain path while KeptAccessCache freezes snapshots", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const reporters = actor("group", "reporters");
  const records = lookupActorMap([
    [alice, []],
    [acme, []],
    [reporters, [["org_id", "acme"]]],
  ]);
  const policyEntries: Array<[Actor, Policy]> = [
    [reporters, grant([[["role", "report"], ["cmd", "run"]]])],
  ];
  const ownedTable = lookupActorMap<Policy>(policyEntries);

  const domain: AccessDomainConfig = {
    directory: directoryOfRecords(kinds, records, [[alice, reporters]]),
    kinds,
    entityKindFor: () => ({ carries: ["org"], closed: false }),
    ownedFor: () => (a) => ownedTable(a) ?? NOTHING,
    limits: NO_LIMITS,
  };

  const plainSi = createFullMockSeneca([]);
  SenecaAccess.call(plainSi, {
    fastPath: false,
    domain,
    guardMessage: (msg) => msg["role"] === "report",
    resolveContext: () => ({
      origin: "identified",
      identification: { user: alice },
      context: [["org", "acme"]],
    }),
  });

  // Initially allowed via live table entry.
  const okRes = (await plainSi.call({ role: "report", cmd: "run" })) as Record<string, unknown>;
  assert.equal(okRes["generated"], true);

  // Remove the granting entry from `policyEntries` in place -> plain path must immediately deny!
  policyEntries.length = 0;
  await assert.rejects(
    plainSi.call({ role: "report", cmd: "run" }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
    "lookupActorMap must observe in-place removal on plain path",
  );
});

test("Stage 7D regression: saves of entity kinds declaring names evaluate the complete live domain so moved policyFields cannot mix with cached memberships", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const other = actor("org", "other");
  const editors = actor("group", "editors");
  const records = lookupActorMap([
    [alice, []],
    [acme, []],
    [other, []],
    [editors, [["org_id", "acme"]]],
  ]);
  const roleBindKind: EntityKind = { carries: ["org"], names: ["policy_id"], closed: false };

  for (const asyncMode of [false, true]) {
    let liveMemberships: Membership[] = [[alice, editors]];
    // Mutable `policyFields` lookup: initially policy `p1` belongs to `org: "other"` (NOT `"acme"`)!
    const livePolicyScopes = new Map<string, readonly (readonly [string, string])[]>([
      ["p1", [["org", "other"]]],
    ]);
    const cache = new KeptAccessCache<AccessDomainConfig>();
    const si = createFullMockSeneca([]);

    const buildLive = (): AccessDomainConfig => ({
      directory: directoryOfRecords(kinds, records, [...liveMemberships]),
      kinds,
      entityKindFor: (msg) => (msg["name"] === "binding" ? roleBindKind : undefined),
      ownedFor: () => (a) =>
        actorEq(a, editors)
          ? grant([[["sys", "entity"], ["cmd", "save"], ["name", "binding"]]])
          : NOTHING,
      limits: NO_LIMITS,
      policyFields: (id) => livePolicyScopes.get(String(id)),
    });

    SenecaAccess.call(si, {
      fastPath: true,
      storeProfile: "memStore",
      ...(asyncMode
        ? { loadDomainForUser: async () => buildLive() }
        : { domain: () => buildLive() }),
      keptCache: cache,
      resolveContext: () => ({
        origin: "identified",
        identification: { user: alice },
        context: [["org", "acme"]],
        stamps: { reach: 1, records: 1, bounds: 1 },
      }),
    });

    // 1. Warm snapshot (via list) while Alice is in `editors` and `p1` belongs to `other`.
    await si.call({ sys: "entity", cmd: "list", name: "binding", q: {} });
    assert.equal(cache.size, 1);

    // Save fails initially because `p1` is in `org: other`, not `org: acme` (`NamedFromAbove`).
    await assert.rejects(
      si.call({
        sys: "entity",
        cmd: "save",
        name: "binding",
        ent: { id: "b1", org_id: "acme", policy_id: "p1" },
      }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
    );

    // 2. Remove Alice's membership AND move `p1` into `org: acme`!
    liveMemberships = [];
    livePolicyScopes.set("p1", [["org", "acme"]]);

    // 3. Save carrying earlier stamps MUST STILL BE DENIED (evaluates complete live domain)!
    await assert.rejects(
      si.call({
        sys: "entity",
        cmd: "save",
        name: "binding",
        ent: { id: "b1", org_id: "acme", policy_id: "p1" },
      }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
      `asyncMode=${String(asyncMode)}: naming-policy save must not mix cached membership with moved policyFields`,
    );
  }
});

test("Stage 7D regression: fastVisibleBounded falls back cleanly to plain check when keptDir throws UncapturedSnapshotActorError", () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const readers = actor("group", "readers");
  const docKind: EntityKind = { carries: ["org", "project"], closed: false };

  // Opaque directory closure (not closed-world `lookupActorMap`).
  const scopes = new Map<string, readonly (readonly [string, string])[]>([
    ["user:alice", []],
    ["org:acme", []],
    ["project:p1", [["org", "acme"]]],
    ["group:readers", [["org", "acme"]]],
  ]);
  const liveDir: Directory = {
    scope: (a) => scopes.get(`${a.kind}:${String(a.id)}`),
    memberships: [[alice, readers]],
  };
  const owned = (a: Actor): Policy =>
    actorEq(a, readers)
      ? grant([[["sys", "entity"], ["cmd", "load"], ["name", "doc"]]])
      : NOTHING;

  // Build a KeptAccessCache snapshot that did NOT capture `project:p1`!
  const cache = new KeptAccessCache<null>();
  const refreshed = cache.refreshSync({
    user: alice,
    readStampsFirst: () => ({ reach: 1, records: 1, bounds: 1 }),
    readLiveDataAfter: () => ({ directory: liveDir, owned, domain: null }),
    nowMs: 1_000,
  });
  assert.ok(refreshed !== undefined);
  assert.equal(refreshed.snapshot.isClosedWorld, false);
  assert.equal(refreshed.snapshot.coversActors([actor("project", "p1")]), false);

  const loadMsg = queryOf([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "doc"],
  ]);
  const entities = [
    queryOf([
      [markField("id"), "d1"],
      [markField("org_id"), "acme"],
      [markField("project_id"), "p1"],
    ]),
  ];

  const plainRes = visibleBounded(
    liveDir,
    kinds,
    owned,
    NO_LIMITS,
    { user: alice },
    [["org", "acme"]],
    docKind,
    loadMsg,
    queryOf([]),
    entities,
  );
  const fastRes = fastVisibleBounded({
    useFastPath: true,
    dir: liveDir,
    keptDir: refreshed.snapshot.directory,
    keptOwned: refreshed.snapshot.owned,
    kinds,
    owned,
    limits: NO_LIMITS,
    who: { user: alice },
    context: [["org", "acme"]],
    entityKind: docKind,
    loadMsg,
    acting: queryOf([]),
    known: { message: loadMsg, actor: queryOf([]), records: () => undefined },
    appQuery: ALWAYS,
    entities,
  });

  assert.equal(plainRes.length, 1);
  assert.deepEqual(
    fastRes,
    plainRes,
    "fastVisibleBounded must catch UncapturedSnapshotActorError and fall back to plain check",
  );
});
