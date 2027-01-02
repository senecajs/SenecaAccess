import test from "node:test";
import assert from "node:assert/strict";

import {
  ALWAYS,
  EXACT_SQL_STORE,
  NEVER,
  NOTHING,
  PLAIN,
  STORE_PROFILES,
  SenecaAccess,
  actor,
  actorEq,
  allowsEntityBounded,
  carried,
  completed,
  condAnd,
  condEquals,
  condNot,
  condOneOf,
  condOr,
  condPresent,
  conditionBounded,
  conditionWithQuery,
  directoryOfRecords,
  eval3SqlCondition,
  excluding,
  grant,
  holdsCondition,
  holdsSqlCondition,
  isConditionWellNamed,
  knownFromActing,
  lookupActorMap,
  normalizeCondition,
  placeValues,
  queryOf,
  requestFacts,
  sqlOfCondition,
  sqlStoreToStore,
  storeRead,
  union,
  visibleBounded,
  weakenCondition,
  type AccessDomainConfig,
  type AccessRequestContext,
  type AccessValue,
  type Condition,
  type ConditionAbilities,
  type EntityKind,
  type Identification,
  type Kinds,
  type Limits,
  type Scope,
  type SenecaLike,
  type SenecaPriorHandler,
  type StoreAbility,
} from "../src/index.ts";

function makeRng(seed: number) {
  let state = seed >>> 0;
  return {
    next(): number {
      state = (state + 0x6d2b79f5) >>> 0;
      let t = Math.imul(state ^ (state >>> 15), 1 | state);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    },
    int(max: number): number {
      return Math.floor(this.next() * max);
    },
    bool(p = 0.5): boolean {
      return this.next() < p;
    },
    pick<T>(items: readonly T[]): T {
      return items[this.int(items.length)]!;
    },
  };
}

const FIELDS = ["org", "project", "status", "archived", "tier", "owner"] as const;
const VALUES: readonly AccessValue[] = ["acme", "initech", "p1", "p2", "open", "closed", 1, "1", true, false];

function randomCondition(rng: ReturnType<typeof makeRng>, depth = 0): Condition {
  if (depth >= 3 || rng.bool(0.45)) {
    const kind = rng.int(5);
    if (kind === 0) return ALWAYS;
    if (kind === 1) return NEVER;
    if (kind === 2) return condEquals(rng.pick(FIELDS), rng.pick(VALUES));
    if (kind === 3) {
      const n = rng.int(4);
      const vs: AccessValue[] = [];
      for (let i = 0; i < n; i++) vs.push(rng.pick(VALUES));
      return condOneOf(rng.pick(FIELDS), vs);
    }
    return condPresent(rng.pick(FIELDS));
  }
  const op = rng.int(3);
  if (op === 0) return condAnd(randomCondition(rng, depth + 1), randomCondition(rng, depth + 1));
  if (op === 1) return condOr(randomCondition(rng, depth + 1), randomCondition(rng, depth + 1));
  return condNot(randomCondition(rng, depth + 1));
}

function createInspectablePriorHarness(seedRows: readonly Record<string, unknown>[]) {
  let priorLoadCalls = 0;
  let priorListCalls = 0;
  const seenListQueries: Record<string, unknown>[] = [];
  const stacks = new Map<string, SenecaPriorHandler[]>();

  const keyOf = (p: string | Record<string, unknown>) =>
    typeof p === "string"
      ? p.split(",").map((s) => s.trim()).sort().join(",")
      : Object.entries(p).map(([k, v]) => `${k}:${String(v)}`).sort().join(",");

  const invokeAt = (
    k: string,
    idx: number,
    msg: Record<string, unknown>,
    reply: (err: Error | null, res?: unknown) => void,
  ) => {
    const fn = (stacks.get(k) ?? [])[idx];
    if (!fn) return reply(new Error(`No handler ${k}`));
    const self: SenecaLike = {
      ...seneca,
      prior: (m, cb) => invokeAt(k, idx - 1, m, cb),
    };
    fn.call(self, msg, reply);
  };

  const seneca: SenecaLike & {
    actAsync: (m: Record<string, unknown>) => Promise<unknown>;
    stats: () => { priorLoadCalls: number; priorListCalls: number; seenListQueries: Record<string, unknown>[] };
  } = {
    add(pat, fn) {
      const k = keyOf(pat);
      const list = stacks.get(k) ?? [];
      list.push(fn);
      stacks.set(k, list);
      return seneca;
    },
    prior() {
      throw new Error("outside action");
    },
    act(msg, reply) {
      const k = keyOf({ sys: msg["sys"], cmd: msg["cmd"] });
      invokeAt(k, (stacks.get(k) ?? []).length - 1, msg, reply);
    },
    actAsync(msg) {
      return new Promise((res, rej) => seneca.act!(msg, (e, v) => (e ? rej(e) : res(v))));
    },
    stats: () => ({ priorLoadCalls, priorListCalls, seenListQueries }),
  };

  // Base store emulating SQL/NoSQL pushdown: honors scalar equalities, optional `_sql$`, and `fields$`!
  seneca.add("sys:entity,cmd:load", (msg, reply) => {
    priorLoadCalls++;
    const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
    const found = seedRows.find((r) => r["id"] === q["id"]);
    reply(null, found ? { ...found } : null);
  });

  seneca.add("sys:entity,cmd:list", (msg, reply) => {
    priorListCalls++;
    const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
    seenListQueries.push({ ...q });
    let matched = seedRows.filter((row) => {
      for (const [k, v] of Object.entries(q)) {
        if (k.endsWith("$")) continue;
        if (row[k] !== v) return false;
      }
      if (q["_sql$"] !== undefined) {
        const entQ = queryOf(
          Object.entries(row)
            .filter(([, val]) => typeof val === "string" || typeof val === "number" || typeof val === "boolean")
            .map(([key, val]) => [`@${key}`, val as AccessValue] as const),
        );
        if (!holdsSqlCondition(q["_sql$"] as Parameters<typeof holdsSqlCondition>[0], entQ)) {
          return false;
        }
      }
      if (q["_cond$"] !== undefined) {
        const entQ = queryOf(
          Object.entries(row)
            .filter(([, val]) => typeof val === "string" || typeof val === "number" || typeof val === "boolean")
            .map(([key, val]) => [`@${key}`, val as AccessValue] as const),
        );
        if (!holdsCondition(q["_cond$"] as Condition, entQ)) {
          return false;
        }
      }
      return true;
    });

    // Honor `skip$` and `limit$` pagination like real Seneca store plugins!
    if (typeof q["skip$"] === "number" && q["skip$"] > 0) {
      matched = matched.slice(q["skip$"]);
    }
    if (typeof q["limit$"] === "number" && q["limit$"] >= 0) {
      matched = matched.slice(0, q["limit$"]);
    }

    // Honor `fields$` projection like SQL/NoSQL stores!
    if (Array.isArray(q["fields$"])) {
      const keep = new Set<string>(["id", ...(q["fields$"] as string[])]);
      matched = matched.map((r) => {
        const out: Record<string, unknown> = {};
        for (const [k, v] of Object.entries(r)) {
          if (keep.has(k)) out[k] = v;
        }
        return out;
      });
    } else {
      matched = matched.map((r) => ({ ...r }));
    }
    reply(null, matched);
  });

  return seneca;
}

test("Stage 4E: dual-path parity across ALL 8 StoreAbility subsets, all 3 STORE_PROFILES, SQL NULL pushdown, zero-read NEVER, and fields$ projection", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ];

  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const p2 = actor("project", "p2");
  const locked = actor("project", "locked");
  const x1 = actor("project", "x1");
  const editor = actor("role", "editor");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [initech, []],
      [p1, [["org_id", "acme"]]],
      [p2, [["org_id", "acme"]]],
      [locked, [["org_id", "acme"]]],
      [x1, [["org_id", "initech"]]],
      [editor, [["org_id", "acme"]]],
    ]),
    [[alice, editor], [editor, acme]],
  );

  // Policy allows loads in acme except archived=true (rows with MISSING/NULL archived MUST pass!).
  const editorPol = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"]]]),
    [[["@archived", true]]],
  );
  const blockAll = NOTHING;

  const seedRows: Record<string, unknown>[] = [
    { id: "t1", org_id: "acme", project_id: "p1", status: "open", title: "No archived col (SQL NULL!)" },
    { id: "t2", org_id: "acme", project_id: "p1", status: "open", archived: false, title: "Explicit false" },
    { id: "t3", org_id: "acme", project_id: "p1", status: "open", archived: true, title: "Excluded archived" },
    { id: "t4", org_id: "acme", project_id: "p2", status: "closed", title: "Project p2" },
    { id: "t5", org_id: "acme", project_id: "locked", status: "open", title: "Locked project" },
    { id: "t6", org_id: "initech", project_id: "x1", status: "open", title: "Other tenant" },
  ];

  const domain: AccessDomainConfig = {
    directory: dir,
    kinds,
    entityKindFor: (msg) =>
      msg["name"] === "task" ? { carries: ["org", "project"], closed: false } : undefined,
    ownedFor: () => (t) => (actorEq(t, editor) ? editorPol : NOTHING),
    limits: {
      bound: (t) => (actorEq(t, locked) ? blockAll : undefined),
    },
  };

  const makeRunner = (opts: Record<string, unknown>) => {
    const seneca = createInspectablePriorHarness(seedRows);
    let activeCtx: AccessRequestContext = {
      origin: "identified",
      identification: { user: alice },
      context: [["org", "acme"]],
    };
    SenecaAccess.call(seneca, {
      ...opts,
      domain,
      resolveContext: () => activeCtx,
    });
    return {
      seneca,
      setCtx: (c: AccessRequestContext) => {
        activeCtx = c;
      },
    };
  };

  // Baseline plain reference runner (`fastPath: false`)
  const plainRunner = makeRunner({ fastPath: false });
  const testCases: Array<{
    name: string;
    ctx: AccessRequestContext;
    q: Record<string, unknown>;
    expectZeroReads?: boolean;
  }> = [
    {
      name: "org-wide list with NULL archived row included",
      ctx: { origin: "identified", identification: { user: alice }, context: [["org", "acme"]] },
      q: {},
    },
    {
      name: "p1 list with appQuery status=open",
      ctx: { origin: "identified", identification: { user: alice }, context: [["project", "p1"]] },
      q: { status: "open" },
    },
    {
      name: "locked project bound folds to NEVER (0 store reads!)",
      ctx: { origin: "identified", identification: { user: alice }, context: [["project", "locked"]] },
      q: {},
      expectZeroReads: true,
    },
    {
      name: "contradictory appQuery org_id=initech in acme context folds to NEVER (0 store reads!)",
      ctx: { origin: "identified", identification: { user: alice }, context: [["org", "acme"]] },
      q: { org_id: "initech" },
      expectZeroReads: true,
    },
    {
      name: "empty credential bound folds to NEVER (0 store reads!)",
      ctx: {
        origin: "identified",
        identification: { user: alice, credential: [] },
        context: [["project", "p1"]],
      },
      q: {},
      expectZeroReads: true,
    },
  ];

  const plainResults = new Map<string, string[]>();
  for (const tc of testCases) {
    plainRunner.setCtx(tc.ctx);
    const list = (await plainRunner.seneca.actAsync({
      sys: "entity",
      cmd: "list",
      name: "task",
      q: tc.q,
    })) as Array<Record<string, unknown>>;
    plainResults.set(
      tc.name,
      list.map((r) => String(r["id"])).sort(),
    );
  }
  assert.deepEqual(plainResults.get("org-wide list with NULL archived row included"), ["t1", "t2", "t4"]);
  assert.deepEqual(plainResults.get("p1 list with appQuery status=open"), ["t1", "t2"]);
  assert.deepEqual(plainResults.get("locked project bound folds to NEVER (0 store reads!)"), []);
  assert.deepEqual(
    plainResults.get("contradictory appQuery org_id=initech in acme context folds to NEVER (0 store reads!)"),
    [],
  );

  // 1. Test ALL 8 subsets of StoreAbility flags (`oneOf`, `or`, `not`)!
  for (const oneOf of [false, true]) {
    for (const or of [false, true]) {
      for (const not of [false, true]) {
        const abilities: StoreAbility[] = [];
        if (oneOf) abilities.push("oneOf");
        if (or) abilities.push("or");
        if (not) abilities.push("not");

        const runner = makeRunner({
          fastPath: true,
          storeAbilities: abilities,
          applyConditionToQuery: (origQ: Record<string, unknown>, compiled: { sent: Condition }) => ({
            ...origQ,
            _cond$: compiled.sent,
          }),
        });

        for (const tc of testCases) {
          const before = runner.seneca.stats().priorListCalls;
          runner.setCtx(tc.ctx);
          const list = (await runner.seneca.actAsync({
            sys: "entity",
            cmd: "list",
            name: "task",
            q: tc.q,
          })) as Array<Record<string, unknown>>;
          const after = runner.seneca.stats().priorListCalls;
          assert.deepEqual(
            list.map((r) => String(r["id"])).sort(),
            plainResults.get(tc.name),
            `Mismatch for abilities=${JSON.stringify(abilities)} on "${tc.name}"`,
          );
          if (tc.expectZeroReads) {
            assert.equal(after, before, `Expected 0 store reads on "${tc.name}"`);
          }
        }
      }
    }
  }

  // 2. Test all 3 generated STORE_PROFILES including PostgreSQL 3-valued SQL NULL pushdown!
  for (const profileId of Object.keys(STORE_PROFILES) as Array<keyof typeof STORE_PROFILES>) {
    const runner = makeRunner({
      fastPath: true,
      storeProfile: profileId,
      applyConditionToQuery: (
        origQ: Record<string, unknown>,
        compiled: { sent: Condition; sql?: unknown },
      ) =>
        compiled.sql !== undefined
          ? { ...origQ, _sql$: compiled.sql }
          : { ...origQ, _cond$: compiled.sent },
    });

    for (const tc of testCases) {
      runner.setCtx(tc.ctx);
      const list = (await runner.seneca.actAsync({
        sys: "entity",
        cmd: "list",
        name: "task",
        q: tc.q,
      })) as Array<Record<string, unknown>>;
      assert.deepEqual(
        list.map((r) => String(r["id"])).sort(),
        plainResults.get(tc.name),
        `Mismatch for storeProfile=${profileId} on "${tc.name}"`,
      );
    }
  }

  // 3. Test zero-read short-circuit on `sys:entity,cmd:load` (return_null vs deny_error)!
  const loadReturnNull = makeRunner({ fastPath: true, loadRefusal: "return_null" });
  loadReturnNull.setCtx({
    origin: "identified",
    identification: { user: alice },
    context: [["project", "locked"]],
  });
  assert.equal(
    await loadReturnNull.seneca.actAsync({ sys: "entity", cmd: "load", name: "task", q: { id: "t5" } }),
    null,
  );
  assert.equal(loadReturnNull.seneca.stats().priorLoadCalls, 0, "Expected 0 store reads on NEVER load");

  // Under loadRefusal="deny_error", non-existent ID must STILL hit store and return null (matching plain)!
  const loadDenyError = makeRunner({ fastPath: true, loadRefusal: "deny_error" });
  loadDenyError.setCtx({
    origin: "identified",
    identification: { user: alice },
    context: [["project", "locked"]],
  });
  assert.equal(
    await loadDenyError.seneca.actAsync({ sys: "entity", cmd: "load", name: "task", q: { id: "nonexistent" } }),
    null,
  );
  assert.equal(loadDenyError.seneca.stats().priorLoadCalls, 1);

  // 4. Test static `fields$` projection under ContextFixesPlaces (`project: p1`)!
  const projRunner = makeRunner({
    fastPath: true,
    switches: { preparedRouter: true, boundsPushdown: true, conditionNormalize: true, fieldProjection: true },
  });
  projRunner.setCtx({
    origin: "identified",
    identification: { user: alice },
    context: [["project", "p1"]],
  });
  const projList = (await projRunner.seneca.actAsync({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { fields$: ["title"] },
  })) as Array<Record<string, unknown>>;
  assert.deepEqual(
    projList.map((r) => String(r["id"])).sort(),
    ["t1", "t2"],
  );
  const sentQ = projRunner.seneca.stats().seenListQueries[0]!;
  assert.equal(sentQ["org_id"], "acme");
  assert.equal(sentQ["project_id"], "p1");
  const sentFields = sentQ["fields$"] as string[];
  assert.ok(sentFields.includes("title"));
  assert.ok(sentFields.includes("org_id"));
  assert.ok(sentFields.includes("project_id"));
  assert.ok(sentFields.includes("archived"));
  assert.ok(!sentFields.includes("status")); // unreferenced column NOT projected!
  // Permission-only columns added for authorization MUST be stripped before returning!
  for (const row of projList) {
    assert.deepEqual(Object.keys(row).sort(), ["id", "title"]);
  }

  // Projection-only mode (`boundsPushdown: false, fieldProjection: true`) must ALSO strip extra columns!
  const projOnlyRunner = makeRunner({
    fastPath: true,
    switches: { preparedRouter: true, boundsPushdown: false, conditionNormalize: false, fieldProjection: true },
  });
  projOnlyRunner.setCtx({
    origin: "identified",
    identification: { user: alice },
    context: [["project", "p1"]],
  });
  const projOnlyList = (await projOnlyRunner.seneca.actAsync({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: { fields$: ["title"] },
  })) as Array<Record<string, unknown>>;
  assert.deepEqual(
    projOnlyList.map((r) => String(r["id"])).sort(),
    ["t1", "t2"],
  );
  for (const row of projOnlyList) {
    assert.deepEqual(Object.keys(row).sort(), ["id", "title"]);
  }
});

test("Stage 4E regression: skip$/limit$ pagination parity and onceRecords inclusion in authorization facts", async () => {
  // 1. Pagination (`skip$` & `limit$`): pushing predicates across skip$/limit$ would drop allowed rows!
  const orderedRows: Record<string, unknown>[] = [
    { id: "denied", org_id: "b", title: "Denied first row" },
    { id: "allowed", org_id: "a", title: "Allowed second row" },
  ];
  const pol = grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]]]);

  for (const q of [{ skip$: 1 }, { limit$: 1 }] as const) {
    const plainS = createInspectablePriorHarness(orderedRows);
    SenecaAccess.call(plainS, { fastPath: false, policy: pol });
    const fastS = createInspectablePriorHarness(orderedRows);
    SenecaAccess.call(fastS, { fastPath: true, policy: pol });

    const plainRes = await plainS.actAsync({ sys: "entity", cmd: "list", name: "task", q });
    const fastRes = await fastS.actAsync({ sys: "entity", cmd: "list", name: "task", q });
    assert.deepEqual(fastRes, plainRes, `Pagination mismatch for q=${JSON.stringify(q)}`);
  }

  // 2. `onceRecords` merged into per-entity authorization facts for both `list` and `load`!
  const teamPol = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"], ["@team.active", true]],
  ]);
  for (const fastPath of [false, true]) {
    const s = createInspectablePriorHarness(orderedRows);
    SenecaAccess.call(s, {
      fastPath,
      policy: teamPol,
      resolveContext: () => ({
        origin: "identified",
        policy: teamPol,
        onceRecords: [["team", [["active", true]]]],
      }),
    });
    const listRes = (await s.actAsync({ sys: "entity", cmd: "list", name: "task", q: {} })) as Array<
      Record<string, unknown>
    >;
    assert.deepEqual(
      listRes.map((r) => r["id"]),
      ["allowed"],
      `onceRecords list failed under fastPath=${String(fastPath)}`,
    );
    const loadRes = (await s.actAsync({
      sys: "entity",
      cmd: "load",
      name: "task",
      q: { id: "allowed" },
    })) as Record<string, unknown> | null;
    assert.equal(loadRes?.["id"], "allowed");
  }

  // 3. `fields$` authorization-input parity on projecting stores:
  //    plain (`fastPath: false`) and fast (`fastPath: true`) MUST return identical membership
  //    AND exact projected response shape even when `fields$` omits `@org_id` or excluded `@internal`!
  const projRows: Record<string, unknown>[] = [
    { id: "r1", org_id: "a", internal: false, title: "hello", extra: "drop-me" },
    { id: "r2", org_id: "a", internal: true, title: "secret", extra: "drop-me" },
    { id: "r3", org_id: "b", internal: false, title: "other-org", extra: "drop-me" },
  ];
  const projPol = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]]]),
    [[["@internal", true]]],
  );

  const modes = [
    { label: "plain", opts: { fastPath: false } },
    { label: "fast", opts: { fastPath: true } },
    {
      label: "projOnly",
      opts: {
        fastPath: true,
        switches: { preparedRouter: true, boundsPushdown: false, conditionNormalize: false, fieldProjection: true },
      },
    },
  ];
  for (const m of modes) {
    const s = createInspectablePriorHarness(projRows);
    SenecaAccess.call(s, { ...m.opts, policy: projPol });
    const res = await s.actAsync({
      sys: "entity",
      cmd: "list",
      name: "task",
      q: { fields$: ["title"] },
    });
    assert.deepEqual(res, [{ id: "r1", title: "hello" }], `fields$ list parity failed for ${m.label}`);

    const loadAllowed = await s.actAsync({
      sys: "entity",
      cmd: "load",
      name: "task",
      q: { id: "r1", fields$: ["title"] },
    });
    assert.deepEqual(loadAllowed, { id: "r1", title: "hello" }, `fields$ load allowed failed for ${m.label}`);

    const loadExcluded = await s.actAsync({
      sys: "entity",
      cmd: "load",
      name: "task",
      q: { id: "r2", fields$: ["title"] },
    });
    assert.equal(loadExcluded, null, `fields$ load excluded MUST return null for ${m.label}`);
  }

  // 4. `derivedFor` reading an omitted stored field (`internal`) MUST still see the full entity
  //    even when `fields$: ["title"]` is requested!
  const derivedPol = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]]]),
    [[["%blocked", true]]],
  );
  for (const fastPath of [false, true]) {
    const s = createInspectablePriorHarness(projRows);
    SenecaAccess.call(s, {
      fastPath,
      policy: derivedPol,
      resolveContext: () => ({
        origin: "identified",
        policy: derivedPol,
        derivedFor: (e) => [["blocked", e["internal"] === true]],
      }),
    });
    const res = await s.actAsync({
      sys: "entity",
      cmd: "list",
      name: "task",
      q: { fields$: ["title"] },
    });
    assert.deepEqual(
      res,
      [{ id: "r1", title: "hello" }],
      `derivedFor + fields$ leaked or dropped row under fastPath=${String(fastPath)}`,
    );
  }

  // 5. ID-based `load` with extra unverified query predicate `q: { id: "r1", org_id: "b" }`:
  //    must NOT short-circuit to null when the stored row `r1` has `org_id: "a"`!
  for (const fastPath of [false, true]) {
    const s = createInspectablePriorHarness(projRows);
    SenecaAccess.call(s, { fastPath, policy: projPol });
    const loaded = (await s.actAsync({
      sys: "entity",
      cmd: "load",
      name: "task",
      q: { id: "r1", org_id: "b" },
    })) as Record<string, unknown> | null;
    assert.equal(loaded?.["id"], "r1", `load with extra q predicate diverged under fastPath=${String(fastPath)}`);
  }
});

test("Stage 4E fuzz (500 cases): normalizeCondition, sqlOfCondition, weakenCondition (all 8 abilities), and conditionWithQuery match plain holdsCondition identically", () => {
  const rng = makeRng(0x57a9e04f);
  const allAbilities: ConditionAbilities[] = [];
  for (const oneOf of [false, true]) {
    for (const or of [false, true]) {
      for (const not of [false, true]) {
        allAbilities.push({ oneOf, or, not });
      }
    }
  }
  const sqlStore = sqlStoreToStore(EXACT_SQL_STORE);

  for (let i = 0; i < 500; i++) {
    const cond = randomCondition(rng);
    const app = randomCondition(rng, 2);
    const norm = normalizeCondition(cond);
    const withQ = conditionWithQuery(app, cond);
    const sql = sqlOfCondition(norm);

    assert.equal(isConditionWellNamed(norm), true);
    assert.equal(isConditionWellNamed(withQ), true);

    const ents = [];
    for (let j = 0; j < 6; j++) {
      const pairs: Array<readonly [string, AccessValue]> = [];
      for (const f of FIELDS) {
        if (rng.bool(0.55)) {
          pairs.push([`@${f}`, rng.pick(VALUES)]);
        }
      }
      ents.push(queryOf(pairs));
    }

    for (const e of ents) {
      const plain = holdsCondition(cond, e);
      assert.equal(holdsCondition(norm, e), plain, `normalize mismatch at ${i}`);
      const sqlVal = eval3SqlCondition(sql, e);
      assert.notEqual(sqlVal, undefined, `sqlOfCondition returned UNKNOWN at ${i}`);
      assert.equal(sqlVal, plain, `sqlOfCondition mismatch at ${i}`);
      assert.equal(
        holdsCondition(withQ, e),
        holdsCondition(app, e) && plain,
        `withQuery mismatch at ${i}`,
      );

      for (const ab of allAbilities) {
        const weak = weakenCondition(ab, norm);
        if (plain) {
          assert.equal(holdsCondition(weak, e), true, `weaken dropped row at ${i}`);
        }
      }
    }

    assert.deepEqual(
      storeRead(sqlStore, ents, norm),
      ents.filter((e) => holdsCondition(cond, e)),
    );
  }
});

test("Stage 4E fuzz (200 cases): conditionBounded sound superset + zero-read NEVER matches plain visibleBounded", () => {
  const rng = makeRng(0xb004d004);
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const p2 = actor("project", "p2");
  const x1 = actor("project", "x1");
  const editor = actor("role", "editor");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [initech, []],
      [p1, [["org_id", "acme"]]],
      [p2, [["org_id", "acme"]]],
      [x1, [["org_id", "initech"]]],
      [editor, [["org_id", "acme"]]],
    ]),
    [[alice, editor], [editor, acme]],
  );
  const entityKind: EntityKind = { carries: ["org", "project"] };
  const contexts: readonly Scope[] = [[], [["org", "acme"]], [["project", "p1"]], [["project", "p2"]], [["project", "x1"]]];

  for (let i = 0; i < 200; i++) {
    const editorPol = excluding(
      union(
        grant([[["cmd", "load"], ["@status", rng.pick(["open", "closed", 1])]]]),
        grant([[["cmd", rng.pick(["load", "save"])]]]),
      ),
      rng.bool(0.6) ? [[["@archived", true]]] : [],
    );
    const owned = (t: typeof alice) => (actorEq(t, editor) ? editorPol : NOTHING);
    const blockP2 = rng.bool(0.5);
    const aliceOpenOnly = rng.bool(0.3);
    const limits: Limits = {
      bound: (t) =>
        actorEq(t, p2) && blockP2
          ? excluding(grant([[]]), [[["cmd", "load"]]])
          : actorEq(t, alice) && aliceOpenOnly
            ? grant([[["cmd", "load"], ["@status", "open"]]])
            : undefined,
    };
    const who: Identification = {
      user: alice,
      ...(rng.bool(0.4)
        ? { credential: [[[["org", "acme"]], grant([[["cmd", rng.pick(["load", "save"])]]])]] }
        : {}),
    };
    const ctx = rng.pick(contexts);
    const acting = queryOf(requestFacts(placeValues(kinds, completed(dir, ctx)), []));
    const msg = queryOf([["cmd", "load"]]);
    const known = knownFromActing(msg, acting);
    const cond = conditionBounded(dir, kinds, owned, limits, who, ctx, entityKind, known);
    assert.equal(isConditionWellNamed(cond), true);

    const ents = [
      queryOf([["@org_id", "acme"], ["@project_id", "p1"], ["@status", "open"]]),
      queryOf([["@org_id", "acme"], ["@project_id", "p1"], ["@status", "open"], ["@archived", true]]),
      queryOf([["@org_id", "acme"], ["@project_id", "p2"], ["@status", "closed"], ["@archived", false]]),
      queryOf([["@org_id", "initech"], ["@project_id", "x1"], ["@status", "open"]]),
    ];

    const plainVis = visibleBounded(dir, kinds, owned, limits, who, ctx, entityKind, msg, acting, ents);
    if (cond.kind === "never") {
      assert.deepEqual(plainVis, [], `NEVER short-circuit dropped visible entities at ${i}`);
    } else {
      const pushed = storeRead(sqlStoreToStore(EXACT_SQL_STORE), ents, cond).filter((e) =>
        allowsEntityBounded(dir, kinds, owned, limits, who, ctx, entityKind, msg, acting, e),
      );
      assert.deepEqual(pushed, plainVis, `conditionBounded pushdown mismatch at ${i}`);
    }
  }
});
