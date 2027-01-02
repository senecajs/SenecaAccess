import test from "node:test";
import assert from "node:assert/strict";

import {
  AccessDeniedError,
  CHOSEN,
  NOTHING,
  OPEN,
  PLAIN,
  SenecaAccess,
  TRACKER_ENTITIES,
  TRACKER_SCENARIOS,
  actor,
  actorEq,
  allowsEntity,
  allowsEntityBounded,
  allowsMessage,
  allowsMessageBounded,
  boundedEntityKey,
  buildStoredPolicy,
  carried,
  checkMessageBoundedPrepared,
  checkPreparedEntity,
  checkPreparedMessage,
  checkPreparedStoredEntity,
  checkPreparedStoredMessage,
  completed,
  completedFor,
  directoryOfRecords,
  entityKey,
  excluding,
  fixed,
  grant,
  lookupActorMap,
  messageKey,
  placeValues,
  prepareEntityRequest,
  preparePolicy,
  prepareStoredPolicy,
  queryOf,
  requestFacts,
  serializeBoundedEntityKey,
  serializeEntityKey,
  serializeMessageKey,
  union,
  type AccessDomainConfig,
  type AccessRequestContext,
  type AccessValue,
  type Actor,
  type CredentialPart,
  type EntityKind,
  type Identification,
  type KeyValuePair,
  type Kinds,
  type Limits,
  type Membership,
  type Pattern,
  type Policy,
  type Scope,
  type SenecaLike,
  type SenecaPriorHandler,
  type StoredPattern,
  type StoredPolicy,
} from "../src/index.ts";

/** Deterministic Mulberry32 PRNG for reproducible fuzz testing. */
function makeRng(seed: number) {
  let state = seed >>> 0;
  return {
    next(): number {
      state = (state + 0x6d2b79f5) >>> 0;
      let t = Math.imul(state ^ (state >>> 15), 1 | state);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    },
    int(maxExclusive: number): number {
      return Math.floor(this.next() * maxExclusive);
    },
    bool(p = 0.5): boolean {
      return this.next() < p;
    },
    pick<T>(items: readonly T[]): T {
      return items[this.int(items.length)]!;
    },
  };
}

const VALUE_POOL: readonly AccessValue[] = [
  "acme",
  "initech",
  "p1",
  "p2",
  "1",
  1,
  "true",
  true,
  false,
  0,
  "*",
];

const NON_STAR_VALUES: readonly AccessValue[] = VALUE_POOL.filter((v) => v !== "*");

const ENTITY_KEY_POOL = [
  "cmd",
  "name",
  "@org",
  "@project",
  "@owner",
  "@status",
  "@archived",
  "@flag",
  "%score",
  "@parent.tier",
  "$env",
  "@actor.dept",
] as const;

const MSG_KEY_POOL = [
  "role",
  "cmd",
  "tier",
  "$env",
  "@actor.dept",
  "@actor.level",
] as const;

function randomPattern(
  rng: ReturnType<typeof makeRng>,
  keys: readonly string[],
  allowStar: boolean,
): Pattern {
  const len = rng.int(4);
  const pat: KeyValuePair[] = [];
  for (let i = 0; i < len; i++) {
    const k = rng.pick(keys);
    const v = allowStar ? rng.pick(VALUE_POOL) : rng.pick(NON_STAR_VALUES);
    pat.push([k, v]);
  }
  return pat;
}

function randomPolicy(
  rng: ReturnType<typeof makeRng>,
  keys: readonly string[],
  depth = 0,
): Policy {
  if (depth >= 2 || rng.bool(0.45)) {
    const count = rng.int(4);
    const pats: Pattern[] = [];
    for (let i = 0; i < count; i++) {
      pats.push(randomPattern(rng, keys, true));
    }
    return grant(pats);
  }
  if (rng.bool(0.5)) {
    return union(
      randomPolicy(rng, keys, depth + 1),
      randomPolicy(rng, keys, depth + 1),
    );
  }
  const exCount = 1 + rng.int(2);
  const ex: Pattern[] = [];
  for (let i = 0; i < exCount; i++) {
    ex.push(randomPattern(rng, keys, true));
  }
  return excluding(randomPolicy(rng, keys, depth + 1), ex);
}

function randomStoredPattern(
  rng: ReturnType<typeof makeRng>,
  keys: readonly string[],
): StoredPattern {
  const len = rng.int(4);
  const pat: Array<readonly [string, ReturnType<typeof fixed> | typeof OPEN]> = [];
  for (let i = 0; i < len; i++) {
    const k = rng.pick(keys);
    if (rng.bool(0.3)) {
      pat.push([k, OPEN]);
    } else {
      pat.push([k, fixed(rng.pick(VALUE_POOL))]);
    }
  }
  return pat;
}

function randomStoredPolicy(
  rng: ReturnType<typeof makeRng>,
  keys: readonly string[],
): StoredPolicy {
  const clauseCount = rng.int(4);
  const clausesOut: Array<readonly [readonly StoredPattern[], readonly StoredPattern[]]> = [];
  for (let c = 0; c < clauseCount; c++) {
    const grantCount = 1 + rng.int(3);
    const exCount = rng.int(3);
    const granted: StoredPattern[] = [];
    for (let g = 0; g < grantCount; g++) {
      granted.push(randomStoredPattern(rng, keys));
    }
    const excluded: StoredPattern[] = [];
    for (let e = 0; e < exCount; e++) {
      excluded.push(randomStoredPattern(rng, keys));
    }
    clausesOut.push([granted, excluded]);
  }
  return clausesOut;
}

function randomQuery(
  rng: ReturnType<typeof makeRng>,
  keys: readonly string[],
  includeParentPresence = false,
) {
  const pairs: KeyValuePair[] = [];
  for (const k of keys) {
    if (rng.bool(0.55)) {
      pairs.push([k, rng.pick(NON_STAR_VALUES)]);
    }
  }
  if (includeParentPresence && rng.bool(0.5)) {
    pairs.push(["@parent", true]);
  }
  return queryOf(pairs);
}

test("Stage 3E fuzz (500 cases): preparePolicy matches plain allowsEntity / allowsMessage across typed values, stars, left-out keys, and undefinable policies", () => {
  const rng = makeRng(0x5e4eca03);
  const customOrders: readonly (readonly string[] | undefined)[] = [
    undefined,
    ["cmd", "@org", "@project", "@status"],
    ["@status", "@owner", "name", "cmd"],
  ];

  const entityKeyCache = new Map<string, boolean>();
  const msgKeyCache = new Map<string, boolean>();

  for (let i = 0; i < 500; i++) {
    const pol = randomPolicy(rng, ENTITY_KEY_POOL);
    const order = rng.pick(customOrders);
    const prepared = preparePolicy(pol, order);

    // Check 3 random entity queries per policy (1,500 entity checks total)
    const perPolEntityCache = new Map<string, boolean>();
    for (let j = 0; j < 3; j++) {
      const msg = randomQuery(rng, ["cmd", "name"]);
      const act = randomQuery(rng, ["$env", "@actor.dept"]);
      const ent = randomQuery(
        rng,
        ["@org", "@project", "@owner", "@status", "@archived", "@flag", "%score", "@parent.tier"],
        true,
      );

      const plain = allowsEntity(pol, msg, act, ent);
      const fast = checkPreparedEntity(prepared, msg, act, ent);
      assert.equal(fast, plain, `Entity mismatch at fuzz case ${i}.${j}`);

      // Verify Policy.allowsEntity_congr_entityKey
      const ser = serializeEntityKey(entityKey(pol, msg, act, ent));
      const prev = perPolEntityCache.get(ser);
      if (prev !== undefined) {
        assert.equal(prev, plain, `entityKey congruence violation at ${i}.${j}`);
      } else {
        perPolEntityCache.set(ser, plain);
      }
      entityKeyCache.set(`${i}:${ser}`, plain);
    }

    // Check 2 random non-entity message queries per policy (1,000 message checks total)
    const msgPol = randomPolicy(rng, MSG_KEY_POOL);
    const preparedMsg = preparePolicy(msgPol, order);
    const perPolMsgCache = new Map<string, boolean>();
    for (let j = 0; j < 2; j++) {
      const msg = randomQuery(rng, ["role", "cmd", "tier"]);
      const act = randomQuery(rng, ["$env", "@actor.dept", "@actor.level"]);
      const plain = allowsMessage(msgPol, msg, act);
      const fast = checkPreparedMessage(preparedMsg, msg, act);
      assert.equal(fast, plain, `Message mismatch at fuzz case ${i}.${j}`);

      const ser = serializeMessageKey(messageKey(msgPol, msg, act));
      const prev = perPolMsgCache.get(ser);
      if (prev !== undefined) {
        assert.equal(prev, plain, `messageKey congruence violation at ${i}.${j}`);
      } else {
        perPolMsgCache.set(ser, plain);
      }
      msgKeyCache.set(`${i}:${ser}`, plain);
    }
  }

  assert.ok(entityKeyCache.size > 500);
  assert.ok(msgKeyCache.size > 300);
});

test("Stage 3E fuzz (300 cases): prepareStoredPolicy matches buildStoredPolicy + plain checks across all user IDs including '*'", () => {
  const rng = makeRng(0x570aed3e);
  const userIds: readonly AccessValue[] = ["alice", "bob", 1, "1", true, "*"];

  for (let i = 0; i < 300; i++) {
    const sp = randomStoredPolicy(rng, ENTITY_KEY_POOL);
    const prep = prepareStoredPolicy(sp);
    for (const uid of userIds) {
      const built = buildStoredPolicy(sp, uid);
      const msg = randomQuery(rng, ["cmd", "name"]);
      const act = randomQuery(rng, ["$env", "@actor.dept"]);
      const ent = randomQuery(
        rng,
        ["@org", "@project", "@owner", "@status", "@archived", "@flag", "%score", "@parent.tier"],
        true,
      );
      const expectedEnt = built.ok ? allowsEntity(built.value, msg, act, ent) : false;
      const expectedMsg = built.ok ? allowsMessage(built.value, msg, act) : false;
      assert.equal(
        checkPreparedStoredEntity(prep, uid, msg, act, ent),
        expectedEnt,
        `StoredPolicy entity mismatch at ${i} uid=${String(uid)}`,
      );
      assert.equal(
        checkPreparedStoredMessage(prep, uid, msg, act),
        expectedMsg,
        `StoredPolicy message mismatch at ${i} uid=${String(uid)}`,
      );
    }
  }
});

test("Stage 3E fuzz (400 cases): prepareEntityRequest (static & dynamic bounds), checkMessageBoundedPrepared, and boundedEntityKey match plain checks identically", () => {
  const rng = makeRng(0xb004ded3);

  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "team", sort: PLAIN, requires: ["org"] },
    { name: "role", sort: CHOSEN, requires: ["org"] },
  ];

  const alice = actor("user", "alice");
  const bob = actor("user", "bob");
  const starUser = actor("user", "*");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const p2 = actor("project", "p2");
  const x1 = actor("project", "x1");
  const eng = actor("team", "eng");
  const editor = actor("role", "editor");
  const viewer = actor("role", "viewer");
  const staffAdmin = actor("user", "staff1");

  const allActors = [alice, bob, acme, initech, p1, p2, x1, eng, editor, viewer, staffAdmin];
  const baseScopes: ReadonlyArray<readonly [Actor, Scope]> = [
    [alice, []],
    [bob, []],
    [acme, []],
    [initech, []],
    [p1, [["org_id", "acme"]]],
    [p2, [["org_id", "acme"]]],
    [x1, [["org_id", "initech"]]],
    [eng, [["org_id", "acme"]]],
    [editor, [["org_id", "acme"]]],
    [viewer, [["org_id", "acme"]]],
    [staffAdmin, []],
  ];

  const entityKind: EntityKind = { carries: ["org", "project", "user"], closed: false };

  let staticBoundsCount = 0;
  let dynamicBoundsCount = 0;

  for (let i = 0; i < 400; i++) {
    // Random membership edges (including occasional cycles!)
    const edges: Membership[] = [
      [alice, eng],
      [eng, editor],
      [editor, acme],
    ];
    if (rng.bool(0.5)) edges.push([alice, viewer], [viewer, p1]);
    if (rng.bool(0.3)) edges.push([editor, eng]); // cycle
    if (rng.bool(0.3)) edges.push([bob, initech]);

    const dir = directoryOfRecords(kinds, lookupActorMap(baseScopes), edges);

    // Random owned policies per actor
    const polMap = new Map<string, Policy>();
    for (const a of allActors) {
      if (rng.bool(0.4)) {
        polMap.set(`${a.kind}:${String(a.id)}`, randomPolicy(rng, ["cmd", "name", "@status", "@archived", "%score"]));
      }
    }
    const owned = (target: Actor): Policy =>
      polMap.get(`${target.kind}:${String(target.id)}`) ?? NOTHING;

    // Random bounds (place/user/staff), guard list, and credential (with & without '*')
    const boundMap = new Map<string, Policy>();
    for (const a of [acme, p1, p2, alice, staffAdmin]) {
      if (rng.bool(0.35)) {
        boundMap.set(`${a.kind}:${String(a.id)}`, randomPolicy(rng, ["cmd", "@status", "@archived"]));
      }
    }
    const limits: Limits = {
      ...(rng.bool(0.3) ? { guard: [[["cmd", "remove"]], [["cmd", "save"]]] } : {}),
      bound: (target) => boundMap.get(`${target.kind}:${String(target.id)}`),
    };

    const user = rng.bool(0.1) ? starUser : rng.bool(0.75) ? alice : bob;
    let credential: CredentialPart[] | undefined;
    if (rng.bool(0.45)) {
      const credScope: Scope = rng.bool(0.2)
        ? [["org", "*"]]
        : rng.bool(0.5)
          ? [["org", "acme"]]
          : [["project", "p1"]];
      credential = [[credScope, randomPolicy(rng, ["cmd", "@status"])]];
    }
    const who: Identification = {
      user,
      ...(rng.bool(0.3) ? { staff: staffAdmin } : {}),
      ...(credential !== undefined ? { credential } : {}),
    };

    // Contexts: full ContextFixesPlaces (project + org), partial (org only), empty, or with chosen role
    const contextChoices: readonly Scope[] = [
      [["project", "p1"], ["role", "editor"]],
      [["project", "p2"]],
      [["org", "acme"]],
      [],
      [["project", "x1"]],
      [["org", "acme"], ["project", "x1"]], // inconsistent!
    ];
    const context = rng.pick(contextChoices);

    const comp = completed(dir, context);
    const placedFacts = placeValues(kinds, comp);
    const acting = queryOf(
      requestFacts(
        [...placedFacts, ...(rng.bool(0.4) ? [["env", "prod"] as const] : [])],
        [],
      ),
    );
    const msg = queryOf([
      ["cmd", rng.pick(["load", "save", "remove"])],
      ["name", "task"],
    ]);

    const preparedReq = prepareEntityRequest(
      dir,
      kinds,
      owned,
      limits,
      who,
      context,
      entityKind,
      msg,
      acting,
    );
    if (preparedReq.useStaticBounds) {
      staticBoundsCount++;
    } else {
      dynamicBoundsCount++;
    }

    // Check 4 random entities against this prepared request & boundedEntityKey congruence!
    const keySeen = new Map<string, boolean>();
    for (let j = 0; j < 4; j++) {
      const ent = queryOf([
        ["@org_id", rng.pick(["acme", "initech"])],
        ["@project_id", rng.pick(["p1", "p2", "x1"])],
        ["@user_id", rng.pick(["alice", "bob"])],
        ["@status", rng.pick(["open", "closed", 1, "1"])],
        ["@archived", rng.bool(0.35)],
        ...(rng.bool(0.5) ? [["%score", rng.pick([1, "1", true])] as const] : []),
      ]);
      const plain = allowsEntityBounded(
        dir,
        kinds,
        owned,
        limits,
        who,
        context,
        entityKind,
        msg,
        acting,
        ent,
      );
      const fast = preparedReq.check(ent);
      assert.equal(fast, plain, `Bounded entity mismatch at fuzz case ${i}.${j}`);

      const bk = serializeBoundedEntityKey(
        boundedEntityKey(dir, kinds, owned, limits, who, context, entityKind, msg, acting, ent),
      );
      const prev = keySeen.get(bk);
      if (prev !== undefined) {
        assert.equal(prev, plain, `boundedEntityKey congruence violation at ${i}.${j}`);
      } else {
        keySeen.set(bk, plain);
      }
    }

    // Also test non-entity bounded message parity!
    const msgComp = completedFor(dir, user, context);
    const msgActing = queryOf(requestFacts(placeValues(kinds, msgComp), []));
    const nonEntMsg = queryOf([
      ["role", "report"],
      ["cmd", rng.pick(["summary", "export"])],
      ...(rng.bool(0.6) ? [["org", "acme"] as const] : []),
      ...(rng.bool(0.4) ? [["project", "p1"] as const] : []),
    ]);
    const plainMsg = allowsMessageBounded(
      dir,
      kinds,
      owned,
      limits,
      who,
      context,
      nonEntMsg,
      msgActing,
    );
    const fastMsg = checkMessageBoundedPrepared(
      dir,
      kinds,
      owned,
      limits,
      who,
      context,
      nonEntMsg,
      msgActing,
    );
    assert.equal(fastMsg, plainMsg, `Bounded message mismatch at fuzz case ${i}`);
  }

  // Confirm BOTH static-bounds and dynamic-bounds prepared paths were exercised!
  assert.ok(staticBoundsCount > 50, `Expected >50 static bounds cases, got ${staticBoundsCount}`);
  assert.ok(dynamicBoundsCount > 50, `Expected >50 dynamic bounds cases, got ${dynamicBoundsCount}`);
});

test("Stage 3E dual-path parity: all 5 Aontu-generated TRACKER_SCENARIOS produce identical results under fastPath=true and fastPath=false", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "team", sort: PLAIN, requires: ["org"] },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ];

  const alice = actor("user", "alice");
  const bob = actor("user", "bob");
  const carol = actor("user", "carol");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const frozen = actor("project", "frozen");
  const x1 = actor("project", "x1");
  const eng = actor("team", "eng");
  const acmeEditor = actor("role", "acmeEditor");
  const initechViewer = actor("role", "initechViewer");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [bob, []],
      [carol, []],
      [acme, []],
      [initech, []],
      [p1, [["org_id", "acme"]]],
      [frozen, [["org_id", "acme"]]],
      [x1, [["org_id", "initech"]]],
      [eng, [["org_id", "acme"]]],
      [acmeEditor, [["org_id", "acme"]]],
      [initechViewer, [["org_id", "initech"]]],
    ]),
    [
      [alice, eng],
      [eng, acmeEditor],
      [acmeEditor, acme],
      [bob, initechViewer],
      [initechViewer, initech],
      [carol, acmeEditor],
    ],
  );

  const editorPol = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "remove"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "load"], ["name", "note"]],
      [["sys", "entity"], ["cmd", "remove"], ["name", "note"]],
    ]),
    [[["cmd", "save"], ["@archived", true]]],
  );
  const viewerPol = grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"]]]);
  const noWrites = excluding(grant([[]]), [[["cmd", "save"]], [["cmd", "remove"]]]);
  // Permissive credential: only the closed-kind bar (`isBarred`) blocks deleting `note`!
  const permissiveCred: CredentialPart[] = [
    [[["org", "acme"]], grant([[]])],
  ];

  async function runScenarioSuite(useFastPath: boolean) {
    const taskRows = new Map<string, Record<string, unknown>>([
      ["t1", { id: "t1", org_id: "acme", project_id: "p1", owner_id: "alice", archived: false }],
      ["t2", { id: "t2", org_id: "acme", project_id: "p1", owner_id: "bob", archived: true }],
      ["t3", { id: "t3", org_id: "acme", project_id: "frozen", owner_id: "alice", archived: false }],
      ["t4", { id: "t4", org_id: "initech", project_id: "x1", owner_id: "carol", archived: false }],
    ]);
    const noteRows = new Map<string, Record<string, unknown>>([
      ["n1", { id: "n1", org_id: "acme", project_id: "p1", user_id: "carol" }],
    ]);
    const tableFor = (msg: Record<string, unknown>) =>
      msg["name"] === "note" ? noteRows : taskRows;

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
    const seneca: SenecaLike & { actAsync: (m: Record<string, unknown>) => Promise<unknown> } = {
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
    };
    seneca.add("sys:entity,cmd:load", (msg, reply) => {
      const t = tableFor(msg);
      const id = (msg["q"] as Record<string, unknown>)["id"];
      reply(null, typeof id === "string" && t.has(id) ? { ...t.get(id) } : null);
    });
    seneca.add("sys:entity,cmd:list", (msg, reply) => {
      const t = tableFor(msg);
      reply(null, [...t.values()].map((r) => ({ ...r })));
    });
    seneca.add("sys:entity,cmd:save", (msg, reply) => {
      const t = tableFor(msg);
      const ent = { ...(msg["ent"] as Record<string, unknown>) };
      const id = typeof ent["id"] === "string" ? ent["id"] : `new_${t.size + 1}`;
      ent["id"] = id;
      t.set(id, ent);
      reply(null, { ...ent });
    });
    seneca.add("sys:entity,cmd:remove", (msg, reply) => {
      const t = tableFor(msg);
      const id = (msg["q"] as Record<string, unknown>)["id"];
      if (typeof id === "string") t.delete(id);
      reply(null, null);
    });

    let activeCtx: AccessRequestContext = {
      origin: "identified",
      identification: { user: alice },
      context: [["org", "acme"]],
    };
    const domain: AccessDomainConfig = {
      directory: dir,
      kinds,
      entityKindFor: (msg) => {
        if (msg["name"] === "task") {
          return { carries: ["org", "project"], closed: TRACKER_ENTITIES.task.closed };
        }
        if (msg["name"] === "note") {
          return { carries: ["org", "project", "user"], closed: TRACKER_ENTITIES.note.closed };
        }
        return undefined;
      },
      ownedFor: () => (target) => {
        if (actorEq(target, acmeEditor)) return editorPol;
        if (actorEq(target, initechViewer)) return viewerPol;
        return NOTHING;
      },
      limits: {
        bound: (target) => (actorEq(target, frozen) ? noWrites : undefined),
      },
    };
    SenecaAccess.call(seneca, {
      fastPath: useFastPath,
      switches: { preparedRouter: useFastPath },
      domain,
      resolveContext: () => activeCtx,
    });

    const outcomes: Record<string, unknown> = {};
    for (const sc of Object.values(TRACKER_SCENARIOS)) {
      if (sc.id === "aliceListP1TasksDynamo") {
        activeCtx = { origin: "identified", identification: { user: alice }, context: [["project", "p1"]] };
        const list = (await seneca.actAsync({ sys: "entity", cmd: "list", name: "task", q: {} })) as Array<Record<string, unknown>>;
        outcomes[sc.id] = list.map((r) => r["id"]).sort();
      } else if (sc.id === "aliceLoadInitechTaskNull") {
        activeCtx = { origin: "identified", identification: { user: alice }, context: [["org", "acme"]] };
        outcomes[sc.id] = await seneca.actAsync({ sys: "entity", cmd: "load", name: "task", q: { id: "t4" } });
      } else if (sc.id === "aliceUpdateFrozenBlocked") {
        activeCtx = { origin: "identified", identification: { user: alice }, context: [["project", "frozen"]] };
        try {
          await seneca.actAsync({
            sys: "entity",
            cmd: "save",
            name: "task",
            ent: { id: "t3", org_id: "acme", project_id: "frozen", owner_id: "alice", archived: false },
          });
          outcomes[sc.id] = "allowed";
        } catch (err) {
          outcomes[sc.id] = err instanceof AccessDeniedError ? err.code : "other_error";
        }
      } else if (sc.id === "bobListInitechTasksSql") {
        activeCtx = { origin: "identified", identification: { user: bob }, context: [["org", "initech"]] };
        const list = (await seneca.actAsync({ sys: "entity", cmd: "list", name: "task", q: {} })) as Array<Record<string, unknown>>;
        outcomes[sc.id] = list.map((r) => r["id"]).sort();
      } else if (sc.id === "carolDeleteNoteBounded") {
        activeCtx = {
          origin: "identified",
          identification: { user: carol, credential: permissiveCred },
          context: [["project", "p1"]],
        };
        try {
          await seneca.actAsync({ sys: "entity", cmd: "remove", name: "note", q: { id: "n1" } });
          outcomes[sc.id] = "allowed";
        } catch (err) {
          outcomes[sc.id] = err instanceof AccessDeniedError ? err.code : "other_error";
        }
      }
    }
    return outcomes;
  }

  const plainOutcomes = await runScenarioSuite(false);
  const fastOutcomes = await runScenarioSuite(true);

  assert.equal(Object.keys(fastOutcomes).length, Object.keys(TRACKER_SCENARIOS).length);
  assert.deepEqual(fastOutcomes, plainOutcomes);
  assert.deepEqual(fastOutcomes["aliceListP1TasksDynamo"], ["t1", "t2"]);
  assert.equal(fastOutcomes["aliceLoadInitechTaskNull"], null);
  assert.equal(fastOutcomes["aliceUpdateFrozenBlocked"], "access_denied");
  assert.deepEqual(fastOutcomes["bobListInitechTasksSql"], ["t4"]);
  assert.equal(fastOutcomes["carolDeleteNoteBounded"], "access_denied");
});
