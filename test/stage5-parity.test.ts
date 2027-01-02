import test from "node:test";
import assert from "node:assert/strict";
import {
  EXACT_SQL_STORE,
  GLOBAL_SCOPE_TOKEN,
  NO_LIMITS,
  NOTHING,
  PLAIN,
  SenecaAccess,
  actor,
  actorEq,
  carried,
  compileDirectPushdown,
  compileDomainPushdown,
  condEquals,
  condNot,
  condOr,
  countConditionParts,
  directoryOfRecords,
  entityScopeTokens,
  excluding,
  flagCarries,
  grant,
  helperExact,
  holdsCondition,
  isMirrorSynced,
  knownFromActing,
  lookupActorMap,
  makeExactTokenStore,
  markField,
  pairScopeToken,
  queryOf,
  readTokens,
  resolveStoreProfile,
  sqlStoreToStore,
  stampSpecialFieldsQuery,
  storeRead,
  validateDirectSpecialFieldsConfig,
  validateSpecialFieldsConfig,
  visibleBounded,
  type AccessDomainConfig,
  type AccessRequestContext,
  type EntityKind,
  type EntitySpecialFieldsConfig,
  type FlagHelper,
  type Helper,
  type Identification,
  type Kinds,
  type Limits,
  type Mirror,
  type Policy,
  type Scope,
  type SenecaLike,
  type SenecaPriorHandler,
} from "../src/index.ts";

// Minimal prior-layered mock Seneca harness (same pattern as stage4-parity.test.ts).
function createMockSeneca(
  backing: Map<string, Record<string, unknown>>,
  onList?: (q: Record<string, unknown>) => void,
) {
  const handlers = new Map<string, SenecaPriorHandler[]>();

  function keyOf(pat: string | Record<string, unknown>): string {
    if (typeof pat === "string") {
      return pat
        .split(",")
        .map((s) => s.trim())
        .sort()
        .join(",");
    }
    return Object.keys(pat)
      .sort()
      .map((k) => `${k}:${String(pat[k])}`)
      .join(",");
  }

  const baseLoad: SenecaPriorHandler = (msg, reply) => {
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    const id = q["id"];
    if (typeof id === "string" || typeof id === "number") {
      const found = backing.get(String(id));
      return reply(null, found ? { ...found } : null);
    }
    for (const rec of backing.values()) {
      let ok = true;
      for (const [k, v] of Object.entries(q)) {
        if (k.endsWith("$")) continue;
        if (rec[k] !== v) {
          ok = false;
          break;
        }
      }
      if (ok) return reply(null, { ...rec });
    }
    reply(null, null);
  };

  const baseList: SenecaPriorHandler = (msg, reply) => {
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    onList?.(q);
    const out: Record<string, unknown>[] = [];
    for (const rec of backing.values()) {
      let ok = true;
      for (const [k, v] of Object.entries(q)) {
        if (k.endsWith("$")) continue;
        if (k === "_token_any$" || (Array.isArray(v) && Array.isArray(rec[k]))) {
          // Simulated GIN / multikey overlap when custom applyConditionToQuery passes a token set.
          const req = v as unknown[];
          const stored = rec[k] as unknown[];
          if (!req.some((t) => stored.includes(t))) {
            ok = false;
            break;
          }
          continue;
        }
        if (rec[k] !== v) {
          ok = false;
          break;
        }
      }
      if (ok) out.push({ ...rec });
    }
    reply(null, out);
  };

  const baseSave: SenecaPriorHandler = (msg, reply) => {
    const ent = { ...((msg["ent"] ?? {}) as Record<string, unknown>) };
    const id = ent["id"] ?? `auto_${backing.size + 1}`;
    ent["id"] = id;
    backing.set(String(id), ent);
    reply(null, { ...ent });
  };

  const baseRemove: SenecaPriorHandler = (msg, reply) => {
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    if (q["id"] !== undefined) {
      backing.delete(String(q["id"]));
    }
    reply(null, null);
  };

  handlers.set(keyOf("sys:entity,cmd:load"), [baseLoad]);
  handlers.set(keyOf("sys:entity,cmd:list"), [baseList]);
  handlers.set(keyOf("sys:entity,cmd:save"), [baseSave]);
  handlers.set(keyOf("sys:entity,cmd:remove"), [baseRemove]);

  const seneca: SenecaLike & {
    call(msg: Record<string, unknown>): Promise<unknown>;
  } = {
    add(pattern, action) {
      const k = keyOf(pattern);
      const stack = handlers.get(k) ?? [];
      stack.push(action);
      handlers.set(k, stack);
      return seneca;
    },
    prior() {
      throw new Error("prior called outside action");
    },
    act(msg, reply) {
      const k = keyOf({ sys: msg["sys"], cmd: msg["cmd"] });
      const stack = handlers.get(k);
      if (!stack || stack.length === 0) {
        return reply(new Error(`No handler for ${k}`));
      }
      const runAt = (idx: number, curMsg: Record<string, unknown>, cb: (err: Error | null, res?: unknown) => void) => {
        const fn = stack[idx]!;
        const ctx: SenecaLike = {
          add: seneca.add,
          act: seneca.act,
          prior(priorMsg, priorCb) {
            if (idx <= 0) return priorCb(new Error("No prior"));
            runAt(idx - 1, priorMsg, priorCb);
          },
        };
        fn.call(ctx, curMsg, cb);
      };
      runAt(stack.length - 1, msg, reply);
    },
    call(msg) {
      return new Promise((resolve, reject) => {
        seneca.act!(msg, (err, res) => (err ? reject(err) : resolve(res)));
      });
    },
  };

  return seneca;
}

test("Stage 5D: save-side special-field stamping, spoof erasure, Keys.required refusal, config validation, and 3-way read parity", async () => {
  const kinds: Kinds = [
    { name: "user", sort: PLAIN },
    { name: "role", sort: PLAIN },
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id") },
  ];
  const taskKind: EntityKind = { carries: ["org", "project"], closed: false };

  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const p2 = actor("project", "p2");
  const acmeEditor = actor("role", "acme_editor");
  const globNotesAdmin = actor("role", "glob_notes_admin");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [initech, []],
      [p1, [["org_id", "acme"]]],
      [p2, [["org_id", "initech"]]],
      [acmeEditor, [["org_id", "acme"]]],
      [globNotesAdmin, []],
    ]),
    [
      [alice, acmeEditor],
      [alice, globNotesAdmin],
    ],
  );

  const editorPol = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "task"]],
    ]),
    [
      [["@confidential", true]],
      [["@project.archived", true]],
    ],
  );
  const notesOnlyPol = grant([[["sys", "entity"], ["cmd", "load"], ["name", "note"]]]);

  const orgStatusHelper: Helper = {
    name: "_sa_org_status",
    fields: ["org_id", "status"],
    token: (vs) =>
      typeof vs[0] === "string" && typeof vs[1] === "string" ? `${vs[0]}#${vs[1]}` : undefined,
  };
  const tierHelper: Helper = {
    name: "_sa_tier_tok",
    fields: ["tier"],
    injective: true,
    total: false,
    token: (vs) => (typeof vs[0] === "string" ? `T:${vs[0]}` : undefined),
  };
  const notConfFlag: FlagHelper = {
    name: "_sa_not_conf",
    flagValue: "yes",
    predicate: condNot(condEquals("confidential", true)),
  };
  const archivedMirror: Mirror = {
    field: "_sa_proj_archived",
    record: "project",
    sourceField: "archived",
  };

  let mirrorSynced = true;
  const sfConfig: EntitySpecialFieldsConfig = {
    keys: {
      indexes: [{ partition: ["_sa_org_status"] }, { partition: ["_sa_not_conf"] }],
      required: ["id"],
    },
    helpers: [orgStatusHelper, tierHelper],
    flags: [notConfFlag],
    mirrors: [archivedMirror],
    tokenField: "_sa_scope_tokens",
    isHelperBackfilled: () => true,
    isFlagBackfilled: () => true,
    isTokenFieldBackfilled: () => true,
    isMirrorSynced: () => mirrorSynced,
  };

  // Validate config rules explicitly.
  assert.deepEqual(validateSpecialFieldsConfig(kinds, taskKind, sfConfig, "_sa_"), { ok: true });
  assert.equal(
    validateSpecialFieldsConfig(kinds, taskKind, sfConfig, "_other_").ok,
    false,
  );
  assert.equal(
    validateDirectSpecialFieldsConfig(sfConfig, "_sa_").ok,
    false, // tokenField not valid in direct mode
  );

  // Project archive map (simulates parent project record lookup).
  const projectArchived = new Map<string, boolean>([
    ["p1", false],
    ["p2", false],
  ]);

  const backing = new Map<string, Record<string, unknown>>();
  let seeding = true;
  let listQueries: Record<string, unknown>[] = [];
  let activeLimits: Limits = { system: grant([[]]) };

  const domain: AccessDomainConfig = {
    directory: dir,
    kinds,
    entityKindFor: (m) => (m["name"] === "task" ? taskKind : undefined),
    ownedFor: () => (t) =>
      actorEq(t, acmeEditor)
        ? editorPol
        : actorEq(t, globNotesAdmin)
          ? notesOnlyPol
          : NOTHING,
    limits: activeLimits,
    specialFieldsFor: () => sfConfig,
  };

  const resolveContext = (): AccessRequestContext => ({
    origin: seeding ? "system" : "identified",
    ...(seeding ? {} : { identification: { user: alice } }),
    context: seeding ? [] : [["org", "acme"], ["project", "p1"]],
    recordsFor: (ent) => {
      const pid = ent["project_id"];
      if (typeof pid === "string" && projectArchived.has(pid)) {
        return [["project", [["archived", projectArchived.get(pid)!]]]];
      }
      return [];
    },
  });

  // 1. Seed entities THROUGH SenecaAccess with switches.specialFields=true, sending SPOOFED _sa_* values!
  const writer = createMockSeneca(backing);
  SenecaAccess.call(writer, {
    fastPath: true,
    switches: { specialFields: true },
    domain,
    resolveContext,
  });

  // Spoofed save for t1 (open, not confidential, p1 archived=false) -> all _sa_* overwritten!
  await writer.call({
    sys: "entity",
    cmd: "save",
    name: "task",
    ent: {
      id: "t1",
      org_id: "acme",
      project_id: "p1",
      status: "open",
      tier: "std",
      _sa_org_status: "SPOOFED",
      _sa_not_conf: "SPOOFED",
      _sa_proj_archived: true,
      _sa_scope_tokens: ["SPOOFED"],
    },
  });
  const storedT1 = backing.get("t1")!;
  assert.equal(storedT1["_sa_org_status"], "acme#open");
  assert.equal(storedT1["_sa_tier_tok"], "T:std");
  assert.equal(storedT1["_sa_not_conf"], "yes");
  assert.equal(storedT1["_sa_proj_archived"], false);
  assert.deepEqual(storedT1["_sa_scope_tokens"], ["*", "org:t:acme", "project:t:p1"]);

  // Spoofed save for t2 (confidential=true, client spoofs _sa_not_conf="yes") -> _sa_not_conf CLEARED!
  await writer.call({
    sys: "entity",
    cmd: "save",
    name: "task",
    ent: {
      id: "t2",
      org_id: "acme",
      project_id: "p1",
      status: "open",
      confidential: true,
      _sa_not_conf: "yes",
    },
  });
  const storedT2 = backing.get("t2")!;
  assert.equal("_sa_not_conf" in storedT2, false);
  assert.equal(storedT2["_sa_org_status"], "acme#open");

  // Save for t3 in other org (initech)
  await writer.call({
    sys: "entity",
    cmd: "save",
    name: "task",
    ent: {
      id: "t3",
      org_id: "initech",
      project_id: "p2",
      status: "open",
    },
  });

  // Save missing Keys.required ("id") MUST BE REFUSED!
  await assert.rejects(
    () =>
      writer.call({
        sys: "entity",
        cmd: "save",
        name: "task",
        ent: { org_id: "acme", project_id: "p1", status: "open" },
      }),
    /Entity save denied/,
  );

  // Invalid special-fields config fails closed on save!
  const badWriter = createMockSeneca(new Map());
  SenecaAccess.call(badWriter, {
    fastPath: true,
    switches: { specialFields: true },
    domain: {
      ...domain,
      specialFieldsFor: () => ({
        helpers: [{ name: "bad_no_prefix", fields: ["status"], token: (vs) => vs[0] }],
      }),
    },
    resolveContext,
  });
  await assert.rejects(
    () =>
      badWriter.call({
        sys: "entity",
        cmd: "save",
        name: "task",
        ent: { id: "x", org_id: "acme", project_id: "p1", status: "open" },
      }),
    /reservedPrefix/,
  );

  // 2. Now run 3-way read parity (plain vs specialFields=false vs specialFields=true) on synced data!
  seeding = false;
  const modes = [
    { label: "plain", fastPath: false, specialFields: false },
    { label: "noSpecial", fastPath: true, specialFields: false },
    { label: "withSpecial", fastPath: true, specialFields: true },
  ] as const;

  const syncedResults: Record<string, unknown> = {};
  for (const mode of modes) {
    listQueries = [];
    const si = createMockSeneca(backing, (q) => listQueries.push(q));
    SenecaAccess.call(si, {
      fastPath: mode.fastPath,
      switches: { specialFields: mode.specialFields },
      storeProfile: "postgresStore",
      domain,
      resolveContext,
      applyConditionToQuery: (origQ, compiled) => {
        const next: Record<string, unknown> = { ...origQ };
        for (const [k, v] of compiled.fixed) {
          if (!(k in next)) next[k] = v;
        }
        if (compiled.tokenFieldName !== undefined && compiled.requestScopeTokens !== undefined) {
          next[compiled.tokenFieldName] = compiled.requestScopeTokens;
        }
        return next;
      },
    });

    const list = (await si.call({
      sys: "entity",
      cmd: "list",
      name: "task",
      q: { status: "open" },
    })) as Record<string, unknown>[];
    const loadT1 = (await si.call({
      sys: "entity",
      cmd: "load",
      name: "task",
      q: { id: "t1" },
    })) as Record<string, unknown> | null;
    const loadT2 = (await si.call({
      sys: "entity",
      cmd: "load",
      name: "task",
      q: { id: "t2" },
    })) as Record<string, unknown> | null;

    syncedResults[mode.label] = {
      ids: list.map((r) => r["id"]),
      loadT1: loadT1?.["id"] ?? null,
      loadT2: loadT2?.["id"] ?? null,
    };

    if (mode.label === "withSpecial") {
      // Verify the store actually received pushed-down special fields!
      assert.equal(listQueries.length, 1);
      const q = listQueries[0]!;
      assert.equal(q["_sa_not_conf"], "yes");
      assert.equal(q["_sa_org_status"], "acme#open");
      assert.deepEqual(q["_sa_scope_tokens"], [pairScopeToken("org", "acme")]);
      assert.equal((q["_sa_scope_tokens"] as string[]).includes(GLOBAL_SCOPE_TOKEN), false);
    }
  }
  assert.deepEqual(syncedResults["plain"], { ids: ["t1"], loadT1: "t1", loadT2: null });
  assert.deepEqual(syncedResults["noSpecial"], syncedResults["plain"]);
  assert.deepEqual(syncedResults["withSpecial"], syncedResults["plain"]);

  // 3. Stale mirror safety: flip p1 to archived=true WITHOUT updating stored @_sa_proj_archived (stale!).
  // With isMirrorSynced() === false, stale mirror is NOT pushed down and all 3 modes still agree ([]!).
  projectArchived.set("p1", true);
  mirrorSynced = false;
  const staleResults: Record<string, string[]> = {};
  for (const mode of modes) {
    const si = createMockSeneca(backing);
    SenecaAccess.call(si, {
      fastPath: mode.fastPath,
      switches: { specialFields: mode.specialFields },
      storeProfile: "postgresStore",
      domain,
      resolveContext,
    });
    const list = (await si.call({
      sys: "entity",
      cmd: "list",
      name: "task",
      q: {},
    })) as Record<string, unknown>[];
    staleResults[mode.label] = list.map((r) => String(r["id"]));
  }
  assert.deepEqual(staleResults["plain"], []);
  assert.deepEqual(staleResults["noSpecial"], []);
  assert.deepEqual(staleResults["withSpecial"], []);

  // 4. Zero-read short-circuit when Limits.guard prunes all task roles -> requestScopeTokens = []!
  projectArchived.set("p1", false);
  mirrorSynced = true;
  listQueries = [];
  const guardedDomain: AccessDomainConfig = {
    ...domain,
    limits: {
      guard: [[["sys", "entity"], ["cmd", "load"], ["name", "task"]]],
    },
  };
  const guardedSi = createMockSeneca(backing, (q) => listQueries.push(q));
  SenecaAccess.call(guardedSi, {
    fastPath: true,
    switches: { specialFields: true },
    domain: guardedDomain,
    resolveContext,
  });
  const guardedList = (await guardedSi.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: {},
  })) as unknown[];
  assert.deepEqual(guardedList, []);
  assert.equal(listQueries.length, 0, "empty requestScopeTokens must short-circuit with 0 DB reads");
});

test("Stage 5D fuzz (250 cases): stamped helpers/flags/mirrors/tokens preserve exact parity with plain visibleBounded", () => {
  // Deterministic PRNG (mulberry32).
  let seed = 0x5a5e5f50;
  const next = () => {
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const pick = <T>(xs: readonly T[]): T => xs[Math.floor(next() * xs.length)]!;

  const kinds: Kinds = [
    { name: "user", sort: PLAIN },
    { name: "role", sort: PLAIN },
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id") },
  ];
  const taskKind: EntityKind = { carries: ["org", "project"], closed: false };

  const alice = actor("user", "alice");
  const orgs = ["acme", "initech", "globex"] as const;
  const projs = [
    ["p1", "acme"],
    ["p2", "acme"],
    ["x1", "initech"],
    ["g1", "globex"],
  ] as const;
  const rAcme = actor("role", "r_acme");
  const rInitech = actor("role", "r_initech");
  const rGlobalNote = actor("role", "r_global_note");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      ...orgs.map((o) => [actor("org", o), [] as readonly (readonly [string, string])[]] as const),
      ...projs.map(([p, o]) => [actor("project", p), [["org_id", o] as const]] as const),
      [rAcme, [["org_id", "acme"]]],
      [rInitech, [["org_id", "initech"]]],
      [rGlobalNote, []],
    ]),
    [
      [alice, rAcme],
      [alice, rInitech],
      [alice, rGlobalNote],
    ],
  );

  const orgStatusHelper: Helper = {
    name: "_sa_org_status",
    fields: ["org_id", "status"],
    token: (vs) =>
      typeof vs[0] === "string" && typeof vs[1] === "string" ? `${vs[0]}#${vs[1]}` : undefined,
  };
  const tierHelper: Helper = {
    name: "_sa_tier_tok",
    fields: ["tier"],
    injective: true,
    total: false,
    token: (vs) => (typeof vs[0] === "string" ? `T:${vs[0]}` : undefined),
  };
  const collidingHelper: Helper = {
    name: "_sa_bucket",
    fields: ["tier"],
    injective: false,
    token: () => "bucket",
  };
  const notConfFlag: FlagHelper = {
    name: "_sa_not_conf",
    flagValue: "yes",
    predicate: condNot(condEquals("confidential", true)),
  };
  const archivedMirror: Mirror = {
    field: "_sa_proj_archived",
    record: "project",
    sourceField: "archived",
  };

  const sf: EntitySpecialFieldsConfig = {
    helpers: [orgStatusHelper, tierHelper, collidingHelper],
    flags: [notConfFlag],
    mirrors: [archivedMirror],
    tokenField: "_sa_scope_tokens",
    isHelperBackfilled: () => true,
    isFlagBackfilled: () => true,
    isTokenFieldBackfilled: () => true,
    isMirrorSynced: () => true,
  };

  const loadMsg = queryOf([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  const actorFacts = queryOf([["@actor.user", "alice"]]);
  const known = knownFromActing(loadMsg, actorFacts);
  const sqlStore = sqlStoreToStore(EXACT_SQL_STORE);
  const profile = resolveStoreProfile({ storeProfile: "postgresStore" });
  const tstore = makeExactTokenStore((e) => entityScopeTokens(kinds, taskKind, e));

  for (let i = 0; i < 250; i++) {
    const excludeConf = next() < 0.7;
    const excludeArchived = next() < 0.7;
    const excludeTierSecret = next() < 0.5;
    const statusFilter = pick([undefined, "open", "closed"] as const);
    const useGuard = next() < 0.15;
    const ctxChoice: Scope = pick([
      [],
      [["org", "acme"]],
      [["org", "acme"], ["project", "p1"]],
      [["org", "initech"]],
    ]);

    const excls: [string, string | boolean][][] = [];
    if (excludeConf) excls.push([["@confidential", true]]);
    if (excludeArchived) excls.push([["@project.archived", true]]);
    if (excludeTierSecret) excls.push([["@tier", "secret"]]);

    const grantPat: [string, string][] = [
      ["sys", "entity"],
      ["cmd", "load"],
      ["name", "task"],
    ];
    if (statusFilter !== undefined) grantPat.push(["@status", statusFilter]);

    const polAcme = excluding(grant([grantPat]), excls);
    const polInitech = excluding(
      grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@status", "open"]]]),
      excls,
    );
    const owned = (t: typeof alice): Policy =>
      actorEq(t, rAcme)
        ? polAcme
        : actorEq(t, rInitech)
          ? polInitech
          : actorEq(t, rGlobalNote)
            ? grant([[["sys", "entity"], ["cmd", "load"], ["name", "note"]]])
            : NOTHING;
    const limits: Limits = useGuard
      ? { guard: [[["sys", "entity"], ["cmd", "load"], ["name", "task"]]] }
      : NO_LIMITS;
    const who: Identification = { user: alice };

    // Generate 12 random entities with random client-spoofed _sa_* values, then stamp!
    const entities = Array.from({ length: 12 }, (_, idx) => {
      const [proj, org] = pick(projs);
      const st = pick(["open", "closed", undefined] as const);
      const conf = pick([true, false, undefined] as const);
      const tier = pick(["std", "secret", 7, undefined] as const);
      const arch = pick([true, false] as const);
      const pairs: [string, string | number | boolean][] = [
        ["@id", `e${idx}`],
        ["@org_id", org],
        ["@project_id", proj],
        ["@project.", true],
        ["@project.archived", arch],
        // Client-spoofed garbage in every special field!
        ["@_sa_org_status", "spoof"],
        ["@_sa_tier_tok", "spoof"],
        ["@_sa_bucket", "spoof"],
        ["@_sa_not_conf", "yes"],
        ["@_sa_proj_archived", !arch],
      ];
      if (st !== undefined) pairs.push(["@status", st]);
      if (conf !== undefined) pairs.push(["@confidential", conf]);
      if (tier !== undefined) pairs.push(["@tier", tier]);
      const stamped = stampSpecialFieldsQuery(queryOf(pairs), sf, [
        ["project", [["archived", arch]]],
      ]);
      // Verify all save-side invariants hold!
      assert.equal(helperExact(orgStatusHelper, stamped), true);
      assert.equal(helperExact(tierHelper, stamped), true);
      assert.equal(helperExact(collidingHelper, stamped), true);
      assert.equal(flagCarries(notConfFlag, stamped), true);
      assert.equal(isMirrorSynced(archivedMirror, stamped), true);
      return stamped;
    });

    const plain = visibleBounded(
      dir,
      kinds,
      owned,
      limits,
      who,
      ctxChoice,
      taskKind,
      loadMsg,
      actorFacts,
      entities,
    );

    const compiled = compileDomainPushdown({
      dir,
      kinds,
      owned,
      limits,
      who,
      context: ctxChoice,
      entityKind: taskKind,
      message: loadMsg,
      acting: actorFacts,
      specialFields: sf,
      reservedPrefix: "_sa_",
      normalize: true,
      projectFields: false,
      store: profile,
    });
    assert.ok(compiled !== undefined);

    if (compiled.shortCircuitNever) {
      assert.equal(plain.length, 0);
    } else {
      // 1. SQL condition pushdown + plain post-check === plain!
      const sqlCandidates = storeRead(sqlStore, entities, compiled.sent);
      const viaSql = visibleBounded(
        dir,
        kinds,
        owned,
        limits,
        who,
        ctxChoice,
        taskKind,
        loadMsg,
        actorFacts,
        sqlCandidates,
      );
      assert.deepEqual(
        viaSql.map((e) => e.get(markField("id"))),
        plain.map((e) => e.get(markField("id"))),
      );

      // 2. Scope-token index read + plain post-check === plain!
      assert.ok(compiled.requestScopeTokens !== undefined);
      const tokCandidates = readTokens(tstore, entities, compiled.requestScopeTokens);
      const viaTok = visibleBounded(
        dir,
        kinds,
        owned,
        limits,
        who,
        ctxChoice,
        taskKind,
        loadMsg,
        actorFacts,
        tokCandidates,
      );
      assert.deepEqual(
        viaTok.map((e) => e.get(markField("id"))),
        plain.map((e) => e.get(markField("id"))),
      );

      // 3. Every entity allowed by plain MUST satisfy at least one helperEnrichedPart!
      for (const e of plain) {
        assert.equal(
          compiled.helperEnrichedParts!.some((p) => holdsCondition(p, e)),
          true,
        );
      }
    }
  }
});

test("Stage 5D regression: unbackfilled helper/flag/token fields never drop legacy rows on read", async () => {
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
  const pol = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@status", "open"]]]),
    [[["@confidential", true]]],
  );

  // Legacy row saved BEFORE special fields were enabled (NO _sa_* fields present!).
  const backing = new Map<string, Record<string, unknown>>([
    ["legacy1", { id: "legacy1", org_id: "acme", status: "open" }],
    ["legacy_conf", { id: "legacy_conf", org_id: "acme", status: "open", confidential: true }],
  ]);

  // Configure injective identity helper + flag + tokenField WITHOUT backfill attestations!
  const unbackfilledSf: EntitySpecialFieldsConfig = {
    helpers: [
      {
        name: "_sa_status",
        fields: ["status"],
        injective: true,
        total: true,
        token: (vs) => vs[0],
      },
    ],
    flags: [
      {
        name: "_sa_not_conf",
        flagValue: "yes",
        predicate: condNot(condEquals("confidential", true)),
      },
    ],
    tokenField: "_sa_scope_tokens",
    // isHelperBackfilled / isFlagBackfilled / isTokenFieldBackfilled omitted -> default false!
  };

  const domain: AccessDomainConfig = {
    directory: dir,
    kinds,
    entityKindFor: () => taskKind,
    ownedFor: () => (t) => (actorEq(t, acmeEditor) ? pol : NOTHING),
    specialFieldsFor: () => unbackfilledSf,
  };
  const resolveContext = (): AccessRequestContext => ({
    origin: "identified",
    identification: { user: alice },
    context: [["org", "acme"]],
  });

  const seenQs: Record<string, unknown>[] = [];
  const fastSi = createMockSeneca(backing, (q) => seenQs.push({ ...q }));
  SenecaAccess.call(fastSi, {
    fastPath: true,
    switches: { specialFields: true },
    domain,
    resolveContext,
  });

  const plainSi = createMockSeneca(backing);
  SenecaAccess.call(plainSi, {
    fastPath: false,
    domain,
    resolveContext,
  });

  const fastList = (await fastSi.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: {},
  })) as Record<string, unknown>[];
  const plainList = (await plainSi.call({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: {},
  })) as Record<string, unknown>[];

  assert.deepEqual(
    fastList.map((r) => r["id"]),
    ["legacy1"],
  );
  assert.deepEqual(
    fastList.map((r) => r["id"]),
    plainList.map((r) => r["id"]),
  );
  // Confirm unbackfilled special fields were NOT pushed into the store query!
  assert.equal(seenQs.length, 1);
  assert.equal("_sa_status" in seenQs[0]!, false);
  assert.equal("_sa_not_conf" in seenQs[0]!, false);
  assert.equal("_sa_scope_tokens" in seenQs[0]!, false);
});

test("Stage 5D regression: domain save recomputes derivedFor on materialized stamped entity", async () => {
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
  // Policy requires derived %permitted = true on save!
  const pol = grant([
    [["sys", "entity"], ["cmd", "save"], ["name", "task"], ["%permitted", true]],
  ]);

  const sfConfig: EntitySpecialFieldsConfig = {
    helpers: [
      {
        name: "_sa_permission",
        fields: ["permission"],
        injective: true,
        total: true,
        token: (vs) => vs[0],
      },
    ],
  };

  const backing = new Map<string, Record<string, unknown>>();
  const si = createMockSeneca(backing);
  SenecaAccess.call(si, {
    fastPath: true,
    switches: { specialFields: true },
    domain: {
      directory: dir,
      kinds,
      entityKindFor: () => taskKind,
      ownedFor: () => (t) => (actorEq(t, acmeEditor) ? pol : NOTHING),
      specialFieldsFor: () => sfConfig,
    },
    resolveContext: () => ({
      origin: "identified",
      identification: { user: alice },
      context: [["org", "acme"]],
      derivedFor: (ent) => [["permitted", ent["_sa_permission"] === true]],
    }),
  });

  // Spoofed _sa_permission: true with permission: false MUST be stamped to false BEFORE derivedFor runs -> DENIED!
  await assert.rejects(
    () =>
      si.call({
        sys: "entity",
        cmd: "save",
        name: "task",
        ent: { id: "d1", org_id: "acme", permission: false, _sa_permission: true },
      }),
    /Entity save denied/,
  );
  assert.equal(backing.has("d1"), false);

  // Genuine permission: true (even if client sent stale _sa_permission: false) stamps to true -> ALLOWED!
  await si.call({
    sys: "entity",
    cmd: "save",
    name: "task",
    ent: { id: "d2", org_id: "acme", permission: true, _sa_permission: false },
  });
  assert.equal(backing.get("d2")?.["_sa_permission"], true);
});

test("Stage 5D regression: stamping preserves non-enumerable own scalar properties on plain entities", async () => {
  const backing = new Map<string, Record<string, unknown>>();
  const si = createMockSeneca(backing);
  const pol = grant([[["sys", "entity"], ["cmd", "save"], ["name", "task"], ["@status", "open"]]]);

  SenecaAccess.call(si, {
    fastPath: true,
    switches: { specialFields: true },
    policy: pol,
    specialFieldsFor: () => ({
      helpers: [
        {
          name: "_sa_status",
          fields: ["status"],
          injective: true,
          total: true,
          token: (vs) => vs[0],
        },
      ],
    }),
  });

  // Plain entity with a NON-ENUMERABLE scalar `status: "open"` property!
  const ent: Record<string, unknown> = { id: "ne1" };
  Object.defineProperty(ent, "status", {
    value: "open",
    enumerable: false,
    writable: true,
    configurable: true,
  });

  const saved = (await si.call({
    sys: "entity",
    cmd: "save",
    name: "task",
    ent,
  })) as Record<string, unknown>;
  assert.equal(saved["_sa_status"], "open");
  // Non-enumerable status must have been preserved through stamping (not stripped by object spread!).
  assert.equal(backing.get("ne1")?.["_sa_status"], "open");
});

test("Stage 5D regression: lazy bounded helperEnrichedParts avoids Cartesian blowup on 16 independent OR declarations", () => {
  const declarations = Array.from({ length: 16 }, (_, i) => ({
    name: `d_${i}`,
    value: true,
    condition: condOr(condEquals(`a_${i}`, true), condEquals(`b_${i}`, true)),
  }));
  const pattern: [string, string | boolean][] = [
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
    ...declarations.map((d): [string, boolean] => [`%${d.name}`, true]),
  ];
  const pol = grant([pattern]);
  const loadMsg = queryOf([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  const unrelatedSf: EntitySpecialFieldsConfig = {
    helpers: [
      {
        name: "_sa_unrelated",
        fields: ["org_id"],
        token: (vs) => vs[0],
      },
    ],
    isHelperBackfilled: () => true,
  };

  const t0 = performance.now();
  const compiled = compileDirectPushdown({
    policy: pol,
    message: loadMsg,
    declarations,
    specialFields: unrelatedSf,
    reservedPrefix: "_sa_",
    normalize: false,
    projectFields: false,
    store: resolveStoreProfile({ storeProfile: "memStore" }),
  });
  const elapsedMs = performance.now() - t0;

  assert.ok(compiled !== undefined);
  assert.ok(elapsedMs < 100, `Expected <100ms compilation without Cartesian blowup, got ${elapsedMs}ms`);
  assert.equal(countConditionParts(compiled.combined, 256), 257);
  // Exceeds MAX_HELPER_ENRICHED_PARTS -> retains unexpanded combined condition and returns undefined!
  assert.equal(compiled.helperEnrichedParts, undefined);
});

test("Stage 5D regression: auto-ID creates fail closed when helpers, flags, or carried actor tokenField depend on id", async () => {
  // 1. Direct mode: helper reading "id" refuses create without id, succeeds with explicit id.
  const directBacking = new Map<string, Record<string, unknown>>();
  const directSi = createMockSeneca(directBacking);
  SenecaAccess.call(directSi, {
    fastPath: true,
    switches: { specialFields: true },
    policy: grant([[]]),
    specialFieldsFor: () => ({
      helpers: [
        {
          name: "_sa_id_tok",
          fields: ["id"],
          injective: true,
          total: true,
          token: (vs) => `ID:${String(vs[0])}`,
        },
      ],
    }),
  });
  await assert.rejects(
    () =>
      directSi.call({
        sys: "entity",
        cmd: "save",
        name: "task",
        ent: { status: "open" },
      }),
    /explicit id/,
  );
  assert.equal(directBacking.size, 0);

  await directSi.call({
    sys: "entity",
    cmd: "save",
    name: "task",
    ent: { id: "explicit_1", status: "open" },
  });
  assert.equal(directBacking.get("explicit_1")?.["_sa_id_tok"], "ID:explicit_1");

  // 2. Domain mode: carried actor record (recordOf: "project") with tokenField refuses auto-ID create!
  const kinds: Kinds = [
    { name: "user", sort: PLAIN },
    { name: "role", sort: PLAIN },
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id") },
  ];
  const projectRecordKind: EntityKind = { carries: ["org"], recordOf: "project", closed: false };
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
  const domBacking = new Map<string, Record<string, unknown>>();
  const domSi = createMockSeneca(domBacking);
  SenecaAccess.call(domSi, {
    fastPath: true,
    switches: { specialFields: true },
    domain: {
      directory: dir,
      kinds,
      entityKindFor: () => projectRecordKind,
      ownedFor: () => (t) => (actorEq(t, acmeEditor) ? grant([[]]) : NOTHING),
      specialFieldsFor: () => ({
        tokenField: "_sa_scope_tokens",
        flags: [
          {
            name: "_sa_not_sys",
            flagValue: "yes",
            predicate: condNot(condEquals("id", "system")),
          },
        ],
      }),
    },
    resolveContext: () => ({
      origin: "identified",
      identification: { user: alice },
      context: [["org", "acme"]],
    }),
  });

  await assert.rejects(
    () =>
      domSi.call({
        sys: "entity",
        cmd: "save",
        name: "project",
        ent: { org_id: "acme" },
      }),
    /explicit id/,
  );
  assert.equal(domBacking.size, 0);

  await domSi.call({
    sys: "entity",
    cmd: "save",
    name: "project",
    ent: { id: "p_new", org_id: "acme" },
  });
  assert.equal(domBacking.get("p_new")?.["_sa_not_sys"], "yes");
  assert.deepEqual(domBacking.get("p_new")?.["_sa_scope_tokens"], [
    "*",
    "org:t:acme",
    "project:t:p_new",
  ]);
});

test("Stage 8 regression: Seneca entity clone$() preserves id$/auto$/merge$ directives during special-field stamping and ownership filling", async () => {
  const kinds: Kinds = [
    { name: "user", sort: carried("owner_id") },
    { name: "role", sort: PLAIN },
    { name: "org", sort: carried("org_id") },
  ];
  const taskKind: EntityKind = { carries: ["org", "user"], closed: false };
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const editor = actor("role", "editor");
  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [editor, [["org_id", "acme"]]],
    ]),
    [[alice, editor]],
  );
  const sf: EntitySpecialFieldsConfig = {
    helpers: [
      {
        name: "_sa_org_owner",
        fields: ["org_id", "owner_id"],
        injective: true,
        token: ([o, u]) => (typeof o === "string" && typeof u === "string" ? `${o}#${u}` : undefined),
      },
    ],
  };

  for (const fastPath of [false, true]) {
    let persistedEnt: Record<string, unknown> | undefined;
    const si = createMockSeneca(new Map());
    si.add("sys:entity,cmd:save", (msg, reply) => {
      persistedEnt = msg["ent"] as Record<string, unknown>;
      reply(null, persistedEnt);
    });
    SenecaAccess.call(si, {
      fastPath,
      domain: {
        directory: dir,
        kinds,
        entityKindFor: () => taskKind,
        ownedFor: () => (t) =>
          actorEq(t, editor)
            ? grant([[["sys", "entity"], ["cmd", "save"], ["name", "task"]]])
            : NOTHING,
        limits: NO_LIMITS,
        specialFieldsFor: () => sf,
      },
      resolveContext: () => ({
        origin: "identified",
        identification: { user: alice },
        context: [
          ["org", "acme"],
          ["user", "alice"],
        ],
      }),
    });

    // Mimic real `seneca-entity`'s `clone$()` which strips `$` directives (`id$`, `auto$`, `merge$`).
    const makeSenecaLikeEntity = (fields: Record<string, unknown>): Record<string, unknown> => {
      const ent: Record<string, unknown> = { ...fields };
      ent["data$"] = () => {
        const clean: Record<string, unknown> = {};
        for (const [k, v] of Object.entries(ent)) {
          if (!k.endsWith("$")) clean[k] = v;
        }
        return clean;
      };
      ent["clone$"] = () => makeSenecaLikeEntity((ent["data$"] as () => Record<string, unknown>)());
      return ent;
    };

    const sent = makeSenecaLikeEntity({
      id$: "explicit_id_1",
      merge$: false,
      org_id: "acme",
      title: "created-with-id$",
      _sa_org_owner: "spoofed",
    });

    await si.call({
      sys: "entity",
      cmd: "save",
      name: "task",
      ent: sent,
    });

    assert.ok(persistedEnt !== undefined);
    assert.equal(persistedEnt["id$"], "explicit_id_1");
    assert.equal(persistedEnt["merge$"], false);
    assert.equal(persistedEnt["owner_id"], "alice");
    if (fastPath) {
      assert.equal(persistedEnt["_sa_org_owner"], "acme#alice");
    }
  }
});

