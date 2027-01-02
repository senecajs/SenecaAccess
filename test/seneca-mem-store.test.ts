import test from "node:test";
import assert from "node:assert/strict";
import { SenecaAccess, excluding, grant } from "../src/index.ts";

async function loadRealSeneca(): Promise<{
  Seneca: (opts?: Record<string, unknown>) => any;
  Entity: unknown;
  MemStore: unknown;
} | null> {
  try {
    const senecaMod = await import("seneca");
    const entityMod = await import("seneca-entity").catch(() => import("@seneca/entity" as string));
    const memMod = await import("seneca-mem-store").catch(() => import("@seneca/mem-store" as string));
    const rawSeneca = (senecaMod.default ?? senecaMod) as (opts?: Record<string, unknown>) => any;
    return {
      Seneca: (opts?: Record<string, unknown>) =>
        rawSeneca({
          default_plugins: { "mem-store": false },
          ...(opts ?? {}),
        }),
      Entity: entityMod.default ?? entityMod,
      MemStore: memMod.default ?? memMod,
    };
  } catch (err) {
    if (process.env["CI"] === "true") {
      throw err;
    }
    return null;
  }
}

test("real Seneca + seneca-entity + @seneca/mem-store prior integration", async (t) => {
  const deps = await loadRealSeneca();
  if (deps === null) {
    t.skip("seneca/seneca-entity/@seneca/mem-store not installed in offline sandbox (enforced in CI)");
    return;
  }

  const acmeEditor = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "acme"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "task"], ["@org_id", "acme"], ["@owner_id", "alice"]],
      [["sys", "entity"], ["cmd", "remove"], ["name", "task"], ["@org_id", "acme"], ["@owner_id", "alice"]],
    ]),
    [[["cmd", "save"], ["@archived", true]]],
  );

  // Seed directly into a Seneca + mem-store instance BEFORE layering SenecaAccess,
  // or via an unrestricted seed policy, then verify SenecaAccess enforcement.
  let activePolicy = grant([[]]);

  const si = deps
    .Seneca({ log: "silent", debug: { undead: true } })
    .use(deps.Entity, { mem_store: false })
    .use(deps.MemStore)
    .use(SenecaAccess, {
      resolveContext: () => ({ origin: "identified", policy: activePolicy }),
    });

  await si.ready();

  const saveAsync = (ent: any) =>
    new Promise<any>((resolve, reject) =>
      ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
    );
  const loadAsync = (ent: any, id: string) =>
    new Promise<any>((resolve, reject) =>
      ent.load$(id, (err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
    );
  const listAsync = (ent: any, q: Record<string, unknown>) =>
    new Promise<any[]>((resolve, reject) =>
      ent.list$(q, (err: Error | null, res: any[]) => (err ? reject(err) : resolve(res))),
    );

  // Seed three tasks (2 in acme, 1 in initech)
  const t1 = await saveAsync(si.make("task", { org_id: "acme", project_id: "p1", owner_id: "alice", archived: false }));
  const t2 = await saveAsync(si.make("task", { org_id: "acme", project_id: "p1", owner_id: "bob", archived: true }));
  const t3 = await saveAsync(si.make("task", { org_id: "initech", project_id: "x1", owner_id: "carol", archived: false }));

  // Switch to acmeEditor policy
  activePolicy = acmeEditor;

  // 1. Load allowed Acme task succeeds; refused Initech load by ID returns null
  const loaded1 = await loadAsync(si.make("task"), t1.id);
  assert.equal(loaded1?.id, t1.id);

  const loaded3 = await loadAsync(si.make("task"), t3.id);
  assert.equal(loaded3, null);

  // 2. List returns only Acme tasks (t1, t2), never Initech t3
  const listed = await listAsync(si.make("task"), {});
  const listedIds = listed.map((r) => r.id).sort();
  assert.deepEqual(listedIds, [t1.id, t2.id].sort());

  // 3. Updating bob's archived t2 is refused (stored record fails check)
  await assert.rejects(() =>
    saveAsync(si.make("task", { id: t2.id, org_id: "acme", project_id: "p1", owner_id: "alice", archived: false })),
  );

  // 4. Updating unreadable Initech t3 with allowed acme/alice fields MUST also be refused!
  await assert.rejects(() =>
    saveAsync(si.make("task", { id: t3.id, org_id: "acme", project_id: "p1", owner_id: "alice", archived: false })),
  );

  await si.close();
});

test("real Seneca + seneca-entity + seneca-mem-store Stage 2 domain mode (reach, fill-on-create, bounds)", async (t) => {
  const deps = await loadRealSeneca();
  if (deps === null) {
    t.skip("seneca/seneca-entity/seneca-mem-store not installed in offline sandbox (enforced in CI)");
    return;
  }

  const {
    NOTHING,
    PLAIN,
    actor,
    actorEq,
    carried,
    directoryOfRecords,
    lookupActorMap,
  } = await import("../src/index.ts");

  const kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "team", sort: PLAIN, requires: ["org"] },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ] as const;

  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const p1 = actor("project", "p1");
  const frozen = actor("project", "frozen");
  const eng = actor("team", "eng");
  const acmeEditor = actor("role", "acmeEditor");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [p1, [["org_id", "acme"]]],
      [frozen, [["org_id", "acme"]]],
      [eng, [["org_id", "acme"]]],
      [acmeEditor, [["org_id", "acme"]]],
    ]),
    [[alice, eng], [eng, acmeEditor], [acmeEditor, acme]],
  );

  const editorPol = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"]],
    [["sys", "entity"], ["cmd", "save"], ["name", "task"]],
    [["sys", "entity"], ["cmd", "remove"], ["name", "task"]],
  ]);
  const noWrites = excluding(grant([[]]), [[["cmd", "save"]], [["cmd", "remove"]]]);

  let activeContext: readonly (readonly [string, string])[] = [["project", "p1"]];
  const si = deps
    .Seneca({ log: "silent", debug: { undead: true } })
    .use(deps.Entity, { mem_store: false })
    .use(deps.MemStore)
    .use(SenecaAccess, {
      domain: {
        directory: dir,
        kinds,
        entityKindFor: (msg) =>
          msg["name"] === "task"
            ? { carries: ["org", "project"], closed: false }
            : undefined,
        ownedFor: () => (target) => (actorEq(target, acmeEditor) ? editorPol : NOTHING),
        limits: {
          bound: (target) => (actorEq(target, frozen) ? noWrites : undefined),
        },
      },
      resolveContext: () => ({
        origin: "identified",
        identification: { user: alice },
        context: activeContext,
      }),
    });

  await si.ready();

  const saveAsync = (ent: any) =>
    new Promise<any>((resolve, reject) =>
      ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
    );
  const loadAsync = (ent: any, id: string) =>
    new Promise<any>((resolve, reject) =>
      ent.load$(id, (err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
    );

  // Create bare task in context [project: p1] -> SenecaAccess fills org_id="acme" & project_id="p1"!
  const created = await saveAsync(si.make("task", { title: "Auto-filled" }));
  assert.equal(created.org_id, "acme");
  assert.equal(created.project_id, "p1");

  const reloaded = await loadAsync(si.make("task"), created.id);
  assert.equal(reloaded?.org_id, "acme");
  assert.equal(reloaded?.project_id, "p1");

  // Create in frozen project is blocked by place bound!
  activeContext = [["project", "frozen"]];
  await assert.rejects(() => saveAsync(si.make("task", { title: "Blocked" })));

  await si.close();
});

test("real Seneca + seneca-entity + seneca-mem-store Stage 3 dual-path preparedRouter and cold-cache divert", async (t) => {
  const deps = await loadRealSeneca();
  if (deps === null) {
    t.skip("seneca/seneca-entity/seneca-mem-store not installed in offline sandbox (enforced in CI)");
    return;
  }

  const {
    NOTHING,
    PLAIN,
    actor,
    actorEq,
    carried,
    directoryOfRecords,
    isUsingNativePatrun,
    lookupActorMap,
  } = await import("../src/index.ts");

  assert.equal(isUsingNativePatrun(), true, "CI must load native patrun@11");

  const kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "team", sort: PLAIN, requires: ["org"] },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ] as const;

  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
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
      [x1, [["org_id", "initech"]]],
      [eng, [["org_id", "acme"]]],
      [acmeEditor, [["org_id", "acme"]]],
    ]),
    [[alice, eng], [eng, acmeEditor], [acmeEditor, acme]],
  );

  const editorPol = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "remove"], ["name", "task"]],
      [["role", "report"], ["cmd", "summary"]],
    ]),
    [[["cmd", "load"], ["@secret", true]]],
  );

  const resultsByMode: Record<string, unknown> = {};

  for (const useFastPath of [false, true]) {
    let warm = false;
    let warmCalls = 0;
    let seeding = true;

    const si = deps
      .Seneca({ log: "silent", debug: { undead: true } })
      .use(deps.Entity, { mem_store: false })
      .use(deps.MemStore)
      .use(SenecaAccess, {
        fastPath: useFastPath,
        switches: { preparedRouter: useFastPath },
        guardMessage: (msg) => msg["role"] === "report" || msg["sys"] === "entity-report",
        isContextWarm: () => seeding || warm,
        warmContext: async () => {
          warmCalls++;
          await new Promise((r) => setTimeout(r, 5));
          warm = true;
        },
        domain: {
          directory: dir,
          kinds,
          entityKindFor: (msg) =>
            msg["name"] === "task"
              ? { carries: ["org", "project"], closed: false }
              : undefined,
          ownedFor: () => (target) => (actorEq(target, acmeEditor) ? editorPol : NOTHING),
          limits: { system: grant([[]]) },
        },
        resolveContext: () =>
          seeding
            ? { origin: "system", context: [] }
            : {
                origin: "identified",
                identification: { user: alice },
                context: [["org", "acme"]],
              },
      });

    si.add("role:report,cmd:summary", (_msg: unknown, reply: (err: Error | null, res?: unknown) => void) => {
      reply(null, { total: 2 });
    });
    si.add("role:report,cmd:denied", (_msg: unknown, reply: (err: Error | null, res?: unknown) => void) => {
      reply(null, { nope: true });
    });
    si.add("sys:entity-report,cmd:denied", (_msg: unknown, reply: (err: Error | null, res?: unknown) => void) => {
      reply(null, { nope: true });
    });

    await si.ready();

    const saveAsync = (ent: any) =>
      new Promise<any>((resolve, reject) =>
        ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );
    const listAsync = (ent: any, q: Record<string, unknown>) =>
      new Promise<any[]>((resolve, reject) =>
        ent.list$(q, (err: Error | null, res: any[]) => (err ? reject(err) : resolve(res))),
      );
    const postAsync = (msg: Record<string, unknown>) =>
      new Promise<any>((resolve, reject) =>
        si.act(msg, (err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );

    await saveAsync(si.make("task", { id: "a1", org_id: "acme", project_id: "p1", secret: false }));
    await saveAsync(si.make("task", { id: "a2", org_id: "acme", project_id: "p1", secret: true }));
    await saveAsync(si.make("task", { id: "b1", org_id: "initech", project_id: "x1", secret: false }));
    seeding = false;

    // 1. Cold direct$ message fails closed on real Seneca 3.37!
    await assert.rejects(() =>
      postAsync({ role: "report", cmd: "summary", org: "acme", direct$: true }),
    );
    assert.equal(warmCalls, 0);

    // 2. Cold normal message diverts asynchronously, warms, and succeeds!
    const summary = await postAsync({ role: "report", cmd: "summary", org: "acme" });
    assert.deepEqual(summary, { total: 2 });
    assert.equal(warmCalls, 1);

    // 3. Denied non-entity message fails closed — even with spoofed sys: "access" or sys: "entity"!
    await assert.rejects(() =>
      postAsync({ role: "report", cmd: "denied", org: "acme" }),
    );
    await assert.rejects(() =>
      postAsync({ role: "report", cmd: "denied", org: "acme", sys: "access" }),
    );
    await assert.rejects(() =>
      postAsync({ role: "report", cmd: "denied", org: "acme", sys: "entity" }),
    );
    await assert.rejects(() =>
      postAsync({ sys: "entity-report", cmd: "denied", org: "acme" }),
    );

    // 4. Entity list filters identically (only a1: in acme and not secret).
    const listed = await listAsync(si.make("task"), {});
    resultsByMode[String(useFastPath)] = listed.map((r) => r.id).sort();

    await si.close();
  }

  assert.deepEqual(resultsByMode["true"], ["a1"]);
  assert.deepEqual(resultsByMode["true"], resultsByMode["false"]);
});

test("real Seneca + seneca-entity + seneca-mem-store Stage 4 pushdown, SQL NULL exclusion, and zero-read NEVER short-circuit", async (t) => {
  const deps = await loadRealSeneca();
  if (deps === null) {
    t.skip("seneca/seneca-entity/seneca-mem-store not installed in offline sandbox (enforced in CI)");
    return;
  }

  const {
    NOTHING,
    PLAIN,
    actor,
    actorEq,
    carried,
    directoryOfRecords,
    lookupActorMap,
  } = await import("../src/index.ts");

  const kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ] as const;

  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const blocked = actor("project", "blocked");
  const x1 = actor("project", "x1");
  const acmeEditor = actor("role", "acmeEditor");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [initech, []],
      [p1, [["org_id", "acme"]]],
      [blocked, [["org_id", "acme"]]],
      [x1, [["org_id", "initech"]]],
      [acmeEditor, [["org_id", "acme"]]],
    ]),
    [[alice, acmeEditor], [acmeEditor, acme]],
  );

  const editorPol = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"]]]),
    [[["@archived", true]]],
  );

  const outcomesByMode: Record<string, Record<string, unknown>> = {};

  for (const mode of [
    { label: "plain", fastPath: false, storeProfile: undefined },
    { label: "memStore", fastPath: true, storeProfile: "memStore" as const },
    { label: "postgresStore", fastPath: true, storeProfile: "postgresStore" as const },
    { label: "dynamoStore", fastPath: true, storeProfile: "dynamoStore" as const },
    { label: "unknownMinimal", fastPath: true, storeProfile: undefined },
  ]) {
    let seeding = true;
    let activeContext: readonly (readonly [string, string])[] = [["org", "acme"]];
    let priorListCalls = 0;

    const si = deps
      .Seneca({ log: "silent", debug: { undead: true } })
      .use(deps.Entity, { mem_store: false })
      .use(deps.MemStore);

    // Count real mem-store list invocations underneath SenecaAccess (via plugin init order)!
    si.use(function countListPlugin(this: any) {
      this.add("sys:entity,cmd:list", function countList(this: any, msg: any, reply: any) {
        if (!seeding) priorListCalls++;
        this.prior(msg, reply);
      });
    });

    si.use(SenecaAccess, {
      fastPath: mode.fastPath,
      ...(mode.storeProfile !== undefined ? { storeProfile: mode.storeProfile } : {}),
      domain: {
        directory: dir,
        kinds,
        entityKindFor: (msg) =>
          msg["name"] === "task"
            ? { carries: ["org", "project"], closed: false }
            : undefined,
        ownedFor: () => (t) => (actorEq(t, acmeEditor) ? editorPol : NOTHING),
        limits: {
          system: grant([[]]),
          bound: (t) => (actorEq(t, blocked) ? NOTHING : undefined),
        },
      },
      resolveContext: () =>
        seeding
          ? { origin: "system", context: [] }
          : {
              origin: "identified",
              identification: { user: alice },
              context: activeContext,
            },
    });

    await si.ready();

    const saveAsync = (ent: any) =>
      new Promise<any>((resolve, reject) =>
        ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );
    const listAsync = (ent: any, q: Record<string, unknown>) =>
      new Promise<any[]>((resolve, reject) =>
        ent.list$(q, (err: Error | null, res: any[]) => (err ? reject(err) : resolve(res))),
      );

    // Row a0 intentionally omits `archived` (NULL/absent!) — MUST be returned!
    await saveAsync(si.make("task", { id: "a0", org_id: "acme", project_id: "p1", status: "open" }));
    await saveAsync(si.make("task", { id: "a1", org_id: "acme", project_id: "p1", status: "open", archived: false }));
    await saveAsync(si.make("task", { id: "a2", org_id: "acme", project_id: "p1", status: "open", archived: true }));
    await saveAsync(si.make("task", { id: "a3", org_id: "acme", project_id: "blocked", status: "open" }));
    await saveAsync(si.make("task", { id: "b1", org_id: "initech", project_id: "x1", status: "open" }));
    seeding = false;

    activeContext = [["project", "p1"]];
    const p1List = await listAsync(si.make("task"), { status: "open" });

    // Blocked project bound -> 0 mem-store reads when fastPath=true!
    const beforeBlocked = priorListCalls;
    activeContext = [["project", "blocked"]];
    const blockedList = await listAsync(si.make("task"), {});
    const afterBlocked = priorListCalls;
    if (mode.fastPath) {
      assert.equal(afterBlocked, beforeBlocked, `${mode.label} should short-circuit with 0 store reads`);
    }

    // Contradictory app query (`org_id: "initech"` in `acme` context) -> 0 store reads when fastPath=true!
    const beforeContra = priorListCalls;
    activeContext = [["org", "acme"]];
    const contraList = await listAsync(si.make("task"), { org_id: "initech" });
    const afterContra = priorListCalls;
    if (mode.fastPath) {
      assert.equal(afterContra, beforeContra, `${mode.label} should short-circuit contradictory appQuery`);
    }

    outcomesByMode[mode.label] = {
      p1: p1List.map((r) => r.id).sort(),
      blocked: blockedList.map((r) => r.id).sort(),
      contra: contraList.map((r) => r.id).sort(),
    };

    await si.close();
  }

  assert.deepEqual(outcomesByMode["plain"], {
    p1: ["a0", "a1"],
    blocked: [],
    contra: [],
  });
  for (const label of ["memStore", "postgresStore", "dynamoStore", "unknownMinimal"]) {
    assert.deepEqual(outcomesByMode[label], outcomesByMode["plain"], `Mode ${label} diverged from plain`);
  }
});


test("real Seneca + seneca-entity + seneca-mem-store Stage 5 special fields stamping, spoof erasure, and read pushdown parity", async (t) => {
  const deps = await loadRealSeneca();
  if (deps === null) {
    t.skip("seneca/seneca-entity/seneca-mem-store not installed in offline sandbox (enforced in CI)");
    return;
  }

  const {
    NOTHING,
    PLAIN,
    actor,
    actorEq,
    carried,
    condEquals,
    condNot,
    directoryOfRecords,
    lookupActorMap,
  } = await import("../src/index.ts");

  const kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ] as const;

  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const x1 = actor("project", "x1");
  const acmeEditor = actor("role", "acmeEditor");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [acme, []],
      [initech, []],
      [p1, [["org_id", "acme"]]],
      [x1, [["org_id", "initech"]]],
      [acmeEditor, [["org_id", "acme"]]],
    ]),
    [[alice, acmeEditor], [acmeEditor, acme]],
  );

  const editorPol = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "task"]],
    ]),
    [[["@confidential", true]]],
  );

  const sfConfig = {
    keys: {
      indexes: [{ partition: ["_sa_org_status"] }, { partition: ["_sa_not_conf"] }],
      required: ["id"],
    },
    helpers: [
      {
        name: "_sa_org_status",
        fields: ["org_id", "status"],
        token: (vs: readonly unknown[]) =>
          typeof vs[0] === "string" && typeof vs[1] === "string"
            ? `${vs[0]}#${vs[1]}`
            : undefined,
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
    isHelperBackfilled: () => true,
    isFlagBackfilled: () => true,
    isTokenFieldBackfilled: () => true,
  };

  const results: Record<string, string[]> = {};
  for (const mode of [
    { label: "plain", fastPath: false, specialFields: false },
    { label: "noSpecial", fastPath: true, specialFields: false },
    { label: "withSpecial", fastPath: true, specialFields: true },
  ]) {
    let seeding = true;
    const seenListQs: Record<string, unknown>[] = [];

    const si = deps
      .Seneca({ log: "silent", debug: { undead: true } })
      .use(deps.Entity, { mem_store: false })
      .use(deps.MemStore);

    si.use(function spyListPlugin(this: any) {
      this.add("sys:entity,cmd:list", function spyList(this: any, msg: any, reply: any) {
        if (!seeding && msg?.q) seenListQs.push({ ...msg.q });
        this.prior(msg, reply);
      });
    });

    si.use(SenecaAccess, {
      fastPath: mode.fastPath,
      switches: { specialFields: mode.specialFields },
      storeProfile: "memStore",
      domain: {
        directory: dir,
        kinds,
        entityKindFor: (msg) =>
          msg["name"] === "task"
            ? { carries: ["org", "project"], closed: false }
            : undefined,
        ownedFor: () => (target) => (actorEq(target, acmeEditor) ? editorPol : NOTHING),
        limits: { system: grant([[]]) },
        specialFieldsFor: () => sfConfig,
      },
      resolveContext: () =>
        seeding
          ? { origin: "system", context: [] }
          : {
              origin: "identified",
              identification: { user: alice },
              context: [["org", "acme"], ["project", "p1"]],
            },
    });

    await si.ready();

    const saveAsync = (ent: any) =>
      new Promise<any>((resolve, reject) =>
        ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );
    const listAsync = (ent: any, q: Record<string, unknown>) =>
      new Promise<any[]>((resolve, reject) =>
        ent.list$(q, (err: Error | null, res: any[]) => (err ? reject(err) : resolve(res))),
      );

    // Seed with spoofed _sa_* values: under withSpecial, SenecaAccess overwrites/clears them!
    const savedA1 = await saveAsync(
      si.make("task", {
        id: "a1",
        org_id: "acme",
        project_id: "p1",
        status: "open",
        _sa_org_status: "SPOOF",
        _sa_not_conf: "SPOOF",
      }),
    );
    const savedA2 = await saveAsync(
      si.make("task", {
        id: "a2",
        org_id: "acme",
        project_id: "p1",
        status: "open",
        confidential: true,
        _sa_not_conf: "yes",
      }),
    );
    await saveAsync(
      si.make("task", { id: "b1", org_id: "initech", project_id: "x1", status: "open" }),
    );

    if (mode.specialFields) {
      assert.equal(savedA1._sa_org_status, "acme#open");
      assert.equal(savedA1._sa_not_conf, "yes");
      assert.deepEqual(savedA1._sa_scope_tokens, ["*", "org:t:acme", "project:t:p1"]);
      assert.equal(savedA2._sa_not_conf, undefined);
      // Missing Keys.required ("id") refused on real Seneca!
      await assert.rejects(() =>
        saveAsync(si.make("task", { org_id: "acme", project_id: "p1", status: "open" })),
      );
    }

    seeding = false;
    const listed = await listAsync(si.make("task"), { status: "open" });
    results[mode.label] = listed.map((r) => r.id).sort();

    if (mode.specialFields) {
      assert.equal(seenListQs.length, 1);
      assert.equal(seenListQs[0]?.["_sa_not_conf"], "yes");
      assert.equal(seenListQs[0]?.["_sa_org_status"], "acme#open");
    }

    await si.close();
  }

  assert.deepEqual(results["plain"], ["a1"]);
  assert.deepEqual(results["noSpecial"], ["a1"]);
  assert.deepEqual(results["withSpecial"], ["a1"]);
});

test("real Seneca + seneca-entity + seneca-mem-store Stage 6 pagination, exact pushdown, and K-way keyed merge parity", async (t) => {
  const deps = await loadRealSeneca();
  if (deps === null) {
    t.skip("seneca/seneca-entity/seneca-mem-store not installed in offline sandbox (enforced in CI)");
    return;
  }

  const {
    NOTHING,
    actor,
    actorEq,
    carried,
    directoryOfRecords,
    lookupActorMap,
  } = await import("../src/index.ts");

  const kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "team", sort: carried("team_id") },
    { name: "user", sort: carried("user_id") },
  ] as const;

  const alice = actor("user", "alice");
  const orgA = actor("org", "a");
  const orgB = actor("org", "b");
  const orgC = actor("org", "c");
  const orgX = actor("org", "x");
  const teamT0 = actor("team", "t0");
  const teamT1 = actor("team", "t1");
  const teamT9 = actor("team", "t9");

  const dir = directoryOfRecords(
    kinds,
    lookupActorMap([
      [alice, []],
      [orgA, []],
      [orgB, []],
      [orgC, []],
      [orgX, []],
      [teamT0, []],
      [teamT1, []],
      [teamT9, []],
    ]),
    [
      [alice, orgA],
      [alice, orgB],
      [alice, teamT1],
    ],
  );

  const sfConfig = {
    keys: {
      indexes: [{ partition: ["org_id"] }, { partition: ["team_id"] }],
      required: ["id"],
    },
  };

  const outcomes: Record<string, unknown> = {};
  for (const mode of [
    { label: "plain", fastPath: false, kway: false, profile: "memStore" as const },
    { label: "noKway", fastPath: true, kway: false, profile: "memStore" as const },
    { label: "memKway", fastPath: true, kway: true, profile: "memStore" as const },
    { label: "dynKway", fastPath: true, kway: true, profile: "dynamoStore" as const },
  ]) {
    let seeding = true;
    const seenListQs: Record<string, unknown>[] = [];

    const si = deps
      .Seneca({ log: "silent", debug: { undead: true } })
      .use(deps.Entity, { mem_store: false })
      .use(deps.MemStore);

    si.use(function spyListPlugin(this: any) {
      this.add("sys:entity,cmd:list", function spyList(this: any, msg: any, reply: any) {
        if (!seeding && msg?.q) seenListQs.push({ ...msg.q });
        this.prior(msg, reply);
      });
    });

    si.use(SenecaAccess, {
      fastPath: mode.fastPath,
      switches: { kwayPagedPlan: mode.kway },
      storeProfile: mode.profile,
      domain: {
        directory: dir,
        kinds,
        entityKindFor: (msg) =>
          msg["name"] === "task" ? { carries: ["org", "team"], closed: false } : undefined,
        ownedFor: () => (target) => {
          if (actorEq(target, orgA)) {
            return grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "a"]]]);
          }
          if (actorEq(target, orgB)) {
            return grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org_id", "b"]]]);
          }
          if (actorEq(target, teamT1)) {
            return grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@team_id", "t1"]]]);
          }
          return NOTHING;
        },
        limits: { system: grant([[]]) },
        specialFieldsFor: () => sfConfig,
      },
      resolveContext: () =>
        seeding
          ? { origin: "system", context: [] }
          : { origin: "identified", identification: { user: alice }, context: [] },
    });

    await si.ready();

    const saveAsync = (ent: any) =>
      new Promise<any>((resolve, reject) =>
        ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );
    const listAsync = (ent: any, q: Record<string, unknown>) =>
      new Promise<any[]>((resolve, reject) =>
        ent.list$(q, (err: Error | null, res: any[]) => (err ? reject(err) : resolve(res))),
      );

    await saveAsync(si.make("task", { id: "d1", org_id: "x", team_id: "t9", priority: 1, title: "denied" }));
    await saveAsync(si.make("task", { id: "o1", org_id: "a", team_id: "t1", priority: 2, title: "overlap" }));
    await saveAsync(si.make("task", { id: "a1", org_id: "a", team_id: "t0", priority: 3, title: "org-a" }));
    await saveAsync(si.make("task", { id: "b1", org_id: "b", team_id: "t0", priority: 4, title: "org-b" }));
    await saveAsync(si.make("task", { id: "c1", org_id: "c", team_id: "t1", priority: 5, title: "team-t1" }));
    seeding = false;

    const page = await listAsync(si.make("task"), {
      sort$: { priority: 1 },
      skip$: 1,
      limit$: 2,
      fields$: ["title"],
    });
    const zero = await listAsync(si.make("task"), { limit$: 0 });

    if (mode.label === "dynKway") {
      // K-way keyed dispatch runs 3 keyed branch queries for `page`, and 0 for `limit$: 0`!
      assert.equal(seenListQs.length, 3);
    }

    outcomes[mode.label] = {
      pageIds: page.map((r) => r.id),
      pageTitles: page.map((r) => r.title),
      pageHasOrg: page.some((r) => r.org_id !== undefined),
      zeroLen: zero.length,
    };

    await si.close();
  }

  assert.deepEqual(outcomes["plain"], {
    pageIds: ["a1", "b1"],
    pageTitles: ["org-a", "org-b"],
    pageHasOrg: false,
    zeroLen: 0,
  });
  assert.deepEqual(outcomes["noKway"], outcomes["plain"]);
  assert.deepEqual(outcomes["memKway"], outcomes["plain"]);
  assert.deepEqual(outcomes["dynKway"], outcomes["plain"]);
});

test("real Seneca + seneca-entity + seneca-mem-store Stage 7 keptReachStamps warm reuse, stamp-bump revocation, and cmd:warm/cmd:invalidate parity", async (t) => {
  const deps = await loadRealSeneca();
  if (deps === null) {
    t.skip("seneca/seneca-entity/seneca-mem-store not installed in offline sandbox (enforced in CI)");
    return;
  }

  const {
    KeptAccessCache,
    NOTHING,
    PLAIN,
    StampedCounter,
    actor,
    actorEq,
    carried,
    directoryOfRecords,
    lookupActorMap,
  } = await import("../src/index.ts");

  const kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ] as const;
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const editors = actor("group", "editors");
  const records = lookupActorMap([
    [alice, []],
    [acme, []],
    [editors, [["org_id", "acme"]]],
  ]);

  const outcomes: Record<string, unknown> = {};
  for (const mode of [
    { label: "plain", fastPath: false, kept: false },
    { label: "noKept", fastPath: true, kept: false },
    { label: "withKept", fastPath: true, kept: true },
  ]) {
    let seeding = true;
    let memberships: Array<readonly [ReturnType<typeof actor>, ReturnType<typeof actor>]> = [
      [alice, editors],
    ];
    const reachCounter = new StampedCounter(1);
    const recordsCounter = new StampedCounter(1);
    const boundsCounter = new StampedCounter(1);
    let domainBuilds = 0;
    const keptCache = new KeptAccessCache<any>();

    const si = deps
      .Seneca({ log: "silent", debug: { undead: true } })
      .use(deps.Entity, { mem_store: false })
      .use(deps.MemStore)
      .use(SenecaAccess, {
        fastPath: mode.fastPath,
        switches: { keptReachStamps: mode.kept },
        storeProfile: "memStore",
        keptCache,
        readStamps: () => ({
          reach: reachCounter.current,
          records: recordsCounter.current,
          bounds: boundsCounter.current,
        }),
        domain: () => {
          if (!seeding) domainBuilds += 1;
          return {
            directory: directoryOfRecords(kinds, records, [...memberships]),
            kinds,
            entityKindFor: (msg) =>
              msg["name"] === "task" ? { carries: ["org"], closed: false } : undefined,
            ownedFor: () => (target) =>
              actorEq(target, editors)
                ? grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"]]])
                : NOTHING,
            limits: { system: grant([[]]) },
          };
        },
        resolveContext: () =>
          seeding
            ? { origin: "system", context: [] }
            : {
                origin: "identified",
                identification: { user: alice },
                context: [],
                stamps: {
                  reach: reachCounter.current,
                  records: recordsCounter.current,
                  bounds: boundsCounter.current,
                },
              },
      });

    await si.ready();

    const saveAsync = (ent: any) =>
      new Promise<any>((resolve, reject) =>
        ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );
    const listAsync = (ent: any, q: Record<string, unknown>) =>
      new Promise<any[]>((resolve, reject) =>
        ent.list$(q, (err: Error | null, res: any[]) => (err ? reject(err) : resolve(res))),
      );
    const actAsync = (msg: Record<string, unknown>) =>
      new Promise<any>((resolve, reject) =>
        si.act(msg, (err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );

    await saveAsync(si.make("task", { id: "t1", org_id: "acme", title: "one" }));
    seeding = false;

    // Pre-warm via `sys:access,cmd:warm`
    const warmRes = await actAsync({ sys: "access", cmd: "warm", user: alice });
    const buildsAfterWarm = domainBuilds;
    const before1 = await listAsync(si.make("task"), {});
    const before2 = await listAsync(si.make("task"), {});
    const buildsAfterHits = domainBuilds;

    if (mode.label === "withKept") {
      assert.equal(warmRes.warmed, true);
      assert.equal(buildsAfterWarm, 1);
      assert.equal(buildsAfterHits, 1, "warm keptCache must serve list calls without rebuilding domain");
      assert.ok(keptCache.metrics.hits >= 2);
    }

    // Revoke membership and bump reach stamp -> immediately returns []!
    reachCounter.applyWrite(() => {
      memberships = [];
    });
    const afterRevoke = await listAsync(si.make("task"), {});

    // Explicit `sys:access,cmd:invalidate` clears cache
    const invRes = await actAsync({ sys: "access", cmd: "invalidate", user: alice });
    assert.equal(invRes.ok, true);
    assert.equal(keptCache.size, 0);

    outcomes[mode.label] = {
      before1: before1.map((r) => r.id),
      before2: before2.map((r) => r.id),
      afterRevoke: afterRevoke.map((r) => r.id),
    };

    await si.close();
  }

  assert.deepEqual(outcomes["plain"], {
    before1: ["t1"],
    before2: ["t1"],
    afterRevoke: [],
  });
  assert.deepEqual(outcomes["noKept"], outcomes["plain"]);
  assert.deepEqual(outcomes["withKept"], outcomes["plain"]);
});

test("Stage 8C: real Seneca 4 + @seneca/entity + @seneca/mem-store shared conformance suite", async (t) => {
  const deps = await loadRealSeneca();
  if (deps === null) {
    t.skip("seneca/@seneca/entity/@seneca/mem-store not installed in offline sandbox (enforced in CI)");
    return;
  }
  const { runStoreConformanceSuite } = await import("./support/store-conformance.ts");
  await runStoreConformanceSuite({
    mountStore: (seneca) => {
      seneca.use(deps.MemStore);
    },
    accessOptions: {
      storeProfile: "memStore",
    },
  });
});


