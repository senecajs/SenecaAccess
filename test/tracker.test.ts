import test from "node:test";
import assert from "node:assert/strict";

import {
  AccessDeniedError,
  SenecaAccess,
  type AccessDomainConfig,
  type AccessRequestContext,
  type SenecaLike,
  type SenecaPriorHandler,
} from "../src/access.ts";
import { TRACKER_ENTITIES, TRACKER_SCENARIOS } from "../src/gen/scenarios.ts";
import { excluding, fixed, grant, type Policy, type StoredPolicy } from "../src/policy.ts";
import {
  NOTHING,
  PLAIN,
  actor,
  actorEq,
  carried,
  directoryOfRecords,
  lookupActorMap,
  ownedBy,
  reach,
  type Actor,
  type Kinds,
  type Membership,
  type Scope,
} from "../src/reach.ts";
import type { EntityKind } from "../src/context.ts";
import type { Identification, Limits } from "../src/bounds.ts";

/** Minimal prior-chain Seneca harness for exercising real SenecaAccess domain wiring. */
function createDomainHarness(seed: Record<string, Record<string, Record<string, unknown>>>) {
  const tables = new Map<string, Map<string, Record<string, unknown>>>();
  for (const [name, entries] of Object.entries(seed)) {
    const map = new Map<string, Record<string, unknown>>();
    for (const [id, rec] of Object.entries(entries)) {
      map.set(id, { id, ...rec });
    }
    tables.set(name, map);
  }
  const getTable = (name: string) => {
    let t = tables.get(name);
    if (!t) {
      t = new Map();
      tables.set(name, t);
    }
    return t;
  };

  const stacks = new Map<string, SenecaPriorHandler[]>();
  const inwards: Array<(spec: { ctx: Record<string, unknown>; data: { msg: Record<string, unknown>; meta?: Record<string, unknown> } }) => unknown> = [];

  const keyOf = (pat: string | Record<string, unknown>): string => {
    if (typeof pat === "string") {
      return pat
        .split(",")
        .map((s) => s.trim())
        .filter(Boolean)
        .sort()
        .join(",");
    }
    return Object.entries(pat)
      .map(([k, v]) => `${k}:${String(v)}`)
      .sort()
      .join(",");
  };

  const add = (pat: string | Record<string, unknown>, fn: SenecaPriorHandler): SenecaLike => {
    const k = keyOf(pat);
    const list = stacks.get(k) ?? [];
    list.push(fn);
    stacks.set(k, list);
    return seneca;
  };

  const invokeAt = (
    k: string,
    idx: number,
    msg: Record<string, unknown>,
    reply: (err: Error | null, res?: unknown) => void,
  ) => {
    const stack = stacks.get(k) ?? [];
    const fn = stack[idx];
    if (!fn) return reply(new Error(`No handler for ${k}`));
    const self: SenecaLike = {
      ...seneca,
      prior(pMsg, pReply) {
        invokeAt(k, idx - 1, pMsg, pReply);
      },
    };
    fn.call(self, msg, reply);
  };

  const seneca: SenecaLike & { actAsync(msg: Record<string, unknown>): Promise<unknown> } = {
    add,
    prior() {
      throw new Error("prior called outside action");
    },
    inward(hook) {
      inwards.push(hook);
      return seneca;
    },
    act(msg, reply) {
      for (const hook of inwards) {
        const res = hook({ ctx: {}, data: { msg } }) as { op?: string; out?: { error?: Error } } | undefined;
        if (res?.op === "stop" && res.out?.error) {
          return reply(res.out.error);
        }
      }
      const k =
        msg["sys"] === "entity"
          ? keyOf({ sys: "entity", cmd: msg["cmd"] })
          : keyOf({ role: msg["role"], cmd: msg["cmd"] });
      const stack = stacks.get(k) ?? [];
      invokeAt(k, stack.length - 1, msg, reply);
    },
    actAsync(msg) {
      return new Promise((resolve, reject) => {
        seneca.act!(msg, (err, res) => (err ? reject(err) : resolve(res)));
      });
    },
  };

  add("sys:entity,cmd:load", (msg, reply) => {
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    const row = getTable(String(msg["name"])).get(String(q["id"]));
    reply(null, row ? { ...row } : null);
  });
  add("sys:entity,cmd:list", (msg, reply) => {
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    const all = [...getTable(String(msg["name"])).values()].filter((row) =>
      Object.entries(q).every(([k, v]) => row[k] === v),
    );
    reply(null, all.map((r) => ({ ...r })));
  });
  add("sys:entity,cmd:save", (msg, reply) => {
    const ent = { ...(msg["ent"] as Record<string, unknown>) };
    const id = String(ent["id"] ?? `auto-${getTable(String(msg["name"])).size + 1}`);
    ent["id"] = id;
    getTable(String(msg["name"])).set(id, ent);
    reply(null, { ...ent });
  });
  add("sys:entity,cmd:remove", (msg, reply) => {
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    getTable(String(msg["name"])).delete(String(q["id"]));
    reply(null, null);
  });
  add("role:report,cmd:project", (_msg, reply) => reply(null, { ok: true }));

  return { seneca, tables };
}

test("All 5 Aontu-generated TRACKER_SCENARIOS pass through prior-layered SenecaAccess domain mode", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "team", sort: PLAIN, requires: ["org"] },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ];

  // Verify Aontu-generated TRACKER_ENTITIES ownershipFields carry the `_id` suffix!
  assert.deepEqual(TRACKER_ENTITIES.task.ownershipFields, ["org_id", "project_id"]);
  assert.deepEqual(TRACKER_ENTITIES.note.ownershipFields, ["org_id", "project_id", "user_id"]);

  const taskKind: EntityKind = {
    carries: ["org", "project"],
    closed: TRACKER_ENTITIES.task.closed,
  };
  const noteKind: EntityKind = {
    carries: ["org", "project", "user"],
    closed: TRACKER_ENTITIES.note.closed,
    fillsUser: true,
  };

  const alice = actor("user", "alice");
  const bob = actor("user", "bob");
  const carol = actor("user", "carol");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const p2 = actor("project", "p2");
  const frozen = actor("project", "frozen");
  const eng = actor("team", "eng");
  const acmeEditor = actor("role", "acmeEditor");
  const initechViewer = actor("role", "initechViewer");
  const notesAdmin = actor("role", "notesAdmin");

  const records = lookupActorMap([
    [alice, []],
    [bob, []],
    [carol, []],
    [acme, []],
    [initech, []],
    [p1, [["org_id", "acme"]]],
    [p2, [["org_id", "initech"]]],
    [frozen, [["org_id", "acme"]]],
    [eng, [["org_id", "acme"]]],
    [acmeEditor, [["org_id", "acme"]]],
    [initechViewer, [["org_id", "initech"]]],
    [notesAdmin, [["org_id", "acme"]]],
  ]);

  const memberships: readonly Membership[] = [
    [alice, eng],
    [eng, acmeEditor],
    [acmeEditor, acme],
    [bob, initechViewer],
    [carol, notesAdmin],
  ];

  const dir = directoryOfRecords(kinds, records, memberships);

  const acmeEditorPol: Policy = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "remove"], ["name", "task"]],
    ]),
    [[["@confidential", true]]],
  );
  const initechViewerPol: Policy = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"]],
  ]);
  const notesAdminPol: Policy = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "note"]],
    [["sys", "entity"], ["cmd", "save"], ["name", "note"]],
    [["sys", "entity"], ["cmd", "remove"], ["name", "note"]],
  ]);

  const ownedFor = () => (target: Actor): Policy => {
    if (actorEq(target, acmeEditor)) return acmeEditorPol;
    if (actorEq(target, initechViewer)) return initechViewerPol;
    if (actorEq(target, notesAdmin)) return notesAdminPol;
    return NOTHING;
  };

  const noWrites = excluding(grant([[]]), [
    [["cmd", "save"]],
    [["cmd", "remove"]],
  ]);
  const limits: Limits = {
    bound: (target) => (actorEq(target, frozen) ? noWrites : undefined),
  };

  const { seneca, tables } = createDomainHarness({
    task: {
      t1: { org_id: "acme", project_id: "p1", title: "Public task" },
      t2: { org_id: "acme", project_id: "p1", title: "Secret task", confidential: true },
      t3: { org_id: "initech", project_id: "p2", title: "Initech task" },
      t4: { org_id: "acme", project_id: "frozen", title: "Frozen task" },
    },
    note: {
      n1: { org_id: "acme", project_id: "p1", user_id: "carol", body: "Carol note" },
    },
  });

  let activeCtx: AccessRequestContext = {
    origin: "identified",
    identification: { user: alice },
    context: [],
  };

  const domain: AccessDomainConfig = {
    directory: dir,
    kinds,
    entityKindFor: (msg) =>
      msg["name"] === "task" ? taskKind : msg["name"] === "note" ? noteKind : undefined,
    ownedFor,
    limits,
  };

  SenecaAccess.call(seneca, {
    domain,
    resolveContext: () => activeCtx,
  });

  // Scenario 1: aliceListP1TasksDynamo -> filtered_subset (sees t1, excludes confidential t2 and initech t3)
  assert.equal(TRACKER_SCENARIOS["aliceListP1TasksDynamo"]!.expected, "filtered_subset");
  activeCtx = {
    origin: "identified",
    identification: { user: alice },
    context: [["org", "acme"], ["project", "p1"]],
  };
  const aliceTasks = (await seneca.actAsync({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: {},
  })) as Array<Record<string, unknown>>;
  assert.deepEqual(aliceTasks.map((t) => t["id"]), ["t1"]);

  // Scenario 2: aliceLoadInitechTaskNull -> return_null
  assert.equal(TRACKER_SCENARIOS["aliceLoadInitechTaskNull"]!.expected, "return_null");
  activeCtx = { origin: "identified", identification: { user: alice }, context: [] };
  assert.equal(
    await seneca.actAsync({ sys: "entity", cmd: "load", name: "task", q: { id: "t3" } }),
    null,
  );

  // Scenario 3: aliceUpdateFrozenBlocked -> deny_error (place bound on `frozen` blocks update)
  assert.equal(TRACKER_SCENARIOS["aliceUpdateFrozenBlocked"]!.expected, "deny_error");
  await assert.rejects(
    () =>
      seneca.actAsync({
        sys: "entity",
        cmd: "save",
        name: "task",
        ent: { id: "t4", org_id: "acme", project_id: "frozen", title: "Edited" },
      }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );

  // Scenario 4: bobListInitechTasksSql -> filtered_subset (sees only Initech t3)
  assert.equal(TRACKER_SCENARIOS["bobListInitechTasksSql"]!.expected, "filtered_subset");
  activeCtx = { origin: "identified", identification: { user: bob }, context: [] };
  const bobTasks = (await seneca.actAsync({
    sys: "entity",
    cmd: "list",
    name: "task",
    q: {},
  })) as Array<Record<string, unknown>>;
  assert.deepEqual(bobTasks.map((t) => t["id"]), ["t3"]);

  // Scenario 5: carolDeleteNoteBounded -> deny_error (bounded credential barred on closed `note` kind)
  assert.equal(TRACKER_SCENARIOS["carolDeleteNoteBounded"]!.expected, "deny_error");
  const carolRoToken: Identification = {
    user: carol,
    credential: [[[["org", "acme"]], grant([[["cmd", "load"]]])]],
  };
  activeCtx = { origin: "identified", identification: carolRoToken, context: [] };
  await assert.rejects(
    () => seneca.actAsync({ sys: "entity", cmd: "remove", name: "note", q: { id: "n1" } }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );
  assert.equal(tables.get("note")!.has("n1"), true);

  // Bonus: create fills empty ownership fields (`org_id` from `project: p1` record) and persists them!
  activeCtx = {
    origin: "identified",
    identification: { user: alice },
    context: [["project", "p1"]],
  };
  const created = (await seneca.actAsync({
    sys: "entity",
    cmd: "save",
    name: "task",
    ent: { id: "t5", title: "Filled from context" },
  })) as Record<string, unknown>;
  assert.equal(created["org_id"], "acme");
  assert.equal(created["project_id"], "p1");
  assert.equal(tables.get("task")!.get("t5")!["org_id"], "acme");
});

test("TrackerExamples.lean end-to-end issue visibility, updates, and non-entity report message", async () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "team", sort: PLAIN },
  ];
  const issue: EntityKind = { carries: ["org", "project"] };

  const u0 = actor("user", "u0");
  const t0 = actor("team", "t0");
  const g1 = actor("team", "g1");
  const o0 = actor("org", "o0");
  const o1 = actor("org", "o1");
  const p0 = actor("project", "p0");
  const p1 = actor("project", "p1");
  const q0 = actor("project", "q0");

  const records = lookupActorMap([
    [u0, []],
    [o0, []],
    [o1, []],
    [p0, [["org_id", "o0"]]],
    [p1, [["org_id", "o0"]]],
    [q0, [["org_id", "o1"]]],
    [t0, [["org_id", "o0"], ["project_id", "p0"]]],
    [g1, [["org_id", "o1"]]],
  ]);
  const dir = directoryOfRecords(kinds, records, [[u0, t0], [u0, o0], [u0, g1]]);

  assert.deepEqual(reach(dir, u0), [
    [u0, [["user", "u0"]]],
    [t0, [["org", "o0"], ["project", "p0"]]],
    [o0, [["org", "o0"]]],
    [g1, [["org", "o1"]]],
  ]);

  const stored = lookupActorMap<StoredPolicy>([
    [
      o0,
      [[[[["sys", fixed("entity")], ["cmd", fixed("load")], ["name", fixed("issue")]]], [[["@confidential", fixed(true)]]]]],
    ],
    [
      t0,
      [[
        [
          [["sys", fixed("entity")], ["cmd", fixed("load")], ["name", fixed("issue")]],
          [["role", fixed("report")], ["cmd", fixed("project")]],
        ],
        [],
      ]],
    ],
    [
      g1,
      [[
        [
          [["sys", fixed("entity")], ["cmd", fixed("load")], ["name", fixed("issue")], ["@public", fixed(true)]],
          [["sys", fixed("entity")], ["cmd", fixed("load")], ["name", fixed("issue")], ["%assignee", fixed(true)]],
        ],
        [],
      ]],
    ],
  ]);

  const { seneca } = createDomainHarness({
    issue: {
      i1: { org_id: "o0", project_id: "p0", assignee_id: "u0", state: "open" },
      i2: { org_id: "o0", project_id: "p0", assignee_id: "u0", state: "closed", confidential: true },
      i5: { org_id: "o0", project_id: "p1", assignee_id: "u0", state: "open", confidential: true },
      i8: { org_id: "o0", project_id: "p1", state: "open", confidential: "true" }, // string "true" != bool true!
      i9: { org_id: "o1", project_id: "q0", state: "open", public: true },
      i10: { org_id: "o1", project_id: "q0", assignee_id: "u0", state: "open" },
      i11: { org_id: "o1", project_id: "q0", state: "open" },
    },
  });

  let activeScope: Scope = [];
  SenecaAccess.call(seneca, {
    domain: {
      directory: dir,
      kinds,
      entityKindFor: (msg) => (msg["name"] === "issue" ? issue : undefined),
      ownedFor: (u) => ownedBy(stored, u.id),
    },
    guardMessage: (msg) => msg["role"] === "report",
    resolveContext: () => ({
      origin: "identified",
      identification: { user: u0 },
      context: activeScope,
      derivedFor: (ent) =>
        ent["assignee_id"] === "u0" && ent["state"] === "open" ? [["assignee", true]] : [],
    }),
  });

  // In p0: t0 allows confidential i2 too!
  activeScope = [["org", "o0"], ["project", "p0"]];
  const inP0 = (await seneca.actAsync({ sys: "entity", cmd: "list", name: "issue", q: {} })) as Array<Record<string, unknown>>;
  assert.deepEqual(inP0.map((e) => e["id"]), ["i1", "i2"]);

  // In o0: i5 excluded (bool confidential), i8 allowed (string "true" != bool true!).
  activeScope = [["org", "o0"]];
  const inO0 = (await seneca.actAsync({ sys: "entity", cmd: "list", name: "issue", q: {} })) as Array<Record<string, unknown>>;
  assert.deepEqual(inO0.map((e) => e["id"]), ["i1", "i2", "i8"]);

  // In o1: guest g1 sees public i9 and derived %assignee i10, not i11.
  activeScope = [["org", "o1"]];
  const inO1 = (await seneca.actAsync({ sys: "entity", cmd: "list", name: "issue", q: {} })) as Array<Record<string, unknown>>;
  assert.deepEqual(inO1.map((e) => e["id"]), ["i9", "i10"]);

  // Non-entity message `role:report,cmd:project` allowed in p0 (t0), refused in p1.
  activeScope = [["org", "o0"], ["project", "p0"]];
  assert.deepEqual(await seneca.actAsync({ role: "report", cmd: "project" }), { ok: true });
  activeScope = [["org", "o0"], ["project", "p1"]];
  await assert.rejects(
    () => seneca.actAsync({ role: "report", cmd: "project" }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );
});
