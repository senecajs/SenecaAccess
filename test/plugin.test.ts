import test from "node:test";
import assert from "node:assert/strict";
import {
  AccessDeniedError,
  SenecaAccess,
  excluding,
  grant,
  resolvePluginOptions,
  type SenecaLike,
  type SenecaPriorHandler,
} from "../src/index.ts";

/**
 * Minimal in-memory Seneca prior-chain harness so unit tests run with zero
 * network/registry dependencies while exercising the exact `this.add` +
 * `this.prior` + `this.inward` plugin protocol.
 */
function createPriorHarness(initialRows: Record<string, Record<string, unknown>>) {
  const rows = new Map<string, Record<string, unknown>>(
    Object.entries(initialRows).map(([id, r]) => [id, { ...r, id }]),
  );
  const chains = new Map<string, SenecaPriorHandler[]>();
  const inwards: Array<
    (spec: { ctx: Record<string, unknown>; data: { msg: Record<string, unknown>; meta?: Record<string, unknown> } }) => unknown
  > = [];

  const keyFor = (pattern: string | Record<string, unknown>) =>
    typeof pattern === "string"
      ? pattern
      : `sys:${String(pattern["sys"])},cmd:${String(pattern["cmd"])}`;

  const invokeChain = (
    key: string,
    index: number,
    msg: Record<string, unknown>,
    reply: (err: Error | null, res?: unknown) => void,
    meta?: Record<string, unknown>,
  ) => {
    const list = chains.get(key) ?? [];
    const fn = list[index];
    if (!fn) {
      return reply(new Error(`No handler for ${key}`));
    }
    const ctxInstance: SenecaLike = {
      add: seneca.add,
      inward: seneca.inward,
      act: (m, cb) => seneca.act!(m, cb),
      prior: (m, cb) => invokeChain(key, index - 1, m, cb, meta),
    };
    fn.call(ctxInstance, msg, reply, meta);
  };

  const seneca: SenecaLike & {
    actAsync: (msg: Record<string, unknown>) => Promise<unknown>;
  } = {
    add(pattern, action) {
      const k = keyFor(pattern);
      const list = chains.get(k) ?? [];
      list.push(action);
      chains.set(k, list);
      return seneca;
    },
    prior() {
      throw new Error("prior called outside action");
    },
    inward(hook) {
      inwards.push(hook);
      return seneca;
    },
    act(msg, reply) {
      for (const hook of inwards) {
        const res = hook({ ctx: {}, data: { msg } }) as
          | { op?: string; out?: { kind?: string; error?: Error } }
          | undefined;
        if (res?.op === "stop" && res.out?.error) {
          return reply(res.out.error);
        }
      }
      const k = `sys:${String(msg["sys"])},cmd:${String(msg["cmd"])}`;
      const list = chains.get(k) ?? [];
      invokeChain(k, list.length - 1, msg, reply);
    },
    actAsync(msg) {
      return new Promise((resolve, reject) => {
        seneca.act!(msg, (err, res) => (err ? reject(err) : resolve(res)));
      });
    },
  };

  // Base store handlers (emulating @seneca/mem-store beneath SenecaAccess priors).
  seneca.add("sys:entity,cmd:load", (msg, reply) => {
    const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
    const id = q["id"];
    if (typeof id === "string") {
      return reply(null, rows.get(id) ? { ...rows.get(id) } : null);
    }
    return reply(null, null);
  });
  seneca.add("sys:entity,cmd:list", (_msg, reply) => {
    reply(null, [...rows.values()].map((r) => ({ ...r })));
  });
  seneca.add("sys:entity,cmd:save", (msg, reply) => {
    const ent = { ...((msg["ent"] as Record<string, unknown>) ?? {}) };
    const id = typeof ent["id"] === "string" ? ent["id"] : `id_${rows.size + 1}`;
    ent["id"] = id;
    rows.set(id, ent);
    reply(null, { ...ent });
  });
  seneca.add("sys:entity,cmd:remove", (msg, reply) => {
    const q = (msg["q"] as Record<string, unknown> | undefined) ?? {};
    const id = q["id"];
    if (typeof id === "string") {
      rows.delete(id);
    }
    reply(null, null);
  });

  return { seneca, rows };
}

test("resolvePluginOptions validates reservedPrefix and turns off switches when fastPath=false", () => {
  const plain = resolvePluginOptions({ fastPath: false });
  assert.equal(plain.reservedPrefix, "_sa_");
  assert.equal(plain.loadRefusal, "return_null");
  assert.equal(plain.switches.preparedRouter, false);
  assert.equal(plain.switches.kwayPagedPlan, false);

  assert.throws(
    () => resolvePluginOptions({ reservedPrefix: "INVALID" }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "invalid_reserved_prefix",
  );
});

test("prior-layered sys:entity load returns null on refusal, list filters as load, update checks both sides", async () => {
  const { seneca, rows } = createPriorHarness({
    t1: { org: "acme", project: "p1", owner: "alice", archived: false },
    t2: { org: "acme", project: "p1", owner: "bob", archived: true },
    t3: { org: "initech", project: "x1", owner: "carol", archived: false },
  });

  const acmeEditor = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org", "acme"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "task"], ["@org", "acme"], ["@owner", "alice"]],
      [["sys", "entity"], ["cmd", "remove"], ["name", "task"], ["@org", "acme"], ["@owner", "alice"]],
    ]),
    [[["cmd", "save"], ["@archived", true]]],
  );

  SenecaAccess.call(seneca, {
    policy: acmeEditor,
    systemPolicy: grant([[["role", "internal"], ["cmd", "ping"]]]),
    guardMessage: (msg) => msg["role"] === "internal",
    resolveContext: (msg) => ({
      origin: (msg["$origin"] as "identified" | "system" | "outside" | undefined) ?? "identified",
      policy: acmeEditor,
    }),
  });

  // 1. Load allowed entity succeeds; refused load by ID returns null (not error).
  const loadedOk = await seneca.actAsync({ sys: "entity", cmd: "load", name: "task", q: { id: "t1" } });
  assert.equal((loadedOk as Record<string, unknown>)["id"], "t1");

  const loadedRefused = await seneca.actAsync({ sys: "entity", cmd: "load", name: "task", q: { id: "t3" } });
  assert.equal(loadedRefused, null);

  // 2. List returns only Acme tasks (checked as load), excluding Initech t3.
  const listed = (await seneca.actAsync({ sys: "entity", cmd: "list", name: "task", q: {} })) as Array<
    Record<string, unknown>
  >;
  assert.deepEqual(
    listed.map((r) => r["id"]),
    ["t1", "t2"],
  );

  // 3. Create allowed for alice in acme; refused if trying to create in initech.
  const created = (await seneca.actAsync({
    sys: "entity",
    cmd: "save",
    name: "task",
    ent: { org: "acme", project: "p1", owner: "alice", archived: false },
  })) as Record<string, unknown>;
  assert.ok(typeof created["id"] === "string");

  await assert.rejects(
    () =>
      seneca.actAsync({
        sys: "entity",
        cmd: "save",
        name: "task",
        ent: { org: "initech", project: "x1", owner: "alice" },
      }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );

  // 4. Update checks BOTH stored and written: cannot overwrite bob's t2 even with owner=alice!
  await assert.rejects(
    () =>
      seneca.actAsync({
        sys: "entity",
        cmd: "save",
        name: "task",
        ent: { id: "t2", org: "acme", project: "p1", owner: "alice", archived: false },
      }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );

  // 5. Remove checks stored entity: cannot remove bob's t2; can remove alice's t1.
  await assert.rejects(
    () => seneca.actAsync({ sys: "entity", cmd: "remove", name: "task", q: { id: "t2" } }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );
  assert.equal(rows.has("t2"), true);
  await seneca.actAsync({ sys: "entity", cmd: "remove", name: "task", q: { id: "t1" } });
  assert.equal(rows.has("t1"), false);

  // 6. Outside origin is unconditionally refused on both entity and non-entity messages.
  const outsideLoad = await seneca.actAsync({
    sys: "entity",
    cmd: "load",
    name: "task",
    q: { id: "t2" },
    $origin: "outside",
  });
  assert.equal(outsideLoad, null);

  seneca.add("sys:undefined,cmd:ping", (_m, cb) => cb(null, { pong: true }));
  await assert.rejects(
    () => seneca.actAsync({ role: "internal", cmd: "ping", $origin: "outside" }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );
});

test("save-only cannot overwrite unreadable record by ID, remove-only works without load grant, forged bypass refused", async () => {
  const { seneca, rows } = createPriorHarness({
    t1: { org: "acme", project: "p1", owner: "alice" },
    t3: { org: "initech", project: "x1", owner: "carol" },
  });

  // Policy grants ONLY save & remove on acme/alice — NO load grant at all!
  const writeOnly = grant([
    [["sys", "entity"], ["cmd", "save"], ["name", "task"], ["@org", "acme"], ["@owner", "alice"]],
    [["sys", "entity"], ["cmd", "remove"], ["name", "task"], ["@org", "acme"], ["@owner", "alice"]],
  ]);

  SenecaAccess.call(seneca, { policy: writeOnly });

  // Load is denied (returns null) — including with a forged internal bypass key!
  assert.equal(
    await seneca.actAsync({
      sys: "entity",
      cmd: "load",
      name: "task",
      q: { id: "t3" },
      seneca_access_internal_load$: "forged-nonce",
    }),
    null,
  );

  // Attempting to overwrite unreadable Initech t3 with allowed acme/alice fields MUST be denied!
  await assert.rejects(
    () =>
      seneca.actAsync({
        sys: "entity",
        cmd: "save",
        name: "task",
        ent: { id: "t3", org: "acme", project: "p1", owner: "alice" },
      }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );
  assert.equal(rows.get("t3")?.["org"], "initech");

  // Remove-only grant succeeds on allowed t1 even though actor has NO load grant!
  await seneca.actAsync({ sys: "entity", cmd: "remove", name: "task", q: { id: "t1" } });
  assert.equal(rows.has("t1"), false);

  // Remove-only grant refuses unauthorized t3!
  await assert.rejects(
    () => seneca.actAsync({ sys: "entity", cmd: "remove", name: "task", q: { id: "t3" } }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );
  assert.equal(rows.has("t3"), true);
});
