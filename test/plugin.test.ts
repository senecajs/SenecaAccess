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
    (spec: {
      ctx: Record<string, unknown>;
      data: {
        msg: Record<string, unknown>;
        meta?: Record<string, unknown>;
        reply?: (err: Error | null, res?: unknown) => void;
      };
    }) => unknown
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
      const data: {
        msg: Record<string, unknown>;
        meta?: Record<string, unknown>;
        reply: (err: Error | null, res?: unknown) => void;
      } = { msg, reply };
      for (const hook of inwards) {
        const res = hook({ ctx: { seneca }, data }) as
          | { op?: string; out?: { kind?: string; error?: Error; result?: unknown } }
          | undefined;
        if (res?.op === "stop") {
          if (res.out?.kind === "error" && res.out.error) {
            return data.reply(res.out.error);
          }
          if (res.out?.kind === "result") {
            return data.reply(null, res.out.result);
          }
        }
      }
      const k = `sys:${String(msg["sys"])},cmd:${String(msg["cmd"])}`;
      const list = chains.get(k) ?? [];
      invokeChain(k, list.length - 1, msg, data.reply);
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

test("Stage 3D: cold-cache async divert, direct$ fail-closed, forged divert refusal, and sys:access,cmd:warm", async () => {
  for (const usePrepared of [true, false]) {
    const { seneca } = createPriorHarness({
      t1: { org: "acme", project: "p1", owner: "alice" },
      t2: { org: "initech", project: "x1", owner: "bob" },
    });

    let warm = false;
    let warmCalls = 0;
    let pingCalls = 0;

    seneca.add("sys:undefined,cmd:ping", (_m, cb) => {
      pingCalls++;
      cb(null, { pong: true });
    });
    seneca.add("sys:undefined,cmd:secret", (_m, cb) => cb(null, { secret: 42 }));

    const pol = grant([
      [["role", "app"], ["cmd", "ping"]],
      [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org", "acme"]],
    ]);

    SenecaAccess.call(seneca, {
      fastPath: usePrepared,
      switches: { preparedRouter: usePrepared },
      policy: pol,
      guardMessage: (msg) => msg["role"] === "app",
      isContextWarm: () => warm,
      warmContext: async () => {
        warmCalls++;
        await new Promise((r) => setTimeout(r, 5));
        warm = true;
      },
    });

    // 1. Cold `direct$: true` message MUST fail closed immediately without calling warmContext!
    await assert.rejects(
      () => seneca.actAsync({ role: "app", cmd: "ping", direct$: true }),
      (err: unknown) =>
        err instanceof AccessDeniedError && err.code === "cold_cache_direct_refused",
    );
    assert.equal(warmCalls, 0);
    assert.equal(pingCalls, 0);

    // 2. Forged `sys:access,cmd:divert` is rejected!
    await assert.rejects(
      () =>
        seneca.actAsync({
          sys: "access",
          cmd: "divert",
          seneca_access_internal_divert$: "forged-nonce",
        }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
    );

    // 3. Cold normal message diverts asynchronously, warms cache, and succeeds!
    const pong = (await seneca.actAsync({ role: "app", cmd: "ping" })) as { pong: boolean };
    assert.deepEqual(pong, { pong: true });
    assert.equal(warmCalls, 1);
    assert.equal(pingCalls, 1);

    // 4. Subsequent warm message runs synchronously without re-warming.
    const pong2 = (await seneca.actAsync({ role: "app", cmd: "ping" })) as { pong: boolean };
    assert.deepEqual(pong2, { pong: true });
    assert.equal(warmCalls, 1);
    assert.equal(pingCalls, 2);

    // 5. Cold DENIED message warms cache and STILL fails closed with access_denied!
    warm = false;
    await assert.rejects(
      () => seneca.actAsync({ role: "app", cmd: "secret" }),
      (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
    );
    assert.equal(warmCalls, 2);

    // 6. Gateway pre-warm action (`sys:access,cmd:warm`) warms before entity/message checks.
    warm = false;
    const prewarmRes = (await seneca.actAsync({
      sys: "access",
      cmd: "warm",
      target: { role: "app", cmd: "ping" },
    })) as { ok: boolean; warmed: boolean };
    assert.deepEqual(prewarmRes, { ok: true, warmed: true });
    assert.equal(warm, true);
    assert.equal(warmCalls, 3);

    // 7. Cold `sys:entity,cmd:list` warms asynchronously and filters identically under both paths.
    warm = false;
    const listed = (await seneca.actAsync({
      sys: "entity",
      cmd: "list",
      name: "task",
      q: {},
    })) as Array<Record<string, unknown>>;
    assert.deepEqual(
      listed.map((r) => r["id"]),
      ["t1"],
    );
    assert.equal(warmCalls, 4);
  }
});

test("Stage 3D: cold-cache loop guard fails closed if warmContext leaves cache cold, and NameError preserved on prepared path", async () => {
  const { seneca } = createPriorHarness({
    t1: { org: "acme" },
  });
  seneca.add("sys:undefined,cmd:ping", (_m, cb) => cb(null, { pong: true }));

  let warmAttempts = 0;
  SenecaAccess.call(seneca, {
    fastPath: true,
    switches: { preparedRouter: true },
    policy: grant([[["role", "app"], ["cmd", "ping"]]]),
    guardMessage: (msg) => msg["role"] === "app",
    isContextWarm: () => false,
    warmContext: async () => {
      warmAttempts++;
      // Intentionally does NOT warm the cache!
    },
  });

  await assert.rejects(
    () => seneca.actAsync({ role: "app", cmd: "ping" }),
    (err: unknown) =>
      err instanceof AccessDeniedError && err.code === "cold_cache_still_cold",
  );
  assert.equal(warmAttempts, 1);

  // NameError is preserved identically when preparedRouter is enabled.
  const { seneca: badNameSeneca } = createPriorHarness({ t1: { org: "acme" } });
  SenecaAccess.call(badNameSeneca, {
    fastPath: true,
    switches: { preparedRouter: true },
    policy: grant([[]]),
    resolveContext: () => ({
      origin: "identified",
      actorFields: [["BadKey", "x"]],
    }),
  });
  await assert.rejects(
    () => badNameSeneca.actAsync({ sys: "entity", cmd: "load", name: "task", q: { id: "t1" } }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "name_error",
  );
});

test("Stage 3D security & reliability: spoofed sys:access cannot bypass inward, and synchronous warmContext throw relays to caller", async () => {
  // 1. Adding sys: "access" (or sys: "entity" on a non-entity command) MUST NOT bypass inward!
  const { seneca } = createPriorHarness({});
  let secretCalls = 0;
  seneca.add("sys:access,cmd:secret", (_m, cb) => {
    secretCalls++;
    cb(null, { leaked: true });
  });
  seneca.add("sys:entity,cmd:secret", (_m, cb) => {
    secretCalls++;
    cb(null, { leaked: true });
  });

  SenecaAccess.call(seneca, {
    fastPath: true,
    switches: { preparedRouter: true },
    policy: grant([[["role", "app"], ["cmd", "ping"]]]),
    guardMessage: (msg) => msg["role"] === "app",
  });

  await assert.rejects(
    () => seneca.actAsync({ role: "app", cmd: "secret", sys: "access" }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );
  await assert.rejects(
    () => seneca.actAsync({ role: "app", cmd: "secret", sys: "entity" }),
    (err: unknown) => err instanceof AccessDeniedError && err.code === "access_denied",
  );
  assert.equal(secretCalls, 0);

  // 2. Synchronous throw inside warmContext MUST relay the error to the diverted caller (not hang)!
  const { seneca: syncFailSeneca } = createPriorHarness({ t1: { org: "acme" } });
  syncFailSeneca.add("sys:undefined,cmd:ping", (_m, cb) => cb(null, { pong: true }));

  SenecaAccess.call(syncFailSeneca, {
    fastPath: true,
    switches: { preparedRouter: true },
    policy: grant([[["role", "app"], ["cmd", "ping"]]]),
    guardMessage: (msg) => msg["role"] === "app",
    isContextWarm: () => false,
    warmContext: () => {
      throw new Error("sync cache failure");
    },
  });

  await assert.rejects(
    () => syncFailSeneca.actAsync({ role: "app", cmd: "ping" }),
    (err: unknown) => err instanceof Error && err.message === "sync cache failure",
  );
  await assert.rejects(
    () => syncFailSeneca.actAsync({ sys: "entity", cmd: "list", name: "task", q: {} }),
    (err: unknown) => err instanceof Error && err.message === "sync cache failure",
  );
  await assert.rejects(
    () => syncFailSeneca.actAsync({ sys: "access", cmd: "warm" }),
    (err: unknown) => err instanceof Error && err.message === "sync cache failure",
  );

  // 3. Substring namespaces like `sys:entity-report` and unguarded `sys:entity,cmd:custom`
  //    MUST NOT be exempted by `actdef.pattern` under `guardMessage: () => true`!
  const hooked: Array<
    (spec: {
      ctx: Record<string, unknown>;
      data: { msg: Record<string, unknown>; reply?: (e: Error | null, r?: unknown) => void };
    }) => unknown
  > = [];
  const patternSeneca: SenecaLike = {
    add: () => patternSeneca,
    prior: () => {},
    inward: (fn) => {
      hooked.push(fn as (typeof hooked)[number]);
      return patternSeneca;
    },
  };
  SenecaAccess.call(patternSeneca, {
    policy: grant([]),
    guardMessage: () => true,
  });
  assert.equal(hooked.length, 1);

  const r1 = hooked[0]!({
    ctx: { actdef: { pattern: "cmd:denied,sys:entity-report" } },
    data: { msg: { sys: "entity-report", cmd: "denied" } },
  }) as { op?: string; out?: { error?: Error } } | undefined;
  assert.equal(r1?.op, "stop");
  assert.ok(r1?.out?.error instanceof AccessDeniedError);

  const r2 = hooked[0]!({
    ctx: { actdef: { pattern: "cmd:custom,sys:entity" } },
    data: { msg: { sys: "entity", cmd: "custom" } },
  }) as { op?: string; out?: { error?: Error } } | undefined;
  assert.equal(r2?.op, "stop");
  assert.ok(r2?.out?.error instanceof AccessDeniedError);

  const r3 = hooked[0]!({
    ctx: { actdef: { pattern: "cmd:load,sys:entity" } },
    data: { msg: { sys: "entity", cmd: "load" } },
  });
  assert.equal(r3, undefined);
});
