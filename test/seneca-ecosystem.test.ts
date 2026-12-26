import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import {
  KeptAccessCache,
  NOTHING,
  PLAIN,
  SenecaAccess,
  StampedCounter,
  actor,
  actorEq,
  applySqlConditionToQuery,
  carried,
  directoryOfRecords,
  excluding,
  grant,
  lookupActorMap,
  markField,
  type AccessDomainConfig,
  type AccessRequestContext,
  type EntityKind,
  type Kinds,
  type Limits,
  type Membership,
} from "../src/index.ts";
import { createTrackerTaskSpecialFields, loadSeneca4Base } from "./support/store-conformance.ts";

async function loadEcosystemPlugins(): Promise<{
  MemStore: unknown;
  JsonFileStore: unknown;
  Gateway: unknown;
  User: unknown;
} | null> {
  try {
    const [memMod, fileMod, gwMod, userMod] = await Promise.all([
      import("seneca-mem-store").catch(() => import("@seneca/mem-store" as string)),
      import("seneca-jsonfile-store").catch(() => import("@seneca/jsonfile-store" as string)),
      import("@seneca/gateway"),
      import("@seneca/user"),
    ]);
    return {
      MemStore: memMod.default ?? memMod,
      JsonFileStore: fileMod.default ?? fileMod,
      Gateway: gwMod.default ?? gwMod,
      User: userMod.default ?? userMod,
    };
  } catch (err) {
    if (process.env["CI"] === "true") {
      throw err;
    }
    return null;
  }
}

async function loadOptionalPg(): Promise<{
  PostgresStore: unknown;
  Pool: new (cfg: Record<string, unknown>) => any;
  host: string;
  port: number;
  user: string;
  password: string;
  database: string;
} | null> {
  const host = process.env["SENECA_TEST_PG_HOST"];
  if (!host) {
    if (process.env["CI_POSTGRES"] === "true") {
      throw new Error("CI_POSTGRES=true but SENECA_TEST_PG_HOST is not set");
    }
    return null;
  }
  const [storeMod, pgMod] = await Promise.all([
    import("seneca-postgres-store").catch(() => import("@seneca/postgres-store" as string)),
    import("pg"),
  ]);
  const pgDefault = (pgMod.default ?? pgMod) as { Pool: new (cfg: Record<string, unknown>) => any };
  return {
    PostgresStore: storeMod.default ?? storeMod,
    Pool: pgMod.Pool ?? pgDefault.Pool,
    host,
    port: Number(process.env["SENECA_TEST_PG_PORT"] ?? "5432"),
    user: process.env["SENECA_TEST_PG_USER"] ?? "senecatest",
    password: process.env["SENECA_TEST_PG_PASSWORD"] ?? "senecatest",
    database: process.env["SENECA_TEST_PG_DATABASE"] ?? "senecatest",
  };
}

test("Stage 8E: real Seneca 4 + @seneca/user + @seneca/gateway + @seneca/mem-store + SenecaAccess end-to-end auth, delegation, isolation & kept warm cache", async (t) => {
  const base = await loadSeneca4Base();
  const eco = await loadEcosystemPlugins();
  if (base === null || eco === null) {
    t.skip("Seneca 4 ecosystem plugins not installed in offline sandbox (enforced in CI)");
    return;
  }

  const kinds: Kinds = [
    { name: "org", sort: carried("org") },
    { name: "project", sort: carried("project"), requires: ["org"] },
    { name: "user", sort: carried("user") },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ];

  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const p9 = actor("project", "p9");
  const acmeRole = actor("role", "acmeEditor");
  const initechRole = actor("role", "initechViewer");

  const acmePolicy = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "sa_gw_task"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "sa_gw_task"]],
      [["role", "tracker"], ["cmd", "runReport"]],
    ]),
    [[[markField("classification"), "secret"]]],
  );
  const initechPolicy = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "sa_gw_task"]]]),
    [[[markField("classification"), "secret"]]],
  );

  const taskKind: EntityKind = { carries: ["org", "project"], closed: false };
  const sysUserKind: EntityKind = { carries: [], closed: false };
  const limits: Limits = { system: grant([[]]) };

  const modeOutputs: Record<string, Record<string, unknown>> = {};

  for (const mode of [
    { label: "plain" as const, fastPath: false },
    { label: "fast" as const, fastPath: true },
  ]) {
    const reachCounter = new StampedCounter(1);
    const recordsCounter = new StampedCounter(1);
    const boundsCounter = new StampedCounter(1);
    const keptCache = new KeptAccessCache<AccessDomainConfig>();
    let countingBuilds = false;
    let domainBuilds = 0;

    let memberships: Membership[] = [];
    let aliceActor = actor("user", "pending-alice");
    let bobActor = actor("user", "pending-bob");

    const buildDomain = (): AccessDomainConfig => {
      if (countingBuilds) domainBuilds += 1;
      const records = lookupActorMap([
        [aliceActor, []],
        [bobActor, []],
        [acme, []],
        [initech, []],
        [p1, [["org", "acme"]]],
        [p9, [["org", "initech"]]],
        [acmeRole, [["org", "acme"]]],
        [initechRole, [["org", "initech"]]],
      ]);
      return {
        directory: directoryOfRecords(kinds, records, [...memberships]),
        kinds,
        entityKindFor: (msg) => {
          if (msg["name"] === "sa_gw_task") return taskKind;
          if (msg["base"] === "sys" && (msg["name"] === "user" || msg["name"] === "login")) {
            return sysUserKind;
          }
          return undefined;
        },
        ownedFor: () => (target) => {
          if (actorEq(target, acmeRole)) return acmePolicy;
          if (actorEq(target, initechRole)) return initechPolicy;
          return NOTHING;
        },
        limits,
        specialFieldsFor: (ek) => (ek === taskKind ? createTrackerTaskSpecialFields() : undefined),
      };
    };

    const si = base
      .Seneca({ log: "silent", debug: { undead: true } })
      .use(base.Entity, { mem_store: false })
      .use(eco.MemStore)
      .use(eco.User)
      .use(eco.Gateway, {
        error: { message: true, details: true },
      })
      .use(SenecaAccess, {
        fastPath: mode.fastPath,
        storeProfile: "memStore",
        keptCache,
        readStamps: () => ({
          reach: reachCounter.current,
          records: recordsCounter.current,
          bounds: boundsCounter.current,
        }),
        guardMessage: (msg) => msg["role"] === "tracker" && msg["cmd"] === "runReport",
        domain: buildDomain,
        resolveContext: (_msg, meta): AccessRequestContext => {
          const custom = (meta as { custom?: { access?: Record<string, unknown> } } | undefined)
            ?.custom?.access;
          if (custom === undefined) {
            return { origin: "system", context: [] };
          }
          if (custom["origin"] === "identified" && typeof custom["userId"] === "string") {
            const orgCtx = typeof custom["org"] === "string" ? ([["org", custom["org"]]] as const) : [];
            return {
              origin: "identified",
              identification: { user: actor("user", custom["userId"]) },
              context: orgCtx,
              ...(custom["stamps"] !== undefined
                ? { stamps: custom["stamps"] as AccessRequestContext["stamps"] }
                : {}),
            };
          }
          return { origin: "outside" };
        },
      });

    // Gateway custom hook: authenticate incoming request token via real `@seneca/user`
    // and attach authenticated user, active org context, and revision stamps onto `meta.custom.access`.
    si.act("sys:gateway,add:hook,hook:custom", {
      action: async (custom: Record<string, unknown>, _json: unknown, ctx: { token?: string } | undefined) => {
        if (typeof ctx?.token === "string" && ctx.token !== "") {
          const prevCounting = countingBuilds;
          countingBuilds = false;
          let auth: any;
          try {
            auth = await si.post("sys:user,auth:user", { token: ctx.token });
          } finally {
            countingBuilds = prevCounting;
          }
          if (auth && auth.ok === true && auth.user && typeof auth.user.id === "string") {
            custom["access"] = {
              origin: "identified",
              userId: auth.user.id,
              org: auth.user.handle === "alice" ? "acme" : "initech",
              stamps: {
                reach: reachCounter.current,
                records: recordsCounter.current,
                bounds: boundsCounter.current,
              },
            };
            return;
          }
        }
        custom["access"] = { origin: "outside" };
      },
    });

    // Application actions invoked through `@seneca/gateway` request delegates:
    // every `this.entity(...)` call inherits `meta.custom.access` automatically!
    si.message("role:tracker,cmd:listTasks", async function (this: any) {
      const rows = await this.entity("sa_gw_task").list$({ sort$: { id: 1 } });
      return { ids: rows.map((r: any) => r.id) };
    });
    si.message("role:tracker,cmd:loadTask", async function (this: any, msg: any) {
      const ent = await this.entity("sa_gw_task").load$(msg.id);
      return { found: ent ? ent.id : null };
    });
    si.message("role:tracker,cmd:runReport", async function (this: any) {
      return { ok: true, report: "acme-summary" };
    });
    si.message("role:tracker,cmd:leakUsers", async function (this: any) {
      const rows = await this.entity("sys/user").list$();
      return { count: rows.length };
    });

    await si.ready();

    try {
      // 1. Register & login real `@seneca/user` accounts (internal system origin).
      const regAlice = await si.post("sys:user,register:user", { handle: "alice" });
      const regBob = await si.post("sys:user,register:user", { handle: "bob" });
      assert.equal(regAlice.ok, true);
      assert.equal(regBob.ok, true);

      const loginAlice = await si.post("sys:user,login:user", { handle: "alice", auto: true });
      const loginBob = await si.post("sys:user,login:user", { handle: "bob", auto: true });
      assert.equal(loginAlice.ok, true);
      assert.equal(loginBob.ok, true);

      aliceActor = actor("user", String(regAlice.user.id));
      bobActor = actor("user", String(regBob.user.id));
      memberships = [
        [aliceActor, acmeRole],
        [bobActor, initechRole],
      ];

      // Seed tasks under system origin.
      await si.entity("sa_gw_task").data$({ id$: "t1", org: "acme", project: "p1", title: "Public Acme" }).save$();
      await si.entity("sa_gw_task").data$({ id$: "t2", org: "acme", project: "p1", title: "Secret Acme", classification: "secret" }).save$();
      await si.entity("sa_gw_task").data$({ id$: "t3", org: "initech", project: "p9", title: "Public Initech" }).save$();

      const handler = si.export("gateway/handler") as (
        json: Record<string, unknown>,
        ctx?: Record<string, unknown>,
      ) => Promise<{ error: boolean; out?: Record<string, unknown> }>;

      // 2. Pre-warm Alice via `sys:access,cmd:warm` and verify warm reuse on fast path.
      countingBuilds = true;
      domainBuilds = 0;
      const warmRes = await si.post({
        sys: "access",
        cmd: "warm",
        user: aliceActor,
      });
      assert.equal(warmRes.ok, true);
      const buildsAfterWarm = domainBuilds;

      // 3. Dispatch real requests through `@seneca/gateway` with `@seneca/user` tokens!
      const aliceList1 = await handler({ role: "tracker", cmd: "listTasks" }, { token: loginAlice.login.token });
      const aliceList2 = await handler({ role: "tracker", cmd: "listTasks" }, { token: loginAlice.login.token });
      const buildsAfterAliceHits = domainBuilds;

      const aliceLoadOwn = await handler({ role: "tracker", cmd: "loadTask", id: "t1" }, { token: loginAlice.login.token });
      const aliceLoadSecret = await handler({ role: "tracker", cmd: "loadTask", id: "t2" }, { token: loginAlice.login.token });
      const aliceLoadOther = await handler({ role: "tracker", cmd: "loadTask", id: "t3" }, { token: loginAlice.login.token });
      const aliceReport = await handler({ role: "tracker", cmd: "runReport" }, { token: loginAlice.login.token });
      // Authenticated gateway users MUST NOT be able to read `@seneca/user` internal `sys/user` table!
      const aliceLeakUsers = await handler({ role: "tracker", cmd: "leakUsers" }, { token: loginAlice.login.token });

      const bobList = await handler({ role: "tracker", cmd: "listTasks" }, { token: loginBob.login.token });
      const bobReport = await handler({ role: "tracker", cmd: "runReport" }, { token: loginBob.login.token });

      const anonList = await handler({ role: "tracker", cmd: "listTasks" });
      const anonReport = await handler({ role: "tracker", cmd: "runReport" });

      // 4. Revoke Alice's membership + bump reach stamp -> immediate revocation through gateway!
      reachCounter.applyWrite(() => {
        memberships = [[bobActor, initechRole]];
      });
      const aliceListAfterRevoke = await handler(
        { role: "tracker", cmd: "listTasks" },
        { token: loginAlice.login.token },
      );

      // 5. Explicit `sys:access,cmd:invalidate` works cleanly.
      const invRes = await si.post({ sys: "access", cmd: "invalidate", user: aliceActor });
      assert.equal(invRes.ok, true);

      assert.equal(aliceList1.error, false);
      assert.deepEqual(aliceList1.out?.["ids"], ["t1"]);
      assert.deepEqual(aliceList2.out?.["ids"], ["t1"]);
      assert.equal(aliceLoadOwn.out?.["found"], "t1");
      assert.equal(aliceLoadSecret.out?.["found"], null);
      assert.equal(aliceLoadOther.out?.["found"], null);
      assert.equal(aliceReport.error, false);
      assert.equal(aliceReport.out?.["ok"], true);
      assert.equal(aliceLeakUsers.error, false);
      assert.equal(aliceLeakUsers.out?.["count"], 0);

      assert.equal(bobList.error, false);
      assert.deepEqual(bobList.out?.["ids"], ["t3"]);
      assert.equal(bobReport.error, true);

      assert.equal(anonList.error, false);
      assert.deepEqual(anonList.out?.["ids"], []);
      assert.equal(anonReport.error, true);

      assert.equal(aliceListAfterRevoke.error, false);
      assert.deepEqual(aliceListAfterRevoke.out?.["ids"], []);

      if (mode.fastPath) {
        assert.equal(
          buildsAfterAliceHits,
          buildsAfterWarm,
          `expected kept cache reuse across gateway requests (warm=${buildsAfterWarm}, after=${buildsAfterAliceHits})`,
        );
      }

      modeOutputs[mode.label] = {
        aliceList1: aliceList1.out?.["ids"],
        aliceLoadOwn: aliceLoadOwn.out?.["found"],
        aliceLoadSecret: aliceLoadSecret.out?.["found"],
        aliceLoadOther: aliceLoadOther.out?.["found"],
        aliceReportOk: aliceReport.error === false && aliceReport.out?.["ok"] === true,
        aliceLeakUsers: aliceLeakUsers.out?.["count"],
        bobList: bobList.out?.["ids"],
        bobReportDenied: bobReport.error,
        anonList: anonList.out?.["ids"],
        anonReportDenied: anonReport.error,
        aliceListAfterRevoke: aliceListAfterRevoke.out?.["ids"],
      };
    } finally {
      await si.close();
    }
  }

  assert.deepEqual(modeOutputs["fast"], modeOutputs["plain"]);
});

test("Stage 8E: mixed multi-store Seneca 4 instance (@seneca/mem-store + @seneca/jsonfile-store [+ @seneca/postgres-store]) under a single SenecaAccess plugin", async (t) => {
  const base = await loadSeneca4Base();
  const eco = await loadEcosystemPlugins();
  if (base === null || eco === null) {
    t.skip("Seneca 4 store plugins not installed in offline sandbox (enforced in CI)");
    return;
  }
  const pgCfg = await loadOptionalPg();
  const pgPool =
    pgCfg !== null
      ? new pgCfg.Pool({
          host: pgCfg.host,
          port: pgCfg.port,
          user: pgCfg.user,
          password: pgCfg.password,
          database: pgCfg.database,
        })
      : null;

  const resetPgTable = async () => {
    if (pgPool === null) return;
    await pgPool.query("DROP TABLE IF EXISTS pg_task");
    await pgPool.query(`
      CREATE TABLE pg_task (
        id TEXT PRIMARY KEY,
        org TEXT,
        project TEXT,
        title TEXT,
        classification TEXT,
        _sa_org_project TEXT,
        _sa_not_secret BOOLEAN
      )
    `);
  };

  const kinds: Kinds = [
    { name: "org", sort: carried("org") },
    { name: "project", sort: carried("project"), requires: ["org"] },
    { name: "user", sort: carried("user") },
    { name: "role", sort: PLAIN, requires: ["org"] },
  ];

  const alice = actor("user", "alice");
  const bob = actor("user", "bob");
  const acme = actor("org", "acme");
  const initech = actor("org", "initech");
  const p1 = actor("project", "p1");
  const p9 = actor("project", "p9");
  const acmeRole = actor("role", "acmeAll");
  const initechRole = actor("role", "initechAll");

  const records = lookupActorMap([
    [alice, []],
    [bob, []],
    [acme, []],
    [initech, []],
    [p1, [["org", "acme"]]],
    [p9, [["org", "initech"]]],
    [acmeRole, [["org", "acme"]]],
    [initechRole, [["org", "initech"]]],
  ]);
  const memberships: Membership[] = [
    [alice, acmeRole],
    [bob, initechRole],
  ];

  const memTaskKind: EntityKind = { carries: ["org", "project"], closed: false };
  const fileNoteKind: EntityKind = { carries: ["org", "project"], closed: false };
  const pgTaskKind: EntityKind = { carries: ["org", "project"], closed: false };

  const allStorePolicy = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["base", "mem"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "save"], ["base", "mem"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "load"], ["base", "file"], ["name", "note"]],
      [["sys", "entity"], ["cmd", "save"], ["base", "file"], ["name", "note"]],
      [["sys", "entity"], ["cmd", "remove"], ["base", "file"], ["name", "note"]],
      [["sys", "entity"], ["cmd", "load"], ["base", "pg"], ["name", "task"]],
      [["sys", "entity"], ["cmd", "save"], ["base", "pg"], ["name", "task"]],
    ]),
    [[[markField("classification"), "secret"]]],
  );

  const outputs: Record<string, Record<string, unknown>> = {};

  try {
    for (const mode of [
      { label: "plain" as const, fastPath: false },
      { label: "fast" as const, fastPath: true },
    ]) {
      await resetPgTable();
      const folder = mkdtempSync(join(tmpdir(), "seneca-access-multistore-"));
      let activeCtx: () => AccessRequestContext = () => ({ origin: "system", context: [] });

      const initErrs: string[] = [];
      const si = base
        .Seneca({ log: "silent", debug: { undead: true } })
        .error((err: any) => initErrs.push(String(err?.message ?? err)))
        .use(base.Entity, { mem_store: false })
        .use(eco.MemStore, { map: { "mem/-": "*" } });

      // `seneca-jsonfile-store@1.1.0` calls `seneca.util.deepextend` (fixed on `@seneca/jsonfile-store@2`).
      if (typeof si.util?.deepextend !== "function" && typeof si.util?.deep === "function") {
        si.util.deepextend = si.util.deep;
      }
      si.use(eco.JsonFileStore, { folder, map: { "file/-": "*" } });

      if (pgCfg !== null) {
        si.use(pgCfg.PostgresStore, {
          name: pgCfg.database,
          host: pgCfg.host,
          port: pgCfg.port,
          username: pgCfg.user,
          password: pgCfg.password,
          map: { "pg/-": "*" },
        });
      }

      si.use(SenecaAccess, {
        fastPath: mode.fastPath,
        resolveContext: () => activeCtx(),
        storeConfigFor: (msg) => {
          if (msg["base"] === "mem") return { storeProfile: "memStore" };
          if (msg["base"] === "pg") {
            return {
              storeProfile: "postgresStore",
              applyConditionToQuery: applySqlConditionToQuery,
              storeQueryExact: true,
            };
          }
          // `base: "file"` uses default minimal abilities (`MINIMAL_STORE_ABILITIES`).
          return {};
        },
        domain: {
          directory: directoryOfRecords(kinds, records, memberships),
          kinds,
          entityKindFor: (msg) => {
            if (msg["base"] === "mem" && msg["name"] === "task") return memTaskKind;
            if (msg["base"] === "file" && msg["name"] === "note") return fileNoteKind;
            if (msg["base"] === "pg" && msg["name"] === "task") return pgTaskKind;
            return undefined;
          },
          ownedFor: () => (target) =>
            actorEq(target, acmeRole) || actorEq(target, initechRole) ? allStorePolicy : NOTHING,
          limits: { system: grant([[]]) },
          specialFieldsFor: (ek) =>
            ek === memTaskKind || ek === pgTaskKind ? createTrackerTaskSpecialFields() : undefined,
        },
      });

      await si.ready();

      try {
        // Seed across all mounted stores under system origin.
        await si.entity("mem/task").data$({ id$: "m1", org: "acme", project: "p1", title: "Mem Acme" }).save$();
        await si.entity("mem/task").data$({ id$: "m2", org: "acme", project: "p1", title: "Mem Secret", classification: "secret" }).save$();
        await si.entity("mem/task").data$({ id$: "m3", org: "initech", project: "p9", title: "Mem Initech" }).save$();

        await si.entity("file/note").data$({ id$: "f1", org: "acme", project: "p1", title: "File Acme" }).save$();
        await si.entity("file/note").data$({ id$: "f2", org: "acme", project: "p1", title: "File Secret", classification: "secret" }).save$();
        await si.entity("file/note").data$({ id$: "f3", org: "initech", project: "p9", title: "File Initech" }).save$();

        if (pgCfg !== null) {
          await si.entity("pg/task").data$({ id$: "g1", org: "acme", project: "p1", title: "PG Acme" }).save$();
          await si.entity("pg/task").data$({ id$: "g2", org: "acme", project: "p1", title: "PG Secret", classification: "secret" }).save$();
          await si.entity("pg/task").data$({ id$: "g3", org: "initech", project: "p9", title: "PG Initech" }).save$();
        }

        // Alice queries all mounted stores in the same Seneca instance!
        activeCtx = () => ({ origin: "identified", identification: { user: alice }, context: [] });
        const aliceMem = (await si.entity("mem/task").list$({})).map((e: any) => e.id).sort();
        const aliceFile = (await si.entity("file/note").list$({})).map((e: any) => e.id).sort();
        const aliceFileDeniedLoad = await si.entity("file/note").load$({ id: "f3" });
        const aliceMemSaved = await si
          .entity("mem/task")
          .data$({
            id$: "m4",
            org: "acme",
            project: "p1",
            title: "Alice Mem",
            _sa_org_project: "spoofed",
          })
          .save$();

        let alicePg: string[] | null = null;
        let alicePgDeniedLoad: unknown = null;
        if (pgCfg !== null) {
          alicePg = (await si.entity("pg/task").list$({ sort$: { id: 1 }, limit$: 5 })).map((e: any) => e.id);
          alicePgDeniedLoad = await si.entity("pg/task").load$({ id: "g3" });
        }

        // Bob queries all mounted stores!
        activeCtx = () => ({ origin: "identified", identification: { user: bob }, context: [] });
        const bobMem = (await si.entity("mem/task").list$({})).map((e: any) => e.id).sort();
        const bobFile = (await si.entity("file/note").list$({})).map((e: any) => e.id).sort();
        const bobPg =
          pgCfg !== null
            ? (await si.entity("pg/task").list$({ sort$: { id: 1 } })).map((e: any) => e.id)
            : null;

        assert.deepEqual(aliceMem, ["m1"], `mode=${mode.label} aliceMem`);
        assert.deepEqual(
          aliceFile,
          ["f1"],
          `mode=${mode.label} aliceFile initErrs=${JSON.stringify(initErrs)} patterns=${JSON.stringify(si.list({ sys: "entity", cmd: "list" }))}`,
        );
        assert.equal(aliceFileDeniedLoad, null);
        if (mode.fastPath) {
          assert.equal(aliceMemSaved._sa_org_project, "acme#p1");
          assert.equal(aliceMemSaved._sa_not_secret, true);
        }
        assert.deepEqual(bobMem, ["m3"]);
        assert.deepEqual(bobFile, ["f3"]);
        if (pgCfg !== null) {
          assert.deepEqual(alicePg, ["g1"]);
          assert.equal(alicePgDeniedLoad, null);
          assert.deepEqual(bobPg, ["g3"]);
        }

        outputs[mode.label] = {
          aliceMem,
          aliceFile,
          aliceFileDeniedLoad,
          aliceMemSavedId: aliceMemSaved.id,
          alicePg,
          alicePgDeniedLoad,
          bobMem,
          bobFile,
          bobPg,
        };
      } finally {
        await si.close();
        rmSync(folder, { recursive: true, force: true });
      }
    }

    assert.deepEqual(outputs["fast"], outputs["plain"]);
  } finally {
    if (pgPool !== null) {
      await pgPool.query("DROP TABLE IF EXISTS pg_task").catch(() => {});
      await pgPool.end();
    }
  }
});
