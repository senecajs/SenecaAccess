import assert from "node:assert/strict";
import test from "node:test";
import { applySqlConditionToQuery } from "../src/index.ts";
import { loadSeneca4Base, runStoreConformanceSuite } from "./support/store-conformance.ts";

interface PgEnv {
  readonly host: string;
  readonly port: number;
  readonly user: string;
  readonly password: string;
  readonly database: string;
}

function readPgEnv(): PgEnv | null {
  const host = process.env["SENECA_TEST_PG_HOST"];
  if (!host) {
    if (process.env["CI_POSTGRES"] === "true") {
      throw new Error("CI_POSTGRES=true but SENECA_TEST_PG_HOST is not set");
    }
    return null;
  }
  return {
    host,
    port: Number(process.env["SENECA_TEST_PG_PORT"] ?? "5432"),
    user: process.env["SENECA_TEST_PG_USER"] ?? "senecatest",
    password: process.env["SENECA_TEST_PG_PASSWORD"] ?? "senecatest",
    database: process.env["SENECA_TEST_PG_DATABASE"] ?? "senecatest",
  };
}

async function loadPostgresDeps(): Promise<{
  PostgresStore: unknown;
  Pool: new (cfg: Record<string, unknown>) => any;
} | null> {
  try {
    const [storeMod, pgMod] = await Promise.all([
      import("seneca-postgres-store").catch(() => import("@seneca/postgres-store" as string)),
      import("pg"),
    ]);
    const pgDefault = (pgMod.default ?? pgMod) as { Pool: new (cfg: Record<string, unknown>) => any };
    return {
      PostgresStore: storeMod.default ?? storeMod,
      Pool: pgMod.Pool ?? pgDefault.Pool,
    };
  } catch (err) {
    if (process.env["CI_POSTGRES"] === "true") {
      throw err;
    }
    return null;
  }
}

test("Stage 8D: real Seneca 4 + @seneca/entity + @seneca/postgres-store (PostgreSQL 18) full conformance, SQL NULL exclusion pushdown & exact pagination", async (t) => {
  const pgEnv = readPgEnv();
  if (pgEnv === null) {
    t.skip("PostgreSQL service not configured (enforced in CI_POSTGRES job)");
    return;
  }
  const base = await loadSeneca4Base();
  const pgDeps = await loadPostgresDeps();
  if (base === null || pgDeps === null) {
    t.skip("@seneca/postgres-store or pg not installed in offline sandbox (enforced in CI_POSTGRES job)");
    return;
  }

  // Test-only DDL setup (`@seneca/postgres-store` does not create tables; all entity CRUD
  // flows strictly through standard Seneca `sys:entity` messages + `@seneca/postgres-store`).
  const pool = new pgDeps.Pool({
    host: pgEnv.host,
    port: pgEnv.port,
    user: pgEnv.user,
    password: pgEnv.password,
    database: pgEnv.database,
  });

  const resetSchema = async () => {
    await pool.query("DROP TABLE IF EXISTS sa_task");
    await pool.query("DROP TABLE IF EXISTS sa_note");
    await pool.query(`
      CREATE TABLE sa_task (
        id TEXT PRIMARY KEY,
        org TEXT,
        project TEXT,
        title TEXT,
        priority INTEGER,
        classification TEXT,
        _sa_org_project TEXT,
        _sa_not_secret BOOLEAN
      )
    `);
    await pool.query(`
      CREATE TABLE sa_note (
        id TEXT PRIMARY KEY,
        org TEXT,
        project TEXT,
        "user" TEXT,
        body TEXT
      )
    `);
  };

  const fastListQueries: Record<string, unknown>[] = [];
  const pgCloseTrace: string[] = [];
  const pgActErrs: string[] = [];

  try {
    await resetSchema();
    await runStoreConformanceSuite({
      mountStore: (seneca, { fastPath }) => {
        seneca.on?.("act-err", (_msg: unknown, err: any) => {
          pgActErrs.push(String(err?.message ?? err));
        });
        seneca.use(pgDeps.PostgresStore, {
          name: pgEnv.database,
          host: pgEnv.host,
          port: pgEnv.port,
          username: pgEnv.user,
          password: pgEnv.password,
        });
        seneca.add("sys:seneca,cmd:close", function (this: any, msg: any, reply: any, meta: any) {
          pgCloseTrace.push(JSON.stringify({ fastPath, msg, metaPattern: meta?.pattern, closed: seneca.flags?.closed }));
          return this.prior(msg, reply);
        });
        if (fastPath) {
          // Spy between `@seneca/postgres-store` and `SenecaAccess` to verify pushed SQL query shapes.
          seneca.use(function spyPostgresList(this: any) {
            this.add("sys:entity,cmd:list", function (this: any, msg: any, reply: any) {
              if (msg.name === "sa_task" && msg.q && typeof msg.q === "object") {
                fastListQueries.push(msg.q as Record<string, unknown>);
              }
              return this.prior(msg, reply);
            });
          });
        }
      },
      cleanup: async () => {
        await resetSchema();
      },
      accessOptions: {
        storeProfile: "postgresStore",
        applyConditionToQuery: applySqlConditionToQuery,
        storeQueryExact: true,
      },
    }).catch((err) => {
      throw new Error(
        `${err instanceof Error ? err.message : String(err)} | pgCloseTrace=${JSON.stringify(pgCloseTrace)} | pgActErrs=${JSON.stringify(pgActErrs)}`,
        { cause: err },
      );
    });

    // Verify `applySqlConditionToQuery` pushed polarity-aware SQL NULL exclusion guards
    // (`IS NULL OR != 'secret'`) AND exact `skip$`/`limit$` directly to `@seneca/postgres-store`!
    assert.ok(
      fastListQueries.length >= 3,
      `expected >= 3 fast list queries reaching @seneca/postgres-store, got ${fastListQueries.length}`,
    );
    const hasNullExclusionOr = fastListQueries.some((q) =>
      JSON.stringify(q).includes('"classification":null') ||
      JSON.stringify(q).includes('"_sa_not_secret":true'),
    );
    assert.equal(
      hasNullExclusionOr,
      true,
      `expected SQL NULL exclusion or backfilled flag pushdown in @seneca/postgres-store queries: ${JSON.stringify(fastListQueries)}`,
    );
    // Cross-project paginated list (`skip$: 1, limit$: 2` with unfixed `project`) MUST NOT push
    // pagination to SQL because unfixed place bounds require post-filtering.
    const pushedCrossProjectPage = fastListQueries.some(
      (q) => q["skip$"] === 1 && q["limit$"] === 2,
    );
    assert.equal(
      pushedCrossProjectPage,
      false,
      `cross-project pagination with unfixed place must remain post-filtered: ${JSON.stringify(fastListQueries)}`,
    );
    // Exact-context paginated list (`org: "acme", project: "p1"`, `skip$: 1, limit$: 1`) fixes all
    // carried places and MUST push `skip$/limit$` directly to `@seneca/postgres-store`!
    const hasExactPagedPush = fastListQueries.some(
      (q) => q["skip$"] === 1 && q["limit$"] === 1,
    );
    assert.equal(
      hasExactPagedPush,
      true,
      `expected exact skip$:1/limit$:1 pushdown to @seneca/postgres-store: ${JSON.stringify(fastListQueries)}`,
    );
  } finally {
    await pool.query("DROP TABLE IF EXISTS sa_task").catch(() => {});
    await pool.query("DROP TABLE IF EXISTS sa_note").catch(() => {});
    await pool.end();
  }
});
