import assert from "node:assert/strict";
import {
  AccessDeniedError,
  KeptAccessCache,
  NOTHING,
  PLAIN,
  SenecaAccess,
  StampedCounter,
  actor,
  actorEq,
  carried,
  condEquals,
  directoryOfRecords,
  excluding,
  grant,
  lookupActorMap,
  markField,
  type AccessDomainConfig,
  type AccessRequestContext,
  type Actor,
  type EntityKind,
  type EntitySpecialFieldsConfig,
  type Kinds,
  type Limits,
  type Membership,
  type SenecaAccessOptions,
} from "../../src/index.ts";

export interface StoreConformanceModeContext {
  readonly label: "plain" | "fast";
  readonly fastPath: boolean;
  /** Optional hook invoked right before `SenecaAccess` is mounted on the Seneca instance. */
  readonly mountStore: (seneca: any, mode: { readonly fastPath: boolean }) => Promise<void> | void;
  /** Optional cleanup hook run after each mode's Seneca instance is closed. */
  readonly cleanup?: () => Promise<void> | void;
  /** Extra `SenecaAccessOptions` (e.g. `storeProfile`, `applyConditionToQuery`, `storeQueryExact`). */
  readonly accessOptions?: Partial<SenecaAccessOptions>;
  /**
   * Whether the store enforces `fields$` projection natively (e.g. mem-store, postgres-store).
   * Even when `false`, `fastPath: true` must still match `fastPath: false` identically.
   */
  readonly supportsSort?: boolean;
  /** Entity names to use (default `"sa_task"` and `"sa_note"`). */
  readonly taskEntityName?: string;
  readonly noteEntityName?: string;
  /** Optional custom `specialFields` override for `sa_task` (e.g. to attach DynamoDB GSI `keys`). */
  readonly taskSpecialFields?: EntitySpecialFieldsConfig;
  /** Optional callback invoked after each mode finishes, receiving the live Seneca instance before close. */
  readonly afterMode?: (info: {
    readonly seneca: any;
    readonly fastPath: boolean;
    readonly keptCache: KeptAccessCache<AccessDomainConfig>;
    readonly domainBuildsAfterWarm: number;
    readonly domainBuildsAfterHits: number;
  }) => Promise<void> | void;
}

export async function loadSeneca4Base(): Promise<{
  Seneca: (opts?: Record<string, unknown>) => any;
  Entity: unknown;
  Promisify: unknown | null;
} | null> {
  try {
    const senecaMod = await import("seneca");
    let entityMod: any;
    try {
      entityMod = await import("seneca-entity");
    } catch {
      entityMod = await import("@seneca/entity" as string);
    }
    let promisify: unknown | null = null;
    try {
      const promMod = await import("seneca-promisify");
      promisify = promMod.default ?? promMod;
    } catch {
      promisify = null;
    }
    const rawSeneca = (senecaMod.default ?? senecaMod) as (opts?: Record<string, unknown>) => any;
    return {
      Seneca: (opts?: Record<string, unknown>) => {
        const si = rawSeneca({
          legacy: false,
          default_plugins: { "mem-store": false },
          ...(opts ?? {}),
        });
        if (promisify !== null) {
          si.use(promisify);
        }
        return si;
      },
      Entity: entityMod.default ?? entityMod,
      Promisify: promisify,
    };
  } catch (err) {
    if (process.env["CI"] === "true") {
      throw err;
    }
    return null;
  }
}

/**
 * `seneca-entity@28+` exports `entity/store` / `entity/init` instead of calling
 * `seneca.decorate('store', ...)`, and `seneca@3.37+` replaced `seneca.util.deepextend`
 * with `seneca.util.deep`. Published `seneca-jsonfile-store@1.1.0` and
 * `seneca-postgres-store@2.4.0` still read `seneca.store.init` (migrated on their `main`
 * branches). Bridge them in test setup so those published store plugins load cleanly.
 */
export function bridgeLegacyStoreApi(si: any): void {
  if (typeof si.util?.deepextend !== "function" && typeof si.util?.deep === "function") {
    si.util.deepextend = si.util.deep;
  }
  if (!si.store) {
    const exportedStore = si.export?.("entity/store");
    const storeInit = exportedStore?.init ?? si.export?.("entity/init");
    if (typeof storeInit === "function") {
      const storeObj = exportedStore ?? { init: storeInit };
      if (typeof si.decorate === "function") {
        si.decorate("store", storeObj);
      } else {
        si.store = storeObj;
      }
    }
  }
}

/**
 * Published `seneca-jsonfile-store@1.1.0` logs `seneca.log.debug(args.actid$, ...)` (fixed on
 * `@seneca/jsonfile-store@2` `main`). Under `legacy: false`, `args.actid$` is `undefined`, which
 * crashes `seneca/lib/logging.js`. Wrap only the `jsonfile-store` plugin delegate's `log.debug`.
 */
export function wrapLegacyJsonFileStore(JsonFileStore: any): (this: any, opts: any) => any {
  const wrapped = function (this: any, opts: any) {
    if (this?.log && typeof this.log.debug === "function") {
      const origDebug = this.log.debug;
      this.log.debug = function (this: any, ...args: unknown[]) {
        return origDebug.apply(
          this,
          args.length > 0 && args[0] === undefined ? args.slice(1) : args,
        );
      };
    }
    return JsonFileStore.call(this, opts);
  };
  Object.defineProperty(wrapped, "name", { value: "jsonfile-store" });
  return wrapped;
}

export function createTrackerTaskSpecialFields(
  extra?: Partial<EntitySpecialFieldsConfig>,
): EntitySpecialFieldsConfig {
  return {
    helpers: [
      {
        name: "_sa_org_project",
        fields: ["org_id", "project_id"],
        injective: true,
        token: ([o, p]) =>
          typeof o === "string" && typeof p === "string" ? `${o}#${p}` : undefined,
      },
    ],
    flags: [
      {
        name: "_sa_not_secret",
        flagValue: true,
        absentValue: false,
        predicate: { kind: "not", inner: condEquals("classification", "secret") },
      },
    ],
    isHelperBackfilled: () => true,
    isFlagBackfilled: () => true,
    ...extra,
  };
}

/**
 * Shared SenecaAccess Store Conformance Suite (`Stage 8`).
 *
 * Runs the complete multi-tenant issue-tracker scenario matrix on BOTH `fastPath: false`
 * (plain reference check) and `fastPath: true` (all optimisations enabled) against a real
 * Seneca store plugin and asserts 100% parity across:
 * - Multi-tenant isolation (`acme` vs `initech`)
 * - Refused `load$` by ID returning `null`
 * - Three-valued SQL `NULL` / absent-field exclusion (`excluding classification: "secret"`)
 * - Place bounds (`frozen` project blocks writes) & credential bounds (`carolRoToken` + closed kind)
 * - Save-side special-field stamping & client spoof overwrite (`_sa_org_project`, `_sa_not_secret`)
 * - `remove$` authorization (allowed vs denied)
 * - Pagination (`skip$` / `limit$` / `sort$`) and `fields$` projection
 * - Non-entity `inward` message checks
 * - Stage 7 kept-copy revision stamps (`cmd:warm`, warm reuse, stamp-bump revocation, `cmd:invalidate`)
 */
export async function runStoreConformanceSuite(
  config: Omit<StoreConformanceModeContext, "label" | "fastPath">,
): Promise<{ readonly plain: Record<string, unknown>; readonly fast: Record<string, unknown> }> {
  const base = await loadSeneca4Base();
  if (base === null) {
    throw new Error("loadSeneca4Base returned null inside runStoreConformanceSuite");
  }

  const taskName = config.taskEntityName ?? "sa_task";
  const noteName = config.noteEntityName ?? "sa_note";
  const taskSf = config.taskSpecialFields ?? createTrackerTaskSpecialFields();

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
  const p2 = actor("project", "p2");
  const p9 = actor("project", "p9");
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
    [p2, [["org_id", "acme"]]],
    [frozen, [["org_id", "acme"]]],
    [p9, [["org_id", "initech"]]],
    [eng, [["org_id", "acme"]]],
    [acmeEditor, [["org_id", "acme"]]],
    [initechViewer, [["org_id", "initech"]]],
    [notesAdmin, [["org_id", "acme"]]],
  ]);

  const taskKind: EntityKind = { carries: ["org", "project"], closed: false };
  const noteKind: EntityKind = { carries: ["org", "project", "user"], closed: true };

  const acmeEditorPolicy = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", taskName]],
      [["sys", "entity"], ["cmd", "save"], ["name", taskName]],
      [["sys", "entity"], ["cmd", "remove"], ["name", taskName]],
      [["role", "report"], ["cmd", "run"]],
    ]),
    [[[markField("classification"), "secret"]]],
  );
  const initechViewerPolicy = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", taskName]]]),
    [[[markField("classification"), "secret"]]],
  );
  const notesAdminPolicy = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", noteName]],
    [["sys", "entity"], ["cmd", "save"], ["name", noteName]],
    [["sys", "entity"], ["cmd", "remove"], ["name", noteName]],
  ]);
  // Frozen project place bound: allows read (`load`), blocks all writes (`save`/`remove`).
  const frozenReadOnlyBound = grant([[["sys", "entity"], ["cmd", "load"]]]);
  // Carol's read-only credential bound: allows `load` only.
  const carolRoCred = [[[["org", "acme"]] as const, grant([[["sys", "entity"], ["cmd", "load"]]])] as const];

  const limits: Limits = {
    bound: lookupActorMap([[frozen, frozenReadOnlyBound]]),
    system: grant([[]]),
  };

  const results: Record<string, Record<string, unknown>> = {};

  for (const mode of [
    { label: "plain" as const, fastPath: false },
    { label: "fast" as const, fastPath: true },
  ]) {
    let memberships: Membership[] = [
      [alice, eng],
      [eng, acmeEditor],
      [bob, initechViewer],
      [carol, notesAdmin],
    ];
    const reachCounter = new StampedCounter(1);
    const recordsCounter = new StampedCounter(1);
    const boundsCounter = new StampedCounter(1);
    const keptCache = new KeptAccessCache<AccessDomainConfig>();
    let countingBuilds = false;
    let domainBuilds = 0;

    let activeCtx: () => AccessRequestContext = () => ({ origin: "system", context: [] });

    const si = base
      .Seneca({ log: "silent", debug: { undead: true } })
      .use(base.Entity, { mem_store: false });

    bridgeLegacyStoreApi(si);
    await config.mountStore(si, { fastPath: mode.fastPath });

    si.use(SenecaAccess, {
      fastPath: mode.fastPath,
      keptCache,
      readStamps: () => ({
        reach: reachCounter.current,
        records: recordsCounter.current,
        bounds: boundsCounter.current,
      }),
      guardMessage: (msg) => msg["role"] === "report",
      domain: () => {
        if (countingBuilds) domainBuilds += 1;
        return {
          directory: directoryOfRecords(kinds, records, [...memberships]),
          kinds,
          entityKindFor: (msg) => {
            if (msg["name"] === taskName) return taskKind;
            if (msg["name"] === noteName) return noteKind;
            return undefined;
          },
          ownedFor: () => (target: Actor) => {
            if (actorEq(target, acmeEditor)) return acmeEditorPolicy;
            if (actorEq(target, initechViewer)) return initechViewerPolicy;
            if (actorEq(target, notesAdmin)) return notesAdminPolicy;
            return NOTHING;
          },
          limits,
          specialFieldsFor: (_ek, msg) => (msg["name"] === taskName ? taskSf : undefined),
        };
      },
      resolveContext: () => activeCtx(),
      ...(config.accessOptions ?? {}),
    });

    si.add("role:report,cmd:run", (_msg: unknown, reply: (err: Error | null, res?: unknown) => void) =>
      reply(null, { generated: true }),
    );

    await si.ready();

    const saveAsync = (ent: any) =>
      new Promise<any>((resolve, reject) =>
        ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );
    const loadAsync = (ent: any, q: Record<string, unknown>) =>
      new Promise<any>((resolve, reject) =>
        ent.load$(q, (err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );
    const listAsync = (ent: any, q: Record<string, unknown>) =>
      new Promise<any[]>((resolve, reject) =>
        ent.list$(q, (err: Error | null, res: any[]) => (err ? reject(err) : resolve(res))),
      );
    const removeAsync = (ent: any, q: Record<string, unknown>) =>
      new Promise<any>((resolve, reject) =>
        ent.remove$(q, (err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );
    const actAsync = (msg: Record<string, unknown>) =>
      new Promise<any>((resolve, reject) =>
        si.act(msg, (err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );

    let step = "init";
    try {
      // Seed dataset as system origin (stamping `_sa_org_project` and `_sa_not_secret`).
      activeCtx = () => ({ origin: "system", context: [] });
      const taskSeed = [
        { id$: "t1", org_id: "acme", project_id: "p1", title: "public-p1", priority: 10, classification: "public" },
        { id$: "t2", org_id: "acme", project_id: "p1", title: "null-class-p1", priority: 20 },
        { id$: "t3", org_id: "acme", project_id: "p1", title: "secret-p1", priority: 30, classification: "secret" },
        { id$: "t4", org_id: "acme", project_id: "p2", title: "null-class-p2", priority: 40 },
        { id$: "t5", org_id: "acme", project_id: "frozen", title: "frozen-task", priority: 50, classification: "public" },
        { id$: "t6", org_id: "initech", project_id: "p9", title: "initech-null", priority: 15 },
        { id$: "t7", org_id: "initech", project_id: "p9", title: "initech-secret", priority: 25, classification: "secret" },
      ];
      for (const row of taskSeed) {
        step = `seed_${row.id$}`;
        await saveAsync(si.entity(taskName).data$(row));
      }
      step = "seed_note";
      await saveAsync(
        si.entity(noteName).data$({
          id$: "n1",
          org_id: "acme",
          project_id: "p1",
          user_id: "carol",
          body: "carol-note",
        }),
      );
      step = "after_seed";

      const stampsNow = () => ({
        reach: reachCounter.current,
        records: recordsCounter.current,
        bounds: boundsCounter.current,
      });

      const asAlice = () => {
        activeCtx = () => ({
          origin: "identified",
          identification: { user: alice },
          context: [["org", "acme"]],
          stamps: stampsNow(),
        });
      };
      const asBob = () => {
        activeCtx = () => ({
          origin: "identified",
          identification: { user: bob },
          context: [["org", "initech"]],
          stamps: stampsNow(),
        });
      };
      const asCarolRo = () => {
        activeCtx = () => ({
          origin: "identified",
          identification: { user: carol, credential: carolRoCred },
          context: [["org", "acme"]],
          stamps: stampsNow(),
        });
      };

      // 1. Pre-warm Alice & verify warm reuse on fast path
      asAlice();
      countingBuilds = true;
      await actAsync({ sys: "access", cmd: "warm", user: alice });
      const buildsAfterWarm = domainBuilds;

      // 2. Alice lists tasks (includes NULL-classification t2 & t4; excludes secret t3 & initech t6/t7!)
      const aliceAll = await listAsync(si.entity(taskName), { sort$: { priority: 1 } });
      const alicePage = await listAsync(si.entity(taskName), {
        sort$: { priority: 1 },
        skip$: 1,
        limit$: 2,
      });
      // Exact-context paginated list fixing BOTH carried places (`org` + `project: "p1"`):
      // enables exact SQL `skip$/limit$` pushdown while cross-project `alicePage` stays post-filtered!
      activeCtx = () => ({
        origin: "identified",
        identification: { user: alice },
        context: [
          ["org", "acme"],
          ["project", "p1"],
        ],
        stamps: stampsNow(),
      });
      const aliceExactP1Page = await listAsync(si.entity(taskName), {
        sort$: { priority: 1 },
        skip$: 1,
        limit$: 1,
      });
      asAlice();
      const aliceProjected = await listAsync(si.entity(taskName), {
        sort$: { priority: 1 },
        fields$: ["title"],
      });
      const buildsAfterHits = domainBuilds;
      countingBuilds = false;

      if (mode.fastPath) {
        assert.equal(buildsAfterWarm, 1, "cmd:warm should build Alice domain once");
        assert.equal(
          buildsAfterHits,
          1,
          "warm keptCache must serve subsequent list$ calls without rebuilding domain",
        );
      }

      // 3. Alice load$ by ID (allowed t2 vs refused secret t3 & foreign t6 -> null!)
      const loadAllowed = await loadAsync(si.entity(taskName), { id: "t2" });
      const loadSecret = await loadAsync(si.entity(taskName), { id: "t3" });
      const loadForeign = await loadAsync(si.entity(taskName), { id: "t6" });

      // 4. Bob lists tasks (sees NULL-classification t6, excludes secret t7 & acme rows!)
      asBob();
      const bobAll = await listAsync(si.entity(taskName), { sort$: { priority: 1 } });

      // 5. Non-entity inward message: Alice allowed, Bob denied!
      let bobReportAllowed = false;
      try {
        await actAsync({ role: "report", cmd: "run" });
        bobReportAllowed = true;
      } catch (err) {
        assert.ok(err instanceof AccessDeniedError && err.code === "access_denied");
      }
      asAlice();
      const aliceReport = await actAsync({ role: "report", cmd: "run" });

      // 6. Alice save$ create with spoofed `_sa_*` fields -> overwritten cleanly!
      const created = await saveAsync(
        si.entity(taskName).data$({
          id$: "t_new",
          org_id: "acme",
          project_id: "p1",
          title: "new-task",
          priority: 12,
          _sa_org_project: "SPOOFED",
          _sa_not_secret: false,
        }),
      );
      const reloadedNew = await loadAsync(si.entity(taskName), { id: "t_new" });
      assert.equal(reloadedNew?.id, "t_new");
      if (mode.fastPath) {
        assert.equal(created._sa_org_project, "acme#p1");
        assert.equal(created._sa_not_secret, true);
      }

      // 7. Alice save$ update on frozen project task `t5` -> DENIED by place bound!
      let frozenUpdateDenied = false;
      try {
        await saveAsync(
          si.entity(taskName).data$({
            id: "t5",
            org_id: "acme",
            project_id: "frozen",
            title: "mutated-frozen",
            priority: 50,
            classification: "public",
          }),
        );
      } catch (err) {
        if (err instanceof AccessDeniedError && err.code === "access_denied") {
          frozenUpdateDenied = true;
        } else {
          throw err;
        }
      }

      // 8. Carol with read-only credential removing closed note `n1` -> DENIED!
      asCarolRo();
      const carolLoadNote = await loadAsync(si.entity(noteName), { id: "n1" });
      let carolRemoveDenied = false;
      try {
        await removeAsync(si.entity(noteName), { id: "n1" });
      } catch (err) {
        if (err instanceof AccessDeniedError && err.code === "access_denied") {
          carolRemoveDenied = true;
        } else {
          throw err;
        }
      }

      // 9. Alice removes `t_new` -> ALLOWED!
      asAlice();
      await removeAsync(si.entity(taskName), { id: "t_new" });
      const afterRemoveNew = await loadAsync(si.entity(taskName), { id: "t_new" });

      // 10. Stage 7 stamp-bump membership revocation + `cmd:invalidate`
      reachCounter.applyWrite(() => {
        memberships = memberships.filter(([m]) => !actorEq(m, alice));
      });
      const aliceAfterRevoke = await listAsync(si.entity(taskName), { sort$: { priority: 1 } });
      await actAsync({ sys: "access", cmd: "invalidate", user: alice });

      const sortIds = (rows: any[]) =>
        config.supportsSort === false
          ? rows.map((r) => String(r.id)).sort()
          : rows.map((r) => String(r.id));

      const projectedRows = aliceProjected.map((r) => ({ id: String(r.id), title: r.title }));
      if (config.supportsSort === false) {
        projectedRows.sort((a, b) => a.id.localeCompare(b.id));
      }

      results[mode.label] = {
        aliceAll: sortIds(aliceAll),
        alicePage:
          config.supportsSort === false
            ? alicePage.length
            : alicePage.map((r) => String(r.id)),
        aliceExactP1Page:
          config.supportsSort === false
            ? aliceExactP1Page.length
            : aliceExactP1Page.map((r) => String(r.id)),
        aliceProjected: projectedRows,
        loadAllowed: loadAllowed?.id ?? null,
        loadSecret,
        loadForeign,
        bobAll: sortIds(bobAll),
        aliceReport: aliceReport?.generated === true,
        bobReportAllowed,
        frozenUpdateDenied,
        carolLoadNote: carolLoadNote?.id ?? null,
        carolRemoveDenied,
        afterRemoveNew,
        aliceAfterRevoke: sortIds(aliceAfterRevoke),
      };

      if (config.afterMode !== undefined) {
        await config.afterMode({
          seneca: si,
          fastPath: mode.fastPath,
          keptCache,
          domainBuildsAfterWarm: buildsAfterWarm,
          domainBuildsAfterHits: buildsAfterHits,
        });
      }
    } catch (err) {
      if (err instanceof Error) {
        throw new Error(`[mode=${mode.label} step=${step}] ${err.message}`, { cause: err });
      }
      throw err;
    } finally {
      await si.close();
      if (config.cleanup !== undefined) {
        await config.cleanup();
      }
    }
  }

  const plain = results["plain"]!;
  const fast = results["fast"]!;

  // Assert exact expected verdicts on the plain reference check first:
  assert.deepEqual(plain["aliceAll"], ["t1", "t2", "t4", "t5"]);
  if (config.supportsSort !== false) {
    assert.deepEqual(plain["alicePage"], ["t2", "t4"]);
    assert.deepEqual(plain["aliceExactP1Page"], ["t2"]);
  }
  assert.equal(plain["loadAllowed"], "t2");
  assert.equal(plain["loadSecret"], null);
  assert.equal(plain["loadForeign"], null);
  assert.deepEqual(plain["bobAll"], ["t6"]);
  assert.equal(plain["aliceReport"], true);
  assert.equal(plain["bobReportAllowed"], false);
  assert.equal(plain["frozenUpdateDenied"], true);
  assert.equal(plain["carolLoadNote"], "n1");
  assert.equal(plain["carolRemoveDenied"], true);
  assert.equal(plain["afterRemoveNew"], null);
  assert.deepEqual(plain["aliceAfterRevoke"], []);

  // Assert 100% parity between `fastPath: true` and `fastPath: false`!
  assert.deepEqual(fast, plain, "fastPath: true must match plain reference check identically");

  return { plain, fast };
}
