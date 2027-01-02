// Reproducible benchmark suite for @seneca/access comparing the plain reference
// check (`fastPath: false`) against verified optimisations (`fastPath: true`).
//
// Run with: npm run bench
//
// Every benchmark verifies 100% result parity between `fastPath: false`
// and `fastPath: true` before reporting timings and candidate scan counts.

import assert from "node:assert/strict";
import { performance } from "node:perf_hooks";
import {
  KeptAccessCache,
  NO_LIMITS,
  NOTHING,
  PLAIN,
  SenecaAccess,
  StampedCounter,
  allowsEntityBounded,
  carried,
  condEquals,
  directoryOfRecords,
  excluding,
  grant,
  lookupActorMap,
  markField,
  prepareEntityRequest,
  queryOf,
  type AccessDomainConfig,
  type AccessRequestContext,
  type Actor,
  type EntityKind,
  type EntitySpecialFieldsConfig,
  type FlagHelper,
  type Helper,
  type Identification,
  type Kinds,
  type Policy,
  type Query,
  type Scope,
  type SenecaLike,
  type SenecaPriorHandler,
  type StoreKeys,
} from "../src/index.ts";

interface TaskRow {
  readonly id: string;
  readonly org_id: string;
  readonly project_id: string;
  readonly classification: string;
  readonly title: string;
  readonly _sa_org_project: string;
  readonly _sa_not_secret: boolean;
  readonly [key: string]: unknown;
}

interface BenchResult {
  readonly name: string;
  readonly leanBasis: string;
  readonly plainMsPerOp: number;
  readonly fastMsPerOp: number;
  readonly speedup: number;
  readonly metricNote: string;
}

const KINDS: Kinds = [
  { name: "org", sort: carried("org_id") },
  { name: "project", sort: carried("project_id"), requires: ["org"] },
  { name: "user", sort: carried("user_id") },
  { name: "role", sort: PLAIN },
];

const TASK_KIND: EntityKind = {
  carries: ["org", "project"],
  closed: false,
};

const ORG_PROJECT_HELPER: Helper = {
  name: "_sa_org_project",
  fields: ["org_id", "project_id"],
  injective: true,
  token: ([org, project]) => `${String(org)}#${String(project)}`,
};

const NOT_SECRET_FLAG: FlagHelper = {
  name: "_sa_not_secret",
  flagValue: true,
  absentValue: false,
  predicate: { kind: "not", inner: condEquals("classification", "secret") },
};

const TASK_KEYS: StoreKeys = {
  required: ["_sa_org_project", "_sa_not_secret"],
  indexes: [
    {
      partition: ["_sa_org_project"],
      sort: ["_sa_not_secret"],
    },
    {
      partition: ["_sa_org_project"],
    },
  ],
};

const TASK_SPECIAL_FIELDS: EntitySpecialFieldsConfig = {
  keys: TASK_KEYS,
  helpers: [ORG_PROJECT_HELPER],
  flags: [NOT_SECRET_FLAG],
  isHelperBackfilled: () => true,
  isFlagBackfilled: () => true,
  isKeysRequiredBackfilled: () => true,
};

const EDITOR_POLICY: Policy = excluding(
  grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"]],
    [["sys", "entity"], ["cmd", "list"], ["name", "task"]],
    [["sys", "entity"], ["cmd", "save"], ["name", "task"]],
  ]),
  [[[markField("classification"), "secret"]]],
);

const REPORT_POLICY: Policy = grant([[["role", "report"], ["cmd", "summary"]]]);

function buildDataset(numOrgs: number, projectsPerOrg: number, tasksPerProject: number): TaskRow[] {
  const rows: TaskRow[] = [];
  let seq = 1;
  for (let o = 0; o < numOrgs; o++) {
    const orgId = o === 0 ? "acme" : `org_${String(o).padStart(2, "0")}`;
    for (let p = 0; p < projectsPerOrg; p++) {
      const projectId = `p${p + 1}`;
      for (let t = 0; t < tasksPerProject; t++) {
        const id = `t_${String(seq++).padStart(5, "0")}`;
        const classification = t % 5 === 0 ? "secret" : "public";
        rows.push({
          id,
          org_id: orgId,
          project_id: projectId,
          classification,
          title: `Task ${id}`,
          _sa_org_project: `${orgId}#${projectId}`,
          _sa_not_secret: classification !== "secret",
        });
      }
    }
  }
  return rows;
}

function buildDomain(extraUsers = 40) {
  const alice = { kind: "user", id: "alice" } as const;
  const acme = { kind: "org", id: "acme" } as const;
  const p1 = { kind: "project", id: "p1" } as const;
  const p2 = { kind: "project", id: "p2" } as const;
  const editor = { kind: "role", id: "editor" } as const;
  const reporter = { kind: "role", id: "reporter" } as const;

  const recordEntries: [
    { readonly kind: string; readonly id: string },
    readonly (readonly [string, string])[],
  ][] = [
    [alice, []],
    [acme, []],
    [editor, []],
    [reporter, []],
  ];
  for (let p = 1; p <= 10; p++) {
    recordEntries.push([{ kind: "project", id: `p${p}` }, [["org_id", "acme"]]]);
  }

  // Alice -> p1 -> editor (scope handed on: org=acme, project=p1)
  // Alice -> p2 -> editor (scope handed on: org=acme, project=p2)
  // Alice -> acme -> reporter (scope handed on: org=acme)
  const memberships: (readonly [
    { readonly kind: string; readonly id: string },
    { readonly kind: string; readonly id: string },
  ])[] = [
    [alice, p1],
    [alice, p2],
    [p1, editor],
    [p2, editor],
    [alice, acme],
    [acme, reporter],
  ];

  for (let i = 0; i < extraUsers; i++) {
    const u = { kind: "user", id: `u_${i}` } as const;
    const orgId = `org_${String((i % 19) + 1).padStart(2, "0")}`;
    const o = { kind: "org", id: orgId } as const;
    const pr = { kind: "project", id: `${orgId}_p1` } as const;
    recordEntries.push([u, []], [o, []], [pr, [["org_id", orgId]]]);
    memberships.push([u, pr], [pr, editor]);
  }

  const dir = directoryOfRecords(KINDS, lookupActorMap(recordEntries), memberships);
  const owned = (target: Actor): Policy => {
    if (target.kind === "role" && target.id === "editor") return EDITOR_POLICY;
    if (target.kind === "role" && target.id === "reporter") return REPORT_POLICY;
    return NOTHING;
  };
  return { dir, owned };
}

function resolveAliceContext(msg: Record<string, unknown>): AccessRequestContext {
  const meta = (msg["meta$"] ?? {}) as { custom?: { user?: string; org?: string } };
  const user = meta.custom?.user ?? "alice";
  const org = meta.custom?.org ?? "acme";
  return {
    origin: "identified",
    identification: { user: { kind: "user", id: user } },
    context: [["org", org]],
  };
}

/**
 * Minimal indexed Seneca-like harness whose base `sys:entity,cmd:list` handler
 * uses a hash index when `_sa_org_project` or `org` is queried, otherwise scans
 * all rows. Counts exact rows touched by the store on every list call.
 */
function createIndexedSenecaHarness(rows: readonly TaskRow[]) {
  const byOrgProject = new Map<string, TaskRow[]>();
  const byOrg = new Map<string, TaskRow[]>();
  for (const row of rows) {
    let opList = byOrgProject.get(row._sa_org_project);
    if (!opList) {
      opList = [];
      byOrgProject.set(row._sa_org_project, opList);
    }
    opList.push(row);

    let oList = byOrg.get(row.org_id);
    if (!oList) {
      oList = [];
      byOrg.set(row.org_id, oList);
    }
    oList.push(row);
  }

  let rowsScanned = 0;
  let storeCalls = 0;
  const handlers = new Map<string, SenecaPriorHandler[]>();

  const patKey = (pat: string | Record<string, unknown>): string => {
    if (typeof pat === "string") return pat;
    return Object.keys(pat)
      .sort()
      .map((k) => `${k}:${String(pat[k])}`)
      .join(",");
  };

  const matchQuery = (row: TaskRow, q: Record<string, unknown>): boolean => {
    for (const [k, v] of Object.entries(q)) {
      if (k.endsWith("$")) continue;
      if (v !== null && typeof v === "object" && !Array.isArray(v)) {
        const ops = v as Record<string, unknown>;
        if ("in$" in ops && Array.isArray(ops["in$"])) {
          if (!ops["in$"].includes(row[k])) return false;
        } else if ("ne$" in ops) {
          if (row[k] === ops["ne$"]) return false;
        }
        continue;
      }
      if (row[k] !== v) return false;
    }
    return true;
  };

  const baseList: SenecaPriorHandler = (msg, reply) => {
    storeCalls++;
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    let candidates: readonly TaskRow[];

    if (typeof q["_sa_org_project"] === "string") {
      candidates = byOrgProject.get(q["_sa_org_project"]) ?? [];
    } else if (
      q["_sa_org_project"] !== null &&
      typeof q["_sa_org_project"] === "object" &&
      Array.isArray((q["_sa_org_project"] as Record<string, unknown>)["in$"])
    ) {
      const vals = (q["_sa_org_project"] as Record<string, unknown>)["in$"] as unknown[];
      const acc: TaskRow[] = [];
      for (const v of vals) {
        acc.push(...(byOrgProject.get(String(v)) ?? []));
      }
      candidates = acc;
    } else if (typeof q["org_id"] === "string") {
      candidates = byOrg.get(q["org_id"]) ?? [];
    } else {
      candidates = rows;
    }

    const out: TaskRow[] = [];
    const limit = typeof q["limit$"] === "number" ? q["limit$"] : undefined;
    const skip = typeof q["skip$"] === "number" ? q["skip$"] : 0;
    let matched = 0;

    for (const row of candidates) {
      rowsScanned++;
      if (!matchQuery(row, q)) continue;
      if (matched < skip) {
        matched++;
        continue;
      }
      matched++;
      out.push(row);
      if (limit !== undefined && out.length >= limit) break;
    }
    reply(null, out);
  };

  const listKey = patKey({ sys: "entity", cmd: "list" });
  handlers.set(listKey, [baseList]);

  let currentStack: SenecaPriorHandler[] = [];
  let currentIdx = -1;

  const seneca: SenecaLike = {
    add(pat, fn) {
      const key = patKey(pat);
      const stack = handlers.get(key) ?? [];
      stack.push(fn);
      handlers.set(key, stack);
      return this;
    },
    prior(msg, reply) {
      const nextIdx = currentIdx - 1;
      const fn = currentStack[nextIdx];
      if (!fn) {
        reply(new Error("No prior handler"));
        return;
      }
      const prevIdx = currentIdx;
      currentIdx = nextIdx;
      let restored = false;
      const restore = () => {
        if (!restored) {
          restored = true;
          currentIdx = prevIdx;
        }
      };
      try {
        fn.call(seneca, msg, (err, res) => {
          restore();
          reply(err, res);
        });
      } finally {
        restore();
      }
    },
  };

  const callList = async (
    q: Record<string, unknown>,
    user = "alice",
    org = "acme",
  ): Promise<TaskRow[]> => {
    const stack = handlers.get(listKey)!;
    const prevStack = currentStack;
    const prevIdx = currentIdx;
    currentStack = stack;
    currentIdx = stack.length - 1;
    try {
      return await new Promise<TaskRow[]>((resolve, reject) => {
        stack[currentIdx]!.call(
          seneca,
          {
            sys: "entity",
            cmd: "list",
            name: "task",
            q,
            meta$: { custom: { user, org } },
          },
          (err, res) => {
            if (err) reject(err);
            else resolve(res as TaskRow[]);
          },
        );
      });
    } finally {
      currentStack = prevStack;
      currentIdx = prevIdx;
    }
  };

  return {
    seneca,
    callList,
    resetCounters: () => {
      rowsScanned = 0;
      storeCalls = 0;
    },
    getCounters: () => ({ rowsScanned, storeCalls }),
  };
}

function measureSync(iterations: number, fn: () => void): number {
  fn(); // warm-up
  const t0 = performance.now();
  for (let i = 0; i < iterations; i++) fn();
  return (performance.now() - t0) / iterations;
}

async function measureAsync(iterations: number, fn: () => Promise<void>): Promise<number> {
  await fn(); // warm-up
  const t0 = performance.now();
  for (let i = 0; i < iterations; i++) await fn();
  return (performance.now() - t0) / iterations;
}

async function main(): Promise<void> {
  // 20 orgs x 10 projects x 10 tasks = 2,000 rows (Alice can read 16 non-secret rows across acme/p1 & acme/p2)
  const rows = buildDataset(20, 10, 10);
  const { dir, owned } = buildDomain();
  const who: Identification = { user: { kind: "user", id: "alice" } };
  const context: Scope = [["org", "acme"]];
  const listMsg: Query = queryOf([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  const actorQuery: Query = queryOf([]);
  const entityQueries: Query[] = rows.map((r) =>
    queryOf([
      [markField("id"), r.id],
      [markField("org_id"), r.org_id],
      [markField("project_id"), r.project_id],
      [markField("classification"), r.classification],
    ]),
  );

  const results: BenchResult[] = [];

  // 1. Prepared Router vs Plain Entity Check (2,000 rows per pass)
  {
    const runPlain = (): number => {
      let count = 0;
      for (const eq of entityQueries) {
        if (
          allowsEntityBounded(
            dir,
            KINDS,
            owned,
            NO_LIMITS,
            who,
            context,
            TASK_KIND,
            listMsg,
            actorQuery,
            eq,
          )
        ) {
          count++;
        }
      }
      return count;
    };
    const prepared = prepareEntityRequest(
      dir,
      KINDS,
      owned,
      NO_LIMITS,
      who,
      context,
      TASK_KIND,
      listMsg,
      actorQuery,
    );
    const runFast = (): number => {
      let count = 0;
      for (const eq of entityQueries) {
        if (prepared.check(eq)) count++;
      }
      return count;
    };

    const plainCount = runPlain();
    const fastCount = runFast();
    assert.equal(fastCount, plainCount, "Benchmark 1 parity mismatch");
    assert.equal(plainCount, 16);

    const iters = 20;
    const plainMs = measureSync(iters, () => {
      runPlain();
    });
    const fastMs = measureSync(iters, () => {
      runFast();
    });
    results.push({
      name: "1. Prepared Router (2,000 entity checks)",
      leanBasis: "FastPath.lean (`checkEntityBoundedPrepared_eq_decide`)",
      plainMsPerOp: plainMs,
      fastMsPerOp: fastMs,
      speedup: plainMs / fastMs,
      metricNote: `${plainCount} visible / ${rows.length} checked`,
    });
  }

  // 2. Condition Pushdown + Normalization via SenecaAccess (2,000-row store)
  {
    const staticDomain: AccessDomainConfig = {
      directory: dir,
      kinds: KINDS,
      entityKindFor: () => TASK_KIND,
      ownedFor: () => owned,
      limits: NO_LIMITS,
    };

    const plainH = createIndexedSenecaHarness(rows);
    SenecaAccess.call(plainH.seneca, {
      fastPath: false,
      storeProfile: "memStore",
      domain: staticDomain,
      resolveContext: resolveAliceContext,
    });

    const fastH = createIndexedSenecaHarness(rows);
    SenecaAccess.call(fastH.seneca, {
      fastPath: true,
      storeProfile: "memStore",
      domain: staticDomain,
      resolveContext: resolveAliceContext,
    });

    plainH.resetCounters();
    const plainOut = await plainH.callList({});
    const plainScan = plainH.getCounters().rowsScanned;

    fastH.resetCounters();
    const fastOut = await fastH.callList({});
    const fastScan = fastH.getCounters().rowsScanned;

    assert.deepStrictEqual(
      fastOut.map((r) => r.id),
      plainOut.map((r) => r.id),
      "Benchmark 2 parity mismatch",
    );

    const iters = 25;
    const plainMs = await measureAsync(iters, async () => {
      await plainH.callList({});
    });
    const fastMs = await measureAsync(iters, async () => {
      await fastH.callList({});
    });
    results.push({
      name: "2. Bounds Pushdown List (2,000-row store)",
      leanBasis: "Pushdown.lean + Normalize.lean",
      plainMsPerOp: plainMs,
      fastMsPerOp: fastMs,
      speedup: plainMs / fastMs,
      metricNote: `rows scanned: ${plainScan} -> ${fastScan} (${(plainScan / Math.max(fastScan, 1)).toFixed(1)}x fewer)`,
    });
  }

  // 3. Special Fields (_sa_org_project + _sa_not_secret) + K-Way Keyed Paging (skip$: 4, limit$: 8)
  {
    const staticDomain: AccessDomainConfig = {
      directory: dir,
      kinds: KINDS,
      entityKindFor: () => TASK_KIND,
      ownedFor: () => owned,
      limits: NO_LIMITS,
      specialFieldsFor: () => TASK_SPECIAL_FIELDS,
    };

    const plainH = createIndexedSenecaHarness(rows);
    SenecaAccess.call(plainH.seneca, {
      fastPath: false,
      storeProfile: "dynamoStore",
      domain: staticDomain,
      resolveContext: resolveAliceContext,
    });

    const fastH = createIndexedSenecaHarness(rows);
    SenecaAccess.call(fastH.seneca, {
      fastPath: true,
      storeProfile: "dynamoStore",
      rankEntity: (r) => Number(String((r as TaskRow).id).slice(2)),
      domain: staticDomain,
      resolveContext: resolveAliceContext,
    });

    const pagedQuery = { sort$: { id: 1 }, skip$: 4, limit$: 8 };

    plainH.resetCounters();
    const plainOut = await plainH.callList(pagedQuery);
    const plainScan = plainH.getCounters().rowsScanned;

    fastH.resetCounters();
    const fastOut = await fastH.callList(pagedQuery);
    const fastScan = fastH.getCounters().rowsScanned;

    assert.deepStrictEqual(
      fastOut.map((r) => r.id),
      plainOut.map((r) => r.id),
      "Benchmark 3 parity mismatch",
    );
    assert.equal(fastOut.length, 8);

    const iters = 25;
    const plainMs = await measureAsync(iters, async () => {
      await plainH.callList(pagedQuery);
    });
    const fastMs = await measureAsync(iters, async () => {
      await fastH.callList(pagedQuery);
    });
    results.push({
      name: "3. Special Fields + K-Way Paged GSI (skip=4, limit=8)",
      leanBasis: "SpecialFields.lean + PagedPlan.lean",
      plainMsPerOp: plainMs,
      fastMsPerOp: fastMs,
      speedup: plainMs / fastMs,
      metricNote: `rows scanned: ${plainScan} -> ${fastScan} (${(plainScan / Math.max(fastScan, 1)).toFixed(1)}x fewer)`,
    });
  }

  // 4. Warm-Process Kept Revision Stamps (KeptAccessCache, 50 requests)
  {
    let plainBuilds = 0;
    let fastBuilds = 0;
    const reachCounter = new StampedCounter(1);
    const recordsCounter = new StampedCounter(1);
    const boundsCounter = new StampedCounter(1);
    const cache = new KeptAccessCache<AccessDomainConfig>();

    const makeFreshDomain = (onBuild: () => void) => (): AccessDomainConfig => {
      onBuild();
      const built = buildDomain(400);
      return {
        directory: built.dir,
        kinds: KINDS,
        entityKindFor: () => TASK_KIND,
        ownedFor: () => built.owned,
        limits: NO_LIMITS,
        specialFieldsFor: () => TASK_SPECIAL_FIELDS,
      };
    };

    const plainH = createIndexedSenecaHarness(rows);
    SenecaAccess.call(plainH.seneca, {
      fastPath: false,
      storeProfile: "dynamoStore",
      domain: makeFreshDomain(() => {
        plainBuilds++;
      }),
      resolveContext: resolveAliceContext,
    });

    const fastH = createIndexedSenecaHarness(rows);
    SenecaAccess.call(fastH.seneca, {
      fastPath: true,
      storeProfile: "dynamoStore",
      rankEntity: (r) => Number(String((r as TaskRow).id).slice(2)),
      keptCache: cache,
      readStamps: () => ({
        reach: reachCounter.current,
        records: recordsCounter.current,
        bounds: boundsCounter.current,
      }),
      domain: makeFreshDomain(() => {
        fastBuilds++;
      }),
      resolveContext: resolveAliceContext,
    });

    const reqCount = 50;
    const tPlain0 = performance.now();
    let plainSample: string[] = [];
    for (let i = 0; i < reqCount; i++) {
      const res = await plainH.callList({ sort$: { id: 1 }, limit$: 5 });
      if (i === 0) plainSample = res.map((r) => r.id);
    }
    const plainMs = (performance.now() - tPlain0) / reqCount;

    const tFast0 = performance.now();
    let fastSample: string[] = [];
    for (let i = 0; i < reqCount; i++) {
      const res = await fastH.callList({ sort$: { id: 1 }, limit$: 5 });
      if (i === 0) fastSample = res.map((r) => r.id);
    }
    const fastMs = (performance.now() - tFast0) / reqCount;

    assert.deepStrictEqual(fastSample, plainSample, "Benchmark 4 parity mismatch");
    assert.equal(
      fastBuilds,
      1,
      "KeptAccessCache should build domain exactly once across warm requests",
    );

    results.push({
      name: `4. Warm Gateway Kept Stamps (${reqCount} requests)`,
      leanBasis: "Kept.lean (`Kept.freshFor_of_stamped`)",
      plainMsPerOp: plainMs,
      fastMsPerOp: fastMs,
      speedup: plainMs / fastMs,
      metricNote: `domain builds: ${plainBuilds} -> ${fastBuilds}`,
    });
  }

  console.log("\n@seneca/access Benchmark Results (fastPath: false vs fastPath: true)");
  console.log("Dataset: 2,000 multi-tenant tasks (20 orgs x 10 projects x 10 tasks)\n");
  console.log("| Benchmark | Lean Basis | Plain (ms/op) | Fast (ms/op) | Speedup | Impact |");
  console.log("| --- | --- | ---: | ---: | ---: | --- |");
  for (const r of results) {
    console.log(
      `| ${r.name} | ${r.leanBasis} | ${r.plainMsPerOp.toFixed(3)} | ${r.fastMsPerOp.toFixed(3)} | ${r.speedup.toFixed(1)}x | ${r.metricNote} |`,
    );
  }
  console.log(
    "\nAll benchmarks verified 100% result parity between fastPath: false and fastPath: true.",
  );
}

await main();
