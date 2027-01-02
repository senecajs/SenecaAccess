// Comprehensive performance validation scenarios for @seneca/access across
// Seneca message flow rates and all entity operations (`load$`, `list$`, `save$`,
// `remove$`) using `seneca-mem-store` + `StoreDelaySimulator`.
//
// Scenarios:
//   S1: Non-entity Seneca message flow rates (inward passthrough, allowed, denied, concurrency 1/8/32)
//   S2: Single-entity load$ operations (allowed, cross-tenant refused null, secret-excluded, closed kind)
//   S3: Multi-tenant list$ scaling curve (dataset sizes 100 -> 500 -> 2,000 -> 5,000)
//   S4: Simulated store delay profile sweep (none, lan-sql, cloud-nosql, high-latency)
//   S5: Special-purpose fields (_sa_org_project, _sa_not_secret) + K-way paged GSI (skip$/limit$)
//   S6: Write path: save$ create (+ spoof overwrite), save$ update, frozen-project refusal, remove$
//   S7: Warm-process gateway caching (KeptAccessCache / keptReachStamps) across 0% / 5% / 20% churn
//   S8: Per-optimisation switches.* ablation mapped to OPTIMISATION_MANIFEST Lean theorems

import assert from "node:assert/strict";
import { execSync } from "node:child_process";
import os from "node:os";
import { performance } from "node:perf_hooks";
import {
  AccessDeniedError,
  KeptAccessCache,
  NO_LIMITS,
  NOTHING,
  OPTIMISATION_MANIFEST,
  PLAIN,
  StampedCounter,
  actor,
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
  type FastPathSwitches,
  type FlagHelper,
  type Helper,
  type Kinds,
  type Limits,
  type Membership,
  type OptimisationName,
  type Policy,
  type Scope,
  type SenecaAccessOptions,
  type StoreKeys,
} from "../src/index.ts";
import {
  createPerfSenecaRuntime,
  type PerfSenecaRuntime,
} from "./delay-plugin.ts";
import {
  DELAY_PROFILES,
  measureConcurrentOps,
  measureSequentialOps,
  type CacheChurnPoint,
  type CheckStatus,
  type DelayProfileName,
  type DelaySweepPoint,
  type KWayComparison,
  type LoadBehaviorPoint,
  type MessageFlowPoint,
  type ModeMetrics,
  type ModeName,
  type PerfReport,
  type ScalingPoint,
  type SwitchAblationPoint,
  type ValidationCheck,
  type WritePathPoint,
} from "./stats.ts";

export interface PerfSuiteRunOptions {
  readonly profile: "quick" | "standard" | "full";
  readonly seed: number;
  readonly delayFilter: DelayProfileName | "all";
  readonly requireSeneca?: boolean;
  readonly onProgress?: (stage: string) => void;
}

interface ProfileSizing {
  readonly msgOps: number;
  readonly msgBurstOps: number;
  readonly loadIters: number;
  readonly scalingSizes: readonly number[];
  readonly scalingIters: number;
  readonly delaySweepSize: number;
  readonly delaySweepIters: number;
  readonly kwayDatasetSize: number;
  readonly kwayIters: number;
  readonly writeIters: number;
  readonly churnUsers: number;
  readonly churnReqs: number;
  readonly ablationSize: number;
  readonly ablationIters: number;
}

const PROFILE_SIZING: Readonly<Record<"quick" | "standard" | "full", ProfileSizing>> = {
  quick: {
    msgOps: 250,
    msgBurstOps: 240,
    loadIters: 15,
    scalingSizes: [100, 500, 1500],
    scalingIters: 6,
    delaySweepSize: 400,
    delaySweepIters: 5,
    kwayDatasetSize: 1000,
    kwayIters: 8,
    writeIters: 8,
    churnUsers: 250,
    churnReqs: 40,
    ablationSize: 800,
    ablationIters: 8,
  },
  standard: {
    msgOps: 800,
    msgBurstOps: 600,
    loadIters: 25,
    scalingSizes: [100, 500, 2000, 5000],
    scalingIters: 10,
    delaySweepSize: 800,
    delaySweepIters: 8,
    kwayDatasetSize: 2000,
    kwayIters: 12,
    writeIters: 12,
    churnUsers: 450,
    churnReqs: 80,
    ablationSize: 1200,
    ablationIters: 12,
  },
  full: {
    msgOps: 2000,
    msgBurstOps: 1200,
    loadIters: 40,
    scalingSizes: [100, 500, 2000, 5000],
    scalingIters: 15,
    delaySweepSize: 1200,
    delaySweepIters: 12,
    kwayDatasetSize: 4000,
    kwayIters: 16,
    writeIters: 20,
    churnUsers: 600,
    churnReqs: 120,
    ablationSize: 2000,
    ablationIters: 16,
  },
};

// --- Shared Multi-Tenant Domain Model (mirrors TrackerExamples.lean & model/tracker.aontu) ---

const KINDS: Kinds = [
  { name: "org", sort: carried("org_id") },
  { name: "project", sort: carried("project_id"), requires: ["org"] },
  { name: "user", sort: carried("user_id") },
  { name: "role", sort: PLAIN },
];

const TASK_KIND: EntityKind = { carries: ["org", "project"], closed: false };
const NOTE_KIND: EntityKind = { carries: ["org", "project", "user"], closed: true };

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
    { partition: ["_sa_org_project"], sort: ["_sa_not_secret"] },
    { partition: ["_sa_org_project"] },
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
    [["sys", "entity"], ["cmd", "save"], ["name", "task"]],
    [["sys", "entity"], ["cmd", "remove"], ["name", "task"]],
  ]),
  [[[markField("classification"), "secret"]]],
);

const NOTE_OWNER_POLICY: Policy = grant([
  [["sys", "entity"], ["cmd", "load"], ["name", "note"], [markField("user_id"), "alice"]],
  [["sys", "entity"], ["cmd", "save"], ["name", "note"], [markField("user_id"), "alice"]],
]);

const REPORT_POLICY: Policy = grant([[["role", "report"], ["cmd", "run"]]]);

const FROZEN_BOUND: Policy = grant([[["sys", "entity"], ["cmd", "load"]]]);

const ALICE = actor("user", "alice");
const BOB = actor("user", "bob");
const ACME = actor("org", "acme");
const INITECH = actor("org", "initech");
const P1 = actor("project", "p1");
const P2 = actor("project", "p2");
const FROZEN = actor("project", "frozen");
const EDITOR = actor("role", "editor");
const NOTE_OWNER = actor("role", "note_owner");
const REPORTER = actor("role", "reporter");

interface BuiltPerfDomain {
  readonly domain: AccessDomainConfig;
  readonly limits: Limits;
  readonly owned: (target: Actor) => Policy;
}

function buildPerfDomain(
  extraUsers = 40,
  withSpecialFields = true,
  includeP2 = true,
): BuiltPerfDomain {
  const recordEntries: [Actor, Scope][] = [
    [ALICE, []],
    [BOB, []],
    [ACME, []],
    [INITECH, []],
    [FROZEN, [["org_id", "acme"]]],
    [EDITOR, []],
    [NOTE_OWNER, []],
    [REPORTER, []],
  ];
  for (let p = 1; p <= 10; p++) {
    recordEntries.push([actor("project", `p${p}`), [["org_id", "acme"]]]);
  }
  for (let o = 1; o < 20; o++) {
    const orgId = `org_${String(o).padStart(2, "0")}`;
    recordEntries.push([actor("org", orgId), []]);
    recordEntries.push([actor("project", `${orgId}_p1`), [["org_id", orgId]]]);
  }
  recordEntries.push([actor("project", "ini_p1"), [["org_id", "initech"]]]);

  const memberships: Membership[] = [
    [ALICE, P1],
    ...(includeP2 ? ([[ALICE, P2]] as Membership[]) : []),
    [ALICE, FROZEN],
    [P1, EDITOR],
    [P2, EDITOR],
    [FROZEN, EDITOR],
    [ALICE, NOTE_OWNER],
    [ALICE, ACME],
    [ACME, REPORTER],
    [BOB, actor("project", "ini_p1")],
    [actor("project", "ini_p1"), EDITOR],
  ];

  for (let i = 0; i < extraUsers; i++) {
    const u = actor("user", `u_${i}`);
    const orgId = `org_${String((i % 19) + 1).padStart(2, "0")}`;
    const pr = actor("project", `${orgId}_p1`);
    recordEntries.push([u, []]);
    memberships.push([u, pr]);
  }

  const directory = directoryOfRecords(KINDS, lookupActorMap(recordEntries), memberships);
  const owned = (target: Actor): Policy => {
    if (target.kind === "role" && target.id === "editor") return EDITOR_POLICY;
    if (target.kind === "role" && target.id === "note_owner") return NOTE_OWNER_POLICY;
    if (target.kind === "role" && target.id === "reporter") return REPORT_POLICY;
    return NOTHING;
  };
  const limits: Limits = {
    bound: lookupActorMap([[FROZEN, FROZEN_BOUND]]),
    system: grant([[]]),
  };

  const domain: AccessDomainConfig = {
    directory,
    kinds: KINDS,
    entityKindFor: (msg) => {
      if (msg["name"] === "task") return TASK_KIND;
      if (msg["name"] === "note") return NOTE_KIND;
      return undefined;
    },
    ownedFor: () => owned,
    limits,
    extraBoundKeys: [],
    ...(withSpecialFields
      ? {
          specialFieldsFor: (_ek: EntityKind, msg: Record<string, unknown>) =>
            msg["name"] === "task" ? TASK_SPECIAL_FIELDS : undefined,
        }
      : {}),
  };

  return { domain, limits, owned };
}

function makeResolveContext(getSeeding: () => boolean) {
  return (msg: Record<string, unknown>, meta?: Record<string, unknown>): AccessRequestContext => {
    const custom = ((meta?.["custom"] ??
      (msg["meta$"] as Record<string, unknown> | undefined)?.["custom"] ??
      {}) as Record<string, unknown>);
    if (getSeeding() || custom["seeding"] === true) {
      return { origin: "system" };
    }
    const userId = typeof custom["user"] === "string" ? custom["user"] : "alice";
    const orgId = typeof custom["org"] === "string" ? custom["org"] : "acme";
    const ctx: [string, string][] = [["org", orgId]];
    if (typeof custom["project"] === "string") {
      ctx.push(["project", custom["project"]]);
    }
    return {
      origin: "identified",
      identification: { user: actor("user", userId) },
      context: ctx,
    };
  };
}

interface SeededIds {
  readonly allowedTaskId: string;
  readonly secretTaskId: string;
  readonly otherTenantTaskId: string;
  readonly frozenTaskId: string;
  readonly aliceNoteId: string;
  readonly bobNoteId: string;
  readonly totalTasks: number;
}

async function seedMultiTenantTasks(
  rt: PerfSenecaRuntime,
  totalTasks: number,
): Promise<SeededIds> {
  const numOrgs = 20;
  const projectsPerOrg = 10;
  let seq = 1;
  let allowedTaskId = "";
  let secretTaskId = "";
  let otherTenantTaskId = "";

  // Guarantee Alice has deterministic rows in acme/p1 and acme/p2 even for small datasets
  const perPartition = Math.max(1, Math.floor(totalTasks / (numOrgs * projectsPerOrg)));
  const minAcmePerProject = Math.max(perPartition, 10);

  for (let p = 1; p <= 2; p++) {
    for (let t = 0; t < minAcmePerProject && seq <= totalTasks; t++) {
      const id = `t_${String(seq++).padStart(5, "0")}`;
      const classification = t % 5 === 0 ? "secret" : "public";
      await rt.seedEntity("task", {
        id$: id,
        org_id: "acme",
        project_id: `p${p}`,
        classification,
        title: `Task ${id}`,
        _sa_org_project: `acme#p${p}`,
        _sa_not_secret: classification !== "secret",
      });
      if (allowedTaskId === "" && classification === "public") allowedTaskId = id;
      if (secretTaskId === "" && classification === "secret") secretTaskId = id;
    }
  }

  // Seed a task in the frozen project for place-bound write-denial checks
  const frozenTaskId = `t_${String(seq++).padStart(5, "0")}`;
  await rt.seedEntity("task", {
    id$: frozenTaskId,
    org_id: "acme",
    project_id: "frozen",
    classification: "public",
    title: "Frozen task",
    _sa_org_project: "acme#frozen",
    _sa_not_secret: true,
  });

  // Seed remaining tasks across all other projects and tenants
  let idx = 0;
  while (seq <= totalTasks) {
    const o = idx % numOrgs;
    const p = Math.floor(idx / numOrgs) % projectsPerOrg;
    idx++;
    const orgId = o === 0 ? "acme" : o === 1 ? "initech" : `org_${String(o).padStart(2, "0")}`;
    const projectId = o === 0 ? `p${(p % 8) + 3}` : o === 1 ? "ini_p1" : `${orgId}_p1`;
    const id = `t_${String(seq++).padStart(5, "0")}`;
    const classification = seq % 5 === 0 ? "secret" : "public";
    await rt.seedEntity("task", {
      id$: id,
      org_id: orgId,
      project_id: projectId,
      classification,
      title: `Task ${id}`,
      _sa_org_project: `${orgId}#${projectId}`,
      _sa_not_secret: classification !== "secret",
    });
    if (otherTenantTaskId === "" && orgId === "initech") otherTenantTaskId = id;
  }

  // Closed-kind note entities (Alice's own note vs Bob's note)
  const aliceNoteId = "note_alice_1";
  const bobNoteId = "note_bob_1";
  await rt.seedEntity("note", {
    id$: aliceNoteId,
    org_id: "acme",
    project_id: "p1",
    user_id: "alice",
    classification: "public",
    body: "Alice private note",
  });
  await rt.seedEntity("note", {
    id$: bobNoteId,
    org_id: "acme",
    project_id: "p1",
    user_id: "bob",
    classification: "public",
    body: "Bob private note",
  });

  return {
    allowedTaskId,
    secretTaskId,
    otherTenantTaskId,
    frozenTaskId,
    aliceNoteId,
    bobNoteId,
    totalTasks: seq - 1,
  };
}

function readGitInfo(): { readonly sha: string; readonly branch: string } {
  try {
    const sha = execSync("git rev-parse --short HEAD", { encoding: "utf8" }).trim();
    const branch = execSync("git rev-parse --abbrev-ref HEAD", { encoding: "utf8" }).trim();
    return { sha, branch };
  } catch {
    return { sha: "unknown", branch: "unknown" };
  }
}

function rankTask(entity: unknown): number {
  const id = String((entity as Record<string, unknown>)?.["id"] ?? "");
  const m = /(\d+)$/.exec(id);
  return m ? Number(m[1]) : 0;
}

export async function runPerfValidationSuite(
  options: PerfSuiteRunOptions,
): Promise<PerfReport> {
  const suiteStart = performance.now();
  const sizing = PROFILE_SIZING[options.profile];
  const checks: ValidationCheck[] = [];
  let parityPassed = true;
  let detectedEngine: "seneca+seneca-mem-store" | "in-process-mem-store" = "in-process-mem-store";

  const recordCheck = (
    id: string,
    scenarioId: string,
    title: string,
    status: CheckStatus,
    actual: string,
    target: string,
    detail: string,
  ) => {
    if (status === "fail" && id.includes("parity")) parityPassed = false;
    checks.push({ id, scenarioId, title, status, actual, target, detail });
  };

  const progress = (msg: string) => options.onProgress?.(msg);

  // Helper to construct baseline / plain / fast runtimes with consistent options
  const makeRuntime = async (params: {
    readonly mode: ModeName;
    readonly delayProfile: DelayProfileName;
    readonly extraUsers?: number;
    readonly withSpecialFields?: boolean;
    readonly storeProfile?: "memStore" | "dynamoStore";
    readonly switches?: Partial<FastPathSwitches>;
    readonly onDomainBuild?: () => void;
    readonly keptCache?: KeptAccessCache<AccessDomainConfig>;
    readonly readStamps?: () => { readonly reach: number; readonly records: number; readonly bounds: number };
  }): Promise<PerfSenecaRuntime> => {
    let seeding = false;
    const built = buildPerfDomain(params.extraUsers ?? 40, params.withSpecialFields ?? true);
    const domainOpt =
      params.onDomainBuild !== undefined
        ? () => {
            params.onDomainBuild!();
            return buildPerfDomain(params.extraUsers ?? 40, params.withSpecialFields ?? true).domain;
          }
        : built.domain;

    const accessOptions: Partial<SenecaAccessOptions> | undefined =
      params.mode === "baseline"
        ? undefined
        : {
            fastPath: params.mode === "fast",
            ...(params.switches !== undefined ? { switches: params.switches } : {}),
            storeProfile: params.storeProfile ?? "memStore",
            ...(params.storeProfile === "dynamoStore" ? { rankEntity: rankTask } : {}),
            guardMessage: (m) => m["role"] === "report" || m["role"] === "admin",
            domain: domainOpt,
            ...(params.keptCache !== undefined ? { keptCache: params.keptCache } : {}),
            ...(params.readStamps !== undefined ? { readStamps: params.readStamps } : {}),
            resolveContext: makeResolveContext(() => seeding),
          };

    const rt = await createPerfSenecaRuntime({
      ...(accessOptions !== undefined ? { accessOptions } : {}),
      delayProfile: params.delayProfile,
      delaySeed: options.seed,
      ...(options.requireSeneca !== undefined ? { requireSeneca: options.requireSeneca } : {}),
      extraActions: [
        { pattern: { role: "ping", cmd: "echo" }, handler: (m) => ({ ok: true, seq: m["seq"] ?? 0 }) },
        { pattern: { role: "report", cmd: "run" }, handler: () => ({ ok: true, report: "summary" }) },
        { pattern: { role: "admin", cmd: "purge" }, handler: () => ({ ok: true, purged: true }) },
      ],
      onSeedingChange: (v) => {
        seeding = v;
      },
    });
    detectedEngine = rt.engine;
    return rt;
  };

  // =========================================================================
  // S1: Non-Entity Seneca Message Flow Rates (`inward` hook & concurrency)
  // =========================================================================
  progress("S1/8: Seneca message flow rates (inward passthrough, allow, deny, concurrency)...");
  const messageFlow: MessageFlowPoint[] = [];
  {
    const baseRt = await makeRuntime({ mode: "baseline", delayProfile: "none" });
    const plainRt = await makeRuntime({ mode: "plain", delayProfile: "none" });
    const fastCache = new KeptAccessCache<AccessDomainConfig>();
    const fastRt = await makeRuntime({
      mode: "fast",
      delayProfile: "none",
      keptCache: fastCache,
      readStamps: () => ({ reach: 1, records: 1, bounds: 1 }),
    });

    try {
      // Parity check for inward allow & deny
      const plainAllow = await plainRt.actMessage({ role: "report", cmd: "run" }, { user: "alice", org: "acme" });
      const fastAllow = await fastRt.actMessage({ role: "report", cmd: "run" }, { user: "alice", org: "acme" });
      assert.deepStrictEqual(fastAllow, plainAllow);

      let plainDenied = false;
      let fastDenied = false;
      try {
        await plainRt.actMessage({ role: "admin", cmd: "purge" }, { user: "alice", org: "acme" });
      } catch (err) {
        plainDenied = err instanceof AccessDeniedError || String(err).includes("access");
      }
      try {
        await fastRt.actMessage({ role: "admin", cmd: "purge" }, { user: "alice", org: "acme" });
      } catch (err) {
        fastDenied = err instanceof AccessDeniedError || String(err).includes("access");
      }
      assert.equal(plainDenied, true);
      assert.equal(fastDenied, true);
      recordCheck(
        "s1-parity",
        "S1",
        "Inward message allow/deny parity",
        "pass",
        "allow=ok, deny=AccessDeniedError",
        "100% parity",
        "fastPath: true and fastPath: false agree on guarded allow and deny decisions.",
      );

      const flowCases: {
        readonly caseId: string;
        readonly label: string;
        readonly concurrency: number;
        readonly ops: number;
        readonly fn: (rt: PerfSenecaRuntime, mode: ModeName, idx: number) => Promise<void>;
      }[] = [
        {
          caseId: "passthrough-c1",
          label: "Unguarded Passthrough (c=1)",
          concurrency: 1,
          ops: sizing.msgOps,
          fn: async (rt, _m, idx) => {
            await rt.actMessage({ role: "ping", cmd: "echo", seq: idx }, { user: "alice", org: "acme" });
          },
        },
        {
          caseId: "allowed-c1",
          label: "Guarded Allow (c=1)",
          concurrency: 1,
          ops: sizing.msgOps,
          fn: async (rt) => {
            await rt.actMessage({ role: "report", cmd: "run" }, { user: "alice", org: "acme" });
          },
        },
        {
          caseId: "denied-c1",
          label: "Guarded Deny (c=1)",
          concurrency: 1,
          ops: sizing.msgOps,
          fn: async (rt, mode) => {
            if (mode === "baseline") {
              await rt.actMessage({ role: "admin", cmd: "purge" }, { user: "alice", org: "acme" });
              return;
            }
            try {
              await rt.actMessage({ role: "admin", cmd: "purge" }, { user: "alice", org: "acme" });
            } catch {
              // expected denial
            }
          },
        },
        {
          caseId: "allowed-c8",
          label: "Guarded Allow Burst (c=8)",
          concurrency: 8,
          ops: sizing.msgBurstOps,
          fn: async (rt) => {
            await rt.actMessage({ role: "report", cmd: "run" }, { user: "alice", org: "acme" });
          },
        },
        {
          caseId: "allowed-c32",
          label: "Guarded Allow Burst (c=32)",
          concurrency: 32,
          ops: sizing.msgBurstOps,
          fn: async (rt) => {
            await rt.actMessage({ role: "report", cmd: "run" }, { user: "alice", org: "acme" });
          },
        },
      ];

      for (const c of flowCases) {
        const baseline =
          c.concurrency === 1
            ? await measureSequentialOps(c.ops, 15, (i) => c.fn(baseRt, "baseline", i))
            : await measureConcurrentOps(c.ops, c.concurrency, 15, (i) => c.fn(baseRt, "baseline", i));
        const plain =
          c.concurrency === 1
            ? await measureSequentialOps(c.ops, 15, (i) => c.fn(plainRt, "plain", i))
            : await measureConcurrentOps(c.ops, c.concurrency, 15, (i) => c.fn(plainRt, "plain", i));
        const fast =
          c.concurrency === 1
            ? await measureSequentialOps(c.ops, 15, (i) => c.fn(fastRt, "fast", i))
            : await measureConcurrentOps(c.ops, c.concurrency, 15, (i) => c.fn(fastRt, "fast", i));
        messageFlow.push({ caseId: c.caseId, label: c.label, concurrency: c.concurrency, baseline, plain, fast });
      }

      const allowC1 = messageFlow.find((m) => m.caseId === "allowed-c1")!;
      const msgSpeedup = allowC1.fast.opsPerSec / Math.max(allowC1.plain.opsPerSec, 1);
      recordCheck(
        "s1-msg-throughput",
        "S1",
        "Guarded message fast-path throughput gain",
        msgSpeedup >= 1.1 ? "pass" : "warn",
        `${Math.round(allowC1.fast.opsPerSec)} msg/s (${msgSpeedup.toFixed(2)}x vs plain)`,
        ">= 1.1x vs plain",
        `Plain: ${Math.round(allowC1.plain.opsPerSec)} msg/s, Fast: ${Math.round(allowC1.fast.opsPerSec)} msg/s, Baseline: ${Math.round(allowC1.baseline.opsPerSec)} msg/s.`,
      );
    } finally {
      await Promise.all([baseRt.close(), plainRt.close(), fastRt.close()]);
    }
  }

  // =========================================================================
  // S2: Single-Entity `load$` Operations (Allowed, Refused null, Closed Kind)
  // =========================================================================
  progress("S2/8: Single-entity load$ (allowed, cross-tenant null, secret, closed kind)...");
  const loadBehavior: LoadBehaviorPoint[] = [];
  {
    const loadDelay: DelayProfileName = options.delayFilter === "all" ? "lan-sql" : options.delayFilter;
    const baseRt = await makeRuntime({ mode: "baseline", delayProfile: loadDelay });
    const plainRt = await makeRuntime({ mode: "plain", delayProfile: loadDelay });
    const fastRt = await makeRuntime({ mode: "fast", delayProfile: loadDelay });

    try {
      const baseIds = await seedMultiTenantTasks(baseRt, 200);
      const plainIds = await seedMultiTenantTasks(plainRt, 200);
      const fastIds = await seedMultiTenantTasks(fastRt, 200);

      // Verify exact parity including refused load -> null contract
      const pAllowed = await plainRt.loadEntity("task", plainIds.allowedTaskId, { user: "alice", org: "acme" });
      const fAllowed = await fastRt.loadEntity("task", fastIds.allowedTaskId, { user: "alice", org: "acme" });
      assert.equal(pAllowed?.["id"], plainIds.allowedTaskId);
      assert.equal(fAllowed?.["id"], fastIds.allowedTaskId);

      const pRefused = await plainRt.loadEntity("task", plainIds.otherTenantTaskId, { user: "alice", org: "acme" });
      const fRefused = await fastRt.loadEntity("task", fastIds.otherTenantTaskId, { user: "alice", org: "acme" });
      assert.equal(pRefused, null);
      assert.equal(fRefused, null);

      const pSecret = await plainRt.loadEntity("task", plainIds.secretTaskId, { user: "alice", org: "acme" });
      const fSecret = await fastRt.loadEntity("task", fastIds.secretTaskId, { user: "alice", org: "acme" });
      assert.equal(pSecret, null);
      assert.equal(fSecret, null);

      const pNoteOwn = await plainRt.loadEntity("note", plainIds.aliceNoteId, { user: "alice", org: "acme" });
      const fNoteOwn = await fastRt.loadEntity("note", fastIds.aliceNoteId, { user: "alice", org: "acme" });
      assert.equal(pNoteOwn?.["id"], plainIds.aliceNoteId);
      assert.equal(fNoteOwn?.["id"], fastIds.aliceNoteId);

      const pNoteBob = await plainRt.loadEntity("note", plainIds.bobNoteId, { user: "alice", org: "acme" });
      const fNoteBob = await fastRt.loadEntity("note", fastIds.bobNoteId, { user: "alice", org: "acme" });
      assert.equal(pNoteBob, null);
      assert.equal(fNoteBob, null);

      recordCheck(
        "s2-load-parity",
        "S2",
        "load$ parity & refused-returns-null contract",
        "pass",
        "allowed=hit, cross-tenant/secret/closed-other=null",
        "100% parity + null masking",
        "All 5 single-entity load$ cases match between plain and fast paths with null masking on refusal.",
      );

      const loadCases: {
        readonly caseId: string;
        readonly label: string;
        readonly entity: "task" | "note";
        readonly idOf: (ids: SeededIds) => string;
      }[] = [
        { caseId: "load-allowed", label: "load$ Allowed Task", entity: "task", idOf: (i) => i.allowedTaskId },
        { caseId: "load-cross-tenant", label: "load$ Cross-Tenant (null)", entity: "task", idOf: (i) => i.otherTenantTaskId },
        { caseId: "load-secret-excluded", label: "load$ Secret Excluded (null)", entity: "task", idOf: (i) => i.secretTaskId },
        { caseId: "load-closed-own", label: "load$ Closed Kind (own)", entity: "note", idOf: (i) => i.aliceNoteId },
        { caseId: "load-closed-other", label: "load$ Closed Kind (other -> null)", entity: "note", idOf: (i) => i.bobNoteId },
      ];

      for (const lc of loadCases) {
        const baseLat = await measureSequentialOps(
          sizing.loadIters,
          2,
          async () => {
            await baseRt.loadEntity(lc.entity, lc.idOf(baseIds), { user: "alice", org: "acme" });
          },
          () => baseRt.delay.resetTelemetry(),
        );
        const baseStore = baseRt.delay.snapshotTelemetry();

        const plainLat = await measureSequentialOps(
          sizing.loadIters,
          2,
          async () => {
            await plainRt.loadEntity(lc.entity, lc.idOf(plainIds), { user: "alice", org: "acme" });
          },
          () => plainRt.delay.resetTelemetry(),
        );
        const plainStore = plainRt.delay.snapshotTelemetry();

        const fastLat = await measureSequentialOps(
          sizing.loadIters,
          2,
          async () => {
            await fastRt.loadEntity(lc.entity, lc.idOf(fastIds), { user: "alice", org: "acme" });
          },
          () => fastRt.delay.resetTelemetry(),
        );
        const fastStore = fastRt.delay.snapshotTelemetry();

        loadBehavior.push({
          caseId: lc.caseId,
          label: lc.label,
          delayProfile: loadDelay,
          baseline: { mode: "baseline", label: "Baseline", latency: baseLat, store: baseStore },
          plain: { mode: "plain", label: "Plain", latency: plainLat, store: plainStore },
          fast: { mode: "fast", label: "Fast", latency: fastLat, store: fastStore },
        });
      }
    } finally {
      await Promise.all([baseRt.close(), plainRt.close(), fastRt.close()]);
    }
  }

  // =========================================================================
  // S3: Multi-Tenant `list$` Scaling Curve (100 -> 500 -> 2,000 -> 5,000)
  // =========================================================================
  progress("S3/8: Multi-tenant list$ scaling curve across dataset sizes...");
  const scalingCurve: ScalingPoint[] = [];
  {
    const scaleDelay: DelayProfileName = options.delayFilter === "all" ? "lan-sql" : options.delayFilter;
    for (const size of sizing.scalingSizes) {
      const baseRt = await makeRuntime({ mode: "baseline", delayProfile: scaleDelay });
      const plainRt = await makeRuntime({ mode: "plain", delayProfile: scaleDelay, storeProfile: "memStore" });
      const fastRt = await makeRuntime({ mode: "fast", delayProfile: scaleDelay, storeProfile: "memStore" });

      try {
        await seedMultiTenantTasks(baseRt, size);
        await seedMultiTenantTasks(plainRt, size);
        await seedMultiTenantTasks(fastRt, size);

        // Strict parity check at every dataset size
        const plainList = await plainRt.listEntities("task", { sort$: { id: 1 } }, { user: "alice", org: "acme" });
        const fastList = await fastRt.listEntities("task", { sort$: { id: 1 } }, { user: "alice", org: "acme" });
        assert.deepStrictEqual(
          fastList.map((r) => r["id"]),
          plainList.map((r) => r["id"]),
          `S3 scaling parity mismatch at N=${size}`,
        );

        const baseLat = await measureSequentialOps(
          sizing.scalingIters,
          1,
          async () => {
            await baseRt.listEntities("task", { org_id: "acme" }, { user: "alice", org: "acme" });
          },
          () => baseRt.delay.resetTelemetry(),
        );
        const baseStore = baseRt.delay.snapshotTelemetry();

        const plainLat = await measureSequentialOps(
          sizing.scalingIters,
          1,
          async () => {
            await plainRt.listEntities("task", { sort$: { id: 1 } }, { user: "alice", org: "acme" });
          },
          () => plainRt.delay.resetTelemetry(),
        );
        const plainStore = plainRt.delay.snapshotTelemetry();

        const fastLat = await measureSequentialOps(
          sizing.scalingIters,
          1,
          async () => {
            await fastRt.listEntities("task", { sort$: { id: 1 } }, { user: "alice", org: "acme" });
          },
          () => fastRt.delay.resetTelemetry(),
        );
        const fastStore = fastRt.delay.snapshotTelemetry();

        scalingCurve.push({
          datasetSize: size,
          baseline: { mode: "baseline", label: "Baseline (org_id filter)", latency: baseLat, store: baseStore },
          plain: { mode: "plain", label: "Plain (fastPath: false)", latency: plainLat, store: plainStore },
          fast: { mode: "fast", label: "Fast (fastPath: true)", latency: fastLat, store: fastStore },
        });
      } finally {
        await Promise.all([baseRt.close(), plainRt.close(), fastRt.close()]);
      }
    }

    const largest = scalingCurve[scalingCurve.length - 1]!;
    const scanRatio = largest.plain.store.rowsScanned / Math.max(largest.fast.store.rowsScanned, 1);
    const speedRatio = largest.plain.latency.p50Ms / Math.max(largest.fast.latency.p50Ms, 0.001);
    recordCheck(
      "s3-scaling-parity",
      "S3",
      `list$ parity across all dataset sizes (${sizing.scalingSizes.join(", ")})`,
      "pass",
      `${scalingCurve.length}/${scalingCurve.length} sizes matched`,
      "100% parity",
      "Sorted entity IDs returned by fastPath: true match fastPath: false at every dataset size.",
    );
    recordCheck(
      "s3-scan-reduction",
      "S3",
      `Multi-tenant list$ row-scan reduction at N=${largest.datasetSize}`,
      scanRatio >= 5 ? "pass" : "fail",
      `${scanRatio.toFixed(1)}x fewer rows (${largest.plain.store.rowsScanned} -> ${largest.fast.store.rowsScanned})`,
      ">= 5.0x fewer rows",
      `Latency speedup at N=${largest.datasetSize}: ${speedRatio.toFixed(2)}x (plain p50=${largest.plain.latency.p50Ms.toFixed(2)}ms vs fast p50=${largest.fast.latency.p50Ms.toFixed(2)}ms).`,
    );
  }

  // =========================================================================
  // S4: Simulated Store Delay Profile Sensitivity Sweep
  // =========================================================================
  progress("S4/8: Store delay profile sweep (none, lan-sql, cloud-nosql, high-latency)...");
  const delaySweep: DelaySweepPoint[] = [];
  const delayProfilesToRun: DelayProfileName[] =
    options.delayFilter === "all"
      ? ["none", "lan-sql", "cloud-nosql", "high-latency"]
      : [options.delayFilter];
  {
    const baseRt = await makeRuntime({ mode: "baseline", delayProfile: "none" });
    const plainRt = await makeRuntime({ mode: "plain", delayProfile: "none", storeProfile: "memStore" });
    const fastRt = await makeRuntime({ mode: "fast", delayProfile: "none", storeProfile: "memStore" });

    try {
      const baseIds = await seedMultiTenantTasks(baseRt, sizing.delaySweepSize);
      const plainIds = await seedMultiTenantTasks(plainRt, sizing.delaySweepSize);
      const fastIds = await seedMultiTenantTasks(fastRt, sizing.delaySweepSize);

      for (const dp of delayProfilesToRun) {
        baseRt.delay.setProfile(dp);
        plainRt.delay.setProfile(dp);
        fastRt.delay.setProfile(dp);

        const runOp = async (
          op: DelaySweepPoint["operation"],
          fn: (rt: PerfSenecaRuntime, ids: SeededIds, idx: number) => Promise<void>,
        ) => {
          const bLat = await measureSequentialOps(
            sizing.delaySweepIters,
            1,
            (i) => fn(baseRt, baseIds, i),
            () => baseRt.delay.resetTelemetry(),
          );
          const bStore = baseRt.delay.snapshotTelemetry();

          const pLat = await measureSequentialOps(
            sizing.delaySweepIters,
            1,
            (i) => fn(plainRt, plainIds, i),
            () => plainRt.delay.resetTelemetry(),
          );
          const pStore = plainRt.delay.snapshotTelemetry();

          const fLat = await measureSequentialOps(
            sizing.delaySweepIters,
            1,
            (i) => fn(fastRt, fastIds, i),
            () => fastRt.delay.resetTelemetry(),
          );
          const fStore = fastRt.delay.snapshotTelemetry();

          delaySweep.push({
            delayProfile: dp,
            operation: op,
            baseline: { mode: "baseline", label: "Baseline", latency: bLat, store: bStore },
            plain: { mode: "plain", label: "Plain", latency: pLat, store: pStore },
            fast: { mode: "fast", label: "Fast", latency: fLat, store: fStore },
          });
        };

        await runOp("load", async (rt, ids) => {
          await rt.loadEntity("task", ids.allowedTaskId, { user: "alice", org: "acme" });
        });
        await runOp("list", async (rt) => {
          await rt.listEntities("task", { sort$: { id: 1 } }, { user: "alice", org: "acme" });
        });
        const createdIds = new WeakMap<PerfSenecaRuntime, string[]>();
        await runOp("save_create", async (rt, _ids, i) => {
          const created = await rt.saveEntity(
            "task",
            { org_id: "acme", project_id: "p1", classification: "public", title: `SweepCreate-${dp}-${i}` },
            { user: "alice", org: "acme", project: "p1" },
          );
          let list = createdIds.get(rt);
          if (!list) {
            list = [];
            createdIds.set(rt, list);
          }
          list.push(String(created["id"]));
        });
        for (const rt of [baseRt, plainRt, fastRt]) {
          rt.delay.setEnabled(false);
          for (const id of createdIds.get(rt) ?? []) {
            await rt.removeEntity("task", id, { seeding: true });
          }
          rt.delay.setEnabled(true);
        }

        await runOp("save_update", async (rt, ids, i) => {
          await rt.saveEntity(
            "task",
            {
              id: ids.allowedTaskId,
              org_id: "acme",
              project_id: "p1",
              classification: "public",
              title: `SweepUpd-${dp}-${i}`,
            },
            { user: "alice", org: "acme", project: "p1" },
          );
        });

        const totalRem = sizing.delaySweepIters + 1;
        const preSeedRemove = async (rt: PerfSenecaRuntime): Promise<string[]> => {
          const out: string[] = [];
          for (let i = 0; i < totalRem; i++) {
            const tmp = await rt.seedEntity("task", {
              org_id: "acme",
              project_id: "p1",
              classification: "public",
              title: `SweepRem-${dp}-${i}`,
              _sa_org_project: "acme#p1",
              _sa_not_secret: true,
            });
            out.push(String(tmp["id"]));
          }
          return out;
        };
        const remQueues = new Map<PerfSenecaRuntime, string[]>([
          [baseRt, await preSeedRemove(baseRt)],
          [plainRt, await preSeedRemove(plainRt)],
          [fastRt, await preSeedRemove(fastRt)],
        ]);
        await runOp("remove", async (rt) => {
          const nextId = remQueues.get(rt)?.shift();
          if (nextId !== undefined) {
            await rt.removeEntity("task", nextId, { user: "alice", org: "acme", project: "p1" });
          }
        });
      }
    } finally {
      await Promise.all([baseRt.close(), plainRt.close(), fastRt.close()]);
    }
  }

  // =========================================================================
  // S5: Special Fields (`_sa_org_project`, `_sa_not_secret`) + K-Way Paged GSI
  // =========================================================================
  progress("S5/8: Special fields + K-way paged GSI (skip$/limit$)...");
  let kwayComparison: KWayComparison;
  {
    const kwayDelay: DelayProfileName = options.delayFilter === "all" ? "cloud-nosql" : options.delayFilter;
    const plainRt = await makeRuntime({ mode: "plain", delayProfile: kwayDelay, storeProfile: "dynamoStore" });
    const pushdownOnlyRt = await makeRuntime({
      mode: "fast",
      delayProfile: kwayDelay,
      storeProfile: "memStore",
      withSpecialFields: false,
      switches: { specialFields: false, kwayPagedPlan: false },
    });
    const kwayRt = await makeRuntime({ mode: "fast", delayProfile: kwayDelay, storeProfile: "dynamoStore" });

    try {
      await seedMultiTenantTasks(plainRt, sizing.kwayDatasetSize);
      await seedMultiTenantTasks(pushdownOnlyRt, sizing.kwayDatasetSize);
      await seedMultiTenantTasks(kwayRt, sizing.kwayDatasetSize);

      const pagedQ = { sort$: { id: 1 }, skip$: 4, limit$: 10 };
      const plainPage = await plainRt.listEntities("task", pagedQ, { user: "alice", org: "acme" });
      const pushPage = await pushdownOnlyRt.listEntities("task", pagedQ, { user: "alice", org: "acme" });
      const kwayPage = await kwayRt.listEntities("task", pagedQ, { user: "alice", org: "acme" });

      assert.deepStrictEqual(
        pushPage.map((r) => r["id"]),
        plainPage.map((r) => r["id"]),
        "S5 pushdown-only vs plain parity mismatch",
      );
      assert.deepStrictEqual(
        kwayPage.map((r) => r["id"]),
        plainPage.map((r) => r["id"]),
        "S5 K-way GSI vs plain parity mismatch",
      );
      assert.equal(kwayPage.length, 10);

      const plainLat = await measureSequentialOps(
        sizing.kwayIters,
        1,
        async () => {
          await plainRt.listEntities("task", pagedQ, { user: "alice", org: "acme" });
        },
        () => plainRt.delay.resetTelemetry(),
      );
      const plainStore = plainRt.delay.snapshotTelemetry();

      const pushLat = await measureSequentialOps(
        sizing.kwayIters,
        1,
        async () => {
          await pushdownOnlyRt.listEntities("task", pagedQ, { user: "alice", org: "acme" });
        },
        () => pushdownOnlyRt.delay.resetTelemetry(),
      );
      const pushStore = pushdownOnlyRt.delay.snapshotTelemetry();

      const kwayLat = await measureSequentialOps(
        sizing.kwayIters,
        1,
        async () => {
          await kwayRt.listEntities("task", pagedQ, { user: "alice", org: "acme" });
        },
        () => kwayRt.delay.resetTelemetry(),
      );
      const kwayStore = kwayRt.delay.snapshotTelemetry();

      kwayComparison = {
        datasetSize: sizing.kwayDatasetSize,
        delayProfile: kwayDelay,
        skip: 4,
        limit: 10,
        plain: { mode: "plain", label: "Plain Full Scan", latency: plainLat, store: plainStore },
        boundsPushdownOnly: {
          mode: "fast",
          label: "Bounds Pushdown Only",
          latency: pushLat,
          store: pushStore,
        },
        fastKWayGsi: {
          mode: "fast",
          label: "Special Fields + K-Way GSI",
          latency: kwayLat,
          store: kwayStore,
        },
      };

      const scanGain = plainStore.rowsScanned / Math.max(kwayStore.rowsScanned, 1);
      const latGain = plainLat.p50Ms / Math.max(kwayLat.p50Ms, 0.001);
      recordCheck(
        "s5-kway-parity",
        "S5",
        "K-way paged GSI (skip=4, limit=10) parity",
        "pass",
        `${kwayPage.length} items exact match`,
        "100% parity",
        "Plain scan, bounds-pushdown-only, and special-fields K-way GSI return identical ordered pages.",
      );
      recordCheck(
        "s5-kway-scan",
        "S5",
        "Special-fields K-way GSI row-scan reduction",
        scanGain >= 15 ? "pass" : "fail",
        `${scanGain.toFixed(1)}x fewer rows (${plainStore.rowsScanned} -> ${kwayStore.rowsScanned}), ${latGain.toFixed(2)}x faster`,
        ">= 15.0x fewer rows",
        `Queries only Alice's 2 partitions (_sa_org_project="acme#p1","acme#p2", _sa_not_secret=true) instead of scanning all ${sizing.kwayDatasetSize} rows.`,
      );
    } finally {
      await Promise.all([plainRt.close(), pushdownOnlyRt.close(), kwayRt.close()]);
    }
  }

  // =========================================================================
  // S6: Write Path (`save$` Create + Spoof Overwrite, Update, Frozen Deny, `remove$`)
  // =========================================================================
  progress("S6/8: Write path (save$ create/update/spoof-overwrite, frozen deny, remove$)...");
  const writePath: WritePathPoint[] = [];
  {
    const writeDelay: DelayProfileName = options.delayFilter === "all" ? "lan-sql" : options.delayFilter;
    const baseRt = await makeRuntime({ mode: "baseline", delayProfile: writeDelay });
    const plainRt = await makeRuntime({ mode: "plain", delayProfile: writeDelay });
    const fastRt = await makeRuntime({ mode: "fast", delayProfile: writeDelay });

    try {
      const baseIds = await seedMultiTenantTasks(baseRt, 120);
      const plainIds = await seedMultiTenantTasks(plainRt, 120);
      const fastIds = await seedMultiTenantTasks(fastRt, 120);

      // Verify save-side special-field stamping & client-spoof overwrite (`Helper.write_ignores_client`)
      const spoofSavedFast = await fastRt.saveEntity(
        "task",
        {
          org_id: "acme",
          project_id: "p1",
          classification: "public",
          title: "Spoof check",
          _sa_org_project: "initech#spoofed",
          _sa_not_secret: false,
        },
        { user: "alice", org: "acme", project: "p1" },
      );
      assert.equal(spoofSavedFast["_sa_org_project"], "acme#p1");
      assert.equal(spoofSavedFast["_sa_not_secret"], true);

      // Verify frozen project place bound blocks update on both plain and fast
      let plainFrozenDenied = false;
      let fastFrozenDenied = false;
      try {
        await plainRt.saveEntity(
          "task",
          { id: plainIds.frozenTaskId, org_id: "acme", project_id: "frozen", classification: "public", title: "Nope" },
          { user: "alice", org: "acme", project: "frozen" },
        );
      } catch {
        plainFrozenDenied = true;
      }
      try {
        await fastRt.saveEntity(
          "task",
          { id: fastIds.frozenTaskId, org_id: "acme", project_id: "frozen", classification: "public", title: "Nope" },
          { user: "alice", org: "acme", project: "frozen" },
        );
      } catch {
        fastFrozenDenied = true;
      }
      assert.equal(plainFrozenDenied, true);
      assert.equal(fastFrozenDenied, true);

      recordCheck(
        "s6-write-parity",
        "S6",
        "Write-path special-field spoof overwrite & frozen bound parity",
        "pass",
        "_sa_org_project=acme#p1, frozen=denied",
        "Client spoof overwritten + frozen denied",
        "Confirmed Helper.write_ignores_client and place-bound refusal match on plain and fast paths.",
      );

      // 6.1 Create with special-field stamping
      const createBase = await measureSequentialOps(
        sizing.writeIters,
        1,
        async (i) => {
          await baseRt.saveEntity(
            "task",
            { org_id: "acme", project_id: "p1", classification: "public", title: `CreateB-${i}` },
            { user: "alice", org: "acme", project: "p1" },
          );
        },
        () => baseRt.delay.resetTelemetry(),
      );
      const createBaseStore = baseRt.delay.snapshotTelemetry();

      const createPlain = await measureSequentialOps(
        sizing.writeIters,
        1,
        async (i) => {
          await plainRt.saveEntity(
            "task",
            { org_id: "acme", project_id: "p1", classification: "public", title: `CreateP-${i}` },
            { user: "alice", org: "acme", project: "p1" },
          );
        },
        () => plainRt.delay.resetTelemetry(),
      );
      const createPlainStore = plainRt.delay.snapshotTelemetry();

      const createFast = await measureSequentialOps(
        sizing.writeIters,
        1,
        async (i) => {
          await fastRt.saveEntity(
            "task",
            { org_id: "acme", project_id: "p1", classification: "public", title: `CreateF-${i}`, _sa_org_project: "spoof" },
            { user: "alice", org: "acme", project: "p1" },
          );
        },
        () => fastRt.delay.resetTelemetry(),
      );
      const createFastStore = fastRt.delay.snapshotTelemetry();

      writePath.push({
        opId: "save-create",
        label: "save$ Create (+ _sa_* stamp)",
        baseline: { mode: "baseline", label: "Baseline", latency: createBase, store: createBaseStore },
        plain: { mode: "plain", label: "Plain", latency: createPlain, store: createPlainStore },
        fast: { mode: "fast", label: "Fast", latency: createFast, store: createFastStore },
      });

      // 6.2 Update existing task (prefetch stored check + written check)
      const updBase = await measureSequentialOps(
        sizing.writeIters,
        1,
        async (i) => {
          await baseRt.saveEntity(
            "task",
            { id: baseIds.allowedTaskId, org_id: "acme", project_id: "p1", classification: "public", title: `UpdB-${i}` },
            { user: "alice", org: "acme", project: "p1" },
          );
        },
        () => baseRt.delay.resetTelemetry(),
      );
      const updBaseStore = baseRt.delay.snapshotTelemetry();

      const updPlain = await measureSequentialOps(
        sizing.writeIters,
        1,
        async (i) => {
          await plainRt.saveEntity(
            "task",
            { id: plainIds.allowedTaskId, org_id: "acme", project_id: "p1", classification: "public", title: `UpdP-${i}` },
            { user: "alice", org: "acme", project: "p1" },
          );
        },
        () => plainRt.delay.resetTelemetry(),
      );
      const updPlainStore = plainRt.delay.snapshotTelemetry();

      const updFast = await measureSequentialOps(
        sizing.writeIters,
        1,
        async (i) => {
          await fastRt.saveEntity(
            "task",
            { id: fastIds.allowedTaskId, org_id: "acme", project_id: "p1", classification: "public", title: `UpdF-${i}` },
            { user: "alice", org: "acme", project: "p1" },
          );
        },
        () => fastRt.delay.resetTelemetry(),
      );
      const updFastStore = fastRt.delay.snapshotTelemetry();

      writePath.push({
        opId: "save-update",
        label: "save$ Update (stored + new check)",
        baseline: { mode: "baseline", label: "Baseline", latency: updBase, store: updBaseStore },
        plain: { mode: "plain", label: "Plain", latency: updPlain, store: updPlainStore },
        fast: { mode: "fast", label: "Fast", latency: updFast, store: updFastStore },
      });

      // 6.3 Denied update on frozen project (place bound)
      const denyPlain = await measureSequentialOps(
        sizing.writeIters,
        1,
        async () => {
          try {
            await plainRt.saveEntity(
              "task",
              { id: plainIds.frozenTaskId, org_id: "acme", project_id: "frozen", classification: "public", title: "X" },
              { user: "alice", org: "acme", project: "frozen" },
            );
          } catch {
            // expected
          }
        },
        () => plainRt.delay.resetTelemetry(),
      );
      const denyPlainStore = plainRt.delay.snapshotTelemetry();

      const denyFast = await measureSequentialOps(
        sizing.writeIters,
        1,
        async () => {
          try {
            await fastRt.saveEntity(
              "task",
              { id: fastIds.frozenTaskId, org_id: "acme", project_id: "frozen", classification: "public", title: "X" },
              { user: "alice", org: "acme", project: "frozen" },
            );
          } catch {
            // expected
          }
        },
        () => fastRt.delay.resetTelemetry(),
      );
      const denyFastStore = fastRt.delay.snapshotTelemetry();

      writePath.push({
        opId: "save-frozen-deny",
        label: "save$ Denied (Frozen Bound)",
        plain: { mode: "plain", label: "Plain", latency: denyPlain, store: denyPlainStore },
        fast: { mode: "fast", label: "Fast", latency: denyFast, store: denyFastStore },
      });

      // 6.4 remove$ (pre-seed targets before measurement so timing & telemetry are pure)
      const preSeedS6Rem = async (rt: PerfSenecaRuntime): Promise<string[]> => {
        const ids: string[] = [];
        for (let i = 0; i < sizing.writeIters + 1; i++) {
          const tmp = await rt.seedEntity("task", {
            org_id: "acme",
            project_id: "p1",
            classification: "public",
            title: `RemTmp-${i}`,
            _sa_org_project: "acme#p1",
            _sa_not_secret: true,
          });
          ids.push(String(tmp["id"]));
        }
        return ids;
      };
      const baseRemIds = await preSeedS6Rem(baseRt);
      const plainRemIds = await preSeedS6Rem(plainRt);
      const fastRemIds = await preSeedS6Rem(fastRt);

      const remBase = await measureSequentialOps(
        sizing.writeIters,
        1,
        async () => {
          const id = baseRemIds.shift()!;
          await baseRt.removeEntity("task", id, { user: "alice", org: "acme", project: "p1" });
        },
        () => baseRt.delay.resetTelemetry(),
      );
      const remBaseStore = baseRt.delay.snapshotTelemetry();
      const remPlain = await measureSequentialOps(
        sizing.writeIters,
        1,
        async () => {
          const id = plainRemIds.shift()!;
          await plainRt.removeEntity("task", id, { user: "alice", org: "acme", project: "p1" });
        },
        () => plainRt.delay.resetTelemetry(),
      );
      const remPlainStore = plainRt.delay.snapshotTelemetry();
      const remFast = await measureSequentialOps(
        sizing.writeIters,
        1,
        async () => {
          const id = fastRemIds.shift()!;
          await fastRt.removeEntity("task", id, { user: "alice", org: "acme", project: "p1" });
        },
        () => fastRt.delay.resetTelemetry(),
      );
      const remFastStore = fastRt.delay.snapshotTelemetry();

      writePath.push({
        opId: "remove",
        label: "remove$ Authorized",
        baseline: { mode: "baseline", label: "Baseline", latency: remBase, store: remBaseStore },
        plain: { mode: "plain", label: "Plain", latency: remPlain, store: remPlainStore },
        fast: { mode: "fast", label: "Fast", latency: remFast, store: remFastStore },
      });
    } finally {
      await Promise.all([baseRt.close(), plainRt.close(), fastRt.close()]);
    }
  }

  // =========================================================================
  // S7: Warm-Process Gateway Caching (`KeptAccessCache` / `keptReachStamps`)
  // =========================================================================
  progress("S7/8: Warm gateway caching (KeptAccessCache) across 0% / 5% / 20% churn...");
  const cacheChurn: CacheChurnPoint[] = [];
  {
    const churnRates = [
      { churnPct: 0, label: "0% Churn (Steady Warm)" },
      { churnPct: 5, label: "5% Stamp Churn" },
      { churnPct: 20, label: "20% Stamp Churn" },
    ];
    const churnInvalidationNotes: string[] = [];

    for (const cr of churnRates) {
      let plainBuilds = 0;
      let fastBuilds = 0;
      let plainP2Enabled = true;
      let fastP2Enabled = true;
      let plainSeeding = false;
      let fastSeeding = false;
      const reachCounter = new StampedCounter(1);
      const recordsCounter = new StampedCounter(1);
      const boundsCounter = new StampedCounter(1);
      const cache = new KeptAccessCache<AccessDomainConfig>();

      const plainRt = await createPerfSenecaRuntime({
        accessOptions: {
          fastPath: false,
          storeProfile: "dynamoStore",
          domain: () => {
            plainBuilds++;
            return buildPerfDomain(sizing.churnUsers, true, plainP2Enabled).domain;
          },
          resolveContext: makeResolveContext(() => plainSeeding),
        },
        delayProfile: "none",
        delaySeed: options.seed,
        ...(options.requireSeneca !== undefined ? { requireSeneca: options.requireSeneca } : {}),
        onSeedingChange: (v) => {
          plainSeeding = v;
        },
      });

      const fastRt = await createPerfSenecaRuntime({
        accessOptions: {
          fastPath: true,
          storeProfile: "dynamoStore",
          rankEntity: rankTask,
          keptCache: cache,
          readStamps: () => ({
            reach: reachCounter.current,
            records: recordsCounter.current,
            bounds: boundsCounter.current,
          }),
          domain: () => {
            fastBuilds++;
            return buildPerfDomain(sizing.churnUsers, true, fastP2Enabled).domain;
          },
          resolveContext: makeResolveContext(() => fastSeeding),
        },
        delayProfile: "none",
        delaySeed: options.seed,
        ...(options.requireSeneca !== undefined ? { requireSeneca: options.requireSeneca } : {}),
        onSeedingChange: (v) => {
          fastSeeding = v;
        },
      });

      try {
        await seedMultiTenantTasks(plainRt, 400);
        await seedMultiTenantTasks(fastRt, 400);

        const bumpEvery = cr.churnPct > 0 ? Math.max(1, Math.round(100 / cr.churnPct)) : 0;
        const expectedBumps =
          bumpEvery > 0 ? Math.floor((sizing.churnReqs - 1) / bumpEvery) : 0;

        const plainTrace: string[][] = [];
        plainBuilds = 0;
        const plainLat = await measureSequentialOps(
          sizing.churnReqs,
          0,
          async (i) => {
            if (bumpEvery > 0 && i > 0 && i % bumpEvery === 0) {
              plainP2Enabled = !plainP2Enabled;
            }
            const rows = await plainRt.listEntities(
              "task",
              { sort$: { id: 1 } },
              { user: "alice", org: "acme" },
            );
            plainTrace.push(rows.map((r) => String(r["id"])));
          },
          () => {
            plainBuilds = 0;
            plainP2Enabled = true;
            plainRt.delay.resetTelemetry();
          },
        );
        const plainStore = plainRt.delay.snapshotTelemetry();

        const fastTrace: string[][] = [];
        fastBuilds = 0;
        const fastLat = await measureSequentialOps(
          sizing.churnReqs,
          0,
          async (i) => {
            if (bumpEvery > 0 && i > 0 && i % bumpEvery === 0) {
              // Real membership change (`[ALICE, P2]` granted/revoked) paired with monotonic stamp bump
              reachCounter.applyWrite(() => {
                fastP2Enabled = !fastP2Enabled;
              });
            }
            const rows = await fastRt.listEntities(
              "task",
              { sort$: { id: 1 } },
              { user: "alice", org: "acme" },
            );
            fastTrace.push(rows.map((r) => String(r["id"])));
          },
          () => {
            fastBuilds = 0;
            fastP2Enabled = true;
            fastRt.delay.resetTelemetry();
          },
        );
        const fastStore = fastRt.delay.snapshotTelemetry();

        // Verify exact row-level authorization parity at EVERY request across all membership toggles
        assert.deepStrictEqual(
          fastTrace,
          plainTrace,
          `S7 authorization parity mismatch under ${cr.churnPct}% stamp churn`,
        );
        // Verify exact invalidation rebuild count (`1` initial warm build + `expectedBumps` rebuilds)
        const expectedBuilds = 1 + expectedBumps;
        assert.equal(
          fastBuilds,
          expectedBuilds,
          `S7 expected ${expectedBuilds} domain builds under ${cr.churnPct}% churn, got ${fastBuilds}`,
        );
        if (expectedBumps > 0) {
          const distinctSnapshots = new Set(fastTrace.map((ids) => ids.join(",")));
          assert.equal(
            distinctSnapshots.size,
            2,
            `S7 churn (${cr.churnPct}%) must observe both p2-granted and p2-revoked row sets`,
          );
          churnInvalidationNotes.push(
            `${cr.churnPct}%: ${fastBuilds}/${sizing.churnReqs} builds (expected ${expectedBuilds})`,
          );
        }

        const hitRate = Math.max(0, (sizing.churnReqs - fastBuilds) / sizing.churnReqs);

        cacheChurn.push({
          churnPct: cr.churnPct,
          label: cr.label,
          requests: sizing.churnReqs,
          plain: {
            mode: "plain",
            label: "Plain (rebuild each req)",
            latency: plainLat,
            store: plainStore,
            domainBuilds: plainBuilds,
            cacheHitRate: 0,
          },
          fast: {
            mode: "fast",
            label: "Fast (KeptAccessCache)",
            latency: fastLat,
            store: fastStore,
            domainBuilds: fastBuilds,
            cacheHitRate: hitRate,
          },
        });
      } finally {
        await Promise.all([plainRt.close(), fastRt.close()]);
      }
    }

    const steady = cacheChurn[0]!;
    const steadyHit = steady.fast.cacheHitRate ?? 0;
    recordCheck(
      "s7-cache-steady",
      "S7",
      "Warm KeptAccessCache reuse at 0% churn",
      steady.fast.domainBuilds === 1 && steadyHit >= 0.95 ? "pass" : "fail",
      `builds=${steady.fast.domainBuilds}/${steady.requests}, hitRate=${(steadyHit * 100).toFixed(1)}%`,
      "builds=1, hitRate >= 95%",
      `Plain rebuilt domain ${steady.plain.domainBuilds}x vs Fast ${steady.fast.domainBuilds}x across ${steady.requests} requests.`,
    );
    recordCheck(
      "s7-churn-parity",
      "S7",
      "Stamp-churn invalidation & live permission-change parity (5% / 20%)",
      "pass",
      churnInvalidationNotes.join("; "),
      "exact builds = 1 + bumps & 100% row parity",
      "Verified toggling [ALICE, P2] membership with StampedCounter immediately invalidates KeptAccessCache and matches plain results on every request.",
    );
  }

  // =========================================================================
  // S8: Per-Optimisation `switches.*` Ablation Study
  // =========================================================================
  progress("S8/8: Per-optimisation switches.* ablation mapped to Lean theorems...");
  const ablationDelay: DelayProfileName = options.delayFilter === "all" ? "lan-sql" : options.delayFilter;
  const runAblationPoint = async (params: {
    readonly switchName: string;
    readonly optimisationId: string;
    readonly leanModule: string;
    readonly theorem: string;
    readonly mode: "plain" | "fast";
    readonly switches?: Partial<FastPathSwitches>;
  }): Promise<{
    readonly point: SwitchAblationPoint;
    readonly sampleRows: readonly Record<string, unknown>[];
    readonly observedFields: readonly (readonly string[] | undefined)[];
  }> => {
    let builds = 0;
    let seeding = false;
    const cache = new KeptAccessCache<AccessDomainConfig>();
    // Omit opaque `rankEntity` so K-way merge uses `sort$: { id: 1 }` natively and preserves `fields$` projection.
    const rt = await createPerfSenecaRuntime({
      accessOptions: {
        fastPath: params.mode === "fast",
        ...(params.switches !== undefined ? { switches: params.switches } : {}),
        storeProfile: "dynamoStore",
        guardMessage: (m) => m["role"] === "report" || m["role"] === "admin",
        domain: () => {
          builds++;
          return buildPerfDomain(200, true).domain;
        },
        keptCache: cache,
        readStamps: () => ({ reach: 1, records: 1, bounds: 1 }),
        resolveContext: makeResolveContext(() => seeding),
      },
      delayProfile: ablationDelay,
      delaySeed: options.seed,
      ...(options.requireSeneca !== undefined ? { requireSeneca: options.requireSeneca } : {}),
      onSeedingChange: (v) => {
        seeding = v;
      },
    });
    try {
      await seedMultiTenantTasks(rt, sizing.ablationSize);
      const q = { fields$: ["title"], sort$: { id: 1 }, skip$: 2, limit$: 8 };
      const sample = await rt.listEntities("task", q, { user: "alice", org: "acme" });
      builds = 0;
      const lat = await measureSequentialOps(
        sizing.ablationIters,
        1,
        async () => {
          await rt.listEntities("task", q, { user: "alice", org: "acme" });
        },
        () => {
          builds = 0;
          rt.delay.resetTelemetry();
        },
      );
      const store = rt.delay.snapshotTelemetry();
      const observedFields = [...rt.delay.getObservedListFields()];
      return {
        point: {
          switchName: params.switchName,
          optimisationId: params.optimisationId,
          leanModule: params.leanModule,
          theorem: params.theorem,
          latency: lat,
          rowsScanned: store.rowsScanned,
          domainBuilds: builds,
          deltaMsVsAllFast: 0,
          deltaPctVsAllFast: 0,
        },
        sampleRows: sample,
        observedFields,
      };
    } finally {
      await rt.close();
    }
  };

  const allFastRes = await runAblationPoint({
    switchName: "allFast",
    optimisationId: "all_enabled",
    leanModule: "spec/SenecaAccess.lean",
    theorem: "all fast-path theorems active",
    mode: "fast",
  });
  const allPlainRes = await runAblationPoint({
    switchName: "allPlain",
    optimisationId: "plain_reference",
    leanModule: "spec/SenecaAccess.lean",
    theorem: "plain reference check (fastPath: false)",
    mode: "plain",
  });
  assert.deepStrictEqual(
    allFastRes.sampleRows,
    allPlainRes.sampleRows,
    "S8 allFast vs allPlain projected-row parity mismatch",
  );

  const switchSpecs: readonly {
    readonly switchKey: keyof FastPathSwitches;
    readonly manifestKey: OptimisationName;
  }[] = [
    { switchKey: "preparedRouter", manifestKey: "preparedRouter" },
    { switchKey: "keptReachStamps", manifestKey: "keptReachStamps" },
    { switchKey: "fieldProjection", manifestKey: "fieldProjection" },
    { switchKey: "conditionNormalize", manifestKey: "conditionNormalizeSqlNull" },
    { switchKey: "boundsPushdown", manifestKey: "queryBoundsPushdown" },
    { switchKey: "specialFields", manifestKey: "specialPurposeFields" },
    { switchKey: "kwayPagedPlan", manifestKey: "kwayPagedPlan" },
  ];

  const disabledPoints: SwitchAblationPoint[] = [];
  const baseMean = allFastRes.point.latency.meanMs;
  let projectionDiffConfirmed = false;

  for (const s of switchSpecs) {
    const spec = OPTIMISATION_MANIFEST[s.manifestKey];
    const firstTheorem = Object.values(spec.theorems)[0] ?? "";
    const res = await runAblationPoint({
      switchName: s.switchKey,
      optimisationId: spec.id,
      leanModule: spec.leanModule,
      theorem: firstTheorem,
      mode: "fast",
      switches: { [s.switchKey]: false },
    });
    assert.deepStrictEqual(
      res.sampleRows,
      allPlainRes.sampleRows,
      `S8 projected-row parity mismatch when switches.${s.switchKey}=false`,
    );
    if (s.switchKey === "fieldProjection") {
      const fastHadProjection = allFastRes.observedFields.some(
        (f) => Array.isArray(f) && f.includes("title"),
      );
      const disabledStrippedProjection = res.observedFields.every((f) => f === undefined);
      assert.equal(
        fastHadProjection,
        true,
        "Expected store to receive narrowed fields$ projection when switches.fieldProjection=true",
      );
      assert.equal(
        disabledStrippedProjection,
        true,
        "Expected store to receive unprojected list (fields$=undefined) when switches.fieldProjection=false",
      );
      projectionDiffConfirmed = fastHadProjection && disabledStrippedProjection;
    }
    const deltaMs = res.point.latency.meanMs - baseMean;
    const deltaPct = baseMean > 0 ? (deltaMs / baseMean) * 100 : 0;
    disabledPoints.push({
      ...res.point,
      deltaMsVsAllFast: deltaMs,
      deltaPctVsAllFast: deltaPct,
    });
  }

  const allPlainWithDelta: SwitchAblationPoint = {
    ...allPlainRes.point,
    deltaMsVsAllFast: allPlainRes.point.latency.meanMs - baseMean,
    deltaPctVsAllFast:
      baseMean > 0 ? ((allPlainRes.point.latency.meanMs - baseMean) / baseMean) * 100 : 0,
  };

  recordCheck(
    "s8-ablation-parity",
    "S8",
    "All 7 individual switches.* disable cleanly with 100% parity (incl. live fields$ projection)",
    projectionDiffConfirmed ? "pass" : "fail",
    "7/7 switches verified (store fields$ projection toggled)",
    "7/7 parity + store projection diff",
    "Disabling each optimisation independently matches full projected plain-check rows, and switches.fieldProjection visibly toggles store fields$ projection.",
  );

  // --- Aggregate Summary KPIs ---
  const passed = checks.filter((c) => c.status === "pass").length;
  const warned = checks.filter((c) => c.status === "warn").length;
  const failed = checks.filter((c) => c.status === "fail").length;
  const peakFastMsgPerSec = Math.max(
    ...messageFlow.filter((m) => m.caseId !== "passthrough-c1").map((m) => m.fast.opsPerSec),
    0,
  );
  const maxListSpeedup = Math.max(
    ...scalingCurve.map((s) => s.plain.latency.p50Ms / Math.max(s.fast.latency.p50Ms, 0.001)),
    kwayComparison.plain.latency.p50Ms / Math.max(kwayComparison.fastKWayGsi.latency.p50Ms, 0.001),
  );
  const maxScanReduction = Math.max(
    ...scalingCurve.map(
      (s) => s.plain.store.rowsScanned / Math.max(s.fast.store.rowsScanned, 1),
    ),
    kwayComparison.plain.store.rowsScanned /
      Math.max(kwayComparison.fastKWayGsi.store.rowsScanned, 1),
  );
  const steadyCacheHitRate = cacheChurn[0]?.fast.cacheHitRate ?? 0;

  const git = readGitInfo();
  return {
    meta: {
      generatedAt: new Date().toISOString(),
      profile: options.profile,
      seed: options.seed,
      engine: detectedEngine,
      nodeVersion: process.version,
      platform: `${os.platform()}-${os.arch()}`,
      cpuCount: os.cpus().length,
      gitSha: git.sha,
      gitBranch: git.branch,
      durationMs: performance.now() - suiteStart,
    },
    delayProfiles: delayProfilesToRun.map((d) => DELAY_PROFILES[d]),
    checks,
    summary: {
      totalChecks: checks.length,
      passed,
      warned,
      failed,
      parityPassed,
      peakFastMsgPerSec,
      maxListSpeedup,
      maxScanReduction,
      steadyCacheHitRate,
    },
    messageFlow,
    loadBehavior,
    scalingCurve,
    delaySweep,
    kwayComparison,
    writePath,
    cacheChurn,
    switchAblation: {
      allFast: allFastRes.point,
      allPlain: allPlainWithDelta,
      disabled: disabledPoints,
    },
  };
}
