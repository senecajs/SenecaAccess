// Deterministic PRNG, latency/throughput statistics, and shared performance
// validation types for the @seneca/access performance suite.

import { performance } from "node:perf_hooks";

export type DelayProfileName = "none" | "lan-sql" | "cloud-nosql" | "high-latency";

export interface DelayProfileSpec {
  readonly name: DelayProfileName;
  readonly label: string;
  readonly description: string;
  /** Base per-operation round-trip latency in milliseconds. */
  readonly baseMs: {
    readonly load: number;
    readonly list: number;
    readonly save: number;
    readonly remove: number;
  };
  /** Simulated per-row scan / transfer cost in milliseconds (applies to `list`). */
  readonly perRowMs: number;
  /** Maximum deterministic seeded jitter (+/- jitterMs * 0.5) in milliseconds. */
  readonly jitterMs: number;
}

export const DELAY_PROFILES: Readonly<Record<DelayProfileName, DelayProfileSpec>> = {
  none: {
    name: "none",
    label: "No Delay (0ms)",
    description: "Pure in-memory CPU & Seneca message overhead with zero simulated store latency.",
    baseMs: { load: 0, list: 0, save: 0, remove: 0 },
    perRowMs: 0,
    jitterMs: 0,
  },
  "lan-sql": {
    name: "lan-sql",
    label: "LAN SQL (~2ms + 0.02ms/row)",
    description: "Same-AZ relational database (e.g. PostgreSQL / RDS over local VPC).",
    baseMs: { load: 1.5, list: 2.0, save: 2.5, remove: 2.0 },
    perRowMs: 0.02,
    jitterMs: 0.6,
  },
  "cloud-nosql": {
    name: "cloud-nosql",
    label: "Cloud NoSQL (~5ms + 0.05ms/row)",
    description: "Managed cloud store (e.g. DynamoDB / multi-AZ service over HTTPS).",
    baseMs: { load: 4.0, list: 5.5, save: 6.0, remove: 5.0 },
    perRowMs: 0.05,
    jitterMs: 2.0,
  },
  "high-latency": {
    name: "high-latency",
    label: "High Latency (~12ms + 0.08ms/row)",
    description: "Cross-region or loaded backing store exposing scan amplification penalties.",
    baseMs: { load: 10.0, list: 12.0, save: 14.0, remove: 12.0 },
    perRowMs: 0.08,
    jitterMs: 4.0,
  },
};

export interface LatencySummary {
  readonly count: number;
  readonly totalMs: number;
  readonly opsPerSec: number;
  readonly minMs: number;
  readonly meanMs: number;
  readonly p50Ms: number;
  readonly p95Ms: number;
  readonly p99Ms: number;
  readonly maxMs: number;
}

export interface StoreTelemetrySnapshot {
  readonly loadCalls: number;
  readonly listCalls: number;
  readonly saveCalls: number;
  readonly removeCalls: number;
  readonly totalCalls: number;
  readonly rowsScanned: number;
  readonly rowsReturned: number;
  readonly simulatedDelayMs: number;
}

export type ModeName = "baseline" | "plain" | "fast";

export interface ModeMetrics {
  readonly mode: ModeName;
  readonly label: string;
  readonly latency: LatencySummary;
  readonly store: StoreTelemetrySnapshot;
  readonly domainBuilds?: number;
  readonly cacheHitRate?: number;
  readonly extra?: Readonly<Record<string, number | string | boolean>>;
}

export type CheckStatus = "pass" | "warn" | "fail";

export interface ValidationCheck {
  readonly id: string;
  readonly scenarioId: string;
  readonly title: string;
  readonly status: CheckStatus;
  readonly actual: string;
  readonly target: string;
  readonly detail: string;
}

export interface MessageFlowPoint {
  readonly caseId: string;
  readonly label: string;
  readonly concurrency: number;
  readonly baseline: LatencySummary;
  readonly plain: LatencySummary;
  readonly fast: LatencySummary;
}

export interface ScalingPoint {
  readonly datasetSize: number;
  readonly plain: ModeMetrics;
  readonly fast: ModeMetrics;
  readonly baseline: ModeMetrics;
}

export interface DelaySweepPoint {
  readonly delayProfile: DelayProfileName;
  readonly operation: "load" | "list" | "save_create" | "save_update" | "remove";
  readonly baseline: ModeMetrics;
  readonly plain: ModeMetrics;
  readonly fast: ModeMetrics;
}

export interface KWayComparison {
  readonly datasetSize: number;
  readonly delayProfile: DelayProfileName;
  readonly skip: number;
  readonly limit: number;
  readonly plain: ModeMetrics;
  readonly boundsPushdownOnly: ModeMetrics;
  readonly fastKWayGsi: ModeMetrics;
}

export interface WritePathPoint {
  readonly opId: string;
  readonly label: string;
  readonly baseline?: ModeMetrics;
  readonly plain: ModeMetrics;
  readonly fast: ModeMetrics;
}

export interface CacheChurnPoint {
  readonly churnPct: number;
  readonly label: string;
  readonly requests: number;
  readonly plain: ModeMetrics;
  readonly fast: ModeMetrics;
}

export interface SwitchAblationPoint {
  readonly switchName: string;
  readonly optimisationId: string;
  readonly leanModule: string;
  readonly theorem: string;
  readonly latency: LatencySummary;
  readonly rowsScanned: number;
  readonly domainBuilds: number;
  readonly deltaMsVsAllFast: number;
  readonly deltaPctVsAllFast: number;
}

export interface LoadBehaviorPoint {
  readonly caseId: string;
  readonly label: string;
  readonly delayProfile: DelayProfileName;
  readonly baseline?: ModeMetrics;
  readonly plain: ModeMetrics;
  readonly fast: ModeMetrics;
}

export interface PerfReportMetadata {
  readonly generatedAt: string;
  readonly profile: "quick" | "standard" | "full";
  readonly seed: number;
  readonly engine: "seneca+seneca-mem-store" | "in-process-mem-store";
  readonly nodeVersion: string;
  readonly platform: string;
  readonly cpuCount: number;
  readonly gitSha: string;
  readonly gitBranch: string;
  readonly durationMs: number;
}

export interface PerfReport {
  readonly meta: PerfReportMetadata;
  readonly delayProfiles: readonly DelayProfileSpec[];
  readonly checks: readonly ValidationCheck[];
  readonly summary: {
    readonly totalChecks: number;
    readonly passed: number;
    readonly warned: number;
    readonly failed: number;
    readonly parityPassed: boolean;
    readonly peakFastMsgPerSec: number;
    readonly maxListSpeedup: number;
    readonly maxScanReduction: number;
    readonly steadyCacheHitRate: number;
  };
  readonly messageFlow: readonly MessageFlowPoint[];
  readonly loadBehavior: readonly LoadBehaviorPoint[];
  readonly scalingCurve: readonly ScalingPoint[];
  readonly delaySweep: readonly DelaySweepPoint[];
  readonly kwayComparison: KWayComparison;
  readonly writePath: readonly WritePathPoint[];
  readonly cacheChurn: readonly CacheChurnPoint[];
  readonly switchAblation: {
    readonly allFast: SwitchAblationPoint;
    readonly allPlain: SwitchAblationPoint;
    readonly disabled: readonly SwitchAblationPoint[];
  };
}

/**
 * Deterministic Mulberry32 PRNG for repeatable workload & jitter generation.
 */
export function createPrng(seed: number): () => number {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

export function percentile(sorted: readonly number[], p: number): number {
  if (sorted.length === 0) return 0;
  const idx = Math.min(
    sorted.length - 1,
    Math.max(0, Math.ceil((p / 100) * sorted.length) - 1),
  );
  return sorted[idx]!;
}

export function summarizeSamples(
  samplesMs: readonly number[],
  wallMs?: number,
): LatencySummary {
  if (samplesMs.length === 0) {
    return {
      count: 0,
      totalMs: 0,
      opsPerSec: 0,
      minMs: 0,
      meanMs: 0,
      p50Ms: 0,
      p95Ms: 0,
      p99Ms: 0,
      maxMs: 0,
    };
  }
  const sorted = [...samplesMs].sort((a, b) => a - b);
  let sum = 0;
  for (const s of sorted) sum += s;
  const totalMs = wallMs !== undefined && wallMs > 0 ? wallMs : sum;
  const count = sorted.length;
  return {
    count,
    totalMs,
    opsPerSec: totalMs > 0 ? (count * 1000) / totalMs : 0,
    minMs: sorted[0]!,
    meanMs: sum / count,
    p50Ms: percentile(sorted, 50),
    p95Ms: percentile(sorted, 95),
    p99Ms: percentile(sorted, 99),
    maxMs: sorted[count - 1]!,
  };
}

export async function measureSequentialOps(
  iterations: number,
  warmup: number,
  fn: (index: number) => Promise<void>,
  beforeMeasure?: () => void,
): Promise<LatencySummary> {
  for (let w = 0; w < warmup; w++) {
    await fn(w);
  }
  beforeMeasure?.();
  const samples: number[] = [];
  const wall0 = performance.now();
  for (let i = 0; i < iterations; i++) {
    const t0 = performance.now();
    await fn(i);
    samples.push(performance.now() - t0);
  }
  const wallMs = performance.now() - wall0;
  return summarizeSamples(samples, wallMs);
}

export async function measureConcurrentOps(
  totalOps: number,
  concurrency: number,
  warmup: number,
  fn: (index: number) => Promise<void>,
  beforeMeasure?: () => void,
): Promise<LatencySummary> {
  for (let w = 0; w < warmup; w++) {
    await fn(w);
  }
  beforeMeasure?.();
  const samples: number[] = [];
  let nextIdx = 0;
  const workerCount = Math.max(1, Math.min(concurrency, totalOps));
  const wall0 = performance.now();
  const workers = Array.from({ length: workerCount }, async () => {
    while (true) {
      const idx = nextIdx++;
      if (idx >= totalOps) break;
      const t0 = performance.now();
      await fn(idx);
      samples.push(performance.now() - t0);
    }
  });
  await Promise.all(workers);
  const wallMs = performance.now() - wall0;
  return summarizeSamples(samples, wallMs);
}
