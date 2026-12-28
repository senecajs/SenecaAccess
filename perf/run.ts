#!/usr/bin/env node
// Scripted, repeatable CLI runner for the @seneca/access performance validation suite.
//
// Usage:
//   npm run perf
//   npm run perf:quick
//   npm run perf -- --profile standard --delay all --seed 20261228 --out perf-report
//   npm run perf:ci

import { mkdirSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { renderPerfHtmlReport } from "./report.ts";
import { runPerfValidationSuite } from "./scenarios.ts";
import { DELAY_PROFILES, type DelayProfileName } from "./stats.ts";

export interface CliConfig {
  readonly profile: "quick" | "standard" | "full";
  readonly delay: DelayProfileName | "all";
  readonly seed: number;
  readonly outDir: string;
  readonly requireSeneca: boolean;
  readonly strict: boolean;
  readonly help: boolean;
}

const VALID_PROFILES = new Set(["quick", "standard", "full"]);
const VALID_DELAYS = new Set(["all", ...Object.keys(DELAY_PROFILES)]);

export function parseCliArgs(argv: readonly string[]): CliConfig {
  let profile: "quick" | "standard" | "full" = "standard";
  let delay: DelayProfileName | "all" = "all";
  let seed = 20261228;
  let outDir = "perf-report";
  let requireSeneca = false;
  let strict = false;
  let help = false;

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "--help" || arg === "-h") {
      help = true;
    } else if (arg === "--require-seneca") {
      requireSeneca = true;
    } else if (arg === "--strict") {
      strict = true;
    } else if (arg === "--profile") {
      const val = argv[++i];
      if (!val || !VALID_PROFILES.has(val)) {
        throw new Error(`Invalid --profile "${String(val)}". Expected: quick | standard | full`);
      }
      profile = val as "quick" | "standard" | "full";
    } else if (arg === "--delay") {
      const val = argv[++i];
      if (!val || !VALID_DELAYS.has(val)) {
        throw new Error(
          `Invalid --delay "${String(val)}". Expected: all | ${Object.keys(DELAY_PROFILES).join(" | ")}`,
        );
      }
      delay = val as DelayProfileName | "all";
    } else if (arg === "--seed") {
      const val = Number(argv[++i]);
      if (!Number.isInteger(val) || val < 0) {
        throw new Error(`Invalid --seed. Expected a non-negative integer.`);
      }
      seed = val;
    } else if (arg === "--out") {
      const val = argv[++i];
      if (!val) throw new Error("Missing directory path after --out");
      outDir = val;
    } else {
      throw new Error(`Unknown CLI argument "${arg}". Run with --help for usage.`);
    }
  }

  return { profile, delay, seed, outDir, requireSeneca, strict, help };
}

function printHelp(): void {
  console.log(`@seneca/access Performance Validation Suite

Usage:
  node --experimental-strip-types perf/run.ts [options]

Options:
  --profile <quick|standard|full>   Workload sizing preset (default: standard)
  --delay <all|none|lan-sql|cloud-nosql|high-latency>
                                    Simulated store delay profile (default: all)
  --seed <integer>                  Deterministic PRNG seed (default: 20261228)
  --out <dir>                       Output directory for report.html & results.json (default: perf-report)
  --require-seneca                  Fail if real seneca + seneca-mem-store are not installed
  --strict                          Exit with code 1 if any validation check fails
  -h, --help                        Show this help message
`);
}

async function main(): Promise<void> {
  const cfg = parseCliArgs(process.argv.slice(2));
  if (cfg.help) {
    printHelp();
    return;
  }

  console.log(
    `\n@seneca/access Performance Validation Suite (profile=${cfg.profile}, delay=${cfg.delay}, seed=${cfg.seed})`,
  );

  const report = await runPerfValidationSuite({
    profile: cfg.profile,
    seed: cfg.seed,
    delayFilter: cfg.delay,
    requireSeneca: cfg.requireSeneca,
    onProgress: (stage) => console.log(`  -> ${stage}`),
  });

  const outPath = resolve(cfg.outDir);
  mkdirSync(outPath, { recursive: true });
  const htmlPath = resolve(outPath, "report.html");
  const jsonPath = resolve(outPath, "results.json");

  writeFileSync(htmlPath, renderPerfHtmlReport(report), "utf8");
  writeFileSync(jsonPath, JSON.stringify(report, null, 2), "utf8");

  console.log(`\nEngine: ${report.meta.engine} | Duration: ${(report.meta.durationMs / 1000).toFixed(2)}s`);
  console.log(
    `Checks: ${report.summary.passed} pass, ${report.summary.warned} warn, ${report.summary.failed} fail | Parity: ${report.summary.parityPassed ? "100%" : "FAILED"}`,
  );
  console.log(
    `KPIs:   peakFlow=${Math.round(report.summary.peakFastMsgPerSec)} msg/s | maxListSpeedup=${report.summary.maxListSpeedup.toFixed(2)}x | maxScanReduction=${report.summary.maxScanReduction.toFixed(1)}x | cacheHit=${(report.summary.steadyCacheHitRate * 100).toFixed(1)}%`,
  );
  console.log("\nValidation Checks:");
  for (const c of report.checks) {
    console.log(`  [${c.status.toUpperCase().padEnd(4)}] (${c.scenarioId}) ${c.title}: ${c.actual}`);
  }
  console.log(`\nHTML report: ${htmlPath}`);
  console.log(`JSON data:   ${jsonPath}`);

  if (cfg.strict && (report.summary.failed > 0 || !report.summary.parityPassed)) {
    console.error("\nPerformance validation FAILED under --strict mode.");
    process.exitCode = 1;
  }
}

// Run only when invoked directly as the CLI entrypoint
const isDirectMain =
  typeof process.argv[1] === "string" &&
  (process.argv[1].endsWith("/perf/run.ts") || process.argv[1].endsWith("\\perf\\run.ts"));

if (isDirectMain) {
  await main();
}
