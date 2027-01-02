import assert from "node:assert/strict";
import { performance } from "node:perf_hooks";
import test from "node:test";
import {
  createPerfSenecaRuntime,
  createStoreDelaySimulator,
} from "../perf/delay-plugin.ts";
import { renderPerfHtmlReport } from "../perf/report.ts";
import { parseCliArgs } from "../perf/run.ts";
import { runPerfValidationSuite } from "../perf/scenarios.ts";
import {
  createPrng,
  percentile,
  summarizeSamples,
} from "../perf/stats.ts";

test("perf stats: createPrng is deterministic and summarizeSamples computes exact percentiles", () => {
  const a = createPrng(20261228);
  const b = createPrng(20261228);
  const seqA = Array.from({ length: 10 }, () => a());
  const seqB = Array.from({ length: 10 }, () => b());
  assert.deepStrictEqual(seqA, seqB);

  const summary = summarizeSamples([1, 2, 3, 4, 5, 6, 7, 8, 9, 10], 50);
  assert.equal(summary.count, 10);
  assert.equal(summary.minMs, 1);
  assert.equal(summary.maxMs, 10);
  assert.equal(summary.meanMs, 5.5);
  assert.equal(summary.p50Ms, 5);
  assert.equal(summary.p95Ms, 10);
  assert.equal(summary.p99Ms, 10);
  assert.equal(summary.opsPerSec, 200);
  assert.equal(percentile([], 50), 0);
});

test("perf delay simulator: layers via this.prior, injects deterministic delay, and tracks telemetry", async () => {
  const rt = await createPerfSenecaRuntime({
    delayProfile: {
      name: "lan-sql",
      label: "Custom test delay",
      description: "Test fixed delay",
      baseMs: { load: 8, list: 10, save: 5, remove: 5 },
      perRowMs: 0.5,
      jitterMs: 0,
    },
    delaySeed: 42,
  });

  try {
    // Seed 10 rows with delay bypassed
    for (let i = 0; i < 10; i++) {
      await rt.seedEntity("task", {
        id$: `d_${i}`,
        org_id: i < 2 ? "acme" : "other",
        title: `T${i}`,
      });
    }
    rt.delay.resetTelemetry();

    // Load should incur >= ~6ms simulated delay and increment loadCalls
    const t0 = performance.now();
    const loaded = await rt.loadEntity("task", "d_0");
    const loadElapsed = performance.now() - t0;
    assert.equal(loaded?.["id"], "d_0");
    assert.ok(loadElapsed >= 5, `Expected simulated load delay >= 5ms, got ${loadElapsed.toFixed(2)}ms`);

    // Unfiltered list scans all 10 rows (10ms base + 10 * 0.5ms = 15ms)
    const t1 = performance.now();
    const all = await rt.listEntities("task", {});
    const fullListElapsed = performance.now() - t1;
    assert.equal(all.length, 10);
    assert.ok(
      fullListElapsed >= 10,
      `Expected simulated unfiltered list delay >= 10ms, got ${fullListElapsed.toFixed(2)}ms`,
    );

    // Indexed org_id filter with limit$: 1 MUST still count both candidate rows in the acme partition (not 1!)
    const filtered = await rt.listEntities("task", { org_id: "acme", limit$: 1 });
    assert.equal(filtered.length, 1);

    // Unindexed nonexistent title filter MUST still count all 10 table rows scanned (not 0 or 1!)
    const missing = await rt.listEntities("task", { title: "nonexistent" });
    assert.equal(missing.length, 0);

    const snap = rt.delay.snapshotTelemetry();
    assert.equal(snap.loadCalls, 1);
    assert.equal(snap.listCalls, 3);
    assert.equal(snap.rowsScanned, 1 + 10 + 2 + 10);
    assert.equal(snap.rowsReturned, 1 + 10 + 1 + 0);
    assert.ok(snap.simulatedDelayMs >= 35);

    // Switching profile to "none" removes delay cleanly
    rt.delay.setProfile("none");
    rt.delay.resetTelemetry();
    await rt.loadEntity("task", "d_0");
    assert.equal(rt.delay.snapshotTelemetry().simulatedDelayMs, 0);
  } finally {
    await rt.close();
  }

  // Standalone createStoreDelaySimulator returns named Seneca plugin
  const sim = createStoreDelaySimulator({ profile: "none", seed: 1 });
  assert.equal(typeof sim.plugin, "function");
  assert.equal(sim.controller.snapshotTelemetry().totalCalls, 0);
});

test("perf CLI parser: parses flags and rejects invalid options", () => {
  const cfg = parseCliArgs([
    "--profile",
    "quick",
    "--delay",
    "lan-sql",
    "--seed",
    "1234",
    "--out",
    "/tmp/out",
    "--require-seneca",
    "--strict",
  ]);
  assert.deepStrictEqual(cfg, {
    profile: "quick",
    delay: "lan-sql",
    seed: 1234,
    outDir: "/tmp/out",
    requireSeneca: true,
    strict: true,
    help: false,
  });

  assert.throws(() => parseCliArgs(["--profile", "bogus"]), /Invalid --profile/);
  assert.throws(() => parseCliArgs(["--delay", "bogus"]), /Invalid --delay/);
  assert.throws(() => parseCliArgs(["--seed", "-1"]), /Invalid --seed/);
});

test("perf suite end-to-end: quick profile passes all parity checks and renders valid SVG HTML report", async () => {
  const report = await runPerfValidationSuite({
    profile: "quick",
    seed: 20261228,
    delayFilter: "lan-sql",
  });

  assert.equal(report.summary.parityPassed, true);
  assert.equal(report.summary.failed, 0);
  assert.equal(report.messageFlow.length, 5);
  assert.equal(report.loadBehavior.length, 5);
  assert.equal(report.scalingCurve.length, 3);
  assert.equal(report.cacheChurn.length, 3);
  assert.equal(report.switchAblation.disabled.length, 7);

  const html = renderPerfHtmlReport(report);
  assert.ok(html.startsWith("<!DOCTYPE html>"));
  assert.ok(html.includes("<svg "), "HTML report must embed inline SVG charts");
  assert.ok(html.includes('id="perf-data"'), "HTML report must embed raw JSON payload");
  assert.ok(html.includes("S1 — Seneca Message Flow Rates"));
  assert.ok(html.includes("S8 — Per-Optimisation"));
});
