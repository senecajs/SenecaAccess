// Self-contained HTML performance validation report generator with inline SVG
// graphs, interactive tooltips, delay-profile tabs, and JSON export.
//
// Zero external CDN dependencies — opens directly offline or as a CI artifact.

import type {
  CheckStatus,
  DelayProfileName,
  PerfReport,
} from "./stats.ts";

function esc(value: unknown): string {
  return String(value)
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;")
    .replaceAll("'", "&#39;");
}

function fmtMs(v: number): string {
  if (v >= 100) return `${v.toFixed(1)} ms`;
  if (v >= 10) return `${v.toFixed(2)} ms`;
  return `${v.toFixed(3)} ms`;
}

function fmtInt(v: number): string {
  return Math.round(v).toLocaleString("en-US");
}

function fmtRate(v: number): string {
  if (v >= 1000) return `${(v / 1000).toFixed(2)}k/s`;
  return `${v.toFixed(1)}/s`;
}

interface BarGroup {
  readonly label: string;
  readonly bars: readonly {
    readonly series: string;
    readonly value: number;
    readonly color: string;
    readonly tip: string;
    readonly marker?: number;
  }[];
}

/**
 * Render a clean grouped vertical bar chart as inline SVG with hover tooltips.
 */
function renderGroupedBarSvg(params: {
  readonly width?: number;
  readonly height?: number;
  readonly yLabel: string;
  readonly formatY: (v: number) => string;
  readonly groups: readonly BarGroup[];
  readonly legend: readonly { readonly name: string; readonly color: string }[];
}): string {
  const W = params.width ?? 820;
  const H = params.height ?? 300;
  const padL = 72;
  const padR = 24;
  const padT = 36;
  const padB = 72;
  const plotW = W - padL - padR;
  const plotH = H - padT - padB;

  let maxVal = 0;
  for (const g of params.groups) {
    for (const b of g.bars) {
      if (b.value > maxVal) maxVal = b.value;
      if (b.marker !== undefined && b.marker > maxVal) maxVal = b.marker;
    }
  }
  if (maxVal <= 0) maxVal = 1;
  const yMax = maxVal * 1.15;

  const yOf = (v: number) => padT + plotH - (v / yMax) * plotH;

  const gridLines: string[] = [];
  const ticks = 5;
  for (let t = 0; t <= ticks; t++) {
    const val = (yMax * t) / ticks;
    const y = yOf(val);
    gridLines.push(
      `<line x1="${padL}" y1="${y.toFixed(1)}" x2="${W - padR}" y2="${y.toFixed(1)}" stroke="var(--grid)" stroke-dasharray="${t === 0 ? "none" : "3,3"}" />`,
      `<text x="${padL - 8}" y="${(y + 4).toFixed(1)}" text-anchor="end" fill="var(--muted)" font-size="11">${esc(params.formatY(val))}</text>`,
    );
  }

  const groupW = plotW / Math.max(params.groups.length, 1);
  const barsSvg: string[] = [];
  for (let gi = 0; gi < params.groups.length; gi++) {
    const g = params.groups[gi]!;
    const gx = padL + gi * groupW;
    const innerPad = Math.min(18, groupW * 0.14);
    const availW = Math.max(12, groupW - innerPad * 2);
    const n = Math.max(g.bars.length, 1);
    const barGap = 4;
    const barW = Math.max(6, (availW - barGap * (n - 1)) / n);

    for (let bi = 0; bi < g.bars.length; bi++) {
      const b = g.bars[bi]!;
      const bx = gx + innerPad + bi * (barW + barGap);
      const by = yOf(b.value);
      const bh = Math.max(1, padT + plotH - by);
      barsSvg.push(
        `<rect class="bar-hover" x="${bx.toFixed(1)}" y="${by.toFixed(1)}" width="${barW.toFixed(1)}" height="${bh.toFixed(1)}" rx="3" fill="${b.color}" data-tip="${esc(b.tip)}" />`,
      );
      if (b.marker !== undefined && b.marker > 0) {
        const my = yOf(b.marker);
        const cx = bx + barW / 2;
        barsSvg.push(
          `<line x1="${cx.toFixed(1)}" y1="${my.toFixed(1)}" x2="${cx.toFixed(1)}" y2="${by.toFixed(1)}" stroke="${b.color}" stroke-width="1.5" stroke-dasharray="2,2" opacity="0.8" />`,
          `<circle cx="${cx.toFixed(1)}" cy="${my.toFixed(1)}" r="3.2" fill="var(--card)" stroke="${b.color}" stroke-width="2" data-tip="${esc(b.tip)}" />`,
        );
      }
    }

    // Wrap label into up to 2 short lines
    const cx = gx + groupW / 2;
    const parts = g.label.length > 18 ? splitTwoLines(g.label) : [g.label];
    parts.forEach((line, li) => {
      barsSvg.push(
        `<text x="${cx.toFixed(1)}" y="${(padT + plotH + 18 + li * 14).toFixed(1)}" text-anchor="middle" fill="var(--fg)" font-size="11">${esc(line)}</text>`,
      );
    });
  }

  const legendSvg = params.legend
    .map(
      (l, idx) =>
        `<g transform="translate(${padL + idx * 165}, 12)">` +
        `<rect width="12" height="12" rx="2" fill="${l.color}" />` +
        `<text x="17" y="10" fill="var(--fg)" font-size="11.5">${esc(l.name)}</text>` +
        `</g>`,
    )
    .join("");

  return `<svg viewBox="0 0 ${W} ${H}" class="chart-svg" role="img" aria-label="${esc(params.yLabel)}">
    ${legendSvg}
    <text x="16" y="${(padT + plotH / 2).toFixed(1)}" text-anchor="middle" fill="var(--muted)" font-size="11" transform="rotate(-90 16 ${(padT + plotH / 2).toFixed(1)})">${esc(params.yLabel)}</text>
    ${gridLines.join("\n")}
    ${barsSvg.join("\n")}
  </svg>`;
}

function splitTwoLines(label: string): string[] {
  const words = label.split(" ");
  if (words.length <= 1) return [label];
  const mid = Math.ceil(words.length / 2);
  return [words.slice(0, mid).join(" "), words.slice(mid).join(" ")];
}

interface LineSeries {
  readonly name: string;
  readonly color: string;
  readonly points: readonly { readonly x: number; readonly y: number; readonly tip: string }[];
}

function renderLineChartSvg(params: {
  readonly width?: number;
  readonly height?: number;
  readonly xLabel: string;
  readonly yLabel: string;
  readonly formatX: (v: number) => string;
  readonly formatY: (v: number) => string;
  readonly series: readonly LineSeries[];
}): string {
  const W = params.width ?? 420;
  const H = params.height ?? 280;
  const padL = 64;
  const padR = 22;
  const padT = 36;
  const padB = 50;
  const plotW = W - padL - padR;
  const plotH = H - padT - padB;

  const xs = Array.from(
    new Set(params.series.flatMap((s) => s.points.map((p) => p.x))),
  ).sort((a, b) => a - b);
  const xMin = xs[0] ?? 0;
  const xMax = xs[xs.length - 1] ?? 1;
  const xSpan = Math.max(1, xMax - xMin);

  let yMax = 0;
  for (const s of params.series) {
    for (const p of s.points) {
      if (p.y > yMax) yMax = p.y;
    }
  }
  if (yMax <= 0) yMax = 1;
  yMax *= 1.15;

  const xOf = (x: number) =>
    xs.length <= 1 ? padL + plotW / 2 : padL + ((x - xMin) / xSpan) * plotW;
  const yOf = (y: number) => padT + plotH - (y / yMax) * plotH;

  const grid: string[] = [];
  for (let t = 0; t <= 4; t++) {
    const v = (yMax * t) / 4;
    const y = yOf(v);
    grid.push(
      `<line x1="${padL}" y1="${y.toFixed(1)}" x2="${W - padR}" y2="${y.toFixed(1)}" stroke="var(--grid)" stroke-dasharray="${t === 0 ? "none" : "3,3"}" />`,
      `<text x="${padL - 8}" y="${(y + 4).toFixed(1)}" text-anchor="end" fill="var(--muted)" font-size="11">${esc(params.formatY(v))}</text>`,
    );
  }
  for (const x of xs) {
    const px = xOf(x);
    grid.push(
      `<line x1="${px.toFixed(1)}" y1="${padT}" x2="${px.toFixed(1)}" y2="${padT + plotH}" stroke="var(--grid)" opacity="0.45" />`,
      `<text x="${px.toFixed(1)}" y="${(padT + plotH + 18).toFixed(1)}" text-anchor="middle" fill="var(--fg)" font-size="11">${esc(params.formatX(x))}</text>`,
    );
  }

  const paths: string[] = [];
  for (const s of params.series) {
    const d = s.points
      .map((p, idx) => `${idx === 0 ? "M" : "L"}${xOf(p.x).toFixed(1)},${yOf(p.y).toFixed(1)}`)
      .join(" ");
    paths.push(
      `<path d="${d}" fill="none" stroke="${s.color}" stroke-width="2.6" stroke-linejoin="round" stroke-linecap="round" />`,
    );
    for (const p of s.points) {
      paths.push(
        `<circle class="bar-hover" cx="${xOf(p.x).toFixed(1)}" cy="${yOf(p.y).toFixed(1)}" r="4.5" fill="var(--card)" stroke="${s.color}" stroke-width="2.5" data-tip="${esc(p.tip)}" />`,
      );
    }
  }

  const legend = params.series
    .map(
      (s, i) =>
        `<g transform="translate(${padL + i * 112}, 12)">` +
        `<line x1="0" y1="6" x2="14" y2="6" stroke="${s.color}" stroke-width="2.8" />` +
        `<text x="19" y="10" fill="var(--fg)" font-size="11">${esc(s.name)}</text>` +
        `</g>`,
    )
    .join("");

  return `<svg viewBox="0 0 ${W} ${H}" class="chart-svg" role="img" aria-label="${esc(params.yLabel)}">
    ${legend}
    <text x="${(padL + plotW / 2).toFixed(1)}" y="${H - 8}" text-anchor="middle" fill="var(--muted)" font-size="11">${esc(params.xLabel)}</text>
    <text x="15" y="${(padT + plotH / 2).toFixed(1)}" text-anchor="middle" fill="var(--muted)" font-size="11" transform="rotate(-90 15 ${(padT + plotH / 2).toFixed(1)})">${esc(params.yLabel)}</text>
    ${grid.join("\n")}
    ${paths.join("\n")}
  </svg>`;
}

interface HorizontalBarRow {
  readonly label: string;
  readonly sublabel?: string;
  readonly value: number;
  readonly display: string;
  readonly color: string;
  readonly tip: string;
}

function renderHorizontalBarsSvg(params: {
  readonly width?: number;
  readonly rows: readonly HorizontalBarRow[];
  readonly zeroBase?: boolean;
}): string {
  const W = params.width ?? 760;
  const rowH = 38;
  const padL = 195;
  const padR = 110;
  const padT = 16;
  const padB = 16;
  const H = padT + padB + Math.max(params.rows.length, 1) * rowH;
  const plotW = W - padL - padR;

  const maxAbs = Math.max(...params.rows.map((r) => Math.abs(r.value)), 0.001) * 1.1;
  const hasNegative = params.rows.some((r) => r.value < 0);
  const zeroX = hasNegative ? padL + plotW * 0.35 : padL;

  const items: string[] = [];
  if (hasNegative) {
    items.push(
      `<line x1="${zeroX.toFixed(1)}" y1="${padT - 4}" x2="${zeroX.toFixed(1)}" y2="${H - padB + 4}" stroke="var(--muted)" stroke-width="1" />`,
    );
  }

  params.rows.forEach((r, idx) => {
    const y = padT + idx * rowH;
    const barH = 20;
    const barY = y + 6;
    const scale = hasNegative ? (plotW * 0.62) / maxAbs : plotW / maxAbs;
    const bw = Math.max(2, Math.abs(r.value) * scale);
    const bx = r.value >= 0 ? zeroX : zeroX - bw;
    const textX = r.value >= 0 ? bx + bw + 8 : bx - 8;
    const anchor = r.value >= 0 ? "start" : "end";

    items.push(
      `<text x="${padL - 10}" y="${(barY + 11).toFixed(1)}" text-anchor="end" fill="var(--fg)" font-size="11.5" font-weight="600">${esc(r.label)}</text>`,
    );
    if (r.sublabel) {
      items.push(
        `<text x="${padL - 10}" y="${(barY + 24).toFixed(1)}" text-anchor="end" fill="var(--muted)" font-size="9.5">${esc(r.sublabel)}</text>`,
      );
    }
    items.push(
      `<rect class="bar-hover" x="${bx.toFixed(1)}" y="${barY.toFixed(1)}" width="${bw.toFixed(1)}" height="${barH}" rx="4" fill="${r.color}" data-tip="${esc(r.tip)}" />`,
      `<text x="${textX.toFixed(1)}" y="${(barY + 14).toFixed(1)}" text-anchor="${anchor}" fill="var(--fg)" font-size="11" font-family="ui-monospace, SFMono-Regular, monospace">${esc(r.display)}</text>`,
    );
  });

  return `<svg viewBox="0 0 ${W} ${H}" class="chart-svg">${items.join("\n")}</svg>`;
}

function statusBadge(status: CheckStatus): string {
  const cls = status === "pass" ? "badge-pass" : status === "warn" ? "badge-warn" : "badge-fail";
  return `<span class="badge ${cls}">${status.toUpperCase()}</span>`;
}

export function renderPerfHtmlReport(report: PerfReport): string {
  const COLOR_BASE = "#64748b";
  const COLOR_PLAIN = "#f97316";
  const COLOR_FAST = "#10b981";
  const COLOR_MID = "#3b82f6";

  // Chart 1: Message Flow Rates (S1)
  const msgFlowChart = renderGroupedBarSvg({
    yLabel: "Throughput (msg/s)",
    formatY: (v) => fmtRate(v),
    legend: [
      { name: "Baseline (no Access)", color: COLOR_BASE },
      { name: "Plain (fastPath: false)", color: COLOR_PLAIN },
      { name: "Fast (fastPath: true)", color: COLOR_FAST },
    ],
    groups: report.messageFlow.map((m) => ({
      label: m.label,
      bars: [
        {
          series: "Baseline",
          value: m.baseline.opsPerSec,
          color: COLOR_BASE,
          tip: `${m.label} — Baseline: ${fmtInt(m.baseline.opsPerSec)} msg/s (p50 ${fmtMs(m.baseline.p50Ms)}, p95 ${fmtMs(m.baseline.p95Ms)})`,
        },
        {
          series: "Plain",
          value: m.plain.opsPerSec,
          color: COLOR_PLAIN,
          tip: `${m.label} — Plain: ${fmtInt(m.plain.opsPerSec)} msg/s (p50 ${fmtMs(m.plain.p50Ms)}, p95 ${fmtMs(m.plain.p95Ms)})`,
        },
        {
          series: "Fast",
          value: m.fast.opsPerSec,
          color: COLOR_FAST,
          tip: `${m.label} — Fast: ${fmtInt(m.fast.opsPerSec)} msg/s (p50 ${fmtMs(m.fast.p50Ms)}, p95 ${fmtMs(m.fast.p95Ms)})`,
        },
      ],
    })),
  });

  // Chart 2: Scaling Curve (S3) — Latency & Rows Scanned
  const scalingLatChart = renderLineChartSvg({
    xLabel: "Total Multi-Tenant Entities (N)",
    yLabel: "p50 Latency (ms)",
    formatX: (v) => fmtInt(v),
    formatY: (v) => `${v.toFixed(1)}ms`,
    series: [
      {
        name: "Plain",
        color: COLOR_PLAIN,
        points: report.scalingCurve.map((s) => ({
          x: s.datasetSize,
          y: s.plain.latency.p50Ms,
          tip: `N=${s.datasetSize} Plain: p50=${fmtMs(s.plain.latency.p50Ms)}, p95=${fmtMs(s.plain.latency.p95Ms)}, scanned=${fmtInt(s.plain.store.rowsScanned)}`,
        })),
      },
      {
        name: "Fast",
        color: COLOR_FAST,
        points: report.scalingCurve.map((s) => ({
          x: s.datasetSize,
          y: s.fast.latency.p50Ms,
          tip: `N=${s.datasetSize} Fast: p50=${fmtMs(s.fast.latency.p50Ms)}, p95=${fmtMs(s.fast.latency.p95Ms)}, scanned=${fmtInt(s.fast.store.rowsScanned)}`,
        })),
      },
      {
        name: "Baseline",
        color: COLOR_BASE,
        points: report.scalingCurve.map((s) => ({
          x: s.datasetSize,
          y: s.baseline.latency.p50Ms,
          tip: `N=${s.datasetSize} Baseline: p50=${fmtMs(s.baseline.latency.p50Ms)}`,
        })),
      },
    ],
  });

  const scalingScanChart = renderLineChartSvg({
    xLabel: "Total Multi-Tenant Entities (N)",
    yLabel: "Rows Scanned / list$",
    formatX: (v) => fmtInt(v),
    formatY: (v) => fmtInt(v),
    series: [
      {
        name: "Plain",
        color: COLOR_PLAIN,
        points: report.scalingCurve.map((s) => {
          const perOp = s.plain.store.rowsScanned / Math.max(s.plain.latency.count, 1);
          return {
            x: s.datasetSize,
            y: perOp,
            tip: `N=${s.datasetSize} Plain: ${fmtInt(perOp)} rows scanned per list$`,
          };
        }),
      },
      {
        name: "Fast",
        color: COLOR_FAST,
        points: report.scalingCurve.map((s) => {
          const perOp = s.fast.store.rowsScanned / Math.max(s.fast.latency.count, 1);
          return {
            x: s.datasetSize,
            y: perOp,
            tip: `N=${s.datasetSize} Fast: ${fmtInt(perOp)} rows scanned per list$`,
          };
        }),
      },
    ],
  });

  // Chart 3: Delay Profile Sensitivity (S4) — one chart per operation tabbed in HTML
  const delayOps: readonly { readonly op: "list" | "load" | "save_create" | "save_update" | "remove"; readonly label: string }[] = [
    { op: "list", label: "list$ (Multi-Tenant)" },
    { op: "load", label: "load$ (By ID)" },
    { op: "save_create", label: "save$ (Create)" },
    { op: "save_update", label: "save$ (Update)" },
    { op: "remove", label: "remove$" },
  ];

  const delayTabButtons = delayOps
    .map(
      (d, idx) =>
        `<button class="tab-btn${idx === 0 ? " active" : ""}" data-tab="delay-${d.op}">${esc(d.label)}</button>`,
    )
    .join("");

  const delayTabPanels = delayOps
    .map((d, idx) => {
      const pts = report.delaySweep.filter((p) => p.operation === d.op);
      const svg = renderGroupedBarSvg({
        yLabel: `${d.label} Latency (ms) — bar=p50, dot=p95`,
        formatY: (v) => `${v.toFixed(1)}ms`,
        legend: [
          { name: "Baseline (no Access)", color: COLOR_BASE },
          { name: "Plain (fastPath: false)", color: COLOR_PLAIN },
          { name: "Fast (fastPath: true)", color: COLOR_FAST },
        ],
        groups: pts.map((p) => ({
          label: p.delayProfile,
          bars: [
            {
              series: "Baseline",
              value: p.baseline.latency.p50Ms,
              marker: p.baseline.latency.p95Ms,
              color: COLOR_BASE,
              tip: `${d.label} [${p.delayProfile}] Baseline: p50=${fmtMs(p.baseline.latency.p50Ms)}, p95=${fmtMs(p.baseline.latency.p95Ms)}`,
            },
            {
              series: "Plain",
              value: p.plain.latency.p50Ms,
              marker: p.plain.latency.p95Ms,
              color: COLOR_PLAIN,
              tip: `${d.label} [${p.delayProfile}] Plain: p50=${fmtMs(p.plain.latency.p50Ms)}, p95=${fmtMs(p.plain.latency.p95Ms)}, scanned=${fmtInt(p.plain.store.rowsScanned)}`,
            },
            {
              series: "Fast",
              value: p.fast.latency.p50Ms,
              marker: p.fast.latency.p95Ms,
              color: COLOR_FAST,
              tip: `${d.label} [${p.delayProfile}] Fast: p50=${fmtMs(p.fast.latency.p50Ms)}, p95=${fmtMs(p.fast.latency.p95Ms)}, scanned=${fmtInt(p.fast.store.rowsScanned)}`,
            },
          ],
        })),
      });
      return `<div class="tab-panel${idx === 0 ? " active" : ""}" id="delay-${d.op}">${svg}</div>`;
    })
    .join("\n");

  // Chart 4: K-Way GSI Special Fields (S5)
  const kw = report.kwayComparison;
  const kwPlainPerOp = kw.plain.store.rowsScanned / Math.max(kw.plain.latency.count, 1);
  const kwPushPerOp = kw.boundsPushdownOnly.store.rowsScanned / Math.max(kw.boundsPushdownOnly.latency.count, 1);
  const kwFastPerOp = kw.fastKWayGsi.store.rowsScanned / Math.max(kw.fastKWayGsi.latency.count, 1);

  const kwayScanSvg = renderHorizontalBarsSvg({
    rows: [
      {
        label: "Plain Full Scan",
        sublabel: "fastPath: false",
        value: kwPlainPerOp,
        display: `${fmtInt(kwPlainPerOp)} rows/op`,
        color: COLOR_PLAIN,
        tip: `Plain full scan: ${fmtInt(kwPlainPerOp)} rows/op, p50=${fmtMs(kw.plain.latency.p50Ms)}`,
      },
      {
        label: "Bounds Pushdown Only",
        sublabel: "specialFields=false",
        value: kwPushPerOp,
        display: `${fmtInt(kwPushPerOp)} rows/op`,
        color: COLOR_MID,
        tip: `Bounds pushdown only: ${fmtInt(kwPushPerOp)} rows/op, p50=${fmtMs(kw.boundsPushdownOnly.latency.p50Ms)}`,
      },
      {
        label: "Special Fields + K-Way GSI",
        sublabel: "_sa_org_project + _sa_not_secret",
        value: kwFastPerOp,
        display: `${fmtInt(kwFastPerOp)} rows/op`,
        color: COLOR_FAST,
        tip: `Special Fields + K-Way GSI: ${fmtInt(kwFastPerOp)} rows/op (${(kwPlainPerOp / Math.max(kwFastPerOp, 1)).toFixed(1)}x fewer), p50=${fmtMs(kw.fastKWayGsi.latency.p50Ms)}`,
      },
    ],
  });

  const kwayLatSvg = renderHorizontalBarsSvg({
    rows: [
      {
        label: "Plain Full Scan",
        sublabel: `delay: ${kw.delayProfile}`,
        value: kw.plain.latency.p50Ms,
        display: `p50 ${fmtMs(kw.plain.latency.p50Ms)}`,
        color: COLOR_PLAIN,
        tip: `Plain: p50=${fmtMs(kw.plain.latency.p50Ms)}, p95=${fmtMs(kw.plain.latency.p95Ms)}`,
      },
      {
        label: "Bounds Pushdown Only",
        sublabel: `delay: ${kw.delayProfile}`,
        value: kw.boundsPushdownOnly.latency.p50Ms,
        display: `p50 ${fmtMs(kw.boundsPushdownOnly.latency.p50Ms)}`,
        color: COLOR_MID,
        tip: `Bounds pushdown: p50=${fmtMs(kw.boundsPushdownOnly.latency.p50Ms)}, p95=${fmtMs(kw.boundsPushdownOnly.latency.p95Ms)}`,
      },
      {
        label: "Special Fields + K-Way GSI",
        sublabel: `skip=${kw.skip}, limit=${kw.limit}`,
        value: kw.fastKWayGsi.latency.p50Ms,
        display: `p50 ${fmtMs(kw.fastKWayGsi.latency.p50Ms)}`,
        color: COLOR_FAST,
        tip: `K-Way GSI: p50=${fmtMs(kw.fastKWayGsi.latency.p50Ms)}, p95=${fmtMs(kw.fastKWayGsi.latency.p95Ms)} (${(kw.plain.latency.p50Ms / Math.max(kw.fastKWayGsi.latency.p50Ms, 0.001)).toFixed(2)}x faster)`,
      },
    ],
  });

  // Chart 5: Load & Write Path Breakdown (S2 + S6)
  const loadWriteChart = renderGroupedBarSvg({
    height: 320,
    yLabel: "Operation Latency (ms) — bar=p50, dot=p95",
    formatY: (v) => `${v.toFixed(1)}ms`,
    legend: [
      { name: "Baseline (no Access)", color: COLOR_BASE },
      { name: "Plain (fastPath: false)", color: COLOR_PLAIN },
      { name: "Fast (fastPath: true)", color: COLOR_FAST },
    ],
    groups: [
      ...report.loadBehavior.map((lb) => ({
        label: lb.label.replace("load$ ", "load "),
        bars: [
          ...(lb.baseline
            ? [
                {
                  series: "Baseline",
                  value: lb.baseline.latency.p50Ms,
                  marker: lb.baseline.latency.p95Ms,
                  color: COLOR_BASE,
                  tip: `${lb.label} Baseline: p50=${fmtMs(lb.baseline.latency.p50Ms)}, p95=${fmtMs(lb.baseline.latency.p95Ms)}`,
                },
              ]
            : []),
          {
            series: "Plain",
            value: lb.plain.latency.p50Ms,
            marker: lb.plain.latency.p95Ms,
            color: COLOR_PLAIN,
            tip: `${lb.label} Plain: p50=${fmtMs(lb.plain.latency.p50Ms)}, p95=${fmtMs(lb.plain.latency.p95Ms)}`,
          },
          {
            series: "Fast",
            value: lb.fast.latency.p50Ms,
            marker: lb.fast.latency.p95Ms,
            color: COLOR_FAST,
            tip: `${lb.label} Fast: p50=${fmtMs(lb.fast.latency.p50Ms)}, p95=${fmtMs(lb.fast.latency.p95Ms)}`,
          },
        ],
      })),
      ...report.writePath.map((wp) => ({
        label: wp.label.replace("save$ ", "save ").replace(" (+ _sa_* stamp)", ""),
        bars: [
          ...(wp.baseline
            ? [
                {
                  series: "Baseline",
                  value: wp.baseline.latency.p50Ms,
                  marker: wp.baseline.latency.p95Ms,
                  color: COLOR_BASE,
                  tip: `${wp.label} Baseline: p50=${fmtMs(wp.baseline.latency.p50Ms)}, p95=${fmtMs(wp.baseline.latency.p95Ms)}`,
                },
              ]
            : []),
          {
            series: "Plain",
            value: wp.plain.latency.p50Ms,
            marker: wp.plain.latency.p95Ms,
            color: COLOR_PLAIN,
            tip: `${wp.label} Plain: p50=${fmtMs(wp.plain.latency.p50Ms)}, p95=${fmtMs(wp.plain.latency.p95Ms)}`,
          },
          {
            series: "Fast",
            value: wp.fast.latency.p50Ms,
            marker: wp.fast.latency.p95Ms,
            color: COLOR_FAST,
            tip: `${wp.label} Fast: p50=${fmtMs(wp.fast.latency.p50Ms)}, p95=${fmtMs(wp.fast.latency.p95Ms)}`,
          },
        ],
      })),
    ],
  });

  // Chart 6: Warm Gateway Kept Stamps (S7)
  const churnThroughputSvg = renderGroupedBarSvg({
    width: 420,
    height: 270,
    yLabel: "Throughput (req/s)",
    formatY: (v) => fmtRate(v),
    legend: [
      { name: "Plain (rebuild)", color: COLOR_PLAIN },
      { name: "Fast (KeptCache)", color: COLOR_FAST },
    ],
    groups: report.cacheChurn.map((c) => ({
      label: `${c.churnPct}% Churn`,
      bars: [
        {
          series: "Plain",
          value: c.plain.latency.opsPerSec,
          color: COLOR_PLAIN,
          tip: `${c.label} Plain: ${fmtRate(c.plain.latency.opsPerSec)}, builds=${c.plain.domainBuilds}`,
        },
        {
          series: "Fast",
          value: c.fast.latency.opsPerSec,
          color: COLOR_FAST,
          tip: `${c.label} Fast: ${fmtRate(c.fast.latency.opsPerSec)}, builds=${c.fast.domainBuilds}, hitRate=${((c.fast.cacheHitRate ?? 0) * 100).toFixed(1)}%`,
        },
      ],
    })),
  });

  const churnBuildsSvg = renderGroupedBarSvg({
    width: 420,
    height: 270,
    yLabel: "Domain Directory Builds",
    formatY: (v) => fmtInt(v),
    legend: [
      { name: "Plain (rebuild)", color: COLOR_PLAIN },
      { name: "Fast (KeptCache)", color: COLOR_FAST },
    ],
    groups: report.cacheChurn.map((c) => ({
      label: `${c.churnPct}% Churn`,
      bars: [
        {
          series: "Plain",
          value: c.plain.domainBuilds ?? 0,
          color: COLOR_PLAIN,
          tip: `${c.label} Plain: ${c.plain.domainBuilds} domain builds across ${c.requests} requests`,
        },
        {
          series: "Fast",
          value: c.fast.domainBuilds ?? 0,
          color: COLOR_FAST,
          tip: `${c.label} Fast: ${c.fast.domainBuilds} domain builds (${((c.fast.cacheHitRate ?? 0) * 100).toFixed(1)}% hit rate)`,
        },
      ],
    })),
  });

  // Chart 7: Per-Optimisation Switch Ablation (S8)
  const ablationSvg = renderHorizontalBarsSvg({
    rows: [
      {
        label: "All Fast (reference)",
        sublabel: "all 7 switches enabled",
        value: report.switchAblation.allFast.latency.meanMs,
        display: `${fmtMs(report.switchAblation.allFast.latency.meanMs)} (${fmtInt(report.switchAblation.allFast.rowsScanned)} rows)`,
        color: COLOR_FAST,
        tip: `All Fast: mean=${fmtMs(report.switchAblation.allFast.latency.meanMs)}, rows=${report.switchAblation.allFast.rowsScanned}, builds=${report.switchAblation.allFast.domainBuilds}`,
      },
      ...report.switchAblation.disabled.map((d) => ({
        label: `Disable ${d.switchName}`,
        sublabel: d.theorem,
        value: d.latency.meanMs,
        display: `${fmtMs(d.latency.meanMs)} (${d.deltaMsVsAllFast >= 0 ? "+" : ""}${d.deltaPctVsAllFast.toFixed(0)}%, ${fmtInt(d.rowsScanned)} rows)`,
        color: d.deltaMsVsAllFast > 1 ? COLOR_PLAIN : COLOR_MID,
        tip: `switches.${d.switchName}=false (${d.leanModule} / ${d.theorem}): mean=${fmtMs(d.latency.meanMs)}, delta=${d.deltaMsVsAllFast >= 0 ? "+" : ""}${fmtMs(d.deltaMsVsAllFast)}, rows=${d.rowsScanned}, builds=${d.domainBuilds}`,
      })),
      {
        label: "All Plain (fastPath: false)",
        sublabel: "plain reference check",
        value: report.switchAblation.allPlain.latency.meanMs,
        display: `${fmtMs(report.switchAblation.allPlain.latency.meanMs)} (+${report.switchAblation.allPlain.deltaPctVsAllFast.toFixed(0)}%, ${fmtInt(report.switchAblation.allPlain.rowsScanned)} rows)`,
        color: "#ef4444",
        tip: `All Plain: mean=${fmtMs(report.switchAblation.allPlain.latency.meanMs)}, rows=${report.switchAblation.allPlain.rowsScanned}, builds=${report.switchAblation.allPlain.domainBuilds}`,
      },
    ],
  });

  const overallStatus: CheckStatus =
    report.summary.failed > 0 ? "fail" : report.summary.warned > 0 ? "warn" : "pass";

  const delayProfileRows = report.delayProfiles
    .map(
      (dp) => `<tr>
        <td><code>${esc(dp.name)}</code></td>
        <td>${esc(dp.label)}</td>
        <td>${dp.baseMs.load} / ${dp.baseMs.list} / ${dp.baseMs.save} / ${dp.baseMs.remove} ms</td>
        <td>${dp.perRowMs} ms/row</td>
        <td>&plusmn;${(dp.jitterMs / 2).toFixed(2)} ms</td>
        <td>${esc(dp.description)}</td>
      </tr>`,
    )
    .join("");

  const checkRows = report.checks
    .map(
      (c) => `<tr>
        <td>${statusBadge(c.status)}</td>
        <td><code>${esc(c.scenarioId)}</code></td>
        <td><strong>${esc(c.title)}</strong></td>
        <td><code>${esc(c.actual)}</code></td>
        <td><code>${esc(c.target)}</code></td>
        <td class="muted">${esc(c.detail)}</td>
      </tr>`,
    )
    .join("");

  const delaySweepTableRows = report.delaySweep
    .map(
      (p) => `<tr>
        <td><code>${esc(p.delayProfile)}</code></td>
        <td><code>${esc(p.operation)}</code></td>
        <td>${fmtMs(p.baseline.latency.p50Ms)} / ${fmtMs(p.baseline.latency.p95Ms)}</td>
        <td>${fmtMs(p.plain.latency.p50Ms)} / ${fmtMs(p.plain.latency.p95Ms)}</td>
        <td>${fmtMs(p.fast.latency.p50Ms)} / ${fmtMs(p.fast.latency.p95Ms)}</td>
        <td><strong>${(p.plain.latency.p50Ms / Math.max(p.fast.latency.p50Ms, 0.001)).toFixed(2)}x</strong></td>
        <td>${fmtInt(p.plain.store.rowsScanned)} &rarr; ${fmtInt(p.fast.store.rowsScanned)}</td>
      </tr>`,
    )
    .join("");

  const rawJsonEscaped = JSON.stringify(report).replaceAll("</script>", "<\\/script>");
  const repeatCmd = `npm run perf -- --profile ${report.meta.profile} --seed ${report.meta.seed}`;

  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>@seneca/access — Performance Validation Report (${esc(report.meta.profile)})</title>
<style>
  :root {
    --bg: #0b1120;
    --card: #111827;
    --card-border: #1f2937;
    --fg: #f1f5f9;
    --muted: #94a3b8;
    --grid: #1e293b;
    --accent: #10b981;
    --warn: #f59e0b;
    --fail: #ef4444;
    --code-bg: #0f172a;
  }
  @media (prefers-color-scheme: light) {
    :root {
      --bg: #f8fafc;
      --card: #ffffff;
      --card-border: #e2e8f0;
      --fg: #0f172a;
      --muted: #475569;
      --grid: #e2e8f0;
      --code-bg: #f1f5f9;
    }
  }
  * { box-sizing: border-box; }
  body {
    margin: 0;
    padding: 24px;
    background: var(--bg);
    color: var(--fg);
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Inter, sans-serif;
    line-height: 1.5;
  }
  .container { max-width: 1220px; margin: 0 auto; }
  header {
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: flex-start;
    gap: 16px;
    margin-bottom: 24px;
    padding-bottom: 18px;
    border-bottom: 1px solid var(--card-border);
  }
  h1 { margin: 0 0 6px 0; font-size: 1.65rem; letter-spacing: -0.02em; }
  h2 { margin: 0 0 8px 0; font-size: 1.15rem; }
  .subtitle { color: var(--muted); font-size: 0.92rem; margin: 0; }
  .meta-strip {
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    margin-top: 10px;
    font-size: 0.8rem;
    color: var(--muted);
  }
  .meta-chip {
    background: var(--code-bg);
    border: 1px solid var(--card-border);
    border-radius: 6px;
    padding: 3px 8px;
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
  }
  .btn {
    background: var(--accent);
    color: #04130c;
    border: none;
    border-radius: 8px;
    padding: 8px 14px;
    font-weight: 600;
    font-size: 0.85rem;
    cursor: pointer;
  }
  .btn:hover { filter: brightness(1.08); }
  .kpi-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(185px, 1fr));
    gap: 14px;
    margin-bottom: 24px;
  }
  .kpi {
    background: var(--card);
    border: 1px solid var(--card-border);
    border-radius: 12px;
    padding: 16px;
  }
  .kpi-label { font-size: 0.78rem; text-transform: uppercase; letter-spacing: 0.05em; color: var(--muted); }
  .kpi-value { font-size: 1.55rem; font-weight: 700; margin-top: 4px; }
  .kpi-sub { font-size: 0.78rem; color: var(--muted); margin-top: 3px; }
  .card {
    background: var(--card);
    border: 1px solid var(--card-border);
    border-radius: 12px;
    padding: 20px;
    margin-bottom: 20px;
  }
  .card-desc { color: var(--muted); font-size: 0.88rem; margin: 0 0 14px 0; }
  .two-col {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(420px, 1fr));
    gap: 18px;
  }
  .chart-svg { width: 100%; height: auto; display: block; }
  .bar-hover { transition: opacity 0.12s ease; cursor: pointer; }
  .bar-hover:hover { opacity: 0.82; }
  table {
    width: 100%;
    border-collapse: collapse;
    font-size: 0.86rem;
    margin-top: 10px;
  }
  th, td {
    text-align: left;
    padding: 9px 10px;
    border-bottom: 1px solid var(--card-border);
    vertical-align: top;
  }
  th { color: var(--muted); font-weight: 600; font-size: 0.78rem; text-transform: uppercase; letter-spacing: 0.04em; }
  code {
    background: var(--code-bg);
    padding: 2px 5px;
    border-radius: 4px;
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 0.82em;
  }
  .muted { color: var(--muted); }
  .badge {
    display: inline-block;
    padding: 2px 8px;
    border-radius: 999px;
    font-size: 0.72rem;
    font-weight: 700;
    letter-spacing: 0.04em;
  }
  .badge-pass { background: rgba(16,185,129,0.18); color: #10b981; }
  .badge-warn { background: rgba(245,158,11,0.18); color: #f59e0b; }
  .badge-fail { background: rgba(239,68,68,0.18); color: #ef4444; }
  .tabs { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 12px; }
  .tab-btn {
    background: var(--code-bg);
    color: var(--fg);
    border: 1px solid var(--card-border);
    border-radius: 8px;
    padding: 6px 12px;
    font-size: 0.82rem;
    cursor: pointer;
  }
  .tab-btn.active { background: var(--accent); color: #04130c; border-color: var(--accent); font-weight: 600; }
  .tab-panel { display: none; }
  .tab-panel.active { display: block; }
  #tooltip {
    position: fixed;
    pointer-events: none;
    background: #020617;
    color: #f8fafc;
    border: 1px solid #334155;
    padding: 7px 10px;
    border-radius: 7px;
    font-size: 0.78rem;
    max-width: 340px;
    box-shadow: 0 8px 24px rgba(0,0,0,0.35);
    opacity: 0;
    transition: opacity 0.1s ease;
    z-index: 9999;
  }
  footer {
    text-align: center;
    color: var(--muted);
    font-size: 0.8rem;
    margin-top: 28px;
  }
</style>
</head>
<body>
<div class="container">
  <header>
    <div>
      <h1>@seneca/access Performance Validation Report ${statusBadge(overallStatus)}</h1>
      <p class="subtitle">Seneca message flow rates &amp; entity operations (<code>seneca-mem-store</code> + <code>StoreDelaySimulator</code>)</p>
      <div class="meta-strip">
        <span class="meta-chip">engine: ${esc(report.meta.engine)}</span>
        <span class="meta-chip">profile: ${esc(report.meta.profile)}</span>
        <span class="meta-chip">seed: ${report.meta.seed}</span>
        <span class="meta-chip">node: ${esc(report.meta.nodeVersion)}</span>
        <span class="meta-chip">git: ${esc(report.meta.gitBranch)}@${esc(report.meta.gitSha)}</span>
        <span class="meta-chip">duration: ${(report.meta.durationMs / 1000).toFixed(1)}s</span>
      </div>
    </div>
    <div style="display:flex;flex-direction:column;align-items:flex-end;gap:8px;">
      <button class="btn" id="download-json">Download results.json</button>
      <span class="meta-chip">Repeat: ${esc(repeatCmd)}</span>
    </div>
  </header>

  <section class="kpi-grid">
    <div class="kpi">
      <div class="kpi-label">Validation Checks</div>
      <div class="kpi-value">${report.summary.passed}/${report.summary.totalChecks} Pass</div>
      <div class="kpi-sub">${report.summary.warned} warn &middot; ${report.summary.failed} fail</div>
    </div>
    <div class="kpi">
      <div class="kpi-label">Plain vs Fast Parity</div>
      <div class="kpi-value" style="color:${report.summary.parityPassed ? "#10b981" : "#ef4444"}">${report.summary.parityPassed ? "100% Exact" : "FAILED"}</div>
      <div class="kpi-sub">All 8 scenarios + 7 switches</div>
    </div>
    <div class="kpi">
      <div class="kpi-label">Peak Guarded Flow</div>
      <div class="kpi-value">${fmtRate(report.summary.peakFastMsgPerSec)}</div>
      <div class="kpi-sub">Seneca inward message rate</div>
    </div>
    <div class="kpi">
      <div class="kpi-label">Max list$ Speedup</div>
      <div class="kpi-value">${report.summary.maxListSpeedup.toFixed(1)}x</div>
      <div class="kpi-sub">Fast vs Plain reference check</div>
    </div>
    <div class="kpi">
      <div class="kpi-label">Max Scan Reduction</div>
      <div class="kpi-value">${report.summary.maxScanReduction.toFixed(1)}x</div>
      <div class="kpi-sub">Fewer store rows scanned</div>
    </div>
    <div class="kpi">
      <div class="kpi-label">Steady Cache Hit Rate</div>
      <div class="kpi-value">${(report.summary.steadyCacheHitRate * 100).toFixed(1)}%</div>
      <div class="kpi-sub">KeptAccessCache (0% churn)</div>
    </div>
  </section>

  <section class="card">
    <h2>Validation Assertions &amp; Parity Gates</h2>
    <p class="card-desc">Every fast path is verified byte-for-byte against the Lean plain reference check (<code>fastPath: false</code>) alongside scan-reduction, cache-reuse, and throughput budgets.</p>
    <table>
      <thead>
        <tr><th>Status</th><th>Scenario</th><th>Assertion</th><th>Actual</th><th>Target</th><th>Notes</th></tr>
      </thead>
      <tbody>${checkRows}</tbody>
    </table>
  </section>

  <section class="card">
    <h2>S1 — Seneca Message Flow Rates (<code>inward</code> Hook &amp; Concurrency)</h2>
    <p class="card-desc">Measures raw Seneca message throughput across unguarded passthrough, guarded allow, guarded deny (<code>AccessDeniedError</code>), and concurrent bursts (c=8, c=32).</p>
    ${msgFlowChart}
  </section>

  <section class="card">
    <h2>S3 — Multi-Tenant <code>list$</code> Scaling Curve (Dataset Size Sweep)</h2>
    <p class="card-desc">Sweeps total stored entities across 20 orgs &times; 10 projects under simulated store delay. Plain check scales linearly <code>O(N)</code> with full-table scans while Fast pushdown isolates only the actor's reachable tenant/project slice.</p>
    <div class="two-col">
      <div>${scalingLatChart}</div>
      <div>${scalingScanChart}</div>
    </div>
  </section>

  <section class="card">
    <h2>S4 — Simulated Store Delay Profile Sensitivity (<code>StoreDelaySimulator</code>)</h2>
    <p class="card-desc">Layers deterministic seeded latency onto <code>seneca-mem-store</code> via <code>this.prior</code> to compare CPU overhead against realistic LAN SQL, Cloud NoSQL, and high-latency I/O.</p>
    <div class="tabs">${delayTabButtons}</div>
    ${delayTabPanels}
    <details style="margin-top:14px;">
      <summary style="cursor:pointer;color:var(--muted);font-size:0.86rem;">Show Delay Profile Definitions &amp; Full Sweep Table</summary>
      <table>
        <thead><tr><th>Profile</th><th>Label</th><th>Base (load/list/save/rem)</th><th>Per-Row Scan</th><th>Jitter</th><th>Description</th></tr></thead>
        <tbody>${delayProfileRows}</tbody>
      </table>
      <table>
        <thead><tr><th>Delay Profile</th><th>Operation</th><th>Baseline p50/p95</th><th>Plain p50/p95</th><th>Fast p50/p95</th><th>Speedup</th><th>Rows Scanned</th></tr></thead>
        <tbody>${delaySweepTableRows}</tbody>
      </table>
    </details>
  </section>

  <section class="card">
    <h2>S5 — Special-Purpose Fields (<code>_sa_*</code>) &amp; K-Way Paged GSI (<code>skip=${kw.skip}, limit=${kw.limit}</code>)</h2>
    <p class="card-desc">Dataset: <code>N=${fmtInt(kw.datasetSize)}</code> tasks under <code>${esc(kw.delayProfile)}</code> delay. Compares Plain Full Scan vs Bounds Pushdown Only vs Special Fields (<code>_sa_org_project</code> + <code>_sa_not_secret</code>) + K-Way Ordered Merge.</p>
    <div class="two-col">
      <div>
        <h3 style="margin:0 0 6px 0;font-size:0.95rem;">Rows Scanned per <code>list$</code></h3>
        ${kwayScanSvg}
      </div>
      <div>
        <h3 style="margin:0 0 6px 0;font-size:0.95rem;">p50 Latency (ms)</h3>
        ${kwayLatSvg}
      </div>
    </div>
  </section>

  <section class="card">
    <h2>S2 &amp; S6 — Single-Entity <code>load$</code> (incl. Refused <code>null</code>) &amp; Write Path (<code>save$</code> / <code>remove$</code>)</h2>
    <p class="card-desc">Compares p50 (bar) and p95 (circle marker) latency across allowed load, cross-tenant refused <code>null</code>, secret exclusion, closed-kind note, save create (+ client-spoof overwrite), save update (stored+new check), frozen place-bound refusal, and remove.</p>
    ${loadWriteChart}
  </section>

  <section class="card">
    <h2>S7 — Warm-Process Gateway Caching (<code>KeptAccessCache</code> / <code>keptReachStamps</code>)</h2>
    <p class="card-desc">Measures throughput and domain rebuild counts across 0%, 5%, and 20% monotonic revision-stamp churn rates over a multi-hundred-user directory.</p>
    <div class="two-col">
      <div>${churnThroughputSvg}</div>
      <div>${churnBuildsSvg}</div>
    </div>
  </section>

  <section class="card">
    <h2>S8 — Per-Optimisation <code>switches.*</code> Ablation (Lean Theorem Traceability)</h2>
    <p class="card-desc">Disables each of the 7 Lean-proved switches individually from <code>fastPath: true</code> on a paginated multi-tenant workload, verifying 100% parity and isolating each layer's latency &amp; row-scan contribution.</p>
    ${ablationSvg}
  </section>

  <footer>
    Generated at ${esc(report.meta.generatedAt)} &middot; @seneca/access Performance Validation Suite (Lean &rarr; Aontu &rarr; TypeScript)
  </footer>
</div>

<div id="tooltip"></div>
<script id="perf-data" type="application/json">${rawJsonEscaped}</script>
<script>
(() => {
  const tip = document.getElementById("tooltip");
  document.addEventListener("mousemove", (e) => {
    const target = e.target && e.target.closest ? e.target.closest("[data-tip]") : null;
    if (!target) {
      tip.style.opacity = "0";
      return;
    }
    tip.textContent = target.getAttribute("data-tip") || "";
    tip.style.opacity = "1";
    const x = Math.min(window.innerWidth - 360, e.clientX + 14);
    const y = Math.max(12, e.clientY - 38);
    tip.style.left = x + "px";
    tip.style.top = y + "px";
  });
  document.querySelectorAll(".tab-btn").forEach((btn) => {
    btn.addEventListener("click", () => {
      const id = btn.getAttribute("data-tab");
      document.querySelectorAll(".tab-btn").forEach((b) => b.classList.remove("active"));
      document.querySelectorAll(".tab-panel").forEach((p) => p.classList.remove("active"));
      btn.classList.add("active");
      const panel = document.getElementById(id);
      if (panel) panel.classList.add("active");
    });
  });
  document.getElementById("download-json")?.addEventListener("click", () => {
    const text = document.getElementById("perf-data")?.textContent || "{}";
    const blob = new Blob([text], { type: "application/json" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = "seneca-access-perf-results.json";
    a.click();
    URL.revokeObjectURL(url);
  });
})();
</script>
</body>
</html>
`;
}

// Re-export DelayProfileName for convenience
export type { DelayProfileName };
