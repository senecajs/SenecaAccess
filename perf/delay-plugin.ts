// Standard Seneca store delay-simulation plugin (`StoreDelaySimulator`) layered
// via `this.prior` onto `sys:entity` right on top of `seneca-mem-store` (before
// `SenecaAccess`), plus a unified Seneca runtime factory.
//
// Zero custom database adapters: uses real `seneca` + `seneca-entity` +
// `seneca-mem-store` when installed (mandatory under `--require-seneca` / CI),
// with a Seneca-compatible in-process mem-store fallback for airgapped sandboxes.

import {
  SenecaAccess,
  type SenecaAccessOptions,
  type SenecaLike,
  type SenecaPriorHandler,
} from "../src/index.ts";
import {
  DELAY_PROFILES,
  createPrng,
  type DelayProfileName,
  type DelayProfileSpec,
  type StoreTelemetrySnapshot,
} from "./stats.ts";

export interface StoreDelayController {
  setProfile(profile: DelayProfileName | DelayProfileSpec): void;
  setEnabled(enabled: boolean): void;
  resetTelemetry(): void;
  snapshotTelemetry(): StoreTelemetrySnapshot;
  recordScannedRows(count: number): void;
  getObservedListFields(): readonly (readonly string[] | undefined)[];
}

export interface StoreDelayPluginOptions {
  readonly profile?: DelayProfileName | DelayProfileSpec;
  readonly seed?: number;
  readonly enabled?: boolean;
  /**
   * Candidate-row estimator modeling indexed store scans BEFORE post-filter/limit$:
   * returns the number of candidate rows examined for `(entityName, query)` (e.g.
   * partition size for indexed `_sa_org_project` / `org_id`, or full table size for unindexed queries).
   */
  readonly estimateCandidateRows?: (entityName: string, q: Record<string, unknown>) => number;
}

/**
 * Create a deterministic Seneca `this.prior` delay-simulation plugin + controller.
 * Mount directly AFTER `seneca-mem-store` and BEFORE `SenecaAccess`:
 *   `si.use(Entity).use(MemStore).use(delay.plugin).use(SenecaAccess, ...)`
 */
export function createStoreDelaySimulator(options?: StoreDelayPluginOptions): {
  readonly plugin: (this: SenecaLike) => { readonly name: string };
  readonly controller: StoreDelayController;
} {
  let currentProfile: DelayProfileSpec =
    typeof options?.profile === "string"
      ? DELAY_PROFILES[options.profile]
      : (options?.profile ?? DELAY_PROFILES.none);
  let enabled = options?.enabled ?? true;
  const seed = options?.seed ?? 20261228;
  let rand = createPrng(seed);

  let loadCalls = 0;
  let listCalls = 0;
  let saveCalls = 0;
  let removeCalls = 0;
  let rowsScanned = 0;
  let rowsReturned = 0;
  let simulatedDelayMs = 0;
  let observedListFields: (readonly string[] | undefined)[] = [];

  const computeDelayMs = (
    cmd: "load" | "list" | "save" | "remove",
    scannedRows: number,
  ): number => {
    if (!enabled) return 0;
    const base = currentProfile.baseMs[cmd];
    const scanPart = cmd === "list" ? scannedRows * currentProfile.perRowMs : 0;
    const jitter =
      currentProfile.jitterMs > 0 ? (rand() - 0.5) * currentProfile.jitterMs : 0;
    return Math.max(0, base + scanPart + jitter);
  };

  const scheduleReply = (
    delayMs: number,
    reply: (err: Error | null, res?: unknown) => void,
    err: Error | null,
    res: unknown,
  ): void => {
    if (delayMs <= 0) {
      reply(err, res);
      return;
    }
    simulatedDelayMs += delayMs;
    setTimeout(() => reply(err, res), delayMs);
  };

  const controller: StoreDelayController = {
    setProfile(profile) {
      currentProfile = typeof profile === "string" ? DELAY_PROFILES[profile] : profile;
      rand = createPrng(seed);
    },
    setEnabled(value) {
      enabled = value;
    },
    resetTelemetry() {
      loadCalls = 0;
      listCalls = 0;
      saveCalls = 0;
      removeCalls = 0;
      rowsScanned = 0;
      rowsReturned = 0;
      simulatedDelayMs = 0;
      observedListFields = [];
    },
    snapshotTelemetry(): StoreTelemetrySnapshot {
      return {
        loadCalls,
        listCalls,
        saveCalls,
        removeCalls,
        totalCalls: loadCalls + listCalls + saveCalls + removeCalls,
        rowsScanned,
        rowsReturned,
        simulatedDelayMs,
      };
    },
    recordScannedRows(count: number) {
      rowsScanned += count;
    },
    getObservedListFields() {
      return observedListFields;
    },
  };

  const estimateScannedForQuery = (
    msg: Record<string, unknown>,
    returnedCount: number,
  ): number => {
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    const name = typeof msg["name"] === "string" ? msg["name"] : "";
    if (options?.estimateCandidateRows !== undefined) {
      return Math.max(options.estimateCandidateRows(name, q), returnedCount);
    }
    return returnedCount;
  };

  function StoreDelayPlugin(this: SenecaLike): { readonly name: string } {
    for (const cmd of ["load", "list", "save", "remove"] as const) {
      this.add({ sys: "entity", cmd }, function (msg, reply) {
        if (cmd === "load") loadCalls++;
        else if (cmd === "list") {
          listCalls++;
          const q = (msg["q"] ?? {}) as Record<string, unknown>;
          const rawFields = q["fields$"];
          observedListFields.push(
            Array.isArray(rawFields) ? rawFields.map(String) : undefined,
          );
        } else if (cmd === "save") saveCalls++;
        else removeCalls++;

        const self = this;
        self.prior(msg, (err, res) => {
          if (err) {
            const d = computeDelayMs(cmd, 0);
            scheduleReply(d, reply, err, res);
            return;
          }
          let scanned = 1;
          if (cmd === "list") {
            const arr = Array.isArray(res) ? res : [];
            rowsReturned += arr.length;
            scanned = estimateScannedForQuery(msg, arr.length);
            rowsScanned += scanned;
          } else if (cmd === "load") {
            rowsScanned += 1;
            if (res !== null && res !== undefined) rowsReturned += 1;
          }
          const delayMs = computeDelayMs(cmd, scanned);
          scheduleReply(delayMs, reply, null, res);
        });
      });
    }

    this.add({ init: "store-delay-simulator" }, (_msg, reply) => reply(null));
    return { name: "store-delay-simulator" };
  }

  return { plugin: StoreDelayPlugin, controller };
}

// --- Unified Seneca + mem-store runtime (real Seneca plugins + offline fallback) ---

export interface PerfSenecaRuntime {
  readonly engine: "seneca+seneca-mem-store" | "in-process-mem-store";
  readonly delay: StoreDelayController;
  readonly seedEntity: (name: string, data: Record<string, unknown>) => Promise<Record<string, unknown>>;
  readonly loadEntity: (
    name: string,
    id: string,
    meta?: Record<string, unknown>,
  ) => Promise<Record<string, unknown> | null>;
  readonly listEntities: (
    name: string,
    q: Record<string, unknown>,
    meta?: Record<string, unknown>,
  ) => Promise<Record<string, unknown>[]>;
  readonly saveEntity: (
    name: string,
    data: Record<string, unknown>,
    meta?: Record<string, unknown>,
  ) => Promise<Record<string, unknown>>;
  readonly removeEntity: (
    name: string,
    id: string,
    meta?: Record<string, unknown>,
  ) => Promise<void>;
  readonly actMessage: (
    msg: Record<string, unknown>,
    meta?: Record<string, unknown>,
  ) => Promise<unknown>;
  readonly close: () => Promise<void>;
}

interface RealSenecaDeps {
  readonly Seneca: (opts?: Record<string, unknown>) => any;
  readonly Entity: unknown;
  readonly MemStore: unknown;
}

let cachedRealDeps: RealSenecaDeps | null | undefined;

export async function loadRealSenecaMemStoreDeps(): Promise<RealSenecaDeps | null> {
  if (cachedRealDeps !== undefined) return cachedRealDeps;
  try {
    const senecaMod = await import("seneca");
    const entityMod = await import("seneca-entity").catch(
      () => import("@seneca/entity" as string),
    );
    const memMod = await import("seneca-mem-store").catch(
      () => import("@seneca/mem-store" as string),
    );
    const rawSeneca = ((senecaMod.default ?? senecaMod) as unknown) as (
      opts?: Record<string, unknown>,
    ) => any;
    cachedRealDeps = {
      Seneca: (opts?: Record<string, unknown>) =>
        rawSeneca({
          legacy: false,
          log: "silent",
          debug: { undead: true },
          default_plugins: { "mem-store": false },
          ...(opts ?? {}),
        }),
      Entity: entityMod.default ?? entityMod,
      MemStore: memMod.default ?? memMod,
    };
    return cachedRealDeps;
  } catch {
    cachedRealDeps = null;
    return null;
  }
}

export interface CreatePerfRuntimeOptions {
  /** Omit `accessOptions` to create a raw `baseline` runtime without `SenecaAccess`. */
  readonly accessOptions?: Partial<SenecaAccessOptions>;
  readonly delayProfile?: DelayProfileName | DelayProfileSpec;
  readonly delaySeed?: number;
  readonly requireSeneca?: boolean;
  /** Optional custom non-entity Seneca message handlers mounted before `SenecaAccess`. */
  readonly extraActions?: readonly {
    readonly pattern: Record<string, unknown>;
    readonly handler: (msg: Record<string, unknown>) => unknown;
  }[];
  /** Optional dynamic seed bypass flag so seeding writes directly without access denials. */
  readonly onSeedingChange?: (seeding: boolean) => void;
}

interface CandidatePoolTracker {
  trackSave(entityName: string, row: Record<string, unknown>): void;
  trackRemove(entityName: string, id: string): void;
  estimateCandidates(entityName: string, q: Record<string, unknown>): number;
}

function createCandidatePoolTracker(): CandidatePoolTracker {
  const rowsByEntity = new Map<
    string,
    Map<string, { readonly org?: string; readonly orgProject?: string }>
  >();

  const getMap = (name: string) => {
    let m = rowsByEntity.get(name);
    if (!m) {
      m = new Map();
      rowsByEntity.set(name, m);
    }
    return m;
  };

  const countMatching = (
    name: string,
    field: "org" | "orgProject",
    values: readonly string[],
  ): number => {
    const m = rowsByEntity.get(name);
    if (!m) return 0;
    const target = new Set(values);
    let count = 0;
    for (const meta of m.values()) {
      const v = meta[field];
      if (v !== undefined && target.has(v)) count++;
    }
    return count;
  };

  return {
    trackSave(entityName, row) {
      const id = typeof row["id"] === "string" ? row["id"] : undefined;
      if (id === undefined) return;
      const org = typeof row["org_id"] === "string" ? row["org_id"] : undefined;
      const orgProject =
        typeof row["_sa_org_project"] === "string" ? row["_sa_org_project"] : undefined;
      getMap(entityName).set(id, {
        ...(org !== undefined ? { org } : {}),
        ...(orgProject !== undefined ? { orgProject } : {}),
      });
    },
    trackRemove(entityName, id) {
      rowsByEntity.get(entityName)?.delete(id);
    },
    estimateCandidates(entityName, q) {
      const total = rowsByEntity.get(entityName)?.size ?? 0;
      // Indexed lookup on `_sa_org_project` (composite GSI partition key)
      const op = q["_sa_org_project"];
      if (typeof op === "string") {
        return countMatching(entityName, "orgProject", [op]);
      }
      if (
        op !== null &&
        typeof op === "object" &&
        Array.isArray((op as Record<string, unknown>)["in$"])
      ) {
        const vals = ((op as Record<string, unknown>)["in$"] as unknown[]).map(String);
        return countMatching(entityName, "orgProject", vals);
      }
      // Indexed lookup on `org_id` (tenant partition key)
      const org = q["org_id"];
      if (typeof org === "string") {
        return countMatching(entityName, "org", [org]);
      }
      if (
        org !== null &&
        typeof org === "object" &&
        Array.isArray((org as Record<string, unknown>)["in$"])
      ) {
        const vals = ((org as Record<string, unknown>)["in$"] as unknown[]).map(String);
        return countMatching(entityName, "org", vals);
      }
      // Unindexed filter (e.g. arbitrary title) or unfiltered query scans the entire table
      return total;
    },
  };
}

/**
 * Create a complete Seneca + `seneca-mem-store` + `StoreDelaySimulator` (+ optional `SenecaAccess`)
 * runtime. Uses real `seneca` + `seneca-entity` + `seneca-mem-store` whenever installed.
 */
export async function createPerfSenecaRuntime(
  options: CreatePerfRuntimeOptions,
): Promise<PerfSenecaRuntime> {
  const realDeps = await loadRealSenecaMemStoreDeps();
  if (realDeps === null && options.requireSeneca === true) {
    throw new Error(
      "Real seneca / seneca-entity / seneca-mem-store packages are required (--require-seneca), but were not found. Run `npm install` first.",
    );
  }

  const tracker = createCandidatePoolTracker();
  const delaySim = createStoreDelaySimulator({
    ...(options.delayProfile !== undefined ? { profile: options.delayProfile } : {}),
    ...(options.delaySeed !== undefined ? { seed: options.delaySeed } : {}),
    estimateCandidateRows: (name, q) => tracker.estimateCandidates(name, q),
  });

  if (realDeps !== null) {
    return await createRealSenecaRuntime(realDeps, delaySim, tracker, options);
  }
  return createInProcessSenecaRuntime(delaySim, tracker, options);
}

async function createRealSenecaRuntime(
  deps: RealSenecaDeps,
  delaySim: ReturnType<typeof createStoreDelaySimulator>,
  tracker: CandidatePoolTracker,
  options: CreatePerfRuntimeOptions,
): Promise<PerfSenecaRuntime> {
  const si = deps
    .Seneca()
    .use(deps.Entity, { mem_store: false })
    .use(deps.MemStore);

  // Mount non-entity message actions (e.g. report:run, ping:ok)
  for (const act of options.extraActions ?? []) {
    si.add(act.pattern, (msg: Record<string, unknown>, reply: (e: Error | null, r?: unknown) => void) => {
      try {
        reply(null, act.handler(msg));
      } catch (err) {
        reply(err instanceof Error ? err : new Error(String(err)));
      }
    });
  }

  // Layer the delay simulator directly onto mem-store via `this.prior`
  si.use(delaySim.plugin);

  // Layer SenecaAccess on top of the delay simulator via `this.prior`
  if (options.accessOptions !== undefined) {
    si.use(SenecaAccess, options.accessOptions);
  }

  await si.ready();

  const withMeta = (meta?: Record<string, unknown>): any =>
    meta !== undefined ? si.delegate(undefined, { custom: meta }) : si;

  const toPlain = (ent: any): Record<string, unknown> => {
    if (ent === null || ent === undefined) return {};
    if (typeof ent.data$ === "function") return ent.data$(false);
    return { ...ent };
  };

  return {
    engine: "seneca+seneca-mem-store",
    delay: delaySim.controller,
    async seedEntity(name, data) {
      delaySim.controller.setEnabled(false);
      options.onSeedingChange?.(true);
      try {
        const saved = await new Promise<any>((resolve, reject) => {
          withMeta({ seeding: true })
            .make(name, data)
            .save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res)));
        });
        const plain = toPlain(saved);
        tracker.trackSave(name, plain);
        return plain;
      } finally {
        options.onSeedingChange?.(false);
        delaySim.controller.setEnabled(true);
      }
    },
    async loadEntity(name, id, meta) {
      const res = await new Promise<any>((resolve, reject) => {
        withMeta(meta)
          .make(name)
          .load$(id, (err: Error | null, loaded: any) => (err ? reject(err) : resolve(loaded)));
      });
      return res === null || res === undefined ? null : toPlain(res);
    },
    async listEntities(name, q, meta) {
      const res = await new Promise<any[]>((resolve, reject) => {
        withMeta(meta)
          .make(name)
          .list$(q, (err: Error | null, list: any[]) => (err ? reject(err) : resolve(list)));
      });
      return Array.isArray(res) ? res.map(toPlain) : [];
    },
    async saveEntity(name, data, meta) {
      const res = await new Promise<any>((resolve, reject) => {
        withMeta(meta)
          .make(name, data)
          .save$((err: Error | null, saved: any) => (err ? reject(err) : resolve(saved)));
      });
      const plain = toPlain(res);
      tracker.trackSave(name, plain);
      return plain;
    },
    async removeEntity(name, id, meta) {
      await new Promise<void>((resolve, reject) => {
        withMeta(meta)
          .make(name)
          .remove$(id, (err: Error | null) => (err ? reject(err) : resolve()));
      });
      tracker.trackRemove(name, id);
    },
    async actMessage(msg, meta) {
      return await new Promise<unknown>((resolve, reject) => {
        withMeta(meta).act(msg, (err: Error | null, res: unknown) =>
          err ? reject(err) : resolve(res),
        );
      });
    },
    async close() {
      await new Promise<void>((resolve, reject) => {
        si.close((err: Error | null) => (err ? reject(err) : resolve()));
      });
    },
  };
}

// --- In-process Seneca-compatible mem-store runtime (for offline sandboxes) ---

function createInProcessSenecaRuntime(
  delaySim: ReturnType<typeof createStoreDelaySimulator>,
  tracker: CandidatePoolTracker,
  options: CreatePerfRuntimeOptions,
): PerfSenecaRuntime {
  const tables = new Map<string, Map<string, Record<string, unknown>>>();
  // Optional secondary indexes on `_sa_org_project` and `org_id` mirroring an indexed mem-store.
  const idxOrgProject = new Map<string, Map<string, Set<string>>>();
  const idxOrg = new Map<string, Map<string, Set<string>>>();
  let autoIdSeq = 1;

  const getTable = (name: string): Map<string, Record<string, unknown>> => {
    let tbl = tables.get(name);
    if (!tbl) {
      tbl = new Map();
      tables.set(name, tbl);
    }
    return tbl;
  };

  const indexRow = (name: string, id: string, row: Record<string, unknown>) => {
    const op = row["_sa_org_project"];
    if (typeof op === "string") {
      let byName = idxOrgProject.get(name);
      if (!byName) {
        byName = new Map();
        idxOrgProject.set(name, byName);
      }
      let ids = byName.get(op);
      if (!ids) {
        ids = new Set();
        byName.set(op, ids);
      }
      ids.add(id);
    }
    const org = row["org_id"];
    if (typeof org === "string") {
      let byName = idxOrg.get(name);
      if (!byName) {
        byName = new Map();
        idxOrg.set(name, byName);
      }
      let ids = byName.get(org);
      if (!ids) {
        ids = new Set();
        byName.set(org, ids);
      }
      ids.add(id);
    }
  };

  const unindexRow = (name: string, id: string, row: Record<string, unknown> | undefined) => {
    if (!row) return;
    const op = row["_sa_org_project"];
    if (typeof op === "string") idxOrgProject.get(name)?.get(op)?.delete(id);
    const org = row["org_id"];
    if (typeof org === "string") idxOrg.get(name)?.get(org)?.delete(id);
  };

  const matchQuery = (row: Record<string, unknown>, q: Record<string, unknown>): boolean => {
    for (const [k, v] of Object.entries(q)) {
      if (k.endsWith("$")) continue;
      if (v !== null && typeof v === "object" && !Array.isArray(v)) {
        const ops = v as Record<string, unknown>;
        if ("in$" in ops && Array.isArray(ops["in$"])) {
          if (!ops["in$"].includes(row[k])) return false;
        }
        if ("nin$" in ops && Array.isArray(ops["nin$"])) {
          if (ops["nin$"].includes(row[k])) return false;
        }
        if ("ne$" in ops) {
          if (row[k] === ops["ne$"]) return false;
        }
        continue;
      }
      if (row[k] !== v) return false;
    }
    return true;
  };

  const sortRows = (
    rows: Record<string, unknown>[],
    sortSpec: unknown,
  ): Record<string, unknown>[] => {
    if (sortSpec === null || typeof sortSpec !== "object") return rows;
    const entries = Object.entries(sortSpec as Record<string, unknown>);
    if (entries.length === 0) return rows;
    return [...rows].sort((a, b) => {
      for (const [field, dir] of entries) {
        const av = a[field];
        const bv = b[field];
        if (av === bv) continue;
        const mult = Number(dir) < 0 ? -1 : 1;
        if (typeof av === "number" && typeof bv === "number") return (av - bv) * mult;
        return String(av ?? "").localeCompare(String(bv ?? "")) * mult;
      }
      return 0;
    });
  };

  const projectRow = (
    row: Record<string, unknown>,
    fieldsSpec: unknown,
  ): Record<string, unknown> => {
    if (!Array.isArray(fieldsSpec) || fieldsSpec.length === 0) return { ...row };
    const out: Record<string, unknown> = {};
    if (row["id"] !== undefined) out["id"] = row["id"];
    for (const f of fieldsSpec) {
      if (typeof f === "string" && f in row) out[f] = row[f];
    }
    return out;
  };

  type InwardHook = NonNullable<SenecaLike["inward"]> extends (hook: infer H) => unknown ? H : never;
  const handlers = new Map<string, SenecaPriorHandler[]>();
  const inwardHooks: InwardHook[] = [];

  const patKey = (pat: string | Record<string, unknown>): string => {
    if (typeof pat === "string") return pat;
    return Object.keys(pat)
      .sort()
      .map((k) => `${k}:${String(pat[k])}`)
      .join(",");
  };

  const registerBase = (pat: Record<string, unknown>, fn: SenecaPriorHandler) => {
    const key = patKey(pat);
    const stack = handlers.get(key) ?? [];
    stack.push(fn);
    handlers.set(key, stack);
  };

  // Base mem-store handlers
  registerBase({ sys: "entity", cmd: "load" }, (msg, reply) => {
    const name = String(msg["name"] ?? "");
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    const tbl = getTable(name);
    if (typeof q["id"] === "string") {
      const found = tbl.get(q["id"]);
      return reply(null, found ? projectRow(found, q["fields$"]) : null);
    }
    for (const row of tbl.values()) {
      if (matchQuery(row, q)) {
        return reply(null, projectRow(row, q["fields$"]));
      }
    }
    return reply(null, null);
  });

  registerBase({ sys: "entity", cmd: "list" }, (msg, reply) => {
    const name = String(msg["name"] ?? "");
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    const tbl = getTable(name);
    let candidates: Record<string, unknown>[];

    if (typeof q["_sa_org_project"] === "string") {
      const ids = idxOrgProject.get(name)?.get(q["_sa_org_project"]);
      candidates = [];
      if (ids) {
        for (const id of ids) {
          const r = tbl.get(id);
          if (r) candidates.push(r);
        }
      }
    } else if (
      q["_sa_org_project"] !== null &&
      typeof q["_sa_org_project"] === "object" &&
      Array.isArray((q["_sa_org_project"] as Record<string, unknown>)["in$"])
    ) {
      candidates = [];
      const vals = (q["_sa_org_project"] as Record<string, unknown>)["in$"] as unknown[];
      for (const v of vals) {
        const ids = idxOrgProject.get(name)?.get(String(v));
        if (!ids) continue;
        for (const id of ids) {
          const r = tbl.get(id);
          if (r) candidates.push(r);
        }
      }
    } else if (typeof q["org_id"] === "string") {
      const ids = idxOrg.get(name)?.get(q["org_id"]);
      candidates = [];
      if (ids) {
        for (const id of ids) {
          const r = tbl.get(id);
          if (r) candidates.push(r);
        }
      }
    } else {
      candidates = [...tbl.values()];
    }

    let matched = candidates.filter((r) => matchQuery(r, q));
    if (q["sort$"] !== undefined) {
      matched = sortRows(matched, q["sort$"]);
    }
    const skip = typeof q["skip$"] === "number" && q["skip$"] > 0 ? q["skip$"] : 0;
    const limit = typeof q["limit$"] === "number" && q["limit$"] >= 0 ? q["limit$"] : undefined;
    const sliced = limit !== undefined ? matched.slice(skip, skip + limit) : matched.slice(skip);
    return reply(null, sliced.map((r) => projectRow(r, q["fields$"])));
  });

  registerBase({ sys: "entity", cmd: "save" }, (msg, reply) => {
    const name = String(msg["name"] ?? "");
    const rawEnt = (msg["ent"] ?? {}) as Record<string, unknown>;
    const tbl = getTable(name);
    const id =
      typeof rawEnt["id"] === "string" && rawEnt["id"].length > 0
        ? rawEnt["id"]
        : typeof rawEnt["id$"] === "string" && rawEnt["id$"].length > 0
          ? rawEnt["id$"]
          : `ent_${String(autoIdSeq++).padStart(6, "0")}`;
    const prev = tbl.get(id);
    unindexRow(name, id, prev);
    const clean: Record<string, unknown> = { ...(prev ?? {}), id };
    for (const [k, v] of Object.entries(rawEnt)) {
      if (k.endsWith("$")) continue;
      clean[k] = v;
    }
    tbl.set(id, clean);
    indexRow(name, id, clean);
    tracker.trackSave(name, clean);
    return reply(null, { ...clean });
  });

  registerBase({ sys: "entity", cmd: "remove" }, (msg, reply) => {
    const name = String(msg["name"] ?? "");
    const q = (msg["q"] ?? {}) as Record<string, unknown>;
    const tbl = getTable(name);
    if (typeof q["id"] === "string") {
      const prev = tbl.get(q["id"]);
      unindexRow(name, q["id"], prev);
      tbl.delete(q["id"]);
      tracker.trackRemove(name, q["id"]);
      return reply(null, null);
    }
    for (const [id, row] of tbl.entries()) {
      if (matchQuery(row, q)) {
        unindexRow(name, id, row);
        tbl.delete(id);
        tracker.trackRemove(name, id);
        break;
      }
    }
    return reply(null, null);
  });

  // Mount extra non-entity actions
  const extraActionKeys: { readonly pattern: Record<string, unknown>; readonly key: string }[] = [];
  for (const act of options.extraActions ?? []) {
    const key = patKey(act.pattern);
    extraActionKeys.push({ pattern: act.pattern, key });
    registerBase(act.pattern, (msg, reply) => {
      try {
        reply(null, act.handler(msg));
      } catch (err) {
        reply(err instanceof Error ? err : new Error(String(err)));
      }
    });
  }

  const dispatchWithStack = (
    stack: SenecaPriorHandler[],
    idx: number,
    msg: Record<string, unknown>,
    reply: (err: Error | null, res?: unknown) => void,
  ): void => {
    const fn = stack[idx];
    if (!fn) {
      reply(new Error("No matching action handler"));
      return;
    }
    // Create a per-invocation bound `this` so concurrent async operations never collide on prior index!
    const invocationSelf: SenecaLike = {
      add: seneca.add,
      ...(seneca.inward !== undefined ? { inward: seneca.inward } : {}),
      ...(seneca.act !== undefined ? { act: seneca.act } : {}),
      prior(nextMsg, nextReply) {
        dispatchWithStack(stack, idx - 1, nextMsg, nextReply);
      },
    };
    fn.call(invocationSelf, msg, reply);
  };

  const resolveStack = (msg: Record<string, unknown>): SenecaPriorHandler[] | undefined => {
    if (msg["sys"] === "entity" && typeof msg["cmd"] === "string") {
      return handlers.get(patKey({ sys: "entity", cmd: msg["cmd"] }));
    }
    if (msg["sys"] === "access" && typeof msg["cmd"] === "string") {
      return handlers.get(patKey({ sys: "access", cmd: msg["cmd"] }));
    }
    for (const entry of extraActionKeys) {
      let ok = true;
      for (const [k, v] of Object.entries(entry.pattern)) {
        if (msg[k] !== v) {
          ok = false;
          break;
        }
      }
      if (ok) return handlers.get(entry.key);
    }
    return undefined;
  };

  const seneca: SenecaLike = {
    add(pat, fn) {
      const key = patKey(pat);
      const stack = handlers.get(key) ?? [];
      stack.push(fn);
      handlers.set(key, stack);
      return this;
    },
    inward(hook) {
      inwardHooks.push(hook);
      return this;
    },
    prior(_msg, reply) {
      reply(new Error("prior() must be called inside an action handler"));
    },
    act(msg, reply) {
      const meta = (msg["meta$"] ?? {}) as Record<string, unknown>;
      const spec = {
        ctx: { seneca } as Record<string, unknown>,
        data: {
          msg,
          meta,
          reply,
        },
      };
      for (const hook of inwardHooks) {
        const res = hook(spec) as
          | { readonly op?: string; readonly out?: { readonly kind?: string; readonly error?: unknown; readonly result?: unknown } }
          | undefined;
        if (res?.op === "stop") {
          if (res.out?.kind === "error") {
            const err =
              res.out.error instanceof Error
                ? res.out.error
                : new Error(String(res.out.error ?? "inward_stopped"));
            spec.data.reply(err);
          } else {
            spec.data.reply(null, res.out?.result);
          }
          return;
        }
      }
      const stack = resolveStack(spec.data.msg);
      if (!stack) {
        spec.data.reply(new Error(`No handler for message: ${JSON.stringify(spec.data.msg)}`));
        return;
      }
      dispatchWithStack(stack, stack.length - 1, spec.data.msg, spec.data.reply);
    },
  };

  // Mount delay plugin, then optional SenecaAccess
  delaySim.plugin.call(seneca);
  if (options.accessOptions !== undefined) {
    SenecaAccess.call(seneca, options.accessOptions);
  }

  const actAsync = (msg: Record<string, unknown>): Promise<any> =>
    new Promise((resolve, reject) => {
      seneca.act!(msg, (err, res) => {
        if (err) reject(err);
        else resolve(res);
      });
    });

  return {
    engine: "in-process-mem-store",
    delay: delaySim.controller,
    async seedEntity(name, data) {
      delaySim.controller.setEnabled(false);
      options.onSeedingChange?.(true);
      try {
        return (await actAsync({
          sys: "entity",
          cmd: "save",
          name,
          ent: { ...data },
          meta$: { custom: { seeding: true } },
        })) as Record<string, unknown>;
      } finally {
        options.onSeedingChange?.(false);
        delaySim.controller.setEnabled(true);
      }
    },
    async loadEntity(name, id, meta) {
      const res = await actAsync({
        sys: "entity",
        cmd: "load",
        name,
        q: { id },
        ...(meta !== undefined ? { meta$: { custom: meta } } : {}),
      });
      return res === null || res === undefined ? null : (res as Record<string, unknown>);
    },
    async listEntities(name, q, meta) {
      const res = await actAsync({
        sys: "entity",
        cmd: "list",
        name,
        q,
        ...(meta !== undefined ? { meta$: { custom: meta } } : {}),
      });
      return Array.isArray(res) ? (res as Record<string, unknown>[]) : [];
    },
    async saveEntity(name, data, meta) {
      return (await actAsync({
        sys: "entity",
        cmd: "save",
        name,
        ent: { ...data },
        ...(meta !== undefined ? { meta$: { custom: meta } } : {}),
      })) as Record<string, unknown>;
    },
    async removeEntity(name, id, meta) {
      await actAsync({
        sys: "entity",
        cmd: "remove",
        name,
        q: { id },
        ...(meta !== undefined ? { meta$: { custom: meta } } : {}),
      });
    },
    async actMessage(msg, meta) {
      return await actAsync({
        ...msg,
        ...(meta !== undefined ? { meta$: { custom: meta } } : {}),
      });
    },
    async close() {
      tables.clear();
      idxOrgProject.clear();
      idxOrg.clear();
    },
  };
}
