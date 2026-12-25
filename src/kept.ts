// Kept copies, immutable policy versions, revision-stamp histories, and
// congruence cache keys mirroring spec/SenecaAccess/Kept.lean and
// spec/SenecaAccess/SpecialFields.lean (`Mirror.synced_of_history_unchanged`).
//
// Theorem citations (OPTIMISATION_MANIFEST.keptReachStamps):
//   - Directory.allowsEntityIn_congr_owned, Directory.allowsMessageIn_congr_owned
//   - Directory.allowsEntityBounded_congr_owned, Directory.allowsOperationBounded_congr_owned
//   - Directory.visibleBounded_congr_owned, Directory.allowsMessageBounded_congr_owned
//   - Directory.allowsSave_congr_owned, Directory.covers_of_keptCopy
//   - Directory.boundsFor_congr_bound, Directory.allowsEntityBounded_congr_bound
//   - Directory.allowsMessageBounded_congr_bound
//   - Directory.allowsEntityBounded_of_kept, Directory.allowsOperationBounded_of_kept
//   - Directory.visibleBounded_of_kept, Directory.allowsMessageBounded_of_kept
//   - Directory.allowsSave_of_kept
//   - Directory.inForce_congr_completed, Directory.inForceMessage_congr_completed
//   - Kept.Versions.Fixed.refl, Kept.Versions.Fixed.trans, Kept.Versions.Fixed.current_eq
//   - Kept.History.stored_map, Kept.History.Rises.counted_le, Kept.History.holds_of_numbered
//   - Kept.History.Holds.earlier, Kept.History.stored_eq_of_holds
//   - Kept.History.exists_stored_eq_of_holds, Kept.History.written_le_of_age
//   - Kept.covers_of_stamped, Kept.freshFor_of_stamped
//   - Mirror.synced_of_history_unchanged

import { entityPlaces, placesOf, type Identification, type Limits } from "./bounds.ts";
import { completed, completedFor, type EntityKind } from "./context.ts";
import { ownershipKeys } from "./fast-check.ts";
import type { Policy } from "./policy.ts";
import {
  ACTOR_MAP_ACTORS,
  DIRECTORY_KNOWN_ACTORS,
  NOTHING,
  covers,
  keptCopy,
  reachActors,
  scopeEq,
  withMemberships,
  type Actor,
  type Directory,
  type Kinds,
  type Scope,
} from "./reach.ts";
import { valueTag } from "./special-fields.ts";
import { valuesEqual, type AccessValue, type Pattern, type Permission, type Query } from "./value.ts";

// --- Canonical key & structural equality helpers ---

/** Canonical, injection-safe cache key for an `Actor` (distinguishes typed IDs like `1` vs `"1"`). */
export function actorCacheKey(a: Actor): string {
  return JSON.stringify([a.kind, valueTag(a.id)]);
}

function patternEq(a: Pattern, b: Pattern): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    const [ak, av] = a[i]!;
    const [bk, bv] = b[i]!;
    if (ak !== bk || !valuesEqual(av, bv)) return false;
  }
  return true;
}

function permissionEq(a: Permission, b: Permission): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (!patternEq(a[i]!, b[i]!)) return false;
  }
  return true;
}

/** Structural equality of two `Policy` ASTs. */
export function policiesEqual(a: Policy, b: Policy): boolean {
  if (a === b) return true;
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "grant":
      return permissionEq(a.permission, (b as Extract<Policy, { kind: "grant" }>).permission);
    case "union": {
      const bu = b as Extract<Policy, { kind: "union" }>;
      return policiesEqual(a.first, bu.first) && policiesEqual(a.second, bu.second);
    }
    case "excluding": {
      const be = b as Extract<Policy, { kind: "excluding" }>;
      return policiesEqual(a.base, be.base) && permissionEq(a.excluded, be.excluded);
    }
  }
}

// --- A. Immutable Policy Versions (`Kept.Versions`) ---

/** `Kept.Versions` (`Kept.lean`): append-only numbered versions with a current `head` pointer. */
export interface PolicyVersions<T> {
  readonly version: (num: number) => T | undefined;
  readonly head: number | undefined;
}

/** `Kept.Versions.current`: resolve `head` through `version`. */
export function currentVersion<T>(store: PolicyVersions<T>): T | undefined {
  if (store.head === undefined) return undefined;
  return store.version(store.head);
}

/**
 * `Kept.Versions.Fixed` (`Kept.lean`): every version present in `earlier` across `numbers`
 * remains identically present in `later` (append-only / immutable versions).
 */
export function isVersionsFixed<T>(
  earlier: PolicyVersions<T>,
  later: PolicyVersions<T>,
  numbers: readonly number[],
  eq: (a: T, b: T) => boolean = Object.is,
): boolean {
  for (const n of numbers) {
    const prev = earlier.version(n);
    if (prev === undefined) continue;
    const next = later.version(n);
    if (next === undefined || !eq(prev, next)) {
      return false;
    }
  }
  return true;
}

/**
 * Runtime cache for immutable policy versions (`Kept.Versions.Fixed.current_eq`).
 * Once `(scopeKey, versionNumber) -> value` is written, that version entry is permanently
 * valid and only the current `head` pointer needs freshness verification.
 */
export class ImmutableVersionCache<T> {
  private readonly entries = new Map<string, T>();
  private readonly maxEntries: number;

  constructor(maxEntries = 10_000) {
    this.maxEntries = Math.max(1, maxEntries);
  }

  private keyOf(scopeKey: string, versionNumber: number): string {
    return JSON.stringify([scopeKey, versionNumber]);
  }

  get(scopeKey: string, versionNumber: number): T | undefined {
    return this.entries.get(this.keyOf(scopeKey, versionNumber));
  }

  getOrLoad(
    scopeKey: string,
    store: PolicyVersions<T>,
  ): T | undefined {
    const head = store.head;
    if (head === undefined || !Number.isSafeInteger(head) || head < 0) {
      return undefined;
    }
    const k = this.keyOf(scopeKey, head);
    const cached = this.entries.get(k);
    if (cached !== undefined) {
      return cached;
    }
    const loaded = store.version(head);
    if (loaded === undefined) {
      return undefined;
    }
    if (this.entries.size >= this.maxEntries) {
      const oldest = this.entries.keys().next().value;
      if (oldest !== undefined) this.entries.delete(oldest);
    }
    this.entries.set(k, loaded);
    return loaded;
  }

  get size(): number {
    return this.entries.size;
  }

  clear(): void {
    this.entries.clear();
  }
}

// --- B. Revision Stamp History Model (`Kept.History`) ---

/** `Kept.History` (`Kept.lean`): states after `k` changes, writes at moment `t`, counted at moment `t`. */
export interface StampHistory<T> {
  readonly states: (changes: number) => T;
  readonly written: (moment: number) => number;
  readonly counted: (moment: number) => number;
}

/** `Kept.History.stored`: state returned by a fresh read at `moment`. */
export function historyStored<T>(history: StampHistory<T>, moment: number): T {
  return history.states(history.written(moment));
}

/** `Kept.History.map` (`Kept.History.stored_map`): project state while sharing revision counters. */
export function mapHistory<A, B>(
  part: (state: A) => B,
  history: StampHistory<A>,
): StampHistory<B> {
  return {
    states: (k) => part(history.states(k)),
    written: history.written,
    counted: history.counted,
  };
}

/** `Kept.History.Holds`: copy read at `read` holds every change counted by a stamp at `moment`. */
export function historyHolds<T>(
  history: StampHistory<T>,
  read: number,
  moment: number,
): boolean {
  return history.counted(moment) <= history.written(read);
}

/** `Kept.History.DataFirst`: writer stores data BEFORE bumping the revision counter (`counted <= written`). */
export function isDataFirst<T>(
  history: StampHistory<T>,
  moments: readonly number[],
): boolean {
  return moments.every((t) => history.counted(t) <= history.written(t));
}

/** `Kept.History.NeverBack`: `written` is monotonically non-decreasing across `moments`. */
export function isNeverBack<T>(
  history: StampHistory<T>,
  moments: readonly number[],
): boolean {
  for (const e of moments) {
    for (const l of moments) {
      if (e <= l && history.written(e) > history.written(l)) return false;
    }
  }
  return true;
}

/** `Kept.History.NeverFalls`: `counted` is monotonically non-decreasing across `moments`. */
export function isNeverFalls<T>(
  history: StampHistory<T>,
  moments: readonly number[],
): boolean {
  for (const e of moments) {
    for (const l of moments) {
      if (e <= l && history.counted(e) > history.counted(l)) return false;
    }
  }
  return true;
}

/** `Kept.History.Rises`: observable revision stamp strictly increases whenever `counted` increases. */
export function isHistoryRises<T>(
  history: StampHistory<T>,
  numberFn: (moment: number) => number,
  moments: readonly number[],
): boolean {
  for (const e of moments) {
    for (const l of moments) {
      if (e <= l && history.counted(e) < history.counted(l)) {
        if (!(numberFn(e) < numberFn(l))) return false;
      }
    }
  }
  return true;
}

/**
 * `Kept.History.Unchanged`: every change index between `counted(moment)` and `written(use)`
 * produces the same state as `written(use)`.
 */
export function isHistoryUnchanged<T>(
  history: StampHistory<T>,
  moment: number,
  use: number,
  eq: (a: T, b: T) => boolean = Object.is,
): boolean {
  const start = history.counted(moment);
  const end = history.written(use);
  const target = history.states(end);
  for (let c = start; c <= end; c++) {
    if (!eq(history.states(c), target)) return false;
  }
  return true;
}

/**
 * `Kept.History.written_le_of_age`: when `use <= read + age` under `NeverBack`,
 * a kept copy read at `read` holds at least `written(max(0, use - age))`.
 */
export function writtenLeOfAge<T>(
  history: StampHistory<T>,
  read: number,
  use: number,
  age: number,
): boolean {
  const cutoff = Math.max(0, use - Math.max(0, age));
  return history.written(cutoff) <= history.written(read);
}

// --- C. Kept Records & FreshFor (`Directory.FreshFor`, `Kept.Records`) ---

/** `Kept.Records` (`Kept.lean`): actor scope lookup and owned-policy map. */
export interface KeptRecords {
  readonly scope: (actor: Actor) => Scope | undefined;
  readonly owned: (actor: Actor) => Policy;
}

/**
 * Build a faithful kept directory for `user` (`Directory.covers_of_keptCopy`,
 * `Directory.keptCopy`) retaining only the membership edges reachable from `user`.
 */
export function buildKeptDirectory(dir: Directory, user: Actor): Directory {
  return withMemberships(dir, keptCopy(dir.memberships, user));
}

function optScopeEq(a: Scope | undefined, b: Scope | undefined): boolean {
  if (a === undefined && b === undefined) return true;
  if (a === undefined || b === undefined) return false;
  return scopeEq(a, b);
}

/**
 * `Directory.FreshFor` (`Kept.lean`): checks all three freshness fields over `allActors`:
 * 1. `sameScope`: `other.scope(a)` matches `dir.scope(a)` for every actor in `allActors`
 * 2. `covers`: `covers(dir, user, other.memberships)`
 * 3. `samePolicies`: `kept(a)` equals `owned(a)` for every actor reached by `user` in `dir`.
 */
export function isFreshFor(
  dir: Directory,
  owned: (actor: Actor) => Policy,
  user: Actor,
  other: Directory,
  kept: (actor: Actor) => Policy,
  allActors: readonly Actor[],
): boolean {
  for (const a of allActors) {
    if (!optScopeEq(other.scope(a), dir.scope(a))) {
      return false;
    }
  }
  if (!covers(dir, user, other.memberships)) {
    return false;
  }
  for (const reached of reachActors(dir, user)) {
    if (!policiesEqual(kept(reached), owned(reached))) {
      return false;
    }
  }
  return true;
}

// --- D. Kept Congruence Cache Keys (`Directory.inForce_congr_completed`, `boundsFor_congr_bound`) ---

function encodeOptAccessValue(v: AccessValue | undefined): string {
  return v === undefined ? "none" : `some:${valueTag(v)}`;
}

/**
 * Canonical cache key for `dir.inForce(kinds, user, context, entityKind, entity)`
 * (`Directory.inForce_congr_completed`): depends ONLY on `user`, the chosen-kind pairs
 * of `completed(dir, context)`, and the entity's `ownershipKeys(kinds, entityKind)` values!
 */
export function inForceEntityCacheKey(
  kinds: Kinds,
  dir: Directory,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  entity: Query,
): string {
  const chosenNames = new Set(
    kinds.filter((k) => k.sort.kind === "chosen").map((k) => k.name),
  );
  const comp = completed(dir, context);
  const chosenPairs = comp
    .filter(([k]) => chosenNames.has(k))
    .map(([k, v]) => `${k}=${valueTag(v)}`)
    .sort();
  // Deduplicate chosen pairs (set-equivalence in `inForce_congr_completed`).
  const uniqueChosen = [...new Set(chosenPairs)];
  const ownKeys = ownershipKeys(kinds, entityKind);
  const ownVals = ownKeys.map((k) => [k, encodeOptAccessValue(entity.get(k))]);
  return JSON.stringify([actorCacheKey(user), uniqueChosen, ownVals]);
}

/**
 * Canonical cache key for `dir.inForceMessage(user, context)`
 * (`Directory.inForceMessage_congr_completed`): depends ONLY on `user` and the set of
 * pairs in `completedFor(dir, user, context)`!
 */
export function inForceMessageCacheKey(
  dir: Directory,
  user: Actor,
  context: Scope,
): string {
  const comp = completedFor(dir, user, context);
  const uniquePairs = [...new Set(comp.map(([k, v]) => `${k}=${valueTag(v)}`))].sort();
  return JSON.stringify([actorCacheKey(user), uniquePairs]);
}

/**
 * Actors whose bounds affect an entity check (`Directory.allowsEntityBounded_congr_bound`):
 * `entityPlaces(dir, kinds, entityKind, entity)`, `who.user`, and `who.staff` (if present).
 */
export function entityBoundsActors(
  dir: Directory,
  kinds: Kinds,
  who: Identification,
  entityKind: EntityKind,
  entity: Query,
): Actor[] {
  const out: Actor[] = [...entityPlaces(dir, kinds, entityKind, entity), who.user];
  if (who.staff !== undefined) {
    out.push(who.staff);
  }
  return out;
}

/**
 * Actors whose bounds affect a message check (`Directory.allowsMessageBounded_congr_bound`):
 * `placesOf(kinds, completedFor(dir, who.user, context))`, `who.user`, and `who.staff` (if present).
 */
export function messageBoundsActors(
  dir: Directory,
  kinds: Kinds,
  who: Identification,
  context: Scope,
): Actor[] {
  const out: Actor[] = [
    ...placesOf(kinds, completedFor(dir, who.user, context)),
    who.user,
  ];
  if (who.staff !== undefined) {
    out.push(who.staff);
  }
  return out;
}

/**
 * `Mirror.synced_of_history_unchanged` (`SpecialFields.lean`): checks the history
 * freshness preconditions linking a mirror sync at `syncedAt` to a request at `use`
 * given a `stamp` moment.
 */
export function isMirrorHistoryFresh<T>(
  history: StampHistory<T>,
  syncedAt: number,
  stamp: number,
  use: number,
  moments: readonly number[],
  eq: (a: T, b: T) => boolean = Object.is,
): boolean {
  return (
    isNeverBack(history, moments) &&
    historyHolds(history, syncedAt, stamp) &&
    syncedAt <= use &&
    isHistoryUnchanged(history, stamp, use, eq)
  );
}

// --- E. Production Warm-Process Stamped Cache (`KeptAccessCache`, `StampedCounter`) ---

/** Default maximum age (1 minute) bounding staleness if a writer stops before bumping (`Kept.History.written_le_of_age`). */
export const DEFAULT_KEPT_MAX_AGE_MS = 60_000;

/**
 * Monotonic revision stamps carried by `@seneca/gateway` or read from a shared stamp store
 * (`Kept.History.Rises.counted_le`, `Kept.freshFor_of_stamped`).
 */
export interface RevisionStamps {
  /** Monotonic revision stamp for the acting user's membership reach copy. */
  readonly reach: number;
  /** Monotonic revision stamp for actor scopes & owned policies. */
  readonly records: number;
  /** Optional monotonic revision stamp for guard list & actor bounds (`Limits`). */
  readonly bounds?: number;
}

/** Validate that a revision stamp is a non-negative safe integer. */
export function isValidStamp(value: unknown): value is number {
  return typeof value === "number" && Number.isSafeInteger(value) && value >= 0;
}

/** Validate a full `RevisionStamps` payload. */
export function areValidRevisionStamps(stamps: unknown): stamps is RevisionStamps {
  if (stamps === null || stamps === undefined || typeof stamps !== "object") {
    return false;
  }
  const s = stamps as Record<string, unknown>;
  if (!isValidStamp(s["reach"]) || !isValidStamp(s["records"])) {
    return false;
  }
  if (s["bounds"] !== undefined && !isValidStamp(s["bounds"])) {
    return false;
  }
  return true;
}

/**
 * Monotonic writer-side revision counter enforcing `Kept.History.DataFirst` + `Rises` + `NeverFalls`:
 * always mutates data FIRST, then strictly increments the counter LAST (never bumping on throw).
 */
export class StampedCounter {
  private count: number;

  constructor(initial = 0) {
    if (!isValidStamp(initial)) {
      throw new RangeError(`Initial stamp must be a non-negative safe integer, got ${String(initial)}`);
    }
    this.count = initial;
  }

  get current(): number {
    return this.count;
  }

  /** Write data FIRST, then bump counter LAST (`Kept.History.DataFirst`). */
  applyWrite<R>(mutateData: () => R): R {
    const result = mutateData();
    this.count += 1;
    return result;
  }

  /** Async variant: await data write FIRST, then bump counter LAST (`Kept.History.DataFirst`). */
  async applyWriteAsync<R>(mutateData: () => Promise<R>): Promise<R> {
    const result = await mutateData();
    this.count += 1;
    return result;
  }
}

/**
 * Atomic per-user kept snapshot co-reading `(reach, records, bounds)` together so
 * cross-history torn reads (`leavingReach` + `grantHistory`) cannot occur.
 */
/**
 * Thrown by a frozen `KeptUserSnapshot` when a check queries the scope or bound of an
 * actor that was not captured at snapshot time (only possible when the source `Directory`
 * or `Limits.bound` was an opaque closure rather than a closed-world actor map). Callers
 * catch this and fall back for the entire check to a fresh atomic live evaluation so late
 * live reads can never be mixed with an older kept snapshot.
 */
export class UncapturedSnapshotActorError extends Error {
  readonly actor: Actor;
  readonly field: "scope" | "bound";

  constructor(target: Actor, field: "scope" | "bound") {
    super(`Actor ${target.kind}:${String(target.id)} ${field} was not captured in kept snapshot`);
    this.name = "UncapturedSnapshotActorError";
    this.actor = target;
    this.field = field;
  }
}

export interface KeptUserSnapshot<TDomain = unknown> {
  readonly user: Actor;
  /** Faithful kept directory (`withMemberships(live.directory, keptCopy(live.directory.memberships, user))`). */
  readonly directory: Directory;
  /** Owned-policy map bound to `user` at snapshot read time. */
  readonly owned: (target: Actor) => Policy;
  /** Optional frozen limits snapshot captured atomically with `directory` and `owned`. */
  readonly limits?: Limits;
  /** Domain configuration snapshot captured alongside `directory` and `owned`. */
  readonly domain: TDomain;
  /** `true` iff every actor's scope and bound in the source domain was captured closed-world. */
  readonly isClosedWorld: boolean;
  /** Returns `true` iff every listed actor's scope (and bound, if applicable) is frozen in this snapshot. */
  readonly coversActors: (actors: readonly Actor[]) => boolean;
  readonly reachStamp: number;
  readonly recordsStamp: number;
  readonly boundsStamp?: number;
  readonly readAt: number;
}

export interface KeptCacheMetrics {
  hits: number;
  misses: number;
  staleRejections: number;
  ageExpirations: number;
  invalidStampFallbacks: number;
  behindStampRejections: number;
  plainFallbacks: number;
  evictions: number;
}

export type KeptLookupOutcome<TDomain> =
  | { readonly status: "hit"; readonly snapshot: KeptUserSnapshot<TDomain> }
  | { readonly status: "miss" }
  | { readonly status: "stale" }
  | { readonly status: "expired" }
  | { readonly status: "invalid_stamp" };

export interface KeptRefreshResult<TDomain> {
  readonly snapshot: KeptUserSnapshot<TDomain>;
  /** `true` iff freshly read stamps satisfy `requested` (`fresh.stamp >= requested.stamp`). */
  readonly meetsRequested: boolean;
}

/**
 * Warm-process stamped cache for `switches.keptReachStamps` (`Kept.freshFor_of_stamped`,
 * `Kept.History.holds_of_numbered`, `Kept.History.written_le_of_age`).
 *
 * Enforces:
 * - Reader order (`numbered <= read`): `refreshSync` / `refreshAsync` ALWAYS read stamps
 *   BEFORE reading live domain data.
 * - Atomic co-read snapshots: reach, records, and bounds are refreshed together so stale
 *   reach can never be mixed with newer policies.
 * - Max-age bound (`written_le_of_age`): entries older than `maxAgeMs` (or with negative
 *   clock delta) are evicted even if stamps did not advance.
 */
export class KeptAccessCache<TDomain = unknown> {
  private readonly snapshots = new Map<string, KeptUserSnapshot<TDomain>>();
  private readonly maxUsers: number;
  readonly metrics: KeptCacheMetrics = {
    hits: 0,
    misses: 0,
    staleRejections: 0,
    ageExpirations: 0,
    invalidStampFallbacks: 0,
    behindStampRejections: 0,
    plainFallbacks: 0,
    evictions: 0,
  };

  constructor(options?: { readonly maxUsers?: number }) {
    this.maxUsers = Math.max(1, options?.maxUsers ?? 10_000);
  }

  /** Check whether a stored snapshot meets `reqStamps` and `maxAgeMs` at `nowMs` (without mutating metrics). */
  isFresh(
    user: Actor,
    reqStamps: RevisionStamps | undefined,
    nowMs: number,
    maxAgeMs = DEFAULT_KEPT_MAX_AGE_MS,
  ): boolean {
    if (!areValidRevisionStamps(reqStamps) || !Number.isFinite(nowMs) || !Number.isFinite(maxAgeMs) || maxAgeMs <= 0) {
      return false;
    }
    const entry = this.snapshots.get(actorCacheKey(user));
    if (entry === undefined) return false;
    if (nowMs < entry.readAt || nowMs - entry.readAt > maxAgeMs) return false;
    if (entry.reachStamp < reqStamps.reach) return false;
    if (entry.recordsStamp < reqStamps.records) return false;
    if (
      reqStamps.bounds !== undefined &&
      (entry.boundsStamp === undefined || entry.boundsStamp < reqStamps.bounds)
    ) {
      return false;
    }
    return true;
  }

  /** Look up a user's snapshot and classify hit / miss / stale / expired / invalid_stamp. */
  lookup(
    user: Actor,
    reqStamps: RevisionStamps | undefined,
    nowMs: number,
    maxAgeMs = DEFAULT_KEPT_MAX_AGE_MS,
  ): KeptLookupOutcome<TDomain> {
    if (!areValidRevisionStamps(reqStamps)) {
      this.metrics.invalidStampFallbacks += 1;
      return { status: "invalid_stamp" };
    }
    if (!Number.isFinite(nowMs) || !Number.isFinite(maxAgeMs) || maxAgeMs <= 0) {
      this.metrics.ageExpirations += 1;
      return { status: "expired" };
    }
    const key = actorCacheKey(user);
    const entry = this.snapshots.get(key);
    if (entry === undefined) {
      this.metrics.misses += 1;
      return { status: "miss" };
    }
    if (nowMs < entry.readAt || nowMs - entry.readAt > maxAgeMs) {
      this.snapshots.delete(key);
      this.metrics.ageExpirations += 1;
      return { status: "expired" };
    }
    if (
      entry.reachStamp < reqStamps.reach ||
      entry.recordsStamp < reqStamps.records ||
      (reqStamps.bounds !== undefined &&
        (entry.boundsStamp === undefined || entry.boundsStamp < reqStamps.bounds))
    ) {
      this.snapshots.delete(key);
      this.metrics.staleRejections += 1;
      return { status: "stale" };
    }
    this.metrics.hits += 1;
    return { status: "hit", snapshot: entry };
  }

  private storeSnapshot(snapshot: KeptUserSnapshot<TDomain>): void {
    const key = actorCacheKey(snapshot.user);
    if (!this.snapshots.has(key) && this.snapshots.size >= this.maxUsers) {
      const oldest = this.snapshots.keys().next().value;
      if (oldest !== undefined) {
        this.snapshots.delete(oldest);
        this.metrics.evictions += 1;
      }
    }
    this.snapshots.set(key, snapshot);
  }

  private static stampsMeet(
    fresh: RevisionStamps,
    requested: RevisionStamps | undefined,
  ): boolean {
    if (requested === undefined) return true;
    if (fresh.reach < requested.reach) return false;
    if (fresh.records < requested.records) return false;
    if (
      requested.bounds !== undefined &&
      (fresh.bounds === undefined || fresh.bounds < requested.bounds)
    ) {
      return false;
    }
    return true;
  }

  private static clonePermission(perm: Permission): Permission {
    return perm.map((pat) => pat.map(([k, v]) => [k, v] as const));
  }

  private static clonePolicy(policy: Policy): Policy {
    switch (policy.kind) {
      case "grant":
        return { kind: "grant", permission: KeptAccessCache.clonePermission(policy.permission) };
      case "union":
        return {
          kind: "union",
          first: KeptAccessCache.clonePolicy(policy.first),
          second: KeptAccessCache.clonePolicy(policy.second),
        };
      case "excluding":
        return {
          kind: "excluding",
          base: KeptAccessCache.clonePolicy(policy.base),
          excluded: KeptAccessCache.clonePermission(policy.excluded),
        };
    }
  }

  private static cloneOptPolicy(policy: Policy | undefined): Policy | undefined {
    return policy === undefined ? undefined : KeptAccessCache.clonePolicy(policy);
  }

  /** Check whether a stored snapshot for `user` has captured all listed actors (or is closed-world). */
  coversActors(user: Actor, actors: readonly Actor[]): boolean {
    const entry = this.snapshots.get(actorCacheKey(user));
    if (entry === undefined) return false;
    return entry.coversActors(actors);
  }

  /**
   * Eagerly snapshot the user's kept memberships, actor scopes (and their transitive
   * scope ancestors), reached actor policies, and stamped limits into immutable maps.
   *
   * NEVER reads live `liveDir.scope` or `liveLimits.bound` after snapshot time:
   * - When backed by a closed-world actor map (`directoryOfRecords` + `lookupActorMap`),
   *   every actor in the map is eagerly frozen and any absent actor returns `undefined`.
   * - When backed by an opaque closure, querying an actor outside the frozen set throws
   *   `UncapturedSnapshotActorError` so the caller falls back for the whole check atomically.
   */
  private static freezeUserSnapshot(
    liveDir: Directory,
    liveOwned: (target: Actor) => Policy,
    user: Actor,
    liveLimits?: Limits,
    extraActors?: readonly Actor[],
  ): {
    readonly directory: Directory;
    readonly owned: (target: Actor) => Policy;
    readonly limits?: Limits;
    readonly isClosedWorld: boolean;
    readonly coversActors: (actors: readonly Actor[]) => boolean;
  } {
    const keptMemberships = keptCopy(liveDir.memberships, user).map(
      ([m, j]) => [{ kind: m.kind, id: m.id }, { kind: j.kind, id: j.id }] as const,
    );
    const rawKeptDir = withMemberships(liveDir, keptMemberships);
    const reached = reachActors(rawKeptDir, user);

    const knownDirActorsFn = (
      liveDir as { [DIRECTORY_KNOWN_ACTORS]?: () => readonly Actor[] }
    )[DIRECTORY_KNOWN_ACTORS];
    const scopeClosedWorld = typeof knownDirActorsFn === "function";

    const knownBoundActorsFn = (
      liveLimits?.bound as { [ACTOR_MAP_ACTORS]?: () => readonly Actor[] } | undefined
    )?.[ACTOR_MAP_ACTORS];
    const boundClosedWorld =
      liveLimits === undefined ||
      liveLimits.bound === undefined ||
      typeof knownBoundActorsFn === "function";

    // Freeze scopes for user, all reached actors, all kept-membership endpoints,
    // all closed-world directory actors (when available), any extra context/staff/credential
    // actors, and all transitive scope ancestors.
    const scopeMap = new Map<string, Scope | undefined>();
    const snapshottedActors: Actor[] = [];
    const queue: Actor[] = [
      user,
      ...reached,
      ...(scopeClosedWorld ? knownDirActorsFn() : []),
      ...(extraActors ?? []),
    ];
    for (const [m, j] of keptMemberships) {
      queue.push(m, j);
    }
    while (queue.length > 0) {
      const a = queue.pop()!;
      const k = actorCacheKey(a);
      if (scopeMap.has(k)) continue;
      snapshottedActors.push(a);
      const sc = liveDir.scope(a);
      const cloned = sc === undefined ? undefined : sc.map(([sk, sv]) => [sk, sv] as const);
      scopeMap.set(k, cloned);
      if (cloned !== undefined) {
        for (const [sk, sid] of cloned) {
          queue.push({ kind: sk, id: sid });
        }
      }
    }

    // Freeze policies for every actor reached by `user` (`Directory.allowsEntityIn_congr_owned`).
    const policyMap = new Map<string, Policy>();
    for (const a of reached) {
      policyMap.set(actorCacheKey(a), KeptAccessCache.clonePolicy(liveOwned(a)));
    }

    // Freeze stamped `Limits` (`guard`, `bound`, `system`) for all snapshotted actors
    // (plus all closed-world bound actors when `limits.bound` was built via `lookupActorMap`).
    let frozenLimits: Limits | undefined;
    const boundMap = new Map<string, Policy | undefined>();
    if (liveLimits !== undefined) {
      if (liveLimits.bound !== undefined) {
        for (const a of snapshottedActors) {
          boundMap.set(actorCacheKey(a), KeptAccessCache.cloneOptPolicy(liveLimits.bound(a)));
        }
        if (typeof knownBoundActorsFn === "function") {
          for (const a of knownBoundActorsFn()) {
            const k = actorCacheKey(a);
            if (!boundMap.has(k)) {
              boundMap.set(k, KeptAccessCache.cloneOptPolicy(liveLimits.bound(a)));
            }
          }
        }
      }
      const frozenGuard =
        liveLimits.guard !== undefined
          ? KeptAccessCache.clonePermission(liveLimits.guard)
          : undefined;
      const frozenSystem = KeptAccessCache.cloneOptPolicy(liveLimits.system);
      frozenLimits = {
        ...(frozenGuard !== undefined ? { guard: frozenGuard } : {}),
        ...(liveLimits.bound !== undefined
          ? {
              bound(target: Actor): Policy | undefined {
                const k = actorCacheKey(target);
                if (boundMap.has(k)) {
                  return boundMap.get(k);
                }
                if (boundClosedWorld) {
                  return undefined;
                }
                throw new UncapturedSnapshotActorError(target, "bound");
              },
            }
          : {}),
        ...(frozenSystem !== undefined ? { system: frozenSystem } : {}),
      };
    }

    const directory: Directory = {
      memberships: keptMemberships,
      scope(target: Actor): Scope | undefined {
        const k = actorCacheKey(target);
        if (scopeMap.has(k)) {
          return scopeMap.get(k);
        }
        if (scopeClosedWorld) {
          return undefined;
        }
        throw new UncapturedSnapshotActorError(target, "scope");
      },
    };
    const owned = (target: Actor): Policy => policyMap.get(actorCacheKey(target)) ?? NOTHING;
    const isClosedWorld = scopeClosedWorld && boundClosedWorld;
    const coversActors = (actors: readonly Actor[]): boolean => {
      if (isClosedWorld) return true;
      for (const a of actors) {
        const k = actorCacheKey(a);
        if (!scopeClosedWorld && !scopeMap.has(k)) return false;
        if (!boundClosedWorld && !boundMap.has(k)) return false;
      }
      return true;
    };
    return {
      directory,
      owned,
      ...(frozenLimits !== undefined ? { limits: frozenLimits } : {}),
      isClosedWorld,
      coversActors,
    };
  }

  /**
   * Refresh a user's kept snapshot synchronously, strictly enforcing `Kept.History.holds_of_numbered`
   * (`numbered <= read`): `readStampsFirst()` ALWAYS runs BEFORE `readLiveDataAfter()`!
   */
  refreshSync(params: {
    readonly user: Actor;
    readonly readStampsFirst: () => RevisionStamps | undefined;
    readonly readLiveDataAfter: () => {
      readonly directory: Directory;
      readonly owned: (target: Actor) => Policy;
      readonly limits?: Limits;
      readonly extraActors?: readonly Actor[];
      readonly domain: TDomain;
    };
    readonly nowMs: number;
    readonly requestedStamps?: RevisionStamps;
  }): KeptRefreshResult<TDomain> | undefined {
    // 1. Read revision stamps FIRST (`numbered`).
    const freshStamps = params.readStampsFirst();
    if (!areValidRevisionStamps(freshStamps)) {
      this.metrics.invalidStampFallbacks += 1;
      return undefined;
    }
    // 2. Read live data AFTER (`read`, guaranteeing `numbered <= read`) and freeze atomically.
    const live = params.readLiveDataAfter();
    const frozen = KeptAccessCache.freezeUserSnapshot(
      live.directory,
      live.owned,
      params.user,
      live.limits,
      live.extraActors,
    );
    const snapshot: KeptUserSnapshot<TDomain> = {
      user: params.user,
      directory: frozen.directory,
      owned: frozen.owned,
      ...(frozen.limits !== undefined ? { limits: frozen.limits } : {}),
      domain: live.domain,
      isClosedWorld: frozen.isClosedWorld,
      coversActors: frozen.coversActors,
      reachStamp: freshStamps.reach,
      recordsStamp: freshStamps.records,
      ...(freshStamps.bounds !== undefined ? { boundsStamp: freshStamps.bounds } : {}),
      readAt: params.nowMs,
    };
    const meetsRequested = KeptAccessCache.stampsMeet(freshStamps, params.requestedStamps);
    if (!meetsRequested) {
      this.metrics.behindStampRejections += 1;
      // Do NOT poison cache under `requestedStamps`; only store under actual `freshStamps`
      // (which will not satisfy `requestedStamps` on subsequent lookups).
    }
    this.storeSnapshot(snapshot);
    return { snapshot, meetsRequested };
  }

  /**
   * Async variant of `refreshSync` for gateway warming (`sys:access,cmd:warm`) and
   * cold/stale diversion (`sys:access,cmd:divert`), strictly awaiting `readStampsFirst()`
   * BEFORE invoking `readLiveDataAfter()`.
   */
  async refreshAsync(params: {
    readonly user: Actor;
    readonly readStampsFirst: () => Promise<RevisionStamps | undefined> | RevisionStamps | undefined;
    readonly readLiveDataAfter: () => Promise<{
      readonly directory: Directory;
      readonly owned: (target: Actor) => Policy;
      readonly limits?: Limits;
      readonly extraActors?: readonly Actor[];
      readonly domain: TDomain;
    }> | {
      readonly directory: Directory;
      readonly owned: (target: Actor) => Policy;
      readonly limits?: Limits;
      readonly extraActors?: readonly Actor[];
      readonly domain: TDomain;
    };
    readonly nowMs: () => number;
    readonly requestedStamps?: RevisionStamps;
  }): Promise<KeptRefreshResult<TDomain> | undefined> {
    const freshStamps = await params.readStampsFirst();
    if (!areValidRevisionStamps(freshStamps)) {
      this.metrics.invalidStampFallbacks += 1;
      return undefined;
    }
    const live = await params.readLiveDataAfter();
    const frozen = KeptAccessCache.freezeUserSnapshot(
      live.directory,
      live.owned,
      params.user,
      live.limits,
      live.extraActors,
    );
    const snapshot: KeptUserSnapshot<TDomain> = {
      user: params.user,
      directory: frozen.directory,
      owned: frozen.owned,
      ...(frozen.limits !== undefined ? { limits: frozen.limits } : {}),
      domain: live.domain,
      isClosedWorld: frozen.isClosedWorld,
      coversActors: frozen.coversActors,
      reachStamp: freshStamps.reach,
      recordsStamp: freshStamps.records,
      ...(freshStamps.bounds !== undefined ? { boundsStamp: freshStamps.bounds } : {}),
      readAt: params.nowMs(),
    };
    const meetsRequested = KeptAccessCache.stampsMeet(freshStamps, params.requestedStamps);
    if (!meetsRequested) {
      this.metrics.behindStampRejections += 1;
    }
    this.storeSnapshot(snapshot);
    return { snapshot, meetsRequested };
  }

  recordPlainFallback(): void {
    this.metrics.plainFallbacks += 1;
  }

  invalidateUser(user: Actor): boolean {
    return this.snapshots.delete(actorCacheKey(user));
  }

  invalidateAll(): void {
    this.snapshots.clear();
  }

  clear(): void {
    this.snapshots.clear();
  }

  get size(): number {
    return this.snapshots.size;
  }
}

