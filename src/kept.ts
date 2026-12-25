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

import { entityPlaces, placesOf, type Identification } from "./bounds.ts";
import { completed, completedFor, type EntityKind } from "./context.ts";
import { ownershipKeys } from "./fast-check.ts";
import type { Policy } from "./policy.ts";
import {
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
