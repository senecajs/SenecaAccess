// Actors, kinds, scopes, membership reach, kept copies, and policy application
// mirroring spec/SenecaAccess/{Reach,Applies,Placed}.lean.

import { FORBIDDEN_ACTOR_ID } from "./gen/vocab.ts";
import { markSystem } from "./key.ts";
import {
  buildStoredPolicy,
  definePolicyIn,
  grant,
  mergePolicies,
  type Policy,
  type StoredPolicy,
} from "./policy.ts";
import {
  valuesEqual,
  type AccessValue,
  type KeyValuePair,
} from "./value.ts";

/** An actor: a declared kind name and a typed scalar id (`Reach.Actor`). */
export interface Actor {
  readonly kind: string;
  readonly id: AccessValue;
}

/** A scope: an ordered list of `(kindName, id)` pairs (`Reach.Scope`). */
export type Scope = readonly (readonly [kind: string, id: AccessValue])[];

/** A membership edge: `member` is a member of `joined`. */
export type Membership = readonly [member: Actor, joined: Actor];

/** An actor paired with a scope in which it is held. */
export type HeldActor = readonly [actor: Actor, scope: Scope];

/** What the application's records say of actors (`Reach.Directory`). */
export interface Directory {
  readonly scope: (actor: Actor) => Scope | undefined;
  readonly memberships: readonly Membership[];
}

/** Sort of a kind of actor (`Reach.KindSort`). */
export type KindSort =
  | { readonly kind: "carried"; readonly field: string }
  | { readonly kind: "chosen" }
  | { readonly kind: "plain" };

/** Configuration of one kind of actor (`Reach.Kind`). */
export interface Kind {
  readonly name: string;
  readonly sort: KindSort;
  readonly requires?: readonly string[];
}

/** List of declared actor kinds (`Reach.Kinds`). */
export type Kinds = readonly Kind[];

export function actor(kind: string, id: AccessValue): Actor {
  return { kind, id };
}

export function carried(field: string): KindSort {
  return { kind: "carried", field };
}

export const CHOSEN: KindSort = { kind: "chosen" };
export const PLAIN: KindSort = { kind: "plain" };

export function actorEq(a: Actor, b: Actor): boolean {
  return a.kind === b.kind && valuesEqual(a.id, b.id);
}

export function scopePairEq(
  a: readonly [string, AccessValue],
  b: readonly [string, AccessValue],
): boolean {
  return a[0] === b[0] && valuesEqual(a[1], b[1]);
}

export function scopeEq(a: Scope, b: Scope): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i += 1) {
    if (!scopePairEq(a[i]!, b[i]!)) return false;
  }
  return true;
}

export function heldActorEq(a: HeldActor, b: HeldActor): boolean {
  return actorEq(a[0], b[0]) && scopeEq(a[1], b[1]);
}

export function membershipEq(a: Membership, b: Membership): boolean {
  return actorEq(a[0], b[0]) && actorEq(a[1], b[1]);
}

export function lookupPair(
  pairs: readonly KeyValuePair[],
  key: string,
): AccessValue | undefined {
  for (const [k, v] of pairs) {
    if (k === key) return v;
  }
  return undefined;
}

export function scopeHas(
  scope: Scope,
  pair: readonly [string, AccessValue],
): boolean {
  return scope.some((p) => scopePairEq(p, pair));
}

export function addNew<T>(
  found: readonly T[],
  more: readonly T[],
  eq: (a: T, b: T) => boolean,
): T[] {
  const out = [...found];
  for (const item of more) {
    if (!out.some((existing) => eq(existing, item))) {
      out.push(item);
    }
  }
  return out;
}

// --- Kinds and actor scopes (`Reach.lean`) ---

export function findKind(kinds: Kinds, name: string): Kind | undefined {
  return kinds.find((k) => k.name === name);
}

export function kindNames(kinds: Kinds): string[] {
  return kinds.map((k) => k.name);
}

export function kindNameSet(kinds: Kinds): Set<string> {
  return new Set(kinds.map((k) => k.name));
}

/**
 * `Kinds.idOf`: the id that an actor and its record give a kind.
 * The actor's own kind gets `actor.id` unless it is plain. Any other carried
 * kind gets its ownership field from `record`.
 */
export function idOf(
  target: Actor,
  record: readonly KeyValuePair[],
  kind: Kind,
): AccessValue | undefined {
  if (kind.name === target.kind) {
    return kind.sort.kind === "plain" ? undefined : target.id;
  }
  if (kind.sort.kind === "carried") {
    return lookupPair(record, kind.sort.field);
  }
  return undefined;
}

/**
 * `Kinds.recordScope`: what a record gives an actor before filtering `*`.
 * Returns `undefined` when the actor's kind is undeclared or any required kind
 * lacks an id.
 */
export function recordScope(
  kinds: Kinds,
  target: Actor,
  record: readonly KeyValuePair[],
): Scope | undefined {
  const own = findKind(kinds, target.kind);
  if (own === undefined) return undefined;
  const requires = own.requires ?? [];
  for (const reqName of requires) {
    const reqKind = findKind(kinds, reqName);
    if (reqKind === undefined || idOf(target, record, reqKind) === undefined) {
      return undefined;
    }
  }
  const pairs: [string, AccessValue][] = [];
  for (const k of kinds) {
    const id = idOf(target, record, k);
    if (id !== undefined) {
      pairs.push([k.name, id]);
    }
  }
  return pairs;
}

/**
 * `Kinds.NoActor`: true when the actor's id is `*`, or the actor and its record
 * give any declared kind `*` as its id.
 */
export function isNoActor(
  kinds: Kinds,
  target: Actor,
  record: readonly KeyValuePair[],
): boolean {
  if (target.id === FORBIDDEN_ACTOR_ID) return true;
  return kinds.some((k) => idOf(target, record, k) === FORBIDDEN_ACTOR_ID);
}

/**
 * `Kinds.scope`: the scope of an actor from its own record, returning
 * `undefined` if `isNoActor` holds (statement 56).
 */
export function actorScope(
  kinds: Kinds,
  target: Actor,
  record: readonly KeyValuePair[],
): Scope | undefined {
  if (isNoActor(kinds, target, record)) return undefined;
  return recordScope(kinds, target, record);
}

/**
 * Internal symbol attached by `lookupActorMap` exposing the closed-world list of actors
 * in the table so `KeptAccessCache` can snapshot every actor atomically without late live reads.
 */
export const ACTOR_MAP_ACTORS: unique symbol = Symbol("seneca.access.actorMapActors");

/**
 * Internal symbol attached by `directoryOfRecords` when backed by a closed-world actor map.
 */
export const DIRECTORY_KNOWN_ACTORS: unique symbol = Symbol("seneca.access.directoryKnownActors");

/**
 * `Directory.ofRecords`: construct a `Directory` from actor records and
 * memberships. Guaranteed `StarFree` by `Directory.starFree_ofRecords`.
 */
export function directoryOfRecords(
  kinds: Kinds,
  records: (target: Actor) => readonly KeyValuePair[] | undefined,
  memberships: readonly Membership[],
): Directory {
  const dir: Directory = {
    scope(target: Actor): Scope | undefined {
      const rec = records(target);
      if (rec === undefined) return undefined;
      return actorScope(kinds, target, rec);
    },
    memberships,
  };
  const knownFn = (records as { [ACTOR_MAP_ACTORS]?: () => readonly Actor[] })[ACTOR_MAP_ACTORS];
  if (typeof knownFn === "function") {
    Object.defineProperty(dir, DIRECTORY_KNOWN_ACTORS, {
      value: knownFn,
      enumerable: false,
      configurable: false,
      writable: false,
    });
  }
  return dir;
}

/** Lookup helper for table-backed actor records or policies. */
export function lookupActorMap<V>(
  entries: readonly (readonly [Actor, V])[],
): (target: Actor) => V | undefined {
  const snapEntries = entries.map(
    ([a, v]) => [{ kind: a.kind, id: a.id } as Actor, v] as const,
  );
  const fn = (target: Actor): V | undefined => {
    for (const [a, v] of snapEntries) {
      if (actorEq(a, target)) return v;
    }
    return undefined;
  };
  Object.defineProperty(fn, ACTOR_MAP_ACTORS, {
    value: (): readonly Actor[] => snapEntries.map(([a]) => a),
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return fn;
}

// --- Membership walk & reach (`Reach.lean`) ---

/** `handOn`: an actor hands on its own scope, or what it was handed when its own is empty. */
export function handOn(own: Scope, handed: Scope): Scope {
  return own.length === 0 ? handed : own;
}

function nextSteps(
  dir: Directory,
  user: Actor,
  from: HeldActor,
): HeldActor[] {
  const [fromActor, handed] = from;
  const out: HeldActor[] = [];
  for (const [member, joined] of dir.memberships) {
    if (!actorEq(member, fromActor) || actorEq(joined, user)) continue;
    const own = dir.scope(joined);
    if (own !== undefined) {
      out.push([joined, handOn(own, handed)]);
    }
  }
  return out;
}

/**
 * `Directory.handsOn`: cycle-safe fixpoint walk of `(actor, handedScope)`
 * starting from `[user, []]`. Empty when `user` has no record.
 */
export function handsOn(dir: Directory, user: Actor): HeldActor[] {
  if (dir.scope(user) === undefined) return [];
  let found: HeldActor[] = [[user, []]];
  for (;;) {
    const more: HeldActor[] = [];
    for (const entry of found) {
      for (const step of nextSteps(dir, user, entry)) {
        more.push(step);
      }
    }
    const nextFound = addNew(found, more, heldActorEq);
    if (nextFound.length === found.length) {
      return found;
    }
    found = nextFound;
  }
}

/**
 * `Directory.reach`: deduplicated list of `(actor, scope)` pairs held in the
 * reach of `user`. The user comes first in its own scope. Empty when `user`
 * has no record. Cycle-safe (`Directory.mem_reach`, `Directory.nodup_reach`).
 */
export function reach(dir: Directory, user: Actor): HeldActor[] {
  const own = dir.scope(user);
  if (own === undefined) return [];
  const steps: HeldActor[] = [];
  for (const entry of handsOn(dir, user)) {
    for (const step of nextSteps(dir, user, entry)) {
      steps.push(step);
    }
  }
  return addNew([[user, own]], steps, heldActorEq);
}

/** `Directory.HeldIn`: whether `user`'s reach holds `target` in `scope`. */
export function heldIn(
  dir: Directory,
  user: Actor,
  target: Actor,
  scope: Scope,
): boolean {
  return reach(dir, user).some(([a, s]) => actorEq(a, target) && scopeEq(s, scope));
}

/** `Directory.Reaches`: whether `user`'s reach contains `target` in any scope. */
export function reaches(dir: Directory, user: Actor, target: Actor): boolean {
  return reach(dir, user).some(([a]) => actorEq(a, target));
}

/** `Directory.addMembership`: return a directory with one additional edge. */
export function addMembership(
  dir: Directory,
  member: Actor,
  joined: Actor,
): Directory {
  return {
    scope: dir.scope,
    memberships: [[member, joined], ...dir.memberships],
  };
}

/** `Directory.withMemberships`: same scopes, replacement membership list. */
export function withMemberships(
  dir: Directory,
  copy: readonly Membership[],
): Directory {
  return { scope: dir.scope, memberships: copy };
}

/** `Directory.bare`: directory where every actor has the empty scope `[]`. */
export function bareDirectory(memberships: readonly Membership[]): Directory {
  return { scope: () => [], memberships };
}

/**
 * `Directory.keptCopy`: faithful membership subgraph reachable from `user`
 * independent of actor records (`Directory.faithful_keptCopy`).
 */
export function keptCopy(
  memberships: readonly Membership[],
  user: Actor,
): Membership[] {
  const walked = handsOn(bareDirectory(memberships), user);
  return memberships.filter(([member]) =>
    walked.some(([a, s]) => actorEq(a, member) && s.length === 0),
  );
}

/** `Directory.Covers`: `copy ⊆ dir.memberships` and contains every edge from a reached actor. */
export function covers(
  dir: Directory,
  user: Actor,
  copy: readonly Membership[],
): boolean {
  const inDir = copy.every((edge) =>
    dir.memberships.some((m) => membershipEq(m, edge)),
  );
  if (!inDir) return false;
  const reached = reachActors(dir, user);
  return dir.memberships.every(
    (edge) =>
      !reached.some((a) => actorEq(a, edge[0])) ||
      copy.some((c) => membershipEq(c, edge)),
  );
}

// --- Policy application (`Applies.lean`, `Placed.lean`) ---

/** `Policy.nothing`: the empty grant policy that refuses everything. */
export const NOTHING: Policy = grant([]);

/** `Directory.actors`: deduplicated list of actors in `user`'s reach. */
export function reachActors(dir: Directory, user: Actor): Actor[] {
  return addNew(
    [],
    reach(dir, user).map(([a]) => a),
    actorEq,
  );
}

/** `Policy.ofActors`: merge policies owned by a list of actors. */
export function policyOfActors(
  owned: (target: Actor) => Policy,
  actors: readonly Actor[],
): Policy {
  return mergePolicies(actors.map(owned));
}

/**
 * `Policy.ownedBy`: build an actor's stored policy for `userId`, falling back
 * to `NOTHING` on absence or build error.
 */
export function ownedBy(
  stored: (target: Actor) => StoredPolicy | undefined,
  userId: AccessValue,
): (target: Actor) => Policy {
  return (target: Actor): Policy => {
    const written = stored(target);
    if (written === undefined) return NOTHING;
    const built = buildStoredPolicy(written, userId);
    return built.ok ? built.value : NOTHING;
  };
}

/**
 * `Policy.ownedByIn` (`Placed.lean`): like `ownedBy`, and additionally
 * returns `NOTHING` if the built policy names any declared kind's `$kind` key.
 */
export function ownedByIn(
  kinds: Kinds,
  stored: (target: Actor) => StoredPolicy | undefined,
  userId: AccessValue,
): (target: Actor) => Policy {
  const names = kindNameSet(kinds);
  const base = ownedBy(stored, userId);
  return (target: Actor): Policy => {
    const policy = base(target);
    const checked = definePolicyIn(names, policy);
    return checked.ok ? checked.value : NOTHING;
  };
}

/** `Policy.NamesNoKind`: true iff no pattern in `policy` uses `$name` for a declared kind. */
export function namesNoKind(kinds: Kinds, policy: Policy): boolean {
  const names = kindNameSet(kinds);
  const checked = definePolicyIn(names, policy);
  if (checked.ok) return true;
  if (checked.error.kind === "kind") return false;
  // Check kind keys even if policy had an unrelated PolicyError.
  const systemKeys = new Set(kinds.map((k) => markSystem(k.name)));
  const visit = (p: Policy): boolean => {
    switch (p.kind) {
      case "grant":
        return p.permission.every((pat) => pat.every(([k]) => !systemKeys.has(k)));
      case "union":
        return visit(p.first) && visit(p.second);
      case "excluding":
        return (
          visit(p.base) &&
          p.excluded.every((pat) => pat.every(([k]) => !systemKeys.has(k)))
        );
    }
  };
  return visit(policy);
}

/** `Directory.applies`: merge the policies of all actors in `user`'s reach. */
export function applies(
  dir: Directory,
  owned: (target: Actor) => Policy,
  user: Actor,
): Policy {
  return policyOfActors(owned, reachActors(dir, user));
}

/** `Directory.appliesStored`: `applies` using `ownedBy(stored, user.id)`. */
export function appliesStored(
  dir: Directory,
  stored: (target: Actor) => StoredPolicy | undefined,
  user: Actor,
): Policy {
  return applies(dir, ownedBy(stored, user.id), user);
}
