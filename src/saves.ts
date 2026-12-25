// Save completion, placement from above, naming-from-above, read-time policy
// verification (statement 65), membership saves, and system saves mirroring
// spec/SenecaAccess/Saves.lean.

import {
  allowsOperationBounded,
  type Identification,
  type Limits,
  type Origin,
} from "./bounds.ts";
import {
  carriedId,
  completed,
  completedFor,
  fieldOf,
  type EntityKind,
} from "./context.ts";
import { allowsOperation, type EntityOperation } from "./entity.ts";
import { FORBIDDEN_ACTOR_ID, ORIGINS } from "./gen/vocab.ts";
import { markField } from "./key.ts";
import type { Policy, StoredPolicy } from "./policy.ts";
import {
  NOTHING,
  actor,
  findKind,
  ownedByIn,
  scopeHas,
  type Actor,
  type Directory,
  type Kinds,
  type Scope,
} from "./reach.ts";
import { valuesEqual, type AccessValue, type Query } from "./value.ts";

/** A save as sent by a caller (`Saves.Save`). */
export type Save =
  | { readonly kind: "create"; readonly sent: Query }
  | { readonly kind: "update"; readonly stored: Query; readonly sent: Query };

/** Stored policy entry with the scope pairs it carries (`Scope × StoredPolicy`). */
export type PolicyStoreEntry = readonly [pairs: Scope, policy: StoredPolicy];

function optValueEq(
  a: AccessValue | undefined,
  b: AccessValue | undefined,
): boolean {
  if (a === undefined || b === undefined) return a === b;
  return valuesEqual(a, b);
}

/** `setKey`: return a shallow copy of `entity` with `key` set to `value`. */
export function setKey(entity: Query, key: string, value: AccessValue): Query {
  const next = new Map(entity);
  next.set(key, value);
  return next;
}

/** `EntityKind.above`: strip `recordOf` so an actor record is placed by other ownership fields alone. */
export function above(entityKind: EntityKind): EntityKind {
  const { recordOf: _ignored, ...rest } = entityKind;
  return rest;
}

// --- Ownership field filling & completion (`Saves.lean`) ---

export function fillField(
  entity: Query,
  field: string | undefined,
  id: AccessValue,
): Query {
  if (field === undefined) return entity;
  const key = markField(field);
  return entity.has(key) ? entity : setKey(entity, key, id);
}

/** `Kinds.fill`: fill empty ownership fields of `entity` from `scope` in order. */
export function fill(
  kinds: Kinds,
  entityKind: EntityKind,
  scope: Scope,
  entity: Query,
): Query {
  const placed = above(entityKind);
  let cur = entity;
  for (const [kindName, id] of scope) {
    cur = fillField(cur, fieldOf(kinds, placed, kindName), id);
  }
  return cur;
}

/** `Kinds.carried`: `(kindName, id)` pairs that `entity` carries under `entityKind`. */
export function carriedPairs(
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
): Scope {
  const out: [string, AccessValue][] = [];
  for (const k of kinds) {
    const id = carriedId(kinds, entityKind, entity, k.name);
    if (id !== undefined) {
      out.push([k.name, id]);
    }
  }
  return out;
}

/** `Kinds.owners`: actors named by the other ownership fields of `entity`. */
export function owners(
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
): Actor[] {
  return carriedPairs(kinds, above(entityKind), entity).map(([k, id]) =>
    actor(k, id),
  );
}

/** `Directory.ownersGive`: concatenated scopes of `owners(kinds, entityKind, entity)`. */
export function ownersGive(
  dir: Directory,
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
): Scope {
  const out: (readonly [string, AccessValue])[] = [];
  for (const owner of owners(kinds, entityKind, entity)) {
    const own = dir.scope(owner);
    if (own !== undefined) {
      for (const pair of own) {
        out.push(pair);
      }
    }
  }
  return out;
}

/** `Directory.completion`: single-pass fill from the records of `entity`'s owners. */
export function completion(
  dir: Directory,
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
): Query {
  return fill(kinds, entityKind, ownersGive(dir, kinds, entityKind, entity), entity);
}

/**
 * `Directory.Complete`: every owner named by other ownership fields has a
 * record, and `entity` carries every pair given by those records.
 */
export function isComplete(
  dir: Directory,
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
): boolean {
  const placed = above(entityKind);
  const ownerList = owners(kinds, entityKind, entity);
  for (const owner of ownerList) {
    const own = dir.scope(owner);
    if (own === undefined) return false;
    for (const [kindName, id] of own) {
      const got = carriedId(kinds, placed, entity, kindName);
      if (got === undefined || !valuesEqual(got, id)) {
        return false;
      }
    }
  }
  return true;
}

// --- Placement from above, moves, renames, StarRecord, NamedFromAbove (`Saves.lean`) ---

/** `Kinds.ownershipFields`: every carried kind's ownership field name. */
export function ownershipFields(kinds: Kinds): string[] {
  const out: string[] = [];
  for (const k of kinds) {
    if (k.sort.kind === "carried") {
      out.push(k.sort.field);
    }
  }
  return out;
}

/** `Kinds.otherFields`: ownership fields of every carried kind other than `name`. */
export function otherFields(kinds: Kinds, name: string): string[] {
  return ownershipFields(kinds.filter((k) => k.name !== name));
}

/** `Kinds.Moves`: an update changes any ownership field declared in `kinds`. */
export function moves(kinds: Kinds, stored: Query, updated: Query): boolean {
  return ownershipFields(kinds).some(
    (field) => !optValueEq(stored.get(markField(field)), updated.get(markField(field))),
  );
}

/** `EntityKind.Renames`: an update changes any policy/bound naming field of `entityKind`. */
export function renames(
  entityKind: EntityKind,
  stored: Query,
  updated: Query,
): boolean {
  return (entityKind.names ?? []).some(
    (field) => !optValueEq(stored.get(markField(field)), updated.get(markField(field))),
  );
}

/**
 * `EntityKind.placedFor`: create, remove, rename-update, and move-update are
 * placed `above`; loads and other updates are placed as `entityKind`.
 */
export function placedFor(
  entityKind: EntityKind,
  kinds: Kinds,
  operation: EntityOperation,
): EntityKind {
  switch (operation.kind) {
    case "load":
      return entityKind;
    case "create":
    case "remove":
      return above(entityKind);
    case "update":
      return renames(entityKind, operation.stored, operation.written) ||
        moves(kinds, operation.stored, operation.written)
        ? above(entityKind)
        : entityKind;
  }
}

/** `Kinds.StarRecord` (statement 56): actor record holding `*` as `id` or another ownership field. */
export function isStarRecord(
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
): boolean {
  if (entityKind.recordOf === undefined) return false;
  if (entity.get(markField("id")) === FORBIDDEN_ACTOR_ID) return true;
  return otherFields(kinds, entityKind.recordOf).some(
    (field) => entity.get(markField(field)) === FORBIDDEN_ACTOR_ID,
  );
}

/** `Kinds.NamesAbove`: one naming field names a stored policy whose pairs `record` carries from above. */
export function namesAbove(
  kinds: Kinds,
  entityKind: EntityKind,
  policies: (id: AccessValue) => Scope | undefined,
  record: Query,
  field: string,
): boolean {
  const id = record.get(markField(field));
  if (id === undefined) return true;
  const pairs = policies(id);
  if (pairs === undefined) return false;
  const placed = above(entityKind);
  return pairs.every(([kindName, expected]) => {
    const got = carriedId(kinds, placed, record, kindName);
    return got !== undefined && valuesEqual(got, expected);
  });
}

/** `Kinds.NamedFromAbove`: every naming field of `entityKind` satisfies `namesAbove`. */
export function namedFromAbove(
  kinds: Kinds,
  entityKind: EntityKind,
  policies: (id: AccessValue) => Scope | undefined,
  record: Query,
): boolean {
  return (entityKind.names ?? []).every((field) =>
    namesAbove(kinds, entityKind, policies, record, field),
  );
}

// --- Read-time named policy/bound verification (statement 65) ---

/** `Kinds.carriedIn`: project the carried scope from a policy store. */
export function carriedIn(
  store: (id: AccessValue) => PolicyStoreEntry | undefined,
): (id: AccessValue) => Scope | undefined {
  return (id: AccessValue): Scope | undefined => store(id)?.[0];
}

/** `Kinds.namedPolicy`: read the stored policy named by `field` iff it lies above `record`. */
export function namedPolicy(
  kinds: Kinds,
  entityKind: EntityKind,
  store: (id: AccessValue) => PolicyStoreEntry | undefined,
  record: Query,
  field: string,
): StoredPolicy | undefined {
  const id = record.get(markField(field));
  if (id === undefined) return undefined;
  const entry = store(id);
  if (entry === undefined) return undefined;
  const [pairs, written] = entry;
  const placed = above(entityKind);
  const ok = pairs.every(([kindName, expected]) => {
    const got = carriedId(kinds, placed, record, kindName);
    return got !== undefined && valuesEqual(got, expected);
  });
  return ok ? written : undefined;
}

/** `Kinds.storedBy`: actor's stored policy as read from its record's naming field. */
export function storedBy(
  kinds: Kinds,
  store: (id: AccessValue) => PolicyStoreEntry | undefined,
  records: (target: Actor) => readonly [EntityKind, Query] | undefined,
  field: string,
): (target: Actor) => StoredPolicy | undefined {
  return (target: Actor): StoredPolicy | undefined => {
    const found = records(target);
    if (found === undefined) return undefined;
    return namedPolicy(kinds, found[0], store, found[1], field);
  };
}

/**
 * `Kinds.boundBy`: actor's bound as read from its record's naming field.
 * Missing field or missing record → `undefined`; present field naming a missing,
 * astray, unbuildable, or kind-naming policy → `NOTHING` (refuses!).
 */
export function boundBy(
  kinds: Kinds,
  store: (id: AccessValue) => PolicyStoreEntry | undefined,
  records: (target: Actor) => readonly [EntityKind, Query] | undefined,
  field: string,
  userId: AccessValue,
): (target: Actor) => Policy | undefined {
  const owned = ownedByIn(kinds, storedBy(kinds, store, records, field), userId);
  return (target: Actor): Policy | undefined => {
    const found = records(target);
    if (found === undefined) return undefined;
    if (!found[1].has(markField(field))) return undefined;
    return owned(target);
  };
}

// --- User saves, system saves, and membership saves (`Saves.lean`) ---

/** `Directory.fillFrom`: scope filling empty ownership fields of a newly created entity. */
export function fillFrom(
  dir: Directory,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
): Scope {
  return entityKind.fillsUser
    ? completedFor(dir, user, context)
    : completed(dir, context);
}

/** `Directory.toStoreFrom`: compute entity as it will be stored given `fillScope`. */
export function toStoreFrom(
  dir: Directory,
  kinds: Kinds,
  entityKind: EntityKind,
  fillScope: Scope,
  save: Save,
): Query {
  if (save.kind === "create") {
    return completion(dir, kinds, entityKind, fill(kinds, entityKind, fillScope, save.sent));
  }
  return completion(dir, kinds, entityKind, save.sent);
}

/** `Directory.operationOf`: convert a `Save` + computed `stored` query into an `EntityOperation`. */
export function operationOf(stored: Query, save: Save): EntityOperation {
  if (save.kind === "create") {
    return { kind: "create", written: stored };
  }
  return { kind: "update", stored: save.stored, written: stored };
}

/** `Directory.SameEntityOf`: updates must keep the stored record's `@id`. */
export function sameEntityOf(stored: Query, save: Save): boolean {
  if (save.kind === "create") return true;
  return optValueEq(stored.get(markField("id")), save.stored.get(markField("id")));
}

/** `Directory.toStore`: entity as an identified user's save will store it. */
export function toStore(
  dir: Directory,
  kinds: Kinds,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  save: Save,
): Query {
  return toStoreFrom(dir, kinds, entityKind, fillFrom(dir, user, context, entityKind), save);
}

/** `Directory.systemToStore`: entity as a system save will store it (never fills acting user). */
export function systemToStore(
  dir: Directory,
  kinds: Kinds,
  context: Scope,
  entityKind: EntityKind,
  save: Save,
): Query {
  return toStoreFrom(dir, kinds, entityKind, completed(dir, context), save);
}

/** `Directory.storedFrom`: entity as a save from `origin` will store it. */
export function storedFrom(
  dir: Directory,
  kinds: Kinds,
  context: Scope,
  entityKind: EntityKind,
  save: Save,
  origin: Origin,
): Query {
  switch (origin.kind) {
    case "identified":
      return toStore(dir, kinds, origin.who.user, context, entityKind, save);
    case "system":
      return systemToStore(dir, kinds, context, entityKind, save);
    case "outside":
      return save.sent;
  }
}

/** `Directory.AllowsOperationPlaced`: `allowsOperationBounded` using `placedFor`. */
export function allowsOperationPlaced(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  operation: EntityOperation,
): boolean {
  return allowsOperationBounded(
    dir,
    kinds,
    owned,
    limits,
    who,
    context,
    placedFor(entityKind, kinds, operation),
    message,
    acting,
    operation,
  );
}

export function allowsSaveWith(
  dir: Directory,
  kinds: Kinds,
  policies: (id: AccessValue) => Scope | undefined,
  entityKind: EntityKind,
  stored: Query,
  save: Save,
  checkOp: (op: EntityOperation) => boolean,
): boolean {
  return (
    isComplete(dir, kinds, entityKind, stored) &&
    namedFromAbove(kinds, entityKind, policies, stored) &&
    checkOp(operationOf(stored, save)) &&
    sameEntityOf(stored, save) &&
    !isStarRecord(kinds, entityKind, stored)
  );
}

/** `Directory.AllowsSave`: all 5 save invariants + placed bounded operation check. */
export function allowsSave(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  policies: (id: AccessValue) => Scope | undefined,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  save: Save,
): boolean {
  const stored = toStore(dir, kinds, who.user, context, entityKind, save);
  return allowsSaveWith(dir, kinds, policies, entityKind, stored, save, (op) =>
    allowsOperationPlaced(dir, kinds, owned, limits, who, context, entityKind, message, acting, op),
  );
}

/** `Directory.AllowsSystemSave` (statement 66 & 77): all 5 invariants + `limits.system`. */
export function allowsSystemSave(
  dir: Directory,
  kinds: Kinds,
  limits: Limits,
  policies: (id: AccessValue) => Scope | undefined,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  save: Save,
): boolean {
  const stored = systemToStore(dir, kinds, context, entityKind, save);
  return allowsSaveWith(dir, kinds, policies, entityKind, stored, save, (op) =>
    allowsOperation(limits.system ?? NOTHING, message, acting, op),
  );
}

/** `Directory.AllowsSaveFrom`: dispatch save check by origin (`ORIGINS`). */
export function allowsSaveFrom(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  policies: (id: AccessValue) => Scope | undefined,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  save: Save,
  origin: Origin,
): boolean {
  if (ORIGINS[origin.kind].alwaysRefused) return false;
  if (origin.kind === "system") {
    return allowsSystemSave(dir, kinds, limits, policies, context, entityKind, message, acting, save);
  }
  if (origin.kind === "identified") {
    return allowsSave(
      dir,
      kinds,
      owned,
      limits,
      policies,
      origin.who,
      context,
      entityKind,
      message,
      acting,
      save,
    );
  }
  return false;
}

/** `Directory.CarriesScopeOf`: entity carries every non-chosen pair of `joined`'s scope and nothing else. */
export function carriesScopeOf(
  dir: Directory,
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
  joined: Actor,
): boolean {
  const scope = dir.scope(joined);
  if (scope === undefined) return false;
  const placed = above(entityKind);
  for (const [kindName, id] of scope) {
    const k = findKind(kinds, kindName);
    if (k?.sort.kind === "chosen") continue;
    const got = carriedId(kinds, placed, entity, kindName);
    if (got === undefined || !valuesEqual(got, id)) {
      return false;
    }
  }
  return carriedPairs(kinds, placed, entity).every((pair) => scopeHas(scope, pair));
}

/** `Directory.AllowsMembershipSave`: membership carries `joined`'s scope + `allowsSave`. */
export function allowsMembershipSave(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  policies: (id: AccessValue) => Scope | undefined,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  save: Save,
  joined: Actor,
): boolean {
  const stored = toStore(dir, kinds, who.user, context, entityKind, save);
  return (
    carriesScopeOf(dir, kinds, entityKind, stored, joined) &&
    allowsSave(dir, kinds, owned, limits, policies, who, context, entityKind, message, acting, save)
  );
}

/** `Directory.AllowsSystemMembershipSave`: membership carries `joined`'s scope + `allowsSystemSave`. */
export function allowsSystemMembershipSave(
  dir: Directory,
  kinds: Kinds,
  limits: Limits,
  policies: (id: AccessValue) => Scope | undefined,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  save: Save,
  joined: Actor,
): boolean {
  const stored = systemToStore(dir, kinds, context, entityKind, save);
  return (
    carriesScopeOf(dir, kinds, entityKind, stored, joined) &&
    allowsSystemSave(dir, kinds, limits, policies, context, entityKind, message, acting, save)
  );
}
