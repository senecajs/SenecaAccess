// Guard list, place/user/staff/credential bounds, closed-kind write bars, and
// request origins mirroring spec/SenecaAccess/Bounds.lean and ./gen/vocab.ts.

import {
  USER_KIND,
  allowsEntityIn,
  allowsMessageIn,
  carriedId,
  completed,
  completedFor,
  liesIn,
  messageLiesIn,
  type EntityKind,
} from "./context.ts";
import {
  allowsEntity,
  allowsMessage,
  allowsOperation,
  type EntityOperation,
} from "./entity.ts";
import { BOUND_SORTS, ORIGINS, type RequestOrigin } from "./gen/vocab.ts";
import {
  both,
  mergePolicies,
  type Policy,
  type StoredPolicy,
} from "./policy.ts";
import {
  NOTHING,
  actor,
  actorEq,
  addNew,
  findKind,
  heldIn,
  ownedByIn,
  type Actor,
  type Directory,
  type Kinds,
  type Scope,
} from "./reach.ts";
import { permits, type AccessValue, type Permission, type Query } from "./value.ts";

/** One scoped part of a delegated credential bound (`Scope × Policy`). */
export type CredentialPart = readonly [scope: Scope, policy: Policy];

/** What identifies a request (`Bounds.Identification`). */
export interface Identification {
  readonly user: Actor;
  readonly staff?: Actor;
  readonly credential?: readonly CredentialPart[];
}

/** Guard list, actor bounds, and system policy (`Bounds.Limits`). */
export interface Limits {
  readonly guard?: Permission;
  readonly bound?: (target: Actor) => Policy | undefined;
  readonly system?: Policy;
}

/** Empty limits: no guard list, no bounds, system policy grants nothing. */
export const NO_LIMITS: Limits = Object.freeze({});

/** Where a request comes from (`Bounds.Origin`, tagged by Aontu `RequestOrigin`). */
export type Origin =
  | { readonly kind: Extract<RequestOrigin, "identified">; readonly who: Identification }
  | { readonly kind: Extract<RequestOrigin, "system"> }
  | { readonly kind: Extract<RequestOrigin, "outside"> };

export function identifiedOrigin(who: Identification): Origin {
  return { kind: "identified", who };
}

export const SYSTEM_ORIGIN: Origin = Object.freeze({ kind: "system" });
export const OUTSIDE_ORIGIN: Origin = Object.freeze({ kind: "outside" });

// --- Policy bounding helpers (`Bounds.lean`) ---

/** `Policy.bounded`: conjoin `policy` with every policy in `bounds` via `both`. */
export function boundedPolicy(
  policy: Policy,
  bounds: readonly Policy[],
): Policy {
  return bounds.reduce((acc, b) => both(acc, b), policy);
}

/**
 * `Policy.boundByIn`: build a stored bound for `userId`, returning `NOTHING`
 * if stored but unbuildable or naming a declared kind, or `undefined` if none
 * is stored.
 */
export function boundByIn(
  kinds: Kinds,
  stored: (target: Actor) => StoredPolicy | undefined,
  userId: AccessValue,
): (target: Actor) => Policy | undefined {
  const built = ownedByIn(kinds, stored, userId);
  return (target: Actor): Policy | undefined => {
    if (stored(target) === undefined) return undefined;
    return built(target);
  };
}

/**
 * `Identification.Barred`: true when a request carries a bounded credential
 * and the target entity kind is `closed` (`BOUND_SORTS.credential.barsClosedKinds`).
 */
export function isBarred(who: Identification, entityKind: EntityKind): boolean {
  return (
    BOUND_SORTS.credential.barsClosedKinds &&
    who.credential !== undefined &&
    entityKind.closed === true
  );
}

// --- Places (`Bounds.lean`) ---

/** `Kinds.places`: carried actors other than `user` named by `entity`. */
export function places(
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
): Actor[] {
  const out: Actor[] = [];
  for (const k of kinds) {
    if (k.name === USER_KIND) continue;
    const id = carriedId(kinds, entityKind, entity, k.name);
    if (id !== undefined) {
      out.push(actor(k.name, id));
    }
  }
  return out;
}

/** `Kinds.placesOf`: carried actors other than `user` present in `completedScope`. */
export function placesOf(kinds: Kinds, completedScope: Scope): Actor[] {
  const out: Actor[] = [];
  for (const [kindName, id] of completedScope) {
    if (kindName === USER_KIND) continue;
    const k = findKind(kinds, kindName);
    if (k !== undefined && k.sort.kind === "carried") {
      out.push(actor(kindName, id));
    }
  }
  return out;
}

/** `Directory.placesAbove`: places given by `place`'s own record scope. */
export function placesAbove(
  dir: Directory,
  kinds: Kinds,
  place: Actor,
): Actor[] {
  const own = dir.scope(place);
  return own === undefined ? [] : placesOf(kinds, own);
}

/**
 * `Directory.entityPlaces`: places named by `entity` plus places given by the
 * records of those named places (deduplicated).
 */
export function entityPlaces(
  dir: Directory,
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
): Actor[] {
  const named = places(kinds, entityKind, entity);
  const above = named.flatMap((p) => placesAbove(dir, kinds, p));
  return addNew(named, above, actorEq);
}

// --- Guard list & individual bound collectors (`Bounds.lean`) ---

/**
 * `Directory.guarded`: for messages matched by `guard`, restrict to actors held
 * in the empty scope `[]`; all other actors are asked as `NOTHING`.
 */
export function guarded(
  dir: Directory,
  guard: Permission | undefined,
  owned: (target: Actor) => Policy,
  user: Actor,
  message: Query,
): (target: Actor) => Policy {
  if (guard === undefined || guard.length === 0 || !permits(guard, message)) {
    return owned;
  }
  return (target: Actor): Policy =>
    heldIn(dir, user, target, []) ? owned(target) : NOTHING;
}

/** `Directory.placeBound`: missing record → `NOTHING` (refuses); matching scope → `bound(place)`. */
export function placeBound(
  dir: Directory,
  bound: ((target: Actor) => Policy | undefined) | undefined,
  lies: (scope: Scope) => boolean,
  place: Actor,
): Policy | undefined {
  const own = dir.scope(place);
  if (own === undefined) return NOTHING;
  if (!lies(own)) return undefined;
  return bound?.(place);
}

/** `Directory.staffBounds`: missing staff record → `[NOTHING]`; otherwise `bound(member)`. */
export function staffBounds(
  dir: Directory,
  bound: ((target: Actor) => Policy | undefined) | undefined,
  staff: Actor | undefined,
): Policy[] {
  if (staff === undefined) return [];
  if (dir.scope(staff) === undefined) return [NOTHING];
  const b = bound?.(staff);
  return b === undefined ? [] : [b];
}

/** `Directory.credentialBound`: merge policies of credential parts whose scope the request lies in. */
export function credentialBound(
  lies: (scope: Scope) => boolean,
  parts: readonly CredentialPart[],
): Policy {
  return mergePolicies(
    parts.filter(([scope]) => lies(scope)).map(([, policy]) => policy),
  );
}

/** `Directory.boundsFor`: collect place, user, staff, and credential bounds. */
export function boundsFor(
  dir: Directory,
  limits: Limits,
  who: Identification,
  placedPred: (scope: Scope) => boolean,
  liesPred: (scope: Scope) => boolean,
  targetPlaces: readonly Actor[],
): Policy[] {
  const out: Policy[] = [];
  for (const p of targetPlaces) {
    const pb = placeBound(dir, limits.bound, placedPred, p);
    if (pb !== undefined) out.push(pb);
  }
  const userBound = limits.bound?.(who.user);
  if (userBound !== undefined) out.push(userBound);
  for (const sb of staffBounds(dir, limits.bound, who.staff)) {
    out.push(sb);
  }
  if (who.credential !== undefined) {
    out.push(credentialBound(liesPred, who.credential));
  }
  return out;
}

/** `Directory.entityBounds`: all bounds applying to an entity request. */
export function entityBounds(
  dir: Directory,
  kinds: Kinds,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  entity: Query,
): Policy[] {
  const comp = completed(dir, context);
  return boundsFor(
    dir,
    limits,
    who,
    () => true,
    (scope) => liesIn(kinds, comp, entityKind, entity, scope),
    entityPlaces(dir, kinds, entityKind, entity),
  );
}

/** `Directory.messageBounds`: all bounds applying to a non-entity message. */
export function messageBounds(
  dir: Directory,
  kinds: Kinds,
  limits: Limits,
  who: Identification,
  context: Scope,
): Policy[] {
  const comp = completedFor(dir, who.user, context);
  const lies = (scope: Scope) => messageLiesIn(comp, scope);
  return boundsFor(dir, limits, who, lies, lies, placesOf(kinds, comp));
}

// --- Bounded entity, operation, list, and message checks (`Bounds.lean`) ---

/** `Directory.AllowsEntityBounded`: context rule with guard list + every entity bound. */
export function allowsEntityBounded(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  entity: Query,
): boolean {
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, message);
  if (
    !allowsEntityIn(
      dir,
      kinds,
      guardedOwned,
      who.user,
      context,
      entityKind,
      message,
      acting,
      entity,
    )
  ) {
    return false;
  }
  return entityBounds(dir, kinds, limits, who, context, entityKind, entity).every(
    (b) => allowsEntity(b, message, acting, entity),
  );
}

/**
 * `Directory.AllowsOperationBounded`: load checks `stored`; writes first reject
 * barred bounded credentials on `closed` kinds, then check stored/written/both.
 */
export function allowsOperationBounded(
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
  if (operation.kind === "load") {
    return allowsEntityBounded(
      dir,
      kinds,
      owned,
      limits,
      who,
      context,
      entityKind,
      message,
      acting,
      operation.stored,
    );
  }
  if (isBarred(who, entityKind)) {
    return false;
  }
  switch (operation.kind) {
    case "remove":
      return allowsEntityBounded(
        dir,
        kinds,
        owned,
        limits,
        who,
        context,
        entityKind,
        message,
        acting,
        operation.stored,
      );
    case "create":
      return allowsEntityBounded(
        dir,
        kinds,
        owned,
        limits,
        who,
        context,
        entityKind,
        message,
        acting,
        operation.written,
      );
    case "update":
      return (
        allowsEntityBounded(
          dir,
          kinds,
          owned,
          limits,
          who,
          context,
          entityKind,
          message,
          acting,
          operation.stored,
        ) &&
        allowsEntityBounded(
          dir,
          kinds,
          owned,
          limits,
          who,
          context,
          entityKind,
          message,
          acting,
          operation.written,
        )
      );
  }
}

/** `Directory.visibleBounded`: filter entities using `allowsEntityBounded`. */
export function visibleBounded(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  loadMessage: Query,
  acting: Query,
  entities: readonly Query[],
): Query[] {
  return entities.filter((e) =>
    allowsEntityBounded(
      dir,
      kinds,
      owned,
      limits,
      who,
      context,
      entityKind,
      loadMessage,
      acting,
      e,
    ),
  );
}

/** `Directory.AllowsMessageBounded`: context message rule with guard list + every message bound. */
export function allowsMessageBounded(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  message: Query,
  acting: Query,
): boolean {
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, message);
  if (
    !allowsMessageIn(
      dir,
      kinds,
      guardedOwned,
      who.user,
      context,
      message,
      acting,
    )
  ) {
    return false;
  }
  return messageBounds(dir, kinds, limits, who, context).every((b) =>
    allowsMessage(b, message, acting),
  );
}

// --- Origin dispatch (`Bounds.lean` & `ORIGINS` from `src/gen/vocab.ts`) ---

/** `Directory.AllowsOperationFrom`: dispatch identified / system / outside per `ORIGINS`. */
export function allowsOperationFrom(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  operation: EntityOperation,
  origin: Origin,
): boolean {
  const spec = ORIGINS[origin.kind];
  if (spec.alwaysRefused) return false;
  if (origin.kind === "system") {
    return allowsOperation(limits.system ?? NOTHING, message, acting, operation);
  }
  if (origin.kind === "identified") {
    return allowsOperationBounded(
      dir,
      kinds,
      owned,
      limits,
      origin.who,
      context,
      entityKind,
      message,
      acting,
      operation,
    );
  }
  return false;
}

/** `Directory.AllowsMessageFrom`: dispatch identified / system / outside per `ORIGINS`. */
export function allowsMessageFrom(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  context: Scope,
  message: Query,
  acting: Query,
  origin: Origin,
): boolean {
  const spec = ORIGINS[origin.kind];
  if (spec.alwaysRefused) return false;
  if (origin.kind === "system") {
    return allowsMessage(limits.system ?? NOTHING, message, acting);
  }
  if (origin.kind === "identified") {
    return allowsMessageBounded(
      dir,
      kinds,
      owned,
      limits,
      origin.who,
      context,
      message,
      acting,
    );
  }
  return false;
}
