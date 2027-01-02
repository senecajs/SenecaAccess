// Pinned policies for entities, messages, directory reaches, and credential
// bounds mirroring spec/SenecaAccess/Pinned.lean and Bounds.lean.

import type { CredentialPart } from "./bounds.ts";
import {
  allowsEntityIn,
  allowsMessageIn,
  completed,
  completedFor,
  fieldOf,
  isPlaced,
  isPlacedChosen,
  isWithin,
  repeats,
  sentFor,
  withinContext,
  type EntityKind,
} from "./context.ts";
import { allowsEntity, allowsMessage } from "./entity.ts";
import { FORBIDDEN_ACTOR_ID } from "./gen/vocab.ts";
import { isEntityRefFieldName, isName, markField, markSystem } from "./key.ts";
import { both, grant, mergePolicies, type Policy } from "./policy.ts";
import {
  NOTHING,
  findKind,
  kindNameSet,
  reach,
  type Actor,
  type Directory,
  type Kind,
  type Kinds,
  type Scope,
} from "./reach.ts";
import type { AccessValue, KeyValuePair, Pattern, Query } from "./value.ts";

// --- Configuration well-namedness & request-fact guards (`Pinned.lean`) ---

/** `Kind.WellNamed`: kind name satisfies `isName` and carried field satisfies `isEntityRefFieldName` (`*_id`). */
export function isKindWellNamed(kind: Kind): boolean {
  if (!isName(kind.name)) return false;
  if (kind.sort.kind === "carried") {
    return isEntityRefFieldName(kind.sort.field);
  }
  return true;
}

/** `Kinds.WellNamed`: every declared kind in `kinds` is well named. */
export function isKindsWellNamed(kinds: Kinds): boolean {
  return kinds.every(isKindWellNamed);
}

/** `Kinds.StatesNoField`: `acting` states no ownership field of `entityKind`. */
export function statesNoField(
  kinds: Kinds,
  entityKind: EntityKind,
  acting: Query,
): boolean {
  for (const k of kinds) {
    const field = fieldOf(kinds, entityKind, k.name);
    if (field !== undefined && acting.has(markField(field))) {
      return false;
    }
  }
  return true;
}

/** `Directory.NoStarId`: no scope in `dir.reach(user)` assigns `*` to any kind. */
export function noStarId(dir: Directory, user: Actor): boolean {
  return reach(dir, user).every(([, scope]) =>
    scope.every(([, id]) => id !== FORBIDDEN_ACTOR_ID),
  );
}

/** `Directory.NamesKinds`: every scope in `dir.reach(user)` names only declared kinds. */
export function namesKinds(dir: Directory, kinds: Kinds, user: Actor): boolean {
  const names = kindNameSet(kinds);
  return reach(dir, user).every(([, scope]) =>
    scope.every(([kindName]) => names.has(kindName)),
  );
}

// --- Scope pinning (`Pinned.lean`, `Bounds.lean`) ---

/** `Kinds.pinEntity`: pin one scope pair onto `@field` (carried) or `$kind` (chosen). */
export function pinEntity(
  kinds: Kinds,
  entityKind: EntityKind,
  pair: readonly [string, AccessValue],
): KeyValuePair | undefined {
  const k = findKind(kinds, pair[0]);
  if (k === undefined) return undefined;
  if (k.sort.kind === "carried") {
    const field = fieldOf(kinds, entityKind, pair[0]);
    return field === undefined ? undefined : [markField(field), pair[1]];
  }
  if (k.sort.kind === "chosen") {
    return [markSystem(pair[0]), pair[1]];
  }
  return undefined;
}

/** `Kinds.pinsEntity`: pin every pair of `scope` for `entityKind`, or `undefined` if any pair has no pin. */
export function pinsEntity(
  kinds: Kinds,
  entityKind: EntityKind,
  scope: Scope,
): Pattern | undefined {
  const out: KeyValuePair[] = [];
  for (const pair of scope) {
    const pinned = pinEntity(kinds, entityKind, pair);
    if (pinned === undefined) return undefined;
    out.push(pinned);
  }
  return out;
}

/** `pinsMessage`: pin every pair of `scope` onto `$kind` system values. */
export function pinsMessage(scope: Scope): Pattern {
  return scope.map(([kindName, id]) => [markSystem(kindName), id] as const);
}

/**
 * `Policy.pinnedEntity`: conjoin `policy` with the pins of `scope` for `entityKind`
 * via `Policy.both` (`Policy.allowsEntity_pinnedEntity`).
 */
export function pinPolicyEntity(
  kinds: Kinds,
  entityKind: EntityKind,
  scope: Scope,
  policy: Policy,
): Policy {
  const pins = pinsEntity(kinds, entityKind, scope);
  if (pins === undefined) return NOTHING;
  return both(policy, grant([pins]));
}

/**
 * `Policy.pinnedMessage`: conjoin `policy` with `$kind` pins of `scope`
 * (`Policy.allowsMessage_pinnedMessage`).
 */
export function pinPolicyMessage(scope: Scope, policy: Policy): Policy {
  return both(policy, grant([pinsMessage(scope)]));
}

/**
 * `Directory.pinnedEntity`: merge over `dir.reach(user)` of each actor's policy
 * pinned to its held scope (`Directory.allowsEntityIn_iff_pinnedEntity`).
 */
export function directoryPinnedEntity(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  entityKind: EntityKind,
): Policy {
  return mergePolicies(
    reach(dir, user).map(([a, scope]) =>
      pinPolicyEntity(kinds, entityKind, scope, owned(a)),
    ),
  );
}

/**
 * `Directory.pinnedMessage`: merge over `dir.reach(user)` of each actor's policy
 * pinned to `$kind` values of its held scope (`Directory.allowsMessageIn_iff_pinnedMessage`).
 */
export function directoryPinnedMessage(
  dir: Directory,
  owned: (target: Actor) => Policy,
  user: Actor,
): Policy {
  return mergePolicies(
    reach(dir, user).map(([a, scope]) => pinPolicyMessage(scope, owned(a))),
  );
}

/**
 * `Directory.credentialPinnedEntity` (`Bounds.lean`): pin and merge credential
 * bound parts once per entity kind (`Directory.allowsEntity_credentialPinnedEntity`).
 */
export function credentialPinnedEntity(
  kinds: Kinds,
  entityKind: EntityKind,
  parts: readonly CredentialPart[],
): Policy {
  return mergePolicies(
    parts.map(([scope, policy]) => pinPolicyEntity(kinds, entityKind, scope, policy)),
  );
}

/**
 * `Directory.credentialPinnedMessage` (`Bounds.lean`): pin and merge credential
 * bound parts once for non-entity messages (`Directory.allowsMessage_credentialPinnedMessage`).
 */
export function credentialPinnedMessage(
  parts: readonly CredentialPart[],
): Policy {
  return mergePolicies(
    parts.map(([scope, policy]) => pinPolicyMessage(scope, policy)),
  );
}

/**
 * `Directory.AllowsEntityPinned`: guarded pinned entity check (`Directory.allowsEntityPinned_iff`).
 * Uses the pinned policy when `noStarId` holds, falling back to `allowsEntityIn` otherwise.
 */
export function allowsEntityPinned(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  entity: Query,
): boolean {
  if (
    isKindsWellNamed(kinds) &&
    noStarId(dir, user) &&
    isPlacedChosen(kinds, completed(dir, context), acting) &&
    statesNoField(kinds, entityKind, acting)
  ) {
    return (
      isWithin(kinds, withinContext(dir, context), entityKind, entity) &&
      allowsEntity(
        directoryPinnedEntity(dir, kinds, owned, user, entityKind),
        message,
        acting,
        entity,
      )
    );
  }
  return allowsEntityIn(
    dir,
    kinds,
    owned,
    user,
    context,
    entityKind,
    message,
    acting,
    entity,
  );
}

/**
 * `Directory.AllowsMessagePinned`: guarded pinned message check (`Directory.allowsMessagePinned_iff`).
 */
export function allowsMessagePinned(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  message: Query,
  acting: Query,
): boolean {
  if (
    isKindsWellNamed(kinds) &&
    noStarId(dir, user) &&
    namesKinds(dir, kinds, user) &&
    isPlaced(kinds, completedFor(dir, user, context), acting)
  ) {
    return (
      repeats(kinds, sentFor(user, context), message) &&
      allowsMessage(directoryPinnedMessage(dir, owned, user), message, acting)
    );
  }
  return allowsMessageIn(dir, kinds, owned, user, context, message, acting);
}
