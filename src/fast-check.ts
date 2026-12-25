// Composite cache keys (`Policy.entityKey`, `Policy.messageKey`,
// `Directory.boundedEntityKey`) and prepared bounded checks
// (`Directory.checkEntityBoundedPrepared`, `checkEntityBoundedPreparedStatic`)
// mirroring spec/SenecaAccess/{Reads,Kept,Pushdown,FastPath}.lean.
//
// Theorem citations (OPTIMISATION_MANIFEST.preparedRouter):
//   - Policy.allowsEntity_congr_entityKey
//   - Policy.allowsMessage_congr_messageKey
//   - Directory.allowsEntityBounded_congr_boundedEntityKey
//   - Directory.checkEntityBoundedPrepared_eq_decide
//   - Directory.checkEntityBoundedPreparedStatic_eq_decide

import {
  allowsEntityBounded,
  allowsMessageBounded,
  entityBounds,
  guarded,
  messageBounds,
  placeBound,
  placesAbove,
  staffBounds,
  type Identification,
  type Limits,
} from "./bounds.ts";
import {
  USER_KIND,
  completed,
  completedFor,
  fieldOf,
  isPlaced,
  isPlacedChosen,
  isWithin,
  policyInForce,
  repeats,
  sentFor,
  withinContext,
  type EntityKind,
} from "./context.ts";
import { gather, gatherMessage } from "./entity.ts";
import { FORBIDDEN_ACTOR_ID } from "./gen/vocab.ts";
import { markField, markRecord, recordOf } from "./key.ts";
import {
  credentialPinnedEntity,
  directoryPinnedEntity,
  directoryPinnedMessage,
  isKindsWellNamed,
  namesKinds,
  noStarId,
  statesNoField,
} from "./pinned.ts";
import { policyExclusions, type Policy } from "./policy.ts";
import {
  checkPreparedEntity,
  checkPreparedMessage,
  policyKeys,
  preparePolicy,
  type PreparedPolicy,
} from "./prepared.ts";
import {
  actor,
  actorEq,
  addNew,
  type Actor,
  type Directory,
  type Kinds,
  type Scope,
} from "./reach.ts";
import { permits, type AccessValue, type Query } from "./value.ts";

// --- Ownership keys & excluded records (`Reads.lean`, `Entity.lean`) ---

/** `Kinds.ownership`: marked `@field` keys by which `entityKind` carries each kind. */
export function ownershipKeys(kinds: Kinds, entityKind: EntityKind): string[] {
  const out: string[] = [];
  for (const k of kinds) {
    const field = fieldOf(kinds, entityKind, k.name);
    if (field !== undefined) {
      out.push(markField(field));
    }
  }
  return out;
}

/** `Policy.excludedRecords`: named records (other than `actor`) tested by exclusions. */
export function excludedRecords(policy: Policy): string[] {
  const out: string[] = [];
  for (const pat of policyExclusions(policy)) {
    for (const [k] of pat) {
      const rec = recordOf(k);
      if (rec !== undefined && rec !== "actor") {
        out.push(rec);
      }
    }
  }
  return out;
}

// --- Composite cache keys (`Kept.lean`, `FastPath.lean`) ---

export interface PolicyEntityKey {
  readonly values: readonly (AccessValue | undefined)[];
  readonly missingExcludedRecords: readonly boolean[];
}

export interface BoundedEntityKey {
  readonly guardHit: boolean;
  readonly ownershipValues: readonly (AccessValue | undefined)[];
  readonly policyKey: PolicyEntityKey;
  readonly boundKeys: readonly PolicyEntityKey[];
}

function encodeOptValue(v: AccessValue | undefined): string {
  if (v === undefined) return "u";
  if (typeof v === "string") return `s:${JSON.stringify(v)}`;
  if (typeof v === "number") return `n:${Object.is(v, -0) ? "0" : String(v)}`;
  return v ? "b:1" : "b:0";
}

function encodePolicyEntityKey(k: PolicyEntityKey): string {
  const vals = k.values.map(encodeOptValue).join(",");
  const miss = k.missingExcludedRecords.map((m) => (m ? "1" : "0")).join("");
  return `[${vals}|${miss}]`;
}

/**
 * `Policy.entityKey`: exact value + excluded-record presence fingerprint
 * (`Policy.allowsEntity_congr_entityKey`).
 */
export function entityKey(
  policy: Policy,
  message: Query,
  acting: Query,
  entity: Query,
): PolicyEntityKey {
  const q = gather(message, acting, entity);
  return {
    values: policyKeys(policy).map((k) => q.get(k)),
    missingExcludedRecords: excludedRecords(policy).map(
      (rec) => !q.has(markRecord(rec)),
    ),
  };
}

/** Canonical collision-free string encoding of `Policy.entityKey` (preserves JS types). */
export function serializeEntityKey(key: PolicyEntityKey): string {
  return encodePolicyEntityKey(key);
}

/**
 * `Policy.messageKey`: exact value fingerprint for non-entity messages
 * (`Policy.allowsMessage_congr_messageKey`).
 */
export function messageKey(
  policy: Policy,
  message: Query,
  acting: Query,
): readonly (AccessValue | undefined)[] {
  const q = gatherMessage(message, acting);
  return policyKeys(policy).map((k) => q.get(k));
}

/** Canonical collision-free string encoding of `Policy.messageKey`. */
export function serializeMessageKey(
  key: readonly (AccessValue | undefined)[],
): string {
  return key.map(encodeOptValue).join(",");
}

/**
 * `Directory.boundedEntityKey`: composite cache key for a full bounded entity
 * check (`Directory.allowsEntityBounded_congr_boundedEntityKey`).
 */
export function boundedEntityKey(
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
): BoundedEntityKey {
  const guardHit =
    limits.guard !== undefined && limits.guard.length > 0 && permits(limits.guard, message);
  const ownershipValues = ownershipKeys(kinds, entityKind).map((k) => entity.get(k));
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, message);
  const inForcePol = policyInForce(dir, kinds, guardedOwned, who.user, context, entityKind, entity);
  const bounds = entityBounds(dir, kinds, limits, who, context, entityKind, entity);
  return {
    guardHit,
    ownershipValues,
    policyKey: entityKey(inForcePol, message, acting, entity),
    boundKeys: bounds.map((b) => entityKey(b, message, acting, entity)),
  };
}

/** Canonical collision-free string encoding of `Directory.boundedEntityKey`. */
export function serializeBoundedEntityKey(key: BoundedEntityKey): string {
  const g = key.guardHit ? "1" : "0";
  const own = key.ownershipValues.map(encodeOptValue).join(",");
  const pol = encodePolicyEntityKey(key.policyKey);
  const bnds = key.boundKeys.map(encodePolicyEntityKey).join(";");
  return `${g}|(${own})|${pol}|(${bnds})`;
}

// --- Static request-known bounds (`Pushdown.lean`) ---

/**
 * `Kinds.ContextFixesPlaces`: `within` fixes every non-user carried kind that
 * `entityKind` carries.
 */
export function contextFixesPlaces(
  kinds: Kinds,
  within: Scope,
  entityKind: EntityKind,
): boolean {
  for (const k of kinds) {
    if (k.name === USER_KIND) continue;
    if (fieldOf(kinds, entityKind, k.name) !== undefined) {
      if (!within.some(([name]) => name === k.name)) {
        return false;
      }
    }
  }
  return true;
}

/** `Directory.contextNamedPlaces`: non-user places named by `withinContext` that `entityKind` carries. */
export function contextNamedPlaces(
  dir: Directory,
  kinds: Kinds,
  context: Scope,
  entityKind: EntityKind,
): Actor[] {
  const out: Actor[] = [];
  for (const [kindName, id] of withinContext(dir, context)) {
    if (kindName !== USER_KIND && fieldOf(kinds, entityKind, kindName) !== undefined) {
      out.push(actor(kindName, id));
    }
  }
  return out;
}

/** `Directory.contextPlaces`: `contextNamedPlaces` plus places given by their records. */
export function contextPlaces(
  dir: Directory,
  kinds: Kinds,
  context: Scope,
  entityKind: EntityKind,
): Actor[] {
  const named = contextNamedPlaces(dir, kinds, context, entityKind);
  const above = named.flatMap((p) => placesAbove(dir, kinds, p));
  return addNew(named, above, actorEq);
}

/** `Directory.requestBounds`: place, user, staff, and pinned credential bounds known up front. */
export function requestBounds(
  dir: Directory,
  kinds: Kinds,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
): Policy[] {
  const out: Policy[] = [];
  for (const p of contextPlaces(dir, kinds, context, entityKind)) {
    const pb = placeBound(dir, limits.bound, () => true, p);
    if (pb !== undefined) out.push(pb);
  }
  const userBound = limits.bound?.(who.user);
  if (userBound !== undefined) out.push(userBound);
  for (const sb of staffBounds(dir, limits.bound, who.staff)) {
    out.push(sb);
  }
  if (who.credential !== undefined) {
    out.push(credentialPinnedEntity(kinds, entityKind, who.credential));
  }
  return out;
}

// --- Prepared bounded checks (`FastPath.lean`) ---

function credentialHasNoStar(who: Identification): boolean {
  if (who.credential === undefined) return true;
  return who.credential.every(([scope]) =>
    scope.every(([, id]) => id !== FORBIDDEN_ACTOR_ID),
  );
}

/**
 * Reusable prepared bounded request evaluator for a single `(user, context, entityKind, message)`
 * so list filtering compiles the pinned reach policy and static bounds ONCE per list!
 *
 * Theorem citations:
 *   - `Directory.checkEntityBoundedPrepared_eq_decide`
 *   - `Directory.checkEntityBoundedPreparedStatic_eq_decide`
 */
export interface PreparedEntityRequest {
  readonly useStaticBounds: boolean;
  readonly check: (entity: Query) => boolean;
}

/**
 * Prepare a bounded entity check for repeated evaluation across a list (or single load).
 * Automatically verifies every Lean theorem side-condition; falls back to the plain
 * `allowsEntityBounded` whenever any side-condition does not hold.
 */
export function prepareEntityRequest(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  order?: readonly string[],
): PreparedEntityRequest {
  const comp = completed(dir, context);
  const within = withinContext(dir, context);
  const canPin =
    isKindsWellNamed(kinds) &&
    noStarId(dir, who.user) &&
    isPlacedChosen(kinds, comp, acting) &&
    statesNoField(kinds, entityKind, acting);

  if (!canPin) {
    return {
      useStaticBounds: false,
      check: (entity: Query) =>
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
          entity,
        ),
    };
  }

  const guardedOwned = guarded(dir, limits.guard, owned, who.user, message);
  const pinnedPrepared = preparePolicy(
    directoryPinnedEntity(dir, kinds, guardedOwned, who.user, entityKind),
    order,
  );

  // Static bounds path (`checkEntityBoundedPreparedStatic_eq_decide`) when context fixes all places.
  if (contextFixesPlaces(kinds, within, entityKind) && credentialHasNoStar(who)) {
    const preparedStaticBounds: PreparedPolicy[] = requestBounds(
      dir,
      kinds,
      limits,
      who,
      context,
      entityKind,
    ).map((b) => preparePolicy(b, order));

    return {
      useStaticBounds: true,
      check: (entity: Query) => {
        if (!isWithin(kinds, within, entityKind, entity)) return false;
        if (!checkPreparedEntity(pinnedPrepared, message, acting, entity)) return false;
        for (const b of preparedStaticBounds) {
          if (!checkPreparedEntity(b, message, acting, entity)) return false;
        }
        return true;
      },
    };
  }

  // Dynamic bounds path (`checkEntityBoundedPrepared_eq_decide`) with per-bound router cache.
  const boundRouterCache = new WeakMap<Policy, PreparedPolicy>();
  const getPreparedBound = (b: Policy): PreparedPolicy => {
    const cached = boundRouterCache.get(b);
    if (cached !== undefined) return cached;
    const p = preparePolicy(b, order);
    boundRouterCache.set(b, p);
    return p;
  };

  return {
    useStaticBounds: false,
    check: (entity: Query) => {
      if (!isWithin(kinds, within, entityKind, entity)) return false;
      if (!checkPreparedEntity(pinnedPrepared, message, acting, entity)) return false;
      const bounds = entityBounds(dir, kinds, limits, who, context, entityKind, entity);
      for (const b of bounds) {
        if (!checkPreparedEntity(getPreparedBound(b), message, acting, entity)) {
          return false;
        }
      }
      return true;
    },
  };
}

/**
 * `Directory.checkEntityBoundedPrepared`: one-shot prepared bounded entity check
 * (`Directory.checkEntityBoundedPrepared_eq_decide`).
 */
export function checkEntityBoundedPrepared(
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
  order?: readonly string[],
): boolean {
  return prepareEntityRequest(
    dir,
    kinds,
    owned,
    limits,
    who,
    context,
    entityKind,
    message,
    acting,
    order,
  ).check(entity);
}

/**
 * Prepared bounded non-entity message check (`Directory.allowsMessageBounded_iff_pinnedMessage`).
 * Falls back to `allowsMessageBounded` if any side-condition does not hold.
 */
export function checkMessageBoundedPrepared(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  message: Query,
  acting: Query,
  order?: readonly string[],
): boolean {
  const comp = completedFor(dir, who.user, context);
  const canPin =
    isKindsWellNamed(kinds) &&
    noStarId(dir, who.user) &&
    namesKinds(dir, kinds, who.user) &&
    isPlaced(kinds, comp, acting);

  if (!canPin) {
    return allowsMessageBounded(dir, kinds, owned, limits, who, context, message, acting);
  }

  if (!repeats(kinds, sentFor(who.user, context), message)) {
    return false;
  }
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, message);
  const pinnedPrepared = preparePolicy(
    directoryPinnedMessage(dir, guardedOwned, who.user),
    order,
  );
  if (!checkPreparedMessage(pinnedPrepared, message, acting)) {
    return false;
  }
  for (const b of messageBounds(dir, kinds, limits, who, context)) {
    if (!checkPreparedMessage(preparePolicy(b, order), message, acting)) {
      return false;
    }
  }
  return true;
}
