// Standard Seneca plugin implementing plain-check message interception and
// prior-layered `sys:entity` enforcement (`this.prior`), supporting both direct
// policy mode (Stage 1) and full directory/context/bounds/saves domain mode
// (Stage 2), driven by the Aontu-generated contracts in `./gen/`.

import { randomUUID } from "node:crypto";
import {
  NO_LIMITS,
  OUTSIDE_ORIGIN,
  SYSTEM_ORIGIN,
  allowsMessageFrom,
  allowsOperationFrom,
  identifiedOrigin,
  isBarred,
  type Identification,
  type Limits,
  type Origin,
} from "./bounds.ts";
import {
  completed,
  completedFor,
  placeValues,
  type EntityKind,
} from "./context.ts";
import type { Declaration } from "./declared.ts";
import { allowsOperation, checkEntity, checkMessage, type EntityOperation } from "./entity.ts";
import {
  checkMessageBoundedPrepared,
  prepareEntityRequest,
} from "./fast-check.ts";
import {
  DEFAULT_PLUGIN_OPTIONS,
  DEFAULT_SWITCHES,
  LOAD_REFUSAL_CONTRACT,
  OPTIMISATION_MANIFEST,
  ORIGINS,
  PLUGIN_CONTRACT,
  RESERVED_PREFIX_RE,
  type AccessPluginOptions,
  type FastPathSwitches,
  type RequestOrigin,
} from "./gen/index.ts";
import {
  DEFAULT_KEPT_MAX_AGE_MS,
  KeptAccessCache,
  UncapturedSnapshotActorError,
  areValidRevisionStamps,
  type RevisionStamps,
} from "./kept.ts";
import {
  checkActorNames,
  checkNames,
  checkedFacts,
  markField,
  requestFacts,
  type NamedRecord,
} from "./key.ts";
import { grant, type Policy } from "./policy.ts";
import {
  checkPreparedEntity,
  checkPreparedMessage,
  preparePolicy,
  type PreparedPolicy,
} from "./prepared.ts";
import {
  NOTHING,
  type Actor,
  type Directory,
  type Kinds,
  type Scope,
} from "./reach.ts";
import {
  allowsMembershipSave,
  allowsOperationPlaced,
  allowsSaveFrom,
  allowsSaveWith,
  allowsSystemMembershipSave,
  carriesScopeOf,
  ownershipFields,
  placedFor,
  storedFrom,
  type Save,
} from "./saves.ts";
import {
  entityScopeTokens,
  keysCarries,
  specialFieldsDependOnId,
  stampSpecialFieldsQuery,
  validateDirectSpecialFieldsConfig,
  validateSpecialFieldsConfig,
  type EntitySpecialFieldsConfig,
} from "./special-fields.ts";
import {
  dedupRawById,
  isSortedBy,
  mergeManyOrdered,
} from "./paged-plan.ts";
import {
  buildKeyedReadQuery,
  buildPriorListQuery,
  canPushExactPagination,
  cloneQueryPreservingOwn,
  comparatorFromSortQuery,
  compareEntityById,
  compileDirectPushdown,
  compileDomainPushdown,
  extractSortFields,
  keyedReadConflictsWithOrigQ,
  parseListPagination,
  projectEntityToFields,
  resolveStoreProfile,
  stripPaginationFromQuery,
  type CompiledPushdown,
  type StorePushdownConfig,
} from "./store-protocol.ts";
import {
  validateAccessDomainConfig,
  validatePolicyConfig,
  type ValidatedEntityKindEntry,
} from "./validate.ts";
import {
  queryOf,
  readPairs,
  readQuery,
  readValue,
  type AccessValue,
  type KeyValuePair,
  type Query,
} from "./value.ts";

/** Full Stage 2 directory/context/bounds/saves configuration for SenecaAccess. */
export interface AccessDomainConfig {
  readonly directory: Directory;
  readonly kinds: Kinds;
  /** Resolve the `EntityKind` for a `sys:entity` message (undefined fails closed). */
  readonly entityKindFor: (msg: Record<string, unknown>) => EntityKind | undefined;
  /** Resolve actor-owned policies for the acting user (`Actor -> Policy`). */
  readonly ownedFor: (user: Actor) => (target: Actor) => Policy;
  /** Guard list, actor bounds, and system policy (`Limits`). */
  readonly limits?: Limits;
  /** Carried scope pairs of stored policies by policy ID (`NamedFromAbove`). */
  readonly policyFields?: (id: AccessValue) => Scope | undefined;
  /** Optional explicit superset of unfixed place bound keys for static `fields$` projection. */
  readonly extraBoundKeys?: readonly string[];
  /** Optional Stage 5 special-purpose entity fields configuration per entity kind. */
  readonly specialFieldsFor?: (
    entityKind: EntityKind,
    msg: Record<string, unknown>,
  ) => EntitySpecialFieldsConfig | undefined;
}

export interface AccessRequestContext {
  readonly origin: RequestOrigin;
  /** Direct-mode policy (when `opts.domain` is not configured). */
  readonly policy?: Policy;
  /** Override for system-origin policy. */
  readonly systemPolicy?: Policy;
  /** Domain-mode identification (required when `origin === "identified"` in domain mode). */
  readonly identification?: Identification;
  /** Domain-mode operation context scope (defaults to `[]`). */
  readonly context?: Scope;
  /** Domain-mode joined actor when saving a membership entity (`AllowsMembershipSave`). */
  readonly joined?: Actor;
  readonly system?: readonly KeyValuePair[];
  readonly actorFields?: readonly KeyValuePair[];
  readonly recordsFor?: (entity: Record<string, unknown>) => readonly NamedRecord[];
  readonly derivedFor?: (entity: Record<string, unknown>) => readonly KeyValuePair[];
  /** Optional named records passed once per request (`Known.ofPassed`). */
  readonly onceRecords?: readonly NamedRecord[];
  /** Optional application declarations relating `%derived` grants to stored conditions. */
  readonly declarations?: readonly Declaration[];
  /** Optional per-request superset of unfixed place bound keys for static `fields$` projection. */
  readonly extraBoundKeys?: readonly string[];
  /** Optional gateway revision stamps for Stage 7 kept-copy freshness (`Kept.freshFor_of_stamped`). */
  readonly stamps?: RevisionStamps;
}

export interface SenecaAccessOptions extends AccessPluginOptions, StorePushdownConfig {
  /**
   * Resolve the active policy/identification and request facts for an inbound Seneca message.
   * Integrates with @seneca/gateway-auth, @seneca/user, @seneca/member, @seneca/group.
   */
  readonly resolveContext?: (
    msg: Record<string, unknown>,
    meta?: Record<string, unknown>,
  ) => AccessRequestContext;
  /** Optional full Stage 2 domain configuration (object or getter function). */
  readonly domain?: AccessDomainConfig | (() => AccessDomainConfig);
  /** Optional default direct policy applied to identified requests when domain is not configured. */
  readonly policy?: Policy;
  /** Policy applied to system-origin requests (checkedByPolicy: true, checkedByBounds: false). */
  readonly systemPolicy?: Policy;
  /** Optional predicate selecting non-entity messages checked by the inward hook. */
  readonly guardMessage?: (msg: Record<string, unknown>) => boolean;
  /**
   * Optional predicate reporting whether the in-memory access context/policy
   * cache is warm for this message. Returning `false` triggers async cold-cache
   * diversion (or fail-closed refusal for `direct$` messages).
   */
  readonly isContextWarm?: (
    msg: Record<string, unknown>,
    meta?: Record<string, unknown>,
  ) => boolean;
  /**
   * Optional async hook that populates policy/directory caches (e.g. via
   * `seneca-entity` or `@seneca/gateway` pre-warming) when `isContextWarm` is false.
   */
  readonly warmContext?: (
    msg: Record<string, unknown>,
    meta?: Record<string, unknown>,
  ) => Promise<void> | void;
  /** Optional Stage 5 special-purpose entity fields configuration (direct mode or domain fallback). */
  readonly specialFieldsFor?: (
    msg: Record<string, unknown>,
  ) => EntitySpecialFieldsConfig | undefined;
  /**
   * Optional Stage 7 live revision-stamp reader (`Kept.History.Rises.counted_le`,
   * `Kept.History.holds_of_numbered`). Read BEFORE live domain data on cache refresh.
   */
  readonly readStamps?: (
    user: Actor | undefined,
    msg: Record<string, unknown>,
    meta?: Record<string, unknown>,
  ) => RevisionStamps | undefined;
  /**
   * Optional Stage 7 maximum age in milliseconds for kept copies (`Kept.History.written_le_of_age`).
   * Defaults to 60_000 (1 minute).
   */
  readonly keptMaxAgeMs?: number;
  /** Optional clock source in milliseconds (defaults to `Date.now`) for deterministic max-age testing. */
  readonly now?: () => number;
  /** Optional shared `KeptAccessCache` instance for warm-process reuse and observability. */
  readonly keptCache?: KeptAccessCache<AccessDomainConfig>;
  /**
   * Optional async domain loader invoked during `sys:access,cmd:warm` and cold/stale
   * diversion (`sys:access,cmd:divert` / `ensureWarmAsync`) when no synchronous `domain`
   * satisfies the request stamps.
   */
  readonly loadDomainForUser?: (
    user: Actor,
    msg: Record<string, unknown>,
    meta?: Record<string, unknown>,
  ) => Promise<AccessDomainConfig> | AccessDomainConfig;
  /**
   * Optional extra `sys:entity` canon filters (e.g. `[{ base: "mem" }, { base: "file" }]`)
   * to layer `SenecaAccess` on top of in multi-store Seneca instances. Mapped
   * `sys:entity,cmd:{load,list,save,remove}` patterns registered before `SenecaAccess`
   * are also discovered automatically via `seneca.list(...)`.
   */
  readonly entityPatterns?: readonly Record<string, unknown>[];
  /**
   * Optional per-message store pushdown override for mixed multi-store Seneca instances
   * (e.g. returning `postgresStore` + `applySqlConditionToQuery` for `base: "pg"` while
   * using `memStore` for `base: "mem"` and minimal abilities for `base: "file"`).
   */
  readonly storeConfigFor?: (
    msg: Record<string, unknown>,
  ) => StorePushdownConfig | undefined;
  /**
   * When `true`, run `validateAccessDomainConfig` (or `validatePolicyConfig` in direct mode)
   * during `init:seneca-access`, failing plugin startup if any Lean specification precondition
   * (`Kinds.WellNamed`, `Kinds.FieldsApart`, `Helper.Independent`, `Helper.DisjointFromSave`,
   * `Mirror.WellNamed`, `Policy.defineIn`) is violated.
   */
  readonly validateOnInit?: boolean;
  /** Optional explicit entity-kind + special-fields catalog validated when `validateOnInit: true`. */
  readonly validateEntityKinds?: readonly ValidatedEntityKindEntry[];
  /** Optional explicit policy catalog validated when `validateOnInit: true`. */
  readonly validatePolicies?: readonly (Policy | { readonly name?: string; readonly policy: Policy })[];
}

export interface SenecaPriorHandler {
  (
    this: SenecaLike,
    msg: Record<string, unknown>,
    reply: (err: Error | null, res?: unknown) => void,
    meta?: Record<string, unknown>,
  ): void;
}

export interface SenecaLike {
  add(pattern: string | Record<string, unknown>, action: SenecaPriorHandler): SenecaLike;
  prior(
    msg: Record<string, unknown>,
    reply: (err: Error | null, res?: unknown) => void,
  ): void;
  act?(
    msg: Record<string, unknown>,
    reply: (err: Error | null, res?: unknown) => void,
  ): void;
  list?(pattern?: string | Record<string, unknown>): Record<string, unknown>[];
  inward?(
    hook: (spec: {
      ctx: Record<string, unknown>;
      data: {
        msg: Record<string, unknown>;
        meta?: Record<string, unknown>;
        reply?: (err: Error | null, res?: unknown) => void;
      };
    }) => unknown,
  ): SenecaLike;
}

export class AccessDeniedError extends Error {
  readonly code: string;
  readonly detail?: unknown;

  constructor(code: string, message: string, detail?: unknown) {
    super(message);
    this.name = "AccessDeniedError";
    this.code = code;
    this.detail = detail;
  }
}

/** Extract plain entity fields from a seneca-entity instance or plain object. */
export function extractEntityFields(entity: unknown): KeyValuePair[] {
  if (entity === null || entity === undefined || typeof entity !== "object") {
    return [];
  }
  const maybeEnt = entity as { data$?: (own?: boolean) => Record<string, unknown> };
  const raw =
    typeof maybeEnt.data$ === "function"
      ? maybeEnt.data$(false)
      : (entity as Record<string, unknown>);
  // Plain own scalar pairs, skipping seneca `$` metadata keys (e.g. `entity$`).
  const pairs: KeyValuePair[] = [];
  for (const [k, v] of readPairs(raw)) {
    if (!k.endsWith("$")) {
      pairs.push([k, v]);
    }
  }
  return pairs;
}

function extractEntityScalarId(entity: unknown): AccessValue | undefined {
  if (entity === null || entity === undefined || typeof entity !== "object") {
    return undefined;
  }
  const maybeEnt = entity as { data$?: (own?: boolean) => Record<string, unknown> };
  const raw =
    typeof maybeEnt.data$ === "function"
      ? maybeEnt.data$(false)
      : (entity as Record<string, unknown>);
  return readValue(raw["id"]);
}

/** Convert a `sys:entity` message into its corresponding `load` query (for list filtering). */
export function toLoadMessageQuery(msg: Record<string, unknown>): Query {
  const clone: Record<string, unknown> = { ...msg, cmd: "load" };
  return readQuery(clone);
}

/** Normalize and validate SenecaAccess plugin options against generated defaults. */
export function resolvePluginOptions(
  raw?: Partial<SenecaAccessOptions>,
): SenecaAccessOptions {
  const reservedPrefix =
    raw?.reservedPrefix ?? DEFAULT_PLUGIN_OPTIONS.reservedPrefix;
  if (!RESERVED_PREFIX_RE.test(reservedPrefix)) {
    throw new AccessDeniedError(
      "invalid_reserved_prefix",
      `Invalid reservedPrefix "${reservedPrefix}"; must match ${RESERVED_PREFIX_RE.source}`,
    );
  }
  const fastPath = raw?.fastPath ?? DEFAULT_PLUGIN_OPTIONS.fastPath;
  const switches: FastPathSwitches = Object.freeze({
    ...DEFAULT_SWITCHES,
    ...(raw?.switches ?? {}),
    ...(fastPath
      ? {}
      : {
          preparedRouter: false,
          keptReachStamps: false,
          fieldProjection: false,
          conditionNormalize: false,
          boundsPushdown: false,
          specialFields: false,
          kwayPagedPlan: false,
        }),
  });
  return {
    fastPath,
    switches,
    reservedPrefix,
    loadRefusal: raw?.loadRefusal ?? LOAD_REFUSAL_CONTRACT,
    ...(raw?.resolveContext !== undefined ? { resolveContext: raw.resolveContext } : {}),
    ...(raw?.domain !== undefined ? { domain: raw.domain } : {}),
    ...(raw?.policy !== undefined ? { policy: raw.policy } : {}),
    ...(raw?.systemPolicy !== undefined ? { systemPolicy: raw.systemPolicy } : {}),
    ...(raw?.guardMessage !== undefined ? { guardMessage: raw.guardMessage } : {}),
    ...(raw?.isContextWarm !== undefined ? { isContextWarm: raw.isContextWarm } : {}),
    ...(raw?.warmContext !== undefined ? { warmContext: raw.warmContext } : {}),
    ...(raw?.storeProfile !== undefined ? { storeProfile: raw.storeProfile } : {}),
    ...(raw?.storeAbilities !== undefined ? { storeAbilities: raw.storeAbilities } : {}),
    ...(raw?.sqlThreeValuedNull !== undefined ? { sqlThreeValuedNull: raw.sqlThreeValuedNull } : {}),
    ...(raw?.applyConditionToQuery !== undefined
      ? { applyConditionToQuery: raw.applyConditionToQuery }
      : {}),
    ...(raw?.storeQueryExact !== undefined ? { storeQueryExact: raw.storeQueryExact } : {}),
    ...(raw?.keyedReadToQuery !== undefined
      ? { keyedReadToQuery: raw.keyedReadToQuery }
      : {}),
    ...(raw?.strictKeyedStore !== undefined ? { strictKeyedStore: raw.strictKeyedStore } : {}),
    ...(raw?.rankEntity !== undefined ? { rankEntity: raw.rankEntity } : {}),
    ...(raw?.specialFieldsFor !== undefined
      ? { specialFieldsFor: raw.specialFieldsFor }
      : {}),
    ...(raw?.readStamps !== undefined ? { readStamps: raw.readStamps } : {}),
    ...(raw?.keptMaxAgeMs !== undefined ? { keptMaxAgeMs: raw.keptMaxAgeMs } : {}),
    ...(raw?.now !== undefined ? { now: raw.now } : {}),
    ...(raw?.keptCache !== undefined ? { keptCache: raw.keptCache } : {}),
    ...(raw?.loadDomainForUser !== undefined
      ? { loadDomainForUser: raw.loadDomainForUser }
      : {}),
    ...(raw?.entityPatterns !== undefined
      ? { entityPatterns: raw.entityPatterns }
      : {}),
    ...(raw?.storeConfigFor !== undefined
      ? { storeConfigFor: raw.storeConfigFor }
      : {}),
    ...(raw?.validateOnInit !== undefined
      ? { validateOnInit: raw.validateOnInit }
      : {}),
    ...(raw?.validateEntityKinds !== undefined
      ? { validateEntityKinds: raw.validateEntityKinds }
      : {}),
    ...(raw?.validatePolicies !== undefined
      ? { validatePolicies: raw.validatePolicies }
      : {}),
  };
}

function getEffectivePolicy(
  ctx: AccessRequestContext,
  opts: SenecaAccessOptions,
): { readonly refused: true } | { readonly refused: false; readonly policy: Policy } {
  const originSpec = ORIGINS[ctx.origin];
  if (originSpec.alwaysRefused) {
    return { refused: true };
  }
  if (ctx.origin === "system") {
    return { refused: false, policy: ctx.systemPolicy ?? opts.systemPolicy ?? grant([]) };
  }
  return { refused: false, policy: ctx.policy ?? opts.policy ?? grant([]) };
}

function resolveCtx(
  opts: SenecaAccessOptions,
  msg: Record<string, unknown>,
  meta?: Record<string, unknown>,
): AccessRequestContext {
  if (opts.resolveContext !== undefined) {
    return opts.resolveContext(msg, meta);
  }
  return {
    origin: "identified",
    ...(opts.policy !== undefined ? { policy: opts.policy } : {}),
    ...(opts.systemPolicy !== undefined ? { systemPolicy: opts.systemPolicy } : {}),
  };
}

function resolveEntityRecords(
  ctx: AccessRequestContext,
  rawObj: Record<string, unknown>,
): readonly NamedRecord[] {
  const once = ctx.onceRecords;
  const perEntity = ctx.recordsFor !== undefined ? ctx.recordsFor(rawObj) : [];
  if (once === undefined || once.length === 0) return perEntity;
  if (perEntity.length === 0) return once;
  return [...once, ...perEntity];
}

function checkOneEntityDirect(
  policy: Policy,
  msgQuery: Query,
  ctx: AccessRequestContext,
  entity: unknown,
  usePrepared: boolean,
  getPrepared: (p: Policy) => PreparedPolicy,
) {
  const rawObj =
    entity !== null && typeof entity === "object"
      ? (entity as Record<string, unknown>)
      : {};
  const fields = extractEntityFields(entity);
  const records = resolveEntityRecords(ctx, rawObj);
  const derived = ctx.derivedFor !== undefined ? ctx.derivedFor(rawObj) : [];
  const actorFields = ctx.actorFields ?? [];
  const system = ctx.system ?? [];
  if (!usePrepared) {
    return checkEntity(policy, msgQuery, system, actorFields, fields, records, derived);
  }
  // Prepared Patrun-router path (`Policy.checkPrepared_eq_decide`); name check runs first identically.
  const err = checkNames(actorFields, fields, records, derived);
  if (err !== undefined) {
    return { ok: false as const, error: err };
  }
  const acting = queryOf(requestFacts(system, actorFields));
  const entQuery = queryOf(checkedFacts(fields, records, derived));
  return {
    ok: true as const,
    value: checkPreparedEntity(getPrepared(policy), msgQuery, acting, entQuery),
  };
}

function checkMessageDirect(
  policy: Policy,
  msgQuery: Query,
  ctx: AccessRequestContext,
  usePrepared: boolean,
  getPrepared: (p: Policy) => PreparedPolicy,
) {
  const actorFields = ctx.actorFields ?? [];
  const system = ctx.system ?? [];
  if (!usePrepared) {
    return checkMessage(policy, msgQuery, system, actorFields);
  }
  // Prepared Patrun-router path (`Policy.allowsMessage_iff_collect`); actor name check runs first.
  const err = checkActorNames(actorFields);
  if (err !== undefined) {
    return { ok: false as const, error: err };
  }
  const acting = queryOf(requestFacts(system, actorFields));
  return {
    ok: true as const,
    value: checkPreparedMessage(getPrepared(policy), msgQuery, acting),
  };
}

// --- Stage 2 domain-mode helpers ---

function toDomainOrigin(ctx: AccessRequestContext): Origin {
  if (ctx.origin === "outside") return OUTSIDE_ORIGIN;
  if (ctx.origin === "system") return SYSTEM_ORIGIN;
  if (ctx.identification === undefined) return OUTSIDE_ORIGIN;
  return identifiedOrigin(ctx.identification);
}

function resolveDomainLimits(
  domain: AccessDomainConfig,
  ctx: AccessRequestContext,
  opts: SenecaAccessOptions,
): Limits {
  const base = domain.limits ?? NO_LIMITS;
  const sys = ctx.systemPolicy ?? base.system ?? opts.systemPolicy;
  if (sys === undefined) return base;
  return { ...base, system: sys };
}

function buildDomainActingQuery(
  domain: AccessDomainConfig,
  ctx: AccessRequestContext,
  origin: Origin,
  directoryOverride?: Directory,
): { readonly ok: true; readonly query: Query } | { readonly ok: false; readonly error: AccessDeniedError } {
  const actorFields = ctx.actorFields ?? [];
  const nameErr = checkActorNames(actorFields);
  if (nameErr !== undefined) {
    return {
      ok: false,
      error: new AccessDeniedError("name_error", `Invalid actor field name: ${nameErr.kind}`, nameErr),
    };
  }
  const dir = directoryOverride ?? domain.directory;
  const scope = ctx.context ?? [];
  const comp =
    origin.kind === "identified"
      ? completedFor(dir, origin.who.user, scope)
      : completed(dir, scope);
  const placed = placeValues(domain.kinds, comp);
  const systemFacts = [...placed, ...(ctx.system ?? [])];
  return { ok: true, query: queryOf(requestFacts(systemFacts, actorFields)) };
}

function buildDomainEntityQuery(
  ctx: AccessRequestContext,
  entity: unknown,
): { readonly ok: true; readonly query: Query; readonly fields: KeyValuePair[] } | { readonly ok: false; readonly error: AccessDeniedError } {
  const rawObj =
    entity !== null && typeof entity === "object"
      ? (entity as Record<string, unknown>)
      : {};
  const fields = extractEntityFields(entity);
  const records = resolveEntityRecords(ctx, rawObj);
  const derived = ctx.derivedFor !== undefined ? ctx.derivedFor(rawObj) : [];
  const nameErr = checkNames(ctx.actorFields ?? [], fields, records, derived);
  if (nameErr !== undefined) {
    return {
      ok: false,
      error: new AccessDeniedError("name_error", `Invalid check name: ${nameErr.kind}`, nameErr),
    };
  }
  return { ok: true, query: queryOf(checkedFacts(fields, records, derived)), fields };
}

function clonePlainObjectPreservingOwn(
  raw: Record<string, unknown>,
  skipKeys?: ReadonlySet<string>,
): Record<string, unknown> {
  const copy: Record<string, unknown> = {};
  for (const key of Object.getOwnPropertyNames(raw)) {
    if (skipKeys?.has(key)) continue;
    const desc = Object.getOwnPropertyDescriptor(raw, key);
    if (desc !== undefined) {
      Object.defineProperty(copy, key, desc);
    }
  }
  return copy;
}

function cloneSenecaEntityPreservingDirectives(
  rawEntity: Record<string, unknown> & { clone$: () => Record<string, unknown> },
): Record<string, unknown> {
  const cloned = rawEntity.clone$();
  // `seneca-entity`'s `clone$()` calls `make$(data$(false))`, which strips `$` save directives
  // such as `id$` (explicit insert ID), `auto$`, and `merge$`. Preserve them on the clone!
  for (const directive of ["id$", "auto$", "merge$"] as const) {
    if (Object.prototype.hasOwnProperty.call(rawEntity, directive) && rawEntity[directive] !== undefined) {
      cloned[directive] = rawEntity[directive];
    }
  }
  return cloned;
}

function applyFilledOwnershipFields(
  kinds: Kinds,
  rawEntity: unknown,
  filledQuery: Query,
): unknown {
  if (rawEntity === null || rawEntity === undefined || typeof rawEntity !== "object") {
    return rawEntity;
  }
  const existing = new Set(extractEntityFields(rawEntity).map(([k]) => k));
  const additions: [string, AccessValue][] = [];
  for (const field of ownershipFields(kinds)) {
    if (existing.has(field)) continue;
    const val = filledQuery.get(markField(field));
    if (val !== undefined) {
      additions.push([field, val]);
    }
  }
  if (additions.length === 0) return rawEntity;

  const maybeEnt = rawEntity as Record<string, unknown> & {
    clone$?: () => Record<string, unknown>;
  };
  if (typeof maybeEnt.clone$ === "function") {
    const cloned = cloneSenecaEntityPreservingDirectives(
      maybeEnt as Record<string, unknown> & { clone$: () => Record<string, unknown> },
    );
    for (const [k, v] of additions) {
      cloned[k] = v;
    }
    return cloned;
  }
  const copy = clonePlainObjectPreservingOwn(rawEntity as Record<string, unknown>);
  for (const [k, v] of additions) {
    Object.defineProperty(copy, k, {
      value: v,
      writable: true,
      enumerable: true,
      configurable: true,
    });
  }
  return copy;
}

function withoutTokenField(
  sf: EntitySpecialFieldsConfig | undefined,
): EntitySpecialFieldsConfig | undefined {
  if (sf === undefined || sf.tokenField === undefined) return sf;
  const { tokenField: _ignored, ...rest } = sf;
  return rest;
}

function applyStampedEntityFields(
  kinds: Kinds | undefined,
  rawEntity: unknown,
  stampedQuery: Query,
  sf: EntitySpecialFieldsConfig,
  tokenValues?: readonly string[],
): unknown {
  if (rawEntity === null || rawEntity === undefined || typeof rawEntity !== "object") {
    return rawEntity;
  }
  const scalarSpecialFields: string[] = [
    ...(sf.helpers ?? []).map((h) => h.name),
    ...(sf.flags ?? []).map((f) => f.name),
    ...(sf.mirrors ?? []).map((m) => m.field),
  ];
  const overwrittenKeys = new Set<string>(scalarSpecialFields);
  if (sf.tokenField !== undefined) {
    overwrittenKeys.add(sf.tokenField);
  }

  const maybeEnt = rawEntity as Record<string, unknown> & {
    clone$?: () => Record<string, unknown>;
  };
  const isSenecaEnt = typeof maybeEnt.clone$ === "function";
  const target: Record<string, unknown> = isSenecaEnt
    ? cloneSenecaEntityPreservingDirectives(
        maybeEnt as Record<string, unknown> & { clone$: () => Record<string, unknown> },
      )
    : clonePlainObjectPreservingOwn(rawEntity as Record<string, unknown>, overwrittenKeys);

  if (kinds !== undefined) {
    const existing = new Set(extractEntityFields(rawEntity).map(([k]) => k));
    for (const field of ownershipFields(kinds)) {
      if (existing.has(field)) continue;
      const val = stampedQuery.get(markField(field));
      if (val !== undefined) {
        if (isSenecaEnt) {
          target[field] = val;
        } else {
          Object.defineProperty(target, field, {
            value: val,
            writable: true,
            enumerable: true,
            configurable: true,
          });
        }
      }
    }
  }

  for (const field of scalarSpecialFields) {
    const val = stampedQuery.get(markField(field));
    if (val !== undefined) {
      target[field] = val;
    } else {
      delete target[field];
    }
  }

  if (sf.tokenField !== undefined) {
    if (tokenValues !== undefined) {
      target[sf.tokenField] = [...tokenValues];
    } else {
      delete target[sf.tokenField];
    }
  }

  return target;
}

/**
 * Standard Seneca plugin: `seneca.use(SenecaAccess, options)`.
 * Layers `sys:entity,cmd:load|list|save|remove` via `this.prior` and enforces
 * non-entity messages via a synchronous `inward` hook.
 */
export function SenecaAccess(
  this: SenecaLike,
  rawOptions?: Partial<SenecaAccessOptions>,
) {
  const opts = resolvePluginOptions(rawOptions);
  const hasDomainConfig =
    opts.domain !== undefined || opts.loadDomainForUser !== undefined;
  const getFreshDomain = (): AccessDomainConfig | undefined =>
    typeof opts.domain === "function" ? opts.domain() : opts.domain;
  const selfSeneca = this;

  // Stage 3 prepared Patrun-router switch (see `OPTIMISATION_MANIFEST.preparedRouter`:
  // `Policy.allowsEntity_iff_collect`, `Policy.allowsMessage_iff_collect`,
  // `Directory.checkEntityBoundedPrepared_eq_decide`,
  // `Directory.checkEntityBoundedPreparedStatic_eq_decide`).
  const usePreparedRouter = Boolean(opts.fastPath && opts.switches.preparedRouter);
  // Stage 4 condition normalization, bounds pushdown & field projection switches
  // (see `OPTIMISATION_MANIFEST.conditionNormalizeSqlNull`, `queryBoundsPushdown`, `fieldProjection`).
  const useConditionNormalize = Boolean(opts.fastPath && opts.switches.conditionNormalize);
  const useBoundsPushdown = Boolean(opts.fastPath && opts.switches.boundsPushdown);
  const useFieldProjection = Boolean(opts.fastPath && opts.switches.fieldProjection);
  // Stage 5 special-purpose entity fields & save-side enforcement switch
  // (see `OPTIMISATION_MANIFEST.specialPurposeFields`: `Helper.write_ignores_client`,
  // `Helper.exact_writeAll`, `Directory.AllowsSaveWithHelpers.carries_keys`,
  // `FlagHelper.holds_rewrite_iff`, `Directory.visibleBounded_readTokens_scopeTokens`,
  // `Directory.visibleBounded_read_mirroredConditionBounded`).
  const useSpecialFields = Boolean(opts.fastPath && opts.switches.specialFields);
  // Stage 6 keyed index planning, K-way ordered merge & pagination switch
  // (see `OPTIMISATION_MANIFEST.kwayPagedPlan`: `Keys.plan_serves`,
  // `Keys.filter_readPlan`, `Store.readLimited_eq_limited`,
  // `PagedPlan.fastLimitedBounded_eq_visibleBounded`,
  // `PagedPlan.fastKeyedLimitedBounded_eq_visibleBounded`).
  const useKwayPagedPlan = Boolean(opts.fastPath && opts.switches.kwayPagedPlan);
  // Stage 7 kept copies, revision stamps & gateway warm-process caching switch
  // (see `OPTIMISATION_MANIFEST.keptReachStamps`: `Kept.freshFor_of_stamped`,
  // `Kept.History.stored_eq_of_holds`, `Kept.History.holds_of_numbered`,
  // `Kept.History.written_le_of_age`, `Directory.allowsEntityBounded_of_kept`).
  const useKeptReachStamps = Boolean(opts.fastPath && opts.switches.keptReachStamps);
  const keptCache = opts.keptCache ?? new KeptAccessCache<AccessDomainConfig>();
  const keptMaxAgeMs = opts.keptMaxAgeMs ?? DEFAULT_KEPT_MAX_AGE_MS;
  const clock = opts.now ?? Date.now;
  const defaultStoreProfile = resolveStoreProfile(opts);
  const resolveEffectiveStore = (msg: Record<string, unknown>) => {
    const override = opts.storeConfigFor?.(msg);
    if (override === undefined) {
      return { storeCfg: opts as StorePushdownConfig, storeProfile: defaultStoreProfile };
    }
    return {
      storeCfg: override,
      storeProfile: resolveStoreProfile(override),
    };
  };

  // Layer `SenecaAccess` on top of the base `sys:entity,cmd:<op>` pattern AND every
  // mapped entity store pattern (`zone`/`base`/`name`) already registered via
  // `@seneca/entity` store `map` options (plus any explicit `opts.entityPatterns`).
  const ALLOWED_ENTITY_PATTERN_KEYS = new Set(["sys", "cmd", "zone", "base", "name"]);
  const registerEntityCmd = (
    cmd: "load" | "list" | "save" | "remove",
    handler: SenecaPriorHandler,
  ): void => {
    const seen = new Set<string>();
    const patterns: Record<string, unknown>[] = [];
    const pushPattern = (raw: Record<string, unknown>): void => {
      const normalized: Record<string, unknown> = { sys: "entity", cmd };
      for (const k of ["zone", "base", "name"] as const) {
        const v = raw[k];
        if (typeof v === "string" && v !== "" && v !== "-") {
          normalized[k] = v;
        }
      }
      const key = `${String(normalized["zone"] ?? "-")}/${String(normalized["base"] ?? "-")}/${String(normalized["name"] ?? "-")}`;
      if (!seen.has(key)) {
        seen.add(key);
        patterns.push(normalized);
      }
    };

    pushPattern({ sys: "entity", cmd });
    if (typeof this.list === "function") {
      const existing = this.list({ sys: "entity", cmd }) ?? [];
      for (const pat of existing) {
        if (pat === null || typeof pat !== "object") continue;
        if (pat["sys"] !== "entity" || pat["cmd"] !== cmd) continue;
        const keys = Object.keys(pat);
        if (keys.every((k) => ALLOWED_ENTITY_PATTERN_KEYS.has(k))) {
          pushPattern(pat);
        }
      }
    }
    if (opts.entityPatterns !== undefined) {
      for (const pat of opts.entityPatterns) {
        if (pat !== null && typeof pat === "object") {
          pushPattern(pat);
        }
      }
    }

    for (const pat of patterns) {
      this.add(pat, handler);
    }
  };
  void OPTIMISATION_MANIFEST.preparedRouter;
  void OPTIMISATION_MANIFEST.conditionNormalizeSqlNull;
  void OPTIMISATION_MANIFEST.queryBoundsPushdown;
  void OPTIMISATION_MANIFEST.fieldProjection;
  void OPTIMISATION_MANIFEST.specialPurposeFields;
  void OPTIMISATION_MANIFEST.kwayPagedPlan;
  void OPTIMISATION_MANIFEST.keptReachStamps;
  const preparedPolicyCache = new WeakMap<Policy, PreparedPolicy>();
  const getPreparedPolicy = (policy: Policy): PreparedPolicy => {
    const cached = preparedPolicyCache.get(policy);
    if (cached !== undefined) return cached;
    const prepared = preparePolicy(policy);
    preparedPolicyCache.set(policy, prepared);
    return prepared;
  };

  type ResolvedDomainSnapshot =
    | {
        readonly ok: true;
        readonly domain: AccessDomainConfig;
        readonly directory: Directory;
        readonly owned: (target: Actor) => Policy;
        readonly limits: Limits;
      }
    | { readonly ok: false; readonly error: AccessDeniedError };

  const mergeReqStamps = (
    ctxStamps: RevisionStamps | undefined,
    liveStamps: RevisionStamps | undefined,
  ): RevisionStamps | undefined => {
    if (ctxStamps === undefined) return liveStamps;
    if (!areValidRevisionStamps(ctxStamps)) return ctxStamps;
    if (!areValidRevisionStamps(liveStamps)) return ctxStamps;
    const bounds =
      ctxStamps.bounds === undefined
        ? undefined
        : liveStamps.bounds === undefined
          ? ctxStamps.bounds
          : Math.max(ctxStamps.bounds, liveStamps.bounds);
    return {
      reach: Math.max(ctxStamps.reach, liveStamps.reach),
      records: Math.max(ctxStamps.records, liveStamps.records),
      ...(bounds !== undefined ? { bounds } : {}),
    };
  };

  const collectContextActors = (ctx: AccessRequestContext): Actor[] => {
    const out: Actor[] = [];
    if (ctx.identification?.staff !== undefined) {
      out.push(ctx.identification.staff);
    }
    if (ctx.identification?.credential !== undefined) {
      for (const [sc] of ctx.identification.credential) {
        for (const [k, id] of sc) {
          out.push({ kind: k, id });
        }
      }
    }
    if (ctx.context !== undefined) {
      for (const [k, id] of ctx.context) {
        out.push({ kind: k, id });
      }
    }
    return out;
  };

  const resolveLimitsFromBase = (
    base: Limits,
    ctx: AccessRequestContext,
  ): Limits => {
    const sys = ctx.systemPolicy ?? base.system ?? opts.systemPolicy;
    if (sys === undefined) return base;
    return { ...base, system: sys };
  };

  const resolveDomainSnapshot = (
    msg: Record<string, unknown>,
    meta: Record<string, unknown> | undefined,
    ctx: AccessRequestContext,
    origin: Origin,
    ephemeralDomain?: AccessDomainConfig,
  ): ResolvedDomainSnapshot => {
    const liveFallback = (): ResolvedDomainSnapshot => {
      const live = getFreshDomain() ?? ephemeralDomain;
      if (live === undefined) {
        return {
          ok: false,
          error: new AccessDeniedError(
            "cold_cache_still_cold",
            "Domain configuration is unavailable without a warm kept snapshot",
          ),
        };
      }
      return {
        ok: true,
        domain: live,
        directory: live.directory,
        owned:
          origin.kind === "identified"
            ? live.ownedFor(origin.who.user)
            : () => NOTHING,
        limits: resolveDomainLimits(live, ctx, opts),
      };
    };

    if (origin.kind !== "identified") {
      return liveFallback();
    }

    const reqStamps = mergeReqStamps(
      ctx.stamps,
      opts.readStamps?.(origin.who.user, msg, meta),
    );
    if (!useKeptReachStamps) {
      if (reqStamps !== undefined || opts.keptCache !== undefined) {
        keptCache.recordPlainFallback();
      }
      return liveFallback();
    }

    if (reqStamps === undefined || reqStamps.bounds === undefined) {
      // Never serve unstamped cached data or mix cached reach/policies with fresh unstamped
      // live limits (`Kept.freshFor_of_stamped`, `allowsEntityBounded_congr_bound`):
      // evaluate the complete live domain atomically when `bounds` is unstamped.
      return liveFallback();
    }

    const nowMs = clock();
    const hit = keptCache.lookup(origin.who.user, reqStamps, nowMs, keptMaxAgeMs);
    if (hit.status === "hit") {
      // If any context/staff/credential actor was not captured in an opaque-closure
      // snapshot, fall back to a fresh atomic live evaluation rather than mixing
      // old memberships with late live scope/bound reads.
      if (!hit.snapshot.coversActors(collectContextActors(ctx))) {
        return liveFallback();
      }
      // Serve the atomically frozen snapshot limits (`hit.snapshot.limits`) alongside
      // frozen `directory` and `owned` so mutable closures cannot produce torn reads.
      const resolvedLimits =
        hit.snapshot.limits !== undefined
          ? resolveLimitsFromBase(hit.snapshot.limits, ctx)
          : resolveDomainLimits(hit.snapshot.domain, ctx, opts);
      return {
        ok: true,
        domain: hit.snapshot.domain,
        directory: hit.snapshot.directory,
        owned: hit.snapshot.owned,
        limits: resolvedLimits,
      };
    }

    if (hit.status === "invalid_stamp") {
      return liveFallback();
    }

    if (opts.domain !== undefined) {
      const refreshed = keptCache.refreshSync({
        user: origin.who.user,
        // Strictly read stamps BEFORE live data (`Kept.History.holds_of_numbered`).
        readStampsFirst: () => opts.readStamps?.(origin.who.user, msg, meta) ?? reqStamps,
        readLiveDataAfter: () => {
          const live = getFreshDomain()!;
          return {
            directory: live.directory,
            owned: live.ownedFor(origin.who.user),
            limits: live.limits ?? NO_LIMITS,
            extraActors: collectContextActors(ctx),
            domain: live,
          };
        },
        nowMs,
        requestedStamps: reqStamps,
      });
      if (refreshed === undefined) {
        return liveFallback();
      }
      if (!refreshed.meetsRequested) {
        return {
          ok: false,
          error: new AccessDeniedError(
            "stale_stamp_after_refresh",
            "Live revision stamps are behind the requested gateway stamps",
          ),
        };
      }
      return {
        ok: true,
        domain: refreshed.snapshot.domain,
        directory: refreshed.snapshot.directory,
        owned: refreshed.snapshot.owned,
        limits:
          refreshed.snapshot.limits !== undefined
            ? resolveLimitsFromBase(refreshed.snapshot.limits, ctx)
            : resolveDomainLimits(refreshed.snapshot.domain, ctx, opts),
      };
    }

    return {
      ok: false,
      error: new AccessDeniedError(
        "cold_cache_still_cold",
        "Kept access snapshot remained cold or stale after warming",
      ),
    };
  };

  type OkDomainSnapshot = Extract<ResolvedDomainSnapshot, { ok: true }>;

  const loadFreshLiveSnapshot = (
    msg: Record<string, unknown>,
    meta: Record<string, unknown> | undefined,
    ctx: AccessRequestContext,
    origin: Origin,
    cb: (err: Error | null, snap?: OkDomainSnapshot) => void,
  ) => {
    const syncLive = getFreshDomain();
    if (syncLive !== undefined) {
      return cb(null, {
        ok: true,
        domain: syncLive,
        directory: syncLive.directory,
        owned:
          origin.kind === "identified"
            ? syncLive.ownedFor(origin.who.user)
            : () => NOTHING,
        limits: resolveDomainLimits(syncLive, ctx, opts),
      });
    }
    if (origin.kind === "identified" && opts.loadDomainForUser !== undefined) {
      Promise.resolve()
        .then(() => opts.loadDomainForUser!(origin.who.user, msg, meta))
        .then(
          (loaded) =>
            cb(null, {
              ok: true,
              domain: loaded,
              directory: loaded.directory,
              owned: loaded.ownedFor(origin.who.user),
              limits: resolveDomainLimits(loaded, ctx, opts),
            }),
          (err: unknown) =>
            cb(
              err instanceof Error
                ? err
                : new AccessDeniedError("cold_cache_warm_failed", String(err)),
            ),
        );
      return;
    }
    cb(
      new AccessDeniedError(
        "cold_cache_still_cold",
        "Live domain is unavailable for uncaptured snapshot actor fallback",
      ),
    );
  };

  type AsyncDomainNeed = "none" | "uncached_live" | "refresh_kept";

  const classifyAsyncDomainNeed = (
    msg: Record<string, unknown>,
    meta: Record<string, unknown> | undefined,
  ): AsyncDomainNeed => {
    if (opts.domain !== undefined || opts.loadDomainForUser === undefined) {
      return "none";
    }
    const ctx = resolveCtx(opts, msg, meta);
    const origin = toDomainOrigin(ctx);
    if (origin.kind !== "identified") return "none";
    const reqStamps = mergeReqStamps(
      ctx.stamps,
      opts.readStamps?.(origin.who.user, msg, meta),
    );
    if (
      !useKeptReachStamps ||
      !areValidRevisionStamps(reqStamps) ||
      reqStamps.bounds === undefined
    ) {
      return "uncached_live";
    }
    const fresh = keptCache.isFresh(origin.who.user, reqStamps, clock(), keptMaxAgeMs);
    if (fresh && !keptCache.coversActors(origin.who.user, collectContextActors(ctx))) {
      return "uncached_live";
    }
    return fresh ? "none" : "refresh_kept";
  };

  const isEffectivelyWarm = (
    msg: Record<string, unknown>,
    meta: Record<string, unknown> | undefined,
    ephemeralDomain?: AccessDomainConfig,
  ): boolean => {
    if (opts.isContextWarm !== undefined && !opts.isContextWarm(msg, meta)) {
      return false;
    }
    const need = classifyAsyncDomainNeed(msg, meta);
    if (need === "none") return true;
    if (need === "uncached_live") {
      return ephemeralDomain !== undefined;
    }
    return false;
  };

  const canWarmAsync =
    opts.warmContext !== undefined || opts.loadDomainForUser !== undefined;

  const warmEffectiveAsync = async (
    msg: Record<string, unknown>,
    meta: Record<string, unknown> | undefined,
  ): Promise<AccessDomainConfig | undefined> => {
    if (opts.warmContext !== undefined) {
      await opts.warmContext(msg, meta);
    }
    const need = classifyAsyncDomainNeed(msg, meta);
    if (need === "none" || opts.loadDomainForUser === undefined) {
      return undefined;
    }
    const ctx = resolveCtx(opts, msg, meta);
    const origin = toDomainOrigin(ctx);
    if (origin.kind !== "identified") {
      return undefined;
    }
    if (need === "uncached_live") {
      return await opts.loadDomainForUser(origin.who.user, msg, meta);
    }
    const reqStamps = mergeReqStamps(
      ctx.stamps,
      opts.readStamps?.(origin.who.user, msg, meta),
    );
    await keptCache.refreshAsync({
      user: origin.who.user,
      readStampsFirst: () => opts.readStamps?.(origin.who.user, msg, meta) ?? reqStamps,
      readLiveDataAfter: async () => {
        const loaded = await opts.loadDomainForUser!(origin.who.user, msg, meta);
        return {
          directory: loaded.directory,
          owned: loaded.ownedFor(origin.who.user),
          limits: loaded.limits ?? NO_LIMITS,
          extraActors: collectContextActors(ctx),
          domain: loaded,
        };
      },
      nowMs: clock,
      ...(reqStamps !== undefined ? { requestedStamps: reqStamps } : {}),
    });
    return undefined;
  };

  const INTERNAL_LOAD_KEY = "seneca_access_internal_load$";
  const INTERNAL_DIVERT_KEY = "seneca_access_internal_divert$";
  const INTERNAL_WARMED_KEY = "seneca_access_internal_warmed$";
  const INTERNAL_EPHEMERAL_DOMAIN_KEY = "seneca_access_internal_ephemeral_domain$";
  const internalLoadNonces = new Set<string>();
  const warmedNonces = new Set<string>();
  const ephemeralDomains = new Map<string, AccessDomainConfig>();
  const pendingDiverts = new Map<
    string,
    {
      readonly msg: Record<string, unknown>;
      readonly meta?: Record<string, unknown>;
      readonly reply: (err: Error | null, res?: unknown) => void;
      readonly seneca: SenecaLike;
    }
  >();

  const loadStoredRaw = (
    instance: SenecaLike,
    loadMsg: Record<string, unknown>,
    cb: (err: Error | null, res?: unknown) => void,
  ) => {
    const nonce = randomUUID();
    internalLoadNonces.add(nonce);
    instance.act!({ ...loadMsg, [INTERNAL_LOAD_KEY]: nonce }, (err, res) => {
      internalLoadNonces.delete(nonce);
      cb(err, res);
    });
  };

  const ensureWarmAsync = (
    msg: Record<string, unknown>,
    meta: Record<string, unknown> | undefined,
    reply: (err: Error | null, res?: unknown) => void,
    proceed: (ephemeralDomain?: AccessDomainConfig) => void,
  ) => {
    if (isEffectivelyWarm(msg, meta)) {
      return proceed(undefined);
    }
    if (!canWarmAsync) {
      return reply(
        new AccessDeniedError(
          "cold_cache_divert_unavailable",
          "Access context is cold and no warmContext handler is configured",
        ),
      );
    }
    Promise.resolve()
      .then(() => warmEffectiveAsync(msg, meta))
      .then(
        (ephemeralDomain) => {
          if (!isEffectivelyWarm(msg, meta, ephemeralDomain)) {
            return reply(
              new AccessDeniedError(
                "cold_cache_still_cold",
                "Access context remained cold after warming",
              ),
            );
          }
          proceed(ephemeralDomain);
        },
        (err: unknown) => {
          reply(
            err instanceof Error
              ? err
              : new AccessDeniedError("cold_cache_warm_failed", String(err)),
          );
        },
      );
  };

  // 0a. Internal nonce-gated async cold-cache divert action for synchronous inward hooks.
  this.add("sys:access,cmd:divert", function accessDivert(msg, reply) {
    const nonce = msg[INTERNAL_DIVERT_KEY];
    if (typeof nonce !== "string") {
      return reply(new AccessDeniedError("access_denied", "Unauthorized internal divert"));
    }
    const entry = pendingDiverts.get(nonce);
    if (entry === undefined) {
      return reply(new AccessDeniedError("access_denied", "Unauthorized internal divert"));
    }
    pendingDiverts.delete(nonce);
    if (!canWarmAsync) {
      entry.reply(
        new AccessDeniedError(
          "cold_cache_divert_unavailable",
          "Access context is cold and no warmContext handler is configured",
        ),
      );
      return reply(null, { ok: false });
    }
    Promise.resolve()
      .then(() => warmEffectiveAsync(entry.msg, entry.meta))
      .then(
        (ephemeralDomain) => {
          const warmedNonce = randomUUID();
          warmedNonces.add(warmedNonce);
          let ephemeralNonce: string | undefined;
          const rewarmedMsg: Record<string, unknown> = {
            ...entry.msg,
            [INTERNAL_WARMED_KEY]: warmedNonce,
          };
          if (ephemeralDomain !== undefined) {
            ephemeralNonce = randomUUID();
            ephemeralDomains.set(ephemeralNonce, ephemeralDomain);
            rewarmedMsg[INTERNAL_EPHEMERAL_DOMAIN_KEY] = ephemeralNonce;
          }
          entry.seneca.act!(rewarmedMsg, (actErr, actRes) => {
            warmedNonces.delete(warmedNonce);
            if (ephemeralNonce !== undefined) {
              ephemeralDomains.delete(ephemeralNonce);
            }
            entry.reply(actErr, actRes);
            reply(null, { ok: actErr === null });
          });
        },
        (err: unknown) => {
          const error =
            err instanceof Error
              ? err
              : new AccessDeniedError("cold_cache_warm_failed", String(err));
          entry.reply(error);
          reply(null, { ok: false });
        },
      );
  });

  // 0b. Standard gateway pre-warming action (`@seneca/gateway` integration).
  this.add("sys:access,cmd:warm", function accessWarm(msg, reply, meta) {
    const target =
      msg["target"] !== null && typeof msg["target"] === "object"
        ? (msg["target"] as Record<string, unknown>)
        : msg;
    const rawUser = msg["user"];
    const explicitUser: Actor | undefined =
      rawUser !== null &&
      rawUser !== undefined &&
      typeof rawUser === "object" &&
      typeof (rawUser as Record<string, unknown>)["kind"] === "string" &&
      readValue((rawUser as Record<string, unknown>)["id"]) !== undefined
        ? {
            kind: (rawUser as Record<string, unknown>)["kind"] as string,
            id: readValue((rawUser as Record<string, unknown>)["id"])!,
          }
        : undefined;
    const canWarmKept =
      useKeptReachStamps &&
      (opts.loadDomainForUser !== undefined || opts.domain !== undefined);
    if (opts.warmContext === undefined && !canWarmKept) {
      return reply(null, { ok: true, warmed: false });
    }
    Promise.resolve()
      .then(async () => {
        if (opts.warmContext !== undefined) {
          await opts.warmContext(target, meta);
        }
        let warmedStamps: RevisionStamps | undefined;
        if (canWarmKept) {
          const ctx = resolveCtx(opts, target, meta);
          const user = explicitUser ?? ctx.identification?.user;
          if (user !== undefined) {
            const explicitStamps = areValidRevisionStamps(msg["stamps"])
              ? (msg["stamps"] as RevisionStamps)
              : undefined;
            const reqStamps =
              explicitStamps ?? ctx.stamps ?? opts.readStamps?.(user, target, meta);
            const refreshed = await keptCache.refreshAsync({
              user,
              readStampsFirst: () => opts.readStamps?.(user, target, meta) ?? reqStamps,
              readLiveDataAfter: async () => {
                const loaded =
                  opts.loadDomainForUser !== undefined
                    ? await opts.loadDomainForUser(user, target, meta)
                    : getFreshDomain()!;
                return {
                  directory: loaded.directory,
                  owned: loaded.ownedFor(user),
                  limits: loaded.limits ?? NO_LIMITS,
                  extraActors: collectContextActors(ctx),
                  domain: loaded,
                };
              },
              nowMs: clock,
              ...(reqStamps !== undefined ? { requestedStamps: reqStamps } : {}),
            });
            if (refreshed !== undefined) {
              warmedStamps = {
                reach: refreshed.snapshot.reachStamp,
                records: refreshed.snapshot.recordsStamp,
                ...(refreshed.snapshot.boundsStamp !== undefined
                  ? { bounds: refreshed.snapshot.boundsStamp }
                  : {}),
              };
            }
          }
        }
        return warmedStamps;
      })
      .then(
        (warmedStamps) =>
          reply(null, {
            ok: true,
            warmed: true,
            ...(warmedStamps !== undefined ? { stamps: warmedStamps } : {}),
          }),
        (err: unknown) =>
          reply(
            err instanceof Error
              ? err
              : new AccessDeniedError("cold_cache_warm_failed", String(err)),
          ),
      );
  });

  // 0c. Standard gateway kept-cache invalidation action (`sys:access,cmd:invalidate`).
  this.add("sys:access,cmd:invalidate", function accessInvalidate(msg, reply) {
    const rawUser = msg["user"];
    if (
      rawUser !== null &&
      rawUser !== undefined &&
      typeof rawUser === "object" &&
      typeof (rawUser as Record<string, unknown>)["kind"] === "string" &&
      readValue((rawUser as Record<string, unknown>)["id"]) !== undefined
    ) {
      const removed = keptCache.invalidateUser({
        kind: (rawUser as Record<string, unknown>)["kind"] as string,
        id: readValue((rawUser as Record<string, unknown>)["id"])!,
      });
      return reply(null, { ok: true, invalidated: "user", removed });
    }
    keptCache.invalidateAll();
    return reply(null, { ok: true, invalidated: "all" });
  });

  // 1. Non-entity message interception via standard Seneca synchronous inward hook
  //    (with async cold-cache divert and fail-closed refusal for cold `direct$` messages).
  if (typeof this.inward === "function" && opts.guardMessage !== undefined) {
    const guard = opts.guardMessage;
    this.inward((spec) => {
      const msg = spec.data.msg;
      const actdef = spec.ctx["actdef"] as { pattern?: unknown } | undefined;
      let isEntityAction: boolean;
      if (typeof actdef?.pattern === "string") {
        const tokens = actdef.pattern.split(",").map((part) => part.trim());
        isEntityAction =
          tokens.includes("sys:entity") &&
          (tokens.includes("cmd:load") ||
            tokens.includes("cmd:list") ||
            tokens.includes("cmd:save") ||
            tokens.includes("cmd:remove"));
      } else {
        isEntityAction =
          msg["sys"] === "entity" &&
          (msg["cmd"] === "load" ||
            msg["cmd"] === "list" ||
            msg["cmd"] === "save" ||
            msg["cmd"] === "remove");
      }
      const divertNonce = msg[INTERNAL_DIVERT_KEY];
      const isAuthenticatedInternalDivert =
        msg["sys"] === "access" &&
        msg["cmd"] === "divert" &&
        typeof divertNonce === "string" &&
        pendingDiverts.has(divertNonce);
      if (isAuthenticatedInternalDivert || isEntityAction || !guard(msg)) {
        return;
      }

      let alreadyWarmed = false;
      if (INTERNAL_WARMED_KEY in msg) {
        const token = msg[INTERNAL_WARMED_KEY];
        delete msg[INTERNAL_WARMED_KEY];
        if (typeof token === "string" && warmedNonces.delete(token)) {
          alreadyWarmed = true;
        }
      }
      let ephemeralDomain: AccessDomainConfig | undefined;
      if (INTERNAL_EPHEMERAL_DOMAIN_KEY in msg) {
        const ephToken = msg[INTERNAL_EPHEMERAL_DOMAIN_KEY];
        delete msg[INTERNAL_EPHEMERAL_DOMAIN_KEY];
        if (typeof ephToken === "string") {
          ephemeralDomain = ephemeralDomains.get(ephToken);
          ephemeralDomains.delete(ephToken);
        }
      }

      if (!isEffectivelyWarm(msg, spec.data.meta, ephemeralDomain)) {
        const isDirect =
          msg["direct$"] === true || spec.data.meta?.["direct"] === true;
        if (isDirect) {
          return {
            op: "stop",
            out: {
              kind: "error",
              error: new AccessDeniedError(
                "cold_cache_direct_refused",
                "Cold access cache cannot divert a direct$ message",
              ),
            },
          };
        }
        if (alreadyWarmed) {
          return {
            op: "stop",
            out: {
              kind: "error",
              error: new AccessDeniedError(
                "cold_cache_still_cold",
                "Access context remained cold after warming",
              ),
            },
          };
        }
        const origReply = spec.data.reply;
        const actInstance =
          (spec.ctx["seneca"] as SenecaLike | undefined) ?? selfSeneca;
        const divertRunner =
          typeof selfSeneca.act === "function" ? selfSeneca : actInstance;
        if (
          !canWarmAsync ||
          typeof origReply !== "function" ||
          typeof actInstance.act !== "function" ||
          typeof divertRunner.act !== "function"
        ) {
          return {
            op: "stop",
            out: {
              kind: "error",
              error: new AccessDeniedError(
                "cold_cache_divert_unavailable",
                "Access context is cold and async divert is unavailable",
              ),
            },
          };
        }
        // Detach the synchronous Seneca reply callback so `handle_inward_break`
        // stops before executing the target action, then warm asynchronously via
        // `sys:access,cmd:divert` and re-dispatch to `origReply`.
        spec.data.reply = () => {};
        const nonce = randomUUID();
        pendingDiverts.set(nonce, {
          msg: { ...msg },
          ...(spec.data.meta !== undefined ? { meta: spec.data.meta } : {}),
          reply: origReply,
          seneca: actInstance,
        });
        queueMicrotask(() => {
          divertRunner.act!(
            { sys: "access", cmd: "divert", [INTERNAL_DIVERT_KEY]: nonce },
            () => {},
          );
        });
        return { op: "stop", out: { kind: "result", result: undefined } };
      }

      const ctx = resolveCtx(opts, msg, spec.data.meta);

      if (hasDomainConfig) {
        const origin = toDomainOrigin(ctx);
        if (ORIGINS[origin.kind].alwaysRefused) {
          return {
            op: "stop",
            out: {
              kind: "error",
              error: new AccessDeniedError("access_denied", "Outside-origin message refused"),
            },
          };
        }
        const snapRes = resolveDomainSnapshot(msg, spec.data.meta, ctx, origin, ephemeralDomain);
        if (!snapRes.ok) {
          return { op: "stop", out: { kind: "error", error: snapRes.error } };
        }
        const scope = ctx.context ?? [];
        const msgQuery = readQuery(msg);
        const evaluateMessageWithSnap = (
          snap: OkDomainSnapshot,
          useFast: boolean,
        ): { readonly ok: true; readonly allowed: boolean } | { readonly ok: false; readonly error: AccessDeniedError } => {
          const { domain, directory, owned, limits } = snap;
          const actingRes = buildDomainActingQuery(domain, ctx, origin, directory);
          if (!actingRes.ok) {
            return { ok: false, error: actingRes.error };
          }
          let allowed: boolean;
          if (!useFast) {
            allowed = allowsMessageFrom(
              directory,
              domain.kinds,
              owned,
              limits,
              scope,
              msgQuery,
              actingRes.query,
              origin,
            );
          } else if (origin.kind === "identified") {
            allowed = checkMessageBoundedPrepared(
              directory,
              domain.kinds,
              owned,
              limits,
              origin.who,
              scope,
              msgQuery,
              actingRes.query,
            );
          } else if (origin.kind === "system") {
            allowed = checkPreparedMessage(
              getPreparedPolicy(limits.system ?? NOTHING),
              msgQuery,
              actingRes.query,
            );
          } else {
            allowed = false;
          }
          return { ok: true, allowed };
        };

        let evalRes:
          | { readonly ok: true; readonly allowed: boolean }
          | { readonly ok: false; readonly error: AccessDeniedError };
        try {
          evalRes = evaluateMessageWithSnap(snapRes, usePreparedRouter);
        } catch (err) {
          if (!(err instanceof UncapturedSnapshotActorError)) {
            throw err;
          }
          const live = getFreshDomain() ?? ephemeralDomain;
          if (live === undefined) {
            return {
              op: "stop",
              out: {
                kind: "error",
                error: new AccessDeniedError(
                  "cold_cache_still_cold",
                  "Live domain is unavailable for uncaptured snapshot actor fallback",
                ),
              },
            };
          }
          evalRes = evaluateMessageWithSnap(
            {
              ok: true,
              domain: live,
              directory: live.directory,
              owned:
                origin.kind === "identified"
                  ? live.ownedFor(origin.who.user)
                  : () => NOTHING,
              limits: resolveDomainLimits(live, ctx, opts),
            },
            false,
          );
        }
        if (!evalRes.ok) {
          return { op: "stop", out: { kind: "error", error: evalRes.error } };
        }
        if (!evalRes.allowed) {
          return {
            op: "stop",
            out: {
              kind: "error",
              error: new AccessDeniedError("access_denied", "Message access denied"),
            },
          };
        }
        return;
      }

      const eff = getEffectivePolicy(ctx, opts);
      if (eff.refused) {
        return {
          op: "stop",
          out: {
            kind: "error",
            error: new AccessDeniedError("access_denied", "Outside-origin message refused"),
          },
        };
      }
      const checked = checkMessageDirect(
        eff.policy,
        readQuery(msg),
        ctx,
        usePreparedRouter,
        getPreparedPolicy,
      );
      if (!checked.ok) {
        return {
          op: "stop",
          out: {
            kind: "error",
            error: new AccessDeniedError("name_error", `Invalid actor field name: ${checked.error.kind}`, checked.error),
          },
        };
      }
      if (!checked.value) {
        return {
          op: "stop",
          out: {
            kind: "error",
            error: new AccessDeniedError("access_denied", "Message access denied"),
          },
        };
      }
      return;
    });
  }

  // 2. Prior-layered `sys:entity,cmd:load` (refused load returns null per ruling).
  registerEntityCmd("load", function accessLoad(msg, reply, meta) {
    const nonce = msg[INTERNAL_LOAD_KEY];
    if (typeof nonce === "string" && internalLoadNonces.delete(nonce)) {
      const cleanMsg = { ...msg };
      delete cleanMsg[INTERNAL_LOAD_KEY];
      return this.prior(cleanMsg, reply);
    }
    ensureWarmAsync(msg, meta, reply, (ephemeralDomain) => {
      const { storeProfile } = resolveEffectiveStore(msg);
      const ctx = resolveCtx(opts, msg, meta);
      const origQ =
        msg["q"] !== null && typeof msg["q"] === "object"
          ? (msg["q"] as Record<string, unknown>)
          : undefined;
      const callerFields =
        origQ !== undefined &&
        Array.isArray(origQ["fields$"]) &&
        origQ["fields$"].every((f): f is string => typeof f === "string")
          ? (origQ["fields$"] as string[])
          : undefined;
      // Plain load always fetches full entity for authorization before projecting to callerFields.
      const loadPriorMsg =
        callerFields !== undefined && origQ !== undefined
          ? (() => {
              const qWithoutFields = { ...origQ };
              delete qWithoutFields["fields$"];
              return { ...msg, q: qWithoutFields };
            })()
          : msg;

      if (hasDomainConfig) {
        const origin = toDomainOrigin(ctx);
        if (ORIGINS[origin.kind].alwaysRefused) {
          return reply(null, null);
        }
        const snapRes = resolveDomainSnapshot(msg, meta, ctx, origin, ephemeralDomain);
        if (!snapRes.ok) return reply(snapRes.error);
        const scope = ctx.context ?? [];
        const msgQuery = readQuery(msg);
        const selfLoad = this;

        const runDomainLoad = (
          snap: OkDomainSnapshot,
          allowFallback: boolean,
          hasPrefetched: boolean,
          prefetchedEntity?: unknown,
        ) => {
          const fallbackLive = (hasEnt: boolean, entVal?: unknown) => {
            loadFreshLiveSnapshot(msg, meta, ctx, origin, (liveErr, liveSnap) => {
              if (liveErr || liveSnap === undefined) return reply(liveErr);
              runDomainLoad(liveSnap, false, hasEnt, entVal);
            });
          };

          const { domain, directory, owned, limits } = snap;
          const entityKind = domain.entityKindFor(msg);
          if (entityKind === undefined) {
            return reply(null, null);
          }

          let actingRes: ReturnType<typeof buildDomainActingQuery>;
          try {
            actingRes = buildDomainActingQuery(domain, ctx, origin, directory);
          } catch (err) {
            if (allowFallback && err instanceof UncapturedSnapshotActorError) {
              return fallbackLive(hasPrefetched, prefetchedEntity);
            }
            throw err;
          }
          if (!actingRes.ok) return reply(actingRes.error);

          // Zero-read short-circuit when `conditionBounded` / `mirroredConditionBounded` folds to `NEVER`
          // or `requestScopeTokensBounded` is empty (`Directory.not_allowsEntityBounded_of_conditionBounded_never`,
          // only when `loadRefusal === "return_null"` and without assuming non-ID `origQ` filters).
          if (!hasPrefetched && useBoundsPushdown && opts.loadRefusal === "return_null") {
            let compiled: CompiledPushdown | undefined;
            try {
              const sf = useSpecialFields
                ? (domain.specialFieldsFor?.(entityKind, msg) ?? opts.specialFieldsFor?.(msg))
                : undefined;
              const directSf = withoutTokenField(sf);
              compiled =
                origin.kind === "identified"
                  ? compileDomainPushdown({
                      dir: directory,
                      kinds: domain.kinds,
                      owned,
                      limits,
                      who: origin.who,
                      context: scope,
                      entityKind,
                      message: msgQuery,
                      acting: actingRes.query,
                      ...(ctx.onceRecords !== undefined ? { onceRecords: ctx.onceRecords } : {}),
                      ...(ctx.declarations !== undefined ? { declarations: ctx.declarations } : {}),
                      ...(sf !== undefined
                        ? { specialFields: sf, reservedPrefix: opts.reservedPrefix }
                        : {}),
                      normalize: useConditionNormalize,
                      projectFields: false,
                      store: storeProfile,
                    })
                  : origin.kind === "system"
                    ? compileDirectPushdown({
                        policy: limits.system ?? NOTHING,
                        message: msgQuery,
                        acting: actingRes.query,
                        ...(ctx.onceRecords !== undefined ? { onceRecords: ctx.onceRecords } : {}),
                        ...(ctx.declarations !== undefined ? { declarations: ctx.declarations } : {}),
                        ...(directSf !== undefined
                          ? { specialFields: directSf, reservedPrefix: opts.reservedPrefix }
                          : {}),
                        normalize: useConditionNormalize,
                        projectFields: false,
                        store: storeProfile,
                      })
                    : undefined;
            } catch (err) {
              if (allowFallback && err instanceof UncapturedSnapshotActorError) {
                return fallbackLive(false);
              }
              throw err;
            }
            if (compiled?.shortCircuitNever === true) {
              return reply(null, null);
            }
          }

          const checkFetchedEntity = (entity: unknown) => {
            if (entity === null || entity === undefined) return reply(null, null);
            const entRes = buildDomainEntityQuery(ctx, entity);
            if (!entRes.ok) return reply(entRes.error);
            let allowed: boolean;
            try {
              if (!usePreparedRouter || !allowFallback) {
                allowed = allowsOperationFrom(
                  directory,
                  domain.kinds,
                  owned,
                  limits,
                  scope,
                  entityKind,
                  msgQuery,
                  actingRes.query,
                  { kind: "load", stored: entRes.query },
                  origin,
                );
              } else if (origin.kind === "identified") {
                allowed = prepareEntityRequest(
                  directory,
                  domain.kinds,
                  owned,
                  limits,
                  origin.who,
                  scope,
                  entityKind,
                  msgQuery,
                  actingRes.query,
                ).check(entRes.query);
              } else if (origin.kind === "system") {
                allowed = checkPreparedEntity(
                  getPreparedPolicy(limits.system ?? NOTHING),
                  msgQuery,
                  actingRes.query,
                  entRes.query,
                );
              } else {
                allowed = false;
              }
            } catch (err) {
              if (allowFallback && err instanceof UncapturedSnapshotActorError) {
                return fallbackLive(true, entity);
              }
              throw err;
            }
            if (!allowed) {
              return opts.loadRefusal === "return_null"
                ? reply(null, null)
                : reply(new AccessDeniedError("access_denied", "Entity load denied"));
            }
            return reply(null, projectEntityToFields(entity, callerFields));
          };

          if (hasPrefetched) {
            return checkFetchedEntity(prefetchedEntity);
          }
          selfLoad.prior(loadPriorMsg, (err, entity) => {
            if (err) return reply(err);
            return checkFetchedEntity(entity);
          });
        };

        runDomainLoad(snapRes, true, false);
        return;
      }

      const eff = getEffectivePolicy(ctx, opts);
      if (eff.refused) {
        return reply(null, null);
      }
      if (useBoundsPushdown && opts.loadRefusal === "return_null") {
        const actorNameErr = checkActorNames(ctx.actorFields ?? []);
        if (actorNameErr === undefined) {
          const directSf = useSpecialFields ? opts.specialFieldsFor?.(msg) : undefined;
          const compiled = compileDirectPushdown({
            policy: eff.policy,
            message: readQuery(msg),
            ...(ctx.system !== undefined ? { system: ctx.system } : {}),
            ...(ctx.actorFields !== undefined ? { actorFields: ctx.actorFields } : {}),
            ...(ctx.onceRecords !== undefined ? { onceRecords: ctx.onceRecords } : {}),
            ...(ctx.declarations !== undefined ? { declarations: ctx.declarations } : {}),
            ...(directSf !== undefined
              ? { specialFields: directSf, reservedPrefix: opts.reservedPrefix }
              : {}),
            normalize: useConditionNormalize,
            projectFields: false,
            store: storeProfile,
          });
          if (compiled?.shortCircuitNever === true) {
            return reply(null, null);
          }
        }
      }
      this.prior(loadPriorMsg, (err, entity) => {
        if (err) return reply(err);
        if (entity === null || entity === undefined) return reply(null, null);
        const res = checkOneEntityDirect(
          eff.policy,
          readQuery(msg),
          ctx,
          entity,
          usePreparedRouter,
          getPreparedPolicy,
        );
        if (!res.ok) {
          return reply(new AccessDeniedError("name_error", `Invalid check name: ${res.error.kind}`, res.error));
        }
        if (!res.value) {
          return opts.loadRefusal === "return_null"
            ? reply(null, null)
            : reply(new AccessDeniedError("access_denied", "Entity load denied"));
        }
        return reply(null, projectEntityToFields(entity, callerFields));
      });
    });
  });

  // 3. Prior-layered `sys:entity,cmd:list` (each returned entity checked as load).
  registerEntityCmd("list", function accessList(msg, reply, meta) {
    const selfInstance = this;
    ensureWarmAsync(msg, meta, reply, (ephemeralDomain) => {
      const { storeCfg, storeProfile } = resolveEffectiveStore(msg);
      const ctx = resolveCtx(opts, msg, meta);
      const origQ =
        msg["q"] !== null && typeof msg["q"] === "object"
          ? (msg["q"] as Record<string, unknown>)
          : undefined;
      const callerFields =
        origQ !== undefined &&
        Array.isArray(origQ["fields$"]) &&
        origQ["fields$"].every((f): f is string => typeof f === "string")
          ? (origQ["fields$"] as string[])
          : undefined;
      const pagination = parseListPagination(origQ);
      // Do not statically project away columns when opaque `derivedFor` / `recordsFor`
      // callbacks may inspect arbitrary stored entity fields.
      const canProjectFields =
        useFieldProjection &&
        ctx.derivedFor === undefined &&
        ctx.recordsFor === undefined;

      type RowCheckResult =
        | { readonly ok: true; readonly allowed: boolean }
        | { readonly ok: false; readonly error: AccessDeniedError };

      const filterAndPaginate = (
        items: readonly unknown[],
        checkRow: (entity: unknown) => RowCheckResult,
        exactPushed: boolean,
      ):
        | { readonly ok: true; readonly rows: unknown[] }
        | { readonly ok: false; readonly error: AccessDeniedError } => {
        const needSlice = pagination.hasPagination && pagination.standard && !exactPushed;
        const targetCount =
          needSlice && pagination.limit !== undefined
            ? pagination.skip + pagination.limit
            : Infinity;
        const passed: unknown[] = [];
        for (const entity of items) {
          if (passed.length >= targetCount) break;
          const res = checkRow(entity);
          if (!res.ok) return res;
          if (res.allowed) {
            passed.push(projectEntityToFields(entity, callerFields));
          }
        }
        if (!needSlice) {
          return { ok: true, rows: passed };
        }
        const end =
          pagination.limit !== undefined ? pagination.skip + pagination.limit : undefined;
        return { ok: true, rows: passed.slice(pagination.skip, end) };
      };

      // Build prior message for single-stream execution (`exactPushed` keeps `skip$`/`limit$`;
      // non-exact standard pagination strips `skip$`/`limit$` so unauthorized rows never
      // under-fill or shift offsets, matching `Limited.lean`).
      const buildSingleStreamPriorMsg = (
        compiled: CompiledPushdown | undefined,
        exactPushed: boolean,
      ): Record<string, unknown> => {
        const nonStandardPagination = pagination.hasPagination && !pagination.standard;
        const baseQ =
          pagination.hasPagination && pagination.standard && !exactPushed
            ? stripPaginationFromQuery(origQ)
            : origQ;
        if (compiled !== undefined && useBoundsPushdown && !nonStandardPagination) {
          const { q } = buildPriorListQuery(baseQ, compiled, storeCfg.applyConditionToQuery);
          return { ...msg, q };
        }
        if (baseQ !== undefined) {
          if (callerFields !== undefined) {
            if (canProjectFields && compiled?.projectedFields !== undefined) {
              const merged = [...new Set([...callerFields, ...compiled.projectedFields])];
              const qWithFields = cloneQueryPreservingOwn(baseQ);
              qWithFields["fields$"] = merged;
              return { ...msg, q: qWithFields };
            }
            const qWithoutFields = cloneQueryPreservingOwn(baseQ, new Set(["fields$"]));
            return { ...msg, q: qWithoutFields };
          }
          if (baseQ !== origQ) {
            return { ...msg, q: baseQ };
          }
        }
        return msg;
      };

      const runSingleStream = (
        compiled: CompiledPushdown | undefined,
        checkRow: (entity: unknown) => RowCheckResult,
        onUncaptured?: () => void,
      ) => {
        const exactPushed =
          useKwayPagedPlan &&
          useBoundsPushdown &&
          pagination.hasPagination &&
          pagination.standard &&
          compiled !== undefined &&
          canPushExactPagination(
            compiled,
            origQ,
            storeCfg.storeQueryExact,
            storeCfg.applyConditionToQuery !== undefined,
          );
        const priorMsg = buildSingleStreamPriorMsg(compiled, exactPushed);
        selfInstance.prior(priorMsg, (err, list) => {
          if (err) return reply(err);
          const items = Array.isArray(list) ? list : [];
          let filtered: ReturnType<typeof filterAndPaginate>;
          try {
            filtered = filterAndPaginate(items, checkRow, exactPushed);
          } catch (filterErr) {
            if (onUncaptured !== undefined && filterErr instanceof UncapturedSnapshotActorError) {
              return onUncaptured();
            }
            throw filterErr;
          }
          if (!filtered.ok) return reply(filtered.error);
          return reply(null, filtered.rows);
        });
      };

      const hasAdjacentTie = (
        items: readonly unknown[],
        compare: (a: unknown, b: unknown) => number,
      ): boolean => {
        for (let i = 1; i < items.length; i++) {
          if (compare(items[i - 1], items[i]) === 0) return true;
        }
        return false;
      };

      const executeListPlan = (
        compiled: CompiledPushdown | undefined,
        checkRow: (entity: unknown) => RowCheckResult,
        onUncaptured?: () => void,
      ) => {
        if ((useBoundsPushdown || useKwayPagedPlan) && compiled?.shortCircuitNever === true) {
          return reply(null, []);
        }
        if (useKwayPagedPlan && storeCfg.strictKeyedStore === true) {
          if (pagination.hasPagination && !pagination.standard) {
            return reply(
              new AccessDeniedError(
                "keyed_plan_refused",
                "Strict keyed store refused list query with non-standard pagination",
              ),
            );
          }
          if (compiled?.keyedPlan === undefined || compiled.keyedPlanRefused === true) {
            return reply(
              new AccessDeniedError(
                "keyed_plan_refused",
                "Strict keyed store refused list query without a complete KeyedRead plan",
              ),
            );
          }
          if (compiled.keyedPlan.length === 0) {
            return reply(null, []);
          }
        }

        // Stage 6 keyed K-way branch path (`Keys.filter_readPlan`,
        // `PagedPlan.fastKeyedLimitedBounded_eq_visibleBounded`).
        // Activates for stores advertising the `"keyed"` ability (e.g. `dynamoStore`),
        // or when `keyedReadToQuery` / `strictKeyedStore` is explicitly configured.
        const wantsKeyedReads =
          storeProfile.supportsKeyed ||
          storeCfg.keyedReadToQuery !== undefined ||
          storeCfg.strictKeyedStore === true;
        if (
          useKwayPagedPlan &&
          wantsKeyedReads &&
          compiled?.keyedPlan !== undefined &&
          (!pagination.hasPagination || pagination.standard)
        ) {
          const reads = compiled.keyedPlan;
          if (reads.length === 0) {
            return reply(null, []);
          }
          const hasConflict =
            storeCfg.keyedReadToQuery === undefined &&
            reads.some((r) => keyedReadConflictsWithOrigQ(origQ, r));
          if (hasConflict) {
            if (storeCfg.strictKeyedStore === true) {
              return reply(
                new AccessDeniedError(
                  "keyed_plan_refused",
                  "Strict keyed store refused list query whose query fields conflict with KeyedRead keys",
                ),
              );
            }
          } else if (reads.length === 1) {
            const branchQ = buildKeyedReadQuery(
              origQ,
              reads[0]!,
              compiled,
              storeProfile.abilities,
              {
                ...(storeCfg.keyedReadToQuery !== undefined
                  ? { customKeyedToQuery: storeCfg.keyedReadToQuery }
                  : {}),
              },
            );
            selfInstance.prior({ ...msg, q: branchQ }, (err, list) => {
              if (err) return reply(err);
              const items = Array.isArray(list) ? list : [];
              let filtered: ReturnType<typeof filterAndPaginate>;
              try {
                filtered = filterAndPaginate(items, checkRow, false);
              } catch (filterErr) {
                if (onUncaptured !== undefined && filterErr instanceof UncapturedSnapshotActorError) {
                  return onUncaptured();
                }
                throw filterErr;
              }
              if (!filtered.ok) return reply(filtered.error);
              return reply(null, filtered.rows);
            });
            return;
          } else {
            const rankFn = storeCfg.rankEntity;
            const sortFields = rankFn === undefined ? extractSortFields(origQ) : undefined;
            const compare =
              rankFn !== undefined
                ? (a: unknown, b: unknown) => rankFn(a, msg) - rankFn(b, msg)
                : (comparatorFromSortQuery(origQ) ??
                  (storeCfg.strictKeyedStore === true ? compareEntityById : undefined));
            if (compare !== undefined) {
              const branchResults: unknown[][] = [];
              const dispatchBranch = (idx: number) => {
                if (idx >= reads.length) {
                  const sortedBranches = branchResults.map((branch) =>
                    isSortedBy(branch, compare) ? branch : [...branch].sort(compare),
                  );
                  const merged = mergeManyOrdered(compare, sortedBranches);
                  const deduped = dedupRawById(merged, extractEntityScalarId);
                  // `PagedPlan.limitedPlan_eq_limited` requires a strict global rank
                  // (`StrictRank`). If distinct entities tie under `compare` on a non-strict
                  // store, fall back to the single-stream read so store-native tie order
                  // matches the plain path identically!
                  if (storeCfg.strictKeyedStore !== true && hasAdjacentTie(deduped, compare)) {
                    return runSingleStream(compiled, checkRow, onUncaptured);
                  }
                  let filtered: ReturnType<typeof filterAndPaginate>;
                  try {
                    filtered = filterAndPaginate(deduped, checkRow, false);
                  } catch (filterErr) {
                    if (
                      onUncaptured !== undefined &&
                      filterErr instanceof UncapturedSnapshotActorError
                    ) {
                      return onUncaptured();
                    }
                    throw filterErr;
                  }
                  if (!filtered.ok) return reply(filtered.error);
                  return reply(null, filtered.rows);
                }
                const branchQ = buildKeyedReadQuery(
                  origQ,
                  reads[idx]!,
                  compiled,
                  storeProfile.abilities,
                  {
                    ...(storeCfg.keyedReadToQuery !== undefined
                      ? { customKeyedToQuery: storeCfg.keyedReadToQuery }
                      : {}),
                    ...(sortFields !== undefined ? { extraRequiredFields: sortFields } : {}),
                    ...(rankFn !== undefined ? { stripFieldsForRank: true } : {}),
                  },
                );
                selfInstance.prior({ ...msg, q: branchQ }, (err, list) => {
                  if (err) return reply(err);
                  branchResults.push(Array.isArray(list) ? list : []);
                  dispatchBranch(idx + 1);
                });
              };
              dispatchBranch(0);
              return;
            }
          }
        }

        // Single-stream path: push `skip$`/`limit$` ONLY when `canPushExactPagination`
        // proves `Store.readLimited_eq_limited`; otherwise strip `skip$`/`limit$` and
        // run early-stopping `filterAndPaginate`.
        runSingleStream(compiled, checkRow, onUncaptured);
      };

      if (hasDomainConfig) {
        const origin = toDomainOrigin(ctx);
        if (ORIGINS[origin.kind].alwaysRefused) {
          return reply(null, []);
        }
        const snapRes = resolveDomainSnapshot(msg, meta, ctx, origin, ephemeralDomain);
        if (!snapRes.ok) return reply(snapRes.error);
        const loadQuery = toLoadMessageQuery(msg);
        const scope = ctx.context ?? [];

        const runDomainList = (snap: OkDomainSnapshot, allowFallback: boolean) => {
          const fallbackLive = () => {
            loadFreshLiveSnapshot(msg, meta, ctx, origin, (liveErr, liveSnap) => {
              if (liveErr || liveSnap === undefined) return reply(liveErr);
              runDomainList(liveSnap, false);
            });
          };

          const { domain, directory, owned, limits } = snap;
          const entityKind = domain.entityKindFor(msg);
          if (entityKind === undefined) {
            return reply(null, []);
          }

          let actingRes: ReturnType<typeof buildDomainActingQuery>;
          try {
            actingRes = buildDomainActingQuery(domain, ctx, origin, directory);
          } catch (err) {
            if (allowFallback && err instanceof UncapturedSnapshotActorError) {
              return fallbackLive();
            }
            throw err;
          }
          if (!actingRes.ok) return reply(actingRes.error);
          if (pagination.standard && pagination.limit === 0) {
            return reply(null, []);
          }

          const extraBoundKeys = ctx.extraBoundKeys ?? domain.extraBoundKeys;
          let compiled: CompiledPushdown | undefined;
          let preparedReq: ReturnType<typeof prepareEntityRequest> | undefined;
          try {
            if (useBoundsPushdown || canProjectFields || useKwayPagedPlan) {
              const sf = useSpecialFields
                ? (domain.specialFieldsFor?.(entityKind, msg) ?? opts.specialFieldsFor?.(msg))
                : undefined;
              const directSf = withoutTokenField(sf);
              if (origin.kind === "identified") {
                compiled = compileDomainPushdown({
                  dir: directory,
                  kinds: domain.kinds,
                  owned,
                  limits,
                  who: origin.who,
                  context: scope,
                  entityKind,
                  message: loadQuery,
                  acting: actingRes.query,
                  ...(origQ !== undefined ? { origQ } : {}),
                  ...(ctx.onceRecords !== undefined ? { onceRecords: ctx.onceRecords } : {}),
                  ...(ctx.declarations !== undefined ? { declarations: ctx.declarations } : {}),
                  ...(extraBoundKeys !== undefined ? { extraBoundKeys } : {}),
                  ...(sf !== undefined
                    ? { specialFields: sf, reservedPrefix: opts.reservedPrefix }
                    : {}),
                  normalize: useConditionNormalize,
                  projectFields: canProjectFields,
                  store: storeProfile,
                });
              } else if (origin.kind === "system") {
                compiled = compileDirectPushdown({
                  policy: limits.system ?? NOTHING,
                  message: loadQuery,
                  acting: actingRes.query,
                  ...(origQ !== undefined ? { origQ } : {}),
                  ...(ctx.onceRecords !== undefined ? { onceRecords: ctx.onceRecords } : {}),
                  ...(ctx.declarations !== undefined ? { declarations: ctx.declarations } : {}),
                  ...(directSf !== undefined
                    ? { specialFields: directSf, reservedPrefix: opts.reservedPrefix }
                    : {}),
                  normalize: useConditionNormalize,
                  projectFields: canProjectFields,
                  store: storeProfile,
                });
              }
            }

            // Compile pinned Patrun router + static bounds ONCE per list!
            if (usePreparedRouter && origin.kind === "identified") {
              preparedReq = prepareEntityRequest(
                directory,
                domain.kinds,
                owned,
                limits,
                origin.who,
                scope,
                entityKind,
                loadQuery,
                actingRes.query,
              );
            }
          } catch (err) {
            if (allowFallback && err instanceof UncapturedSnapshotActorError) {
              return fallbackLive();
            }
            throw err;
          }

          const preparedSystem =
            usePreparedRouter && origin.kind === "system"
              ? getPreparedPolicy(limits.system ?? NOTHING)
              : undefined;

          executeListPlan(
            compiled,
            (entity) => {
              const entRes = buildDomainEntityQuery(ctx, entity);
              if (!entRes.ok) return { ok: false, error: entRes.error };
              let allowed: boolean;
              if (preparedReq !== undefined) {
                allowed = preparedReq.check(entRes.query);
              } else if (preparedSystem !== undefined) {
                allowed = checkPreparedEntity(
                  preparedSystem,
                  loadQuery,
                  actingRes.query,
                  entRes.query,
                );
              } else {
                allowed = allowsOperationFrom(
                  directory,
                  domain.kinds,
                  owned,
                  limits,
                  scope,
                  entityKind,
                  loadQuery,
                  actingRes.query,
                  { kind: "load", stored: entRes.query },
                  origin,
                );
              }
              return { ok: true, allowed };
            },
            allowFallback ? fallbackLive : undefined,
          );
        };

        runDomainList(snapRes, true);
        return;
      }

      const eff = getEffectivePolicy(ctx, opts);
      if (eff.refused) {
        return reply(null, []);
      }
      const actorNameErr = checkActorNames(ctx.actorFields ?? []);
      if (pagination.standard && pagination.limit === 0) {
        if (actorNameErr !== undefined) {
          return reply(
            new AccessDeniedError(
              "name_error",
              `Invalid actor field name: ${actorNameErr.kind}`,
              actorNameErr,
            ),
          );
        }
        return reply(null, []);
      }

      const loadQuery = toLoadMessageQuery(msg);
      let compiled: CompiledPushdown | undefined;
      if ((useBoundsPushdown || canProjectFields || useKwayPagedPlan) && actorNameErr === undefined) {
        const directSf = useSpecialFields ? opts.specialFieldsFor?.(msg) : undefined;
        compiled = compileDirectPushdown({
          policy: eff.policy,
          message: loadQuery,
          ...(ctx.system !== undefined ? { system: ctx.system } : {}),
          ...(ctx.actorFields !== undefined ? { actorFields: ctx.actorFields } : {}),
          ...(origQ !== undefined ? { origQ } : {}),
          ...(ctx.onceRecords !== undefined ? { onceRecords: ctx.onceRecords } : {}),
          ...(ctx.declarations !== undefined ? { declarations: ctx.declarations } : {}),
          ...(directSf !== undefined
            ? { specialFields: directSf, reservedPrefix: opts.reservedPrefix }
            : {}),
          normalize: useConditionNormalize,
          projectFields: canProjectFields,
          store: storeProfile,
        });
      }

      executeListPlan(compiled, (entity) => {
        const res = checkOneEntityDirect(
          eff.policy,
          loadQuery,
          ctx,
          entity,
          usePreparedRouter,
          getPreparedPolicy,
        );
        if (!res.ok) {
          return {
            ok: false,
            error: new AccessDeniedError(
              "name_error",
              `Invalid check name: ${res.error.kind}`,
              res.error,
            ),
          };
        }
        return { ok: true, allowed: res.value };
      });
    });
  });

  // 4. Prior-layered `sys:entity,cmd:save` (create fills + checks; update fetches raw stored + checks both).
  registerEntityCmd("save", function accessSave(msg, reply, meta) {
    ensureWarmAsync(msg, meta, reply, (ephemeralDomain) => {
      const ctx = resolveCtx(opts, msg, meta);
      const ent = msg["ent"];
      const saveQuery = readQuery(msg);

      if (hasDomainConfig) {
        const origin = toDomainOrigin(ctx);
        if (ORIGINS[origin.kind].alwaysRefused) {
          return reply(new AccessDeniedError("access_denied", "Entity save denied"));
        }
        const snapRes = resolveDomainSnapshot(msg, meta, ctx, origin, ephemeralDomain);
        if (!snapRes.ok) return reply(snapRes.error);
        const sentRes = buildDomainEntityQuery(ctx, ent);
        if (!sentRes.ok) return reply(sentRes.error);
        const selfSave = this;

        const priorSave = (saveMsg: Record<string, unknown>) => {
          if (useKeptReachStamps && ctx.joined !== undefined) {
            return selfSave.prior(saveMsg, (saveErr, savedRes) => {
              if (!saveErr) {
                keptCache.invalidateAll();
              }
              reply(saveErr, savedRes);
            });
          }
          return selfSave.prior(saveMsg, reply);
        };

        const runDomainSave = (
          snap: OkDomainSnapshot,
          allowFallback: boolean,
          hasPrefetched: boolean,
          prefetchedStored?: unknown,
        ) => {
          const fallbackLive = (hasStored: boolean, storedVal?: unknown) => {
            loadFreshLiveSnapshot(msg, meta, ctx, origin, (liveErr, liveSnap) => {
              if (liveErr || liveSnap === undefined) return reply(liveErr);
              runDomainSave(liveSnap, false, hasStored, storedVal);
            });
          };

          const { domain, directory, owned, limits } = snap;
          const entityKind = domain.entityKindFor(msg);
          if (entityKind === undefined) {
            return reply(new AccessDeniedError("access_denied", "Unknown entity kind"));
          }
          // `domain.policyFields` is not snapshotted in `KeptAccessCache`; evaluate the
          // complete live domain atomically for saves of kinds that declare `names` so
          // cached memberships can never mix with moved naming-policy scopes.
          if (
            allowFallback &&
            useKeptReachStamps &&
            (entityKind.names?.length ?? 0) > 0 &&
            domain.policyFields !== undefined
          ) {
            return fallbackLive(hasPrefetched, prefetchedStored);
          }

          let actingRes: ReturnType<typeof buildDomainActingQuery>;
          try {
            actingRes = buildDomainActingQuery(domain, ctx, origin, directory);
          } catch (err) {
            if (allowFallback && err instanceof UncapturedSnapshotActorError) {
              return fallbackLive(hasPrefetched, prefetchedStored);
            }
            throw err;
          }
          if (!actingRes.ok) return reply(actingRes.error);

          const finishDomainSave = (storedRaw: unknown) => {
            let save: Save;
            if (storedRaw !== null && storedRaw !== undefined) {
              const storedRes = buildDomainEntityQuery(ctx, storedRaw);
              if (!storedRes.ok) return reply(storedRes.error);
              save = { kind: "update", stored: storedRes.query, sent: sentRes.query };
            } else {
              save = { kind: "create", sent: sentRes.query };
            }
            const scope = ctx.context ?? [];
            const policies = domain.policyFields ?? (() => undefined);

            const sf = useSpecialFields
              ? (domain.specialFieldsFor?.(entityKind, msg) ?? opts.specialFieldsFor?.(msg))
              : undefined;

            let entToPersist: unknown;
            try {
              if (sf !== undefined) {
                const sfValid = validateSpecialFieldsConfig(
                  domain.kinds,
                  entityKind,
                  sf,
                  opts.reservedPrefix,
                );
                if (!sfValid.ok) {
                  return reply(
                    new AccessDeniedError("invalid_special_fields_config", sfValid.reason),
                  );
                }
                const baseStored = storedFrom(
                  directory,
                  domain.kinds,
                  scope,
                  entityKind,
                  save,
                  origin,
                );
                if (
                  !baseStored.has(markField("id")) &&
                  specialFieldsDependOnId(sf, domain.kinds, entityKind)
                ) {
                  return reply(
                    new AccessDeniedError(
                      "id_required_for_special_fields",
                      "Entity save requires an explicit id when configured special fields depend on id",
                    ),
                  );
                }
                const entWithOwners = applyFilledOwnershipFields(domain.kinds, ent, baseStored);
                const rawSentObj =
                  entWithOwners !== null && typeof entWithOwners === "object"
                    ? (entWithOwners as Record<string, unknown>)
                    : {};
                const sentRecords = resolveEntityRecords(ctx, rawSentObj);
                const stampedScalarQuery = stampSpecialFieldsQuery(baseStored, sf, sentRecords);
                const tokenValues =
                  sf.tokenField !== undefined
                    ? entityScopeTokens(domain.kinds, entityKind, stampedScalarQuery)
                    : undefined;
                const stampedEnt = applyStampedEntityFields(
                  domain.kinds,
                  ent,
                  stampedScalarQuery,
                  sf,
                  tokenValues,
                );
                // Rebuild record & derived authorization facts from the actual materialized
                // stamped entity so client-spoofed special-field values cannot leak into
                // `derivedFor` or `recordsFor` (`Helper.write_ignores_client`).
                const rebuiltRes = buildDomainEntityQuery(ctx, stampedEnt);
                if (!rebuiltRes.ok) return reply(rebuiltRes.error);
                const stampedQuery = rebuiltRes.query;

                const checkOp =
                  origin.kind === "identified"
                    ? (op: EntityOperation) =>
                        allowsOperationPlaced(
                          directory,
                          domain.kinds,
                          owned,
                          limits,
                          origin.who,
                          scope,
                          entityKind,
                          saveQuery,
                          actingRes.query,
                          op,
                        )
                    : (op: EntityOperation) =>
                        allowsOperation(limits.system ?? NOTHING, saveQuery, actingRes.query, op);
                const membershipOk =
                  ctx.joined === undefined ||
                  carriesScopeOf(directory, domain.kinds, entityKind, stampedQuery, ctx.joined);
                const keysOk = sf.keys === undefined || keysCarries(sf.keys, stampedQuery);
                const allowed =
                  membershipOk &&
                  allowsSaveWith(
                    directory,
                    domain.kinds,
                    policies,
                    entityKind,
                    stampedQuery,
                    save,
                    checkOp,
                  ) &&
                  keysOk;
                if (!allowed) {
                  return reply(new AccessDeniedError("access_denied", "Entity save denied"));
                }
                entToPersist = stampedEnt;
              } else {
                let allowed: boolean;
                if (ctx.joined !== undefined) {
                  if (origin.kind === "identified") {
                    allowed = allowsMembershipSave(
                      directory,
                      domain.kinds,
                      owned,
                      limits,
                      policies,
                      origin.who,
                      scope,
                      entityKind,
                      saveQuery,
                      actingRes.query,
                      save,
                      ctx.joined,
                    );
                  } else if (origin.kind === "system") {
                    allowed = allowsSystemMembershipSave(
                      directory,
                      domain.kinds,
                      limits,
                      policies,
                      scope,
                      entityKind,
                      saveQuery,
                      actingRes.query,
                      save,
                      ctx.joined,
                    );
                  } else {
                    allowed = false;
                  }
                } else {
                  allowed = allowsSaveFrom(
                    directory,
                    domain.kinds,
                    owned,
                    limits,
                    policies,
                    scope,
                    entityKind,
                    saveQuery,
                    actingRes.query,
                    save,
                    origin,
                  );
                }

                if (!allowed) {
                  return reply(new AccessDeniedError("access_denied", "Entity save denied"));
                }
                const finalQuery = storedFrom(
                  directory,
                  domain.kinds,
                  scope,
                  entityKind,
                  save,
                  origin,
                );
                entToPersist = applyFilledOwnershipFields(domain.kinds, ent, finalQuery);
              }
            } catch (err) {
              if (allowFallback && err instanceof UncapturedSnapshotActorError) {
                return fallbackLive(true, storedRaw);
              }
              throw err;
            }
            return priorSave({ ...msg, ent: entToPersist });
          };

          if (hasPrefetched) {
            return finishDomainSave(prefetchedStored);
          }
          const idPair = sentRes.fields.find(([k]) => k === "id");
          if (idPair === undefined || typeof selfSave.act !== "function") {
            return finishDomainSave(null);
          }
          const loadMsg: Record<string, unknown> = {
            ...msg,
            cmd: "load",
            q: { id: idPair[1] },
          };
          delete loadMsg["ent"];
          loadStoredRaw(selfSave, loadMsg, (loadErr, stored) => {
            if (loadErr) return reply(loadErr);
            return finishDomainSave(stored);
          });
        };

        runDomainSave(snapRes, true, false);
        return;
      }

      const eff = getEffectivePolicy(ctx, opts);
      if (eff.refused) {
        return reply(new AccessDeniedError("access_denied", "Entity save denied"));
      }

      const directSf = useSpecialFields ? opts.specialFieldsFor?.(msg) : undefined;
      let entToSave = ent;
      if (directSf !== undefined) {
        const sfValid = validateDirectSpecialFieldsConfig(directSf, opts.reservedPrefix);
        if (!sfValid.ok) {
          return reply(
            new AccessDeniedError("invalid_special_fields_config", sfValid.reason),
          );
        }
        const rawObj =
          ent !== null && typeof ent === "object"
            ? (ent as Record<string, unknown>)
            : {};
        const fields = extractEntityFields(ent);
        const records = resolveEntityRecords(ctx, rawObj);
        const derived = ctx.derivedFor !== undefined ? ctx.derivedFor(rawObj) : [];
        const nameErr = checkNames(ctx.actorFields ?? [], fields, records, derived);
        if (nameErr !== undefined) {
          return reply(
            new AccessDeniedError("name_error", `Invalid check name: ${nameErr.kind}`, nameErr),
          );
        }
        const baseQuery = queryOf(checkedFacts(fields, records, derived));
        if (!baseQuery.has(markField("id")) && specialFieldsDependOnId(directSf)) {
          return reply(
            new AccessDeniedError(
              "id_required_for_special_fields",
              "Entity save requires an explicit id when configured special fields depend on id",
            ),
          );
        }
        const stampedQuery = stampSpecialFieldsQuery(baseQuery, directSf, records);
        if (directSf.keys !== undefined && !keysCarries(directSf.keys, stampedQuery)) {
          return reply(
            new AccessDeniedError("access_denied", "Entity save denied (missing required key)"),
          );
        }
        entToSave = applyStampedEntityFields(undefined, ent, stampedQuery, directSf);
      }

      const writtenCheck = checkOneEntityDirect(
        eff.policy,
        saveQuery,
        ctx,
        entToSave,
        usePreparedRouter,
        getPreparedPolicy,
      );
      if (!writtenCheck.ok) {
        return reply(new AccessDeniedError("name_error", `Invalid check name: ${writtenCheck.error.kind}`, writtenCheck.error));
      }
      if (!writtenCheck.value) {
        return reply(new AccessDeniedError("access_denied", "Entity save denied (written record)"));
      }

      const priorSaveMsg = entToSave === ent ? msg : { ...msg, ent: entToSave };
      const writtenFields = extractEntityFields(entToSave);
      const idPair = writtenFields.find(([k]) => k === "id");
      if (idPair === undefined || typeof this.act !== "function") {
        return this.prior(priorSaveMsg, reply);
      }

      const loadMsg: Record<string, unknown> = {
        ...msg,
        cmd: "load",
        q: { id: idPair[1] },
      };
      delete loadMsg["ent"];
      loadStoredRaw(this, loadMsg, (loadErr, stored) => {
        if (loadErr) return reply(loadErr);
        if (stored !== null && stored !== undefined) {
          const storedCheck = checkOneEntityDirect(
            eff.policy,
            saveQuery,
            ctx,
            stored,
            usePreparedRouter,
            getPreparedPolicy,
          );
          if (!storedCheck.ok) {
            return reply(new AccessDeniedError("name_error", `Invalid check name: ${storedCheck.error.kind}`, storedCheck.error));
          }
          if (!storedCheck.value) {
            return reply(new AccessDeniedError("access_denied", "Entity update denied (stored record)"));
          }
        }
        return this.prior(priorSaveMsg, reply);
      });
    });
  });

  // 5. Prior-layered `sys:entity,cmd:remove` (fetches raw stored entity and checks placed remove policy).
  registerEntityCmd("remove", function accessRemove(msg, reply, meta) {
    ensureWarmAsync(msg, meta, reply, (ephemeralDomain) => {
      const ctx = resolveCtx(opts, msg, meta);
      const q = msg["q"] as Record<string, unknown> | undefined;

      if (hasDomainConfig) {
        const origin = toDomainOrigin(ctx);
        if (ORIGINS[origin.kind].alwaysRefused) {
          return reply(new AccessDeniedError("access_denied", "Entity remove denied"));
        }
        const snapRes = resolveDomainSnapshot(msg, meta, ctx, origin, ephemeralDomain);
        if (!snapRes.ok) return reply(snapRes.error);
        if (typeof this.act !== "function" || q === undefined) {
          return reply(new AccessDeniedError("access_denied", "Entity remove requires queryable stored check"));
        }
        const selfRemove = this;

        const runDomainRemove = (
          snap: OkDomainSnapshot,
          allowFallback: boolean,
          hasPrefetched: boolean,
          prefetchedStored?: unknown,
        ) => {
          const fallbackLive = (hasStored: boolean, storedVal?: unknown) => {
            loadFreshLiveSnapshot(msg, meta, ctx, origin, (liveErr, liveSnap) => {
              if (liveErr || liveSnap === undefined) return reply(liveErr);
              runDomainRemove(liveSnap, false, hasStored, storedVal);
            });
          };

          const { domain, directory, owned, limits } = snap;
          const entityKind = domain.entityKindFor(msg);
          if (entityKind === undefined) {
            return reply(new AccessDeniedError("access_denied", "Unknown entity kind"));
          }

          let actingRes: ReturnType<typeof buildDomainActingQuery>;
          try {
            actingRes = buildDomainActingQuery(domain, ctx, origin, directory);
          } catch (err) {
            if (allowFallback && err instanceof UncapturedSnapshotActorError) {
              return fallbackLive(hasPrefetched, prefetchedStored);
            }
            throw err;
          }
          if (!actingRes.ok) return reply(actingRes.error);

          const finishDomainRemove = (stored: unknown) => {
            if (stored === null || stored === undefined) {
              return reply(null, null);
            }
            const entRes = buildDomainEntityQuery(ctx, stored);
            if (!entRes.ok) return reply(entRes.error);
            const op: EntityOperation = { kind: "remove", stored: entRes.query };
            const msgQuery = readQuery(msg);
            let allowed: boolean;
            try {
              if (!usePreparedRouter || !allowFallback) {
                if (origin.kind === "system") {
                  allowed = allowsOperation(limits.system ?? NOTHING, msgQuery, actingRes.query, op);
                } else if (origin.kind === "identified") {
                  allowed = allowsOperationPlaced(
                    directory,
                    domain.kinds,
                    owned,
                    limits,
                    origin.who,
                    ctx.context ?? [],
                    entityKind,
                    msgQuery,
                    actingRes.query,
                    op,
                  );
                } else {
                  allowed = false;
                }
              } else if (origin.kind === "system") {
                allowed = checkPreparedEntity(
                  getPreparedPolicy(limits.system ?? NOTHING),
                  msgQuery,
                  actingRes.query,
                  entRes.query,
                );
              } else if (origin.kind === "identified") {
                const placedKind = placedFor(entityKind, domain.kinds, op);
                allowed =
                  !isBarred(origin.who, placedKind) &&
                  prepareEntityRequest(
                    directory,
                    domain.kinds,
                    owned,
                    limits,
                    origin.who,
                    ctx.context ?? [],
                    placedKind,
                    msgQuery,
                    actingRes.query,
                  ).check(entRes.query);
              } else {
                allowed = false;
              }
            } catch (err) {
              if (allowFallback && err instanceof UncapturedSnapshotActorError) {
                return fallbackLive(true, stored);
              }
              throw err;
            }
            if (!allowed) {
              return reply(new AccessDeniedError("access_denied", "Entity remove denied"));
            }
            if (useKeptReachStamps && ctx.joined !== undefined) {
              return selfRemove.prior(msg, (remErr, remRes) => {
                if (!remErr) keptCache.invalidateAll();
                reply(remErr, remRes);
              });
            }
            return selfRemove.prior(msg, reply);
          };

          if (hasPrefetched) {
            return finishDomainRemove(prefetchedStored);
          }
          const loadMsg: Record<string, unknown> = { ...msg, cmd: "load", q };
          loadStoredRaw(selfRemove, loadMsg, (loadErr, stored) => {
            if (loadErr) return reply(loadErr);
            return finishDomainRemove(stored);
          });
        };

        runDomainRemove(snapRes, true, false);
        return;
      }

      const eff = getEffectivePolicy(ctx, opts);
      if (eff.refused) {
        return reply(new AccessDeniedError("access_denied", "Entity remove denied"));
      }
      if (typeof this.act !== "function" || q === undefined) {
        return reply(new AccessDeniedError("access_denied", "Entity remove requires queryable stored check"));
      }
      const loadMsg: Record<string, unknown> = { ...msg, cmd: "load", q };
      loadStoredRaw(this, loadMsg, (loadErr, stored) => {
        if (loadErr) return reply(loadErr);
        if (stored === null || stored === undefined) {
          return reply(null, null);
        }
        const storedCheck = checkOneEntityDirect(
          eff.policy,
          readQuery(msg),
          ctx,
          stored,
          usePreparedRouter,
          getPreparedPolicy,
        );
        if (!storedCheck.ok) {
          return reply(new AccessDeniedError("name_error", `Invalid check name: ${storedCheck.error.kind}`, storedCheck.error));
        }
        if (!storedCheck.value) {
          return reply(new AccessDeniedError("access_denied", "Entity remove denied"));
        }
        return this.prior(msg, reply);
      });
    });
  });

  // Register explicit plugin init handler so Seneca's `plugin:init,init:seneca-access`
  // message never falls through to generic `role:seneca` handlers on Seneca 3, and
  // optionally run Stage 9A startup configuration validation.
  this.add({ init: PLUGIN_CONTRACT.name }, (_msg, reply) => {
    if (opts.validateOnInit === true) {
      const dom = getFreshDomain();
      if (dom !== undefined) {
        const effectiveSystemPolicy = dom.limits?.system ?? opts.systemPolicy;
        const domainPolicies: (Policy | { readonly name?: string; readonly policy: Policy })[] = [
          ...(effectiveSystemPolicy !== undefined
            ? [
                {
                  name: dom.limits?.system !== undefined ? "limits.system" : "systemPolicy",
                  policy: effectiveSystemPolicy,
                },
              ]
            : []),
          ...(opts.validatePolicies ?? []),
        ];
        const res = validateAccessDomainConfig({
          kinds: dom.kinds,
          ...(opts.validateEntityKinds !== undefined
            ? { entityKinds: opts.validateEntityKinds }
            : {}),
          ...(domainPolicies.length > 0 ? { policies: domainPolicies } : {}),
          reservedPrefix: opts.reservedPrefix,
        });
        if (!res.ok) {
          const summary = res.issues
            .map((i) => `[${i.rule}${i.path ? ` @ ${i.path}` : ""}] ${i.message}`)
            .join("; ");
          return reply(new AccessDeniedError("invalid_access_config", summary, res.issues));
        }
      } else {
        const directPolicies = [
          ...(opts.policy !== undefined ? [{ name: "policy", policy: opts.policy }] : []),
          ...(opts.systemPolicy !== undefined
            ? [{ name: "systemPolicy", policy: opts.systemPolicy }]
            : []),
          ...(opts.validatePolicies ?? []).map((p, idx) =>
            p !== null && typeof p === "object" && "policy" in p && !("kind" in p)
              ? { name: p.name ?? String(idx), policy: p.policy }
              : { name: String(idx), policy: p as Policy },
          ),
        ];
        const allIssues = directPolicies.flatMap(
          (entry) => validatePolicyConfig(entry.policy, { name: entry.name }).issues,
        );
        if (allIssues.length > 0) {
          const summary = allIssues
            .map((i) => `[${i.rule}${i.path ? ` @ ${i.path}` : ""}] ${i.message}`)
            .join("; ");
          return reply(new AccessDeniedError("invalid_access_config", summary, allIssues));
        }
      }
    }
    return reply(null);
  });

  return { name: PLUGIN_CONTRACT.name };
}

SenecaAccess.defaults = (
  {
    valid,
  }: {
    valid?: {
      Skip?: (shape: unknown) => unknown;
      Any?: () => unknown;
    };
  } = {},
) => {
  const base: Record<string, unknown> = {
    ...DEFAULT_PLUGIN_OPTIONS,
    switches: { ...DEFAULT_SWITCHES },
  };
  if (typeof valid?.Skip === "function" && typeof valid?.Any === "function") {
    base["resolveContext"] = valid.Skip(valid.Any());
    base["domain"] = valid.Skip(valid.Any());
    base["policy"] = valid.Skip(valid.Any());
    base["systemPolicy"] = valid.Skip(valid.Any());
    base["guardMessage"] = valid.Skip(valid.Any());
    base["isContextWarm"] = valid.Skip(valid.Any());
    base["warmContext"] = valid.Skip(valid.Any());
    base["storeProfile"] = valid.Skip(valid.Any());
    base["storeAbilities"] = valid.Skip(valid.Any());
    base["sqlThreeValuedNull"] = valid.Skip(valid.Any());
    base["applyConditionToQuery"] = valid.Skip(valid.Any());
    base["storeQueryExact"] = valid.Skip(valid.Any());
    base["keyedReadToQuery"] = valid.Skip(valid.Any());
    base["strictKeyedStore"] = valid.Skip(valid.Any());
    base["rankEntity"] = valid.Skip(valid.Any());
    base["specialFieldsFor"] = valid.Skip(valid.Any());
    base["readStamps"] = valid.Skip(valid.Any());
    base["keptMaxAgeMs"] = valid.Skip(valid.Any());
    base["now"] = valid.Skip(valid.Any());
    base["keptCache"] = valid.Skip(valid.Any());
    base["loadDomainForUser"] = valid.Skip(valid.Any());
    base["entityPatterns"] = valid.Skip(valid.Any());
    base["storeConfigFor"] = valid.Skip(valid.Any());
    base["validateOnInit"] = valid.Skip(valid.Any());
    base["validateEntityKinds"] = valid.Skip(valid.Any());
    base["validatePolicies"] = valid.Skip(valid.Any());
  }
  return base;
};
export default SenecaAccess;
