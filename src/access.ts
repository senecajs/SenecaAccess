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
): { readonly ok: true; readonly query: Query } | { readonly ok: false; readonly error: AccessDeniedError } {
  const actorFields = ctx.actorFields ?? [];
  const nameErr = checkActorNames(actorFields);
  if (nameErr !== undefined) {
    return {
      ok: false,
      error: new AccessDeniedError("name_error", `Invalid actor field name: ${nameErr.kind}`, nameErr),
    };
  }
  const scope = ctx.context ?? [];
  const comp =
    origin.kind === "identified"
      ? completedFor(domain.directory, origin.who.user, scope)
      : completed(domain.directory, scope);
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

  const maybeEnt = rawEntity as { clone$?: () => Record<string, unknown> };
  if (typeof maybeEnt.clone$ === "function") {
    const cloned = maybeEnt.clone$();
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

  const maybeEnt = rawEntity as { clone$?: () => Record<string, unknown> };
  const isSenecaEnt = typeof maybeEnt.clone$ === "function";
  const target: Record<string, unknown> = isSenecaEnt
    ? maybeEnt.clone$!()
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
  const domain: AccessDomainConfig | undefined =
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
  const storeProfile = resolveStoreProfile(opts);
  void OPTIMISATION_MANIFEST.preparedRouter;
  void OPTIMISATION_MANIFEST.conditionNormalizeSqlNull;
  void OPTIMISATION_MANIFEST.queryBoundsPushdown;
  void OPTIMISATION_MANIFEST.fieldProjection;
  void OPTIMISATION_MANIFEST.specialPurposeFields;
  void OPTIMISATION_MANIFEST.kwayPagedPlan;
  const preparedPolicyCache = new WeakMap<Policy, PreparedPolicy>();
  const getPreparedPolicy = (policy: Policy): PreparedPolicy => {
    const cached = preparedPolicyCache.get(policy);
    if (cached !== undefined) return cached;
    const prepared = preparePolicy(policy);
    preparedPolicyCache.set(policy, prepared);
    return prepared;
  };

  const INTERNAL_LOAD_KEY = "seneca_access_internal_load$";
  const INTERNAL_DIVERT_KEY = "seneca_access_internal_divert$";
  const INTERNAL_WARMED_KEY = "seneca_access_internal_warmed$";
  const internalLoadNonces = new Set<string>();
  const warmedNonces = new Set<string>();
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
    proceed: () => void,
  ) => {
    if (opts.isContextWarm === undefined || opts.isContextWarm(msg, meta)) {
      return proceed();
    }
    if (opts.warmContext === undefined) {
      return reply(
        new AccessDeniedError(
          "cold_cache_divert_unavailable",
          "Access context is cold and no warmContext handler is configured",
        ),
      );
    }
    Promise.resolve()
      .then(() => opts.warmContext!(msg, meta))
      .then(
        () => {
          if (!opts.isContextWarm!(msg, meta)) {
            return reply(
              new AccessDeniedError(
                "cold_cache_still_cold",
                "Access context remained cold after warming",
              ),
            );
          }
          proceed();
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
    if (opts.warmContext === undefined) {
      entry.reply(
        new AccessDeniedError(
          "cold_cache_divert_unavailable",
          "Access context is cold and no warmContext handler is configured",
        ),
      );
      return reply(null, { ok: false });
    }
    Promise.resolve()
      .then(() => opts.warmContext!(entry.msg, entry.meta))
      .then(
        () => {
          const warmedNonce = randomUUID();
          warmedNonces.add(warmedNonce);
          const rewarmedMsg: Record<string, unknown> = {
            ...entry.msg,
            [INTERNAL_WARMED_KEY]: warmedNonce,
          };
          entry.seneca.act!(rewarmedMsg, (actErr, actRes) => {
            warmedNonces.delete(warmedNonce);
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
    if (opts.warmContext === undefined) {
      return reply(null, { ok: true, warmed: false });
    }
    const target =
      msg["target"] !== null && typeof msg["target"] === "object"
        ? (msg["target"] as Record<string, unknown>)
        : msg;
    Promise.resolve()
      .then(() => opts.warmContext!(target, meta))
      .then(
        () => reply(null, { ok: true, warmed: true }),
        (err: unknown) =>
          reply(
            err instanceof Error
              ? err
              : new AccessDeniedError("cold_cache_warm_failed", String(err)),
          ),
      );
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

      if (opts.isContextWarm !== undefined && !opts.isContextWarm(msg, spec.data.meta)) {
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
          opts.warmContext === undefined ||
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

      if (domain !== undefined) {
        const origin = toDomainOrigin(ctx);
        const actingRes = buildDomainActingQuery(domain, ctx, origin);
        if (!actingRes.ok) {
          return { op: "stop", out: { kind: "error", error: actingRes.error } };
        }
        const owned =
          origin.kind === "identified"
            ? domain.ownedFor(origin.who.user)
            : () => NOTHING;
        const limits = resolveDomainLimits(domain, ctx, opts);
        const scope = ctx.context ?? [];
        const msgQuery = readQuery(msg);
        let allowed: boolean;
        if (!usePreparedRouter) {
          allowed = allowsMessageFrom(
            domain.directory,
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
            domain.directory,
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
        if (!allowed) {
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
  this.add("sys:entity,cmd:load", function accessLoad(msg, reply, meta) {
    const nonce = msg[INTERNAL_LOAD_KEY];
    if (typeof nonce === "string" && internalLoadNonces.delete(nonce)) {
      const cleanMsg = { ...msg };
      delete cleanMsg[INTERNAL_LOAD_KEY];
      return this.prior(cleanMsg, reply);
    }
    ensureWarmAsync(msg, meta, reply, () => {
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

      if (domain !== undefined) {
        const origin = toDomainOrigin(ctx);
        if (ORIGINS[origin.kind].alwaysRefused) {
          return reply(null, null);
        }
        const entityKind = domain.entityKindFor(msg);
        if (entityKind === undefined) {
          return reply(null, null);
        }
        const actingRes = buildDomainActingQuery(domain, ctx, origin);
        if (!actingRes.ok) return reply(actingRes.error);

        const owned =
          origin.kind === "identified"
            ? domain.ownedFor(origin.who.user)
            : () => NOTHING;
        const limits = resolveDomainLimits(domain, ctx, opts);
        const scope = ctx.context ?? [];
        const msgQuery = readQuery(msg);

        // Zero-read short-circuit when `conditionBounded` / `mirroredConditionBounded` folds to `NEVER`
        // or `requestScopeTokensBounded` is empty (`Directory.not_allowsEntityBounded_of_conditionBounded_never`,
        // only when `loadRefusal === "return_null"` and without assuming non-ID `origQ` filters).
        if (useBoundsPushdown && opts.loadRefusal === "return_null") {
          const sf = useSpecialFields
            ? (domain.specialFieldsFor?.(entityKind, msg) ?? opts.specialFieldsFor?.(msg))
            : undefined;
          const directSf = withoutTokenField(sf);
          const compiled: CompiledPushdown | undefined =
            origin.kind === "identified"
              ? compileDomainPushdown({
                  dir: domain.directory,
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
          if (compiled?.shortCircuitNever === true) {
            return reply(null, null);
          }
        }

        this.prior(loadPriorMsg, (err, entity) => {
          if (err) return reply(err);
          if (entity === null || entity === undefined) return reply(null, null);
          const entRes = buildDomainEntityQuery(ctx, entity);
          if (!entRes.ok) return reply(entRes.error);
          let allowed: boolean;
          if (!usePreparedRouter) {
            allowed = allowsOperationFrom(
              domain.directory,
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
              domain.directory,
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
          if (!allowed) {
            return opts.loadRefusal === "return_null"
              ? reply(null, null)
              : reply(new AccessDeniedError("access_denied", "Entity load denied"));
          }
          return reply(null, projectEntityToFields(entity, callerFields));
        });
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
  this.add("sys:entity,cmd:list", function accessList(msg, reply, meta) {
    const selfInstance = this;
    ensureWarmAsync(msg, meta, reply, () => {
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
          const { q } = buildPriorListQuery(baseQ, compiled, opts.applyConditionToQuery);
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
            opts.storeQueryExact,
            opts.applyConditionToQuery !== undefined,
          );
        const priorMsg = buildSingleStreamPriorMsg(compiled, exactPushed);
        selfInstance.prior(priorMsg, (err, list) => {
          if (err) return reply(err);
          const items = Array.isArray(list) ? list : [];
          const filtered = filterAndPaginate(items, checkRow, exactPushed);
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
      ) => {
        if ((useBoundsPushdown || useKwayPagedPlan) && compiled?.shortCircuitNever === true) {
          return reply(null, []);
        }
        if (useKwayPagedPlan && opts.strictKeyedStore === true) {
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
          opts.keyedReadToQuery !== undefined ||
          opts.strictKeyedStore === true;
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
            opts.keyedReadToQuery === undefined &&
            reads.some((r) => keyedReadConflictsWithOrigQ(origQ, r));
          if (hasConflict) {
            if (opts.strictKeyedStore === true) {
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
                ...(opts.keyedReadToQuery !== undefined
                  ? { customKeyedToQuery: opts.keyedReadToQuery }
                  : {}),
              },
            );
            selfInstance.prior({ ...msg, q: branchQ }, (err, list) => {
              if (err) return reply(err);
              const items = Array.isArray(list) ? list : [];
              const filtered = filterAndPaginate(items, checkRow, false);
              if (!filtered.ok) return reply(filtered.error);
              return reply(null, filtered.rows);
            });
            return;
          } else {
            const rankFn = opts.rankEntity;
            const sortFields = rankFn === undefined ? extractSortFields(origQ) : undefined;
            const compare =
              rankFn !== undefined
                ? (a: unknown, b: unknown) => rankFn(a, msg) - rankFn(b, msg)
                : (comparatorFromSortQuery(origQ) ??
                  (opts.strictKeyedStore === true ? compareEntityById : undefined));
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
                  if (opts.strictKeyedStore !== true && hasAdjacentTie(deduped, compare)) {
                    return runSingleStream(compiled, checkRow);
                  }
                  const filtered = filterAndPaginate(deduped, checkRow, false);
                  if (!filtered.ok) return reply(filtered.error);
                  return reply(null, filtered.rows);
                }
                const branchQ = buildKeyedReadQuery(
                  origQ,
                  reads[idx]!,
                  compiled,
                  storeProfile.abilities,
                  {
                    ...(opts.keyedReadToQuery !== undefined
                      ? { customKeyedToQuery: opts.keyedReadToQuery }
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
        runSingleStream(compiled, checkRow);
      };

      if (domain !== undefined) {
        const origin = toDomainOrigin(ctx);
        if (ORIGINS[origin.kind].alwaysRefused) {
          return reply(null, []);
        }
        const entityKind = domain.entityKindFor(msg);
        if (entityKind === undefined) {
          return reply(null, []);
        }
        const actingRes = buildDomainActingQuery(domain, ctx, origin);
        if (!actingRes.ok) return reply(actingRes.error);
        if (pagination.standard && pagination.limit === 0) {
          return reply(null, []);
        }

        const loadQuery = toLoadMessageQuery(msg);
        const owned =
          origin.kind === "identified"
            ? domain.ownedFor(origin.who.user)
            : () => NOTHING;
        const limits = resolveDomainLimits(domain, ctx, opts);
        const scope = ctx.context ?? [];
        const extraBoundKeys = ctx.extraBoundKeys ?? domain.extraBoundKeys;

        let compiled: CompiledPushdown | undefined;
        if (useBoundsPushdown || canProjectFields || useKwayPagedPlan) {
          const sf = useSpecialFields
            ? (domain.specialFieldsFor?.(entityKind, msg) ?? opts.specialFieldsFor?.(msg))
            : undefined;
          const directSf = withoutTokenField(sf);
          if (origin.kind === "identified") {
            compiled = compileDomainPushdown({
              dir: domain.directory,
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
        const preparedReq =
          usePreparedRouter && origin.kind === "identified"
            ? prepareEntityRequest(
                domain.directory,
                domain.kinds,
                owned,
                limits,
                origin.who,
                scope,
                entityKind,
                loadQuery,
                actingRes.query,
              )
            : undefined;
        const preparedSystem =
          usePreparedRouter && origin.kind === "system"
            ? getPreparedPolicy(limits.system ?? NOTHING)
            : undefined;

        executeListPlan(compiled, (entity) => {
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
              domain.directory,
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
        });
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
  this.add("sys:entity,cmd:save", function accessSave(msg, reply, meta) {
    ensureWarmAsync(msg, meta, reply, () => {
      const ctx = resolveCtx(opts, msg, meta);
      const ent = msg["ent"];
      const saveQuery = readQuery(msg);

      if (domain !== undefined) {
        const origin = toDomainOrigin(ctx);
        if (ORIGINS[origin.kind].alwaysRefused) {
          return reply(new AccessDeniedError("access_denied", "Entity save denied"));
        }
        const entityKind = domain.entityKindFor(msg);
        if (entityKind === undefined) {
          return reply(new AccessDeniedError("access_denied", "Unknown entity kind"));
        }
        const actingRes = buildDomainActingQuery(domain, ctx, origin);
        if (!actingRes.ok) return reply(actingRes.error);
        const sentRes = buildDomainEntityQuery(ctx, ent);
        if (!sentRes.ok) return reply(sentRes.error);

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
          const owned =
            origin.kind === "identified"
              ? domain.ownedFor(origin.who.user)
              : () => NOTHING;
          const limits = resolveDomainLimits(domain, ctx, opts);
          const policies = domain.policyFields ?? (() => undefined);

          const sf = useSpecialFields
            ? (domain.specialFieldsFor?.(entityKind, msg) ?? opts.specialFieldsFor?.(msg))
            : undefined;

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
              domain.directory,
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
                      domain.directory,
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
              carriesScopeOf(domain.directory, domain.kinds, entityKind, stampedQuery, ctx.joined);
            const keysOk = sf.keys === undefined || keysCarries(sf.keys, stampedQuery);
            const allowed =
              membershipOk &&
              allowsSaveWith(
                domain.directory,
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
            return this.prior({ ...msg, ent: stampedEnt }, reply);
          }

          let allowed: boolean;
          if (ctx.joined !== undefined) {
            if (origin.kind === "identified") {
              allowed = allowsMembershipSave(
                domain.directory,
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
                domain.directory,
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
              domain.directory,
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
            domain.directory,
            domain.kinds,
            scope,
            entityKind,
            save,
            origin,
          );
          const filledEnt = applyFilledOwnershipFields(domain.kinds, ent, finalQuery);
          return this.prior({ ...msg, ent: filledEnt }, reply);
        };

        const idPair = sentRes.fields.find(([k]) => k === "id");
        if (idPair === undefined || typeof this.act !== "function") {
          return finishDomainSave(null);
        }
        const loadMsg: Record<string, unknown> = {
          ...msg,
          cmd: "load",
          q: { id: idPair[1] },
        };
        delete loadMsg["ent"];
        loadStoredRaw(this, loadMsg, (loadErr, stored) => {
          if (loadErr) return reply(loadErr);
          return finishDomainSave(stored);
        });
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
  this.add("sys:entity,cmd:remove", function accessRemove(msg, reply, meta) {
    ensureWarmAsync(msg, meta, reply, () => {
      const ctx = resolveCtx(opts, msg, meta);
      const q = msg["q"] as Record<string, unknown> | undefined;

      if (domain !== undefined) {
        const origin = toDomainOrigin(ctx);
        if (ORIGINS[origin.kind].alwaysRefused) {
          return reply(new AccessDeniedError("access_denied", "Entity remove denied"));
        }
        const entityKind = domain.entityKindFor(msg);
        if (entityKind === undefined) {
          return reply(new AccessDeniedError("access_denied", "Unknown entity kind"));
        }
        if (typeof this.act !== "function" || q === undefined) {
          return reply(new AccessDeniedError("access_denied", "Entity remove requires queryable stored check"));
        }
        const actingRes = buildDomainActingQuery(domain, ctx, origin);
        if (!actingRes.ok) return reply(actingRes.error);

        const loadMsg: Record<string, unknown> = { ...msg, cmd: "load", q };
        loadStoredRaw(this, loadMsg, (loadErr, stored) => {
          if (loadErr) return reply(loadErr);
          if (stored === null || stored === undefined) {
            return reply(null, null);
          }
          const entRes = buildDomainEntityQuery(ctx, stored);
          if (!entRes.ok) return reply(entRes.error);
          const op: EntityOperation = { kind: "remove", stored: entRes.query };
          const limits = resolveDomainLimits(domain, ctx, opts);
          const msgQuery = readQuery(msg);
          let allowed: boolean;
          if (!usePreparedRouter) {
            if (origin.kind === "system") {
              allowed = allowsOperation(limits.system ?? NOTHING, msgQuery, actingRes.query, op);
            } else if (origin.kind === "identified") {
              allowed = allowsOperationPlaced(
                domain.directory,
                domain.kinds,
                domain.ownedFor(origin.who.user),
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
                domain.directory,
                domain.kinds,
                domain.ownedFor(origin.who.user),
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
          if (!allowed) {
            return reply(new AccessDeniedError("access_denied", "Entity remove denied"));
          }
          return this.prior(msg, reply);
        });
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
  }
  return base;
};
export default SenecaAccess;
