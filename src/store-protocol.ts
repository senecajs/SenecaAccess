// Prior-layered store pushdown protocol driven by generated `STORE_PROFILES`
// and `MINIMAL_STORE_ABILITIES` in `./gen/stores.ts` (`noCustomLocalAdapters`).
//
// Theorem citations:
//   - Condition.weaken_weaker, Condition.fits_weaken, Store.filter_read
//   - Condition.holds_normalize_iff, SqlCondition.holds_ofCondition_iff, SqlStore.keeps_toStore
//   - Condition.holds_withQuery_iff, Store.filter_read_withQuery
//   - Directory.visibleBounded_read_conditionBounded
//   - Directory.visibleBounded_eq_nil_of_conditionBounded_never
//   - Directory.allowsEntityBounded_iff_holds_conditionBounded
//   - Directory.visibleBounded_onlyKeys_context, Directory.visibleBounded_onlyKeys_of_superset
//   - Helper.holds_addAll_iff, Helper.list_addAll_eq_some, FlagHelper.holds_rewrite_iff
//   - Directory.visibleBounded_readTokens_scopeTokens
//   - Directory.visibleBounded_read_mirroredConditionBounded
//   - Keys.plan_serves, Keys.filter_readPlan, Keys.list_parts_eq_some
//   - Listing.limited, Store.readLimited_eq_limited
//   - PagedPlan.fastLimitedBounded_eq_visibleBounded, PagedPlan.fastKeyedLimitedBounded_eq_visibleBounded

import type { Identification, Limits } from "./bounds.ts";
import {
  abilitiesFromList,
  condAnd,
  conditionFixed,
  conditionParts,
  countConditionParts,
  fitsAbilities,
  givenCondition,
  isConditionWellNamed,
  simplifyCondition,
  weakenCondition,
  type Condition,
  type ConditionAbilities,
} from "./condition.ts";
import { completed, isPlacedChosen, type EntityKind } from "./context.ts";
import {
  areDeclarationsWellNamed,
  policyDeclaredCondition,
  type Declaration,
} from "./declared.ts";
import {
  MINIMAL_STORE_ABILITIES,
  STORE_PROFILES,
  type KnownStoreName,
  type StoreProfileSpec,
} from "./gen/stores.ts";
import {
  FORBIDDEN_ACTOR_ID,
  RESERVED_PREFIX_DEFAULT,
  type StoreAbility,
} from "./gen/index.ts";
import type { NamedRecord } from "./key.ts";
import { keysPlan, type KeyedRead } from "./keyed.ts";
import { knownFromActing, knownOfPassed } from "./known.ts";
import {
  normalizeCondition,
  sqlOfCondition,
  type SqlCondition,
} from "./normalize.ts";
import {
  isKindsWellNamed,
  noStarId,
  statesNoField,
} from "./pinned.ts";
import { definePolicy, type Policy } from "./policy.ts";
import {
  appQueryToCondition,
  computeStaticProjectedFields,
  conditionBounded,
  conditionWithQuery,
  isConditionBoundedExact,
} from "./pushdown.ts";
import type { Actor, Directory, Kinds, Scope } from "./reach.ts";
import { ownFieldsOfKeys, policyReads } from "./reads.ts";
import {
  helperAddAll,
  isMirroredConditionBoundedExact,
  isPolicyMirroredCovered,
  isTokenFieldBackfilledReady,
  mirroredConditionBounded,
  policyMirroredCondition,
  requestScopeTokensBounded,
  rewriteWithAllExactHelpers,
  rewriteWithAllFlagHelpers,
  selectBackfilledFlags,
  selectBackfilledHelpers,
  selectSyncedMirrors,
  validateDirectSpecialFieldsConfig,
  validateSpecialFieldsConfig,
  type EntitySpecialFieldsConfig,
} from "./special-fields.ts";
import { readValue, valuesEqual, type KeyValuePair, type Query } from "./value.ts";

export interface StorePushdownConfig {
  /** Known store profile ID (`"memStore" | "postgresStore" | "dynamoStore"`) or explicit spec. */
  readonly storeProfile?: KnownStoreName | StoreProfileSpec;
  /** Optional explicit abilities override (defaults to profile abilities or `MINIMAL_STORE_ABILITIES`). */
  readonly storeAbilities?: readonly StoreAbility[];
  /** Optional override for SQL three-valued NULL compilation (defaults to profile setting). */
  readonly sqlThreeValuedNull?: boolean;
  /**
   * Optional translator turning a `CompiledPushdown` into the `msg.q` object sent to `this.prior`.
   * Defaults to safely pushing top-level `fixed` scalar equalities into `msg.q`.
   */
  readonly applyConditionToQuery?: (
    origQ: Record<string, unknown>,
    compiled: CompiledPushdown,
  ) => Record<string, unknown>;
  /**
   * Assert that a supplied `applyConditionToQuery` faithfully enforces all of `compiled.sent`
   * in the target store (`Store.readLimited_eq_limited`), unlocking exact `skip$`/`limit$`
   * pushdown even when `compiled.sent` is not fixed-only. Ignored unless `applyConditionToQuery`
   * is also provided.
   */
  readonly storeQueryExact?: boolean;
  /**
   * Optional translator turning a single `KeyedRead` branch into the `msg.q` object sent to
   * `this.prior` (e.g. for `seneca-dynamo-store` index-keyed queries).
   */
  readonly keyedReadToQuery?: (
    origQ: Record<string, unknown>,
    read: KeyedRead,
    compiled: CompiledPushdown,
  ) => Record<string, unknown>;
  /**
   * When `true` and `switches.kwayPagedPlan` is enabled, refuse unplannable list queries
   * (`keyedPlanRefused === true` or missing `keyedPlan`) with `AccessDeniedError("keyed_plan_refused")`
   * and zero `this.prior` calls rather than falling back to an unindexed scan (`Keys.list_eq_none_iff`).
   */
  readonly strictKeyedStore?: boolean;
  /**
   * Optional numeric entity rank function (`PagedPlan.RankFn`) used to order K-way merged
   * keyed branches when `k > 1`. Overrides `sort$` comparator if provided.
   */
  readonly rankEntity?: (entity: unknown, msg: Record<string, unknown>) => number;
}

export interface ResolvedStoreProfile {
  readonly abilities: ConditionAbilities;
  readonly abilityTags: readonly StoreAbility[];
  readonly sqlThreeValuedNull: boolean;
  readonly supportsExact: boolean;
  readonly supportsKeyed: boolean;
}

export interface CompiledPushdown {
  readonly accessCondition: Condition;
  readonly combined: Condition;
  readonly sent: Condition;
  readonly sql?: SqlCondition;
  readonly fixed: readonly KeyValuePair[];
  /** `true` iff `sent` is equivalent to the conjunction of `fixed` (only `always`/`equals`/`and`). */
  readonly sentIsFixedOnly: boolean;
  readonly shortCircuitNever: boolean;
  readonly exact: boolean;
  readonly projectedFields?: readonly string[];
  /** Disjunctive clauses of `combined` enriched with `Helper.addAll` (`Helper.list_addAll_eq_some`). */
  readonly helperEnrichedParts?: readonly Condition[];
  /** Multi-valued scope token query set (`Directory.visibleBounded_readTokens_scopeTokens`). */
  readonly requestScopeTokens?: readonly string[];
  /** Name of the entity's multi-valued scope token field (when configured). */
  readonly tokenFieldName?: string;
  /** Keyed index read plan (`Keys.plan`) when `specialFields.keys` is configured and every clause is served. */
  readonly keyedPlan?: readonly KeyedRead[];
  /** `true` when `specialFields.keys` is configured but planning refused (unserved clause or > MAX_HELPER_ENRICHED_PARTS clauses). */
  readonly keyedPlanRefused?: boolean;
}

/** Resolve target store abilities from `STORE_PROFILES`, defaulting safely to `MINIMAL_STORE_ABILITIES`. */
export function resolveStoreProfile(
  config?: StorePushdownConfig,
): ResolvedStoreProfile {
  const profile: StoreProfileSpec | undefined =
    typeof config?.storeProfile === "string"
      ? STORE_PROFILES[config.storeProfile]
      : config?.storeProfile;
  const abilityTags: readonly StoreAbility[] =
    config?.storeAbilities ?? profile?.abilities ?? MINIMAL_STORE_ABILITIES;
  const sqlThreeValuedNull =
    config?.sqlThreeValuedNull ?? profile?.sqlThreeValuedNull ?? false;
  return {
    abilities: abilitiesFromList(abilityTags),
    abilityTags,
    sqlThreeValuedNull,
    supportsExact: abilityTags.includes("exact"),
    supportsKeyed: abilityTags.includes("keyed"),
  };
}

function hasFixedConflict(fixed: readonly KeyValuePair[]): boolean {
  const seen = new Map<string, KeyValuePair[1]>();
  for (const [k, v] of fixed) {
    const prev = seen.get(k);
    if (prev !== undefined && !valuesEqual(prev, v)) {
      return true;
    }
    seen.set(k, v);
  }
  return false;
}

function dedupFixed(fixed: readonly KeyValuePair[]): KeyValuePair[] {
  const seen = new Set<string>();
  const out: KeyValuePair[] = [];
  for (const [k, v] of fixed) {
    if (!seen.has(k)) {
      seen.add(k);
      out.push([k, v]);
    }
  }
  return out;
}

function credentialHasNoStar(who: Identification): boolean {
  if (who.credential === undefined) return true;
  return who.credential.every(([scope]) =>
    scope.every(([, id]) => id !== FORBIDDEN_ACTOR_ID),
  );
}

/** Maximum number of disjunctive clauses expanded eagerly/lazily for `helperEnrichedParts`. */
export const MAX_HELPER_ENRICHED_PARTS = 256;

export { countConditionParts } from "./condition.ts";

function attachLazyHelperParts(
  target: CompiledPushdown,
  enriched: Condition,
  helpers: readonly ReturnType<typeof selectBackfilledHelpers>[number][],
  maxParts: number,
): CompiledPushdown {
  if (helpers.length === 0) return target;
  let computed = false;
  let cached: readonly Condition[] | undefined;
  Object.defineProperty(target, "helperEnrichedParts", {
    enumerable: true,
    configurable: true,
    get() {
      if (!computed) {
        computed = true;
        if (countConditionParts(enriched, maxParts) <= maxParts) {
          cached = conditionParts(enriched).map((p) => helperAddAll(helpers, p));
        }
      }
      return cached;
    },
  });
  return target;
}

function applySpecialFieldRewrites(
  rawCombined: Condition,
  specialFields: EntitySpecialFieldsConfig | undefined,
  normalize: boolean,
): {
  readonly combined: Condition;
  readonly backfilledHelpers: ReturnType<typeof selectBackfilledHelpers>;
} {
  if (specialFields === undefined) {
    return { combined: rawCombined, backfilledHelpers: [] };
  }
  const flags = selectBackfilledFlags(specialFields);
  const helpers = selectBackfilledHelpers(specialFields);
  if (flags.length === 0 && helpers.length === 0) {
    return { combined: rawCombined, backfilledHelpers: [] };
  }
  let cur = rawCombined;
  if (flags.length > 0) {
    cur = rewriteWithAllFlagHelpers(flags, cur);
  }
  if (helpers.length > 0) {
    cur = rewriteWithAllExactHelpers(helpers, cur);
  }
  cur = normalize ? normalizeCondition(cur) : simplifyCondition(cur);
  const enriched = helpers.length > 0 ? helperAddAll(helpers, cur) : cur;
  return {
    combined: enriched,
    backfilledHelpers: helpers,
  };
}

/**
 * Returns `true` iff `cond` is syntactically equivalent to the conjunction of
 * `conditionFixed(cond)` (composed solely of `always`, `equals`, and `and`).
 * Used to prove that pushing `compiled.fixed` into `msg.q` faithfully enforces
 * 100% of `compiled.sent` (`Store.readLimited_eq_limited`).
 */
export function isFixedOnlyCondition(cond: Condition): boolean {
  switch (cond.kind) {
    case "always":
    case "equals":
      return true;
    case "and":
      return isFixedOnlyCondition(cond.first) && isFixedOnlyCondition(cond.second);
    case "never":
    case "present":
    case "oneOf":
    case "not":
    case "or":
      return false;
  }
}

function planClausesForCondition(
  keys: NonNullable<EntitySpecialFieldsConfig["keys"]>,
  cond: Condition,
  backfilledHelpers: ReturnType<typeof selectBackfilledHelpers>,
  allowRequiredSort: boolean,
): KeyedRead[] | undefined {
  if (countConditionParts(cond, MAX_HELPER_ENRICHED_PARTS) > MAX_HELPER_ENRICHED_PARTS) {
    return undefined;
  }
  const rawClauses = conditionParts(cond);
  const clauses =
    backfilledHelpers.length > 0
      ? rawClauses.map((p) => helperAddAll(backfilledHelpers, p))
      : rawClauses;
  return keysPlan(keys, clauses, allowRequiredSort);
}

function computeKeyedPlan(
  specialFields: EntitySpecialFieldsConfig | undefined,
  combined: Condition,
  backfilledHelpers: ReturnType<typeof selectBackfilledHelpers>,
  shortCircuitNever: boolean,
): {
  readonly keyedPlan?: readonly KeyedRead[];
  readonly keyedPlanRefused?: boolean;
} {
  if (specialFields?.keys === undefined) {
    return {};
  }
  if (shortCircuitNever) {
    return { keyedPlan: [], keyedPlanRefused: false };
  }
  const allowRequiredSort = specialFields.isKeysRequiredBackfilled?.() === true;
  const direct = planClausesForCondition(
    specialFields.keys,
    combined,
    backfilledHelpers,
    allowRequiredSort,
  );
  if (direct !== undefined) {
    return { keyedPlan: direct, keyedPlanRefused: false };
  }
  // If `normalizeCondition` factored `equals f v1 ∨ equals f v2` into `oneOf f [v1, v2]`
  // on a partition key, unpack `oneOf` via the Lean-proved `Condition.weaken`
  // (`Condition.adapt_spec`, `Condition.holds_any_equals_iff`, `Condition.WellNamed.weaken`),
  // still bounded by `MAX_HELPER_ENRICHED_PARTS`.
  const unpacked = weakenCondition({ oneOf: false, or: true, not: true }, combined);
  const expanded = planClausesForCondition(
    specialFields.keys,
    unpacked,
    backfilledHelpers,
    allowRequiredSort,
  );
  if (expanded !== undefined) {
    return { keyedPlan: expanded, keyedPlanRefused: false };
  }
  return { keyedPlanRefused: true };
}

/**
 * Compile a domain-mode list/load pushdown plan, verifying EVERY Lean theorem
 * side-condition first. Returns `undefined` (plain fallback) if any precondition fails.
 */
export function compileDomainPushdown(params: {
  readonly dir: Directory;
  readonly kinds: Kinds;
  readonly owned: (target: Actor) => Policy;
  readonly limits: Limits;
  readonly who: Identification;
  readonly context: Scope;
  readonly entityKind: EntityKind;
  readonly message: Query;
  readonly acting: Query;
  readonly origQ?: Record<string, unknown>;
  readonly onceRecords?: readonly NamedRecord[];
  readonly declarations?: readonly Declaration[];
  readonly extraBoundKeys?: readonly string[];
  readonly specialFields?: EntitySpecialFieldsConfig;
  readonly reservedPrefix?: string;
  readonly normalize: boolean;
  readonly projectFields: boolean;
  readonly store: ResolvedStoreProfile;
}): CompiledPushdown | undefined {
  const declarations = params.declarations ?? [];
  const comp = completed(params.dir, params.context);
  if (
    !isKindsWellNamed(params.kinds) ||
    !noStarId(params.dir, params.who.user) ||
    !isPlacedChosen(params.kinds, comp, params.acting) ||
    !statesNoField(params.kinds, params.entityKind, params.acting) ||
    !credentialHasNoStar(params.who) ||
    !areDeclarationsWellNamed(declarations)
  ) {
    return undefined;
  }

  if (params.specialFields !== undefined) {
    const sfValid = validateSpecialFieldsConfig(
      params.kinds,
      params.entityKind,
      params.specialFields,
      params.reservedPrefix ?? RESERVED_PREFIX_DEFAULT,
    );
    if (!sfValid.ok) {
      return undefined;
    }
  }

  const syncedMirrors = selectSyncedMirrors(params.specialFields);
  const known = knownFromActing(params.message, params.acting, params.onceRecords ?? []);
  const accessCondition =
    syncedMirrors.length > 0
      ? mirroredConditionBounded(
          params.dir,
          params.kinds,
          params.owned,
          params.limits,
          params.who,
          params.context,
          params.entityKind,
          known,
          declarations,
          syncedMirrors,
          params.normalize,
        )
      : conditionBounded(
          params.dir,
          params.kinds,
          params.owned,
          params.limits,
          params.who,
          params.context,
          params.entityKind,
          known,
          declarations,
          params.normalize,
        );
  if (!isConditionWellNamed(accessCondition)) {
    return undefined;
  }

  const app = appQueryToCondition(params.origQ);
  const rawCombined = conditionWithQuery(app.condition, accessCondition, params.normalize);
  const { combined, backfilledHelpers } = applySpecialFieldRewrites(
    rawCombined,
    params.specialFields,
    params.normalize,
  );
  if (!isConditionWellNamed(combined)) {
    return undefined;
  }

  const sent = weakenCondition(params.store.abilities, combined);
  const rawFixed = conditionFixed(sent);

  const tokenReady = isTokenFieldBackfilledReady(params.specialFields);
  const tokenFieldName = tokenReady ? params.specialFields?.tokenField : undefined;
  const reqTokens =
    tokenFieldName !== undefined
      ? requestScopeTokensBounded(
          params.dir,
          params.kinds,
          params.owned,
          params.limits,
          params.who,
          params.entityKind,
          known,
          declarations,
        )
      : undefined;

  const shortCircuitNever =
    combined.kind === "never" ||
    hasFixedConflict(rawFixed) ||
    (reqTokens !== undefined && reqTokens.length === 0);
  const fixed = shortCircuitNever ? [] : dedupFixed(rawFixed);

  const sql = params.store.sqlThreeValuedNull
    ? sqlOfCondition(params.normalize ? normalizeCondition(sent) : sent)
    : undefined;

  const exact =
    !shortCircuitNever &&
    params.store.supportsExact &&
    app.full &&
    fitsAbilities(params.store.abilities, combined) &&
    (syncedMirrors.length > 0
      ? isMirroredConditionBoundedExact(
          params.dir,
          params.kinds,
          params.owned,
          params.limits,
          params.who,
          params.context,
          params.entityKind,
          known,
          declarations,
          syncedMirrors,
        )
      : isConditionBoundedExact(
          params.dir,
          params.kinds,
          params.owned,
          params.limits,
          params.who,
          params.context,
          params.entityKind,
          known,
          declarations,
        ));

  const projectedFields = params.projectFields
    ? computeStaticProjectedFields(
        params.dir,
        params.kinds,
        params.owned,
        params.limits,
        params.who,
        params.context,
        params.entityKind,
        params.extraBoundKeys,
      )
    : undefined;

  const keyed = computeKeyedPlan(
    params.specialFields,
    combined,
    backfilledHelpers,
    shortCircuitNever,
  );

  const result: CompiledPushdown = {
    accessCondition,
    combined,
    sent,
    ...(sql !== undefined ? { sql } : {}),
    fixed,
    sentIsFixedOnly: isFixedOnlyCondition(sent),
    shortCircuitNever,
    exact,
    ...(projectedFields !== undefined ? { projectedFields } : {}),
    ...(reqTokens !== undefined ? { requestScopeTokens: reqTokens } : {}),
    ...(tokenFieldName !== undefined ? { tokenFieldName } : {}),
    ...(keyed.keyedPlan !== undefined ? { keyedPlan: keyed.keyedPlan } : {}),
    ...(keyed.keyedPlanRefused !== undefined
      ? { keyedPlanRefused: keyed.keyedPlanRefused }
      : {}),
  };
  return attachLazyHelperParts(result, combined, backfilledHelpers, MAX_HELPER_ENRICHED_PARTS);
}

/**
 * Compile a direct-policy (or system-origin) list/load pushdown plan, verifying
 * `Policy.Definable` and declaration well-namedness first.
 */
export function compileDirectPushdown(params: {
  readonly policy: Policy;
  readonly message: Query;
  readonly system?: readonly KeyValuePair[];
  readonly actorFields?: readonly KeyValuePair[];
  readonly acting?: Query;
  readonly origQ?: Record<string, unknown>;
  readonly onceRecords?: readonly NamedRecord[];
  readonly declarations?: readonly Declaration[];
  readonly specialFields?: EntitySpecialFieldsConfig;
  readonly reservedPrefix?: string;
  readonly normalize: boolean;
  readonly projectFields: boolean;
  readonly store: ResolvedStoreProfile;
}): CompiledPushdown | undefined {
  const declarations = params.declarations ?? [];
  if (!definePolicy(params.policy).ok || !areDeclarationsWellNamed(declarations)) {
    return undefined;
  }
  if (params.specialFields !== undefined) {
    const sfValid = validateDirectSpecialFieldsConfig(
      params.specialFields,
      params.reservedPrefix ?? RESERVED_PREFIX_DEFAULT,
    );
    if (!sfValid.ok) {
      return undefined;
    }
  }

  const syncedMirrors = selectSyncedMirrors(params.specialFields);
  const known =
    params.acting !== undefined
      ? knownFromActing(params.message, params.acting, params.onceRecords ?? [])
      : knownOfPassed(
          params.message,
          params.system ?? [],
          params.actorFields ?? [],
          params.onceRecords ?? [],
        );
  const accessCondition =
    syncedMirrors.length > 0
      ? policyMirroredCondition(
          params.policy,
          known,
          declarations,
          syncedMirrors,
          params.normalize,
        )
      : (() => {
          const rawAccess = policyDeclaredCondition(params.policy, known, declarations);
          return params.normalize ? normalizeCondition(rawAccess) : rawAccess;
        })();
  if (!isConditionWellNamed(accessCondition)) {
    return undefined;
  }

  const app = appQueryToCondition(params.origQ);
  const rawCombined = params.normalize
    ? conditionWithQuery(app.condition, accessCondition, true)
    : simplifyCondition(
        condAnd(app.condition, givenCondition(conditionFixed(app.condition), accessCondition)),
      );
  const { combined, backfilledHelpers } = applySpecialFieldRewrites(
    rawCombined,
    params.specialFields,
    params.normalize,
  );
  if (!isConditionWellNamed(combined)) {
    return undefined;
  }

  const sent = weakenCondition(params.store.abilities, combined);
  const rawFixed = conditionFixed(sent);
  const shortCircuitNever = combined.kind === "never" || hasFixedConflict(rawFixed);
  const fixed = shortCircuitNever ? [] : dedupFixed(rawFixed);
  const sql = params.store.sqlThreeValuedNull
    ? sqlOfCondition(params.normalize ? normalizeCondition(sent) : sent)
    : undefined;
  const exact =
    !shortCircuitNever &&
    params.store.supportsExact &&
    app.full &&
    fitsAbilities(params.store.abilities, combined) &&
    isPolicyMirroredCovered(params.policy, known, declarations, syncedMirrors);
  const projectedFields = params.projectFields
    ? ownFieldsOfKeys(policyReads(params.policy))
    : undefined;
  const keyed = computeKeyedPlan(
    params.specialFields,
    combined,
    backfilledHelpers,
    shortCircuitNever,
  );

  const result: CompiledPushdown = {
    accessCondition,
    combined,
    sent,
    ...(sql !== undefined ? { sql } : {}),
    fixed,
    sentIsFixedOnly: isFixedOnlyCondition(sent),
    shortCircuitNever,
    exact,
    ...(projectedFields !== undefined ? { projectedFields } : {}),
    ...(keyed.keyedPlan !== undefined ? { keyedPlan: keyed.keyedPlan } : {}),
    ...(keyed.keyedPlanRefused !== undefined
      ? { keyedPlanRefused: keyed.keyedPlanRefused }
      : {}),
  };
  return attachLazyHelperParts(result, combined, backfilledHelpers, MAX_HELPER_ENRICHED_PARTS);
}

/**
 * Shallow-clone a query object preserving all own property descriptors (including
 * non-enumerable own filters recognized by `appQueryToCondition`), optionally
 * omitting keys in `skipKeys`.
 */
export function cloneQueryPreservingOwn(
  origQ: Record<string, unknown> | undefined,
  skipKeys?: ReadonlySet<string>,
): Record<string, unknown> {
  if (origQ === undefined || origQ === null || typeof origQ !== "object") {
    return {};
  }
  const copy: Record<string, unknown> = {};
  for (const key of Object.getOwnPropertyNames(origQ)) {
    if (skipKeys?.has(key)) continue;
    const desc = Object.getOwnPropertyDescriptor(origQ, key);
    if (desc !== undefined) {
      Object.defineProperty(copy, key, {
        value: origQ[key],
        enumerable: Boolean(desc.enumerable),
        writable: true,
        configurable: true,
      });
    }
  }
  return copy;
}

/**
 * Default safe query translator for any standard Seneca store plugin:
 * pushes top-level fixed scalar equalities (`compiled.fixed`) into `msg.q`
 * without clobbering existing operator objects, and augments caller-supplied
 * `fields$` with any extra fields required by the access check.
 */
export function buildPriorListQuery(
  origQ: Record<string, unknown> | undefined,
  compiled: CompiledPushdown,
  customApply?: (
    origQ: Record<string, unknown>,
    compiled: CompiledPushdown,
  ) => Record<string, unknown>,
): { readonly q: Record<string, unknown>; readonly extraProjectedFields: readonly string[] } {
  const baseQ: Record<string, unknown> = cloneQueryPreservingOwn(origQ);

  let nextQ: Record<string, unknown>;
  if (customApply !== undefined) {
    nextQ = customApply(baseQ, compiled);
  } else {
    nextQ = cloneQueryPreservingOwn(baseQ);
    for (const [field, val] of compiled.fixed) {
      if (!Object.hasOwn(nextQ, field)) {
        Object.defineProperty(nextQ, field, {
          value: val,
          enumerable: true,
          writable: true,
          configurable: true,
        });
      }
    }
  }

  const extraProjectedFields: string[] = [];
  const callerFields = baseQ["fields$"];
  if (
    Array.isArray(callerFields) &&
    callerFields.every((f): f is string => typeof f === "string")
  ) {
    if (compiled.projectedFields !== undefined) {
      const merged = [...callerFields];
      for (const f of compiled.projectedFields) {
        if (!merged.includes(f)) {
          merged.push(f);
          if (f !== "id") {
            extraProjectedFields.push(f);
          }
        }
      }
      nextQ["fields$"] = merged;
    } else {
      // Static projection is not proved safe; fetch full entities for authorization
      // and project back to callerFields afterwards.
      delete nextQ["fields$"];
    }
  }

  return { q: nextQ, extraProjectedFields };
}

/**
 * Project an authorized entity down to caller-requested `fields$` (preserving
 * `id` and `$`-suffixed Seneca metadata keys).
 */
export function projectEntityToFields(
  entity: unknown,
  callerFields: readonly string[] | undefined,
): unknown {
  if (
    callerFields === undefined ||
    entity === null ||
    entity === undefined ||
    typeof entity !== "object"
  ) {
    return entity;
  }
  const keep = new Set<string>(["id", ...callerFields]);
  const maybeEnt = entity as { clone$?: () => Record<string, unknown> };
  if (typeof maybeEnt.clone$ === "function") {
    const cloned = maybeEnt.clone$();
    for (const key of Object.getOwnPropertyNames(cloned)) {
      if (!key.endsWith("$") && !keep.has(key)) {
        delete cloned[key];
      }
    }
    return cloned;
  }
  const src = entity as Record<string, unknown>;
  const copy: Record<string, unknown> = {};
  for (const key of Object.getOwnPropertyNames(src)) {
    if (key.endsWith("$") || keep.has(key)) {
      copy[key] = src[key];
    }
  }
  return copy;
}

/**
 * Strip only the extra fields we appended to a caller-supplied `fields$` list
 * so returned entities match the exact shape produced by the underlying store.
 */
export function stripExtraProjectedFields(
  entity: unknown,
  extraFields: readonly string[],
): unknown {
  if (
    extraFields.length === 0 ||
    entity === null ||
    entity === undefined ||
    typeof entity !== "object"
  ) {
    return entity;
  }
  const maybeEnt = entity as { clone$?: () => Record<string, unknown> };
  if (typeof maybeEnt.clone$ === "function") {
    const cloned = maybeEnt.clone$();
    for (const f of extraFields) {
      delete cloned[f];
    }
    return cloned;
  }
  const copy: Record<string, unknown> = { ...(entity as Record<string, unknown>) };
  for (const f of extraFields) {
    delete copy[f];
  }
  return copy;
}

const STANDARD_DOLLAR_DIRECTIVES = new Set(["sort$", "skip$", "limit$", "fields$"]);

/** Returns `true` iff `origQ` contains a `$`-suffixed directive outside `sort$/skip$/limit$/fields$`. */
export function hasUnknownDollarDirective(
  origQ: Record<string, unknown> | undefined,
): boolean {
  if (origQ === undefined || origQ === null || typeof origQ !== "object") {
    return false;
  }
  for (const key of Object.getOwnPropertyNames(origQ)) {
    if (key.endsWith("$") && !STANDARD_DOLLAR_DIRECTIVES.has(key)) {
      return true;
    }
  }
  return false;
}

function isNonNegSafeInt(x: unknown): x is number {
  return typeof x === "number" && Number.isSafeInteger(x) && x >= 0;
}

export interface ParsedPagination {
  readonly hasPagination: boolean;
  /** `true` iff every present `skip$`/`limit$` is a non-negative safe integer. */
  readonly standard: boolean;
  readonly skip: number;
  readonly limit?: number;
}

/** Parse standard Seneca `skip$` / `limit$` pagination directives from `msg.q`. */
export function parseListPagination(
  origQ: Record<string, unknown> | undefined,
): ParsedPagination {
  if (origQ === undefined || origQ === null || typeof origQ !== "object") {
    return { hasPagination: false, standard: false, skip: 0 };
  }
  const rawSkip = origQ["skip$"];
  const rawLimit = origQ["limit$"];
  const hasPagination = rawSkip !== undefined || rawLimit !== undefined;
  if (!hasPagination) {
    return { hasPagination: false, standard: false, skip: 0 };
  }
  const skipOk = rawSkip === undefined || isNonNegSafeInt(rawSkip);
  const limitOk = rawLimit === undefined || isNonNegSafeInt(rawLimit);
  if (!skipOk || !limitOk) {
    return { hasPagination: true, standard: false, skip: 0 };
  }
  return {
    hasPagination: true,
    standard: true,
    skip: rawSkip ?? 0,
    ...(rawLimit !== undefined ? { limit: rawLimit } : {}),
  };
}

const PAGINATION_KEYS = new Set(["skip$", "limit$"]);

/** Return a shallow copy of `origQ` with `skip$` and `limit$` removed, preserving all other own properties. */
export function stripPaginationFromQuery(
  origQ: Record<string, unknown> | undefined,
): Record<string, unknown> {
  return cloneQueryPreservingOwn(origQ, PAGINATION_KEYS);
}

function fixedMatchesOrAbsentInOrigQ(
  fixed: readonly KeyValuePair[],
  origQ: Record<string, unknown> | undefined,
): boolean {
  if (origQ === undefined) return true;
  for (const [field, val] of fixed) {
    if (Object.hasOwn(origQ, field)) {
      const origVal = readValue(origQ[field]);
      if (origVal === undefined || !valuesEqual(origVal, val)) {
        return false;
      }
    }
  }
  return true;
}

/**
 * Soundness gate for pushing `skip$` / `limit$` directly to `this.prior`
 * (`Store.readLimited_eq_limited`, `Limited.lean`).
 * Returns `true` ONLY when `compiled.exact` holds, `origQ` has no unknown `$`-directives,
 * and either a custom `applyConditionToQuery` is explicitly asserted exact via
 * `storeQueryExact: true`, OR the default translator is used and `compiled.sent`
 * is fixed-only (`sentIsFixedOnly`) with no `origQ` field conflict.
 */
export function canPushExactPagination(
  compiled: CompiledPushdown,
  origQ: Record<string, unknown> | undefined,
  storeQueryExact?: boolean,
  hasCustomApply?: boolean,
): boolean {
  if (!compiled.exact || compiled.shortCircuitNever) {
    return false;
  }
  if (hasUnknownDollarDirective(origQ)) {
    return false;
  }
  if (hasCustomApply === true) {
    return storeQueryExact === true;
  }
  return compiled.sentIsFixedOnly && fixedMatchesOrAbsentInOrigQ(compiled.fixed, origQ);
}

/**
 * Returns `true` if pushing `read.key` into `origQ` would conflict with an existing
 * field entry or unknown `$`-directive in `origQ`.
 */
export function keyedReadConflictsWithOrigQ(
  origQ: Record<string, unknown> | undefined,
  read: KeyedRead,
): boolean {
  if (hasUnknownDollarDirective(origQ)) {
    return true;
  }
  if (origQ === undefined) {
    return false;
  }
  for (const [field, val] of read.key) {
    if (Object.hasOwn(origQ, field)) {
      const origVal = readValue(origQ[field]);
      if (origVal === undefined || !valuesEqual(origVal, val)) {
        return true;
      }
    }
  }
  return false;
}

function readEntityRawField(entity: unknown, field: string): unknown {
  if (entity === null || entity === undefined || typeof entity !== "object") {
    return undefined;
  }
  const maybeEnt = entity as { data$?: (own?: boolean) => Record<string, unknown> };
  if (typeof maybeEnt.data$ === "function") {
    return maybeEnt.data$(false)[field];
  }
  return (entity as Record<string, unknown>)[field];
}

function scalarTypeRank(v: unknown): number {
  switch (typeof v) {
    case "boolean":
      return 0;
    case "number":
      return 1;
    case "string":
      return 2;
    default:
      return 3;
  }
}

function compareScalarValues(a: unknown, b: unknown): number {
  const aMissing = a === undefined || a === null;
  const bMissing = b === undefined || b === null;
  if (aMissing && bMissing) return 0;
  if (aMissing) return 1;
  if (bMissing) return -1;
  if (typeof a === typeof b) {
    if (typeof a === "number" && typeof b === "number") {
      if (Number.isNaN(a) && Number.isNaN(b)) return 0;
      if (Number.isNaN(a)) return 1;
      if (Number.isNaN(b)) return -1;
      return a < b ? -1 : a > b ? 1 : 0;
    }
    if (typeof a === "string" && typeof b === "string") {
      return a < b ? -1 : a > b ? 1 : 0;
    }
    if (typeof a === "boolean" && typeof b === "boolean") {
      return (a ? 1 : 0) - (b ? 1 : 0);
    }
    const sa = String(a);
    const sb = String(b);
    return sa < sb ? -1 : sa > sb ? 1 : 0;
  }
  return scalarTypeRank(a) - scalarTypeRank(b);
}

function parseSortSpec(
  origQ: Record<string, unknown> | undefined,
): Array<[string, 1 | -1]> | undefined {
  if (origQ === undefined || origQ === null || typeof origQ !== "object") {
    return undefined;
  }
  const sortRaw = origQ["sort$"];
  if (
    sortRaw === undefined ||
    sortRaw === null ||
    typeof sortRaw !== "object" ||
    Array.isArray(sortRaw)
  ) {
    return undefined;
  }
  const sortObj = sortRaw as Record<string, unknown>;
  const keys = Object.keys(sortObj);
  if (keys.length === 0) return undefined;
  const entries: Array<[string, 1 | -1]> = [];
  for (const key of keys) {
    const dir = sortObj[key];
    if (typeof dir !== "number" || !Number.isFinite(dir) || dir === 0) {
      return undefined;
    }
    entries.push([key, dir > 0 ? 1 : -1]);
  }
  return entries;
}

/** Extract field names referenced by a valid Seneca `sort$` specification. */
export function extractSortFields(
  origQ: Record<string, unknown> | undefined,
): string[] | undefined {
  const entries = parseSortSpec(origQ);
  return entries?.map(([f]) => f);
}

/** Deterministic ascending comparator on entity `id` (fallback for `strictKeyedStore` without `sort$`). */
export function compareEntityById(a: unknown, b: unknown): number {
  return compareScalarValues(readEntityRawField(a, "id"), readEntityRawField(b, "id"));
}

/**
 * Build a deterministic comparator from a Seneca `sort$: { field: 1 | -1 }` directive.
 * Returns `0` on ties so `mergeManyOrdered` preserves all distinct entities with equal sort keys
 * while `dedupRawById` removes true cross-branch duplicates.
 */
export function comparatorFromSortQuery(
  origQ: Record<string, unknown> | undefined,
): ((a: unknown, b: unknown) => number) | undefined {
  const entries = parseSortSpec(origQ);
  if (entries === undefined) return undefined;
  return (a: unknown, b: unknown): number => {
    for (const [field, dir] of entries) {
      const cmp = compareScalarValues(
        readEntityRawField(a, field),
        readEntityRawField(b, field),
      );
      if (cmp !== 0) {
        return cmp * dir;
      }
    }
    return 0;
  };
}

/**
 * Build the `msg.q` payload for a single `KeyedRead` branch (`Keys.filter_readPlan`),
 * stripping global `skip$`/`limit$` and ensuring `fields$` includes `id`, projected
 * authorization fields, and any sort fields needed for K-way merge (or stripping `fields$`
 * entirely when static projection is unproved or an opaque `rankEntity` callback is used).
 */
export function buildKeyedReadQuery(
  origQ: Record<string, unknown> | undefined,
  read: KeyedRead,
  compiled: CompiledPushdown,
  storeAbilities: ConditionAbilities,
  options?: {
    readonly customKeyedToQuery?: (
      origQ: Record<string, unknown>,
      read: KeyedRead,
      compiled: CompiledPushdown,
    ) => Record<string, unknown>;
    readonly extraRequiredFields?: readonly string[];
    readonly stripFieldsForRank?: boolean;
  },
): Record<string, unknown> {
  const baseQ = stripPaginationFromQuery(origQ);
  let nextQ: Record<string, unknown>;
  if (options?.customKeyedToQuery !== undefined) {
    nextQ = options.customKeyedToQuery(baseQ, read, compiled);
  } else {
    nextQ = cloneQueryPreservingOwn(baseQ);
    for (const [field, val] of read.key) {
      Object.defineProperty(nextQ, field, {
        value: val,
        enumerable: true,
        writable: true,
        configurable: true,
      });
    }
    for (const [field, val] of conditionFixed(weakenCondition(storeAbilities, read.filter))) {
      if (!Object.hasOwn(nextQ, field)) {
        Object.defineProperty(nextQ, field, {
          value: val,
          enumerable: true,
          writable: true,
          configurable: true,
        });
      }
    }
  }

  const callerFields = baseQ["fields$"];
  if (
    Array.isArray(callerFields) &&
    callerFields.every((f): f is string => typeof f === "string")
  ) {
    if (options?.stripFieldsForRank === true || compiled.projectedFields === undefined) {
      delete nextQ["fields$"];
    } else {
      const merged = [
        ...new Set([
          ...callerFields,
          "id",
          ...compiled.projectedFields,
          ...(options?.extraRequiredFields ?? []),
        ]),
      ];
      nextQ["fields$"] = merged;
    }
  }
  return nextQ;
}

function flattenAndTerms(terms: Record<string, unknown>[]): Record<string, unknown>[] {
  const out: Record<string, unknown>[] = [];
  for (const term of terms) {
    const keys = Object.keys(term);
    if (keys.length === 0) continue;
    if (keys.length === 1 && keys[0] === "and$" && Array.isArray(term["and$"])) {
      out.push(...flattenAndTerms(term["and$"] as Record<string, unknown>[]));
    } else {
      out.push(term);
    }
  }
  return out;
}

function flattenOrTerms(terms: Record<string, unknown>[]): Record<string, unknown>[] {
  const out: Record<string, unknown>[] = [];
  for (const term of terms) {
    const keys = Object.keys(term);
    if (keys.length === 1 && keys[0] === "or$" && Array.isArray(term["or$"])) {
      out.push(...flattenOrTerms(term["or$"] as Record<string, unknown>[]));
    } else {
      out.push(term);
    }
  }
  return out;
}

type SqlQueryConv =
  | { readonly kind: "true" }
  | { readonly kind: "false" }
  | { readonly kind: "query"; readonly q: Record<string, unknown> }
  | { readonly kind: "unsupported" };

function convertSqlCondition(sql: SqlCondition): SqlQueryConv {
  switch (sql.kind) {
    case "true":
      return { kind: "true" };
    case "false":
      return { kind: "false" };
    case "eq":
      return { kind: "query", q: { [sql.field]: sql.value } };
    case "neq":
      return { kind: "query", q: { [sql.field]: { ne$: sql.value } } };
    case "isNull":
      return { kind: "query", q: { [sql.field]: null } };
    case "isNotNull":
      return { kind: "query", q: { [sql.field]: { ne$: null } } };
    case "inList": {
      if (sql.values.length === 0) return { kind: "false" };
      if (sql.values.length === 1) {
        return { kind: "query", q: { [sql.field]: sql.values[0]! } };
      }
      return { kind: "query", q: { [sql.field]: { in$: [...sql.values] } } };
    }
    case "notInList": {
      // Under SQL 3-valued logic, `col NOT IN ()` is TRUE only when `col IS NOT NULL`.
      if (sql.values.length === 0) {
        return { kind: "query", q: { [sql.field]: { ne$: null } } };
      }
      if (sql.values.length === 1) {
        return { kind: "query", q: { [sql.field]: { ne$: sql.values[0]! } } };
      }
      return { kind: "query", q: { [sql.field]: { nin$: [...sql.values] } } };
    }
    case "and": {
      const a = convertSqlCondition(sql.first);
      const b = convertSqlCondition(sql.second);
      if (a.kind === "unsupported" || b.kind === "unsupported") return { kind: "unsupported" };
      if (a.kind === "false" || b.kind === "false") return { kind: "false" };
      if (a.kind === "true") return b;
      if (b.kind === "true") return a;
      const flat = flattenAndTerms([a.q, b.q]);
      if (flat.length === 0) return { kind: "true" };
      if (flat.length === 1) return { kind: "query", q: flat[0]! };
      return { kind: "query", q: { and$: flat } };
    }
    case "or": {
      const a = convertSqlCondition(sql.first);
      const b = convertSqlCondition(sql.second);
      if (a.kind === "unsupported" || b.kind === "unsupported") return { kind: "unsupported" };
      if (a.kind === "true" || b.kind === "true") return { kind: "true" };
      if (a.kind === "false") return b;
      if (b.kind === "false") return a;
      const flat = flattenOrTerms([a.q, b.q]);
      if (flat.length === 1) return { kind: "query", q: flat[0]! };
      return { kind: "query", q: { or$: flat } };
    }
    case "not":
      // `sqlOfCondition` pushes all negations to leaves (`SqlCondition.eval3_ofCondition`);
      // refuse raw `not` rather than risking SQL 3-valued NULL distortion.
      return { kind: "unsupported" };
  }
}

/**
 * Translate a Lean-verified `SqlCondition` (`SqlCondition.holds_ofCondition_iff`,
 * `SqlStore.keeps_toStore`) into a standard Seneca query object (`and$`, `or$`, `in$`,
 * `nin$`, `ne$`, `null`) understood by `@seneca/postgres-store` and other SQL Seneca
 * stores — with zero database driver imports or raw SQL strings.
 *
 * Returns `undefined` if `sql` contains an unsupported raw `not` node or folds to `false`
 * (top-level `false` is already short-circuited by `compiled.shortCircuitNever`).
 */
export function sqlConditionToSenecaQuery(
  sql: SqlCondition,
): Record<string, unknown> | undefined {
  const conv = convertSqlCondition(sql);
  if (conv.kind === "true") return {};
  if (conv.kind === "query") return conv.q;
  return undefined;
}

/**
 * Standard `applyConditionToQuery` translator for SQL-backed Seneca store plugins such as
 * `@seneca/postgres-store` (`SqlCondition.holds_ofCondition_iff`).
 *
 * Preserves all `$`-directives (`sort$`, `skip$`, `limit$`, `fields$`) at the top level and
 * conjoins caller non-directive filters with `compiled.sql` via `and$` so multi-field
 * operators never collide inside store query normalizers.
 */
export function applySqlConditionToQuery(
  origQ: Record<string, unknown>,
  compiled: CompiledPushdown,
): Record<string, unknown> {
  const fallbackFixed = (): Record<string, unknown> => {
    const nextQ = cloneQueryPreservingOwn(origQ);
    for (const [field, val] of compiled.fixed) {
      if (!Object.hasOwn(nextQ, field)) {
        Object.defineProperty(nextQ, field, {
          value: val,
          enumerable: true,
          writable: true,
          configurable: true,
        });
      }
    }
    return nextQ;
  };

  if (compiled.sql === undefined || hasUnknownDollarDirective(origQ)) {
    return fallbackFixed();
  }
  const sqlQuery = sqlConditionToSenecaQuery(compiled.sql);
  if (sqlQuery === undefined) {
    return fallbackFixed();
  }

  const directives: Record<string, unknown> = {};
  const callerTerms: Record<string, unknown>[] = [];
  for (const key of Object.getOwnPropertyNames(origQ)) {
    if (STANDARD_DOLLAR_DIRECTIVES.has(key)) {
      directives[key] = origQ[key];
    } else if (key === "and$" && Array.isArray(origQ[key])) {
      for (const sub of origQ[key] as unknown[]) {
        if (sub !== null && typeof sub === "object" && !Array.isArray(sub)) {
          callerTerms.push(sub as Record<string, unknown>);
        }
      }
    } else if (key === "or$" && Array.isArray(origQ[key])) {
      callerTerms.push({ or$: origQ[key] });
    } else if (!key.endsWith("$")) {
      // Keep each caller field as its own term so operators on distinct fields never collide.
      const term: Record<string, unknown> = {};
      Object.defineProperty(term, key, {
        value: origQ[key],
        enumerable: true,
        writable: true,
        configurable: true,
      });
      callerTerms.push(term);
    }
  }

  const combinedTerms = flattenAndTerms([...callerTerms, sqlQuery]);
  if (combinedTerms.length === 0) {
    return directives;
  }
  if (combinedTerms.length === 1) {
    return { ...combinedTerms[0]!, ...directives };
  }
  return { and$: combinedTerms, ...directives };
}

