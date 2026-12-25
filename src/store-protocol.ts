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

import type { Identification, Limits } from "./bounds.ts";
import {
  abilitiesFromList,
  condAnd,
  conditionFixed,
  conditionParts,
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
import { valuesEqual, type KeyValuePair, type Query } from "./value.ts";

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
}

export interface ResolvedStoreProfile {
  readonly abilities: ConditionAbilities;
  readonly abilityTags: readonly StoreAbility[];
  readonly sqlThreeValuedNull: boolean;
  readonly supportsExact: boolean;
}

export interface CompiledPushdown {
  readonly accessCondition: Condition;
  readonly combined: Condition;
  readonly sent: Condition;
  readonly sql?: SqlCondition;
  readonly fixed: readonly KeyValuePair[];
  readonly shortCircuitNever: boolean;
  readonly exact: boolean;
  readonly projectedFields?: readonly string[];
  /** Disjunctive clauses of `combined` enriched with `Helper.addAll` (`Helper.list_addAll_eq_some`). */
  readonly helperEnrichedParts?: readonly Condition[];
  /** Multi-valued scope token query set (`Directory.visibleBounded_readTokens_scopeTokens`). */
  readonly requestScopeTokens?: readonly string[];
  /** Name of the entity's multi-valued scope token field (when configured). */
  readonly tokenFieldName?: string;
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

/**
 * Compute the exact number of disjunctive clauses `conditionParts(cond)` would emit,
 * capped at `limit + 1`, in O(|AST|) time with zero array allocations.
 */
export function countConditionParts(cond: Condition, limit: number): number {
  switch (cond.kind) {
    case "never":
      return 0;
    case "always":
    case "equals":
    case "present":
    case "oneOf":
    case "not":
      return 1;
    case "or": {
      const a = countConditionParts(cond.first, limit);
      if (a > limit) return limit + 1;
      const b = countConditionParts(cond.second, limit - a);
      return a + b > limit ? limit + 1 : a + b;
    }
    case "and": {
      const a = countConditionParts(cond.first, limit);
      if (a === 0) return 0;
      if (a > limit) return limit + 1;
      const b = countConditionParts(cond.second, limit);
      if (b === 0) return 0;
      if (b > limit || a > Math.floor(limit / b)) return limit + 1;
      return a * b;
    }
  }
}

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

  const result: CompiledPushdown = {
    accessCondition,
    combined,
    sent,
    ...(sql !== undefined ? { sql } : {}),
    fixed,
    shortCircuitNever,
    exact,
    ...(projectedFields !== undefined ? { projectedFields } : {}),
    ...(reqTokens !== undefined ? { requestScopeTokens: reqTokens } : {}),
    ...(tokenFieldName !== undefined ? { tokenFieldName } : {}),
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

  const result: CompiledPushdown = {
    accessCondition,
    combined,
    sent,
    ...(sql !== undefined ? { sql } : {}),
    fixed,
    shortCircuitNever,
    exact,
    ...(projectedFields !== undefined ? { projectedFields } : {}),
  };
  return attachLazyHelperParts(result, combined, backfilledHelpers, MAX_HELPER_ENRICHED_PARTS);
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
  const baseQ: Record<string, unknown> =
    origQ !== undefined && origQ !== null && typeof origQ === "object" ? { ...origQ } : {};

  let nextQ: Record<string, unknown>;
  if (customApply !== undefined) {
    nextQ = customApply(baseQ, compiled);
  } else {
    nextQ = { ...baseQ };
    for (const [field, val] of compiled.fixed) {
      if (!(field in nextQ)) {
        nextQ[field] = val;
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
