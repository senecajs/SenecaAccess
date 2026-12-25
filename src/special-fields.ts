// Special-purpose entity fields and save-side enforcement mirroring
// spec/SenecaAccess/Keyed.lean (`Index`, `Keys`),
// spec/SenecaAccess/Declared.lean (`Helper`), and
// spec/SenecaAccess/SpecialFields.lean (Parts 1-4).
//
// Theorem citations (OPTIMISATION_MANIFEST.specialPurposeFields):
//   - Helper.write_ignores_client, Helper.exact_writeAll, Helper.carries_writeAll
//   - Directory.complete_writeAll_iff, Directory.namedFromAbove_writeAll_iff,
//     Directory.starRecord_writeAll_iff, Directory.sameEntityOf_writeAll_iff
//   - Directory.AllowsSaveWithHelpers.exact_helpers, Directory.AllowsSaveWithHelpers.carries_keys,
//     Directory.not_allowsSaveWithHelpers_of_not_carries_keys
//   - Helper.holds_add_iff, Helper.canServe_add, Helper.holds_addAll_iff,
//     Helper.list_addAll_eq_some, Directory.list_declaredConditionIn_eq_some
//   - Helper.holds_equals_iff_exact, Helper.holds_not_equals_iff_exact,
//     Helper.holds_oneOf_iff_exact, Helper.holds_not_oneOf_iff_exact,
//     Helper.holds_present_iff_total
//   - FlagHelper.carries_write, FlagHelper.holds_rewrite_iff, FlagHelper.canServe_rewrite
//   - TokenStore.filter_readTokens, TokenStore.readTokens_eq_filter_of_exact
//   - Directory.requestScopeTokens_covers, Directory.visibleIn_readTokens_scopeTokens,
//     Directory.visibleBounded_readTokens_scopeTokens
//   - Mirror.synced_of_history_unchanged, Policy.holds_mirroredCondition_of_allowsEntity,
//     Policy.allowsEntity_iff_holds_mirroredCondition, Policy.wellNamed_mirroredCondition,
//     Directory.holds_mirroredConditionBounded_of_allowsEntityBounded,
//     Directory.allowsEntityBounded_iff_holds_mirroredConditionBounded,
//     Directory.visibleBounded_read_mirroredConditionBounded

import { guarded, type Identification, type Limits, type Origin } from "./bounds.ts";
import {
  ALWAYS,
  NEVER,
  condAll,
  condAnd,
  condEquals,
  condNot,
  condOfPair,
  condOneOf,
  condOr,
  condPresent,
  conditionFields,
  conditionFixed,
  conditionsEqual,
  givenCondition,
  holdsCondition,
  isConditionWellNamed,
  simplifyCondition,
  withinCondition,
  type Condition,
} from "./condition.ts";
import { carriedId, fieldOf, withinContext, type EntityKind } from "./context.ts";
import { declaredTests, policyDeclaredCondition, type Declaration } from "./declared.ts";
import { allowsOperation } from "./entity.ts";
import { contextFixesPlaces, requestBounds } from "./fast-check.ts";
import { ORIGINS } from "./gen/vocab.ts";
import {
  isFieldName,
  markDerived,
  markField,
  markRecord,
  markRecordField,
  type NamedRecord,
} from "./key.ts";
import {
  factOf,
  patternBites,
  patternLeft,
  policyConditionOf,
  type Known,
  type KnownFact,
} from "./known.ts";
import { normalizeCondition } from "./normalize.ts";
import { directoryPinnedEntity } from "./pinned.ts";
import type { Policy } from "./policy.ts";
import {
  NOTHING,
  findKind,
  reach,
  type Actor,
  type Directory,
  type Kinds,
  type Scope,
} from "./reach.ts";
import {
  allowsOperationPlaced,
  allowsSaveWith,
  ownershipFields,
  setKey,
  storedFrom,
  systemToStore,
  toStore,
  type Save,
} from "./saves.ts";
import { valuesEqual, type AccessValue, type Pattern, type Query } from "./value.ts";

// --- Shared query helper (`SpecialFields.clearKey`) ---

/** `clearKey` (`SpecialFields.lean`): return a shallow copy of `entity` with `key` removed. */
export function clearKey(entity: Query, key: string): Query {
  const next = new Map(entity);
  next.delete(key);
  return next;
}

// --- Store key declarations (`Keyed.lean`: `Index`, `Keys`) ---

/** `Index` (`Keyed.lean`): declared store index (partition key attributes + optional sort key attributes). */
export interface StoreIndex {
  readonly partition: readonly string[];
  readonly sort?: readonly string[];
}

/** `Keys` (`Keyed.lean`): declared store indexes, required attributes, and keyable-value predicate. */
export interface StoreKeys {
  readonly indexes: readonly StoreIndex[];
  readonly required?: readonly string[];
  readonly keyable?: (value: AccessValue) => boolean;
}

/** `Index.attributes` (`Keyed.lean`): `partition ++ sort`. */
export function indexAttributes(index: StoreIndex): string[] {
  return [...index.partition, ...(index.sort ?? [])];
}

function isKeyableValue(keys: StoreKeys, value: AccessValue): boolean {
  return keys.keyable === undefined ? true : keys.keyable(value);
}

/** `Keys.canKey` (`Keyed.lean`): `entity` has a keyable value for `field`. */
export function keysCanKey(keys: StoreKeys, entity: Query, field: string): boolean {
  const value = entity.get(markField(field));
  return value !== undefined && isKeyableValue(keys, value);
}

/** `Keys.holds` (`Keyed.lean`): every key attribute of `index` is keyable on `entity`. */
export function keysHolds(keys: StoreKeys, index: StoreIndex, entity: Query): boolean {
  return indexAttributes(index).every((field) => keysCanKey(keys, entity, field));
}

/** `Keys.Carries` (`Keyed.lean`): `entity` carries a keyable value for every `keys.required` field. */
export function keysCarries(keys: StoreKeys, entity: Query): boolean {
  return (keys.required ?? []).every((field) => keysCanKey(keys, entity, field));
}

/** `Keys.fixedValue` (`Keyed.lean`): first keyable value that `clause` fixes for `field`. */
export function keysFixedValue(
  keys: StoreKeys,
  clause: Condition,
  field: string,
): AccessValue | undefined {
  for (const [f, v] of conditionFixed(clause)) {
    if (f === field && isKeyableValue(keys, v)) {
      return v;
    }
  }
  return undefined;
}

/**
 * `Keys.canServe` (`Keyed.lean`): `index` has a non-empty partition key, `clause` fixes a
 * keyable value for every partition attribute, and every sort attribute is fixed or in `keys.required`.
 */
export function keysCanServe(
  keys: StoreKeys,
  index: StoreIndex,
  clause: Condition,
): boolean {
  if (index.partition.length === 0) return false;
  if (!index.partition.every((f) => keysFixedValue(keys, clause, f) !== undefined)) {
    return false;
  }
  const required = keys.required ?? [];
  return (index.sort ?? []).every(
    (f) => keysFixedValue(keys, clause, f) !== undefined || required.includes(f),
  );
}

// --- Part 1: Helper fields & save-side enforcement (`Declared.lean`, `SpecialFields.lean`) ---

/**
 * `Helper` (`Declared.lean`, `SpecialFields.lean`): declared special-purpose stored field
 * deterministically derived from `fields` via `token`.
 *
 * - `injective`: set to `true` ONLY when `token` is injective (`Helper.Injective`), enabling
 *   exact rewriting of `equals`, `not(equals ...)`, `oneOf`, and `not(oneOf ...)`
 *   (`Helper.holds_not_equals_iff_exact`, `Helper.holds_oneOf_iff_exact`). Defaults to `false`.
 * - `total`: set to `true` ONLY when `token([v]) !== undefined` for every `v`, enabling exact
 *   rewriting of `present` (`Helper.holds_present_iff_total`). Defaults to `false`.
 */
export interface Helper {
  readonly name: string;
  readonly fields: readonly string[];
  readonly token: (values: readonly AccessValue[]) => AccessValue | undefined;
  readonly injective?: boolean;
  readonly total?: boolean;
}

/** `Helper.valuesOf` (`Declared.lean`): ordered values of `fields` on `entity`, or `undefined` if any is absent. */
export function helperValuesOf(
  entity: Query,
  fields: readonly string[],
): AccessValue[] | undefined {
  const out: AccessValue[] = [];
  for (const field of fields) {
    const value = entity.get(markField(field));
    if (value === undefined) return undefined;
    out.push(value);
  }
  return out;
}

/** `Helper.valueOf` (`Declared.lean`): computed token of `helper` on `entity`. */
export function helperValueOf(helper: Helper, entity: Query): AccessValue | undefined {
  const values = helperValuesOf(entity, helper.fields);
  if (values === undefined) return undefined;
  return helper.token(values);
}

/** `Helper.Carries` (`Declared.lean`): whenever `valueOf` yields `v`, entity's `@name` equals `v`. */
export function helperCarries(helper: Helper, entity: Query): boolean {
  const expected = helperValueOf(helper, entity);
  if (expected === undefined) return true;
  const actual = entity.get(markField(helper.name));
  return actual !== undefined && valuesEqual(actual, expected);
}

/** `Helper.Exact` (`SpecialFields.lean`): entity's `@name` equals `helper.valueOf(entity)` (`some v` or `none`). */
export function helperExact(helper: Helper, entity: Query): boolean {
  const expected = helperValueOf(helper, entity);
  const actual = entity.get(markField(helper.name));
  if (expected === undefined || actual === undefined) {
    return expected === actual;
  }
  return valuesEqual(actual, expected);
}

/** `Helper.SelfIndependent` (`SpecialFields.lean`): output field is not among its own inputs. */
export function isHelperSelfIndependent(helper: Helper): boolean {
  return !helper.fields.includes(helper.name);
}

/**
 * `Helper.Independent` (`SpecialFields.lean`): helper output names are pairwise distinct and
 * no helper writes to any input field of any helper in the list (including itself).
 */
export function areHelpersIndependent(helpers: readonly Helper[]): boolean {
  const seen = new Set<string>();
  for (const h of helpers) {
    if (seen.has(h.name)) return false;
    seen.add(h.name);
  }
  for (const h1 of helpers) {
    for (const h2 of helpers) {
      if (h2.fields.includes(h1.name)) return false;
    }
  }
  return true;
}

/**
 * `Helper.DisjointFromSave` (`SpecialFields.lean`): no helper overwrites `id`, any ownership
 * field of `kinds`, or any policy/bound naming field of `entityKind`.
 */
export function areHelpersDisjointFromSave(
  kinds: Kinds,
  entityKind: EntityKind,
  helpers: readonly Helper[],
): boolean {
  const ownFields = new Set(ownershipFields(kinds));
  const namingFields = new Set(entityKind.names ?? []);
  return helpers.every(
    (h) => h.name !== "id" && !ownFields.has(h.name) && !namingFields.has(h.name),
  );
}

/**
 * `Helper.write` (`SpecialFields.lean`, `Helper.write_ignores_client`):
 * compute `helper.valueOf(entity)` and overwrite `@name` (or clear it when `undefined`),
 * unconditionally erasing any client-supplied value in `@name`.
 */
export function writeHelper(helper: Helper, entity: Query): Query {
  const value = helperValueOf(helper, entity);
  const key = markField(helper.name);
  return value !== undefined ? setKey(entity, key, value) : clearKey(entity, key);
}

/** `Helper.writeAll` (`SpecialFields.lean`, `Helper.exact_writeAll`): apply `writeHelper` in order. */
export function writeAllHelpers(helpers: readonly Helper[], entity: Query): Query {
  let acc = entity;
  for (const h of helpers) {
    acc = writeHelper(h, acc);
  }
  return acc;
}

/** `Directory.toStoreWithHelpers` (`SpecialFields.lean`): `toStore` followed by `writeAllHelpers`. */
export function toStoreWithHelpers(
  dir: Directory,
  kinds: Kinds,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  helpers: readonly Helper[],
  save: Save,
): Query {
  return writeAllHelpers(helpers, toStore(dir, kinds, user, context, entityKind, save));
}

/** System-origin counterpart of `toStoreWithHelpers`. */
export function systemToStoreWithHelpers(
  dir: Directory,
  kinds: Kinds,
  context: Scope,
  entityKind: EntityKind,
  helpers: readonly Helper[],
  save: Save,
): Query {
  return writeAllHelpers(helpers, systemToStore(dir, kinds, context, entityKind, save));
}

/** Origin-dispatched save completion with deterministic helper stamping. */
export function storedFromWithHelpers(
  dir: Directory,
  kinds: Kinds,
  context: Scope,
  entityKind: EntityKind,
  helpers: readonly Helper[],
  save: Save,
  origin: Origin,
): Query {
  if (origin.kind === "outside") return save.sent;
  return writeAllHelpers(
    helpers,
    storedFrom(dir, kinds, context, entityKind, save, origin),
  );
}

/**
 * `Directory.AllowsSaveWithHelpers` (`SpecialFields.lean`):
 * all 5 save invariants (`AllowsSaveWith`) on `toStoreWithHelpers` PLUS `keysCarries(keys, stored)`
 * (`Directory.AllowsSaveWithHelpers.carries_keys`,
 * `Directory.not_allowsSaveWithHelpers_of_not_carries_keys`).
 */
export function allowsSaveWithHelpers(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  policies: (id: AccessValue) => Scope | undefined,
  keys: StoreKeys,
  helpers: readonly Helper[],
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  save: Save,
): boolean {
  const stored = toStoreWithHelpers(
    dir,
    kinds,
    who.user,
    context,
    entityKind,
    helpers,
    save,
  );
  return (
    allowsSaveWith(dir, kinds, policies, entityKind, stored, save, (op) =>
      allowsOperationPlaced(
        dir,
        kinds,
        owned,
        limits,
        who,
        context,
        entityKind,
        message,
        acting,
        op,
      ),
    ) && keysCarries(keys, stored)
  );
}

/** System-origin counterpart of `allowsSaveWithHelpers`. */
export function allowsSystemSaveWithHelpers(
  dir: Directory,
  kinds: Kinds,
  limits: Limits,
  policies: (id: AccessValue) => Scope | undefined,
  keys: StoreKeys,
  helpers: readonly Helper[],
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  save: Save,
): boolean {
  const stored = systemToStoreWithHelpers(
    dir,
    kinds,
    context,
    entityKind,
    helpers,
    save,
  );
  return (
    allowsSaveWith(dir, kinds, policies, entityKind, stored, save, (op) =>
      allowsOperation(limits.system ?? NOTHING, message, acting, op),
    ) && keysCarries(keys, stored)
  );
}

/** Origin-dispatched save check enforcing helpers and `Keys.required`. */
export function allowsSaveFromWithHelpers(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  policies: (id: AccessValue) => Scope | undefined,
  keys: StoreKeys,
  helpers: readonly Helper[],
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  save: Save,
  origin: Origin,
): boolean {
  if (ORIGINS[origin.kind].alwaysRefused) return false;
  if (origin.kind === "system") {
    return allowsSystemSaveWithHelpers(
      dir,
      kinds,
      limits,
      policies,
      keys,
      helpers,
      context,
      entityKind,
      message,
      acting,
      save,
    );
  }
  if (origin.kind === "identified") {
    return allowsSaveWithHelpers(
      dir,
      kinds,
      owned,
      limits,
      policies,
      keys,
      helpers,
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

// --- Helper clause enrichment (`Declared.lean`: `Helper.add`, `Helper.addAll`) ---

/** `Helper.fixedFor` (`Declared.lean`): first value `clause` fixes for `field`. */
export function helperFixedFor(
  clause: Condition,
  field: string,
): AccessValue | undefined {
  for (const [f, v] of conditionFixed(clause)) {
    if (f === field) return v;
  }
  return undefined;
}

/** `Helper.asked` (`Declared.lean`): ordered values `clause` fixes for `fields`, or `undefined`. */
export function helperAsked(
  clause: Condition,
  fields: readonly string[],
): AccessValue[] | undefined {
  const out: AccessValue[] = [];
  for (const field of fields) {
    const value = helperFixedFor(clause, field);
    if (value === undefined) return undefined;
    out.push(value);
  }
  return out;
}

/** `Helper.tokenFor` (`Declared.lean`): helper token asked for by `clause`, if all input fields are fixed. */
export function helperTokenFor(
  helper: Helper,
  clause: Condition,
): AccessValue | undefined {
  const asked = helperAsked(clause, helper.fields);
  if (asked === undefined) return undefined;
  return helper.token(asked);
}

/**
 * `Helper.add` (`Declared.lean`, `Helper.holds_add_iff`, `Helper.canServe_add`):
 * conjoin `equals(helper.name, token)` onto `clause` whenever `tokenFor` yields `token`.
 */
export function helperAdd(helper: Helper, clause: Condition): Condition {
  const tok = helperTokenFor(helper, clause);
  return tok !== undefined ? condAnd(clause, condEquals(helper.name, tok)) : clause;
}

/** `Helper.addAll` (`Declared.lean`, `Helper.holds_addAll_iff`, `Helper.list_addAll_eq_some`). */
export function helperAddAll(
  helpers: readonly Helper[],
  clause: Condition,
): Condition {
  let acc = clause;
  for (const h of helpers) {
    acc = helperAdd(h, acc);
  }
  return acc;
}

// --- Part 2a: Exact/injective/total single-field helper rewriting (`SpecialFields.lean`) ---

/**
 * Rewrite a `Condition` using a single-field `Exact` helper:
 * - `equals(field, v)` → `equals(helper.name, tok)` when `helper.injective === true`
 *   (`Helper.holds_equals_iff_exact`, `Helper.holds_not_equals_iff_exact` under `not`).
 * - `oneOf(field, vals)` → `oneOf(helper.name, toks)` when `helper.injective === true`
 *   and every `v ∈ vals` maps to a token (`Helper.holds_oneOf_iff_exact`,
 *   `Helper.holds_not_oneOf_iff_exact` under `not`).
 * - `present(field)` → `present(helper.name)` when `helper.total === true`
 *   (`Helper.holds_present_iff_total`).
 *
 * Non-injective (colliding) helpers NEVER rewrite `equals`/`not`/`oneOf`, and non-total
 * helpers NEVER rewrite `present`.
 */
export function rewriteWithExactHelper(
  helper: Helper,
  cond: Condition,
): Condition {
  if (helper.fields.length !== 1) return cond;
  const sourceField = helper.fields[0]!;
  const isInjective = helper.injective === true;
  const isTotal = helper.total === true;
  if (!isInjective && !isTotal) return cond;

  function go(c: Condition): Condition {
    switch (c.kind) {
      case "always":
      case "never":
        return c;
      case "equals": {
        if (isInjective && c.field === sourceField) {
          const tok = helper.token([c.value]);
          if (tok !== undefined) {
            return condEquals(helper.name, tok);
          }
        }
        return c;
      }
      case "present": {
        if (isTotal && c.field === sourceField) {
          return condPresent(helper.name);
        }
        return c;
      }
      case "oneOf": {
        if (isInjective && c.field === sourceField) {
          const toks: AccessValue[] = [];
          for (const v of c.values) {
            const tok = helper.token([v]);
            if (tok === undefined) return c;
            toks.push(tok);
          }
          return condOneOf(helper.name, toks);
        }
        return c;
      }
      case "and":
        return condAnd(go(c.first), go(c.second));
      case "or":
        return condOr(go(c.first), go(c.second));
      case "not":
        return condNot(go(c.inner));
    }
  }

  return go(cond);
}

/** Apply `rewriteWithExactHelper` across a list of exact helpers in order. */
export function rewriteWithAllExactHelpers(
  helpers: readonly Helper[],
  cond: Condition,
): Condition {
  let acc = cond;
  for (const h of helpers) {
    acc = rewriteWithExactHelper(h, acc);
  }
  return acc;
}

// --- Part 2b: Dedicated exclusion / boolean flag helpers (`SpecialFields.FlagHelper`) ---

/**
 * `FlagHelper` (`SpecialFields.lean`): dedicated stored flag column materializing an
 * arbitrary `Condition` (e.g. `not(equals("confidential", true))`) as an indexable
 * equality `equals(name, flagValue)` (`FlagHelper.holds_rewrite_iff`, `FlagHelper.canServe_rewrite`).
 */
export interface FlagHelper {
  readonly name: string;
  readonly flagValue: AccessValue;
  readonly predicate: Condition;
  /** Optional stored value written when `predicate` is false; clears key when omitted. */
  readonly absentValue?: AccessValue;
}

/**
 * Preconditions of `FlagHelper.carries_write`:
 * `flag.name` is not read by `flag.predicate`, and `absentValue !== flag.flagValue`.
 */
export function isFlagHelperValid(
  flag: FlagHelper,
  absentValue: AccessValue | undefined = flag.absentValue,
): boolean {
  if (conditionFields(flag.predicate).includes(flag.name)) {
    return false;
  }
  if (absentValue !== undefined && valuesEqual(absentValue, flag.flagValue)) {
    return false;
  }
  return true;
}

/** `FlagHelper.Carries` (`SpecialFields.lean`): `@name = flagValue ↔ predicate.Holds(entity)`. */
export function flagCarries(flag: FlagHelper, entity: Query): boolean {
  const actual = entity.get(markField(flag.name));
  const hasFlag = actual !== undefined && valuesEqual(actual, flag.flagValue);
  return hasFlag === holdsCondition(flag.predicate, entity);
}

/**
 * `FlagHelper.write` (`SpecialFields.lean`, `FlagHelper.carries_write`):
 * writes `flagValue` when `predicate` holds, else writes `absentValue` (or clears `@name`).
 */
export function writeFlagHelper(
  flag: FlagHelper,
  entity: Query,
  absentValue: AccessValue | undefined = flag.absentValue,
): Query {
  const key = markField(flag.name);
  if (holdsCondition(flag.predicate, entity)) {
    return setKey(entity, key, flag.flagValue);
  }
  return absentValue !== undefined ? setKey(entity, key, absentValue) : clearKey(entity, key);
}

/** Apply `writeFlagHelper` across a list of flag helpers in order. */
export function writeAllFlagHelpers(flags: readonly FlagHelper[], entity: Query): Query {
  let acc = entity;
  for (const f of flags) {
    acc = writeFlagHelper(f, acc);
  }
  return acc;
}

/**
 * `FlagHelper.rewrite` (`SpecialFields.lean`, `FlagHelper.holds_rewrite_iff`,
 * `FlagHelper.wellNamed_rewrite`, `FlagHelper.canServe_rewrite`):
 * replace exact structural occurrences of `flag.predicate` with `equals(flag.name, flag.flagValue)`.
 */
export function rewriteWithFlagHelper(flag: FlagHelper, cond: Condition): Condition {
  if (conditionsEqual(cond, flag.predicate)) {
    return condEquals(flag.name, flag.flagValue);
  }
  switch (cond.kind) {
    case "and":
      return condAnd(
        rewriteWithFlagHelper(flag, cond.first),
        rewriteWithFlagHelper(flag, cond.second),
      );
    case "or":
      return condOr(
        rewriteWithFlagHelper(flag, cond.first),
        rewriteWithFlagHelper(flag, cond.second),
      );
    case "not":
      return condNot(rewriteWithFlagHelper(flag, cond.inner));
    default:
      return cond;
  }
}

/** Apply `rewriteWithFlagHelper` across a list of flag helpers in order. */
export function rewriteWithAllFlagHelpers(
  flags: readonly FlagHelper[],
  cond: Condition,
): Condition {
  let acc = cond;
  for (const f of flags) {
    acc = rewriteWithFlagHelper(f, acc);
  }
  return acc;
}

// --- Part 3: Multi-valued access / ACL token fields (`SpecialFields.TokenStore`) ---

/** Multi-valued set of access tokens (`SpecialFields.TokenSet`). */
export type TokenSet = readonly AccessValue[];

/**
 * `TokenStore` (`SpecialFields.lean`): store with a multi-valued token index
 * (Postgres GIN `&&`, MongoDB multikey `$in`, inverted ACL index).
 */
export interface TokenStore {
  readonly entityTokens: (entity: Query) => TokenSet;
  readonly gives: (reqTokens: TokenSet, entity: Query) => boolean;
}

/** Check whether two token sets overlap (`∃ t ∈ a, t ∈ b`). */
export function tokenSetsOverlap(a: TokenSet, b: TokenSet): boolean {
  return a.some((t) => b.some((u) => valuesEqual(t, u)));
}

/** Construct an exact `TokenStore` (`TokenStore.Exact`) for a given `entityTokens` extractor. */
export function makeExactTokenStore(entityTokens: (entity: Query) => TokenSet): TokenStore {
  return {
    entityTokens,
    gives(reqTokens, entity) {
      return tokenSetsOverlap(reqTokens, entityTokens(entity));
    },
  };
}

/** `TokenStore.readTokens` (`SpecialFields.lean`, `TokenStore.filter_readTokens`). */
export function readTokens(
  tstore: TokenStore,
  entities: readonly Query[],
  reqTokens: TokenSet,
): Query[] {
  return entities.filter((e) => tstore.gives(reqTokens, e));
}

/** `valueTag` (`SpecialFields.lean`): canonical type-tagged string encoding of an `AccessValue`. */
export function valueTag(value: AccessValue): string {
  if (typeof value === "string") return `t:${value}`;
  if (typeof value === "number") return `n:${String(value)}`;
  return `b:${String(value)}`;
}

/** `pairScopeToken` (`SpecialFields.lean`): canonical token for a carried `(kind, id)` pair. */
export function pairScopeToken(kindName: string, id: AccessValue): string {
  return `${kindName}:${valueTag(id)}`;
}

/** `globalScopeToken` (`SpecialFields.lean`): `"*"` token carried by every entity for global grants. */
export const GLOBAL_SCOPE_TOKEN = "*";

/**
 * `entityScopeTokens` (`SpecialFields.lean`): `O(#ownership fields) + 1` scope tokens
 * stored on an entity (`GLOBAL_SCOPE_TOKEN` plus one `pairScopeToken(k, id)` per carried kind).
 */
export function entityScopeTokens(
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
): string[] {
  const out: string[] = [GLOBAL_SCOPE_TOKEN];
  for (const kind of kinds) {
    if (kind.sort.kind === "carried") {
      const id = carriedId(kinds, entityKind, entity, kind.name);
      if (id !== undefined) {
        out.push(pairScopeToken(kind.name, id));
      }
    }
  }
  return out;
}

/**
 * `scopeRepresentativeToken` (`SpecialFields.lean`, `mem_entityScopeTokens_representative`):
 * first `(k, id) ∈ scope` where `k` is a carried kind of `entityKind`, else `GLOBAL_SCOPE_TOKEN`.
 */
export function scopeRepresentativeToken(
  kinds: Kinds,
  entityKind: EntityKind,
  scope: Scope,
): string {
  for (const [kindName, id] of scope) {
    const k = findKind(kinds, kindName);
    if (k?.sort.kind === "carried" && fieldOf(kinds, entityKind, kindName) !== undefined) {
      return pairScopeToken(kindName, id);
    }
  }
  return GLOBAL_SCOPE_TOKEN;
}

/**
 * `Directory.requestScopeTokens` (`SpecialFields.lean`, `Directory.requestScopeTokens_covers`,
 * `Directory.visibleIn_readTokens_scopeTokens`):
 * emit the deduplicated representative scope tokens of every `(actor, scope)` in `reach(dir, user)`
 * whose normalized `policyDeclaredCondition` is not `NEVER` (pruning actors that cannot grant
 * this message, such as a global role for a different entity kind!).
 */
export function requestScopeTokens(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  entityKind: EntityKind,
  known: Known,
  declared: readonly Declaration[] = [],
): string[] {
  const seen = new Set<string>();
  const out: string[] = [];
  for (const [target, scope] of reach(dir, user)) {
    const cond = normalizeCondition(policyDeclaredCondition(owned(target), known, declared));
    if (cond.kind !== "never") {
      const tok = scopeRepresentativeToken(kinds, entityKind, scope);
      if (!seen.has(tok)) {
        seen.add(tok);
        out.push(tok);
      }
    }
  }
  return out;
}

/**
 * Bounded counterpart of `requestScopeTokens` (`Directory.visibleBounded_readTokens_scopeTokens`):
 * uses `guarded(dir, limits.guard, owned, who.user, known.message)` so guarded-out actors are
 * pruned before querying the token index.
 */
export function requestScopeTokensBounded(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  entityKind: EntityKind,
  known: Known,
  declared: readonly Declaration[] = [],
): string[] {
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, known.message);
  return requestScopeTokens(dir, kinds, guardedOwned, who.user, entityKind, known, declared);
}

// --- Part 4: Cross-record mirrored helper fields (`SpecialFields.Mirror`) ---

/**
 * `Mirror` (`SpecialFields.lean`): copies `@record.sourceField` from a related record
 * (e.g. `@project.archived`, `@org.plan`) onto a stored child field `field` so queries
 * on `@record.sourceField` can push down into the child entity's store query.
 */
export interface Mirror {
  readonly field: string;
  readonly record: string;
  readonly sourceField: string;
}

/** `Mirror.sourceKey` (`SpecialFields.lean`): `@record.sourceField`. */
export function mirrorSourceKey(mirror: Mirror): string {
  return markRecordField(mirror.record, mirror.sourceField);
}

/** `Mirror.WellNamed` (`SpecialFields.lean`): field, record, and sourceField are valid field names. */
export function isMirrorWellNamed(mirror: Mirror): boolean {
  return (
    isFieldName(mirror.field) &&
    isFieldName(mirror.record) &&
    isFieldName(mirror.sourceField)
  );
}

/** Check `Mirror.WellNamed` across a list of mirrors. */
export function areMirrorsWellNamed(mirrors: readonly Mirror[]): boolean {
  return mirrors.every(isMirrorWellNamed);
}

/**
 * `Mirror.Synced` (`SpecialFields.lean`): child stored field `@field` equals `@record.sourceField`
 * AND the source record mark `@record.` is present on `entity`.
 */
export function isMirrorSynced(mirror: Mirror, entity: Query): boolean {
  if (!entity.has(markRecord(mirror.record))) return false;
  const mirrored = entity.get(markField(mirror.field));
  const live = entity.get(mirrorSourceKey(mirror));
  if (mirrored === undefined || live === undefined) {
    return mirrored === live;
  }
  return valuesEqual(mirrored, live);
}

/**
 * Save-side write of a cross-record mirror field: reads `@record.sourceField` from `records`
 * (or from `entity` when `records` is omitted) and writes or clears `@field`, overwriting any
 * client-supplied value in `@field`.
 */
export function writeMirror(
  mirror: Mirror,
  entity: Query,
  records?: readonly NamedRecord[],
): Query {
  let sourceValue: AccessValue | undefined;
  if (records !== undefined) {
    const rec = records.find(([name]) => name === mirror.record);
    if (rec !== undefined) {
      const pair = rec[1].find(([k]) => k === mirror.sourceField);
      sourceValue = pair?.[1];
    }
  } else {
    sourceValue = entity.get(mirrorSourceKey(mirror));
  }
  const key = markField(mirror.field);
  return sourceValue !== undefined ? setKey(entity, key, sourceValue) : clearKey(entity, key);
}

/** Apply `writeMirror` across a list of mirrors in order. */
export function writeAllMirrors(
  mirrors: readonly Mirror[],
  entity: Query,
  records?: readonly NamedRecord[],
): Query {
  let acc = entity;
  for (const m of mirrors) {
    acc = writeMirror(m, acc, records);
  }
  return acc;
}

/**
 * `Known.mirroredFactOf` (`SpecialFields.lean`): promotes any `.unread` key matching
 * `m.sourceKey` for some `m ∈ mirrors` to `{ kind: "field", field: m.field }`.
 */
export function mirroredFactOf(
  known: Known,
  mirrors: readonly Mirror[],
  key: string,
): KnownFact {
  const base = factOf(known, key);
  if (base.kind !== "unread") return base;
  const found = mirrors.find((m) => mirrorSourceKey(m) === key);
  return found !== undefined ? { kind: "field", name: found.field } : base;
}

/** `Known.mirroredTests` (`SpecialFields.lean`): field tests of a pattern using `mirroredFactOf`. */
export function mirroredTests(
  known: Known,
  mirrors: readonly Mirror[],
  pattern: Pattern,
): Condition[] {
  const out: Condition[] = [];
  for (const [k, v] of pattern) {
    const f = mirroredFactOf(known, mirrors, k);
    if (f.kind === "field") {
      out.push(condOfPair(f.name, v));
    }
  }
  return out;
}

/** `Known.mirroredCoversWith` (`SpecialFields.lean`): grant coverage with declarations + mirrors. */
export function mirroredCoversWith(
  known: Known,
  declared: readonly Declaration[],
  mirrors: readonly Mirror[],
  pattern: Pattern,
): boolean {
  return pattern.every(([k, v]) => {
    if (mirroredFactOf(known, mirrors, k).kind !== "unread") return true;
    return declared.some(
      (d) => d.exactly === true && markDerived(d.name) === k && valuesEqual(d.value, v),
    );
  });
}

/** `Known.mirroredCovers` (`SpecialFields.lean`): exclusion coverage with mirrors. */
export function mirroredCovers(
  known: Known,
  mirrors: readonly Mirror[],
  pattern: Pattern,
): boolean {
  return pattern.every(([k]) => mirroredFactOf(known, mirrors, k).kind !== "unread");
}

/** `Known.mirroredGranted` (`SpecialFields.lean`): compile a granted pattern using declarations + mirrors. */
export function compileMirroredGranted(
  known: Known,
  declared: readonly Declaration[],
  mirrors: readonly Mirror[],
  sure: boolean,
  pattern: Pattern,
): Condition {
  if (patternLeft(known, pattern) && (!sure || mirroredCoversWith(known, declared, mirrors, pattern))) {
    return condAll([...mirroredTests(known, mirrors, pattern), ...declaredTests(declared, pattern)]);
  }
  return NEVER;
}

/** `Known.mirroredExcluded` (`SpecialFields.lean`): compile an excluded pattern using mirrors. */
export function compileMirroredExcluded(
  known: Known,
  mirrors: readonly Mirror[],
  sure: boolean,
  pattern: Pattern,
): Condition {
  if (patternBites(known, pattern) && (sure || mirroredCovers(known, mirrors, pattern))) {
    return condNot(condAll(mirroredTests(known, mirrors, pattern)));
  }
  return ALWAYS;
}

/**
 * `Policy.mirroredCondition` (`SpecialFields.lean`, `Policy.holds_mirroredCondition_of_allowsEntity`,
 * `Policy.wellNamed_mirroredCondition`): sound store condition using declarations and mirrors.
 */
export function policyMirroredCondition(
  policy: Policy,
  known: Known,
  declared: readonly Declaration[],
  mirrors: readonly Mirror[],
  normalize = true,
): Condition {
  const raw = policyConditionOf(
    policy,
    (p) => compileMirroredGranted(known, declared, mirrors, false, p),
    (p) => compileMirroredExcluded(known, mirrors, false, p),
  );
  return normalize ? normalizeCondition(raw) : simplifyCondition(raw);
}

/**
 * `Policy.mirroredSufficient` (`SpecialFields.lean`, `Policy.allowsEntity_of_holds_mirroredSufficient`):
 * sufficient store condition using declarations and mirrors.
 */
export function policyMirroredSufficient(
  policy: Policy,
  known: Known,
  declared: readonly Declaration[],
  mirrors: readonly Mirror[],
  normalize = true,
): Condition {
  const raw = policyConditionOf(
    policy,
    (p) => compileMirroredGranted(known, declared, mirrors, true, p),
    (p) => compileMirroredExcluded(known, mirrors, true, p),
  );
  return normalize ? normalizeCondition(raw) : simplifyCondition(raw);
}

/**
 * `Policy.MirroredCovered` (`SpecialFields.lean`, `Policy.allowsEntity_iff_holds_mirroredCondition`):
 * every left granted pattern is covered by `mirroredCoversWith` and every biting excluded pattern
 * is covered by `mirroredCovers`.
 */
export function isPolicyMirroredCovered(
  policy: Policy,
  known: Known,
  declared: readonly Declaration[],
  mirrors: readonly Mirror[],
): boolean {
  switch (policy.kind) {
    case "grant":
      return policy.permission.every(
        (p) => !patternLeft(known, p) || mirroredCoversWith(known, declared, mirrors, p),
      );
    case "union":
      return (
        isPolicyMirroredCovered(policy.first, known, declared, mirrors) &&
        isPolicyMirroredCovered(policy.second, known, declared, mirrors)
      );
    case "excluding":
      return (
        isPolicyMirroredCovered(policy.base, known, declared, mirrors) &&
        policy.excluded.every(
          (p) => !patternBites(known, p) || mirroredCovers(known, mirrors, p),
        )
      );
  }
}

/**
 * `Directory.mirroredConditionBounded` (`SpecialFields.lean`,
 * `Directory.holds_mirroredConditionBounded_of_allowsEntityBounded`,
 * `Directory.visibleBounded_read_mirroredConditionBounded`):
 * normalized bounded store condition combining `withinCondition`, guarded pinned reach policy's
 * `mirroredCondition`, and every request bound's `mirroredCondition`.
 */
export function mirroredConditionBounded(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  known: Known,
  declared: readonly Declaration[] = [],
  mirrors: readonly Mirror[] = [],
  normalize = true,
): Condition {
  const within = withinCondition(kinds, withinContext(dir, context), entityKind);
  const fixed = conditionFixed(within);
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, known.message);
  const pinned = directoryPinnedEntity(dir, kinds, guardedOwned, who.user, entityKind);
  const reachCond = policyMirroredCondition(pinned, known, declared, mirrors, normalize);
  const boundConds = requestBounds(dir, kinds, limits, who, context, entityKind).map((b) =>
    givenCondition(fixed, policyMirroredCondition(b, known, declared, mirrors, normalize)),
  );
  const combined = condAnd(within, condAnd(givenCondition(fixed, reachCond), condAll(boundConds)));
  return normalize ? normalizeCondition(combined) : simplifyCondition(combined);
}

/**
 * Exactness detector (`Directory.allowsEntityBounded_iff_holds_mirroredConditionBounded`):
 * true when `contextFixesPlaces` holds and both the guarded pinned reach policy and every
 * request bound satisfy `Policy.MirroredCovered`.
 */
export function isMirroredConditionBoundedExact(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  limits: Limits,
  who: Identification,
  context: Scope,
  entityKind: EntityKind,
  known: Known,
  declared: readonly Declaration[] = [],
  mirrors: readonly Mirror[] = [],
): boolean {
  const within = withinContext(dir, context);
  if (!contextFixesPlaces(kinds, within, entityKind)) {
    return false;
  }
  const guardedOwned = guarded(dir, limits.guard, owned, who.user, known.message);
  const pinned = directoryPinnedEntity(dir, kinds, guardedOwned, who.user, entityKind);
  if (!isPolicyMirroredCovered(pinned, known, declared, mirrors)) {
    return false;
  }
  return requestBounds(dir, kinds, limits, who, context, entityKind).every((b) =>
    isPolicyMirroredCovered(b, known, declared, mirrors),
  );
}

// --- Part 5: Plugin configuration & validation (`EntitySpecialFieldsConfig`) ---

/**
 * Per-entity-kind special-purpose field configuration wired into `SenecaAccess`
 * under `switches.specialFields` (`OPTIMISATION_MANIFEST.specialPurposeFields`).
 */
export interface EntitySpecialFieldsConfig {
  /** Declared store indexes and `required` attributes (`Keys.required` enforced on save). */
  readonly keys?: StoreKeys;
  /** Declared deterministic helper fields (`Helper.writeAll`, `Helper.addAll`, exact rewriting). */
  readonly helpers?: readonly Helper[];
  /** Declared exclusion/boolean flag helper fields (`FlagHelper.write`, `FlagHelper.rewrite`). */
  readonly flags?: readonly FlagHelper[];
  /** Declared cross-record mirror fields (`Mirror`). */
  readonly mirrors?: readonly Mirror[];
  /** Optional multi-valued scope token field name (e.g. `"_sa_scope_tokens"`). */
  readonly tokenField?: string;
  /**
   * Read-side backfill/invariant oracle (`Helper.Exact` / `Helper.Carries`):
   * ONLY helpers for which this returns `true` are used for read-side condition
   * rewriting (`rewriteWithExactHelper`) and enrichment (`helperAddAll`).
   * Defaults safely to `() => false` so legacy/unbackfilled rows are never dropped.
   */
  readonly isHelperBackfilled?: (helper: Helper) => boolean;
  /**
   * Read-side backfill/invariant oracle (`FlagHelper.Carries`):
   * ONLY flag helpers for which this returns `true` are used for read-side
   * `rewriteWithFlagHelper`. Defaults safely to `() => false`.
   */
  readonly isFlagBackfilled?: (flag: FlagHelper) => boolean;
  /**
   * Read-side backfill/invariant oracle for `tokenField` (`entityScopeTokens`):
   * ONLY when this returns `true` are `tokenFieldName` and `requestScopeTokens`
   * exposed for store-side token-index pushdown. Defaults safely to `() => false`.
   */
  readonly isTokenFieldBackfilled?: () => boolean;
  /**
   * Read-side backfill/invariant oracle for `keys.required` (`Keys.Carries`):
   * ONLY when this returns `true` may keyed index planning select an index whose
   * sort key contains an unfixed attribute relying on `keys.required`. Indexes
   * without unfixed sort attributes work without backfill. Defaults safely to `() => false`.
   */
  readonly isKeysRequiredBackfilled?: () => boolean;
  /**
   * Read-side freshness oracle (`Mirror.Synced`): ONLY mirrors for which this returns `true`
   * are pushed into `mirroredConditionBounded`. Defaults safely to `() => false` so unverified
   * or potentially stale mirrors never drop plain-allowed entities on reads.
   */
  readonly isMirrorSynced?: (mirror: Mirror) => boolean;
}

export type SpecialFieldsValidationResult =
  | { readonly ok: true }
  | { readonly ok: false; readonly reason: string };

function validateSpecialFieldsCore(
  config: EntitySpecialFieldsConfig,
  reservedPrefix: string,
  forbiddenNames: ReadonlySet<string>,
): SpecialFieldsValidationResult {
  const helpers = config.helpers ?? [];
  const flags = config.flags ?? [];
  const mirrors = config.mirrors ?? [];

  const outputs = new Set<string>();
  const registerOutput = (name: string, label: string): string | undefined => {
    if (!isFieldName(name)) {
      return `${label} "${name}" is not a valid field name`;
    }
    if (!name.startsWith(reservedPrefix)) {
      return `${label} "${name}" must start with reservedPrefix "${reservedPrefix}"`;
    }
    if (name === "id" || forbiddenNames.has(name)) {
      return `${label} "${name}" overlaps a save-structural field`;
    }
    if (outputs.has(name)) {
      return `Duplicate special field output name "${name}"`;
    }
    outputs.add(name);
    return undefined;
  };

  for (const h of helpers) {
    const err = registerOutput(h.name, "Helper");
    if (err !== undefined) return { ok: false, reason: err };
    for (const f of h.fields) {
      if (!isFieldName(f)) {
        return { ok: false, reason: `Helper "${h.name}" references invalid input field "${f}"` };
      }
    }
  }
  if (!areHelpersIndependent(helpers)) {
    return { ok: false, reason: "Helpers violate Helper.Independent" };
  }

  for (const f of flags) {
    const err = registerOutput(f.name, "FlagHelper");
    if (err !== undefined) return { ok: false, reason: err };
    if (!isConditionWellNamed(f.predicate)) {
      return { ok: false, reason: `FlagHelper "${f.name}" predicate is not well-named` };
    }
    if (!isFlagHelperValid(f)) {
      return { ok: false, reason: `FlagHelper "${f.name}" violates FlagHelper.carries_write preconditions` };
    }
  }

  for (const m of mirrors) {
    const err = registerOutput(m.field, "Mirror");
    if (err !== undefined) return { ok: false, reason: err };
    if (!isMirrorWellNamed(m)) {
      return { ok: false, reason: `Mirror "${m.field}" violates Mirror.WellNamed` };
    }
  }

  if (config.tokenField !== undefined) {
    const err = registerOutput(config.tokenField, "Token field");
    if (err !== undefined) return { ok: false, reason: err };
  }

  // Ensure no helper or flag reads from any special-field output so stamping order is invariant.
  for (const h of helpers) {
    for (const input of h.fields) {
      if (outputs.has(input)) {
        return {
          ok: false,
          reason: `Helper "${h.name}" cannot read from special field output "${input}"`,
        };
      }
    }
  }
  for (const f of flags) {
    for (const input of conditionFields(f.predicate)) {
      if (outputs.has(input)) {
        return {
          ok: false,
          reason: `FlagHelper "${f.name}" cannot read from special field output "${input}"`,
        };
      }
    }
  }

  if (config.keys?.required !== undefined) {
    for (const reqField of config.keys.required) {
      if (!isFieldName(reqField)) {
        return { ok: false, reason: `Keys.required contains invalid field name "${reqField}"` };
      }
    }
  }

  return { ok: true };
}

/**
 * Validate a domain-mode `EntitySpecialFieldsConfig` against `reservedPrefix`,
 * `Helper.Independent`, `Helper.DisjointFromSave`, `FlagHelper.carries_write`,
 * and `Mirror.WellNamed`.
 */
export function validateSpecialFieldsConfig(
  kinds: Kinds,
  entityKind: EntityKind,
  config: EntitySpecialFieldsConfig,
  reservedPrefix: string,
): SpecialFieldsValidationResult {
  const forbidden = new Set<string>([
    "id",
    ...ownershipFields(kinds),
    ...(entityKind.names ?? []),
  ]);
  return validateSpecialFieldsCore(config, reservedPrefix, forbidden);
}

/** Validate a direct-mode `EntitySpecialFieldsConfig` (where no domain `kinds` exist). */
export function validateDirectSpecialFieldsConfig(
  config: EntitySpecialFieldsConfig,
  reservedPrefix: string,
): SpecialFieldsValidationResult {
  if (config.tokenField !== undefined) {
    return { ok: false, reason: "tokenField requires domain mode (kinds + entityKind)" };
  }
  return validateSpecialFieldsCore(config, reservedPrefix, new Set<string>(["id"]));
}

/** Return only those helpers explicitly verified as backfilled (`Helper.Exact`/`Helper.Carries`). */
export function selectBackfilledHelpers(config?: EntitySpecialFieldsConfig): Helper[] {
  if (config?.helpers === undefined || config.isHelperBackfilled === undefined) {
    return [];
  }
  return config.helpers.filter((h) => config.isHelperBackfilled!(h) === true);
}

/** Return only those flag helpers explicitly verified as backfilled (`FlagHelper.Carries`). */
export function selectBackfilledFlags(config?: EntitySpecialFieldsConfig): FlagHelper[] {
  if (config?.flags === undefined || config.isFlagBackfilled === undefined) {
    return [];
  }
  return config.flags.filter((f) => config.isFlagBackfilled!(f) === true);
}

/** Return true iff `tokenField` is configured and explicitly verified as backfilled (`entityScopeTokens`). */
export function isTokenFieldBackfilledReady(config?: EntitySpecialFieldsConfig): boolean {
  return config?.tokenField !== undefined && config.isTokenFieldBackfilled?.() === true;
}

/** Return only those mirrors explicitly verified as synced (`Mirror.Synced`) for read pushdown. */
export function selectSyncedMirrors(config?: EntitySpecialFieldsConfig): Mirror[] {
  if (config?.mirrors === undefined || config.isMirrorSynced === undefined) {
    return [];
  }
  return config.mirrors.filter((m) => config.isMirrorSynced!(m) === true);
}

/** Deterministically stamp helpers, flags, and mirrors onto a stored entity `Query`. */
export function stampSpecialFieldsQuery(
  entity: Query,
  config: EntitySpecialFieldsConfig,
  records?: readonly NamedRecord[],
): Query {
  let acc = entity;
  if (config.helpers !== undefined && config.helpers.length > 0) {
    acc = writeAllHelpers(config.helpers, acc);
  }
  if (config.flags !== undefined && config.flags.length > 0) {
    acc = writeAllFlagHelpers(config.flags, acc);
  }
  if (config.mirrors !== undefined && config.mirrors.length > 0) {
    acc = writeAllMirrors(config.mirrors, acc, records ?? []);
  }
  return acc;
}

/**
 * Return `true` when any configured special field's stamped value depends on `@id`:
 * - a `Helper` listing `"id"` in `fields`,
 * - a `FlagHelper` whose `predicate` reads `"id"`, or
 * - `tokenField` on a carried actor record (`entityKind.recordOf` has `carried` sort,
 *   whose `carriedId` reads `@id`).
 *
 * Used by `accessSave` to refuse creates that omit `id` (where a backing store would
 * generate `id` *after* stamping and violate `Helper.Exact` / `FlagHelper.Carries` /
 * `entityScopeTokens`).
 */
export function specialFieldsDependOnId(
  config: EntitySpecialFieldsConfig,
  kinds?: Kinds,
  entityKind?: EntityKind,
): boolean {
  if ((config.helpers ?? []).some((h) => h.fields.includes("id"))) {
    return true;
  }
  if ((config.flags ?? []).some((f) => conditionFields(f.predicate).includes("id"))) {
    return true;
  }
  if (
    config.tokenField !== undefined &&
    kinds !== undefined &&
    entityKind?.recordOf !== undefined
  ) {
    const recKind = findKind(kinds, entityKind.recordOf);
    if (recKind?.sort.kind === "carried") {
      return true;
    }
  }
  return false;
}
