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

import type { Identification, Limits, Origin } from "./bounds.ts";
import {
  condAnd,
  condEquals,
  condNot,
  condOneOf,
  condOr,
  condPresent,
  conditionFixed,
  type Condition,
} from "./condition.ts";
import type { EntityKind } from "./context.ts";
import { allowsOperation } from "./entity.ts";
import { ORIGINS } from "./gen/vocab.ts";
import { markField } from "./key.ts";
import type { Policy } from "./policy.ts";
import { NOTHING, type Actor, type Directory, type Kinds, type Scope } from "./reach.ts";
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
import { valuesEqual, type AccessValue, type Query } from "./value.ts";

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
