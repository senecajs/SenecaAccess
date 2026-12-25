// Keyed index planning (`KeyedRead`, `Keys.plan`, `Keys.list`, `Keys.listWithQuery`)
// and raw-item store lifting (`RawStore`) mirroring spec/SenecaAccess/Keyed.lean,
// spec/SenecaAccess/Pushdown.lean (`Keys.listWithQuery`), and
// spec/SenecaAccess/PagedPlan.lean (`RawStore`).
//
// Theorem citations (OPTIMISATION_MANIFEST.kwayPagedPlan, queryBoundsPushdown):
//   - Condition.holds_fixed, Keys.canServe_iff, Keys.Serves.keyed, Keys.gives_of_serves
//   - Keys.plan_serves, Keys.plan_served, Keys.keyed_of_plan, Keys.plan_isSome_iff, Keys.plan_eq_none_iff
//   - Keys.filter_readPlan, Keys.list_eq_some, Keys.list_parts_eq_some, Keys.list_eq_none_iff
//   - Keys.listWithQuery_eq_some, Directory.listBounded_withQuery_eq_some
//   - RawStore.filter_read, RawStore.map_read_eq_filter_of_exact,
//     RawStore.length_read_eq_count, RawStore.map_take_read_eq_limited,
//     RawStore.visibleBounded_read_conditionBounded

import {
  conditionParts,
  holdsCondition,
  storeSent,
  weakenCondition,
  type Condition,
  type ConditionAbilities,
  type ConditionStore as Store,
} from "./condition.ts";
import { markField } from "./key.ts";
import { conditionWithQuery } from "./pushdown.ts";
import {
  helperAddAll,
  keysCanServe,
  keysFixedValue,
  keysHolds,
  type Helper,
  type StoreIndex,
  type StoreKeys,
} from "./special-fields.ts";
import { valuesEqual, type KeyValuePair, type Query } from "./value.ts";

export {
  indexAttributes,
  keysCanKey,
  keysCanServe,
  keysCarries,
  keysFixedValue,
  keysHolds,
  type StoreIndex,
  type StoreKeys,
} from "./special-fields.ts";

/**
 * `KeyedRead` (`Keyed.lean`): a single keyed index lookup — an index, its key
 * equalities (`partition` + fixed left-prefix of `sort`), and the full filter condition.
 */
export interface KeyedRead {
  readonly index: StoreIndex;
  readonly key: readonly KeyValuePair[];
  readonly filter: Condition;
}

/**
 * `KeyedRead.Keyed` (`Keyed.lean`, `Keys.keyed_of_plan`):
 * `index` has a non-empty partition key and `key` gives every partition attribute.
 */
export function isKeyedRead(read: KeyedRead): boolean {
  if (read.index.partition.length === 0) return false;
  return read.index.partition.every((field) =>
    read.key.some(([kf]) => kf === field),
  );
}

/**
 * `KeyedRead.gives` (`Keyed.lean`, `Keys.gives_of_serves`):
 * whether a store executing `read` returns `entity` — the index holds `entity`,
 * every key equality matches `entity`, and `store.test` accepts `storeSent(store, read.filter)`.
 */
export function keyedReadGives(
  keys: StoreKeys,
  store: Store,
  read: KeyedRead,
  entity: Query,
): boolean {
  if (!keysHolds(keys, read.index, entity)) return false;
  for (const [field, expected] of read.key) {
    const actual = entity.get(markField(field));
    if (actual === undefined || !valuesEqual(actual, expected)) {
      return false;
    }
  }
  return store.test(storeSent(store, read.filter), entity);
}

/**
 * `Keys.sortKey` (`Keyed.lean`): left-prefix of `sortFields` fixed with keyable values
 * by `clause`. Stops immediately at the first unfixed sort attribute!
 */
export function keysSortKey(
  keys: StoreKeys,
  clause: Condition,
  sortFields: readonly string[],
): KeyValuePair[] {
  const out: KeyValuePair[] = [];
  for (const field of sortFields) {
    const val = keysFixedValue(keys, clause, field);
    if (val === undefined) break;
    out.push([field, val]);
  }
  return out;
}

/**
 * `Keys.keyOf` (`Keyed.lean`): key condition for `clause` on `index` — every fixed
 * partition attribute followed by `keysSortKey(keys, clause, index.sort ?? [])`.
 */
export function keysKeyOf(
  keys: StoreKeys,
  index: StoreIndex,
  clause: Condition,
): KeyValuePair[] {
  const out: KeyValuePair[] = [];
  for (const field of index.partition) {
    const val = keysFixedValue(keys, clause, field);
    if (val !== undefined) {
      out.push([field, val]);
    }
  }
  out.push(...keysSortKey(keys, clause, index.sort ?? []));
  return out;
}

/** `Keys.readOn` (`Keyed.lean`): construct a `KeyedRead` for `clause` on `index`. */
export function keysReadOn(
  keys: StoreKeys,
  index: StoreIndex,
  clause: Condition,
): KeyedRead {
  return {
    index,
    key: keysKeyOf(keys, index, clause),
    filter: clause,
  };
}

/**
 * Check whether `keysCanServe(keys, index, clause)` relies on an unfixed sort
 * attribute being present in `keys.required` (so `Keys.Carries` must hold on all
 * stored entities). When `false`, `keysHolds` follows directly from `clause.Holds`.
 */
export function indexServeNeedsRequired(
  keys: StoreKeys,
  index: StoreIndex,
  clause: Condition,
): boolean {
  return (index.sort ?? []).some(
    (field) => keysFixedValue(keys, clause, field) === undefined,
  );
}

/**
 * `Keys.readOf` (`Keyed.lean`): first declared index in `keys.indexes` that can serve
 * `clause`, or `undefined` if none can. When `allowRequiredSort = false`, indexes that
 * rely on unfixed `keys.required` sort attributes are skipped so unbackfilled legacy
 * rows cannot be dropped.
 */
export function keysReadOf(
  keys: StoreKeys,
  clause: Condition,
  allowRequiredSort = true,
): KeyedRead | undefined {
  for (const index of keys.indexes) {
    if (!keysCanServe(keys, index, clause)) continue;
    if (!allowRequiredSort && indexServeNeedsRequired(keys, index, clause)) continue;
    return keysReadOn(keys, index, clause);
  }
  return undefined;
}

/**
 * `Keys.plan` (`Keyed.lean`, `Keys.plan_isSome_iff`, `Keys.plan_eq_none_iff`):
 * plan one `KeyedRead` per clause, returning `undefined` (refused) if any clause
 * has no serving index. Note: `clauses = []` returns `[]` (zero reads).
 */
export function keysPlan(
  keys: StoreKeys,
  clauses: readonly Condition[],
  allowRequiredSort = true,
): KeyedRead[] | undefined {
  const reads: KeyedRead[] = [];
  for (const clause of clauses) {
    const read = keysReadOf(keys, clause, allowRequiredSort);
    if (read === undefined) return undefined;
    reads.push(read);
  }
  return reads;
}

/**
 * `Store.readPlan` (`Keyed.lean`, `Keys.filter_readPlan`):
 * every entity returned by at least one read in `reads`, in store order, each once.
 */
export function storeReadPlan(
  store: Store,
  keys: StoreKeys,
  entities: readonly Query[],
  reads: readonly KeyedRead[],
): Query[] {
  return entities.filter((e) =>
    reads.some((r) => keyedReadGives(keys, store, r, e)),
  );
}

/**
 * `Keys.list` (`Keyed.lean`, `Keys.list_eq_some`, `Keys.list_eq_none_iff`):
 * plan `clauses` and run `storeReadPlan` + `check`, or return `undefined` if refused.
 */
export function keysList(
  keys: StoreKeys,
  store: Store,
  entities: readonly Query[],
  clauses: readonly Condition[],
  check: (entity: Query) => boolean,
): Query[] | undefined {
  const reads = keysPlan(keys, clauses);
  if (reads === undefined) return undefined;
  return storeReadPlan(store, keys, entities, reads).filter(check);
}

/** `Keys.list` on `conditionParts(cond)` (`Keys.list_parts_eq_some`). */
export function keysListParts(
  keys: StoreKeys,
  store: Store,
  entities: readonly Query[],
  cond: Condition,
  check: (entity: Query) => boolean,
): Query[] | undefined {
  return keysList(keys, store, entities, conditionParts(cond), check);
}

/**
 * `Keys.listWithQuery` (`Pushdown.lean`, `Keys.listWithQuery_eq_some`,
 * `Directory.listBounded_withQuery_eq_some`):
 * conjoin `appQuery` with `accessCond`, enrich each disjunctive clause with `helpers`,
 * plan keyed reads, and post-check `holdsCondition(appQuery, e) && check(e)`.
 */
export function keysListWithQuery(
  keys: StoreKeys,
  store: Store,
  entities: readonly Query[],
  appQuery: Condition,
  accessCond: Condition,
  helpers: readonly Helper[],
  check: (entity: Query) => boolean,
): Query[] | undefined {
  const combined = conditionWithQuery(appQuery, accessCond, true);
  const clauses = conditionParts(combined).map((p) => helperAddAll(helpers, p));
  return keysList(
    keys,
    store,
    entities,
    clauses,
    (e) => holdsCondition(appQuery, e) && check(e),
  );
}

// --- Raw-item store lifting (`PagedPlan.lean`: `RawStore`) ---

/**
 * `RawStore` (`PagedPlan.lean`, `RawStore.visibleBounded_read_conditionBounded`):
 * a store holding raw database items (`Item`, e.g. DynamoDB attribute maps or SQL rows)
 * that filters raw items BEFORE materializing `Query` via `reading` (avoiding
 * unnecessary deserialization of rejected rows).
 */
export interface RawStore<Item> {
  readonly reading: (item: Item) => Query;
  readonly abilities: ConditionAbilities;
  readonly test: (cond: Condition, item: Item) => boolean;
}

/** `RawStore.sent` (`PagedPlan.lean`): weaken `cond` to `rstore.abilities`. */
export function rawStoreSent<Item>(rstore: RawStore<Item>, cond: Condition): Condition {
  return weakenCondition(rstore.abilities, cond);
}

/** `RawStore.read` (`PagedPlan.lean`): filter raw items without calling `reading` on dropped items. */
export function rawStoreRead<Item>(
  rstore: RawStore<Item>,
  items: readonly Item[],
  cond: Condition,
): Item[] {
  const sent = rawStoreSent(rstore, cond);
  return items.filter((item) => rstore.test(sent, item));
}

/** `RawStore.filter_read` (`PagedPlan.lean`): read raw items, materialize `reading`, then run `check`. */
export function rawStoreFilterRead<Item>(
  rstore: RawStore<Item>,
  items: readonly Item[],
  cond: Condition,
  check: (entity: Query) => boolean,
): Query[] {
  return rawStoreRead(rstore, items, cond).map(rstore.reading).filter(check);
}

/** `RawStore.length_read_eq_count` (`PagedPlan.lean`): exact count directly on raw items. */
export function rawStoreCountExact<Item>(
  rstore: RawStore<Item>,
  items: readonly Item[],
  cond: Condition,
): number {
  return rawStoreRead(rstore, items, cond).length;
}

/** `RawStore.map_take_read_eq_limited` (`PagedPlan.lean`): exact limited read materializing at most `limit` items. */
export function rawStoreLimitedExact<Item>(
  rstore: RawStore<Item>,
  items: readonly Item[],
  cond: Condition,
  limit: number,
): Query[] {
  const n = Math.max(0, Math.floor(limit));
  return rawStoreRead(rstore, items, cond).slice(0, n).map(rstore.reading);
}
