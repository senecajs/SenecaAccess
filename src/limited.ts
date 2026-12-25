// Limits, counts, first match, pages, and multi-match removes mirroring
// spec/SenecaAccess/Limited.lean.
//
// Theorem citations:
//   - Listing.limited_prefix, Listing.length_limited, Listing.first_eq_head?_limited
//   - Store.take_read_eq_limited, Store.length_read_eq_count, Store.head?_read_eq_first
//   - Store.read_eq_filter_iff_exactOn, Store.limited_read, Store.count_read, Store.first_read
//   - Store.count_le_length_read, Store.count_lt_length_read_iff, Store.filter_take_read_prefix
//   - Listing.page_eq_nil_of_le, Listing.page_append_rest, Listing.page_append,
//     Listing.take_page_eq_page, Listing.flatten_pages_of_end, Store.filter_read_page
//   - Listing.removed_append_kept_perm, Listing.removed_without_refused, Store.filter_read_eq_removed

import { storeRead, type Condition, type ConditionStore as Store } from "./condition.ts";
import type { Query } from "./value.ts";

function clampNat(n: number): number {
  if (!Number.isFinite(n) || n <= 0) return 0;
  return Math.floor(n);
}

/** `Listing.limited` (`Limited.lean`): first `limit` entities passing `check`. */
export function listingLimited<T>(
  check: (entity: T) => boolean,
  limit: number,
  entities: readonly T[],
): T[] {
  const cap = clampNat(limit);
  if (cap === 0) return [];
  const out: T[] = [];
  for (const e of entities) {
    if (check(e)) {
      out.push(e);
      if (out.length === cap) break;
    }
  }
  return out;
}

/** `Listing.count` (`Limited.lean`): number of entities passing `check`. */
export function listingCount<T>(
  check: (entity: T) => boolean,
  entities: readonly T[],
): number {
  let count = 0;
  for (const e of entities) {
    if (check(e)) count++;
  }
  return count;
}

/** `Listing.first` (`Limited.lean`): first entity passing `check`, or `undefined`. */
export function listingFirst<T>(
  check: (entity: T) => boolean,
  entities: readonly T[],
): T | undefined {
  for (const e of entities) {
    if (check(e)) return e;
  }
  return undefined;
}

/**
 * `Listing.page` (`Limited.lean`, `Listing.page_eq_nil_of_le`, `Listing.page_append_rest`):
 * entities in slice `[start, stop)` passing `check`. Returns `[]` when `stop <= start`.
 */
export function listingPage<T>(
  check: (entity: T) => boolean,
  start: number,
  stop: number,
  entities: readonly T[],
): T[] {
  const s = clampNat(start);
  const t = clampNat(stop);
  if (t <= s) return [];
  return entities.slice(s, t).filter(check);
}

/** `Listing.rest` (`Limited.lean`): entities from `start` onward passing `check`. */
export function listingRest<T>(
  check: (entity: T) => boolean,
  start: number,
  entities: readonly T[],
): T[] {
  return entities.slice(clampNat(start)).filter(check);
}

/**
 * `Listing.pages` (`Limited.lean`, `Listing.flatten_pages_of_end`):
 * sequential checked pages across cursor boundaries `stops` starting from `start`.
 */
export function listingPages<T>(
  check: (entity: T) => boolean,
  entities: readonly T[],
  start: number,
  stops: readonly number[],
): T[][] {
  const out: T[][] = [];
  let cur = clampNat(start);
  for (const stop of stops) {
    const next = clampNat(stop);
    out.push(listingPage(check, cur, next, entities));
    cur = next;
  }
  return out;
}

/** `Listing.removed` (`Limited.lean`): stored entities matching the query AND allowed to remove. */
export function listingRemoved<T>(
  matched: (entity: T) => boolean,
  check: (entity: T) => boolean,
  stored: readonly T[],
): T[] {
  return stored.filter((e) => matched(e) && check(e));
}

/** `Listing.kept` (`Limited.lean`, `Listing.removed_append_kept_perm`): entities not removed. */
export function listingKept<T>(
  matched: (entity: T) => boolean,
  check: (entity: T) => boolean,
  stored: readonly T[],
): T[] {
  return stored.filter((e) => !(matched(e) && check(e)));
}

/**
 * Store-backed limited list:
 * - When `exact === true` (`Store.take_read_eq_limited`, `Store.read_eq_filter_iff_exactOn`),
 *   takes the first `limit` entities directly from `storeRead`.
 * - Otherwise (`Store.limited_read`), runs `listingLimited(check, limit, storeRead(...))`
 *   so unauthorized rows returned by a sound superset read never under-fill `limit`.
 */
export function storeReadLimited(
  store: Store,
  entities: readonly Query[],
  cond: Condition,
  check: (entity: Query) => boolean,
  limit: number,
  exact = false,
): Query[] {
  const read = storeRead(store, entities, cond);
  if (exact) {
    return read.slice(0, clampNat(limit));
  }
  return listingLimited(check, limit, read);
}

/**
 * Store-backed count:
 * - When `exact === true` (`Store.length_read_eq_count`), uses `storeRead.length` directly.
 * - Otherwise (`Store.count_read`), counts only entities passing `check`.
 */
export function storeReadCount(
  store: Store,
  entities: readonly Query[],
  cond: Condition,
  check: (entity: Query) => boolean,
  exact = false,
): number {
  const read = storeRead(store, entities, cond);
  return exact ? read.length : listingCount(check, read);
}

/**
 * Store-backed first match:
 * - When `exact === true` (`Store.head?_read_eq_first`), returns `storeRead[0]`.
 * - Otherwise (`Store.first_read`), returns first entity in `storeRead` passing `check`.
 */
export function storeReadFirst(
  store: Store,
  entities: readonly Query[],
  cond: Condition,
  check: (entity: Query) => boolean,
  exact = false,
): Query | undefined {
  const read = storeRead(store, entities, cond);
  return exact ? read[0] : listingFirst(check, read);
}

/** `Store.filter_read_page` (`Limited.lean`): read one store slice `[start, stop)` and post-filter. */
export function storeReadPage(
  store: Store,
  entities: readonly Query[],
  cond: Condition,
  check: (entity: Query) => boolean,
  start: number,
  stop: number,
): Query[] {
  const s = clampNat(start);
  const t = clampNat(stop);
  if (t <= s) return [];
  return storeRead(store, entities.slice(s, t), cond).filter(check);
}
