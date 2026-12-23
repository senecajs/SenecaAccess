// Strict typed values, queries, patterns, and permissions matching
// spec/SenecaAccess/{Query,Permission}.lean and patrun@11.0.0.

import { FORBIDDEN_ACTOR_ID } from "./gen/vocab.ts";

export type AccessValue = string | number | boolean;
export type KeyValuePair = readonly [key: string, value: AccessValue];
export type Pattern = readonly KeyValuePair[];
export type Permission = readonly Pattern[];
export type Query = ReadonlyMap<string, AccessValue>;

/** Patrun wildcard value (`*`), imported from the Aontu-generated grammar. */
export const STAR: AccessValue = FORBIDDEN_ACTOR_ID;

/** True only for plain objects (object literals, Object.create(null), JSON.parse). */
export function isPlainObject(value: unknown): value is Record<string, unknown> {
  if (typeof value !== "object" || value === null) {
    return false;
  }
  const proto = Object.getPrototypeOf(value);
  return proto === Object.prototype || proto === null;
}

/**
 * Read a single patrun@11 scalar value.
 * Strings, finite numbers, and booleans keep their type; everything else
 * (null, undefined, NaN, Infinity, objects, arrays, etc.) is absent.
 */
export function readValue(raw: unknown): AccessValue | undefined {
  if (typeof raw === "string" || typeof raw === "boolean") {
    return raw;
  }
  if (typeof raw === "number" && Number.isFinite(raw)) {
    return raw;
  }
  return undefined;
}

/** Strict typed equality: 7 !== "7", true !== "true", 7.0 === 7. */
export function valuesEqual(a: AccessValue, b: AccessValue): boolean {
  return typeof a === typeof b && a === b;
}

/**
 * Build a Query from a list of (key, value) pairs.
 * First occurrence of a key wins, matching `queryOf` in spec/SenecaAccess/Query.lean.
 */
export function queryOf(pairs: readonly KeyValuePair[]): Query {
  const map = new Map<string, AccessValue>();
  for (const [k, v] of pairs) {
    if (!map.has(k)) {
      map.set(k, v);
    }
  }
  return map;
}

/**
 * Read a Query from a plain JS object (Seneca message or entity record).
 * Includes all own string properties (enumerable or non-enumerable) per Query.lean.
 * Non-plain objects (e.g. class instances, arrays, null) yield an empty query.
 */
export function readQuery(obj: unknown): Query {
  const map = new Map<string, AccessValue>();
  if (!isPlainObject(obj)) {
    return map;
  }
  for (const key of Object.getOwnPropertyNames(obj)) {
    const val = readValue(obj[key]);
    if (val !== undefined) {
      map.set(key, val);
    }
  }
  return map;
}

/** Read all own scalar (key, value) pairs (enumerable or not) from a plain JS object. */
export function readPairs(obj: unknown): KeyValuePair[] {
  const pairs: KeyValuePair[] = [];
  if (!isPlainObject(obj)) {
    return pairs;
  }
  for (const key of Object.getOwnPropertyNames(obj)) {
    const val = readValue(obj[key]);
    if (val !== undefined) {
      pairs.push([key, val]);
    }
  }
  return pairs;
}

/**
 * Patrun.Matches: every pair in `pattern` is present in `query`, and either
 * the pattern's value is STAR (`*`) or equals the query's value with the same type.
 */
export function matches(pattern: Pattern, query: Query): boolean {
  for (const [key, expected] of pattern) {
    const actual = query.get(key);
    if (actual === undefined) {
      return false;
    }
    if (expected !== STAR && !valuesEqual(expected, actual)) {
      return false;
    }
  }
  return true;
}

/**
 * Permission.Permits: at least one pattern in `permission` matches `query`.
 * Default deny: an empty permission permits nothing.
 */
export function permits(permission: Permission, query: Query): boolean {
  for (const pattern of permission) {
    if (matches(pattern, query)) {
      return true;
    }
  }
  return false;
}
