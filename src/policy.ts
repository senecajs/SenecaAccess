// Policy AST, clauses, intersection (both), definition validation, and
// stored policy templates mirroring spec/SenecaAccess/{Policy,Join,Both,Stored,Placed}.lean.

import type { BuildError, KindError, PolicyError } from "./gen/vocab.ts";
import { isPolicyKey, markSystem } from "./key.ts";
import {
  STAR,
  permits,
  valuesEqual,
  type AccessValue,
  type KeyValuePair,
  type Pattern,
  type Permission,
  type Query,
} from "./value.ts";

export type Result<E, T> =
  | { readonly ok: true; readonly value: T }
  | { readonly ok: false; readonly error: E };

export function ok<E, T>(value: T): Result<E, T> {
  return { ok: true, value };
}

export function err<E, T>(error: E): Result<E, T> {
  return { ok: false, error };
}

export type Policy =
  | { readonly kind: "grant"; readonly permission: Permission }
  | { readonly kind: "union"; readonly first: Policy; readonly second: Policy }
  | { readonly kind: "excluding"; readonly base: Policy; readonly excluded: Permission };

export type Clause = readonly [granted: Permission, excluded: Permission];

export function grant(permission: Permission): Policy {
  return { kind: "grant", permission };
}

export function union(first: Policy, second: Policy): Policy {
  return { kind: "union", first, second };
}

export function excluding(base: Policy, excluded: Permission): Policy {
  return { kind: "excluding", base, excluded };
}

/** Merge a list of policies (empty list grants nothing). */
export function mergePolicies(policies: readonly Policy[]): Policy {
  let acc: Policy = grant([]);
  for (let i = policies.length - 1; i >= 0; i -= 1) {
    const p = policies[i];
    if (p !== undefined) {
      acc = union(p, acc);
    }
  }
  return acc;
}

/** Policy.Allows: the core binary access rule. */
export function allows(policy: Policy, query: Query): boolean {
  switch (policy.kind) {
    case "grant":
      return permits(policy.permission, query);
    case "union":
      return allows(policy.first, query) || allows(policy.second, query);
    case "excluding":
      return allows(policy.base, query) && !permits(policy.excluded, query);
  }
}

export function policyGrants(policy: Policy): Pattern[] {
  switch (policy.kind) {
    case "grant":
      return [...policy.permission];
    case "union":
      return [...policyGrants(policy.first), ...policyGrants(policy.second)];
    case "excluding":
      return policyGrants(policy.base);
  }
}

export function policyExclusions(policy: Policy): Pattern[] {
  switch (policy.kind) {
    case "grant":
      return [];
    case "union":
      return [...policyExclusions(policy.first), ...policyExclusions(policy.second)];
    case "excluding":
      return [...policyExclusions(policy.base), ...policy.excluded];
  }
}

export function policyPatterns(policy: Policy): Pattern[] {
  switch (policy.kind) {
    case "grant":
      return [...policy.permission];
    case "union":
      return [...policyPatterns(policy.first), ...policyPatterns(policy.second)];
    case "excluding":
      return [...policyPatterns(policy.base), ...policy.excluded];
  }
}

/** Flatten any Policy into equivalent (granted, excluded) clauses (`Policy.allows_iff_clauses`). */
export function clauses(policy: Policy): Clause[] {
  switch (policy.kind) {
    case "grant":
      return [[policy.permission, []]];
    case "union":
      return [...clauses(policy.first), ...clauses(policy.second)];
    case "excluding":
      return clauses(policy.base).map(([g, e]) => [g, [...e, ...policy.excluded]]);
  }
}

export function ofClauses(list: readonly Clause[]): Policy {
  return mergePolicies(
    list.map(([g, e]) => (e.length === 0 ? grant(g) : excluding(grant(g), e))),
  );
}

/**
 * Join.joinPattern: conjoin two patterns into one pattern matching their intersection.
 * Returns undefined when both patterns require incompatible concrete values for the same key.
 */
export function joinPattern(first: Pattern, second: Pattern): Pattern | undefined {
  const keys: string[] = [];
  const merged = new Map<string, AccessValue>();

  const addPair = ([key, val]: KeyValuePair): boolean => {
    const existing = merged.get(key);
    if (existing === undefined) {
      keys.push(key);
      merged.set(key, val);
      return true;
    }
    if (existing === STAR) {
      merged.set(key, val);
      return true;
    }
    if (val === STAR || valuesEqual(existing, val)) {
      return true;
    }
    return false;
  };

  for (const pair of first) {
    if (!addPair(pair)) return undefined;
  }
  for (const pair of second) {
    if (!addPair(pair)) return undefined;
  }
  return keys.map((k) => [k, merged.get(k)!] as const);
}

export function joinPermission(first: Permission, second: Permission): Permission {
  const out: Pattern[] = [];
  for (const p1 of first) {
    for (const p2 of second) {
      const joined = joinPattern(p1, p2);
      if (joined !== undefined) {
        out.push(joined);
      }
    }
  }
  return out;
}

/**
 * Policy.both (Both.lean): exact conjunction of two policies.
 * `allows(both(a, b), q) === (allows(a, q) && allows(b, q))`.
 */
export function both(first: Policy, second: Policy): Policy {
  const c1 = clauses(first);
  const c2 = clauses(second);
  const combined: Clause[] = [];
  for (const [g1, e1] of c1) {
    for (const [g2, e2] of c2) {
      const g = joinPermission(g1, g2);
      if (g.length > 0) {
        combined.push([g, [...e1, ...e2]]);
      }
    }
  }
  return ofClauses(combined);
}

/** Check a single pattern for well-formed keys and duplicate keys (`Policy.define`). */
function checkPattern(pattern: Pattern): PolicyError | undefined {
  const seen = new Set<string>();
  for (const [key] of pattern) {
    if (!isPolicyKey(key)) {
      return { kind: "key", key };
    }
    if (seen.has(key)) {
      return { kind: "twice", key };
    }
    seen.add(key);
  }
  return undefined;
}

/** Policy.define: validate that every key is a policy key and no pattern repeats a key. */
export function definePolicy(policy: Policy): Result<PolicyError, Policy> {
  for (const pattern of policyPatterns(policy)) {
    const error = checkPattern(pattern);
    if (error !== undefined) {
      return err(error);
    }
  }
  return ok(policy);
}

/**
 * Policy.defineIn (Placed.lean): validate Policy.define and forbid naming any
 * declared kind's `$kind` system key directly in a policy.
 */
export function definePolicyIn(
  kindNames: ReadonlySet<string>,
  policy: Policy,
): Result<KindError, Policy> {
  const defined = definePolicy(policy);
  if (!defined.ok) {
    return err({ kind: "policy", error: defined.error });
  }
  for (const pattern of policyPatterns(policy)) {
    for (const [key] of pattern) {
      for (const name of kindNames) {
        if (key === markSystem(name)) {
          return err({ kind: "kind", name });
        }
      }
    }
  }
  return ok(policy);
}

// --- Stored policy templates (Stored.lean) ---

export type StoredValue =
  | { readonly kind: "fixed"; readonly value: AccessValue }
  | { readonly kind: "open" };

export type StoredPattern = readonly (readonly [key: string, value: StoredValue])[];
export type StoredPermission = readonly StoredPattern[];
export type StoredClause = readonly [granted: StoredPermission, excluded: StoredPermission];
export type StoredPolicy = readonly StoredClause[];

export function fixed(value: AccessValue): StoredValue {
  return { kind: "fixed", value };
}

export const OPEN: StoredValue = Object.freeze({ kind: "open" });

export function storedPatternHasOpen(pattern: StoredPattern): boolean {
  return pattern.some(([, v]) => v.kind === "open");
}

export function storedPolicyHasOpen(stored: StoredPolicy): boolean {
  return stored.some(
    ([g, e]) => g.some(storedPatternHasOpen) || e.some(storedPatternHasOpen),
  );
}

export function fillStoredPattern(pattern: StoredPattern, user: AccessValue): Pattern {
  return pattern.map(([k, v]) => [k, v.kind === "open" ? user : v.value] as const);
}

export function fillStoredPolicy(stored: StoredPolicy, user: AccessValue): Policy {
  return ofClauses(
    stored.map(([g, e]) => [
      g.map((p) => fillStoredPattern(p, user)),
      e.map((p) => fillStoredPattern(p, user)),
    ]),
  );
}

/**
 * StoredPolicy.build: fill open placeholders with `user`, rejecting `user === "*"`
 * whenever the template has an open placeholder (`BuildError.star`), then validate
 * via `definePolicy`.
 */
export function buildStoredPolicy(
  stored: StoredPolicy,
  user: AccessValue,
): Result<BuildError, Policy> {
  if (storedPolicyHasOpen(stored) && user === STAR) {
    return err({ kind: "star" });
  }
  const defined = definePolicy(fillStoredPolicy(stored, user));
  if (!defined.ok) {
    return err({ kind: "policy", error: defined.error });
  }
  return ok(defined.value);
}
