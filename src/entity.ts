// Fact gathering, fail-closed exclusion asking (`leftOut` / `asked`), entity
// and message checks, operations, and list visibility mirroring
// spec/SenecaAccess/{Entity,Message}.lean.

import type { NameError } from "./gen/vocab.ts";
import {
  checkActorNames,
  checkNames,
  checkedFacts,
  markRecord,
  recordOf,
  requestFacts,
  sourceOf,
  type NamedRecord,
} from "./key.ts";
import {
  allows,
  err,
  excluding,
  ok,
  union,
  type Policy,
  type Result,
} from "./policy.ts";
import {
  queryOf,
  type KeyValuePair,
  type Pattern,
  type Query,
} from "./value.ts";

/**
 * Entity.gather: combine message, actor/system, and entity/derived queries so
 * each source reads exclusively from its own keys.
 */
export function gather(message: Query, actor: Query, entity: Query): Query {
  const combined = new Map<string, string | number | boolean>();
  for (const [k, v] of message) {
    if (sourceOf(k) === "message") {
      combined.set(k, v);
    }
  }
  for (const [k, v] of entity) {
    const src = sourceOf(k);
    if (src === "stored" || src === "derived") {
      combined.set(k, v);
    }
  }
  for (const [k, v] of actor) {
    const src = sourceOf(k);
    if (src === "stored" || src === "system") {
      // Actor's stored facts take precedence over entity's on collision (`(actor key).or (entity key)`).
      combined.set(k, v);
    }
  }
  return combined;
}

/** Message.gatherMessage: gather with no entity facts. */
export function gatherMessage(message: Query, actor: Query): Query {
  return gather(message, actor, queryOf([]));
}

/**
 * Entity.leftOut: true when a key has no value in `query` AND comes from a
 * source that could have been omitted (derived, system, or an unpassed named
 * record other than `actor`). Missing message keys, entity fields, actor fields,
 * and fields of a passed record are NOT left out.
 */
export function leftOut(query: Query, key: string): boolean {
  if (query.has(key)) {
    return false;
  }
  switch (sourceOf(key)) {
    case "message":
      return false;
    case "derived":
    case "system":
      return true;
    case "stored": {
      const rec = recordOf(key);
      if (rec === undefined || rec === "actor") {
        return false;
      }
      return !query.has(markRecord(rec));
    }
  }
}

/** Strip pairs whose key was left out so exclusions fail closed (`Entity.answerable`). */
export function answerable(query: Query, pattern: Pattern): Pattern {
  return pattern.filter(([key]) => !leftOut(query, key));
}

/** Policy.asked: fail-closed transformation of exclusions for entity checks. */
export function asked(policy: Policy, query: Query): Policy {
  switch (policy.kind) {
    case "grant":
      return policy;
    case "union":
      return union(asked(policy.first, query), asked(policy.second, query));
    case "excluding":
      return excluding(
        asked(policy.base, query),
        policy.excluded.map((p) => answerable(query, p)),
      );
  }
}

/** Policy.AllowsEntity: entity check with fail-closed `asked` exclusions. */
export function allowsEntity(
  policy: Policy,
  message: Query,
  actor: Query,
  entity: Query,
): boolean {
  const q = gather(message, actor, entity);
  return allows(asked(policy, q), q);
}

/** Policy.AllowsMessage: non-entity message check (exclusions as written). */
export function allowsMessage(
  policy: Policy,
  message: Query,
  actor: Query,
): boolean {
  return allows(policy, gatherMessage(message, actor));
}

/** Policy.check: validate all 7 name conditions, then run `allowsEntity`. */
export function checkEntity(
  policy: Policy,
  message: Query,
  system: readonly KeyValuePair[],
  actorFields: readonly KeyValuePair[],
  fields: readonly KeyValuePair[],
  records: readonly NamedRecord[],
  derived: readonly KeyValuePair[],
): Result<NameError, boolean> {
  const nameErr = checkNames(actorFields, fields, records, derived);
  if (nameErr !== undefined) {
    return err(nameErr);
  }
  const actor = queryOf(requestFacts(system, actorFields));
  const entity = queryOf(checkedFacts(fields, records, derived));
  return ok(allowsEntity(policy, message, actor, entity));
}

/** Policy.checkMessage: validate actor field names, then run `allowsMessage`. */
export function checkMessage(
  policy: Policy,
  message: Query,
  system: readonly KeyValuePair[],
  actorFields: readonly KeyValuePair[],
): Result<NameError, boolean> {
  const nameErr = checkActorNames(actorFields);
  if (nameErr !== undefined) {
    return err(nameErr);
  }
  const actor = queryOf(requestFacts(system, actorFields));
  return ok(allowsMessage(policy, message, actor));
}

export type EntityOperation =
  | { readonly kind: "load"; readonly stored: Query }
  | { readonly kind: "remove"; readonly stored: Query }
  | { readonly kind: "create"; readonly written: Query }
  | { readonly kind: "update"; readonly stored: Query; readonly written: Query };

/** Policy.AllowsOperation: checks stored, written, or both (on update). */
export function allowsOperation(
  policy: Policy,
  message: Query,
  actor: Query,
  operation: EntityOperation,
): boolean {
  switch (operation.kind) {
    case "load":
    case "remove":
      return allowsEntity(policy, message, actor, operation.stored);
    case "create":
      return allowsEntity(policy, message, actor, operation.written);
    case "update":
      return (
        allowsEntity(policy, message, actor, operation.stored) &&
        allowsEntity(policy, message, actor, operation.written)
      );
  }
}

/**
 * Policy.visible: filter a list of candidate entities using the load check.
 * `entity ∈ visible(policy, loadMsg, actor, entities) ↔ entity ∈ entities ∧ allowsEntity(...)`.
 */
export function visible(
  policy: Policy,
  loadMessage: Query,
  actor: Query,
  entities: readonly Query[],
): Query[] {
  return entities.filter((e) => allowsEntity(policy, loadMessage, actor, e));
}
