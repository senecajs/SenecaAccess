// Key grammar, parsing/rendering, fact marking, and 7-condition name checks
// mirroring spec/SenecaAccess/Key.lean and driven by src/gen/vocab.ts.

import {
  ACCESS_KEY_RE,
  FIELD_NAME_RE,
  NAME_RE,
  SOURCES,
  type FactSource,
  type NameError,
} from "./gen/vocab.ts";
import type { KeyValuePair } from "./value.ts";

const STORED_MARK = SOURCES.stored.mark;
const DERIVED_MARK = SOURCES.derived.mark;
const SYSTEM_MARK = SOURCES.system.mark;

export type ParsedKey =
  | { readonly kind: "message"; readonly name: string }
  | { readonly kind: "field"; readonly field: string }
  | { readonly kind: "recordField"; readonly record: string; readonly field: string }
  | { readonly kind: "derived"; readonly name: string }
  | { readonly kind: "system"; readonly name: string };

export function sourceOf(key: string): FactSource {
  if (key.startsWith(STORED_MARK)) return "stored";
  if (key.startsWith(DERIVED_MARK)) return "derived";
  if (key.startsWith(SYSTEM_MARK)) return "system";
  return "message";
}

export function parseKey(key: string): ParsedKey {
  if (key.startsWith(STORED_MARK)) {
    const rest = key.slice(STORED_MARK.length);
    const dot = rest.indexOf(".");
    if (dot === -1) {
      return { kind: "field", field: rest };
    }
    return {
      kind: "recordField",
      record: rest.slice(0, dot),
      field: rest.slice(dot + 1),
    };
  }
  if (key.startsWith(DERIVED_MARK)) {
    return { kind: "derived", name: key.slice(DERIVED_MARK.length) };
  }
  if (key.startsWith(SYSTEM_MARK)) {
    return { kind: "system", name: key.slice(SYSTEM_MARK.length) };
  }
  return { kind: "message", name: key };
}

export function renderKey(parsed: ParsedKey): string {
  switch (parsed.kind) {
    case "message":
      return parsed.name;
    case "field":
      return `${STORED_MARK}${parsed.field}`;
    case "recordField":
      return `${STORED_MARK}${parsed.record}.${parsed.field}`;
    case "derived":
      return `${DERIVED_MARK}${parsed.name}`;
    case "system":
      return `${SYSTEM_MARK}${parsed.name}`;
  }
}

export function recordOf(key: string): string | undefined {
  const parsed = parseKey(key);
  return parsed.kind === "recordField" ? parsed.record : undefined;
}

export function ownField(key: string): string | undefined {
  const parsed = parseKey(key);
  return parsed.kind === "field" ? parsed.field : undefined;
}

export function isFieldName(name: string): boolean {
  return typeof name === "string" && FIELD_NAME_RE.test(name);
}

/**
 * `isEntityRefFieldName` (`Key.lean`): valid field name ending with `_id`
 * (with at least one preceding character), required for carried ownership
 * fields and entity-reference fields (e.g. `org_id`, `project_id`, `user_id`).
 */
export function isEntityRefFieldName(name: string): boolean {
  return isFieldName(name) && name.length > 3 && name.endsWith("_id");
}

export function isName(name: string): boolean {
  return typeof name === "string" && NAME_RE.test(name);
}

export function isAccessKey(key: string): boolean {
  return ACCESS_KEY_RE.test(key);
}

export function isStoredKey(key: string): boolean {
  const parsed = parseKey(key);
  if (parsed.kind === "field") {
    return isFieldName(parsed.field);
  }
  if (parsed.kind === "recordField") {
    return isFieldName(parsed.record) && isFieldName(parsed.field);
  }
  return false;
}

/**
 * Key.isPolicyKey: valid access key, and if stored (`@`) it has at most one `.`
 * separating two valid field names (rejects `@org.` and `@org.owner.name`).
 */
export function isPolicyKey(key: string): boolean {
  if (!isAccessKey(key)) {
    return false;
  }
  if (sourceOf(key) === "stored") {
    return isStoredKey(key);
  }
  return true;
}

export function markField(field: string): string {
  return `${STORED_MARK}${field}`;
}

export function markRecordField(record: string, field: string): string {
  return `${STORED_MARK}${record}.${field}`;
}

export function markRecord(record: string): string {
  return `${STORED_MARK}${record}.`;
}

export function markDerived(name: string): string {
  return `${DERIVED_MARK}${name}`;
}

export function markSystem(name: string): string {
  return `${SYSTEM_MARK}${name}`;
}

export function entityFacts(fields: readonly KeyValuePair[]): KeyValuePair[] {
  return fields.map(([k, v]) => [markField(k), v]);
}

export function recordFacts(
  record: string,
  fields: readonly KeyValuePair[],
): KeyValuePair[] {
  return fields.map(([k, v]) => [markRecordField(record, k), v]);
}

export function actorFacts(fields: readonly KeyValuePair[]): KeyValuePair[] {
  return recordFacts("actor", fields);
}

export function derivedFacts(values: readonly KeyValuePair[]): KeyValuePair[] {
  return values.map(([k, v]) => [markDerived(k), v]);
}

export function systemFacts(values: readonly KeyValuePair[]): KeyValuePair[] {
  return values.map(([k, v]) => [markSystem(k), v]);
}

export function requestFacts(
  system: readonly KeyValuePair[],
  actorFields: readonly KeyValuePair[],
): KeyValuePair[] {
  return [...systemFacts(system), ...actorFacts(actorFields)];
}

export type NamedRecord = readonly [record: string, fields: readonly KeyValuePair[]];

export function checkedFacts(
  fields: readonly KeyValuePair[],
  records: readonly NamedRecord[],
  derived: readonly KeyValuePair[],
): KeyValuePair[] {
  const out: KeyValuePair[] = [...entityFacts(fields)];
  for (const [record, rfields] of records) {
    out.push([markRecord(record), true]);
    out.push(...recordFacts(record, rfields));
  }
  out.push(...derivedFacts(derived));
  return out;
}

/** Check actor record field names (used by both checkNames and Policy.checkMessage). */
export function checkActorNames(
  actorFields: readonly KeyValuePair[],
): NameError | undefined {
  for (const [name] of actorFields) {
    if (!isFieldName(name)) {
      return { kind: "actorField", name };
    }
  }
  return undefined;
}

/**
 * Check all seven conditions of Key.WellNamed before evaluating an entity check.
 * Returns the first violated NameError, or undefined when well-named.
 */
export function checkNames(
  actorFields: readonly KeyValuePair[],
  fields: readonly KeyValuePair[],
  records: readonly NamedRecord[],
  derived: readonly KeyValuePair[],
): NameError | undefined {
  for (const [name] of fields) {
    if (!isFieldName(name)) {
      return { kind: "field", name };
    }
  }
  const seenRecords = new Set<string>();
  for (const [record, rfields] of records) {
    if (!isFieldName(record)) {
      return { kind: "record", name: record };
    }
    if (record === "actor") {
      return { kind: "actor" };
    }
    if (seenRecords.has(record)) {
      return { kind: "twice", name: record };
    }
    seenRecords.add(record);
    for (const [name] of rfields) {
      if (!isFieldName(name)) {
        return { kind: "recordField", record, name };
      }
    }
  }
  const actorErr = checkActorNames(actorFields);
  if (actorErr !== undefined) {
    return actorErr;
  }
  for (const [name] of derived) {
    if (!isName(name)) {
      return { kind: "derived", name };
    }
  }
  return undefined;
}
