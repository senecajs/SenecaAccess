// Policy read-key extraction and entity/fact key cutting mirroring
// spec/SenecaAccess/{Depends,Reads}.lean.
//
// Theorem citations (OPTIMISATION_MANIFEST.fieldProjection):
//   - Policy.allowsEntity_onlyKeys
//   - Policy.visible_onlyKeys
//   - Policy.check_cut
//   - Directory.allowsEntityIn_onlyKeys
//   - Directory.allowsEntityBounded_onlyKeys
//   - Directory.visibleBounded_onlyKeys
//   - Directory.allowsSave_update_onlyKeys
//   - Directory.allowsOperationPlaced_remove_onlyKeys

import type { EntityOperation } from "./entity.ts";
import { excludedRecords } from "./fast-check.ts";
import {
  markDerived,
  markField,
  markRecord,
  markRecordField,
  ownField,
  sourceOf,
  type NamedRecord,
} from "./key.ts";
import type { Policy } from "./policy.ts";
import { policyKeys } from "./prepared.ts";
import type { KeyValuePair, Query } from "./value.ts";

/**
 * `Policy.reads` (`Depends.lean`): all stored (`@`), derived (`%`), and excluded
 * record presence (`@rec.`) keys that `policy` may read from an entity.
 */
export function policyReads(policy: Policy): string[] {
  const out: string[] = [];
  for (const k of policyKeys(policy)) {
    const src = sourceOf(k);
    if (src === "stored" || src === "derived") {
      out.push(k);
    }
  }
  for (const rec of excludedRecords(policy)) {
    out.push(markRecord(rec));
  }
  return out;
}

/** `onlyKeys` (`Depends.lean`): project a `Query` to only keys listed in `keys`. */
export function onlyKeys(keys: readonly string[], query: Query): Query {
  const allowed = new Set(keys);
  const out = new Map<string, Query extends ReadonlyMap<string, infer V> ? V : never>();
  for (const [k, v] of query) {
    if (allowed.has(k)) {
      out.set(k, v);
    }
  }
  return out;
}

/** `EntityOperation.onlyKeys`: project stored/written queries in an `EntityOperation`. */
export function operationOnlyKeys(
  keys: readonly string[],
  op: EntityOperation,
): EntityOperation {
  switch (op.kind) {
    case "load":
      return { kind: "load", stored: onlyKeys(keys, op.stored) };
    case "create":
      return { kind: "create", written: onlyKeys(keys, op.written) };
    case "update":
      return {
        kind: "update",
        stored: onlyKeys(keys, op.stored),
        written: onlyKeys(keys, op.written),
      };
    case "remove":
      return { kind: "remove", stored: onlyKeys(keys, op.stored) };
  }
}

/** `cutFields` (`Depends.lean`): keep only own fields whose `@field` key is in `keys`. */
export function cutFields(
  keys: readonly string[],
  fields: readonly KeyValuePair[],
): KeyValuePair[] {
  const allowed = new Set(keys);
  return fields.filter(([k]) => allowed.has(markField(k)));
}

/** `cutDerived` (`Depends.lean`): keep only derived facts whose `%name` key is in `keys`. */
export function cutDerived(
  keys: readonly string[],
  derived: readonly KeyValuePair[],
): KeyValuePair[] {
  const allowed = new Set(keys);
  return derived.filter(([k]) => allowed.has(markDerived(k)));
}

/**
 * `cutRecords` (`Depends.lean`): keep a named record whenever its presence mark
 * (`@rec.`) or any of its `@rec.field` keys appears in `keys`.
 */
export function cutRecords(
  keys: readonly string[],
  records: readonly NamedRecord[],
): NamedRecord[] {
  const allowed = new Set(keys);
  return records.filter(
    ([recName, recFields]) =>
      allowed.has(markRecord(recName)) ||
      recFields.some(([f]) => allowed.has(markRecordField(recName, f))),
  );
}

/** Extract deduplicated own stored entity field names (stripped of `@`) from read keys. */
export function ownFieldsOfKeys(keys: readonly string[]): string[] {
  const seen = new Set<string>();
  const out: string[] = [];
  for (const k of keys) {
    const f = ownField(k);
    if (f !== undefined && !seen.has(f)) {
      seen.add(f);
      out.push(f);
    }
  }
  return out;
}
