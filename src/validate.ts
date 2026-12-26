// Startup configuration validation mirroring the Lean specification preconditions:
//   - `Pinned.lean`: `Kind.WellNamed`, `Kinds.WellNamed`
//   - `Saves.lean`: `Kinds.FieldsApart`
//   - `SpecialFields.lean` / `Declared.lean`: `Helper.Independent`, `Helper.DisjointFromSave`,
//     `FlagHelper.carries_write`, `Mirror.WellNamed`, reserved special-field prefix (`_sa_`)
//   - `Policy.lean`: `Policy.defineIn`
//   - `Reach.lean`: `namesNoKind`
//
// Also provides an optional `aontu vet` CLI helper for operator configurations.

import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fieldOf, type EntityKind } from "./context.ts";
import { DEFAULT_PLUGIN_OPTIONS } from "./gen/index.ts";
import { isFieldName, isName } from "./key.ts";
import { definePolicy, definePolicyIn, type Policy } from "./policy.ts";
import { findKind, kindNameSet, namesNoKind, type Kind, type Kinds } from "./reach.ts";
import {
  validateDirectSpecialFieldsConfig,
  validateSpecialFieldsConfig,
  type EntitySpecialFieldsConfig,
} from "./special-fields.ts";

export interface ConfigValidationIssue {
  readonly rule:
    | "Kinds.WellNamed"
    | "Kinds.UniqueNames"
    | "Kinds.RequiresKnown"
    | "Kinds.RequiresAcyclic"
    | "Kinds.FieldsApart"
    | "EntityKind.Valid"
    | "SpecialFields.Valid"
    | "Policy.defineIn"
    | "Policy.namesNoKind";
  readonly message: string;
  readonly path?: string;
}

export interface ConfigValidationResult {
  readonly ok: boolean;
  readonly issues: readonly ConfigValidationIssue[];
}

export interface ValidatedEntityKindEntry {
  readonly name?: string;
  readonly entityKind: EntityKind;
  readonly specialFields?: EntitySpecialFieldsConfig;
}

export interface AccessConfigValidationInput {
  readonly kinds: Kinds;
  readonly entityKinds?: readonly ValidatedEntityKindEntry[];
  readonly policies?: readonly (Policy | { readonly name?: string; readonly policy: Policy })[];
  readonly reservedPrefix?: string;
}

/**
 * Validate `Kinds.WellNamed` (`Pinned.lean`), unique kind names, known & acyclic `requires`,
 * and distinct carried fields across `kinds`.
 */
export function validateKinds(kinds: Kinds): ConfigValidationResult {
  const issues: ConfigValidationIssue[] = [];
  const seenNames = new Set<string>();
  const carriedFields = new Map<string, string>();

  for (let i = 0; i < kinds.length; i++) {
    const k = kinds[i]!;
    const path = `kinds[${i}](${k.name})`;
    if (!isName(k.name)) {
      issues.push({
        rule: "Kinds.WellNamed",
        path,
        message: `Kind name "${k.name}" is not a valid name (Pinned.Kind.WellNamed)`,
      });
    }
    if (seenNames.has(k.name)) {
      issues.push({
        rule: "Kinds.UniqueNames",
        path,
        message: `Duplicate kind name "${k.name}"`,
      });
    } else {
      seenNames.add(k.name);
    }
    if (k.sort.kind === "carried") {
      if (!isFieldName(k.sort.field)) {
        issues.push({
          rule: "Kinds.WellNamed",
          path,
          message: `Carried field "${k.sort.field}" on kind "${k.name}" is not a valid field name (Pinned.Kind.WellNamed)`,
        });
      }
      if (k.sort.field === "id") {
        issues.push({
          rule: "Kinds.FieldsApart",
          path,
          message: `Carried kind "${k.name}" cannot use reserved entity key "id" as its carried field`,
        });
      }
      const prev = carriedFields.get(k.sort.field);
      if (prev !== undefined && prev !== k.name) {
        issues.push({
          rule: "Kinds.FieldsApart",
          path,
          message: `Kinds "${prev}" and "${k.name}" share carried field "${k.sort.field}" (Saves.Kinds.FieldsApart)`,
        });
      } else {
        carriedFields.set(k.sort.field, k.name);
      }
    }
  }

  // Verify every `requires` target exists in `kinds`.
  for (let i = 0; i < kinds.length; i++) {
    const k = kinds[i]!;
    for (const req of k.requires ?? []) {
      if (!seenNames.has(req)) {
        issues.push({
          rule: "Kinds.RequiresKnown",
          path: `kinds[${i}](${k.name}).requires`,
          message: `Kind "${k.name}" requires undeclared kind "${req}"`,
        });
      }
    }
  }

  // Verify `requires` graph is acyclic.
  const visiting = new Set<string>();
  const visited = new Set<string>();
  const byName = new Map<string, Kind>(kinds.map((k) => [k.name, k]));
  const dfs = (name: string, trail: string[]): void => {
    if (visited.has(name)) return;
    if (visiting.has(name)) {
      issues.push({
        rule: "Kinds.RequiresAcyclic",
        path: `kinds(${name}).requires`,
        message: `Cycle in kind requires graph: ${[...trail, name].join(" -> ")}`,
      });
      return;
    }
    visiting.add(name);
    const k = byName.get(name);
    for (const req of k?.requires ?? []) {
      if (byName.has(req)) {
        dfs(req, [...trail, name]);
      }
    }
    visiting.delete(name);
    visited.add(name);
  };
  for (const k of kinds) {
    dfs(k.name, []);
  }

  return { ok: issues.length === 0, issues };
}

/**
 * Exact `Kinds.FieldsApart` predicate from `spec/SenecaAccess/Saves.lean`:
 * distinct kinds never resolve to the same effective entity field under `entityKind.recordOf`.
 */
export function areFieldsApart(kinds: Kinds, entityKind: EntityKind): boolean {
  const seen = new Map<string, string>();
  for (const k of kinds) {
    const f = fieldOf(kinds, entityKind, k.name);
    if (f === undefined) continue;
    const prev = seen.get(f);
    if (prev !== undefined && prev !== k.name) {
      return false;
    }
    seen.set(f, k.name);
  }
  return true;
}

/**
 * Validate an `EntityKind` against `kinds` (checking `Kinds.FieldsApart`, carried kind
 * declarations, `names` field names, and optional Stage 5 `EntitySpecialFieldsConfig`
 * including `Helper.Independent`, `Helper.DisjointFromSave`, `FlagHelper`, and `Mirror.WellNamed`).
 */
export function validateEntityKind(
  kinds: Kinds,
  entityKind: EntityKind,
  options?: {
    readonly name?: string;
    readonly specialFields?: EntitySpecialFieldsConfig;
    readonly reservedPrefix?: string;
  },
): ConfigValidationResult {
  const issues: ConfigValidationIssue[] = [];
  const label = options?.name ? `entityKinds(${options.name})` : "entityKind";
  const reservedPrefix = options?.reservedPrefix ?? DEFAULT_PLUGIN_OPTIONS.reservedPrefix;

  if (!areFieldsApart(kinds, entityKind)) {
    issues.push({
      rule: "Kinds.FieldsApart",
      path: label,
      message: `EntityKind violates Saves.Kinds.FieldsApart under recordOf=${String(entityKind.recordOf ?? "none")}`,
    });
  }

  if (entityKind.recordOf !== undefined) {
    const recKind = findKind(kinds, entityKind.recordOf);
    if (recKind === undefined) {
      issues.push({
        rule: "EntityKind.Valid",
        path: `${label}.recordOf`,
        message: `EntityKind.recordOf references undeclared kind "${entityKind.recordOf}"`,
      });
    }
  }

  const seenCarries = new Set<string>();
  const carriedFieldSet = new Set<string>();
  for (const kindName of entityKind.carries ?? []) {
    if (seenCarries.has(kindName)) {
      issues.push({
        rule: "EntityKind.Valid",
        path: `${label}.carries`,
        message: `Duplicate carried kind "${kindName}" in entityKind.carries`,
      });
      continue;
    }
    seenCarries.add(kindName);
    const found = findKind(kinds, kindName);
    if (found === undefined) {
      issues.push({
        rule: "EntityKind.Valid",
        path: `${label}.carries`,
        message: `EntityKind carries undeclared kind "${kindName}"`,
      });
    } else if (found.sort.kind !== "carried") {
      issues.push({
        rule: "EntityKind.Valid",
        path: `${label}.carries`,
        message: `EntityKind carries non-carried kind "${kindName}" (sort=${found.sort.kind})`,
      });
    } else {
      carriedFieldSet.add(found.sort.field);
    }
  }

  for (const namedField of entityKind.names ?? []) {
    if (!isFieldName(namedField)) {
      issues.push({
        rule: "EntityKind.Valid",
        path: `${label}.names`,
        message: `EntityKind.names entry "${namedField}" is not a valid field name`,
      });
    } else if (namedField === "id" || carriedFieldSet.has(namedField)) {
      issues.push({
        rule: "EntityKind.Valid",
        path: `${label}.names`,
        message: `EntityKind.names entry "${namedField}" overlaps "id" or a carried ownership field`,
      });
    }
  }

  if (options?.specialFields !== undefined) {
    const sfRes = validateSpecialFieldsConfig(
      kinds,
      entityKind,
      options.specialFields,
      reservedPrefix,
    );
    if (!sfRes.ok) {
      issues.push({
        rule: "SpecialFields.Valid",
        path: `${label}.specialFields`,
        message: sfRes.reason,
      });
    }
  }

  return { ok: issues.length === 0, issues };
}

/**
 * Validate a `Policy` against `Policy.define` / `Policy.defineIn` (`Policy.lean`, `Placed.lean`)
 * and `namesNoKind` (`Reach.lean`) when `kinds` is supplied.
 */
export function validatePolicyConfig(
  policy: Policy,
  options?: {
    readonly name?: string;
    readonly kinds?: Kinds;
  },
): ConfigValidationResult {
  const issues: ConfigValidationIssue[] = [];
  const path = options?.name ? `policies(${options.name})` : "policy";
  if (options?.kinds !== undefined) {
    const defRes = definePolicyIn(kindNameSet(options.kinds), policy);
    if (!defRes.ok) {
      if (defRes.error.kind === "kind") {
        issues.push({
          rule: "Policy.namesNoKind",
          path,
          message: `Policy references system kind key "$${defRes.error.name}" directly (violates Placed.Policy.defineIn / Reach.namesNoKind)`,
        });
      } else {
        issues.push({
          rule: "Policy.defineIn",
          path,
          message: `Policy failed Policy.defineIn (${defRes.error.error.kind})`,
        });
        if (!namesNoKind(options.kinds, policy)) {
          issues.push({
            rule: "Policy.namesNoKind",
            path,
            message: `Policy references an actor system kind key directly (violates Reach.namesNoKind)`,
          });
        }
      }
    }
  } else {
    const defRes = definePolicy(policy);
    if (!defRes.ok) {
      issues.push({
        rule: "Policy.defineIn",
        path,
        message: `Policy failed Policy.define (${defRes.error.kind})`,
      });
    }
  }
  return { ok: issues.length === 0, issues };
}

/**
 * Validate direct-mode special fields (when `SenecaAccess` is configured without a domain `Kinds` table).
 */
export function validateDirectSpecialFields(
  specialFields: EntitySpecialFieldsConfig,
  reservedPrefix: string = DEFAULT_PLUGIN_OPTIONS.reservedPrefix,
): ConfigValidationResult {
  const res = validateDirectSpecialFieldsConfig(specialFields, reservedPrefix);
  if (res.ok) return { ok: true, issues: [] };
  return {
    ok: false,
    issues: [{ rule: "SpecialFields.Valid", path: "specialFields", message: res.reason }],
  };
}

/**
 * Unified startup validator for a full SenecaAccess domain configuration.
 */
export function validateAccessDomainConfig(
  input: AccessConfigValidationInput,
): ConfigValidationResult {
  const issues: ConfigValidationIssue[] = [];
  const reservedPrefix = input.reservedPrefix ?? DEFAULT_PLUGIN_OPTIONS.reservedPrefix;

  const kindsRes = validateKinds(input.kinds);
  issues.push(...kindsRes.issues);

  for (let i = 0; i < (input.entityKinds?.length ?? 0); i++) {
    const entry = input.entityKinds![i]!;
    const ekRes = validateEntityKind(input.kinds, entry.entityKind, {
      name: entry.name ?? String(i),
      ...(entry.specialFields !== undefined ? { specialFields: entry.specialFields } : {}),
      reservedPrefix,
    });
    issues.push(...ekRes.issues);
  }

  for (let i = 0; i < (input.policies?.length ?? 0); i++) {
    const raw = input.policies![i]!;
    const isWrapped =
      raw !== null &&
      typeof raw === "object" &&
      "policy" in raw &&
      !("kind" in raw);
    const policy = isWrapped ? raw.policy : raw;
    const name = isWrapped ? (raw.name ?? String(i)) : String(i);
    const polRes = validatePolicyConfig(policy, {
      name,
      kinds: input.kinds,
    });
    issues.push(...polRes.issues);
  }

  return { ok: issues.length === 0, issues };
}

/**
 * Assert that a SenecaAccess domain configuration is valid, throwing an `Error` listing all issues.
 */
export function assertValidAccessConfig(input: AccessConfigValidationInput): void {
  const res = validateAccessDomainConfig(input);
  if (!res.ok) {
    const summary = res.issues
      .map((i) => `[${i.rule}${i.path ? ` @ ${i.path}` : ""}] ${i.message}`)
      .join("; ");
    throw new Error(`Invalid SenecaAccess configuration: ${summary}`);
  }
}

// --- Optional `aontu vet` CLI helper for operator configurations ---

export interface AontuKindCandidate {
  readonly placement: "carried" | "chosen" | "plain";
  readonly fillsUser: boolean;
  readonly ownsEntities: boolean;
  readonly namesPolicy: boolean;
  readonly namesBound: boolean;
  readonly desc: string;
}

/**
 * Convert a runtime `Kind` into an Aontu JSON candidate matching `$.spec.Kind` in `model/vocab.aontu`,
 * ready to be vetted with `aontu vet --at '$.spec.Kind' model/vocab.aontu <candidate.json>`.
 */
export function toAontuKindCandidate(
  kind: Kind,
  meta?: {
    readonly fillsUser?: boolean;
    readonly ownsEntities?: boolean;
    readonly namesPolicy?: boolean;
    readonly namesBound?: boolean;
    readonly desc?: string;
  },
): AontuKindCandidate {
  const placement = kind.sort.kind;
  return {
    placement,
    fillsUser: meta?.fillsUser ?? (placement === "carried" && kind.name === "user"),
    ownsEntities: meta?.ownsEntities ?? placement === "carried",
    namesPolicy: meta?.namesPolicy ?? placement === "plain",
    namesBound: meta?.namesBound ?? placement !== "plain",
    desc: meta?.desc ?? `Runtime kind "${kind.name}" (${placement}).`,
  };
}

export interface AontuVetOptions {
  /** Path to the `aontu` CLI binary (defaults to `process.env.AONTU ?? "aontu"`). */
  readonly aontuBin?: string;
  /** Path to the Aontu schema file (e.g. `model/vocab.aontu`). */
  readonly schemaFile: string;
  /** JSONPath inside `schemaFile` to vet against (defaults to `"$.spec.Kind"`). */
  readonly schemaAt?: string;
}

export interface AontuVetResult {
  readonly ok: boolean;
  readonly verdict: "valid" | "invalid" | "unavailable";
  readonly stdout: string;
  readonly stderr: string;
}

/**
 * Invoke the optional `aontu vet` CLI to vet an operator JSON candidate against `model/vocab.aontu`.
 * Uses `execFileSync` with an explicit argument array (no shell interpolation).
 */
export function vetConfigWithAontu(
  candidate: unknown,
  options: AontuVetOptions,
): AontuVetResult {
  const aontuBin = options.aontuBin ?? process.env["AONTU"] ?? "aontu";
  const schemaAt = options.schemaAt ?? "$.spec.Kind";
  const dir = mkdtempSync(join(tmpdir(), "seneca-access-vet-"));
  const candidateFile = join(dir, "candidate.json");
  try {
    writeFileSync(candidateFile, JSON.stringify(candidate, null, 2), "utf8");
    const stdout = execFileSync(
      aontuBin,
      ["vet", "--at", schemaAt, options.schemaFile, candidateFile],
      { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] },
    );
    const isValid = stdout.includes("verdict: valid");
    return { ok: isValid, verdict: isValid ? "valid" : "invalid", stdout, stderr: "" };
  } catch (err: any) {
    if (err?.code === "ENOENT") {
      return {
        ok: false,
        verdict: "unavailable",
        stdout: "",
        stderr: `aontu binary "${aontuBin}" not found on PATH`,
      };
    }
    const stdout = typeof err?.stdout === "string" ? err.stdout : "";
    const stderr = typeof err?.stderr === "string" ? err.stderr : String(err?.message ?? err);
    return { ok: false, verdict: "invalid", stdout, stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}
