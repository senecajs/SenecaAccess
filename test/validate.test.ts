import assert from "node:assert/strict";
import { resolve } from "node:path";
import test from "node:test";
import {
  AccessDeniedError,
  NO_LIMITS,
  NOTHING,
  PLAIN,
  SenecaAccess,
  assertValidAccessConfig,
  carried,
  condEquals,
  directoryOfRecords,
  excluding,
  grant,
  isEntityRefFieldName,
  isKindWellNamed,
  lookupActorMap,
  markField,
  toAontuKindCandidate,
  validateAccessDomainConfig,
  validateDirectSpecialFields,
  validateEntityKind,
  validateKinds,
  validatePolicyConfig,
  vetConfigWithAontu,
  type EntityKind,
  type Kinds,
  type SenecaLike,
  type SenecaPriorHandler,
} from "../src/index.ts";

test("Stage 9A: validateKinds enforces Kinds.WellNamed (including _id suffix), unique names, and known requires (with per-EntityKind FieldsApart)", () => {
  const good: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "team", sort: PLAIN, requires: ["org"] },
  ];
  assert.equal(validateKinds(good).ok, true);

  // Explicit `_id` suffix contract (`Key.isEntityRefFieldName` / `Pinned.Kind.WellNamed`)
  assert.equal(isEntityRefFieldName("project_id"), true);
  assert.equal(isEntityRefFieldName("org_id"), true);
  assert.equal(isEntityRefFieldName("project"), false);
  assert.equal(isEntityRefFieldName("id"), false);
  assert.equal(isEntityRefFieldName("_id"), false);
  assert.equal(isKindWellNamed({ name: "project", sort: carried("project_id") }), true);
  assert.equal(isKindWellNamed({ name: "project", sort: carried("project") }), false);
  assert.equal(isKindWellNamed({ name: "project", sort: carried("id") }), false);
  assert.equal(isKindWellNamed({ name: "project", sort: carried("_id") }), false);

  for (const badField of ["project", "org", "id", "_id"]) {
    const missingSuffix = validateKinds([{ name: "project", sort: carried(badField) }]);
    assert.equal(missingSuffix.ok, false, `Expected carried("${badField}") to fail validateKinds`);
    assert.ok(missingSuffix.issues.some((i) => i.rule === "Kinds.WellNamed"));
  }

  // Bad kind name & bad carried field name (`Pinned.Kind.WellNamed`)
  const badNames = validateKinds([
    { name: "Bad-Name!", sort: carried("BadField!") },
  ]);
  assert.equal(badNames.ok, false);
  assert.ok(badNames.issues.some((i) => i.rule === "Kinds.WellNamed"));

  // Unknown requires target
  const unknownReq = validateKinds([{ name: "project", sort: carried("project_id"), requires: ["org"] }]);
  assert.equal(unknownReq.ok, false);
  assert.ok(unknownReq.issues.some((i) => i.rule === "Kinds.RequiresKnown"));

  // Satisfiable self-requirement / mutual requires cycles are valid in `Reach.lean` (`Kinds.recordScope`)
  const selfReq = validateKinds([
    { name: "org", sort: carried("org_id"), requires: ["org"] },
  ]);
  assert.equal(selfReq.ok, true);

  // Shared ownership field across disjoint entity kinds is valid (`Saves.lean` `Kinds.FieldsApart` is per-EntityKind)
  const sharedFieldKinds: Kinds = [
    { name: "org", sort: carried("owner_id") },
    { name: "project", sort: carried("owner_id") },
  ];
  assert.equal(validateKinds(sharedFieldKinds).ok, true);
  assert.equal(validateEntityKind(sharedFieldKinds, { carries: ["org"], closed: false }).ok, true);
  assert.equal(validateEntityKind(sharedFieldKinds, { carries: ["project"], closed: false }).ok, true);
  const collidingEntity = validateEntityKind(sharedFieldKinds, {
    carries: ["org", "project"],
    closed: false,
  });
  assert.equal(collidingEntity.ok, false);
  assert.ok(collidingEntity.issues.some((i) => i.rule === "Kinds.FieldsApart"));

  // `Saves.Kinds.FieldsApart` evaluates on `entityKind.above` (which clears `recordOf`)
  const collidingRecordOf = validateEntityKind(sharedFieldKinds, {
    recordOf: "org",
    carries: ["org", "project"],
    closed: false,
  });
  assert.equal(collidingRecordOf.ok, false);
  assert.ok(collidingRecordOf.issues.some((i) => i.rule === "Kinds.FieldsApart"));

  const validRecordOf = validateEntityKind(good, {
    recordOf: "org",
    carries: ["project"],
    closed: false,
  });
  assert.equal(validRecordOf.ok, true);
});

test("Stage 9A: validateEntityKind enforces _id on names, Helper.Independent, Helper.DisjointFromSave, FlagHelper, Mirror.WellNamed, and reservedPrefix", () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "role", sort: PLAIN },
  ];
  const taskKind: EntityKind = { carries: ["org", "project"], closed: false };

  const valid = validateEntityKind(kinds, taskKind, {
    name: "task",
    specialFields: {
      helpers: [
        {
          name: "_sa_org_project",
          fields: ["org_id", "project_id"],
          injective: true,
          token: ([o, p]) => `${String(o)}#${String(p)}`,
        },
      ],
      flags: [
        {
          name: "_sa_not_secret",
          flagValue: true,
          absentValue: false,
          predicate: { kind: "not", inner: condEquals("classification", "secret") },
        },
      ],
      mirrors: [
        {
          field: "_sa_org_plan",
          record: "org",
          sourceField: "plan",
        },
      ],
    },
  });
  assert.equal(valid.ok, true);

  // `EntityKind.names` entries must be entity reference fields ending with `_id`
  assert.equal(
    validateEntityKind(kinds, { carries: ["org"], names: ["policy_id", "bound_id"], closed: false }).ok,
    true,
  );
  const badNamingField = validateEntityKind(kinds, {
    carries: ["org"],
    names: ["policy"],
    closed: false,
  });
  assert.equal(badNamingField.ok, false);
  assert.ok(badNamingField.issues.some((i) => i.rule === "EntityKind.Valid"));

  // Violates reservedPrefix (`_sa_`)
  const badPrefix = validateEntityKind(kinds, taskKind, {
    name: "task",
    specialFields: {
      helpers: [
        {
          name: "org_project",
          fields: ["org_id", "project_id"],
          token: ([o, p]) => `${String(o)}#${String(p)}`,
        },
      ],
    },
  });
  assert.equal(badPrefix.ok, false);
  assert.ok(badPrefix.issues.some((i) => i.rule === "SpecialFields.Valid"));

  // Violates `Helper.Independent` (helper 2 reads output of helper 1)
  const dependent = validateEntityKind(kinds, taskKind, {
    name: "task",
    specialFields: {
      helpers: [
        { name: "_sa_h1", fields: ["org_id"], token: ([o]) => o },
        { name: "_sa_h2", fields: ["_sa_h1"], token: ([h]) => h },
      ],
    },
  });
  assert.equal(dependent.ok, false);
  assert.ok(dependent.issues.some((i) => i.message.includes("Helper.Independent")));

  // Violates `Helper.DisjointFromSave` (writes into `names` field)
  const namingKind: EntityKind = { carries: ["org"], names: ["_sa_policy_id"], closed: false };
  const overlapsSave = validateEntityKind(kinds, namingKind, {
    name: "named",
    specialFields: {
      helpers: [{ name: "_sa_policy_id", fields: ["org_id"], token: ([o]) => o }],
    },
  });
  assert.equal(overlapsSave.ok, false);
  assert.ok(overlapsSave.issues.some((i) => i.rule === "SpecialFields.Valid"));

  // Violates `Mirror.WellNamed` (invalid record/sourceField name)
  const badMirror = validateEntityKind(kinds, taskKind, {
    name: "task",
    specialFields: {
      mirrors: [{ field: "_sa_org_plan", record: "@org", sourceField: "plan" }],
    },
  });
  assert.equal(badMirror.ok, false);
  assert.ok(badMirror.issues.some((i) => i.rule === "SpecialFields.Valid"));

  // Non-carried kind in `carries`
  const badCarry = validateEntityKind(kinds, { carries: ["role"], closed: false });
  assert.equal(badCarry.ok, false);
  assert.ok(badCarry.issues.some((i) => i.rule === "EntityKind.Valid"));

  // Direct-mode special fields validation
  assert.equal(
    validateDirectSpecialFields({
      helpers: [{ name: "_sa_pair", fields: ["org_id", "project_id"], token: ([o, p]) => `${String(o)}#${String(p)}` }],
    }).ok,
    true,
  );
  assert.equal(
    validateDirectSpecialFields({
      helpers: [{ name: "bad_prefix", fields: ["org_id"], token: ([o]) => o }],
    }).ok,
    false,
  );
});

test("Stage 9A: validatePolicyConfig enforces Policy.defineIn and Reach.namesNoKind", () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "role", sort: PLAIN },
  ];

  const goodPol = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"]]]),
    [[[markField("classification"), "secret"]]],
  );
  assert.equal(validatePolicyConfig(goodPol, { kinds }).ok, true);

  // Undefinable / invalid key (`@` with invalid field name)
  const badKeyPol = grant([[["@BAD FIELD!", "x"]]]);
  const badKeyRes = validatePolicyConfig(badKeyPol, { kinds });
  assert.equal(badKeyRes.ok, false);
  assert.ok(badKeyRes.issues.some((i) => i.rule === "Policy.defineIn"));

  // Policy directly naming a system actor kind key (`$org`, violating `Placed.Policy.defineIn` / `Reach.namesNoKind`)
  const namesKindPol = grant([[["$org", "acme"]]]);
  const namesKindRes = validatePolicyConfig(namesKindPol, { kinds });
  assert.equal(namesKindRes.ok, false);
  assert.ok(namesKindRes.issues.some((i) => i.rule === "Policy.namesNoKind"));
});

test("Stage 9A: validateAccessDomainConfig, assertValidAccessConfig, and SenecaAccess validateOnInit hook", async () => {
  const sharedKinds: Kinds = [
    { name: "org", sort: carried("shared_id") },
    { name: "project", sort: carried("shared_id") },
  ];
  assert.throws(
    () =>
      assertValidAccessConfig({
        kinds: sharedKinds,
        entityKinds: [{ name: "task", entityKind: { carries: ["org", "project"], closed: false } }],
      }),
    /Invalid SenecaAccess configuration:.*Kinds\.FieldsApart/,
  );

  // Helper to invoke `init:seneca-access` on a fake Seneca
  const runInit = async (opts: Parameters<typeof SenecaAccess>[0]): Promise<Error | null> => {
    let initHandler: SenecaPriorHandler | undefined;
    const fake: SenecaLike = {
      add(pat, fn) {
        if (typeof pat === "object" && pat !== null && pat["init"] === "seneca-access") {
          initHandler = fn;
        }
        return this;
      },
      prior() {},
    };
    SenecaAccess.call(fake, opts);
    assert.ok(initHandler !== undefined);
    return await new Promise<Error | null>((resolveCb) => {
      initHandler!.call(fake, { init: "seneca-access" }, (err) => resolveCb(err));
    });
  };

  // Colliding entity kind fails `validateOnInit`
  const initErr = await runInit({
    validateOnInit: true,
    validateEntityKinds: [{ name: "task", entityKind: { carries: ["org", "project"], closed: false } }],
    domain: {
      directory: directoryOfRecords(sharedKinds, lookupActorMap([]), []),
      kinds: sharedKinds,
      entityKindFor: () => undefined,
      ownedFor: () => () => NOTHING,
      limits: NO_LIMITS,
    },
  });
  assert.ok(initErr instanceof AccessDeniedError);
  assert.equal(initErr.code, "invalid_access_config");

  // Invalid effective system policy (`dom.limits.system` or fallback `opts.systemPolicy`) fails `validateOnInit` in domain mode
  const goodKinds: Kinds = [{ name: "org", sort: carried("org_id") }];
  const badSysErr = await runInit({
    validateOnInit: true,
    systemPolicy: grant([[["@BAD FIELD!", "x"]]]),
    domain: {
      directory: directoryOfRecords(goodKinds, lookupActorMap([]), []),
      kinds: goodKinds,
      entityKindFor: () => undefined,
      ownedFor: () => () => NOTHING,
    },
  });
  assert.ok(badSysErr instanceof AccessDeniedError);
  assert.equal(badSysErr.code, "invalid_access_config");
  assert.match(badSysErr.message, /Policy\.defineIn/);

  const badLimitsSysErr = await runInit({
    validateOnInit: true,
    domain: {
      directory: directoryOfRecords(goodKinds, lookupActorMap([]), []),
      kinds: goodKinds,
      entityKindFor: () => undefined,
      ownedFor: () => () => NOTHING,
      limits: { ...NO_LIMITS, system: grant([[["$org", "acme"]]]) },
    },
  });
  assert.ok(badLimitsSysErr instanceof AccessDeniedError);
  assert.equal(badLimitsSysErr.code, "invalid_access_config");
  assert.match(badLimitsSysErr.message, /Policy\.namesNoKind/);

  // Valid config passes both `validateAccessDomainConfig` and `init:seneca-access` cleanly!
  assert.equal(
    validateAccessDomainConfig({
      kinds: goodKinds,
      entityKinds: [{ name: "task", entityKind: { carries: ["org"], closed: false } }],
      policies: [{ name: "reader", policy: grant([[["sys", "entity"], ["cmd", "load"]]]) }],
    }).ok,
    true,
  );
  const okErr = await runInit({
    validateOnInit: true,
    validateEntityKinds: [{ name: "task", entityKind: { carries: ["org"], closed: false } }],
    validatePolicies: [{ name: "reader", policy: grant([[["sys", "entity"], ["cmd", "load"]]]) }],
    domain: {
      directory: directoryOfRecords(goodKinds, lookupActorMap([]), []),
      kinds: goodKinds,
      entityKindFor: () => undefined,
      ownedFor: () => () => NOTHING,
      limits: { ...NO_LIMITS, system: grant([[]]) },
    },
  });
  assert.equal(okErr, null);
});

test("Stage 9A: toAontuKindCandidate produces $.spec.Kind JSON vetted by aontu vet", (t) => {
  const orgCandidate = toAontuKindCandidate(
    { name: "org", sort: carried("org_id") },
    { desc: "Organisation carried on entities." },
  );
  assert.deepEqual(orgCandidate, {
    placement: "carried",
    fillsUser: false,
    ownsEntities: true,
    namesPolicy: false,
    namesBound: true,
    desc: "Organisation carried on entities.",
  });

  const badPlainCandidate = toAontuKindCandidate(
    { name: "team", sort: PLAIN },
    { ownsEntities: true, fillsUser: true, desc: "Illegal plain kind." },
  );

  const schemaFile = resolve(process.cwd(), "model/vocab.aontu");
  const goodVet = vetConfigWithAontu(orgCandidate, { schemaFile });
  if (goodVet.verdict === "unavailable") {
    t.skip("aontu CLI not on PATH in this environment");
    return;
  }
  assert.equal(goodVet.ok, true, `expected valid verdict, got: ${goodVet.stdout} ${goodVet.stderr}`);
  const badVet = vetConfigWithAontu(badPlainCandidate, { schemaFile });
  assert.equal(badVet.ok, false);
  assert.equal(badVet.verdict, "invalid");
});
