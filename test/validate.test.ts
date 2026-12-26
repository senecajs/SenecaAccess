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

test("Stage 9A: validateKinds enforces Kinds.WellNamed, unique names, acyclic requires, and Kinds.FieldsApart", () => {
  const good: Kinds = [
    { name: "org", sort: carried("org") },
    { name: "project", sort: carried("project"), requires: ["org"] },
    { name: "team", sort: PLAIN, requires: ["org"] },
  ];
  assert.equal(validateKinds(good).ok, true);

  // Bad kind name & bad carried field name (`Pinned.Kind.WellNamed`)
  const badNames = validateKinds([
    { name: "Bad-Name!", sort: carried("BadField!") },
  ]);
  assert.equal(badNames.ok, false);
  assert.ok(badNames.issues.some((i) => i.rule === "Kinds.WellNamed"));

  // Duplicate carried field (`Saves.Kinds.FieldsApart`)
  const dupField = validateKinds([
    { name: "org", sort: carried("tenant") },
    { name: "dept", sort: carried("tenant") },
  ]);
  assert.equal(dupField.ok, false);
  assert.ok(dupField.issues.some((i) => i.rule === "Kinds.FieldsApart"));

  // Reserved `"id"` carried field
  const idField = validateKinds([{ name: "org", sort: carried("id") }]);
  assert.equal(idField.ok, false);
  assert.ok(idField.issues.some((i) => i.rule === "Kinds.FieldsApart"));

  // Unknown requires target
  const unknownReq = validateKinds([{ name: "project", sort: carried("project"), requires: ["org"] }]);
  assert.equal(unknownReq.ok, false);
  assert.ok(unknownReq.issues.some((i) => i.rule === "Kinds.RequiresKnown"));

  // Cyclic requires graph
  const cyclic = validateKinds([
    { name: "a", sort: PLAIN, requires: ["b"] },
    { name: "b", sort: PLAIN, requires: ["a"] },
  ]);
  assert.equal(cyclic.ok, false);
  assert.ok(cyclic.issues.some((i) => i.rule === "Kinds.RequiresAcyclic"));
});

test("Stage 9A: validateEntityKind enforces Helper.Independent, Helper.DisjointFromSave, FlagHelper, Mirror.WellNamed, and reservedPrefix", () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org") },
    { name: "project", sort: carried("project"), requires: ["org"] },
    { name: "role", sort: PLAIN },
  ];
  const taskKind: EntityKind = { carries: ["org", "project"], closed: false };

  const valid = validateEntityKind(kinds, taskKind, {
    name: "task",
    specialFields: {
      helpers: [
        {
          name: "_sa_org_project",
          fields: ["org", "project"],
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

  // Violates reservedPrefix (`_sa_`)
  const badPrefix = validateEntityKind(kinds, taskKind, {
    name: "task",
    specialFields: {
      helpers: [
        {
          name: "org_project",
          fields: ["org", "project"],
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
        { name: "_sa_h1", fields: ["org"], token: ([o]) => o },
        { name: "_sa_h2", fields: ["_sa_h1"], token: ([h]) => h },
      ],
    },
  });
  assert.equal(dependent.ok, false);
  assert.ok(dependent.issues.some((i) => i.message.includes("Helper.Independent")));

  // Violates `Helper.DisjointFromSave` (writes into `names` field)
  const namingKind: EntityKind = { carries: ["org"], names: ["_sa_policy_ref"], closed: false };
  const overlapsSave = validateEntityKind(kinds, namingKind, {
    name: "named",
    specialFields: {
      helpers: [{ name: "_sa_policy_ref", fields: ["org"], token: ([o]) => o }],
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
      helpers: [{ name: "_sa_pair", fields: ["org", "project"], token: ([o, p]) => `${String(o)}#${String(p)}` }],
    }).ok,
    true,
  );
  assert.equal(
    validateDirectSpecialFields({
      helpers: [{ name: "bad_prefix", fields: ["org"], token: ([o]) => o }],
    }).ok,
    false,
  );
});

test("Stage 9A: validatePolicyConfig enforces Policy.defineIn and Reach.namesNoKind", () => {
  const kinds: Kinds = [
    { name: "org", sort: carried("org") },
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
  const badKinds: Kinds = [
    { name: "org", sort: carried("shared") },
    { name: "project", sort: carried("shared") },
  ];
  assert.throws(
    () => assertValidAccessConfig({ kinds: badKinds }),
    /Invalid SenecaAccess configuration:.*Kinds\.FieldsApart/,
  );

  // Invoke `init:seneca-access` on a fake Seneca with `validateOnInit: true`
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

  SenecaAccess.call(fake, {
    validateOnInit: true,
    domain: {
      directory: directoryOfRecords(badKinds, lookupActorMap([]), []),
      kinds: badKinds,
      entityKindFor: () => undefined,
      ownedFor: () => () => NOTHING,
      limits: NO_LIMITS,
    },
  });

  assert.ok(initHandler !== undefined);
  const initErr = await new Promise<Error | null>((resolveCb) => {
    initHandler!.call(fake, { init: "seneca-access" }, (err) => resolveCb(err));
  });
  assert.ok(initErr instanceof AccessDeniedError);
  assert.equal(initErr.code, "invalid_access_config");

  // Valid config passes `init:seneca-access` cleanly!
  const goodKinds: Kinds = [{ name: "org", sort: carried("org") }];
  const goodRes = validateAccessDomainConfig({
    kinds: goodKinds,
    entityKinds: [{ name: "task", entityKind: { carries: ["org"], closed: false } }],
    policies: [{ name: "reader", policy: grant([[["sys", "entity"], ["cmd", "load"]]]) }],
  });
  assert.equal(goodRes.ok, true);
});

test("Stage 9A: toAontuKindCandidate produces $.spec.Kind JSON vetted by aontu vet", (t) => {
  const orgCandidate = toAontuKindCandidate(
    { name: "org", sort: carried("org") },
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
