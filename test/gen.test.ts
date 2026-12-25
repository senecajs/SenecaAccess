import test from "node:test";
import assert from "node:assert/strict";
import {
  ACCESS_KEY_RE,
  BOUND_SORTS,
  DEFAULT_PLUGIN_OPTIONS,
  DEFAULT_SWITCHES,
  FIELD_NAME_RE,
  FORBIDDEN_ACTOR_ID,
  INVARIANTS,
  LOAD_REFUSAL_CONTRACT,
  MINIMAL_STORE_ABILITIES,
  NAME_RE,
  OPERATIONS,
  OPTIMISATION_MANIFEST,
  ORIGINS,
  PIPELINE_READ_SEQUENCE,
  PIPELINE_WRITE_SEQUENCE,
  PLUGIN_CONTRACT,
  RESERVED_PREFIX_DEFAULT,
  RESERVED_PREFIX_RE,
  SOURCES,
  STORE_ABILITIES,
  STORE_PROFILES,
  TRACKER_ENTITIES,
  TRACKER_SCENARIOS,
} from "../src/index.ts";

test("generated vocab marks and refusal contracts match spec & rulings", () => {
  assert.equal(SOURCES.message.mark, "");
  assert.equal(SOURCES.stored.mark, "@");
  assert.equal(SOURCES.derived.mark, "%");
  assert.equal(SOURCES.system.mark, "$");
  assert.equal(SOURCES.message.senderSupplied, true);
  assert.equal(SOURCES.stored.senderSupplied, false);

  assert.equal(OPERATIONS.load.refusal, "return_null");
  assert.equal(LOAD_REFUSAL_CONTRACT, "return_null");
  assert.equal(RESERVED_PREFIX_DEFAULT, "_sa_");
  assert.equal(FORBIDDEN_ACTOR_ID, "*");

  assert.equal(ORIGINS.identified.checkedByPolicy, true);
  assert.equal(ORIGINS.identified.checkedByBounds, true);
  assert.equal(ORIGINS.system.checkedByPolicy, true);
  assert.equal(ORIGINS.system.checkedByBounds, false);
  assert.equal(ORIGINS.outside.alwaysRefused, true);

  assert.equal(BOUND_SORTS.credential.barsClosedKinds, true);
  assert.equal(BOUND_SORTS.place.restrictsOnly, true);
});

test("generated key grammar regexes match Key.lean", () => {
  assert.equal(FIELD_NAME_RE.test("org"), true);
  assert.equal(FIELD_NAME_RE.test("two_factor"), true);
  assert.equal(FIELD_NAME_RE.test("_sa_org_project"), true);
  assert.equal(FIELD_NAME_RE.test("_not_conf"), true);
  assert.equal(FIELD_NAME_RE.test(""), false);
  assert.equal(FIELD_NAME_RE.test("_"), false);
  assert.equal(FIELD_NAME_RE.test("__proto__"), false);
  assert.equal(FIELD_NAME_RE.test("_1"), false);
  assert.equal(FIELD_NAME_RE.test("userId"), false);
  assert.equal(FIELD_NAME_RE.test("org.plan"), false);

  assert.equal(NAME_RE.test("org.plan"), true);
  assert.equal(NAME_RE.test("_sa_org.plan"), true);
  assert.equal(NAME_RE.test("__bad.plan"), false);
  assert.equal(NAME_RE.test("User"), false);

  assert.equal(ACCESS_KEY_RE.test("@org.plan"), true);
  assert.equal(ACCESS_KEY_RE.test("@_sa_org_project"), true);
  assert.equal(ACCESS_KEY_RE.test("%member"), true);
  assert.equal(ACCESS_KEY_RE.test("$sign_in"), true);
  assert.equal(ACCESS_KEY_RE.test("@__proto__"), false);
  assert.equal(ACCESS_KEY_RE.test("!bad"), false);

  assert.equal(RESERVED_PREFIX_RE.test("_sa_"), true);
  assert.equal(RESERVED_PREFIX_RE.test("sa_"), true);
  assert.equal(RESERVED_PREFIX_RE.test("BAD_"), false);
});

test("generated plugin contract, optimisations, stores, and scenarios are complete", () => {
  assert.equal(PLUGIN_CONTRACT.name, "seneca-access");
  assert.equal(PLUGIN_CONTRACT.customLocalAdaptersAllowed, false);
  assert.equal(DEFAULT_PLUGIN_OPTIONS.fastPath, true);
  assert.equal(Object.keys(DEFAULT_SWITCHES).length, 7);
  assert.equal(Object.keys(STORE_ABILITIES).length, 6);
  assert.deepEqual(MINIMAL_STORE_ABILITIES, []);

  assert.equal(PIPELINE_READ_SEQUENCE[0], "inwardGuard");
  assert.equal(PIPELINE_READ_SEQUENCE.at(-1), "plainCheckFilter");
  assert.equal(PIPELINE_WRITE_SEQUENCE.at(-1), "saveHelperStamp");

  assert.equal(Object.keys(OPTIMISATION_MANIFEST).length, 7);
  for (const opt of Object.values(OPTIMISATION_MANIFEST)) {
    assert.equal(opt.plainFallback, true);
    assert.ok(Object.keys(opt.theorems).length >= 1);
  }
  assert.equal(INVARIANTS.noCustomLocalAdapters.enforcedBy, "aontu_model");

  assert.equal(STORE_PROFILES.postgresStore.sqlThreeValuedNull, true);
  assert.ok(STORE_PROFILES.dynamoStore.abilities.includes("keyed"));
  assert.equal(TRACKER_ENTITIES.note.closed, true);
  assert.equal(TRACKER_ENTITIES.task.closed, false);
  assert.equal(Object.keys(TRACKER_SCENARIOS).length, 5);
});
