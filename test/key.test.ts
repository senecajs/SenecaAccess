import test from "node:test";
import assert from "node:assert/strict";
import {
  STAR,
  actorFacts,
  checkNames,
  checkedFacts,
  derivedFacts,
  entityFacts,
  isFieldName,
  isPolicyKey,
  markRecord,
  parseKey,
  permits,
  queryOf,
  readQuery,
  recordFacts,
  renderKey,
  requestFacts,
  sourceOf,
  systemFacts,
} from "../src/index.ts";

test("strict patrun@11 value reading and typed permission matching (Examples.lean)", () => {
  const q1 = queryOf([
    ["cmd", "load"],
    ["cmd", "save"],
  ]);
  assert.equal(q1.get("name"), undefined);
  assert.equal(q1.get("cmd"), "load");

  const typed = queryOf([
    ["id", 7],
    ["ok", true],
  ]);
  assert.equal(permits([[["id", 7], ["ok", true]]], typed), true);
  assert.equal(permits([[["id", "7"]]], typed), false);
  assert.equal(permits([[["ok", "true"]]], typed), false);
  assert.equal(permits([[["id", 7]]], queryOf([["id", "7"]])), false);
  assert.equal(permits([[["id", 7.0]]], queryOf([["id", 7]])), true);
  assert.equal(permits([[["id", STAR], ["ok", STAR]]], typed), true);

  // readQuery ignores null, NaN, Infinity, objects, arrays, and non-plain objects.
  const qObj = readQuery({
    a: "ok",
    b: 42,
    c: false,
    d: null,
    e: Number.NaN,
    f: Number.POSITIVE_INFINITY,
    g: { nested: 1 },
    h: [1, 2],
  });
  assert.deepEqual([...qObj.entries()], [
    ["a", "ok"],
    ["b", 42],
    ["c", false],
  ]);
  class Custom {
    x = 1;
  }
  assert.equal(readQuery(new Custom()).size, 0);
  assert.equal(readQuery([1, 2]).size, 0);

  // Non-enumerable own scalar properties MUST be included per Query.lean.
  const withHidden: Record<string, unknown> = { cmd: "run" };
  Object.defineProperty(withHidden, "blocked", { value: true, enumerable: false });
  assert.equal(readQuery(withHidden).get("blocked"), true);
});

test("core permission rule and wildcard star (Examples.lean)", () => {
  const alice = [
    [
      ["sys", "entity"],
      ["cmd", "load"],
    ],
    [
      ["sys", "entity"],
      ["cmd", "save"],
      ["name", "note"],
    ],
  ] as const;
  const root = [[]] as const;
  const mallory = [] as const;
  const anyName = [
    [
      ["sys", "entity"],
      ["cmd", "load"],
      ["name", STAR],
    ],
  ] as const;

  assert.equal(permits(alice, queryOf([["sys", "entity"], ["cmd", "load"]])), true);
  assert.equal(
    permits(alice, queryOf([["name", "order"], ["cmd", "load"], ["sys", "entity"]])),
    true,
  );
  assert.equal(
    permits(alice, queryOf([["sys", "entity"], ["cmd", "save"], ["name", "order"]])),
    false,
  );
  assert.equal(permits(alice, queryOf([["sys", "entity"], ["cmd", "LOAD"]])), false);
  assert.equal(permits(root, queryOf([])), true);
  assert.equal(permits(mallory, queryOf([])), false);
  assert.equal(
    permits(anyName, queryOf([["sys", "entity"], ["cmd", "load"], ["name", "note"]])),
    true,
  );
  assert.equal(permits(anyName, queryOf([["sys", "entity"], ["cmd", "load"]])), false);
  assert.equal(
    permits(anyName, queryOf([["sys", "entity"], ["cmd", "load"], ["name", "*"]])),
    true,
  );
  assert.equal(
    permits(alice, queryOf([["sys", "entity"], ["cmd", "save"], ["name", "*"]])),
    false,
  );
});

test("keys, round-trip parse/render, fact marking, and 7 NameError checks (EntityExamples.lean)", () => {
  assert.equal(sourceOf("cmd"), "message");
  assert.equal(sourceOf("@owner"), "stored");
  assert.equal(sourceOf("@actor.user"), "stored");
  assert.equal(sourceOf("%member"), "derived");
  assert.equal(sourceOf("$sign_in"), "system");

  for (const k of ["cmd", "@owner", "@actor.user", "@org.", "%member", "$sign_in"]) {
    assert.equal(renderKey(parseKey(k)), k);
  }

  assert.equal(isFieldName("owner"), true);
  assert.equal(isFieldName("_sa_org_project"), true);
  assert.equal(isFieldName("_not_conf"), true);
  assert.equal(isFieldName(""), false);
  assert.equal(isFieldName("_"), false);
  assert.equal(isFieldName("__proto__"), false);
  assert.equal(isFieldName("_1"), false);
  assert.equal(isPolicyKey("@owner"), true);
  assert.equal(isPolicyKey("@_sa_org_project"), true);
  assert.equal(isPolicyKey("@org.plan"), true);
  assert.equal(isPolicyKey("$sign_in"), true);
  assert.equal(isPolicyKey("@__proto__"), false);
  assert.equal(isPolicyKey("userId"), false);
  assert.equal(isPolicyKey("@org.owner.name"), false);
  assert.equal(isPolicyKey("@org."), false);
  assert.equal(markRecord("org"), "@org.");

  assert.deepEqual(entityFacts([["owner", "alice"], ["version", 3]]), [
    ["@owner", "alice"],
    ["@version", 3],
  ]);
  assert.deepEqual(recordFacts("actor", [["two_factor", true]]), [
    ["@actor.two_factor", true],
  ]);
  assert.deepEqual(derivedFacts([["member", true]]), [["%member", true]]);
  assert.deepEqual(systemFacts([["sign_in", "sso"]]), [["$sign_in", "sso"]]);
  assert.deepEqual(actorFacts([["user", "alice"]]), [["@actor.user", "alice"]]);

  assert.deepEqual(
    requestFacts([["sign_in", "sso"]], [["user", "alice"]]),
    [
      ["$sign_in", "sso"],
      ["@actor.user", "alice"],
    ],
  );
  assert.deepEqual(
    checkedFacts(
      [["owner", "bob"], ["org", "acme"]],
      [["org", [["plan", "team"]]]],
      [["member", true]],
    ),
    [
      ["@owner", "bob"],
      ["@org", "acme"],
      ["@org.", true],
      ["@org.plan", "team"],
      ["%member", true],
    ],
  );
  assert.deepEqual(
    checkedFacts([["owner", "bob"]], [["org", []]], []),
    [
      ["@owner", "bob"],
      ["@org.", true],
    ],
  );

  // All 7 NameError cases
  assert.equal(
    checkNames([["user", "a"]], [["org", "acme"]], [["org", [["plan", "pro"]]]], [["member", true]]),
    undefined,
  );
  assert.deepEqual(checkNames([], [["badField", 1]], [], []), { kind: "field", name: "badField" });
  assert.deepEqual(checkNames([], [], [["BadRec", []]], []), { kind: "record", name: "BadRec" });
  assert.deepEqual(checkNames([], [], [["actor", []]], []), { kind: "actor" });
  assert.deepEqual(
    checkNames([], [], [["org", []], ["org", []]], []),
    { kind: "twice", name: "org" },
  );
  assert.deepEqual(
    checkNames([], [], [["org", [["BadKey", 1]]]], []),
    { kind: "recordField", record: "org", name: "BadKey" },
  );
  assert.deepEqual(
    checkNames([["BadActor", 1]], [], [], []),
    { kind: "actorField", name: "BadActor" },
  );
  assert.deepEqual(
    checkNames([], [], [], [["BadDerived", true]]),
    { kind: "derived", name: "BadDerived" },
  );
});
