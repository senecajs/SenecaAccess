import test from "node:test";
import assert from "node:assert/strict";
import {
  OPEN,
  STAR,
  allows,
  allowsEntity,
  allowsMessage,
  allowsOperation,
  both,
  buildStoredPolicy,
  checkEntity,
  checkMessage,
  clauses,
  definePolicy,
  definePolicyIn,
  excluding,
  fixed,
  gather,
  grant,
  joinPattern,
  queryOf,
  union,
  visible,
} from "../src/index.ts";

test("Policy grant, union, excluding, and clauses (Examples.lean)", () => {
  const editing = [
    [["sys", "entity"], ["cmd", "load"]],
    [["sys", "entity"], ["cmd", "save"]],
  ] as const;
  const root = [[]] as const;
  const auditLog = [[["name", "audit"]]] as const;

  const editor = excluding(grant(editing), auditLog);
  const admin = grant(root);
  const editorAndAdmin = union(editor, admin);
  const guarded = excluding(editorAndAdmin, [[["name", "audit"], ["cmd", "remove"]]]);
  const unflagged = excluding(grant([[["sys", "entity"], ["cmd", "save"]]]), [
    [["private", STAR]],
  ]);

  assert.equal(allows(editor, queryOf([["sys", "entity"], ["cmd", "save"], ["name", "note"]])), true);
  assert.equal(allows(editor, queryOf([["sys", "entity"], ["cmd", "save"], ["name", "audit"]])), false);
  assert.equal(allows(editorAndAdmin, queryOf([["sys", "entity"], ["cmd", "save"], ["name", "audit"]])), true);
  assert.equal(allows(guarded, queryOf([["sys", "entity"], ["cmd", "remove"], ["name", "audit"]])), false);
  assert.equal(allows(guarded, queryOf([["sys", "entity"], ["cmd", "save"], ["name", "audit"]])), true);
  assert.equal(allows(guarded, queryOf([["sys", "entity"], ["cmd", "remove"], ["name", "note"]])), true);

  assert.equal(clauses(guarded).length, 2);
  assert.equal(allows(unflagged, queryOf([["sys", "entity"], ["cmd", "save"], ["name", "note"]])), true);
  assert.equal(allows(unflagged, queryOf([["sys", "entity"], ["cmd", "save"], ["private", "yes"]])), false);
  assert.equal(allows(unflagged, queryOf([["sys", "entity"], ["cmd", "save"], ["private", ""]])), false);
});

test("Policy.define, Policy.defineIn, joinPattern, and Policy.both (EntityExamples.lean)", () => {
  const good = grant([[["$sign_in", "sso"]]]);
  assert.equal(definePolicy(good).ok, true);
  assert.deepEqual(definePolicy(grant([[["@org.", true]]])), {
    ok: false,
    error: { kind: "key", key: "@org." },
  });
  assert.deepEqual(definePolicy(grant([[["@org", "acme"]], [["userId", "u1"]]])), {
    ok: false,
    error: { kind: "key", key: "userId" },
  });
  assert.deepEqual(
    definePolicy(excluding(grant([[["@owner", "alice"]]]), [[["@org.owner.name", "x"]]])),
    { ok: false, error: { kind: "key", key: "@org.owner.name" } },
  );
  assert.deepEqual(definePolicy(grant([[["@org", "acme"], ["@org", "zeta"]]])), {
    ok: false,
    error: { kind: "twice", key: "@org" },
  });
  assert.deepEqual(
    definePolicyIn(new Set(["org", "project"]), grant([[["$org", "acme"]]])),
    { ok: false, error: { kind: "kind", name: "org" } },
  );

  assert.deepEqual(
    joinPattern([["cmd", "load"], ["@org", STAR]], [["@org", "acme"], ["cmd", "load"]]),
    [["cmd", "load"], ["@org", "acme"]],
  );
  assert.equal(
    joinPattern([["cmd", "load"], ["@org", "acme"]], [["@org", "zeta"]]),
    undefined,
  );

  // Policy.both agrees with conjunction
  const p1 = excluding(grant([[["cmd", "load"], ["@org", "acme"]]]), [[["@archived", true]]]);
  const p2 = grant([[["cmd", "load"], ["@project", "p1"]]]);
  const inter = both(p1, p2);
  const qAllowed = queryOf([["cmd", "load"], ["@org", "acme"], ["@project", "p1"]]);
  const qArchived = queryOf([["cmd", "load"], ["@org", "acme"], ["@project", "p1"], ["@archived", true]]);
  const qOtherProj = queryOf([["cmd", "load"], ["@org", "acme"], ["@project", "p2"]]);
  assert.equal(allows(inter, qAllowed), true);
  assert.equal(allows(inter, qArchived), false);
  assert.equal(allows(inter, qOtherProj), false);
});

test("Entity check fail-closed exclusions, message checks, operations, and visible (EntityExamples.lean)", () => {
  const reading = queryOf([["sys", "entity"], ["cmd", "load"], ["name", "note"]]);
  const saving = queryOf([["sys", "entity"], ["cmd", "save"], ["name", "note"]]);
  const alice = queryOf([["@actor.user", "alice"]]);
  const own = queryOf([["@id", "n1"], ["@owner", "alice"], ["@org", "acme"]]);
  const colleague = queryOf([["@id", "n2"], ["@owner", "bob"], ["@org", "acme"]]);
  const outside = queryOf([["@id", "n3"], ["@owner", "carol"], ["@org", "zeta"]]);

  const policy = grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "note"], ["@org", "acme"]],
    [["sys", "entity"], ["cmd", "save"], ["name", "note"], ["@owner", "alice"]],
  ]);

  // Fail-closed exclusion on left-out derived value (%checked):
  // Allows(gather) is true, but AllowsEntity is false when %checked is omitted,
  // and true once %checked=false is supplied.
  const exclDerived = excluding(policy, [[["%checked", true], ["%checked", false]]]);
  assert.equal(allows(exclDerived, gather(reading, alice, own)), true);
  assert.equal(allowsEntity(exclDerived, reading, alice, own), false);
  assert.equal(
    allowsEntity(exclDerived, reading, alice, queryOf([["@org", "acme"], ["%checked", false]])),
    true,
  );

  // Message cannot spoof marked facts (@org, $sign_in)
  const spoofedMsg = queryOf([["sys", "entity"], ["cmd", "load"], ["name", "note"], ["@org", "acme"]]);
  assert.equal(allowsEntity(policy, spoofedMsg, alice, outside), false);

  // Operations: load, create, update (both sides!), remove, and list visibility
  assert.equal(allowsOperation(policy, reading, alice, { kind: "load", stored: own }), true);
  assert.equal(allowsOperation(policy, reading, alice, { kind: "load", stored: outside }), false);
  assert.equal(allowsOperation(policy, saving, alice, { kind: "update", stored: own, written: colleague }), false);
  assert.equal(allowsOperation(policy, saving, alice, { kind: "update", stored: colleague, written: own }), false);
  assert.equal(allowsOperation(policy, saving, alice, { kind: "update", stored: own, written: own }), true);

  const vis = visible(policy, reading, alice, [own, colleague, outside]);
  assert.deepEqual(vis.map((e) => e.get("@id")), ["n1", "n2"]);

  // checkEntity reports NameError before checking policy
  assert.deepEqual(
    checkEntity(policy, reading, [], [["user", "alice"]], [["BadField", 1]], [], []),
    { ok: false, error: { kind: "field", name: "BadField" } },
  );
  assert.deepEqual(
    checkEntity(policy, reading, [], [["user", "alice"]], [["org", "acme"]], [], []),
    { ok: true, value: true },
  );

  // Message check: unfilled system value in exclusion does NOT fail closed (Message.lean)
  const msgPolicy = excluding(grant([[["role", "report"], ["cmd", "run"]]]), [[["$maintenance", true]]]);
  const msg = queryOf([["role", "report"], ["cmd", "run"]]);
  assert.equal(allowsMessage(msgPolicy, msg, queryOf([])), true);
  assert.equal(allowsMessage(msgPolicy, msg, queryOf([["$maintenance", true]])), false);
  assert.deepEqual(checkMessage(msgPolicy, msg, [], [["BadActor", 1]]), {
    ok: false,
    error: { kind: "actorField", name: "BadActor" },
  });
});

test("StoredPolicy.build fills open user placeholder and forbids '*' (StoredExamples.lean)", () => {
  const personalNotes = [
    [
      [[["cmd", fixed("load")], ["name", fixed("note")], ["@owner", OPEN]]],
      [],
    ],
  ] as const;

  // Star user ID is refused when policy has an open placeholder
  assert.deepEqual(buildStoredPolicy(personalNotes, STAR), {
    ok: false,
    error: { kind: "star" },
  });

  // Concrete user ID builds a valid policy matching only that user's notes
  const built = buildStoredPolicy(personalNotes, "alice");
  assert.equal(built.ok, true);
  if (built.ok) {
    const loadMsg = queryOf([["cmd", "load"], ["name", "note"]]);
    assert.equal(allowsEntity(built.value, loadMsg, queryOf([]), queryOf([["@owner", "alice"]])), true);
    assert.equal(allowsEntity(built.value, loadMsg, queryOf([]), queryOf([["@owner", "bob"]])), false);
  }
});
