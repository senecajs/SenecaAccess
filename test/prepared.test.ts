import test from "node:test";
import assert from "node:assert/strict";

import { allowsEntity, allowsMessage, gather } from "../src/entity.ts";
import {
  OPEN,
  allows,
  buildStoredPolicy,
  excluding,
  fixed,
  grant,
  union,
  type StoredPolicy,
} from "../src/policy.ts";
import {
  checkPreparedEntity,
  checkPreparedMessage,
  checkPreparedQuery,
  checkPreparedStoredEntity,
  checkPreparedStoredMessage,
  isUsingNativePatrun,
  leftOutKeys,
  preparePolicy,
  prepareStoredPolicy,
  withoutKeys,
} from "../src/prepared.ts";
import { queryOf } from "../src/value.ts";

test("Prepared Policy grantRouter, shared patterns, leftOutKeys, and undefinable fallback (PreparedExamples.lean)", () => {
  if (process.env["CI"] === "true") {
    assert.equal(isUsingNativePatrun(), true, "CI must exercise real patrun@11");
  }

  // Two clauses sharing granted pattern `cmd=load, name=note`.
  const shared = union(
    grant([[["cmd", "load"], ["name", "note"]]]),
    excluding(
      grant([
        [["cmd", "load"], ["name", "note"]],
        [["cmd", "save"], ["name", "note"], ["@org", "acme"]],
      ]),
      [[["@locked", true]]],
    ),
  );

  const prepared = preparePolicy(shared);
  assert.equal(prepared.definable, true);
  assert.equal(prepared.clauses.length, 2);

  // Loading a locked note is allowed by clause 0 even though clause 1 excludes @locked=true!
  const loadLocked = queryOf([["cmd", "load"], ["name", "note"], ["@locked", true]]);
  assert.equal(checkPreparedQuery(prepared, loadLocked), true);
  assert.equal(allows(shared, loadLocked), true);

  // Saving a locked acme note is excluded by clause 1 and not granted by clause 0.
  const saveLocked = queryOf([["cmd", "save"], ["name", "note"], ["@org", "acme"], ["@locked", true]]);
  assert.equal(checkPreparedQuery(prepared, saveLocked), false);
  assert.equal(allows(shared, saveLocked), false);

  const saveOpen = queryOf([["cmd", "save"], ["name", "note"], ["@org", "acme"], ["@locked", false]]);
  assert.equal(checkPreparedQuery(prepared, saveOpen), true);
  assert.equal(allows(shared, saveOpen), true);

  // Fail-closed exclusion on left-out derived key (`%submitter` absent -> leftOut -> stripped to []).
  const checkers = excluding(
    grant([[["cmd", "save"], ["@org", "acme"]]]),
    [[["%submitter", "alice"]]],
  );
  const saving = queryOf([["cmd", "save"]]);
  const aliceActor = queryOf([]);
  const colleague = queryOf([["@org", "acme"], ["@owner", "bob"]]);
  const qColleague = gather(saving, aliceActor, colleague);
  assert.deepEqual(leftOutKeys(checkers, qColleague), ["%submitter"]);
  assert.deepEqual(withoutKeys(["%submitter"], [["%submitter", "alice"]]), []);

  const prepCheckers = preparePolicy(checkers);
  assert.equal(checkPreparedEntity(prepCheckers, saving, aliceActor, colleague), false);
  assert.equal(allowsEntity(checkers, saving, aliceActor, colleague), false);

  const withSubmitterBob = queryOf([["@org", "acme"], ["%submitter", "bob"]]);
  assert.equal(checkPreparedEntity(prepCheckers, saving, aliceActor, withSubmitterBob), true);
  assert.equal(allowsEntity(checkers, saving, aliceActor, withSubmitterBob), true);

  // Undefinable policies (empty key or duplicate key in pattern) refuse router preparation
  // and fall back cleanly to the plain check!
  const emptyKey = excluding(grant([[["a", "1"]]]), [[["", "x"]]]);
  const keyTwice = grant([[["a", "1"], ["a", "2"]]]);
  const prepEmpty = preparePolicy(emptyKey);
  const prepTwice = preparePolicy(keyTwice);
  assert.equal(prepEmpty.definable, false);
  assert.equal(prepTwice.definable, false);
  assert.equal(checkPreparedQuery(prepEmpty, queryOf([["a", "1"], ["", "x"]])), false);
  assert.equal(checkPreparedQuery(prepTwice, queryOf([["a", "2"]])), false);
});

test("Prepared StoredPolicy router serves every user once and forbids '*' on open keys (PreparedExamples.lean)", () => {
  const members: StoredPolicy = [
    [[[["cmd", fixed("load")]]], []],
    [[[["cmd", fixed("save")], ["@owner", OPEN]]], [[["@locked", fixed(true)]]]],
  ];

  const prep = prepareStoredPolicy(members);
  assert.equal(prep.definableTemplate, true);
  assert.equal(prep.hasOpen, true);

  const saving = queryOf([["cmd", "save"]]);
  const reading = queryOf([["cmd", "load"]]);
  const actorFacts = queryOf([]);
  const own = queryOf([["@owner", "alice"]]);
  const ownLocked = queryOf([["@owner", "alice"], ["@locked", true]]);
  const bobEnt = queryOf([["@owner", "bob"]]);

  for (const userId of ["alice", "bob", "*"] as const) {
    const built = buildStoredPolicy(members, userId);
    for (const msg of [saving, reading]) {
      for (const ent of [own, ownLocked, bobEnt]) {
        const expected = built.ok ? allowsEntity(built.value, msg, actorFacts, ent) : false;
        assert.equal(
          checkPreparedStoredEntity(prep, userId, msg, actorFacts, ent),
          expected,
        );
      }
      const expectedMsg = built.ok ? allowsMessage(built.value, msg, actorFacts) : false;
      assert.equal(checkPreparedStoredMessage(prep, userId, msg, actorFacts), expectedMsg);
    }
  }
});

test("Prepared router does not collide on delimiter-bearing string values", () => {
  const pol = union(
    excluding(grant([[["a", 'x&"b"=string:y']]]), [[]]),
    grant([[["a", "x"], ["b", "y"]]]),
  );
  const prep = preparePolicy(pol);
  const empty = queryOf([]);
  const q1 = queryOf([["a", 'x&"b"=string:y']]);
  const q2 = queryOf([["a", "x"], ["b", "y"]]);

  assert.equal(allowsEntity(pol, q1, empty, empty), false);
  assert.equal(checkPreparedEntity(prep, q1, empty, empty), false);
  assert.equal(allowsEntity(pol, q2, empty, empty), true);
  assert.equal(checkPreparedEntity(prep, q2, empty, empty), true);
});
