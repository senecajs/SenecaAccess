import test from "node:test";
import assert from "node:assert/strict";

import {
  allowsEntityIn,
  allowsMessageIn,
  allowsOperationIn,
  completed,
  completedFor,
  givesItself,
  inForce,
  inForceMessage,
  isConsistent,
  isPlaced,
  isPlacedChosen,
  isWithin,
  liesIn,
  placeValues,
  repeats,
  sentFor,
  visibleIn,
  type EntityKind,
} from "../src/context.ts";
import { allowsEntity } from "../src/entity.ts";
import { requestFacts } from "../src/key.ts";
import { fixed, type StoredPolicy } from "../src/policy.ts";
import {
  CHOSEN,
  PLAIN,
  actor,
  applies,
  carried,
  directoryOfRecords,
  lookupActorMap,
  ownedBy,
  type Kinds,
  type Membership,
  type Scope,
} from "../src/reach.ts";
import { queryOf } from "../src/value.ts";

const kinds: Kinds = [
  { name: "org", sort: carried("org_id") },
  { name: "project", sort: carried("project_id"), requires: ["org"] },
  { name: "user", sort: carried("user_id") },
  { name: "duty", sort: CHOSEN, requires: ["org"] },
  { name: "role", sort: PLAIN, requires: ["org"] },
  { name: "group", sort: PLAIN },
];

const issue: EntityKind = { carries: ["org", "project"] };
const settings: EntityKind = { carries: ["org"] };
const profile: EntityKind = { carries: ["user"] };
const projectRecord: EntityKind = { carries: ["org"], recordOf: "project" };

const alice = actor("user", "alice");
const bob = actor("user", "bob");
const acme = actor("org", "acme");
const initech = actor("org", "initech");
const website = actor("project", "website");
const api = actor("project", "api");
const scratch = actor("project", "scratch");
const acmeMembers = actor("role", "acme-members");
const websiteDevelopers = actor("role", "website-developers");
const initechGuests = actor("role", "initech-guests");
const acmeOnCall = actor("duty", "acme-on-call");
const admins = actor("group", "admins");

const records = lookupActorMap([
  [alice, []],
  [bob, []],
  [acme, []],
  [initech, []],
  [website, [["org_id", "acme"]]],
  [api, [["org_id", "acme"]]],
  [scratch, [["org_id", "acme"], ["user_id", "bob"]]],
  [acmeMembers, [["org_id", "acme"]]],
  [websiteDevelopers, [["org_id", "acme"], ["project_id", "website"]]],
  [initechGuests, [["org_id", "initech"]]],
  [acmeOnCall, [["org_id", "acme"]]],
  [admins, []],
]);

const memberships: readonly Membership[] = [
  [alice, acmeMembers],
  [alice, websiteDevelopers],
  [alice, acmeOnCall],
  [alice, initechGuests],
  [bob, initechGuests],
  [bob, admins],
];

const dir = directoryOfRecords(kinds, records, memberships);

const stored = lookupActorMap<StoredPolicy>([
  [acmeMembers, [[[[["cmd", fixed("load")]], [["cmd", fixed("report")]]], []]]],
  [websiteDevelopers, [[[[["cmd", fixed("save")]]], []]]],
  [acmeOnCall, [[[[["cmd", fixed("remove")]]], []]]],
  [initechGuests, [[[[["cmd", fixed("load")]]], []]]],
  [admins, [[[[["cmd", fixed("load")]]], []]]],
  [alice, [[[[["cmd", fixed("load")]], [["cmd", fixed("save")]], [["cmd", fixed("greet")]]], []]]],
  [bob, [[[[["cmd", fixed("load")]], [["cmd", fixed("save")]], [["cmd", fixed("greet")]]], []]]],
]);

const forAlice = ownedBy(stored, alice.id);
const forBob = ownedBy(stored, bob.id);

const loading = queryOf([["cmd", "load"]]);
const saving = queryOf([["cmd", "save"]]);
const removing = queryOf([["cmd", "remove"]]);
const reporting = queryOf([["cmd", "report"]]);
const greeting = queryOf([["cmd", "greet"]]);
const facts = queryOf([]);

const websiteIssue = queryOf([["@id", "i1"], ["@org_id", "acme"], ["@project_id", "website"]]);
const apiIssue = queryOf([["@id", "i2"], ["@org_id", "acme"], ["@project_id", "api"]]);
const initechIssue = queryOf([["@id", "i3"], ["@org_id", "initech"], ["@project_id", "intranet"]]);
const acmeSettings = queryOf([["@org_id", "acme"]]);
const aliceProfile = queryOf([["@user_id", "alice"]]);

test("Consistent, completed, completedFor, plain vs chosen kinds (ContextExamples.lean)", () => {
  assert.deepEqual(completed(dir, [["project", "website"]]), [
    ["project", "website"],
    ["org", "acme"],
  ]);
  assert.equal(isConsistent(dir, [["org", "acme"], ["project", "website"]]), true);
  assert.equal(isConsistent(dir, [["org", "initech"], ["project", "website"]]), false);
  assert.deepEqual(completed(dir, [["org", "initech"], ["project", "website"]]), []);
  assert.deepEqual(
    completed(dir, [["org", "initech"], ["project", "website"], ["user", "bob"]]),
    [["user", "bob"]],
  );
  assert.equal(isConsistent(dir, [["project", "intranet"]]), false);
  assert.equal(isConsistent(dir, [["org", "*"]]), false);
  assert.deepEqual(completed(dir, [["org", "*"], ["user", "bob"]]), [["user", "bob"]]);

  // Plain kinds never give themselves and cannot form a consistent context.
  assert.equal(givesItself(dir, acmeMembers), false);
  assert.equal(isConsistent(dir, [["role", "acme-members"]]), false);
  assert.deepEqual(completed(dir, [["role", "acme-members"]]), []);
  assert.deepEqual(completedFor(dir, alice, [["role", "acme-members"]]), [["user", "alice"]]);
  assert.equal(isConsistent(dir, [["org", "acme"], ["group", "admins"]]), false);

  // Chosen kinds give themselves; completedFor appends acting user only if absent.
  assert.equal(givesItself(dir, acmeOnCall), true);
  assert.equal(isConsistent(dir, [["duty", "acme-on-call"]]), true);
  assert.deepEqual(completed(dir, [["duty", "acme-on-call"]]), [
    ["duty", "acme-on-call"],
    ["org", "acme"],
  ]);
  assert.deepEqual(completedFor(dir, alice, [["org", "acme"]]), [
    ["org", "acme"],
    ["user", "alice"],
  ]);
  assert.deepEqual(completedFor(dir, alice, [["org", "acme"], ["user", "bob"]]), [
    ["org", "acme"],
    ["user", "bob"],
  ]);
});

test("LiesIn, Within, AllowsEntityIn, AllowsOperationIn, visibleIn, and ownership-never-grants (ContextExamples.lean)", () => {
  assert.equal(liesIn(kinds, [], issue, websiteIssue, [["org", "acme"]]), true);
  assert.equal(
    liesIn(kinds, [], issue, websiteIssue, [["org", "acme"], ["project", "website"]]),
    true,
  );
  assert.equal(
    liesIn(kinds, [], issue, websiteIssue, [["org", "acme"], ["project", "api"]]),
    false,
  );
  assert.equal(
    liesIn(kinds, [], settings, acmeSettings, [["org", "acme"], ["project", "website"]]),
    false,
  );
  assert.equal(
    liesIn(kinds, [], issue, websiteIssue, [["org", "acme"], ["duty", "acme-on-call"]]),
    false,
  );
  assert.equal(
    liesIn(
      kinds,
      [["duty", "acme-on-call"]],
      issue,
      websiteIssue,
      [["org", "acme"], ["duty", "acme-on-call"]],
    ),
    true,
  );
  assert.equal(
    liesIn(
      kinds,
      [],
      projectRecord,
      queryOf([["@id", "website"], ["@org_id", "acme"]]),
      [["org", "acme"], ["project", "website"]],
    ),
    true,
  );

  assert.equal(isWithin(kinds, [["org", "acme"]], issue, websiteIssue), true);
  assert.equal(isWithin(kinds, [["org", "initech"]], issue, websiteIssue), false);
  assert.equal(
    isWithin(kinds, [["org", "acme"], ["project", "website"]], settings, acmeSettings),
    true,
  );
  assert.equal(
    isWithin(kinds, [["project", "website"]], issue, queryOf([["@org_id", "acme"]])),
    false,
  );

  assert.equal(allowsEntityIn(dir, kinds, forAlice, alice, [], issue, loading, facts, websiteIssue), true);
  assert.equal(allowsEntityIn(dir, kinds, forAlice, alice, [], issue, loading, facts, initechIssue), true);
  assert.equal(
    allowsEntityIn(dir, kinds, forAlice, alice, [["org", "initech"]], issue, loading, facts, websiteIssue),
    false,
  );
  assert.equal(allowsEntityIn(dir, kinds, forAlice, alice, [], issue, saving, facts, websiteIssue), true);
  assert.equal(allowsEntityIn(dir, kinds, forAlice, alice, [], issue, saving, facts, apiIssue), false);
  assert.equal(allowsEntityIn(dir, kinds, forAlice, alice, [], settings, saving, facts, acmeSettings), false);

  assert.deepEqual(inForce(dir, kinds, bob, [], issue, websiteIssue), [admins]);
  assert.deepEqual(inForce(dir, kinds, alice, [], issue, websiteIssue), [acmeMembers, websiteDevelopers]);
  assert.deepEqual(inForce(dir, kinds, alice, [], profile, aliceProfile), [alice]);
  assert.equal(allowsEntityIn(dir, kinds, forAlice, alice, [], profile, saving, facts, aliceProfile), true);

  // Chosen kind grants only when named in context, scoped to its org.
  assert.equal(
    allowsEntityIn(dir, kinds, forAlice, alice, [["duty", "acme-on-call"]], issue, removing, facts, websiteIssue),
    true,
  );
  assert.equal(
    allowsEntityIn(dir, kinds, forAlice, alice, [["org", "acme"]], issue, removing, facts, websiteIssue),
    false,
  );

  // Update checks both ends; visibleIn filters; inconsistent context still enforces Within as sent.
  assert.equal(
    allowsOperationIn(dir, kinds, forAlice, alice, [], issue, saving, facts, {
      kind: "update",
      stored: websiteIssue,
      written: websiteIssue,
    }),
    true,
  );
  assert.equal(
    allowsOperationIn(dir, kinds, forAlice, alice, [], issue, saving, facts, {
      kind: "update",
      stored: websiteIssue,
      written: apiIssue,
    }),
    false,
  );
  assert.deepEqual(
    visibleIn(dir, kinds, forAlice, alice, [["org", "acme"]], issue, loading, facts, [
      websiteIssue,
      apiIssue,
      initechIssue,
    ]).map((e) => e.get("@id")),
    ["i1", "i2"],
  );
  assert.equal(
    allowsEntityIn(
      dir,
      kinds,
      forAlice,
      alice,
      [["org", "initech"], ["project", "website"]],
      issue,
      loading,
      facts,
      websiteIssue,
    ),
    false,
  );

  // Ownership never grants: applies(alice) allows apiIssue save even though inForce does not.
  assert.equal(allowsEntity(applies(dir, forAlice, alice), saving, facts, apiIssue), true);
});

test("AllowsMessageIn, Repeats, sentFor, scratch user-override, and Placed (ContextExamples.lean / Placed.lean)", () => {
  assert.deepEqual(inForceMessage(dir, alice, [["org", "acme"]]), [alice, acmeMembers]);
  assert.equal(allowsMessageIn(dir, kinds, forAlice, alice, [["org", "acme"]], reporting, facts), true);
  assert.deepEqual(inForceMessage(dir, alice, []), [alice]);
  assert.equal(allowsMessageIn(dir, kinds, forAlice, alice, [], reporting, facts), false);
  assert.equal(allowsMessageIn(dir, kinds, forAlice, alice, [], greeting, facts), true);
  assert.deepEqual(inForceMessage(dir, alice, [["project", "website"]]), [
    alice,
    acmeMembers,
    websiteDevelopers,
  ]);
  assert.deepEqual(inForceMessage(dir, alice, [["org", "acme"], ["user", "bob"]]), [acmeMembers]);
  assert.equal(
    allowsMessageIn(dir, kinds, forAlice, alice, [["org", "acme"], ["user", "bob"]], greeting, facts),
    false,
  );

  // Repeats checks sent context (no record lookup!).
  assert.equal(
    allowsMessageIn(
      dir,
      kinds,
      forAlice,
      alice,
      [["org", "acme"]],
      queryOf([["cmd", "report"], ["org_id", "acme"]]),
      facts,
    ),
    true,
  );
  assert.equal(
    allowsMessageIn(
      dir,
      kinds,
      forBob,
      bob,
      [["project", "website"]],
      queryOf([["cmd", "greet"], ["org_id", "acme"]]),
      facts,
    ),
    false,
  );
  assert.equal(
    allowsMessageIn(
      dir,
      kinds,
      forBob,
      bob,
      [["project", "website"]],
      queryOf([["cmd", "greet"], ["project_id", "website"]]),
      facts,
    ),
    true,
  );

  // Duplicate kind in context refuses any message naming that kind's field.
  const dupCtx: Scope = [["org", "acme"], ["org", "initech"]];
  assert.equal(
    repeats(kinds, sentFor(alice, dupCtx), queryOf([["cmd", "greet"], ["org_id", "acme"]])),
    false,
  );
  assert.equal(repeats(kinds, sentFor(alice, dupCtx), greeting), true);

  // Project record carrying another user (`scratch` carries bob).
  assert.deepEqual(completedFor(dir, alice, [["project", "scratch"]]), [
    ["project", "scratch"],
    ["org", "acme"],
    ["user", "bob"],
  ]);
  assert.deepEqual(sentFor(alice, [["project", "scratch"]]), [
    ["project", "scratch"],
    ["user", "alice"],
  ]);
  assert.deepEqual(inForceMessage(dir, alice, [["project", "scratch"]]), [acmeMembers]);
  assert.equal(
    allowsMessageIn(
      dir,
      kinds,
      forAlice,
      alice,
      [["project", "scratch"]],
      queryOf([["cmd", "report"], ["user_id", "alice"]]),
      facts,
    ),
    true,
  );
  assert.equal(
    allowsMessageIn(
      dir,
      kinds,
      forAlice,
      alice,
      [["project", "scratch"]],
      queryOf([["cmd", "report"], ["user_id", "bob"]]),
      facts,
    ),
    false,
  );

  // Placed.lean: placeValues writes $kind facts for declared kinds only.
  const comp = completedFor(dir, alice, [["duty", "acme-on-call"]]);
  const acting = queryOf(requestFacts([...placeValues(kinds, comp), ["origin", "web"]], []));
  assert.equal(isPlaced(kinds, comp, acting), true);
  assert.equal(isPlacedChosen(kinds, completed(dir, [["duty", "acme-on-call"]]), acting), true);
  assert.equal(acting.get("$duty"), "acme-on-call");
  assert.equal(acting.get("$org"), "acme");
  assert.equal(acting.get("$user"), "alice");
});
