import test from "node:test";
import assert from "node:assert/strict";

import {
  CHOSEN,
  NOTHING,
  PLAIN,
  actor,
  actorScope,
  addMembership,
  appliesStored,
  carried,
  covers,
  directoryOfRecords,
  heldIn,
  isNoActor,
  keptCopy,
  lookupActorMap,
  membershipEq,
  ownedByIn,
  reach,
  reaches,
  recordScope,
  withMemberships,
  type Actor,
  type Kinds,
  type Membership,
} from "../src/reach.ts";
import { OPEN, allows, fixed, type StoredPolicy } from "../src/policy.ts";
import { queryOf } from "../src/value.ts";

const kinds: Kinds = [
  { name: "org", sort: carried("org_id") },
  { name: "project", sort: carried("project_id"), requires: ["org"] },
  { name: "user", sort: carried("user_id") },
  { name: "role", sort: PLAIN, requires: ["org"] },
  { name: "group", sort: PLAIN },
];

const alice = actor("user", "alice");
const bob = actor("user", "bob");
const acme = actor("org", "acme");
const initech = actor("org", "initech");
const acmeMembers = actor("role", "acme-members");
const initechGuests = actor("role", "initech-guests");
const lost = actor("role", "lost");
const support = actor("group", "support");
const helpers = actor("group", "helpers");
const admins = actor("group", "admins");

const records = lookupActorMap([
  [alice, []],
  [bob, []],
  [acme, []],
  [initech, []],
  [acmeMembers, [["org_id", "acme"]]],
  [initechGuests, [["org_id", "initech"]]],
  [lost, []],
  [support, []],
  [helpers, []],
  [admins, []],
]);

const memberships: readonly Membership[] = [
  [alice, acmeMembers],
  [acmeMembers, acme],
  [alice, initechGuests],
  [acmeMembers, support],
  [initechGuests, support],
  [support, helpers],
  [helpers, support],
  [alice, admins],
  [alice, lost],
  [lost, initech],
  [bob, initechGuests],
];

const dir = directoryOfRecords(kinds, records, memberships);

test("Kinds.scope, required kinds, duplicate kinds, and NoActor '*' rules (ReachExamples.lean)", () => {
  assert.deepEqual(actorScope(kinds, actor("org", "acme"), []), [["org", "acme"]]);
  assert.deepEqual(
    actorScope(kinds, actor("project", "website"), [["org_id", "acme"]]),
    [["org", "acme"], ["project", "website"]],
  );
  assert.deepEqual(
    actorScope(kinds, actor("role", "members"), [["org_id", "acme"]]),
    [["org", "acme"]],
  );
  assert.deepEqual(
    actorScope(kinds, actor("role", "developers"), [
      ["org_id", "acme"],
      ["project_id", "website"],
    ]),
    [["org", "acme"], ["project", "website"]],
  );
  assert.deepEqual(actorScope(kinds, actor("user", "alice"), []), [["user", "alice"]]);
  assert.deepEqual(actorScope(kinds, actor("group", "admins"), []), []);
  assert.equal(actorScope(kinds, actor("role", "members"), []), undefined);
  assert.equal(actorScope(kinds, actor("project", "website"), []), undefined);
  assert.equal(actorScope(kinds, actor("team", "blue"), [["org_id", "acme"]]), undefined);

  const teams: Kinds = [
    { name: "team", sort: PLAIN, requires: ["group"] },
    { name: "group", sort: PLAIN },
  ];
  assert.equal(actorScope(teams, actor("team", "blue"), [["group_id", "helpers"]]), undefined);

  const twice: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "org", sort: carried("owner_id") },
    { name: "project", sort: carried("project_id") },
  ];
  assert.deepEqual(
    actorScope(twice, actor("project", "website"), [
      ["org_id", "acme"],
      ["owner_id", "initech"],
    ]),
    [["org", "acme"], ["org", "initech"], ["project", "website"]],
  );

  // Chosen kind gives itself.
  const withChosen: Kinds = [...kinds, { name: "duty", sort: CHOSEN, requires: ["org"] }];
  assert.deepEqual(
    actorScope(withChosen, actor("duty", "on-call"), [["org_id", "acme"]]),
    [["org", "acme"], ["duty", "on-call"]],
  );

  // NoActor / '*' rules (statement 56).
  assert.equal(isNoActor(kinds, actor("group", "*"), []), true);
  assert.equal(actorScope(kinds, actor("group", "*"), []), undefined);
  assert.equal(actorScope(kinds, actor("user", "*"), []), undefined);
  assert.deepEqual(
    recordScope(kinds, actor("project", "website"), [["org_id", "*"]]),
    [["org", "*"], ["project", "website"]],
  );
  assert.equal(isNoActor(kinds, actor("project", "website"), [["org_id", "*"]]), true);
  assert.equal(actorScope(kinds, actor("project", "website"), [["org_id", "*"]]), undefined);
  assert.equal(actorScope(kinds, actor("role", "members"), [["org_id", "*"]]), undefined);
  assert.deepEqual(actorScope(kinds, actor("org", "a*"), []), [["org", "a*"]]);
});

test("Directory.reach, cycles back to user, keptCopy, and covers (ReachExamples.lean)", () => {
  assert.deepEqual(reach(dir, actor("user", "carol")), []);

  assert.deepEqual(reach(dir, alice), [
    [alice, [["user", "alice"]]],
    [acmeMembers, [["org", "acme"]]],
    [initechGuests, [["org", "initech"]]],
    [admins, []],
    [acme, [["org", "acme"]]],
    [support, [["org", "acme"]]],
    [support, [["org", "initech"]]],
    [helpers, [["org", "acme"]]],
    [helpers, [["org", "initech"]]],
  ]);

  assert.equal(heldIn(dir, alice, acmeMembers, [["org", "acme"]]), true);
  assert.equal(reaches(dir, alice, acme), true);
  assert.equal(heldIn(dir, alice, support, [["org", "acme"]]), true);
  assert.equal(heldIn(dir, alice, support, [["org", "initech"]]), true);
  assert.equal(heldIn(dir, alice, support, []), false);
  assert.equal(heldIn(dir, alice, admins, []), true);
  assert.equal(heldIn(dir, alice, helpers, [["org", "initech"]]), true);
  assert.equal(reaches(dir, alice, lost), false);
  assert.equal(reaches(dir, alice, initech), false);

  assert.deepEqual(reach(dir, bob), [
    [bob, [["user", "bob"]]],
    [initechGuests, [["org", "initech"]]],
    [support, [["org", "initech"]]],
    [helpers, [["org", "initech"]]],
  ]);

  // Cycle back to acting user never hands an extra scope onto the user.
  const looped = addMembership(dir, support, alice);
  assert.deepEqual(reach(looped, alice), reach(dir, alice));
  assert.equal(heldIn(looped, alice, alice, [["org", "acme"]]), false);
  assert.equal(heldIn(looped, bob, alice, [["user", "alice"]]), true);

  // Faithful keptCopy & Covers.
  const bobCopy = keptCopy(memberships, bob);
  assert.deepEqual(bobCopy, [
    [initechGuests, support],
    [support, helpers],
    [helpers, support],
    [bob, initechGuests],
  ]);
  assert.equal(covers(dir, bob, bobCopy), true);
  assert.deepEqual(reach(withMemberships(dir, bobCopy), bob), reach(dir, bob));

  const aliceCopy = keptCopy(memberships, alice);
  assert.equal(aliceCopy.some((e) => membershipEq(e, [lost, initech])), true);
  assert.equal(covers(dir, alice, aliceCopy), true);

  const smaller = memberships.filter((e) => !membershipEq(e, [lost, initech]) && !membershipEq(e, [bob, initechGuests]));
  assert.equal(covers(dir, alice, smaller), true);
  assert.deepEqual(reach(withMemberships(dir, smaller), alice), reach(dir, alice));

  const mended = directoryOfRecords(
    kinds,
    (a: Actor) => (a.kind === lost.kind && a.id === lost.id ? [["org_id", "initech"]] : records(a)),
    memberships,
  );
  assert.equal(reaches(mended, alice, initech), true);
  assert.equal(covers(mended, alice, smaller), false);
  assert.deepEqual(reach(withMemberships(mended, aliceCopy), alice), reach(mended, alice));
});

test("Star-id actors cannot be reached and appliesStored / ownedByIn behave per spec", () => {
  const starGroup = actor("group", "*");
  const starUser = actor("user", "*");
  const starRecords = (a: Actor) =>
    a.id === "*" ? [] : records(a);
  const withStar = directoryOfRecords(
    kinds,
    starRecords,
    [[bob, starGroup], [starGroup, acme], [starUser, admins], ...memberships],
  );
  assert.equal(reaches(withStar, bob, starGroup), false);
  assert.equal(reaches(withStar, bob, acme), false);
  assert.deepEqual(reach(withStar, starUser), []);

  const stored = lookupActorMap<StoredPolicy>([
    [acmeMembers, [[[[["cmd", fixed("load")], ["@owner", OPEN]]], []]]],
    [admins, [[[[["cmd", fixed("bad")], ["$org", fixed("acme")]]], []]]],
  ]);

  const applied = appliesStored(dir, stored, alice);
  assert.equal(
    allows(applied, queryOf([["cmd", "load"], ["@owner", "alice"]])),
    true,
  );
  assert.equal(
    allows(applied, queryOf([["cmd", "load"], ["@owner", "bob"]])),
    false,
  );

  // ownedByIn rejects any stored policy naming a declared kind's `$kind` system key.
  const ownedChecked = ownedByIn(kinds, stored, alice.id);
  assert.deepEqual(ownedChecked(admins), NOTHING);
  assert.equal(
    allows(ownedChecked(acmeMembers), queryOf([["cmd", "load"], ["@owner", "alice"]])),
    true,
  );
});
