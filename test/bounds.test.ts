import test from "node:test";
import assert from "node:assert/strict";

import {
  NO_LIMITS,
  OUTSIDE_ORIGIN,
  SYSTEM_ORIGIN,
  allowsEntityBounded,
  allowsMessageBounded,
  allowsMessageFrom,
  allowsOperationBounded,
  allowsOperationFrom,
  entityBounds,
  entityPlaces,
  identifiedOrigin,
  places,
  placesAbove,
  placesOf,
  visibleBounded,
  type Identification,
  type Limits,
} from "../src/bounds.ts";
import { allowsEntityIn, completedFor, type EntityKind } from "../src/context.ts";
import { excluding, fixed, grant, type Policy, type StoredPolicy } from "../src/policy.ts";
import {
  CHOSEN,
  NOTHING,
  PLAIN,
  actor,
  actorEq,
  carried,
  directoryOfRecords,
  lookupActorMap,
  ownedBy,
  type Actor,
  type Kinds,
  type Membership,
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
const note: EntityKind = { carries: ["project"] };
const projectRecord: EntityKind = { carries: ["org"], recordOf: "project" };
const apiToken: EntityKind = { carries: ["user"], closed: true };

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
const administrators = (a: Actor): Policy => (actorEq(a, admins) ? grant([[]]) : NOTHING);
const ownEverything = (a: Actor): Policy => (actorEq(a, alice) ? grant([[]]) : NOTHING);

const loading = queryOf([["cmd", "load"]]);
const saving = queryOf([["cmd", "save"]]);
const removing = queryOf([["cmd", "remove"]]);
const reporting = queryOf([["cmd", "report"]]);
const greeting = queryOf([["cmd", "greet"]]);
const facts = queryOf([]);

const websiteIssue = queryOf([["@id", "i1"], ["@org_id", "acme"], ["@project_id", "website"]]);
const apiIssue = queryOf([["@id", "i2"], ["@org_id", "acme"], ["@project_id", "api"]]);
const secondIssue = queryOf([["@id", "i4"], ["@org_id", "acme"], ["@project_id", "website"]]);
const initechIssue = queryOf([["@id", "i3"], ["@org_id", "initech"], ["@project_id", "intranet"]]);
const scratchIssue = queryOf([["@id", "s1"], ["@org_id", "acme"], ["@project_id", "scratch"]]);
const crossedIssue = queryOf([["@id", "x1"], ["@org_id", "initech"], ["@project_id", "website"]]);
const websiteNote = queryOf([["@id", "n1"], ["@project_id", "website"]]);
const initechSettings = queryOf([["@org_id", "initech"]]);
const aliceProfile = queryOf([["@user_id", "alice"]]);
const bobProfile = queryOf([["@user_id", "bob"]]);
const newProject = queryOf([["@id", "fresh"], ["@org_id", "acme"]]);
const websiteRecord = queryOf([["@id", "website"], ["@org_id", "acme"]]);

const loadsOnly = grant([[["cmd", "load"]]]);
const noWrites = excluding(grant([[]]), [[["cmd", "save"]], [["cmd", "remove"]]]);
const noReport = excluding(grant([[]]), [[["cmd", "report"]]]);

const limits: Limits = {
  bound: lookupActorMap<Policy>([
    [website, noWrites],
    [acme, noReport],
    [bob, loadsOnly],
  ]),
  system: loadsOnly,
};

const asAlice: Identification = { user: alice };
const asBob: Identification = { user: bob };

test("Place bounds, missing records, placesAbove, and user bounds (BoundsExamples.lean)", () => {
  // Missing place record refuses even under NO_LIMITS.
  assert.equal(allowsEntityIn(dir, kinds, forAlice, alice, [], issue, loading, facts, initechIssue), true);
  assert.equal(
    allowsEntityBounded(dir, kinds, forAlice, NO_LIMITS, asAlice, [], issue, loading, facts, initechIssue),
    false,
  );
  assert.equal(
    allowsEntityBounded(dir, kinds, forAlice, NO_LIMITS, asAlice, [], issue, saving, facts, websiteIssue),
    true,
  );

  // Frozen place blocks even administrators.
  const frozen: Limits = { bound: (a) => (actorEq(a, website) ? noWrites : undefined) };
  assert.equal(
    allowsEntityBounded(dir, kinds, administrators, frozen, asBob, [], issue, removing, facts, websiteIssue),
    false,
  );

  // Named place bound applies even outside place's scope; placesAbove picks up enclosing org bound.
  const scratchShut: Limits = { bound: (a) => (actorEq(a, scratch) ? NOTHING : undefined) };
  assert.deepEqual(places(kinds, issue, scratchIssue), [acme, scratch]);
  assert.deepEqual(entityPlaces(dir, kinds, issue, scratchIssue), [acme, scratch]);
  assert.equal(entityBounds(dir, kinds, scratchShut, asBob, [], issue, scratchIssue).length, 1);
  assert.equal(
    allowsOperationBounded(dir, kinds, administrators, scratchShut, asBob, [], issue, saving, facts, {
      kind: "create",
      written: scratchIssue,
    }),
    false,
  );

  const acmeShut: Limits = { bound: (a) => (actorEq(a, acme) ? NOTHING : undefined) };
  assert.deepEqual(places(kinds, note, websiteNote), [website]);
  assert.deepEqual(placesAbove(dir, kinds, website), [acme, website]);
  assert.deepEqual(entityPlaces(dir, kinds, note, websiteNote), [website, acme]);
  assert.equal(
    allowsOperationBounded(dir, kinds, administrators, acmeShut, asBob, [], note, saving, facts, {
      kind: "create",
      written: websiteNote,
    }),
    false,
  );

  // Crossed issue picks up both website and its true org acme.
  assert.deepEqual(entityPlaces(dir, kinds, issue, crossedIssue), [initech, website, acme]);

  // Creating a new project record is refused by Bounds alone (no record for `fresh` yet).
  assert.deepEqual(places(kinds, projectRecord, newProject), [acme, actor("project", "fresh")]);
  assert.equal(
    allowsOperationBounded(dir, kinds, administrators, NO_LIMITS, asBob, [], projectRecord, saving, facts, {
      kind: "create",
      written: newProject,
    }),
    false,
  );
  assert.equal(
    allowsOperationBounded(dir, kinds, administrators, NO_LIMITS, asBob, [], projectRecord, saving, facts, {
      kind: "update",
      stored: websiteRecord,
      written: websiteRecord,
    }),
    true,
  );

  // Message place bound & user bound.
  assert.deepEqual(placesOf(kinds, completedFor(dir, alice, [["org", "acme"]])), [acme]);
  assert.equal(
    allowsMessageBounded(dir, kinds, forAlice, limits, asAlice, [["org", "acme"]], reporting, facts),
    false,
  );
  assert.equal(
    allowsMessageBounded(dir, kinds, forAlice, limits, asAlice, [["org", "acme"]], greeting, facts),
    true,
  );
  assert.equal(
    allowsEntityBounded(dir, kinds, forBob, limits, asBob, [], profile, saving, facts, bobProfile),
    false,
  );
  assert.equal(
    allowsEntityBounded(dir, kinds, forBob, limits, asBob, [], profile, loading, facts, bobProfile),
    true,
  );
  assert.equal(
    allowsMessageBounded(dir, kinds, forBob, limits, asBob, [], greeting, facts),
    false,
  );
});

test("Credential bounds, closed entity kinds, staff bounds, guard list, origins, and '*' (BoundsExamples.lean)", () => {
  const token: Identification = { user: alice, credential: [[[["org", "acme"]], loadsOnly]] };
  const websiteToken: Identification = {
    user: alice,
    credential: [[[["org", "acme"], ["project", "website"]], loadsOnly]],
  };

  assert.equal(
    allowsEntityBounded(dir, kinds, forAlice, NO_LIMITS, token, [], issue, loading, facts, websiteIssue),
    true,
  );
  assert.equal(
    allowsEntityBounded(dir, kinds, forAlice, NO_LIMITS, token, [], issue, saving, facts, websiteIssue),
    false,
  );
  assert.equal(
    allowsEntityBounded(dir, kinds, forAlice, NO_LIMITS, token, [], settings, loading, facts, initechSettings),
    false,
  );
  assert.equal(
    allowsEntityBounded(dir, kinds, forAlice, NO_LIMITS, token, [], profile, loading, facts, aliceProfile),
    false,
  );
  assert.deepEqual(
    visibleBounded(dir, kinds, forAlice, NO_LIMITS, websiteToken, [], issue, loading, facts, [
      websiteIssue,
      apiIssue,
      secondIssue,
    ]).map((e) => e.get("@id")),
    ["i1", "i4"],
  );
  // Empty credential bound refuses everything.
  assert.equal(
    allowsEntityBounded(
      dir,
      kinds,
      forAlice,
      NO_LIMITS,
      { user: alice, credential: [] },
      [],
      issue,
      loading,
      facts,
      websiteIssue,
    ),
    false,
  );

  // Closed entity kind bars writes by ANY bounded credential (even wide grant [[]]), allows load.
  const wide: Identification = { user: alice, credential: [[[], grant([[]])]] };
  const newToken = queryOf([["@user_id", "alice"]]);
  assert.equal(
    allowsOperationBounded(dir, kinds, ownEverything, NO_LIMITS, asAlice, [], apiToken, saving, facts, {
      kind: "create",
      written: newToken,
    }),
    true,
  );
  assert.equal(
    allowsOperationBounded(dir, kinds, ownEverything, NO_LIMITS, wide, [], apiToken, saving, facts, {
      kind: "create",
      written: newToken,
    }),
    false,
  );
  assert.equal(
    allowsOperationBounded(dir, kinds, ownEverything, NO_LIMITS, wide, [], apiToken, removing, facts, {
      kind: "remove",
      stored: newToken,
    }),
    false,
  );
  assert.equal(
    allowsOperationBounded(dir, kinds, ownEverything, NO_LIMITS, wide, [], apiToken, loading, facts, {
      kind: "load",
      stored: newToken,
    }),
    true,
  );

  // Staff acting as user.
  const bobAsAlice: Identification = {
    user: alice,
    staff: bob,
    credential: [[[], excluding(grant([[]]), [[["cmd", "greet"]]])]],
  };
  assert.equal(allowsMessageBounded(dir, kinds, forAlice, NO_LIMITS, bobAsAlice, [], greeting, facts), false);
  assert.equal(allowsEntityBounded(dir, kinds, forAlice, limits, bobAsAlice, [], profile, loading, facts, aliceProfile), true);
  assert.equal(allowsEntityBounded(dir, kinds, forAlice, limits, bobAsAlice, [], profile, saving, facts, aliceProfile), false);
  assert.equal(
    allowsEntityBounded(
      dir,
      kinds,
      forAlice,
      NO_LIMITS,
      { user: alice, staff: actor("user", "nobody") },
      [],
      profile,
      loading,
      facts,
      aliceProfile,
    ),
    false,
  );

  // Guard list: only policies held in empty scope [] apply.
  const guardReport: Limits = { guard: [[["cmd", "report"]]] };
  const guardLoad: Limits = { guard: [[["cmd", "load"]]] };
  const reporters = (a: Actor): Policy =>
    actorEq(a, admins) || actorEq(a, acmeMembers) ? grant([[["cmd", "report"]]]) : NOTHING;
  assert.equal(
    allowsMessageBounded(dir, kinds, forAlice, guardReport, asAlice, [["org", "acme"]], reporting, facts),
    false,
  );
  assert.equal(
    allowsMessageBounded(dir, kinds, reporters, guardReport, asBob, [], reporting, facts),
    true,
  );
  assert.equal(
    allowsEntityBounded(dir, kinds, forAlice, guardLoad, asAlice, [], issue, loading, facts, websiteIssue),
    false,
  );
  assert.equal(
    allowsEntityBounded(dir, kinds, forBob, guardLoad, asBob, [], issue, loading, facts, websiteIssue),
    true,
  );

  // Origins: system uses limits.system (bypassing bounds), outside always refuses.
  assert.equal(
    allowsOperationFrom(
      dir,
      kinds,
      forAlice,
      limits,
      [],
      issue,
      loading,
      facts,
      { kind: "load", stored: initechIssue },
      SYSTEM_ORIGIN,
    ),
    true,
  );
  assert.equal(
    allowsOperationFrom(
      dir,
      kinds,
      forAlice,
      limits,
      [],
      issue,
      saving,
      facts,
      { kind: "create", written: websiteIssue },
      SYSTEM_ORIGIN,
    ),
    false,
  );
  assert.equal(
    allowsOperationFrom(
      dir,
      kinds,
      forAlice,
      limits,
      [],
      issue,
      loading,
      facts,
      { kind: "load", stored: websiteIssue },
      OUTSIDE_ORIGIN,
    ),
    false,
  );
  assert.equal(
    allowsMessageFrom(dir, kinds, forAlice, limits, [], greeting, facts, OUTSIDE_ORIGIN),
    false,
  );
  assert.equal(
    allowsOperationFrom(
      dir,
      kinds,
      forAlice,
      limits,
      [],
      issue,
      saving,
      facts,
      { kind: "create", written: websiteIssue },
      identifiedOrigin(asAlice),
    ),
    false,
  );

  // '*' user, '*' staff, and '*' place are always refused in StarFree directories.
  const grantsAll = (): Policy => grant([[]]);
  assert.equal(
    allowsEntityBounded(dir, kinds, grantsAll, NO_LIMITS, { user: actor("user", "*") }, [], issue, loading, facts, websiteIssue),
    false,
  );
  assert.equal(
    allowsEntityBounded(
      dir,
      kinds,
      forAlice,
      NO_LIMITS,
      { user: alice, staff: actor("user", "*") },
      [],
      profile,
      loading,
      facts,
      aliceProfile,
    ),
    false,
  );
  const starIssue = queryOf([["@id", "i9"], ["@org_id", "*"], ["@project_id", "website"]]);
  assert.equal(
    allowsEntityBounded(dir, kinds, administrators, NO_LIMITS, asBob, [], issue, loading, facts, starIssue),
    false,
  );
});
