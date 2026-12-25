import test from "node:test";
import assert from "node:assert/strict";

import {
  NO_LIMITS,
  OUTSIDE_ORIGIN,
  SYSTEM_ORIGIN,
  allowsOperationBounded,
  entityBounds,
  identifiedOrigin,
  type Identification,
  type Limits,
} from "../src/bounds.ts";
import { allowsEntityIn, type EntityKind } from "../src/context.ts";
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
  ownedByIn,
  type Actor,
  type Kinds,
  type Membership,
  type Scope,
} from "../src/reach.ts";
import {
  above,
  allowsMembershipSave,
  allowsOperationPlaced,
  allowsSave,
  allowsSaveFrom,
  allowsSystemMembershipSave,
  allowsSystemSave,
  boundBy,
  carriedIn,
  carriesScopeOf,
  completion,
  isComplete,
  isStarRecord,
  moves,
  namedFromAbove,
  namedPolicy,
  ownershipFields,
  renames,
  storedBy,
  systemToStore,
  toStore,
  type PolicyStoreEntry,
} from "../src/saves.ts";
import { queryOf, type AccessValue } from "../src/value.ts";

const kinds: Kinds = [
  { name: "org", sort: carried("org_id") },
  { name: "project", sort: carried("project_id"), requires: ["org"] },
  { name: "user", sort: carried("user_id") },
  { name: "duty", sort: CHOSEN, requires: ["org"] },
  { name: "role", sort: PLAIN, requires: ["org"] },
  { name: "group", sort: PLAIN },
];

const issue: EntityKind = { carries: ["org", "project"] };
const task: EntityKind = { carries: ["org", "project", "user"] };
const note: EntityKind = { carries: ["project"] };
const profile: EntityKind = { carries: ["user"] };
const ownProfile: EntityKind = { carries: ["user"], fillsUser: true };
const apiToken: EntityKind = { carries: ["user"], closed: true };
const namedProject: EntityKind = {
  carries: ["org"],
  recordOf: "project",
  names: ["policy_id", "bound_id"],
};
const namedOrg: EntityKind = {
  carries: [],
  recordOf: "org",
  names: ["policy_id", "bound_id"],
};
const namedUser: EntityKind = { carries: [], recordOf: "user", names: ["policy_id"] };
const roleRecord: EntityKind = {
  carries: ["org", "project"],
  recordOf: "role",
  names: ["policy_id"],
};
const membershipKind: EntityKind = { carries: ["org", "project"] };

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
  [admins, [[[[["cmd", fixed("load")]]], []]]],
  [alice, [[[[["cmd", fixed("load")]], [["cmd", fixed("save")]]], []]]],
]);

const forAlice = ownedBy(stored, alice.id);
const administrators = (a: Actor): Policy => (actorEq(a, admins) ? grant([[]]) : NOTHING);
const orgWriters = (a: Actor): Policy =>
  actorEq(a, acmeMembers) ? grant([[["cmd", "save"]]]) : NOTHING;
const projectWriters = (a: Actor): Policy =>
  actorEq(a, websiteDevelopers) ? grant([[]]) : NOTHING;
const twoOrgs = (a: Actor): Policy =>
  actorEq(a, acmeMembers) || actorEq(a, initechGuests) ? grant([[["cmd", "save"]]]) : NOTHING;
const movers = (a: Actor): Policy =>
  actorEq(a, websiteDevelopers) || actorEq(a, initechGuests) ? grant([[]]) : NOTHING;
const orgRemovers = (a: Actor): Policy =>
  actorEq(a, acmeMembers) ? grant([[["cmd", "remove"]]]) : NOTHING;
const ownEverything = (a: Actor): Policy => (actorEq(a, alice) ? grant([[]]) : NOTHING);

const policyFieldMap = new Map<AccessValue, Scope>([
  ["p-open", []],
  ["p-acme", [["org", "acme"]]],
  ["p-website", [["org", "acme"], ["project", "website"]]],
  ["p-initech", [["org", "initech"]]],
]);
const policyFields = (id: AccessValue): Scope | undefined => policyFieldMap.get(id);

const grantsSave: StoredPolicy = [[[[["cmd", fixed("save")]]], []]];
const policyStore = (id: AccessValue): PolicyStoreEntry | undefined => {
  const pairs = policyFields(id);
  return pairs === undefined ? undefined : [pairs, grantsSave];
};

const loading = queryOf([["cmd", "load"]]);
const saving = queryOf([["cmd", "save"]]);
const removing = queryOf([["cmd", "remove"]]);
const facts = queryOf([]);
const asAlice: Identification = { user: alice };
const asBob: Identification = { user: bob };
const inAcme: Scope = [["org", "acme"]];
const inWebsite: Scope = [["org", "acme"], ["project", "website"]];
const noWrites = excluding(grant([[]]), [[["cmd", "save"]], [["cmd", "remove"]]]);
const frozen: Limits = { bound: (a) => (actorEq(a, website) ? noWrites : undefined) };
const acmeFrozen: Limits = { bound: (a) => (actorEq(a, acme) ? noWrites : undefined) };

test("Completion, single-hop limit, fillsUser, and create filling (SavesExamples.lean)", () => {
  const bareIssue = queryOf([["@id", "i5"], ["@project_id", "website"]]);
  const completedIssue = completion(dir, kinds, issue, bareIssue);
  assert.equal(completedIssue.get("@org_id"), "acme");
  assert.equal(completedIssue.get("@project_id"), "website");
  assert.equal(isComplete(dir, kinds, issue, bareIssue), false);
  assert.equal(isComplete(dir, kinds, issue, completedIssue), true);

  const crossedIssue = queryOf([["@id", "x1"], ["@org_id", "initech"], ["@project_id", "website"]]);
  assert.equal(completion(dir, kinds, issue, crossedIssue).get("@org_id"), "initech");
  assert.equal(isComplete(dir, kinds, issue, completion(dir, kinds, issue, crossedIssue)), false);

  const bareTask = queryOf([["@id", "t1"], ["@project_id", "scratch"]]);
  const doneTask = completion(dir, kinds, task, bareTask);
  assert.equal(doneTask.get("@org_id"), "acme");
  assert.equal(doneTask.get("@user_id"), "bob");
  assert.equal(isComplete(dir, kinds, task, doneTask), true);

  // Single-hop rule: dave -> website -> acme requires a second hop so remains incomplete.
  const dave = actor("user", "dave");
  const withDave = directoryOfRecords(
    kinds,
    (a) => (actorEq(a, dave) ? [["project_id", "website"]] : records(a)),
    memberships,
  );
  const daveTask = queryOf([["@id", "t2"], ["@user_id", "dave"]]);
  const daveCompleted = completion(withDave, kinds, task, daveTask);
  assert.equal(daveCompleted.get("@project_id"), "website");
  assert.equal(daveCompleted.get("@org_id"), undefined);
  assert.equal(isComplete(withDave, kinds, task, daveCompleted), false);

  // Create filling from context and fillsUser.
  const newIssue = queryOf([["@id", "i6"]]);
  const newApiIssue = queryOf([["@id", "i7"], ["@project_id", "api"]]);
  const newProfile = queryOf([["@id", "pr1"]]);
  assert.equal(toStore(dir, kinds, alice, inWebsite, issue, { kind: "create", sent: newIssue }).get("@org_id"), "acme");
  assert.equal(toStore(dir, kinds, alice, inWebsite, issue, { kind: "create", sent: newIssue }).get("@project_id"), "website");
  assert.equal(toStore(dir, kinds, alice, inWebsite, issue, { kind: "create", sent: newApiIssue }).get("@project_id"), "api");
  assert.equal(toStore(dir, kinds, alice, [], ownProfile, { kind: "create", sent: newProfile }).get("@user_id"), "alice");
  assert.equal(toStore(dir, kinds, alice, [], profile, { kind: "create", sent: newProfile }).get("@user_id"), undefined);

  assert.equal(
    allowsSave(dir, kinds, forAlice, NO_LIMITS, policyFields, asAlice, inWebsite, issue, saving, facts, {
      kind: "create",
      sent: newIssue,
    }),
    true,
  );
  assert.equal(
    allowsSave(dir, kinds, forAlice, NO_LIMITS, policyFields, asAlice, inWebsite, issue, saving, facts, {
      kind: "create",
      sent: newApiIssue,
    }),
    false,
  );
  assert.equal(
    allowsSave(dir, kinds, forAlice, NO_LIMITS, policyFields, asAlice, [], ownProfile, saving, facts, {
      kind: "create",
      sent: newProfile,
    }),
    true,
  );
  assert.equal(
    allowsSave(dir, kinds, forAlice, NO_LIMITS, policyFields, asAlice, [], profile, saving, facts, {
      kind: "create",
      sent: newProfile,
    }),
    false,
  );
  assert.equal(
    allowsSave(dir, kinds, administrators, NO_LIMITS, policyFields, asBob, [], note, saving, facts, {
      kind: "create",
      sent: queryOf([["@id", "n1"], ["@project_id", "website"]]),
    }),
    false,
  );
});

test("Placement from above, renames, moves, same-entity updates, and StarRecord (SavesExamples.lean)", () => {
  const freshProject = queryOf([["@id", "fresh"]]);
  const websiteRecord = queryOf([["@id", "website"], ["@org_id", "acme"]]);
  const titledWebsite = queryOf([["@id", "website"], ["@org_id", "acme"], ["@title", "Web"]]);
  const websiteWithAcme = queryOf([["@id", "website"], ["@org_id", "acme"], ["@policy_id", "p-acme"]]);
  const websiteWithOwn = queryOf([["@id", "website"], ["@org_id", "acme"], ["@policy_id", "p-website"]]);
  const websiteWithNone = queryOf([["@id", "website"], ["@org_id", "acme"], ["@policy_id", "p-missing"]]);
  const movedWebsite = queryOf([["@id", "website"], ["@org_id", "initech"]]);
  const acmeBare = queryOf([["@id", "acme"]]);
  const initechBare = queryOf([["@id", "initech"]]);

  assert.deepEqual(ownershipFields(kinds), ["org_id", "project_id", "user_id"]);
  assert.equal(renames(namedProject, websiteRecord, titledWebsite), false);
  assert.equal(renames(namedProject, websiteRecord, websiteWithAcme), true);
  assert.equal(moves(kinds, websiteRecord, movedWebsite), true);
  assert.equal(moves(kinds, websiteRecord, titledWebsite), false);
  assert.equal(namedFromAbove(kinds, namedProject, policyFields, websiteWithAcme), true);
  assert.equal(namedFromAbove(kinds, namedProject, policyFields, websiteWithOwn), false);
  assert.equal(namedFromAbove(kinds, namedProject, policyFields, websiteWithNone), false);
  assert.equal(
    namedFromAbove(kinds, namedOrg, policyFields, queryOf([["@id", "acme"], ["@bound_id", "p-open"]])),
    true,
  );
  assert.equal(
    namedFromAbove(kinds, namedOrg, policyFields, queryOf([["@id", "acme"], ["@bound_id", "p-acme"]])),
    false,
  );

  // Project creation & policy renaming require org-level (above) writer, not project-level writer.
  assert.equal(
    allowsSave(dir, kinds, orgWriters, NO_LIMITS, policyFields, asAlice, inAcme, namedProject, saving, facts, {
      kind: "create",
      sent: freshProject,
    }),
    true,
  );
  assert.equal(
    allowsSave(dir, kinds, projectWriters, NO_LIMITS, policyFields, asAlice, inWebsite, namedProject, saving, facts, {
      kind: "create",
      sent: freshProject,
    }),
    false,
  );
  assert.equal(
    allowsSave(dir, kinds, projectWriters, NO_LIMITS, policyFields, asAlice, [], namedProject, saving, facts, {
      kind: "update",
      stored: websiteRecord,
      sent: titledWebsite,
    }),
    true,
  );
  assert.equal(
    allowsSave(dir, kinds, projectWriters, NO_LIMITS, policyFields, asAlice, [], namedProject, saving, facts, {
      kind: "update",
      stored: websiteRecord,
      sent: websiteWithAcme,
    }),
    false,
  );
  assert.equal(
    allowsSave(dir, kinds, orgWriters, NO_LIMITS, policyFields, asAlice, [], namedProject, saving, facts, {
      kind: "update",
      stored: websiteRecord,
      sent: websiteWithAcme,
    }),
    true,
  );
  assert.equal(
    allowsSave(dir, kinds, orgWriters, NO_LIMITS, policyFields, asAlice, [], namedProject, saving, facts, {
      kind: "update",
      stored: websiteRecord,
      sent: websiteWithOwn,
    }),
    false,
  );

  // SameEntity refuses changing @id on update.
  assert.equal(
    allowsSave(dir, kinds, twoOrgs, NO_LIMITS, policyFields, asAlice, [], namedOrg, saving, facts, {
      kind: "update",
      stored: acmeBare,
      sent: initechBare,
    }),
    false,
  );

  // Move is placed from above: website's own freeze does not block org moving website, acme's freeze does.
  assert.equal(entityBounds(dir, kinds, frozen, asAlice, [], namedProject, websiteRecord).length, 1);
  assert.equal(entityBounds(dir, kinds, frozen, asAlice, [], above(namedProject), websiteRecord).length, 0);
  assert.equal(
    allowsSave(dir, kinds, movers, NO_LIMITS, policyFields, asAlice, [], namedProject, saving, facts, {
      kind: "update",
      stored: websiteRecord,
      sent: movedWebsite,
    }),
    false,
  );
  assert.equal(
    allowsSave(dir, kinds, twoOrgs, frozen, policyFields, asAlice, [], namedProject, saving, facts, {
      kind: "update",
      stored: websiteRecord,
      sent: movedWebsite,
    }),
    true,
  );
  assert.equal(
    allowsSave(dir, kinds, twoOrgs, acmeFrozen, policyFields, asAlice, [], namedProject, saving, facts, {
      kind: "update",
      stored: websiteRecord,
      sent: movedWebsite,
    }),
    false,
  );

  // Remove of actor record is placed from above; load is placed as itself.
  assert.equal(
    allowsOperationPlaced(dir, kinds, projectWriters, NO_LIMITS, asAlice, [], namedProject, removing, facts, {
      kind: "remove",
      stored: websiteRecord,
    }),
    false,
  );
  assert.equal(
    allowsOperationPlaced(dir, kinds, orgRemovers, NO_LIMITS, asAlice, [], namedProject, removing, facts, {
      kind: "remove",
      stored: websiteRecord,
    }),
    true,
  );
  assert.equal(
    allowsOperationPlaced(dir, kinds, projectWriters, NO_LIMITS, asAlice, [], namedProject, loading, facts, {
      kind: "load",
      stored: websiteRecord,
    }),
    true,
  );

  // User record rename/remove requires policy from above (admins).
  const aliceRecord = queryOf([["@id", "alice"]]);
  const aliceWithPolicy = queryOf([["@id", "alice"], ["@policy_id", "p-open"]]);
  assert.equal(
    allowsSave(dir, kinds, forAlice, NO_LIMITS, policyFields, asAlice, [], namedUser, saving, facts, {
      kind: "update",
      stored: aliceRecord,
      sent: aliceWithPolicy,
    }),
    false,
  );
  assert.equal(
    allowsSave(dir, kinds, administrators, NO_LIMITS, policyFields, asBob, [], namedUser, saving, facts, {
      kind: "update",
      stored: aliceRecord,
      sent: aliceWithPolicy,
    }),
    true,
  );

  // Bounded credential still barred on closed entity kind during save.
  const wide: Identification = { user: alice, credential: [[[], grant([[]])]] };
  assert.equal(
    allowsSave(dir, kinds, ownEverything, NO_LIMITS, policyFields, wide, [], apiToken, saving, facts, {
      kind: "create",
      sent: queryOf([["@user_id", "alice"]]),
    }),
    false,
  );

  // StarRecord (statement 56): '*' in id or another ownership field refuses save, own field is ignored.
  const starOrg = queryOf([["@id", "*"]]);
  const strayOrg = queryOf([["@id", "newco"], ["@project_id", "*"]]);
  const ownFieldOrg = queryOf([["@id", "newco"], ["@org_id", "*"]]);
  assert.equal(isStarRecord(kinds, namedOrg, starOrg), true);
  assert.equal(isStarRecord(kinds, namedOrg, strayOrg), true);
  assert.equal(isStarRecord(kinds, namedOrg, ownFieldOrg), false);
  assert.equal(
    allowsSave(dir, kinds, administrators, NO_LIMITS, policyFields, asBob, [], namedOrg, saving, facts, {
      kind: "create",
      sent: starOrg,
    }),
    false,
  );
  assert.equal(
    allowsSave(dir, kinds, administrators, NO_LIMITS, policyFields, asBob, [], namedOrg, saving, facts, {
      kind: "create",
      sent: strayOrg,
    }),
    false,
  );
  assert.equal(
    allowsSave(dir, kinds, administrators, NO_LIMITS, policyFields, asBob, [], namedOrg, saving, facts, {
      kind: "create",
      sent: ownFieldOrg,
    }),
    true,
  );
});

test("Memberships, read-time policy/bound verification (stmt 65), and system saves (stmt 66)", () => {
  const joinsDevelopers = queryOf([["@id", "m1"], ["@org_id", "acme"], ["@project_id", "website"]]);
  const joinsMembers = queryOf([["@id", "m2"], ["@org_id", "acme"]]);
  const joinsAdmins = queryOf([["@id", "m3"]]);
  const newMembership = queryOf([["@id", "m4"]]);

  assert.equal(carriesScopeOf(dir, kinds, membershipKind, joinsDevelopers, websiteDevelopers), true);
  assert.equal(carriesScopeOf(dir, kinds, membershipKind, joinsMembers, acmeMembers), true);
  assert.equal(carriesScopeOf(dir, kinds, membershipKind, joinsAdmins, admins), true);
  assert.equal(carriesScopeOf(dir, kinds, membershipKind, joinsMembers, acmeOnCall), true);
  assert.equal(carriesScopeOf(dir, kinds, membershipKind, joinsDevelopers, acmeMembers), false);
  assert.equal(carriesScopeOf(dir, kinds, membershipKind, joinsMembers, websiteDevelopers), false);

  assert.equal(
    allowsMembershipSave(
      dir,
      kinds,
      forAlice,
      NO_LIMITS,
      policyFields,
      asAlice,
      inWebsite,
      membershipKind,
      saving,
      facts,
      { kind: "create", sent: newMembership },
      websiteDevelopers,
    ),
    true,
  );
  assert.equal(
    allowsMembershipSave(
      dir,
      kinds,
      projectWriters,
      NO_LIMITS,
      policyFields,
      asAlice,
      inWebsite,
      membershipKind,
      saving,
      facts,
      { kind: "create", sent: newMembership },
      acmeMembers,
    ),
    false,
  );
  assert.equal(
    allowsMembershipSave(
      dir,
      kinds,
      orgWriters,
      NO_LIMITS,
      policyFields,
      asAlice,
      inAcme,
      membershipKind,
      saving,
      facts,
      { kind: "create", sent: newMembership },
      acmeMembers,
    ),
    true,
  );

  // Statement 65: read-time policy & bound checks re-verify naming-from-above.
  const developersRecord = queryOf([
    ["@id", "website-developers"],
    ["@org_id", "acme"],
    ["@project_id", "website"],
    ["@policy_id", "p-website"],
  ]);
  const developersAstray = queryOf([
    ["@id", "website-developers"],
    ["@org_id", "acme"],
    ["@project_id", "website"],
    ["@policy_id", "p-initech"],
  ]);
  assert.deepEqual(namedPolicy(kinds, roleRecord, policyStore, developersRecord, "policy_id"), grantsSave);
  assert.equal(namedPolicy(kinds, roleRecord, policyStore, developersAstray, "policy_id"), undefined);

  const readOwned = ownedByIn(
    kinds,
    storedBy(
      kinds,
      policyStore,
      (a) => (actorEq(a, websiteDevelopers) ? [roleRecord, developersRecord] : undefined),
      "policy_id",
    ),
    alice.id,
  );
  const astrayOwned = ownedByIn(
    kinds,
    storedBy(
      kinds,
      policyStore,
      (a) => (actorEq(a, websiteDevelopers) ? [roleRecord, developersAstray] : undefined),
      "policy_id",
    ),
    alice.id,
  );
  const websiteIssue = queryOf([["@id", "i1"], ["@org_id", "acme"], ["@project_id", "website"]]);
  assert.equal(allowsEntityIn(dir, kinds, readOwned, alice, [], issue, saving, facts, websiteIssue), true);
  assert.equal(allowsEntityIn(dir, kinds, astrayOwned, alice, [], issue, saving, facts, websiteIssue), false);

  const boundedWebsite = queryOf([["@id", "website"], ["@org_id", "acme"], ["@bound_id", "p-acme"]]);
  const astrayWebsite = queryOf([["@id", "website"], ["@org_id", "acme"], ["@bound_id", "p-initech"]]);
  const unstoredWebsite = queryOf([["@id", "website"], ["@org_id", "acme"], ["@bound_id", "p-missing"]]);

  const readLimits: Limits = {
    bound: boundBy(
      kinds,
      policyStore,
      (a) => (actorEq(a, website) ? [namedProject, boundedWebsite] : undefined),
      "bound_id",
      bob.id,
    ),
  };
  const astrayLimits: Limits = {
    bound: boundBy(
      kinds,
      policyStore,
      (a) => (actorEq(a, website) ? [namedProject, astrayWebsite] : undefined),
      "bound_id",
      bob.id,
    ),
  };
  const unstoredLimits: Limits = {
    bound: boundBy(
      kinds,
      policyStore,
      (a) => (actorEq(a, website) ? [namedProject, unstoredWebsite] : undefined),
      "bound_id",
      bob.id,
    ),
  };
  assert.deepEqual(astrayLimits.bound!(website), NOTHING);
  assert.deepEqual(unstoredLimits.bound!(website), NOTHING);
  assert.equal(readLimits.bound!(acme), undefined);
  assert.equal(
    allowsOperationBounded(dir, kinds, administrators, readLimits, asBob, [], issue, saving, facts, {
      kind: "create",
      written: websiteIssue,
    }),
    true,
  );
  assert.equal(
    allowsOperationBounded(dir, kinds, administrators, readLimits, asBob, [], issue, loading, facts, {
      kind: "load",
      stored: websiteIssue,
    }),
    false,
  );
  assert.equal(
    allowsOperationBounded(dir, kinds, administrators, astrayLimits, asBob, [], issue, saving, facts, {
      kind: "create",
      written: websiteIssue,
    }),
    false,
  );
  assert.equal(
    allowsOperationBounded(dir, kinds, administrators, unstoredLimits, asBob, [], issue, saving, facts, {
      kind: "create",
      written: websiteIssue,
    }),
    false,
  );

  // Statement 66: system saves bypass bounds & within, never fill acting user, keep 5 invariants.
  const systemSaves: Limits = { bound: frozen.bound!, system: grant([[["cmd", "save"]]]) };
  const newIssue = queryOf([["@id", "i6"]]);
  const newApiIssue = queryOf([["@id", "i7"], ["@project_id", "api"]]);
  const newProfile = queryOf([["@id", "pr1"]]);
  const ghostProfile = queryOf([["@id", "pr2"], ["@user_id", "ghost"]]);

  assert.equal(
    systemToStore(dir, kinds, inWebsite, issue, { kind: "create", sent: newIssue }).get("@org_id"),
    "acme",
  );
  assert.equal(
    systemToStore(dir, kinds, [], ownProfile, { kind: "create", sent: newProfile }).get("@user_id"),
    undefined,
  );
  assert.equal(
    allowsSystemSave(dir, kinds, systemSaves, carriedIn(policyStore), inWebsite, issue, saving, facts, {
      kind: "create",
      sent: newIssue,
    }),
    true,
  );
  // System save ignores Within (context is website, client gave api).
  assert.equal(
    allowsSystemSave(dir, kinds, systemSaves, policyFields, inWebsite, issue, saving, facts, {
      kind: "create",
      sent: newApiIssue,
    }),
    true,
  );
  // System save still refuses incomplete record (`ghost` has no record).
  assert.equal(
    allowsSystemSave(dir, kinds, { system: grant([[]]) }, policyFields, [], ownProfile, saving, facts, {
      kind: "create",
      sent: ghostProfile,
    }),
    false,
  );
  // AllowsSaveFrom dispatches system / identified / outside.
  assert.equal(
    allowsSaveFrom(
      dir,
      kinds,
      forAlice,
      systemSaves,
      policyFields,
      inWebsite,
      issue,
      saving,
      facts,
      { kind: "create", sent: newIssue },
      SYSTEM_ORIGIN,
    ),
    true,
  );
  assert.equal(
    allowsSaveFrom(
      dir,
      kinds,
      forAlice,
      systemSaves,
      policyFields,
      inWebsite,
      issue,
      saving,
      facts,
      { kind: "create", sent: newIssue },
      OUTSIDE_ORIGIN,
    ),
    false,
  );
  assert.equal(
    allowsSaveFrom(
      dir,
      kinds,
      forAlice,
      NO_LIMITS,
      policyFields,
      inWebsite,
      issue,
      saving,
      facts,
      { kind: "create", sent: newIssue },
      identifiedOrigin(asAlice),
    ),
    true,
  );
  assert.equal(
    allowsSystemMembershipSave(
      dir,
      kinds,
      systemSaves,
      policyFields,
      [],
      membershipKind,
      saving,
      facts,
      { kind: "create", sent: joinsDevelopers },
      websiteDevelopers,
    ),
    true,
  );
  assert.equal(
    allowsSystemMembershipSave(
      dir,
      kinds,
      { system: grant([[]]) },
      policyFields,
      [],
      membershipKind,
      saving,
      facts,
      { kind: "create", sent: joinsMembers },
      websiteDevelopers,
    ),
    false,
  );
});
