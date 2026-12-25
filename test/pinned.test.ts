import test from "node:test";
import assert from "node:assert/strict";

import {
  allowsEntityIn,
  allowsMessageIn,
  completedFor,
  placeValues,
  type EntityKind,
} from "../src/context.ts";
import { allowsEntity, allowsMessage } from "../src/entity.ts";
import { requestFacts } from "../src/key.ts";
import {
  allowsEntityPinned,
  allowsMessagePinned,
  credentialPinnedEntity,
  credentialPinnedMessage,
  directoryPinnedEntity,
  directoryPinnedMessage,
  isKindsWellNamed,
  namesKinds,
  noStarId,
  pinPolicyEntity,
  pinPolicyMessage,
  pinsEntity,
  pinsMessage,
  statesNoField,
} from "../src/pinned.ts";
import {
  definePolicy,
  excluding,
  fixed,
  grant,
  policyExclusions,
  policyGrants,
  type StoredPolicy,
} from "../src/policy.ts";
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
  type Scope,
} from "../src/reach.ts";
import { STAR, queryOf } from "../src/value.ts";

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

const factsFor = (user: typeof alice, ctx: Scope) =>
  queryOf(requestFacts(placeValues(kinds, completedFor(dir, user, ctx)), []));

test("pinsEntity, pinsMessage, pinPolicyEntity, and pinPolicyMessage (PinnedExamples.lean)", () => {
  assert.equal(isKindsWellNamed(kinds), true);
  assert.deepEqual(pinsEntity(kinds, issue, [["org", "acme"], ["project", "website"]]), [
    ["@org_id", "acme"],
    ["@project_id", "website"],
  ]);
  assert.equal(pinsEntity(kinds, settings, [["org", "acme"], ["project", "website"]]), undefined);
  assert.deepEqual(pinsEntity(kinds, projectRecord, [["org", "acme"], ["project", "website"]]), [
    ["@org_id", "acme"],
    ["@id", "website"],
  ]);
  assert.deepEqual(pinsEntity(kinds, issue, [["org", "acme"], ["duty", "acme-on-call"]]), [
    ["@org_id", "acme"],
    ["$duty", "acme-on-call"],
  ]);
  assert.deepEqual(pinsEntity(kinds, profile, [["user", "alice"]]), [["@user_id", "alice"]]);
  assert.equal(pinsEntity(kinds, issue, [["user", "alice"]]), undefined);
  assert.deepEqual(pinsMessage([["org", "acme"], ["project", "website"]]), [
    ["$org", "acme"],
    ["$project", "website"],
  ]);

  // Pinning merges overlapping keys, drops contradictions, tightens '*', leaves exclusions unpinned.
  assert.deepEqual(
    policyGrants(pinPolicyEntity(kinds, issue, [["org", "acme"]], grant([[["cmd", "load"], ["@org_id", "acme"]]]))),
    [[["cmd", "load"], ["@org_id", "acme"]]],
  );
  assert.deepEqual(
    policyGrants(pinPolicyEntity(kinds, issue, [["org", "acme"]], grant([[["cmd", "load"], ["@org_id", "initech"]]]))),
    [],
  );
  assert.deepEqual(
    policyGrants(pinPolicyEntity(kinds, issue, [["org", "acme"]], grant([[["cmd", "load"], ["@org_id", STAR]]]))),
    [[["cmd", "load"], ["@org_id", "acme"]]],
  );

  const notApi = excluding(grant([[["cmd", "load"]]]), [[["@project_id", "api"]]]);
  const pinnedNotApi = pinPolicyEntity(kinds, issue, [["org", "acme"]], notApi);
  assert.deepEqual(policyGrants(pinnedNotApi), [[["cmd", "load"], ["@org_id", "acme"]]]);
  assert.deepEqual(policyExclusions(pinnedNotApi), [[["@project_id", "api"]]]);
  assert.equal(definePolicy(pinnedNotApi).ok, true);

  const pinnedMsg = pinPolicyMessage([["org", "acme"], ["project", "website"]], forAlice(websiteDevelopers));
  assert.deepEqual(policyGrants(pinnedMsg), [
    [["cmd", "save"], ["$org", "acme"], ["$project", "website"]],
  ]);
});

test("directoryPinnedEntity, directoryPinnedMessage, guarded pinned checks, and credential pinning", () => {
  const aliceIssuePol = directoryPinnedEntity(dir, kinds, forAlice, alice, issue);
  assert.equal(definePolicy(aliceIssuePol).ok, true);
  assert.deepEqual(policyGrants(aliceIssuePol), [
    [["cmd", "load"], ["@org_id", "acme"]],
    [["cmd", "report"], ["@org_id", "acme"]],
    [["cmd", "save"], ["@org_id", "acme"], ["@project_id", "website"]],
    [["cmd", "remove"], ["@org_id", "acme"], ["$duty", "acme-on-call"]],
    [["cmd", "load"], ["@org_id", "initech"]],
  ]);

  const aliceMsgPol = directoryPinnedMessage(dir, forAlice, alice);
  assert.equal(definePolicy(aliceMsgPol).ok, true);
  assert.equal(noStarId(dir, alice), true);
  assert.equal(namesKinds(dir, kinds, alice), true);
  assert.equal(statesNoField(kinds, issue, factsFor(alice, [["org", "acme"]])), true);

  const websiteIssue = queryOf([["@id", "i1"], ["@org_id", "acme"], ["@project_id", "website"]]);
  const apiIssue = queryOf([["@id", "i2"], ["@org_id", "acme"], ["@project_id", "api"]]);
  const initechIssue = queryOf([["@id", "i3"], ["@org_id", "initech"], ["@project_id", "intranet"]]);

  const contexts: readonly Scope[] = [
    [],
    [["org", "acme"]],
    [["org", "initech"]],
    [["duty", "acme-on-call"]],
    [["org", "initech"], ["project", "website"]],
  ];
  const messages = [
    queryOf([["cmd", "load"]]),
    queryOf([["cmd", "save"]]),
    queryOf([["cmd", "remove"]]),
    queryOf([["cmd", "report"]]),
    queryOf([["cmd", "greet"]]),
  ];

  // Exact equivalence between pinned and plain checks across contexts, messages, and entities.
  for (const ctx of contexts) {
    const fAlice = factsFor(alice, ctx);
    const fBob = factsFor(bob, ctx);
    for (const msg of messages) {
      assert.equal(
        allowsMessagePinned(dir, kinds, forAlice, alice, ctx, msg, fAlice),
        allowsMessageIn(dir, kinds, forAlice, alice, ctx, msg, fAlice),
      );
      assert.equal(
        allowsMessagePinned(dir, kinds, forBob, bob, ctx, msg, fBob),
        allowsMessageIn(dir, kinds, forBob, bob, ctx, msg, fBob),
      );
      for (const ent of [websiteIssue, apiIssue, initechIssue]) {
        assert.equal(
          allowsEntityPinned(dir, kinds, forAlice, alice, ctx, issue, msg, fAlice, ent),
          allowsEntityIn(dir, kinds, forAlice, alice, ctx, issue, msg, fAlice, ent),
        );
        assert.equal(
          allowsEntityPinned(dir, kinds, forBob, bob, ctx, issue, msg, fBob, ent),
          allowsEntityIn(dir, kinds, forBob, bob, ctx, issue, msg, fBob, ent),
        );
      }
    }
  }

  // Credential pinning (BoundsExamples.lean).
  const loadsOnly = grant([[["cmd", "load"]]]);
  const credEnt = credentialPinnedEntity(kinds, issue, [[[["org", "acme"]], loadsOnly]]);
  assert.equal(allowsEntity(credEnt, queryOf([["cmd", "load"]]), queryOf([]), websiteIssue), true);
  assert.equal(allowsEntity(credEnt, queryOf([["cmd", "save"]]), queryOf([]), websiteIssue), false);
  assert.equal(allowsEntity(credEnt, queryOf([["cmd", "load"]]), queryOf([]), initechIssue), false);

  const credMsg = credentialPinnedMessage([
    [[], excluding(grant([[]]), [[["cmd", "greet"]]])],
  ]);
  assert.equal(allowsMessage(credMsg, queryOf([["cmd", "report"]]), queryOf([])), true);
  assert.equal(allowsMessage(credMsg, queryOf([["cmd", "greet"]]), queryOf([])), false);

  // Precondition guard regression: forged acting facts violating StatesNoField / Placed
  // MUST fall back to plain evaluators and never grant what plain denies.
  const onlyAcmeOwned = (target: Actor) =>
    actorEq(target, acmeMembers) ? grant([[["cmd", "report"]]]) : NOTHING;
  const forgedFieldActing = queryOf([["@org_id", "acme"]]);
  const reportMsg = queryOf([["cmd", "report"]]);
  assert.equal(
    allowsEntityIn(dir, kinds, onlyAcmeOwned, alice, [], issue, reportMsg, forgedFieldActing, initechIssue),
    false,
  );
  assert.equal(
    allowsEntityPinned(dir, kinds, onlyAcmeOwned, alice, [], issue, reportMsg, forgedFieldActing, initechIssue),
    false,
  );

  const forgedSystemActing = queryOf([["$org", "acme"]]);
  assert.equal(
    allowsMessageIn(dir, kinds, onlyAcmeOwned, alice, [], reportMsg, forgedSystemActing),
    false,
  );
  assert.equal(
    allowsMessagePinned(dir, kinds, onlyAcmeOwned, alice, [], reportMsg, forgedSystemActing),
    false,
  );
});
