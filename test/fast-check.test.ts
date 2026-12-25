import test from "node:test";
import assert from "node:assert/strict";

import {
  NO_LIMITS,
  allowsEntityBounded,
  allowsMessageBounded,
  type Identification,
  type Limits,
} from "../src/bounds.ts";
import { completedFor, placeValues, type EntityKind } from "../src/context.ts";
import {
  boundedEntityKey,
  checkEntityBoundedPrepared,
  checkMessageBoundedPrepared,
  contextFixesPlaces,
  entityKey,
  messageKey,
  prepareEntityRequest,
  serializeBoundedEntityKey,
  serializeEntityKey,
  serializeMessageKey,
} from "../src/fast-check.ts";
import { requestFacts } from "../src/key.ts";
import { excluding, fixed, grant, type Policy, type StoredPolicy } from "../src/policy.ts";
import {
  CHOSEN,
  PLAIN,
  actor,
  actorEq,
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
const alice = actor("user", "alice");
const bob = actor("user", "bob");
const acme = actor("org", "acme");
const initech = actor("org", "initech");
const website = actor("project", "website");
const api = actor("project", "api");
const acmeMembers = actor("role", "acme-members");
const websiteDevelopers = actor("role", "website-developers");
const acmeOnCall = actor("duty", "acme-on-call");
const admins = actor("group", "admins");

const dir = directoryOfRecords(
  kinds,
  lookupActorMap([
    [alice, []],
    [bob, []],
    [acme, []],
    [initech, []],
    [website, [["org_id", "acme"]]],
    [api, [["org_id", "acme"]]],
    [acmeMembers, [["org_id", "acme"]]],
    [websiteDevelopers, [["org_id", "acme"], ["project_id", "website"]]],
    [acmeOnCall, [["org_id", "acme"]]],
    [admins, []],
  ]),
  [
    [alice, acmeMembers],
    [alice, websiteDevelopers],
    [alice, acmeOnCall],
    [bob, admins],
  ] as readonly Membership[],
);

const stored = lookupActorMap<StoredPolicy>([
  [acmeMembers, [[[[["cmd", fixed("load")]], [["cmd", fixed("report")]]], [[["@confidential", fixed(true)]]]]]],
  [websiteDevelopers, [[[[["cmd", fixed("save")]], [["cmd", fixed("load")]]], []]]],
  [acmeOnCall, [[[[["cmd", fixed("remove")]]], []]]],
  [admins, [[[[["cmd", fixed("load")]]], []]]],
]);
const forAlice = ownedBy(stored, alice.id);

const noWrites = excluding(grant([[]]), [[["cmd", "save"]], [["cmd", "remove"]]]);
const limits: Limits = {
  guard: [[["cmd", "report"]]],
  bound: (a): Policy | undefined => (actorEq(a, website) ? noWrites : undefined),
};

const factsFor = (user: typeof alice, ctx: Scope) =>
  queryOf(requestFacts(placeValues(kinds, completedFor(dir, user, ctx)), []));

test("Policy.entityKey, Policy.messageKey, and Directory.boundedEntityKey preserve type separation and congruence", () => {
  const pol = excluding(
    grant([[["cmd", "load"], ["@org_id", "acme"]]]),
    [[["@project.archived", true]]],
  );
  const msg = queryOf([["cmd", "load"]]);
  const act = queryOf([]);

  const ePassed = queryOf([["@org_id", "acme"], ["@project", true], ["@project.archived", false]]);
  const eOmitted = queryOf([["@org_id", "acme"]]);
  const eExtraUnrelated = queryOf([
    ["@org_id", "acme"],
    ["@project", true],
    ["@project.archived", false],
    ["@title", "ignored"],
  ]);

  // Same relevant values + excluded record presence => identical serialized entityKey.
  assert.equal(
    serializeEntityKey(entityKey(pol, msg, act, ePassed)),
    serializeEntityKey(entityKey(pol, msg, act, eExtraUnrelated)),
  );
  // Missing @project record flips missingExcludedRecords => distinct entityKey!
  assert.notEqual(
    serializeEntityKey(entityKey(pol, msg, act, ePassed)),
    serializeEntityKey(entityKey(pol, msg, act, eOmitted)),
  );

  // Type separation: 7 !== "7" and true !== "true".
  const kNum = serializeMessageKey(messageKey(pol, queryOf([["cmd", 7]]), act));
  const kStr = serializeMessageKey(messageKey(pol, queryOf([["cmd", "7"]]), act));
  assert.notEqual(kNum, kStr);

  // Composite boundedEntityKey agrees for entities that differ only in unreferenced fields.
  const who: Identification = { user: alice };
  const ctx: Scope = [["org", "acme"], ["project", "website"]];
  const acting = factsFor(alice, ctx);
  const i1 = queryOf([["@id", "i1"], ["@org_id", "acme"], ["@project_id", "website"], ["@title", "A"]]);
  const i2 = queryOf([["@id", "i2"], ["@org_id", "acme"], ["@project_id", "website"], ["@title", "B"]]);
  const i3 = queryOf([["@id", "i3"], ["@org_id", "acme"], ["@project_id", "api"], ["@title", "A"]]);

  const bk1 = boundedEntityKey(dir, kinds, forAlice, limits, who, ctx, issue, msg, acting, i1);
  const bk2 = boundedEntityKey(dir, kinds, forAlice, limits, who, ctx, issue, msg, acting, i2);
  const bk3 = boundedEntityKey(dir, kinds, forAlice, limits, who, ctx, issue, msg, acting, i3);
  assert.equal(serializeBoundedEntityKey(bk1), serializeBoundedEntityKey(bk2));
  assert.notEqual(serializeBoundedEntityKey(bk1), serializeBoundedEntityKey(bk3));
});

test("prepareEntityRequest (static & dynamic bounds) and checkMessageBoundedPrepared match plain checks identically", () => {
  assert.equal(contextFixesPlaces(kinds, [["org", "acme"], ["project", "website"]], issue), true);
  assert.equal(contextFixesPlaces(kinds, [["org", "acme"]], issue), false);

  const entities = [
    queryOf([["@id", "e1"], ["@org_id", "acme"], ["@project_id", "website"]]),
    queryOf([["@id", "e2"], ["@org_id", "acme"], ["@project_id", "website"], ["@confidential", true]]),
    queryOf([["@id", "e3"], ["@org_id", "acme"], ["@project_id", "api"]]),
    queryOf([["@id", "e4"], ["@org_id", "acme"], ["@project_id", "api"], ["@confidential", true]]),
    queryOf([["@id", "e5"], ["@org_id", "acme"], ["@project_id", "api"], ["@confidential", "true"]]),
    queryOf([["@id", "e6"], ["@org_id", "initech"], ["@project_id", "intranet"]]),
  ];

  const ids: readonly Identification[] = [
    { user: alice },
    { user: alice, credential: [[[["org", "acme"]], grant([[["cmd", "load"]]])]] },
    { user: alice, staff: bob },
    { user: alice, staff: actor("user", "ghost") },
    { user: alice, credential: [] },
  ];
  const contexts: readonly Scope[] = [
    [],
    [["org", "acme"]],
    [["project", "website"]],
    [["duty", "acme-on-call"]],
    [["org", "initech"], ["project", "website"]],
  ];
  const msgs = [
    queryOf([["cmd", "load"]]),
    queryOf([["cmd", "save"]]),
    queryOf([["cmd", "remove"]]),
    queryOf([["cmd", "report"]]),
  ];

  let sawStatic = false;
  let sawDynamic = false;

  for (const who of ids) {
    for (const ctx of contexts) {
      const acting = factsFor(who.user, ctx);
      for (const msg of msgs) {
        const req = prepareEntityRequest(dir, kinds, forAlice, limits, who, ctx, issue, msg, acting);
        if (req.useStaticBounds) sawStatic = true;
        else sawDynamic = true;

        for (const ent of entities) {
          const fast = req.check(ent);
          const oneShot = checkEntityBoundedPrepared(
            dir,
            kinds,
            forAlice,
            limits,
            who,
            ctx,
            issue,
            msg,
            acting,
            ent,
          );
          const plain = allowsEntityBounded(
            dir,
            kinds,
            forAlice,
            limits,
            who,
            ctx,
            issue,
            msg,
            acting,
            ent,
          );
          assert.equal(fast, plain);
          assert.equal(oneShot, plain);
        }

        assert.equal(
          checkMessageBoundedPrepared(dir, kinds, forAlice, limits, who, ctx, msg, acting),
          allowsMessageBounded(dir, kinds, forAlice, limits, who, ctx, msg, acting),
        );
        assert.equal(
          checkMessageBoundedPrepared(dir, kinds, forAlice, NO_LIMITS, who, ctx, msg, acting),
          allowsMessageBounded(dir, kinds, forAlice, NO_LIMITS, who, ctx, msg, acting),
        );
      }
    }
  }

  assert.equal(sawStatic, true, "expected static requestBounds path under ContextFixesPlaces");
  assert.equal(sawDynamic, true, "expected dynamic entityBounds path when context omits project");
});
