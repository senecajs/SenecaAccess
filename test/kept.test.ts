import assert from "node:assert/strict";
import test from "node:test";
import {
  ALWAYS,
  EXACT_STORE,
  ImmutableVersionCache,
  KeptAccessCache,
  NO_LIMITS,
  NOTHING,
  PLAIN,
  StampedCounter,
  actor,
  actorCacheKey,
  actorEq,
  allowsEntityBounded,
  allowsOperationBounded,
  areValidRevisionStamps,
  buildKeptDirectory,
  carried,
  checkedFacts,
  covers,
  currentVersion,
  directoryOfRecords,
  entityBoundsActors,
  fastKeyedLimitedBounded,
  fastLimitedBounded,
  fastVisibleBounded,
  grant,
  historyHolds,
  historyStored,
  inForce,
  inForceEntityCacheKey,
  inForceMessageCacheKey,
  isDataFirst,
  isFreshFor,
  isHistoryRises,
  isHistoryUnchanged,
  isMirrorHistoryFresh,
  isNeverBack,
  isNeverFalls,
  isValidStamp,
  isVersionsFixed,
  keptCopy,
  knownOfPassed,
  lookupActorMap,
  mapHistory,
  messageBoundsActors,
  policiesEqual,
  queryOf,
  visibleBounded,
  withMemberships,
  writtenLeOfAge,
  type Actor,
  type EntityKind,
  type KeptRecords,
  type Kinds,
  type Limits,
  type Policy,
  type PolicyVersions,
  type StampHistory,
  type StoreKeys,
} from "../src/index.ts";

function makeKeptExamplesFixture() {
  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "group", sort: PLAIN, requires: ["org"] },
  ];
  const issue: EntityKind = { carries: ["org", "project"], closed: false };
  const settings: EntityKind = { carries: ["org"], closed: false };

  const alice = actor("user", "alice");
  const bob = actor("user", "bob");
  const acme = actor("org", "acme");
  const website = actor("project", "website");
  const api = actor("project", "api");
  const initech = actor("org", "initech");
  const projectX = actor("project", "x");
  const acmeMembers = actor("group", "acme_members");
  const websiteDevs = actor("group", "website_developers");
  const admins = actor("group", "admins");

  const allActors: Actor[] = [
    alice,
    bob,
    acme,
    website,
    api,
    initech,
    projectX,
    acmeMembers,
    websiteDevs,
    admins,
  ];

  const records = lookupActorMap([
    [alice, []],
    [bob, []],
    [acme, []],
    [website, [["org_id", "acme"]]],
    [api, [["org_id", "acme"]]],
    [initech, []],
    [projectX, [["org_id", "initech"]]],
    [acmeMembers, [["org_id", "acme"]]],
    [websiteDevs, [["org_id", "acme"], ["project_id", "website"]]],
    [admins, [["org_id", "acme"]]],
  ]);
  const memberships = [
    [alice, acmeMembers],
    [alice, websiteDevs],
    [bob, admins],
  ] as const;

  const dir = directoryOfRecords(kinds, records, memberships);

  const loadIssue = grant([[["sys", "entity"], ["cmd", "load"], ["name", "issue"]]]);
  const saveIssue = grant([[["sys", "entity"], ["cmd", "save"], ["name", "issue"]]]);
  const loadSettings = grant([[["sys", "entity"], ["cmd", "load"], ["name", "settings"]]]);

  const forAlice = (target: Actor): Policy => {
    if (actorEq(target, acmeMembers)) return loadIssue;
    if (actorEq(target, websiteDevs)) return saveIssue;
    if (actorEq(target, admins)) return loadSettings;
    return NOTHING;
  };

  const websiteIssue = queryOf(
    checkedFacts([["id", "i1"], ["org_id", "acme"], ["project_id", "website"]], [], []),
  );
  const secondIssue = queryOf(
    checkedFacts([["id", "i2"], ["org_id", "acme"], ["project_id", "website"]], [], []),
  );
  const apiIssue = queryOf(
    checkedFacts([["id", "i3"], ["org_id", "acme"], ["project_id", "api"]], [], []),
  );
  const initechIssue = queryOf(
    checkedFacts([["id", "i4"], ["org_id", "initech"], ["project_id", "x"]], [], []),
  );
  const initechSettings = queryOf(
    checkedFacts([["id", "s1"], ["org_id", "initech"]], [], []),
  );

  const loadMsg = new Map<string, string>([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "issue"],
  ]);
  const loadSettingsMsg = new Map<string, string>([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "settings"],
  ]);
  const acting = new Map<string, string>();

  return {
    kinds,
    issue,
    settings,
    alice,
    bob,
    acme,
    website,
    initech,
    acmeMembers,
    websiteDevs,
    admins,
    allActors,
    records,
    memberships,
    dir,
    loadIssue,
    saveIssue,
    loadSettings,
    forAlice,
    websiteIssue,
    secondIssue,
    apiIssue,
    initechIssue,
    initechSettings,
    loadMsg,
    loadSettingsMsg,
    acting,
  };
}

test("Stage 7A: kept policies, memberships, FreshFor, stale bounds, and inForce congruence keys (KeptExamples §1-5)", () => {
  const f = makeKeptExamplesFixture();
  const asAlice = { user: f.alice };

  // 1. Stale policy for unreached actor (`admins`) agrees; stale policy for reached actor (`acmeMembers`) disagrees!
  const staleElsewhere = (t: Actor): Policy => (actorEq(t, f.admins) ? NOTHING : f.forAlice(t));
  const staleMembers = (t: Actor): Policy => (actorEq(t, f.acmeMembers) ? NOTHING : f.forAlice(t));

  const keptDir = buildKeptDirectory(f.dir, f.alice);
  assert.equal(covers(f.dir, f.alice, keptCopy(f.memberships, f.alice)), true);
  assert.equal(isFreshFor(f.dir, f.forAlice, f.alice, keptDir, staleElsewhere, f.allActors), true);
  assert.equal(isFreshFor(f.dir, f.forAlice, f.alice, keptDir, staleMembers, f.allActors), false);

  // `visibleBounded` & `allowsOperationBounded` exact parity under `FreshFor`
  const list = [f.websiteIssue, f.secondIssue, f.apiIssue, f.initechIssue];
  assert.deepEqual(
    visibleBounded(keptDir, f.kinds, staleElsewhere, NO_LIMITS, asAlice, [], f.issue, f.loadMsg, f.acting, list),
    visibleBounded(f.dir, f.kinds, f.forAlice, NO_LIMITS, asAlice, [], f.issue, f.loadMsg, f.acting, list),
  );
  assert.equal(
    allowsOperationBounded(
      keptDir,
      f.kinds,
      staleElsewhere,
      NO_LIMITS,
      asAlice,
      [],
      f.issue,
      f.loadMsg,
      f.acting,
      { kind: "load", stored: f.apiIssue },
    ),
    true,
  );
  // Counterexample: `staleMembers` wrongly refuses `apiIssue`!
  assert.equal(
    allowsEntityBounded(f.dir, f.kinds, staleMembers, NO_LIMITS, asAlice, [], f.issue, f.loadMsg, f.acting, f.apiIssue),
    false,
  );

  // 2. Counterexample `afterLeaving`: alice leaves `acmeMembers` -> stale kept copy fails `Covers` & escalates!
  const afterLeaving = withMemberships(f.dir, [[f.alice, f.websiteDevs], [f.bob, f.admins]]);
  assert.equal(covers(afterLeaving, f.alice, keptDir.memberships), false);
  assert.equal(
    isFreshFor(afterLeaving, f.forAlice, f.alice, keptDir, f.forAlice, f.allActors),
    false,
  );
  assert.equal(
    allowsEntityBounded(afterLeaving, f.kinds, f.forAlice, NO_LIMITS, asAlice, [], f.issue, f.loadMsg, f.acting, f.apiIssue),
    false,
  );
  assert.equal(
    allowsEntityBounded(keptDir, f.kinds, f.forAlice, NO_LIMITS, asAlice, [], f.issue, f.loadMsg, f.acting, f.apiIssue),
    true,
  );

  // 3. Kept bounds (`staleBounds` agrees on `websiteIssue`, disagrees on `initechSettings`)
  const frozen: Limits = {
    bound: (t) => (actorEq(t, f.website) ? f.loadIssue : undefined),
  };
  const staleBounds: Limits = {
    bound: (t) =>
      actorEq(t, f.website) ? f.loadIssue : actorEq(t, f.initech) ? NOTHING : undefined,
  };
  assert.equal(
    allowsEntityBounded(keptDir, f.kinds, staleElsewhere, staleBounds, asAlice, [], f.issue, f.loadMsg, f.acting, f.websiteIssue),
    allowsEntityBounded(f.dir, f.kinds, f.forAlice, frozen, asAlice, [], f.issue, f.loadMsg, f.acting, f.websiteIssue),
  );
  const websiteBoundActors = entityBoundsActors(f.dir, f.kinds, asAlice, f.issue, f.websiteIssue);
  assert.equal(websiteBoundActors.some((a) => actorEq(a, f.initech)), false);
  const initechBoundActors = entityBoundsActors(f.dir, f.kinds, asAlice, f.settings, f.initechSettings);
  assert.equal(initechBoundActors.some((a) => actorEq(a, f.initech)), true);
  assert.ok(messageBoundsActors(f.dir, f.kinds, asAlice, [["org", "acme"]]).some((a) => actorEq(a, f.acme)));

  // 4. `inForce_congr_completed` & `inForceMessage_congr_completed` cache keys
  assert.equal(
    inForceEntityCacheKey(f.kinds, f.dir, f.alice, [], f.issue, f.websiteIssue),
    inForceEntityCacheKey(f.kinds, f.dir, f.alice, [], f.issue, f.secondIssue),
  );
  assert.deepEqual(
    inForce(f.dir, f.kinds, f.alice, [], f.issue, f.websiteIssue),
    inForce(f.dir, f.kinds, f.alice, [], f.issue, f.secondIssue),
  );
  assert.notEqual(
    inForceEntityCacheKey(f.kinds, f.dir, f.alice, [], f.issue, f.websiteIssue),
    inForceEntityCacheKey(f.kinds, f.dir, f.alice, [], f.issue, f.apiIssue),
  );
  assert.equal(
    inForceMessageCacheKey(f.dir, f.alice, [["org", "acme"]]),
    inForceMessageCacheKey(f.dir, f.alice, [["org", "acme"], ["org", "acme"]]),
  );
  // Type-tagged actor cache keys distinguish numeric 1 from string "1"
  assert.notEqual(actorCacheKey(actor("user", 1)), actorCacheKey(actor("user", "1")));
  assert.equal(policiesEqual(f.loadIssue, grant([[["sys", "entity"], ["cmd", "load"], ["name", "issue"]]])), true);
  assert.equal(policiesEqual(f.loadIssue, f.saveIssue), false);
});

test("Stage 7A: immutable PolicyVersions (Fixed vs overwritten) and ImmutableVersionCache (KeptExamples §6)", () => {
  const one: PolicyVersions<string> = {
    version: (n) => (n === 1 ? "members load" : undefined),
    head: 1,
  };
  const two: PolicyVersions<string> = {
    version: (n) => (n === 1 ? "members load" : n === 2 ? "members load and save" : undefined),
    head: 2,
  };
  const overwritten: PolicyVersions<string> = {
    version: (n) => (n === 1 ? "members load and save" : undefined),
    head: 1,
  };

  assert.equal(isVersionsFixed(one, two, [1, 2]), true);
  assert.equal(currentVersion(two), "members load and save");
  assert.equal(isVersionsFixed(one, overwritten, [1]), false);
  assert.equal(overwritten.head, one.head);
  assert.notEqual(currentVersion(overwritten), one.version(1));

  // ImmutableVersionCache caches by (scopeKey, versionNumber) and only reloads when head advances
  let reads = 0;
  const cache = new ImmutableVersionCache<string>(4);
  const countingOne: PolicyVersions<string> = {
    head: 1,
    version: (n) => {
      reads++;
      return one.version(n);
    },
  };
  assert.equal(cache.getOrLoad("acme_members", countingOne), "members load");
  assert.equal(cache.getOrLoad("acme_members", countingOne), "members load");
  assert.equal(reads, 1, "immutable version 1 must be served from cache");
  const countingTwo: PolicyVersions<string> = {
    head: 2,
    version: (n) => {
      reads++;
      return two.version(n);
    },
  };
  assert.equal(cache.getOrLoad("acme_members", countingTwo), "members load and save");
  assert.equal(reads, 2, "head bump to version 2 loads new version");
  assert.equal(cache.get("acme_members", 1), "members load");
});

test("Stage 7A: StampHistory (steady, numberFirst, stopped + maxAge, putBack, Rises, torn-read counterexample, Mirror sync) (KeptExamples §7-8)", () => {
  const moments = [0, 1, 2, 3, 4, 5, 6, 9, 60];

  // 1. `steady`: data written at t=2, counter bumped at t=3
  const steady: StampHistory<string> = {
    states: (c) => (c === 0 ? "before" : "after"),
    written: (t) => (t < 2 ? 0 : 1),
    counted: (t) => (t < 3 ? 0 : 1),
  };
  assert.equal(isDataFirst(steady, moments), true);
  assert.equal(isNeverBack(steady, moments), true);
  assert.equal(isNeverFalls(steady, moments), true);
  // In-flight write edge case at t=2: Holds(1, 2) is true, yet stored(1) != stored(fresh) for all fresh >= 2!
  assert.equal(historyHolds(steady, 1, 2), true);
  assert.equal(historyStored(steady, 1), "before");
  assert.equal(historyStored(steady, 2), "after");
  assert.equal(isHistoryUnchanged(steady, 2, 2), false);
  // Wrong read order (read=1 < numbered=4) violates Holds(1, 4)
  assert.equal(historyHolds(steady, 1, 4), false);

  // Installation counter rising 40 -> 41 at t=3 satisfies Rises; constant counter fails Rises!
  const installation = (t: number) => (t < 3 ? 40 : 41);
  assert.equal(isHistoryRises(steady, installation, moments), true);
  assert.equal(isHistoryRises(steady, () => 40, moments), false);
  assert.equal(historyHolds(steady, 4, 5), true);

  // 2. Counterexample `numberFirst`: counter bumped BEFORE data write -> fails DataFirst!
  const numberFirst: StampHistory<string> = {
    states: (c) => (c === 0 ? "before" : "after"),
    written: (t) => (t < 2 ? 0 : 1),
    counted: (t) => (t < 1 ? 0 : 1),
  };
  assert.equal(isDataFirst(numberFirst, moments), false);
  assert.equal(historyHolds(numberFirst, 1, 9), false);

  // 3. Counterexample `stopped`: writer crashes before bumping counter -> maxAge bounds staleness!
  const stopped: StampHistory<string> = {
    states: (c) => (c === 0 ? "before" : "after"),
    written: (t) => (t < 2 ? 0 : 1),
    counted: () => 0,
  };
  assert.equal(historyHolds(stopped, 1, 60), true);
  assert.notEqual(historyStored(stopped, 1), historyStored(stopped, 60));
  assert.equal(writtenLeOfAge(stopped, 56, 60, 5), true);
  assert.equal(writtenLeOfAge(stopped, 1, 60, 5), false);

  // 4. `putBack`: restoring old value is a new monotonic write (written=2, counted=2)
  const putBack: StampHistory<string> = {
    states: (c) => (c === 1 ? "new" : "old"),
    written: (t) => (t < 2 ? 0 : t < 4 ? 1 : 2),
    counted: (t) => (t < 3 ? 0 : t < 5 ? 1 : 2),
  };
  assert.equal(isDataFirst(putBack, moments), true);
  assert.equal(isNeverBack(putBack, moments), true);
  assert.equal(isNeverFalls(putBack, moments), true);
  assert.equal(historyStored(putBack, 5), historyStored(putBack, 0));

  // 5. `freshFor_of_stamped` positive (`recordsHistory` only changes unreached `admins`) + `bobHistory` + torn-read counterexample
  const f = makeKeptExamplesFixture();
  const recordsHistory: StampHistory<KeptRecords> = {
    states: (c) => ({
      scope: f.dir.scope,
      owned: (a) => (c === 0 ? f.forAlice(a) : actorEq(a, f.admins) ? NOTHING : f.forAlice(a)),
    }),
    written: (t) => (t < 2 ? 0 : 1),
    counted: (t) => (t < 3 ? 0 : 1),
  };
  // Projected history on reached `acmeMembers` is unchanged across [1..5]!
  const acmeMembersOwned = mapHistory((r: KeptRecords) => r.owned(f.acmeMembers), recordsHistory);
  assert.equal(isHistoryUnchanged(acmeMembersOwned, 1, 5, policiesEqual), true);
  const keptAt1 = historyStored(recordsHistory, 1);
  const liveAt5 = historyStored(recordsHistory, 5);
  assert.equal(
    isFreshFor(
      { scope: liveAt5.scope, memberships: f.memberships },
      liveAt5.owned,
      f.alice,
      buildKeptDirectory({ scope: keptAt1.scope, memberships: f.memberships }, f.alice),
      keptAt1.owned,
      f.allActors,
    ),
    true,
  );

  // `bobHistory`: removing `bob`'s scope violates universal `sameScope` -> `isFreshFor` is false!
  const keptWithoutBob = {
    scope: (a: Actor) => (actorEq(a, f.bob) ? undefined : f.dir.scope(a)),
    memberships: keptCopy(f.memberships, f.alice),
  };
  assert.equal(isFreshFor(f.dir, f.forAlice, f.alice, keptWithoutBob, f.forAlice, f.allActors), false);

  // Cross-history torn-read counterexample (`leavingReach` + `grantHistory`):
  // alice leaves acmeMembers at t=2/3; acmeMembers gains loadIssue at t=4/5.
  // Mixing stale reach from t=1 with newer policy from t=5 allows `apiIssue` — a state that NEVER existed!
  const leavingReach: StampHistory<readonly (readonly [Actor, Actor])[]> = {
    states: (c) => (c === 0 ? keptCopy(f.memberships, f.alice) : [[f.alice, f.websiteDevs]]),
    written: (t) => (t < 2 ? 0 : 1),
    counted: (t) => (t < 3 ? 0 : 1),
  };
  const grantHistory: StampHistory<(a: Actor) => Policy> = {
    states: (c) => (a) => (c === 0 ? NOTHING : actorEq(a, f.acmeMembers) ? f.loadIssue : NOTHING),
    written: (t) => (t < 4 ? 0 : 1),
    counted: (t) => (t < 5 ? 0 : 1),
  };
  // At EVERY single moment t in [0..6], plain check refuses apiIssue!
  for (let t = 0; t <= 6; t++) {
    const dirT = withMemberships(f.dir, historyStored(leavingReach, t));
    assert.equal(
      allowsEntityBounded(dirT, f.kinds, historyStored(grantHistory, t), NO_LIMITS, { user: f.alice }, [], f.issue, f.loadMsg, f.acting, f.apiIssue),
      false,
      `Plain check must refuse apiIssue at moment t=${t}`,
    );
  }
  // Yet torn mix (reach@1 + grant@5) wrongly allows apiIssue, and `Unchanged(1, 6)` is FALSE on leavingReach!
  const tornDir = withMemberships(f.dir, historyStored(leavingReach, 1));
  assert.equal(
    allowsEntityBounded(tornDir, f.kinds, historyStored(grantHistory, 5), NO_LIMITS, { user: f.alice }, [], f.issue, f.loadMsg, f.acting, f.apiIssue),
    true,
  );
  assert.equal(isHistoryUnchanged(leavingReach, 1, 6), false);

  // 6. `Mirror.synced_of_history_unchanged` link
  assert.equal(isMirrorHistoryFresh(steady, 4, 3, 5, [0, 1, 2, 3, 4, 5]), true);
  assert.equal(isMirrorHistoryFresh(steady, 1, 2, 5, [0, 1, 2, 3, 4, 5]), false);
});

test("Stage 7B: StampedCounter DataFirst writes, KeptAccessCache holds_of_numbered read order, max-age, behind-stamp, and eviction", async () => {
  const f = makeKeptExamplesFixture();
  assert.equal(isValidStamp(0), true);
  assert.equal(isValidStamp(-1), false);
  assert.equal(isValidStamp(1.5), false);
  assert.equal(isValidStamp(Number.NaN), false);
  assert.equal(areValidRevisionStamps({ reach: 1, records: 2 }), true);
  assert.equal(areValidRevisionStamps({ reach: 1, records: 2, bounds: -1 }), false);

  // StampedCounter enforces DataFirst (mutate data FIRST, bump LAST; never bump on throw)
  const reachCounter = new StampedCounter(0);
  const recordsCounter = new StampedCounter(0);
  const writeEvents: string[] = [];
  reachCounter.applyWrite(() => {
    writeEvents.push(`write-at-${reachCounter.current}`);
  });
  assert.deepEqual(writeEvents, ["write-at-0"]);
  assert.equal(reachCounter.current, 1);
  assert.throws(() =>
    reachCounter.applyWrite(() => {
      throw new Error("boom");
    }),
  );
  assert.equal(reachCounter.current, 1, "failed write must not bump revision stamp");

  // KeptAccessCache enforces numbered <= read ordering, hit/stale/expired metrics, and eviction
  const cache = new KeptAccessCache<{ readonly tag: string }>({ maxUsers: 2 });
  const readOrder: string[] = [];
  const res1 = cache.refreshSync({
    user: f.alice,
    readStampsFirst: () => {
      readOrder.push("stamp");
      return { reach: reachCounter.current, records: recordsCounter.current };
    },
    readLiveDataAfter: () => {
      readOrder.push("data");
      return { directory: f.dir, owned: f.forAlice, domain: { tag: "v1" } };
    },
    nowMs: 1_000,
    requestedStamps: { reach: 1, records: 0 },
  });
  assert.deepEqual(readOrder, ["stamp", "data"], "must read stamps BEFORE data (holds_of_numbered)");
  assert.equal(res1?.meetsRequested, true);
  assert.equal(cache.isFresh(f.alice, { reach: 1, records: 0 }, 2_000, 60_000), true);

  // Hit on same stamp within maxAge
  const hit = cache.lookup(f.alice, { reach: 1, records: 0 }, 2_000, 60_000);
  assert.equal(hit.status, "hit");
  assert.equal(cache.metrics.hits, 1);

  // Stale when stamp bumps
  const stale = cache.lookup(f.alice, { reach: 2, records: 0 }, 2_000, 60_000);
  assert.equal(stale.status, "stale");
  assert.equal(cache.metrics.staleRejections, 1);

  // Re-warm and verify max-age expiry (`written_le_of_age`) even when stamp did NOT advance!
  await cache.refreshAsync({
    user: f.alice,
    readStampsFirst: async () => ({ reach: 1, records: 0 }),
    readLiveDataAfter: async () => ({ directory: f.dir, owned: f.forAlice, domain: { tag: "v2" } }),
    nowMs: () => 5_000,
  });
  assert.equal(cache.lookup(f.alice, { reach: 1, records: 0 }, 66_000, 60_000).status, "expired");
  assert.equal(cache.metrics.ageExpirations, 1);

  // Behind-requested stamp (replica lag) signals meetsRequested: false and does NOT poison cache under higher stamp!
  const behind = cache.refreshSync({
    user: f.alice,
    readStampsFirst: () => ({ reach: 1, records: 0 }),
    readLiveDataAfter: () => ({ directory: f.dir, owned: f.forAlice, domain: { tag: "lag" } }),
    nowMs: 70_000,
    requestedStamps: { reach: 5, records: 0 },
  });
  assert.equal(behind?.meetsRequested, false);
  assert.equal(cache.metrics.behindStampRejections, 1);
  assert.equal(cache.isFresh(f.alice, { reach: 5, records: 0 }, 70_001, 60_000), false);

  // Bounded maxUsers eviction
  cache.refreshSync({
    user: f.bob,
    readStampsFirst: () => ({ reach: 1, records: 0 }),
    readLiveDataAfter: () => ({ directory: f.dir, owned: f.forAlice, domain: { tag: "bob" } }),
    nowMs: 70_000,
  });
  cache.refreshSync({
    user: actor("user", "carol"),
    readStampsFirst: () => ({ reach: 1, records: 0 }),
    readLiveDataAfter: () => ({ directory: f.dir, owned: f.forAlice, domain: { tag: "carol" } }),
    nowMs: 70_000,
  });
  assert.equal(cache.size, 2);
  assert.equal(cache.metrics.evictions, 1);
});

test("Stage 7B: fastVisibleBounded, fastLimitedBounded, fastKeyedLimitedBounded with fresh and stale keptDir/keptOwned", () => {
  const f = makeKeptExamplesFixture();
  const entities = [f.websiteIssue, f.secondIssue, f.apiIssue, f.initechIssue];
  const rank = (e: ReadonlyMap<string, unknown>) => {
    const id = String(e.get("@id"));
    return id === "i1" ? 1 : id === "i2" ? 2 : id === "i3" ? 3 : 4;
  };
  const keys: StoreKeys = {
    keyable: (v) => typeof v === "string" || typeof v === "number",
    required: [],
    indexes: [{ partition: ["org_id"] }],
  };
  const known = knownOfPassed(f.loadMsg, [], [], []);
  const freshKeptDir = buildKeptDirectory(f.dir, f.alice);
  const freshKeptOwned = (t: Actor): Policy => (actorEq(t, f.admins) ? NOTHING : f.forAlice(t));

  // 1. Fresh keptDir + fresh keptOwned matches plain identically across all 3 master pipelines!
  const freshParams = {
    dir: f.dir,
    keptDir: freshKeptDir,
    kinds: f.kinds,
    owned: f.forAlice,
    keptOwned: freshKeptOwned,
    limits: NO_LIMITS,
    who: { user: f.alice },
    context: [] as const,
    entityKind: f.issue,
    known,
    appQuery: ALWAYS,
    store: EXACT_STORE,
    entities,
  };
  assert.deepEqual(
    fastVisibleBounded({ ...freshParams, useFastPath: true }),
    fastVisibleBounded({ ...freshParams, useFastPath: false }),
  );
  assert.deepEqual(
    fastLimitedBounded({ ...freshParams, limit: 2, useFastPath: true }),
    fastLimitedBounded({ ...freshParams, limit: 2, useFastPath: false }),
  );
  assert.deepEqual(
    fastKeyedLimitedBounded({ ...freshParams, rank, keys, limit: 2, useFastPath: true }),
    fastKeyedLimitedBounded({ ...freshParams, rank, keys, limit: 2, useFastPath: false }),
  );

  // 2. Stale keptDir (afterLeaving!) or stale keptOwned (`staleMembers`) safely falls back to plain!
  const afterLeavingDir = withMemberships(f.dir, [[f.alice, f.websiteDevs], [f.bob, f.admins]]);
  const staleOwned = (t: Actor): Policy => (actorEq(t, f.acmeMembers) ? NOTHING : f.forAlice(t));
  for (const staleCase of [
    { dir: afterLeavingDir, keptDir: freshKeptDir, owned: f.forAlice, keptOwned: f.forAlice },
    { dir: f.dir, keptDir: freshKeptDir, owned: f.forAlice, keptOwned: staleOwned },
  ]) {
    const p = { ...freshParams, ...staleCase };
    assert.deepEqual(
      fastVisibleBounded({ ...p, useFastPath: true }),
      fastVisibleBounded({ ...p, useFastPath: false }),
    );
    assert.deepEqual(
      fastLimitedBounded({ ...p, limit: 2, useFastPath: true }),
      fastLimitedBounded({ ...p, limit: 2, useFastPath: false }),
    );
    assert.deepEqual(
      fastKeyedLimitedBounded({ ...p, rank, keys, limit: 2, useFastPath: true }),
      fastKeyedLimitedBounded({ ...p, rank, keys, limit: 2, useFastPath: false }),
    );
  }
});

