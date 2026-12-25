import test from "node:test";
import assert from "node:assert/strict";
import {
  EXACT_STORE,
  condEquals,
  holdsCondition,
  listingCount,
  listingFirst,
  listingKept,
  listingLimited,
  listingPage,
  listingPages,
  listingRemoved,
  listingRest,
  markField,
  queryOf,
  storeRead,
  storeReadCount,
  storeReadFirst,
  storeReadLimited,
  storeReadPage,
  type ConditionStore as Store,
} from "../src/index.ts";

test("Stage 6B: exact vs loose store COUNT/LIMIT/FIRST, sound over-count, and under-fill counterexamples (LimitedExamples.lean)", () => {
  const entities = [
    queryOf([["@id", "n1"], ["@org", "initech"], ["@open", false]]),
    queryOf([["@id", "n2"], ["@org", "acme"], ["@open", true]]),
    queryOf([["@id", "n3"], ["@org", "acme"], ["@open", false]]),
    queryOf([["@id", "n4"], ["@org", "acme"], ["@open", true]]),
  ];
  const cond = condEquals("org", "acme");
  const check = (e: (typeof entities)[number]) =>
    e.get("@org") === "acme" && e.get("@open") === true;

  // Plain reference: n2 and n4 are allowed.
  assert.equal(listingCount(check, entities), 2);
  assert.equal(listingFirst(check, entities)?.get(markField("id")), "n2");
  assert.deepEqual(
    listingLimited(check, 1, entities).map((e) => e.get("@id")),
    ["n2"],
  );
  assert.deepEqual(listingLimited(check, 0, entities), []);

  // Loose store satisfies Keeps (`test = () => true`) but is NOT exact -> over-counts (4 > 2)!
  const looseStore: Store = {
    abilities: EXACT_STORE.abilities,
    test: () => true,
  };
  assert.equal(storeRead(looseStore, entities, cond).length, 4);
  assert.ok(storeRead(looseStore, entities, cond).length > listingCount(check, entities));
  // Sound storeReadCount / storeReadLimited / storeReadFirst still match plain!
  assert.equal(storeReadCount(looseStore, entities, cond, check, false), 2);
  assert.equal(storeReadFirst(looseStore, entities, cond, check, false)?.get("@id"), "n2");
  assert.deepEqual(
    storeReadLimited(looseStore, entities, cond, check, 2, false).map((e) => e.get("@id")),
    ["n2", "n4"],
  );

  // Sound-only naive store-side LIMIT before post-check under-fills (prefix only, Store.filter_take_read_prefix)!
  const naiveUnderfill = storeRead(EXACT_STORE, entities, cond).slice(0, 2).filter(check);
  assert.deepEqual(
    naiveUnderfill.map((e) => e.get("@id")),
    ["n2"], // only 1 item instead of 2 because n3 failed `check`!
  );

  // Exact condition on EXACT_STORE matches exact COUNT/LIMIT/FIRST directly!
  const exactCheck = (e: (typeof entities)[number]) => holdsCondition(cond, e);
  assert.equal(storeReadCount(EXACT_STORE, entities, cond, exactCheck, true), 3);
  assert.deepEqual(
    storeReadLimited(EXACT_STORE, entities, cond, exactCheck, 2, true).map((e) => e.get("@id")),
    ["n2", "n3"],
  );
  assert.equal(storeReadFirst(EXACT_STORE, entities, cond, exactCheck, true)?.get("@id"), "n2");
});

test("Stage 6B: pages, cursor-loss counterexample, row-skip vs entity-skip, and multi-match remove (LimitedExamples.lean)", () => {
  const entities = [
    queryOf([["@id", "e0"], ["@ok", false], ["@tag", "del"]]),
    queryOf([["@id", "e1"], ["@ok", true], ["@tag", "del"]]),
    queryOf([["@id", "e2"], ["@ok", false], ["@tag", "keep"]]),
    queryOf([["@id", "e3"], ["@ok", true], ["@tag", "del"]]),
  ];
  const check = (e: (typeof entities)[number]) => e.get("@ok") === true;

  // stop <= start -> empty page (`Listing.page_eq_nil_of_le`).
  assert.deepEqual(listingPage(check, 2, 2, entities), []);
  assert.deepEqual(listingPage(check, 3, 1, entities), []);

  // `page 0 2 ++ rest 2 === all visible` (`Listing.page_append_rest`).
  const p0 = listingPage(check, 0, 2, entities);
  const r2 = listingRest(check, 2, entities);
  assert.deepEqual(
    [...p0, ...r2].map((e) => e.get("@id")),
    ["e1", "e3"],
  );

  // `flatten_pages_of_end`: sequential pages flatten to the exact plain list!
  const pages = listingPages(check, entities, 0, [1, 3, 4]);
  assert.deepEqual(
    pages.flat().map((e) => e.get("@id")),
    ["e1", "e3"],
  );

  // Store.filter_read_page matches listingPage!
  assert.deepEqual(
    storeReadPage(EXACT_STORE, entities, condEquals("ok", true), check, 0, 3).map((e) => e.get("@id")),
    listingPage(check, 0, 3, entities).map((e) => e.get("@id")),
  );

  // Cursor-loss counterexample (`LimitedExamples.lean:104`):
  // Truncating page(0, 4) to 1 item and resuming at cursor 4 DROPS e3!
  const truncated = [...listingPage(check, 0, 4, entities).slice(0, 1), ...listingRest(check, 4, entities)];
  assert.deepEqual(truncated.map((e) => e.get("@id")), ["e1"]); // e3 lost!

  // Row-skip vs entity-skip counterexample (`Limited.lean:127-132`):
  // Skipping 1 raw row drops e0 (unauthorized), yielding [e1, e3], whereas skipping 1 authorized entity yields [e3]!
  const rawRowSkip1 = entities.slice(1).filter(check);
  const authEntitySkip1 = entities.filter(check).slice(1);
  assert.deepEqual(rawRowSkip1.map((e) => e.get("@id")), ["e1", "e3"]);
  assert.deepEqual(authEntitySkip1.map((e) => e.get("@id")), ["e3"]);

  // Multi-match remove (`Listing.removed`, `Listing.kept`, `removed_append_kept_perm`).
  const matched = (e: (typeof entities)[number]) => e.get("@tag") === "del";
  const removed = listingRemoved(matched, check, entities);
  const kept = listingKept(matched, check, entities);
  assert.deepEqual(removed.map((e) => e.get("@id")), ["e1", "e3"]);
  assert.deepEqual(kept.map((e) => e.get("@id")), ["e0", "e2"]);
  assert.equal(removed.length + kept.length, entities.length);
});
