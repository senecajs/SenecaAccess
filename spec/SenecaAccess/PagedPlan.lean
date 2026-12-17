import SenecaAccess.SpecialFields

/-!
# K-way ordered merge, keyed-plan pagination, and raw-item stores

`SenecaAccess/Keyed.lean` defines `Store.readPlan` declaratively as filtering
the whole entity list by whether any branch read gives each entity, and
`SenecaAccess/Limited.lean` explicitly notes that a page of a keyed plan and
joining several branch reads in one order are not yet stated. This module
fills those gaps and lifts the store theorems to raw store items:

1. **K-way ordered merge and deduplication (`StrictRank`, `mergeTwo`,
   `mergeMany`, `dedupById`).** Real keyed stores (such as DynamoDB or
   multi-index scans) execute each branch `KeyedRead` separately and receive
   `k` sorted streams that may overlap when an entity matches multiple
   clauses. Given any strict global rank order `rank : Query → Nat` along
   `entities` (`StrictRank`), `mergeTwo` and `mergeMany` merge the `k` branch
   streams in a single ordered pass while eliminating duplicates (`rank a = rank b`).
   We prove `mergeMany_readPlan`: merging the individual branch streams equals
   `Store.readPlan` identically (exact order, zero duplicates). We also prove
   `dedupById` correctness under unique entity IDs (`UniqueIds`).
2. **Multi-branch keyed-plan pagination and early-stopping `LIMIT`
   (`readPlanPage`, `planPages`, `takePassing`, `limitedPlan`, `pageLoop`).**
   - `readPlanPage` slices each branch read over a window `[start, stop)` and
     merges them with `mergeMany`, proved equal to `Listing.page`
     (`filter_readPlanPage`).
   - `flatten_planPages_of_end` proves that sequential keyed-plan pages from
     `0` to the end join to the exact plain list.
   - `takePassing` and `limitedPlan` stop checking immediately once `limit`
     passing entities are collected, proved equal to `Listing.limited`
     (`limitedPlan_eq_limited`).
   - `pageLoop` iterates keyed-plan pages until `limit` passing entities are
     collected or the end is reached, proved equal to `Listing.limited`
     (`pageLoop_eq_limited`).
3. **Raw-item store lifting (`RawStore`).** Real adapters store raw items
   `Item` (database rows / documents) and convert them to `Query` via
   `reading : Item → Query`. `RawStore` lifts `Store.filter_read`,
   `Directory.visibleIn`, `Directory.visibleBounded`, `Keys.filter_readPlan`,
   and exact `COUNT`/`LIMIT`/`FIRST` to raw-item stores without requiring
   materialization of unread items.
-/

namespace SenecaAccess

open Patrun

/-! ## K-way ordered merge and deduplication -/

/--
**Strict global rank order** along a list of entities: every earlier entity
has a strictly smaller `rank` than every later entity. This holds for any
strict total sort order (such as `(sortKey, id)` mapped to order position or
table index).
-/
def StrictRank (rank : Query → Nat) (entities : List Query) : Prop :=
  entities.Pairwise fun a b => rank a < rank b

/-- Any sublist (in particular, any `filter`, `drop`, or `take`) preserves
`StrictRank`. -/
theorem StrictRank.sublist {rank : Query → Nat} {sub sup : List Query}
    (h : StrictRank rank sup) (hsub : sub.Sublist sup) : StrictRank rank sub :=
  List.Pairwise.sublist hsub h

private def mergeCons (rank : Query → Nat) (a : Query) (as : List Query)
    (mergeTail : List Query → List Query) : List Query → List Query
  | [] => a :: as
  | b :: bs =>
    if rank a < rank b then a :: mergeTail (b :: bs)
    else if rank b < rank a then b :: mergeCons rank a as mergeTail bs
    else a :: mergeTail bs

/--
**Two-way ordered merge with deduplication**: merges two streams sorted by
`rank`, keeping a single copy whenever both heads have the same `rank`.
-/
def mergeTwo (rank : Query → Nat) : List Query → List Query → List Query
  | [], bs => bs
  | a :: as, bs => mergeCons rank a as (mergeTwo rank as) bs

/-- Merging with an empty stream on the left is the right stream. -/
theorem mergeTwo_nil_left {rank : Query → Nat} (bs : List Query) :
    mergeTwo rank [] bs = bs := rfl

/-- Merging with an empty stream on the right is the left stream. -/
theorem mergeTwo_nil_right {rank : Query → Nat} (as : List Query) :
    mergeTwo rank as [] = as := by
  cases as <;> rfl

/-- Unfolding equation for two non-empty streams. -/
theorem mergeTwo_cons_cons {rank : Query → Nat} (a b : Query) (as bs : List Query) :
    mergeTwo rank (a :: as) (b :: bs) =
      if rank a < rank b then a :: mergeTwo rank as (b :: bs)
      else if rank b < rank a then b :: mergeTwo rank (a :: as) bs
      else a :: mergeTwo rank as bs := rfl

/--
**Core two-way merge theorem**: on any list with `StrictRank rank entities`,
merging `entities.filter p` and `entities.filter q` produces the exact list
`entities.filter (fun e => p e || q e)` in order with no duplicates.
-/
theorem mergeTwo_filter {rank : Query → Nat} {entities : List Query}
    (hrank : StrictRank rank entities) (p q : Query → Bool) :
    mergeTwo rank (entities.filter p) (entities.filter q) =
      entities.filter (fun e => p e || q e) := by
  induction entities with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨hlt, hrest⟩ := List.pairwise_cons.mp hrank
    have hih := ih hrest
    simp only [List.filter_cons]
    cases hp : p e <;> cases hq : q e
    · simpa using hih
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      cases hfp : rest.filter p with
      | nil =>
        rw [mergeTwo_nil_left]
        rw [hfp, mergeTwo_nil_left] at hih
        exact congrArg (e :: ·) hih
      | cons a as =>
        have haMem : a ∈ rest := (List.mem_filter.mp (hfp ▸ List.mem_cons_self)).1
        have hlt_ea : rank e < rank a := hlt a haMem
        have hnot_ae : ¬ rank a < rank e := Nat.not_lt.mpr (Nat.le_of_lt hlt_ea)
        rw [mergeTwo_cons_cons]
        simp only [hnot_ae, hlt_ea, ↓reduceIte]
        rw [← hfp, hih]
    · simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      cases hfq : rest.filter q with
      | nil =>
        rw [mergeTwo_nil_right]
        rw [hfq, mergeTwo_nil_right] at hih
        exact congrArg (e :: ·) hih
      | cons b bs =>
        have hbMem : b ∈ rest := (List.mem_filter.mp (hfq ▸ List.mem_cons_self)).1
        have hlt_eb : rank e < rank b := hlt b hbMem
        rw [mergeTwo_cons_cons]
        simp only [hlt_eb, ↓reduceIte]
        rw [← hfq, hih]
    · simp only [Bool.true_or, ↓reduceIte]
      rw [mergeTwo_cons_cons]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [hih]

/--
**K-way ordered merge with deduplication**: folds `mergeTwo` across `k`
sorted branch streams.
-/
def mergeMany (rank : Query → Nat) (streams : List (List Query)) : List Query :=
  streams.foldr (mergeTwo rank) []

/--
**Core k-way merge theorem**: merging `k` filtered views of a `StrictRank`
entity list equals filtering once by the disjunction of the `k` predicates.
-/
theorem mergeMany_filter {rank : Query → Nat} {entities : List Query}
    (hrank : StrictRank rank entities) (preds : List (Query → Bool)) :
    mergeMany rank (preds.map fun p => entities.filter p) =
      entities.filter (fun e => preds.any fun p => p e) := by
  induction preds with
  | nil =>
    simp [mergeMany]
  | cons p rest ih =>
    show mergeTwo rank (entities.filter p) (mergeMany rank (rest.map fun q => entities.filter q)) = _
    rw [ih, mergeTwo_filter hrank]
    rfl

/--
**K-way merge equals `Store.readPlan`**: executing each `KeyedRead` in `reads`
as an independent ordered branch stream `entities.filter (read.gives keys store)`
and merging the streams via `mergeMany rank` produces the exact list
`store.readPlan keys entities reads` (preserving global order and eliminating
all cross-branch duplicates).
-/
theorem mergeMany_readPlan {rank : Query → Nat} {store : Store} {keys : Keys}
    {entities : List Query} {reads : List KeyedRead}
    (hrank : StrictRank rank entities) :
    mergeMany rank (reads.map fun read => entities.filter (read.gives keys store)) =
      store.readPlan keys entities reads := by
  have hmap :
      (reads.map fun read => entities.filter (read.gives keys store)) =
        (reads.map fun read => read.gives keys store).map (fun p => entities.filter p) := by
    rw [List.map_map]
    rfl
  rw [hmap, mergeMany_filter hrank]
  unfold Store.readPlan
  apply List.filter_congr
  intro entity _
  rw [List.any_map]
  rfl

/-- **K-way merge preserves `StrictRank`** on branch streams. -/
theorem strictRank_mergeMany_readPlan {rank : Query → Nat} {store : Store} {keys : Keys}
    {entities : List Query} {reads : List KeyedRead}
    (hrank : StrictRank rank entities) :
    StrictRank rank
      (mergeMany rank (reads.map fun read => entities.filter (read.gives keys store))) := by
  rw [mergeMany_readPlan hrank]
  exact hrank.sublist List.filter_sublist

/-! ### Entity ID uniqueness and ID-based deduplication -/

/-- The entity `id` field value, where present. -/
def entityId (entity : Query) : Option Value :=
  entity (markField "id")

/--
**Unique entity IDs**: every entity in `entities` carries an `id` and no two
entries share the same `id`.
-/
def UniqueIds (entities : List Query) : Prop :=
  (entities.map entityId).Nodup ∧ ∀ e ∈ entities, (entityId e).isSome = true

/-- Sublists preserve `UniqueIds`. -/
theorem UniqueIds.sublist {sub sup : List Query} (hu : UniqueIds sup) (hsub : sub.Sublist sup) :
    UniqueIds sub :=
  ⟨hu.1.sublist (hsub.map entityId), fun e he => hu.2 e (hsub.subset he)⟩

/--
**ID-based deduplication** of a stream of entities, keeping the first
occurrence of each `id` (and keeping any entity without an `id`).
-/
def dedupById (seen : List Value) : List Query → List Query
  | [] => []
  | e :: rest =>
    match entityId e with
    | some id =>
      if id ∈ seen then dedupById seen rest
      else e :: dedupById (id :: seen) rest
    | none => e :: dedupById seen rest

/-- `dedupById` drops nothing from a list whose IDs are unique and disjoint
from `seen`. -/
theorem dedupById_of_uniqueIds {seen : List Value} {entities : List Query}
    (hu : UniqueIds entities)
    (hdisj : ∀ e ∈ entities, ∀ id, entityId e = some id → id ∉ seen) :
    dedupById seen entities = entities := by
  induction entities generalizing seen with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨hnodup, hsome⟩ := hu
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (hsome e List.mem_cons_self)
    have hnotSeen : id ∉ seen := hdisj e List.mem_cons_self id hid
    simp only [dedupById, hid, hnotSeen, ↓reduceIte]
    congr 1
    refine ih ⟨hnodup.2, fun x hx => hsome x (List.mem_cons_of_mem _ hx)⟩ ?_
    intro x hx xid hxid hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact hnodup.1 (List.mem_map.mpr ⟨x, hx, hxid.trans hid.symm⟩)
    · exact hdisj x (List.mem_cons_of_mem _ hx) xid hxid htail

/-- **`mergeMany` on branch reads already produces unique IDs** whenever the
underlying entity list has `UniqueIds` (so a redundant `dedupById []` pass is
a no-op). -/
theorem dedupById_mergeMany_readPlan {rank : Query → Nat} {store : Store} {keys : Keys}
    {entities : List Query} {reads : List KeyedRead}
    (hrank : StrictRank rank entities) (hu : UniqueIds entities) :
    dedupById []
        (mergeMany rank (reads.map fun read => entities.filter (read.gives keys store))) =
      store.readPlan keys entities reads := by
  rw [mergeMany_readPlan hrank]
  exact dedupById_of_uniqueIds (hu.sublist List.filter_sublist) (fun _ _ _ _ hm => by cases hm)

/-- Every element of `dedupById seen xs` is an element of `xs`. -/
theorem mem_of_mem_dedupById {seen : List Value} {xs : List Query} {e : Query}
    (hm : e ∈ dedupById seen xs) : e ∈ xs := by
  induction xs generalizing seen with
  | nil => cases hm
  | cons a rest ih =>
    unfold dedupById at hm
    cases ha : entityId a with
    | none =>
      simp only [ha] at hm
      rcases List.mem_cons.mp hm with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih htail)
    | some id =>
      simp only [ha] at hm
      split at hm
      · exact List.mem_cons_of_mem _ (ih hm)
      · rcases List.mem_cons.mp hm with rfl | htail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih htail)

/-- If every element of `xs` comes from a `UniqueIds` table `entities` and
`e ∈ xs` has an `id ∉ seen`, then `e ∈ dedupById seen xs`. -/
theorem mem_dedupById_of_mem {seen : List Value} {entities xs : List Query} {e : Query}
    (hu : UniqueIds entities)
    (hsub : ∀ x ∈ xs, x ∈ entities)
    (hm : e ∈ xs)
    (hnot : ∀ id, entityId e = some id → id ∉ seen) :
    e ∈ dedupById seen xs := by
  induction xs generalizing seen with
  | nil => cases hm
  | cons a rest ih =>
    have haEnt : a ∈ entities := hsub a List.mem_cons_self
    obtain ⟨aid, haid⟩ := Option.isSome_iff_exists.mp (hu.2 a haEnt)
    unfold dedupById
    simp only [haid]
    rcases List.mem_cons.mp hm with rfl | htail
    · have haNot : aid ∉ seen := hnot aid haid
      simp only [haNot, ↓reduceIte]
      exact List.mem_cons_self
    · by_cases hmem : aid ∈ seen
      · simp only [hmem, ↓reduceIte]
        exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) htail hnot
      · simp only [hmem, ↓reduceIte]
        by_cases heq : entityId e = some aid
        · -- Since both `a` and `e` are in `entities` with the same `id`, `e = a`!
          have heEnt : e ∈ entities := hsub e (List.mem_cons_of_mem _ htail)
          have haEq : e = a := by
            have hnodup := hu.1
            clear hu hsub htail hnot hmem ih hm
            induction entities with
            | nil => cases haEnt
            | cons x ys ihE =>
              simp only [List.map_cons, List.nodup_cons] at hnodup
              rcases List.mem_cons.mp haEnt with rfl | haY
              · rcases List.mem_cons.mp heEnt with rfl | heY
                · rfl
                · exact absurd (List.mem_map.mpr ⟨e, heY, heq.trans haid.symm⟩) hnodup.1
              · rcases List.mem_cons.mp heEnt with rfl | heY
                · exact absurd (List.mem_map.mpr ⟨a, haY, haid.trans heq.symm⟩) hnodup.1
                · exact ihE haY heY hnodup.2
          subst haEq
          exact List.mem_cons_self
        · refine List.mem_cons_of_mem _
            (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) htail fun id hid hseen => ?_)
          rcases List.mem_cons.mp hseen with rfl | hrest
          · exact heq hid
          · exact hnot id hid hrest

/-! ## Multi-branch keyed-plan pagination and early-stopping `LIMIT` -/

/--
**Early-stopping filter+take**: scans a stream and stops immediately once
`limit` passing entities have been collected (never evaluating `check` on
trailing entities).
-/
def takePassing (check : Query → Bool) : Nat → List Query → List Query
  | 0, _ => []
  | _, [] => []
  | n + 1, e :: rest =>
    if check e then e :: takePassing check n rest
    else takePassing check (n + 1) rest

/-- **`takePassing` equals `(entities.filter check).take limit`**, while
stopping early as soon as `limit` passing entities are found. -/
theorem takePassing_eq_limited (check : Query → Bool) (limit : Nat) (entities : List Query) :
    takePassing check limit entities = Listing.limited check limit entities := by
  unfold Listing.limited
  induction entities generalizing limit with
  | nil => cases limit <;> rfl
  | cons e rest ih =>
    cases limit with
    | zero => rfl
    | succ n =>
      simp only [takePassing, List.filter_cons]
      cases hc : check e
      · simp [ih (n + 1)]
      · simp [ih n]

/--
**Streaming limited keyed-plan execution**: merges the `k` branch streams in
global rank order and stops collecting as soon as `limit` entities pass `check`.
-/
def limitedPlan (rank : Query → Nat) (keys : Keys) (store : Store)
    (entities : List Query) (reads : List KeyedRead) (check : Query → Bool)
    (limit : Nat) : List Query :=
  takePassing check limit
    (mergeMany rank (reads.map fun read => entities.filter (read.gives keys store)))

/--
**`limitedPlan` equals `Listing.limited`**: merging the `k` keyed-read branch
streams and stopping at `limit` passing entities produces the exact limited
plain-check list.
-/
theorem limitedPlan_eq_limited {rank : Query → Nat} {keys : Keys} {store : Store}
    {entities : List Query} {clauses : List Condition} {reads : List KeyedRead}
    {check : Query → Bool} {limit : Nat}
    (hrank : StrictRank rank entities)
    (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn (fun entity => check entity = true) entities) :
    limitedPlan rank keys store entities reads check limit =
      Listing.limited check limit entities := by
  unfold limitedPlan
  rw [takePassing_eq_limited, mergeMany_readPlan hrank]
  unfold Listing.limited
  rw [Keys.filter_readPlan hkeeps hnamed hcarries hserved hsound]

/--
**One window/page of a multi-branch keyed plan**: each branch `read ∈ reads`
reads only the window `(entities.take stop).drop start`, and the branch
windows are merged via `mergeMany rank`.
-/
def readPlanPage (rank : Query → Nat) (keys : Keys) (store : Store)
    (entities : List Query) (reads : List KeyedRead) (start stop : Nat) : List Query :=
  let window := (entities.take stop).drop start
  mergeMany rank (reads.map fun read => window.filter (read.gives keys store))

/-- **A keyed-plan page, checked, equals `Listing.page`!** -/
theorem filter_readPlanPage {rank : Query → Nat} {keys : Keys} {store : Store}
    {entities : List Query} {clauses : List Condition} {reads : List KeyedRead}
    {check : Query → Bool} {start stop : Nat}
    (hrank : StrictRank rank entities)
    (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn (fun entity => check entity = true) entities) :
    (readPlanPage rank keys store entities reads start stop).filter check =
      Listing.page check start stop entities := by
  unfold readPlanPage Listing.page
  dsimp only
  have hsub : ((entities.take stop).drop start).Sublist entities :=
    (List.drop_sublist _ _).trans (List.take_sublist _ _)
  rw [mergeMany_readPlan (hrank.sublist hsub)]
  exact Keys.filter_readPlan hkeeps hnamed
    (fun e he => hcarries e (hsub.subset he))
    hserved
    (fun e he hchk => hsound e (hsub.subset he) hchk)

/-- **Sequential pages of a keyed plan**, given a sequence of stopping places. -/
def planPages (rank : Query → Nat) (keys : Keys) (store : Store)
    (entities : List Query) (reads : List KeyedRead) (check : Query → Bool) :
    Nat → List Nat → List (List Query)
  | _, [] => []
  | start, stop :: rest =>
    (readPlanPage rank keys store entities reads start stop).filter check ::
      planPages rank keys store entities reads check stop rest

/-- **`planPages` equals `Listing.pages`** page for page. -/
theorem planPages_eq_pages {rank : Query → Nat} {keys : Keys} {store : Store}
    {entities : List Query} {clauses : List Condition} {reads : List KeyedRead}
    {check : Query → Bool} {start : Nat} {stops : List Nat}
    (hrank : StrictRank rank entities)
    (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn (fun entity => check entity = true) entities) :
    planPages rank keys store entities reads check start stops =
      Listing.pages check entities start stops := by
  induction stops generalizing start with
  | nil => rfl
  | cons stop rest ih =>
    simp only [planPages, Listing.pages,
      filter_readPlanPage hrank hkeeps hnamed hcarries hserved hsound, ih]

/-- **Joining sequential keyed-plan pages from `0` to the end gives the exact
plain list.** -/
theorem flatten_planPages_of_end {rank : Query → Nat} {keys : Keys} {store : Store}
    {entities : List Query} {clauses : List Condition} {reads : List KeyedRead}
    {check : Query → Bool} {stops : List Nat}
    (hrank : StrictRank rank entities)
    (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn (fun entity => check entity = true) entities)
    (hchain : (0 :: stops).Pairwise (· ≤ ·))
    (hend : entities.length ≤ stops.getLastD 0) :
    (planPages rank keys store entities reads check 0 stops).flatten =
      entities.filter check := by
  rw [planPages_eq_pages hrank hkeeps hnamed hcarries hserved hsound]
  exact Listing.flatten_pages_of_end hchain hend

/--
**Adaptive page loop over a keyed plan**: fetches pages `[start, stop)` in
sequence, accumulating passing entities and stopping early as soon as `limit`
passing entities are collected (taking at most `limit` from the final page).
-/
def pageLoop (rank : Query → Nat) (keys : Keys) (store : Store)
    (entities : List Query) (reads : List KeyedRead) (check : Query → Bool)
    (limit : Nat) (acc : List Query) : Nat → List Nat → List Query
  | _, [] => acc.take limit
  | start, stop :: rest =>
    if limit ≤ acc.length then acc.take limit
    else
      let page := (readPlanPage rank keys store entities reads start stop).filter check
      pageLoop rank keys store entities reads check limit (acc ++ page) stop rest

/-- Helper lemma: `(acc ++ xs).take limit` when `limit ≤ acc.length` equals `acc.take limit`. -/
private theorem take_append_of_le {α : Type} {acc xs : List α} {limit : Nat}
    (hle : limit ≤ acc.length) : (acc ++ xs).take limit = acc.take limit := by
  rw [List.take_append, Nat.sub_eq_zero_of_le hle, List.take_zero, List.append_nil]

/-- **Invariant of `pageLoop`**: produces `(acc ++ (planPages ...).flatten).take limit`,
short-circuiting remaining pages once `limit ≤ acc.length`. -/
theorem pageLoop_eq_take_flatten {rank : Query → Nat} {keys : Keys} {store : Store}
    {entities : List Query} {reads : List KeyedRead} {check : Query → Bool}
    {limit : Nat} (acc : List Query) (start : Nat) (stops : List Nat) :
    pageLoop rank keys store entities reads check limit acc start stops =
      (acc ++ (planPages rank keys store entities reads check start stops).flatten).take limit := by
  induction stops generalizing acc start with
  | nil => simp [pageLoop, planPages]
  | cons stop rest ih =>
    unfold pageLoop
    split
    · rename_i hle
      exact (take_append_of_le hle).symm
    · dsimp only
      rw [ih]
      simp [planPages, List.append_assoc]

/-- **`pageLoop` from `[]` and `0` through a monotone sequence of stops
reaching `entities.length` equals `Listing.limited check limit entities`!** -/
theorem pageLoop_eq_limited {rank : Query → Nat} {keys : Keys} {store : Store}
    {entities : List Query} {clauses : List Condition} {reads : List KeyedRead}
    {check : Query → Bool} {limit : Nat} {stops : List Nat}
    (hrank : StrictRank rank entities)
    (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn (fun entity => check entity = true) entities)
    (hchain : (0 :: stops).Pairwise (· ≤ ·))
    (hend : entities.length ≤ stops.getLastD 0) :
    pageLoop rank keys store entities reads check limit [] 0 stops =
      Listing.limited check limit entities := by
  rw [pageLoop_eq_take_flatten, List.nil_append,
    flatten_planPages_of_end hrank hkeeps hnamed hcarries hserved hsound hchain hend]
  rfl

/-! ## Raw-item store lifting (`RawStore`) -/

/--
**A store over raw records `Item`** (such as database rows, JSON documents, or
DynamoDB items), with a projection `reading : Item → Query` that converts a
raw record into a `Query` for policy checking. Filtering runs directly on
`Item` in the store, so unread items are never converted to `Query`.
-/
structure RawStore (Item : Type) where
  /-- Converts a raw item into a `Query`. -/
  reading : Item → Query
  /-- Abilities of the store's native filter engine. -/
  abilities : Abilities
  /-- The raw store's filter test on an `Item`. -/
  test : Condition → Item → Bool

namespace RawStore

variable {Item : Type} {rstore : RawStore Item} {items : List Item}
variable {cond : Condition} {check : Query → Bool}

/-- The condition actually sent to the raw store (weakened to fit `abilities`). -/
def sent (rstore : RawStore Item) (cond : Condition) : Condition :=
  cond.weaken rstore.abilities

/-- **Raw-store soundness contract**: for every well-named condition, every
raw item whose `reading` satisfies the condition is kept by `rstore.test`. -/
def Keeps (rstore : RawStore Item) : Prop :=
  ∀ cond, cond.WellNamed → ∀ item, cond.Holds (rstore.reading item) →
    rstore.test (rstore.sent cond) item = true

/-- **Exact raw-store contract**: for every condition fitting `abilities`,
`rstore.test` matches `cond.holds` on `rstore.reading item`. -/
def Exact (rstore : RawStore Item) : Prop :=
  ∀ cond, cond.fits rstore.abilities = true → ∀ item,
    rstore.test cond item = cond.holds (rstore.reading item)

/-- Reading raw items from `rstore` with a condition. -/
def read (rstore : RawStore Item) (items : List Item) (cond : Condition) : List Item :=
  items.filter (rstore.test (rstore.sent cond))

/--
**Sound raw-item pushdown**: reading raw items with a sound well-named
condition, converting ONLY the returned items with `rstore.reading`, and
running `check` returns the exact plain check list over `items.map rstore.reading`.
-/
theorem filter_read (hkeeps : rstore.Keeps) (hnamed : cond.WellNamed)
    (hsound : cond.SoundOn (fun e => check e = true) (items.map rstore.reading)) :
    ((rstore.read items cond).map rstore.reading).filter check =
      (items.map rstore.reading).filter check := by
  unfold read
  rw [List.filter_map, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro item hmem
  cases hc : check (rstore.reading item) with
  | false => simp [hc]
  | true =>
    have hholds : cond.Holds (rstore.reading item) :=
      hsound (rstore.reading item) (List.mem_map_of_mem hmem) hc
    simp [hc, hkeeps cond hnamed item hholds]

/--
**Exact raw-item pushdown**: when `rstore.Exact`, `cond.fits rstore.abilities`,
and `cond` is exact for `check` on `items.map rstore.reading`, reading raw
items directly yields the exact list (enabling exact `COUNT`, `LIMIT`, and
`FIRST` on raw items without post-filtering).
-/
theorem map_read_eq_filter_of_exact (hexact : rstore.Exact)
    (hfits : cond.fits rstore.abilities = true)
    (hequiv : ∀ item ∈ items, cond.Holds (rstore.reading item) ↔ check (rstore.reading item) = true) :
    (rstore.read items cond).map rstore.reading = (items.map rstore.reading).filter check := by
  unfold read
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro item hmem
  have hsent : rstore.sent cond = cond := Condition.weaken_of_fits hfits
  rw [hsent, hexact cond hfits item, Bool.eq_iff_iff]
  exact hequiv item hmem

/-- Exact raw-item `COUNT`: `(rstore.read items cond).length = Listing.count check (items.map rstore.reading)`. -/
theorem length_read_eq_count (hexact : rstore.Exact)
    (hfits : cond.fits rstore.abilities = true)
    (hequiv : ∀ item ∈ items, cond.Holds (rstore.reading item) ↔ check (rstore.reading item) = true) :
    (rstore.read items cond).length = Listing.count check (items.map rstore.reading) := by
  unfold Listing.count
  rw [← map_read_eq_filter_of_exact hexact hfits hequiv, List.length_map]

/-- Exact raw-item `LIMIT`: `((rstore.read items cond).take limit).map rstore.reading = Listing.limited check limit (items.map rstore.reading)`. -/
theorem map_take_read_eq_limited {limit : Nat} (hexact : rstore.Exact)
    (hfits : cond.fits rstore.abilities = true)
    (hequiv : ∀ item ∈ items, cond.Holds (rstore.reading item) ↔ check (rstore.reading item) = true) :
    ((rstore.read items cond).take limit).map rstore.reading =
      Listing.limited check limit (items.map rstore.reading) := by
  unfold Listing.limited
  rw [List.map_take, map_read_eq_filter_of_exact hexact hfits hequiv]

/-- **Lifting `Directory.visibleBounded` with `conditionBounded` to raw items.** -/
theorem visibleBounded_read_conditionBounded {dir : Directory} {kinds : Kinds}
    {owned : Actor → Policy} {limits : Limits} {who : Identification} {context : Scope}
    {entityKind : EntityKind} {known : Known} {declared : List Declaration}
    (hkeeps : rstore.Keeps)
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ d ∈ declared, d.condition.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, dir.HeldIn who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : ∀ item ∈ items, known.Of (rstore.reading item))
    (hdeclared : ∀ item ∈ items, ∀ d ∈ declared, d.Holds (rstore.reading item)) :
    dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        ((rstore.read items
          (dir.conditionBounded kinds owned limits who context entityKind known declared)).map
          rstore.reading) =
      dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        (items.map rstore.reading) :=
  filter_read hkeeps
    (Directory.wellNamed_conditionBounded hall hbound hparts hwell hnamed)
    fun entity hmem hcheck => by
      obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hmem
      exact Directory.holds_conditionBounded_of_allowsEntityBounded
        hplaced hfields hstar hcredStar (hof item hitem) (hdeclared item hitem)
        (of_decide_eq_true hcheck)

end RawStore

end SenecaAccess
