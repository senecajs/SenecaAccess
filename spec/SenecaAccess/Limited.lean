import SenecaAccess.Declared

/-!
# Limits, order and counts

A list, in the modules before this one, is whole: the entities that the
application's query matches, each checked. This module states what a limit,
a count and the first match mean, what a store may take of them itself, what
reading on gives, what a page is, and what a remove of every match removes.
Statements 69 and 70 rule the meanings, and statements 17 and 51 rule the
pages of a store that reads by key. A statement that is cited by its number
alone is one of `sketch/access-resolution/plan.md`, section 1.

The check here is any check of one entity. Each list of the earlier modules
is the entities, each checked: that of one policy (`Policy.visible`), of a
request in a context (`Directory.visibleIn`), and with the guard list and
the bounds (`Directory.visibleBounded`). So what is stated here is stated of
each of them.

**The order asked for** is the order in which the entities that the
application's query matches are given here. That is this specification's own
reading: nothing here says how an order is asked for, or how a store brings
entities into it. A check keeps the order, so the list that a limit means is
in it, whatever relation states it (`Listing.pairwise_limited`). What a
store gives keeps the order as well (`Store.read`), so a store that gives
the entities in another order is not stated.

**The meanings.** By statement 69, a limit means the first entities, in the
order asked for, that the user may load (`Listing.limited`), and a count
counts only those that the user may load (`Listing.count`). A load by a
query, and a remove of one match, take the first entity that the user may
load or remove (`Listing.first`). This specification's own reading is that
these are two rules: a load by a query takes the first entity that the user
may load, and a remove of one match takes the first that the user may
remove, whether or not the user may load it. The first entity that passes a
check is the one entity of the list that a limit of one means, where there
is one (`Listing.first_eq_head?_limited`).

**Where the store takes them.** Statement 69 has the store count only where
its condition is exact. This specification's own reading of that is as
follows. Where the store makes the test of the condition that it is sent as
this specification does, what the store gives is already the list exactly
when that condition is exact for the check, among the entities that the
application's query matches (`Store.read_eq_filter_iff_exactOn`). Both are
needed: a store that keeps the contract may give more than its condition
asks, and a condition that is exact does not then make its count right, as
`SenecaAccess/LimitedExamples.lean` shows. The condition need be exact only
among the entities that the query matches, and one that is exact of every
entity is so among any (`Condition.Exact.exactOn`). Where what a store gives
is already the list, the number of entities that it gives is the count
(`Store.length_read_eq_count`). The statement speaks of a count alone. That
the same holds of a limit and of the first match is this specification's own
reading too, which plan.md section 6 proposes for a limit: the first
entities that the store gives, as many as the limit, are the list that the
limit means, and the first that it gives is the first match
(`Store.take_read_eq_limited`, `Store.head?_read_eq_first`). A limit that a
store takes is here the first of the entities that it gives for its
condition. A limit that counts the entities that a store reads, before its
own test, is another thing: what such a store gives is stated below, of a
page (`Store.filter_read_page`). The earlier modules say when a store gives
the list for the condition of a policy (`Policy.read_condition_eq_visible`,
`Policy.read_declaredCondition_eq_visible`).

A condition that is sound and not exact is another matter. What follows in
this paragraph holds where the store keeps the contract, and the condition
is of stored fields and is sound for the check among the entities that the
application's query matches. The store gives at least as many entities as
the count (`Store.count_le_length_read`). It gives more exactly when it
gives an entity that the check refuses (`Store.count_lt_length_read_iff`),
and as many exactly when what it gives is the list
(`Store.length_read_eq_count_iff`). The first entities that it gives, as
many as the limit, each checked, are a start of the list that the limit
means, and they may be fewer (`Store.filter_take_read_prefix`). Taken after
the final check, the limit, the count and the first match are those of the
list (`Store.limited_read`, `Store.count_read`, `Store.first_read`).

**Reading on.** A place is a number of the entities that the application's
query matches, in the order asked for: the entities before it have been
dealt with. The end is the number of those entities, or any place past it.
Where at least as many entities as the limit pass the check, among those
before a place, the first of them, as many as the limit, are the list that
the limit means (`Listing.limited_of_enough`). They are that list too where
the place is the end, however few they are (`Listing.limited_of_end`). Where
at least one entity passes among those before a place, the first that does
is the first match (`Listing.first_eq_head?_page`). A count needs the end:
the entities that pass before a place are no more in number than the count,
and where the place is the end they are as many
(`Listing.length_page_le_count`, `Listing.length_page_eq_count_of_end`).

**A page** is the entities that pass the check, among those from one place
to another (`Listing.page`). It is the next part of the list: with the rest
of the list from the place where it stops, it is the rest of the list from
the place where it starts, where it does not stop before it starts
(`Listing.rest`, `Listing.page_append_rest`). Two pages that follow one
another, neither of which stops before it starts, are one page
(`Listing.page_append`). A page that stops at the end is the rest of the
list (`Listing.page_of_end`). Pages that are read in turn, from the first
place to the end, none of which stops before it starts, are the list when
they are joined, wherever each of them stops (`Listing.pages`,
`Listing.flatten_pages_of_end`). Each of these is of one list of entities.
So nothing is said of entities that are written between one page and the
next, and what a place then means is not stated.

**A limit and a page.** Statement 69 gives a limit its meaning for a list
from its start. That a limit is also the most entities that one page has is
this specification's own reading. A page that has as many entities as a
limit is the next entities of the list, as many as the limit
(`Listing.page_of_filled`), and so are the first entities, as many as the
limit, of a page that has more (`Listing.take_page_of_enough`). Where a page
does not stop before it starts, those first entities are themselves a page,
from the same place to some place that is no earlier than that one, and no
later than the place where the longer page stops
(`Listing.take_page_eq_page`). With the rest of the list from such a place
they are the rest of the list from the place where the page starts
(`Listing.page_append_rest`). With the rest of the list from the place where
the longer page stops they need not be, and
`SenecaAccess/LimitedExamples.lean` loses an entity so. The theorem says
that there is such a place, and not which it is.

What the store gives of the entities between two places, each checked, is
the page, where the store keeps the contract, and the condition is of stored
fields and is sound for the check among the entities that the application's
query matches (`Store.filter_read_page`). A page of a list by key is not
stated. The reads of a plan are stated of a whole list
(`Keys.list_eq_some`), and a place in each read of a plan, and how the pages
of several reads are joined in one order, are not stated.

Statements 17 and 51 have each request read within a budget, and a page that
may be short or empty without being the end. Here the place where a page
stops is an argument, so nothing is said of a budget: a page that does not
stop before it starts is the next part of the list wherever it stops.
Statement 51 has a list refused whose page spends a whole budget and cannot
move its place on. No refusal is stated here. A page that stops where it
starts, or before it, has no entity (`Listing.page_eq_nil_of_le`). Where
each page moves the place on, and none stops past the number of the
entities, there are no more pages than entities (`Listing.length_pages_le`).
That a place is a number of entities, each dealt with, is this
specification's own reading, which plan.md section 6 proposes: statement 69
has a page go on from a cursor, and does not say what a cursor marks.

**A number of rows to skip** is refused by statement 69, and no skip is
stated here. `SenecaAccess/LimitedExamples.lean` shows why a skip in the
store is not a skip in the list: a row that is skipped may be one that the
user may not load. A place is itself a number of entities to pass over, and
here any number may be given as one: nothing in this module tells a place
from a number of rows to skip. By statement 69 a page goes on from a cursor,
which statement 72 has sealed and tied to its request, and plan.md section 6
proposes that a cursor marks a place. None of that is stated here.

**A remove of every match.** By statement 70 it is a read of the matches, a
check of each as a remove, and a remove of each that passes
(`Listing.removed`). The others are left as they are (`Listing.kept`,
`Listing.mem_kept_iff`): what is removed and what is left are, together, the
stored entities (`Listing.removed_append_kept_perm`). The statement has the
caller not told of the others. What a reply holds is not stated here, so
this specification's own reading states that of what is removed. It is the
same from two lists of stored entities that are the same once the matches
that the check refuses are taken out of each
(`Listing.removed_congr_refused`), and so it is the same from a list without
those matches (`Listing.removed_without_refused`). The remove is stated of
the matches whole, with no page. The check of a match is a check of that
entity alone, so it does not turn on which other matches are removed. The
read of the matches may be made with a condition that is sound for the check
of a remove, where the store keeps the contract and the condition is of
stored fields (`Store.filter_read_eq_removed`).

Nothing here says how an order is asked for, what a budget is counted in,
what a reply holds, or how a cursor is sealed, which statement 72 rules.
-/

namespace SenecaAccess

open Patrun

/-! ## The list that a limit means -/

namespace Listing

variable {check matched : Query → Bool} {entities stored : List Query} {entity : Query}
variable {limit start middle stop : Nat}

/--
**The list that a limit means**: the first entities that pass the check, as
many as the limit, in the order in which the entities are given. That the
entities that the application's query matches are given in the order asked
for is this specification's own reading.
-/
def limited (check : Query → Bool) (limit : Nat) (entities : List Query) : List Query :=
  (entities.filter check).take limit

/-- **The count**: how many of the entities pass the check. -/
def count (check : Query → Bool) (entities : List Query) : Nat :=
  (entities.filter check).length

/-- **The first entity that passes the check**, in the order in which the
entities are given, where one does. -/
def first (check : Query → Bool) (entities : List Query) : Option Query :=
  entities.find? check

/-- The list that a limit means is the start of the list. -/
theorem limited_prefix : limited check limit entities <+: entities.filter check :=
  List.take_prefix _ _

/-- The list that a limit means is among the entities, in their order. -/
theorem limited_sublist : (limited check limit entities).Sublist entities :=
  (List.take_sublist _ _).trans List.filter_sublist

/-- Each entity of the list that a limit means is one of the entities, and
passes the check. -/
theorem mem_limited (hmem : entity ∈ limited check limit entities) :
    entity ∈ entities ∧ check entity = true :=
  List.mem_filter.mp (List.mem_of_mem_take hmem)

/-- The list that a limit means has as many entities as the limit, or as
the count where that is less. -/
theorem length_limited :
    (limited check limit entities).length = min limit (count check entities) :=
  List.length_take

/-- Where the count is no more than the limit, the list that the limit
means is the whole list. -/
theorem limited_of_count_le (hcount : count check entities ≤ limit) :
    limited check limit entities = entities.filter check :=
  List.take_of_length_le hcount

/--
**The list that a limit means is in the order asked for.** Whatever relation
states that order, where the entities are in it, each before each that
follows it, so is the list that a limit means.
-/
theorem pairwise_limited {order : Query → Query → Prop} (hordered : entities.Pairwise order) :
    (limited check limit entities).Pairwise order :=
  hordered.sublist limited_sublist

/-- The first entity that passes the check is the one entity of the list
that a limit of one means, where there is one. -/
theorem first_eq_head?_limited : first check entities = (limited check 1 entities).head? := by
  unfold first limited
  rw [List.head?_take, List.head?_filter]
  simp

/-- No entity passes the check first exactly when the count is zero. -/
theorem first_eq_none_iff : first check entities = none ↔ count check entities = 0 := by
  unfold first count
  rw [List.find?_eq_none, List.length_eq_zero_iff, List.filter_eq_nil_iff]

end Listing

/-! ## Where the store takes the limit and the count -/

namespace Store

variable {store : Store} {condition : Condition} {entities : List Query}
variable {check : Query → Bool} {limit start stop : Nat}

/--
**Where what the store gives is already the list, the store takes the
limit.** The first entities that it gives, as many as the limit, are the
list that the limit means.
-/
theorem take_read_eq_limited (hread : store.read entities condition = entities.filter check) :
    (store.read entities condition).take limit = Listing.limited check limit entities := by
  rw [hread]
  rfl

/-- Where what the store gives is already the list, the number of entities
that it gives is the count. -/
theorem length_read_eq_count (hread : store.read entities condition = entities.filter check) :
    (store.read entities condition).length = Listing.count check entities := by
  rw [hread]
  rfl

/-- Where what the store gives is already the list, the first entity that
it gives is the first that passes the check. -/
theorem head?_read_eq_first (hread : store.read entities condition = entities.filter check) :
    (store.read entities condition).head? = Listing.first check entities := by
  rw [hread]
  exact List.head?_filter

/--
**What the store gives is the list exactly where its condition is exact.**
Where the store makes the test of the condition that it is sent as this
specification does, each among the entities that the application's query
matches, what the store gives is the list exactly when that condition is
exact for the check among those entities.
-/
theorem read_eq_filter_iff_exactOn
    (hstore : ∀ entity ∈ entities,
      store.test (store.sent condition) entity = (store.sent condition).holds entity) :
    store.read entities condition = entities.filter check ↔
      (store.sent condition).ExactOn (fun entity => check entity = true) entities := by
  constructor
  · intro hread entity hmem
    constructor
    · intro hcheck
      have hgiven : entity ∈ store.read entities condition := by
        rw [hread]
        exact List.mem_filter.mpr ⟨hmem, hcheck⟩
      have htest := (List.mem_filter.mp hgiven).2
      rw [hstore entity hmem] at htest
      exact htest
    · intro hholds
      have hgiven : entity ∈ store.read entities condition :=
        List.mem_filter.mpr ⟨hmem, (hstore entity hmem).trans hholds⟩
      rw [hread] at hgiven
      exact (List.mem_filter.mp hgiven).2
  · exact read_eq_filter_of_exact hstore

/--
**A sound condition changes no limited list, where the limit is taken after
the final check.** Where the store keeps the contract, and the condition is
of stored fields and is sound for the check among the entities that the
application's query matches, the list that the limit means among what the
store gives is the list that it means among those entities.
-/
theorem limited_read (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    Listing.limited check limit (store.read entities condition) =
      Listing.limited check limit entities := by
  unfold Listing.limited
  rw [filter_read hkeeps hnamed hsound]

/-- Under the same conditions, the count among what the store gives is the
count among the entities that the application's query matches. -/
theorem count_read (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    Listing.count check (store.read entities condition) = Listing.count check entities := by
  unfold Listing.count
  rw [filter_read hkeeps hnamed hsound]

/-- Under the same conditions, the first entity that passes the check among
what the store gives is the first among the entities that the application's
query matches. -/
theorem first_read (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    Listing.first check (store.read entities condition) = Listing.first check entities := by
  unfold Listing.first
  rw [← List.head?_filter, ← List.head?_filter, filter_read hkeeps hnamed hsound]

/--
**A count that the store takes is no less than the count.** Where the store
keeps the contract, and the condition is of stored fields and is sound for
the check among the entities that the application's query matches, the
store gives at least as many entities as pass the check.
-/
theorem count_le_length_read (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    Listing.count check entities ≤ (store.read entities condition).length := by
  rw [← count_read hkeeps hnamed hsound]
  exact List.length_filter_le _ _

/--
**The store's count is the count only where the store gives the list.**
Where the store keeps the contract, and the condition is of stored fields
and is sound for the check among the entities that the application's query
matches, the store gives as many entities as pass the check exactly when
what it gives is the list.
-/
theorem length_read_eq_count_iff (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    (store.read entities condition).length = Listing.count check entities ↔
      store.read entities condition = entities.filter check := by
  constructor
  · intro hcount
    have hfilter := filter_read (check := check) hkeeps hnamed hsound
    have hlength : ((store.read entities condition).filter check).length =
        (store.read entities condition).length := by
      rw [hfilter, hcount]
      rfl
    rw [← hfilter]
    exact (List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp hlength)).symm
  · exact length_read_eq_count

/--
**The store's count is too high exactly where the store gives an entity
that the check refuses.** Where the store keeps the contract, and the
condition is of stored fields and is sound for the check among the entities
that the application's query matches, the store gives more entities than
pass the check exactly when it gives one that the check refuses.
-/
theorem count_lt_length_read_iff (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    Listing.count check entities < (store.read entities condition).length ↔
      ∃ entity ∈ store.read entities condition, check entity = false := by
  rw [← count_read hkeeps hnamed hsound]
  unfold Listing.count
  rw [List.length_filter_lt_length_iff_exists]
  constructor
  · rintro ⟨entity, hmem, hrefused⟩
    exact ⟨entity, hmem, Bool.eq_false_iff.mpr hrefused⟩
  · rintro ⟨entity, hmem, hrefused⟩
    exact ⟨entity, hmem, Bool.eq_false_iff.mp hrefused⟩

/--
**A limit that the store takes before the final check gives a start of the
limited list.** Where the store keeps the contract, and the condition is of
stored fields and is sound for the check among the entities that the
application's query matches, the first entities that the store gives, as
many as the limit, each checked, are the start of the list that the limit
means. They may be fewer.
-/
theorem filter_take_read_prefix (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    ((store.read entities condition).take limit).filter check <+:
      Listing.limited check limit entities := by
  rw [← limited_read hkeeps hnamed hsound]
  exact List.prefix_take_iff.mpr ⟨(List.take_prefix limit _).filter check,
    Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)⟩

end Store

/-! ## Pages -/

namespace Listing

variable {check matched : Query → Bool} {entities stored : List Query} {entity : Query}
variable {limit start middle stop : Nat}

/--
**A page**: the entities that pass the check, among those from one place to
another. A place is a number of the entities that the application's query
matches, in the order asked for: the entities before it have been dealt
with.
-/
def page (check : Query → Bool) (start stop : Nat) (entities : List Query) : List Query :=
  ((entities.take stop).drop start).filter check

/-- **The rest of the list from a place**: the entities that pass the
check, among those from the place on. -/
def rest (check : Query → Bool) (start : Nat) (entities : List Query) : List Query :=
  (entities.drop start).filter check

/-- The entities from a place on are those as far as a later place, and
those from the later place on. -/
private theorem drop_eq_append (hle : start ≤ stop) :
    entities.drop start = (entities.take stop).drop start ++ entities.drop stop := by
  induction entities generalizing start stop with
  | nil => simp
  | cons head tail ih =>
    cases stop with
    | zero =>
      have hzero : start = 0 := Nat.le_zero.mp hle
      subst hzero
      rfl
    | succ stop =>
      cases start with
      | zero =>
        show head :: tail = head :: (tail.take stop ++ tail.drop stop)
        rw [List.take_append_drop]
      | succ start => exact ih (Nat.le_of_succ_le_succ hle)

/-- The rest of the list from the first place is the list. -/
theorem rest_zero : rest check 0 entities = entities.filter check := rfl

/-- A page from the first place is the entities that pass the check, among
those before the place where it stops. -/
theorem page_zero : page check 0 stop entities = (entities.take stop).filter check := rfl

/-- A page that stops at the place where it starts, or before it, has no
entity. -/
theorem page_eq_nil_of_le (hle : stop ≤ start) : page check start stop entities = [] := by
  unfold page
  rw [List.drop_eq_nil_of_le (Nat.le_trans (List.length_take_le _ _) hle)]
  rfl

/--
**A page is the next part of the list.** Where a page does not stop before
it starts, the page, and the rest of the list from the place where it
stops, are the rest of the list from the place where it starts.
-/
theorem page_append_rest (hle : start ≤ stop) :
    page check start stop entities ++ rest check stop entities = rest check start entities := by
  unfold page rest
  rw [← List.filter_append, ← drop_eq_append hle]

/-- A page is the start of the rest of the list from the place where it
starts. -/
theorem page_prefix_rest : page check start stop entities <+: rest check start entities := by
  rcases Nat.le_total start stop with hle | hle
  · exact ⟨rest check stop entities, page_append_rest hle⟩
  · rw [page_eq_nil_of_le hle]
    exact List.nil_prefix

/--
**Two pages that follow one another are one page.** Where neither stops
before it starts, a page from a place to a second, and a page from the
second to a third, are the page from the first to the third.
-/
theorem page_append (hfirst : start ≤ middle) (hsecond : middle ≤ stop) :
    page check start middle entities ++ page check middle stop entities =
      page check start stop entities := by
  unfold page
  rw [← List.filter_append]
  congr 1
  have hsplit := drop_eq_append (entities := entities.take stop) hfirst
  rw [List.take_take, Nat.min_eq_left hsecond] at hsplit
  exact hsplit.symm

/-- **A page that stops at the end is the rest of the list.** The end is
the number of the entities, or any place past it. -/
theorem page_of_end (hend : entities.length ≤ stop) :
    page check start stop entities = rest check start entities := by
  unfold page rest
  rw [List.take_of_length_le hend]

/--
**A page that has enough gives the next entities of the list.** Where a
page has at least as many entities as a limit, its first entities, as many
as the limit, are those of the rest of the list from the place where it
starts.
-/
theorem take_page_of_enough (henough : limit ≤ (page check start stop entities).length) :
    (page check start stop entities).take limit = (rest check start entities).take limit := by
  rcases Nat.le_total start stop with hle | hle
  · rw [← page_append_rest hle, List.take_append_of_le_length henough]
  · rw [page_eq_nil_of_le hle] at henough ⊢
    have hzero : limit = 0 := Nat.le_zero.mp henough
    subst hzero
    rfl

/--
**A page that is filled gives the next entities of the list.** A page that
has as many entities as a limit is the first entities of the rest of the
list from the place where it starts, as many as the limit.
-/
theorem page_of_filled (hfilled : (page check start stop entities).length = limit) :
    page check start stop entities = (rest check start entities).take limit := by
  rw [← take_page_of_enough (Nat.le_of_eq hfilled.symm),
    List.take_of_length_le (Nat.le_of_eq hfilled)]

/-- The first entities that pass a check, as many as a limit, are those that
pass among some number of the first entities. -/
private theorem exists_take_filter (check : Query → Bool) (limit : Nat)
    (entities : List Query) :
    ∃ number, number ≤ entities.length ∧
      (entities.take number).filter check = (entities.filter check).take limit := by
  induction entities generalizing limit with
  | nil => exact ⟨0, Nat.le_refl _, by simp⟩
  | cons head tail ih =>
    cases limit with
    | zero => exact ⟨0, Nat.zero_le _, rfl⟩
    | succ limit =>
      cases hcheck : check head with
      | true =>
        obtain ⟨number, hle, hsame⟩ := ih limit
        refine ⟨number + 1, Nat.succ_le_succ hle, ?_⟩
        rw [List.take_succ_cons, List.filter_cons_of_pos hcheck, List.filter_cons_of_pos hcheck,
          List.take_succ_cons, hsame]
      | false =>
        obtain ⟨number, hle, hsame⟩ := ih (limit + 1)
        refine ⟨number + 1, Nat.succ_le_succ hle, ?_⟩
        rw [List.take_succ_cons, List.filter_cons_of_neg (by simp [hcheck]),
          List.filter_cons_of_neg (by simp [hcheck]), hsame]

/--
**A page that is cut to a limit is a page that stops no later.** Where a
page does not stop before it starts, its first entities, as many as a limit,
are the page from the same place to some place that is no earlier than that
one, and no later than the place where the page stops.
-/
theorem take_page_eq_page (hle : start ≤ stop) :
    ∃ place, start ≤ place ∧ place ≤ stop ∧
      (page check start stop entities).take limit = page check start place entities := by
  obtain ⟨number, hnumber, hsame⟩ :=
    exists_take_filter check limit ((entities.take stop).drop start)
  rw [List.length_drop, List.length_take] at hnumber
  have hwithin : start + number ≤ stop := by omega
  refine ⟨start + number, Nat.le_add_right _ _, hwithin, ?_⟩
  unfold page
  rw [← hsame, List.take_drop, List.take_take, Nat.min_eq_left hwithin]

/--
**Reading on until enough are found.** Where the entities that pass the
check, among those before a place, are at least as many as the limit, the
first of them, as many as the limit, are the list that the limit means.
-/
theorem limited_of_enough (henough : limit ≤ (page check 0 stop entities).length) :
    (page check 0 stop entities).take limit = limited check limit entities :=
  take_page_of_enough henough

/-- **Or to the end.** Where the place is the end, the first of the
entities that pass the check, as many as the limit, are the list that the
limit means. -/
theorem limited_of_end (hend : entities.length ≤ stop) :
    (page check 0 stop entities).take limit = limited check limit entities := by
  rw [page_of_end hend]
  rfl

/-- **Reading on until one is found.** Where an entity passes the check
among those before a place, the first of them is the first entity that
passes the check. -/
theorem first_eq_head?_page (hfound : 1 ≤ (page check 0 stop entities).length) :
    first check entities = (page check 0 stop entities).head? := by
  rw [first_eq_head?_limited, ← limited_of_enough hfound, List.head?_take]
  simp

/-- The entities that pass the check, among those before a place, are no
more in number than the count. -/
theorem length_page_le_count : (page check 0 stop entities).length ≤ count check entities :=
  page_prefix_rest.length_le

/-- **A count needs every entity checked.** Where the place is the end,
the entities that pass the check, among those before it, are as many as
the count. -/
theorem length_page_eq_count_of_end (hend : entities.length ≤ stop) :
    (page check 0 stop entities).length = count check entities := by
  rw [page_of_end hend]
  rfl

/--
**Pages that are read in turn**: from a place, each page stops at the next
of the places given, and the next page starts there.
-/
def pages (check : Query → Bool) (entities : List Query) (start : Nat) :
    List Nat → List (List Query)
  | [] => []
  | stop :: stops => page check start stop entities :: pages check entities stop stops

/-- There are as many pages as places where a page stops. -/
theorem length_pages {stops : List Nat} :
    (pages check entities start stops).length = stops.length := by
  induction stops generalizing start with
  | nil => rfl
  | cons stop stops ih => exact congrArg (· + 1) ih

/--
**Pages that are read in turn are one page.** Where each place is no
earlier than those before it, the pages, joined, are the page from the
first place to the last.
-/
theorem flatten_pages {stops : List Nat} (hmoves : (start :: stops).Pairwise (· ≤ ·)) :
    (pages check entities start stops).flatten =
      page check start (stops.getLastD start) entities := by
  induction stops generalizing start with
  | nil => exact (page_eq_nil_of_le (Nat.le_refl _)).symm
  | cons stop stops ih =>
    obtain ⟨hpast, hrest⟩ := List.pairwise_cons.mp hmoves
    show page check start stop entities ++ (pages check entities stop stops).flatten = _
    rw [ih hrest, List.getLastD_cons]
    refine page_append (hpast stop List.mem_cons_self) ?_
    rcases List.mem_cons.mp (List.getLastD_mem_cons (l := stops) (a := stop)) with hsame | hmem
    · exact Nat.le_of_eq hsame.symm
    · exact (List.pairwise_cons.mp hrest).1 _ hmem

/--
**Pages that are read to the end are the list.** Where the pages start at
the first place, each place is no earlier than those before it, and the
last place is the end, the pages, joined, are the list, wherever each page
stops.
-/
theorem flatten_pages_of_end {stops : List Nat} (hmoves : (0 :: stops).Pairwise (· ≤ ·))
    (hend : entities.length ≤ stops.getLastD 0) :
    (pages check entities 0 stops).flatten = entities.filter check := by
  rw [flatten_pages hmoves, page_of_end hend]
  rfl

/-- Places of which each is past those before it, and none past a last
place, are at most one more than that last place. -/
private theorem length_places_le {places : List Nat} {last : Nat}
    (hmoves : places.Pairwise (· < ·)) (hwithin : ∀ place ∈ places, place ≤ last) :
    places.length ≤ last + 1 := by
  have hfrom : ∀ lower, (∀ place ∈ places, lower ≤ place) →
      places.length ≤ last + 1 - lower := by
    induction places with
    | nil => intro lower _; exact Nat.zero_le _
    | cons place others ih =>
      intro lower hlower
      obtain ⟨hpast, hrest⟩ := List.pairwise_cons.mp hmoves
      have hothers := ih hrest (fun other hmem => hwithin other (List.mem_cons_of_mem _ hmem))
        (place + 1) (fun other hmem => hpast other hmem)
      have hplace := hwithin place (List.mem_cons_self ..)
      have hlow := hlower place (List.mem_cons_self ..)
      show others.length + 1 ≤ last + 1 - lower
      omega
  exact hfrom 0 fun _ _ => Nat.zero_le _

/--
**Pages that each move the place on are no more in number than the
entities.** Where each place is past those before it, and no page stops
past the number of the entities, there are no more pages than entities.
-/
theorem length_pages_le {stops : List Nat} (hmoves : (start :: stops).Pairwise (· < ·))
    (hwithin : ∀ stop ∈ stops, stop ≤ entities.length) :
    (pages check entities start stops).length ≤ entities.length := by
  rw [length_pages]
  cases stops with
  | nil => exact Nat.zero_le _
  | cons stop others =>
    have hall : ∀ place ∈ start :: stop :: others, place ≤ entities.length := by
      intro place hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Nat.le_trans
          (Nat.le_of_lt ((List.pairwise_cons.mp hmoves).1 stop List.mem_cons_self))
          (hwithin stop List.mem_cons_self)
      · exact hwithin place hmem
    exact Nat.le_of_succ_le_succ (length_places_le hmoves hall)

end Listing

namespace Store

variable {store : Store} {condition : Condition} {entities stored : List Query}
variable {check matched : Query → Bool} {limit start stop : Nat}

/--
**What the store gives between two places, each checked, is the page.**
Where the store keeps the contract, and the condition is of stored fields
and is sound for the check among the entities that the application's query
matches, the entities that the store gives of those from one place to
another, each checked, are the page.
-/
theorem filter_read_page (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    (store.read ((entities.take stop).drop start) condition).filter check =
      Listing.page check start stop entities :=
  filter_read hkeeps hnamed fun entity hmem =>
    hsound entity (List.mem_of_mem_take (List.mem_of_mem_drop hmem))

end Store

/-! ## A remove of every match -/

namespace Listing

variable {check matched : Query → Bool} {entities stored other : List Query} {entity : Query}

/--
**What a remove of every match removes**: the stored entities that the
query matches and that pass the check of a remove.
-/
def removed (matched check : Query → Bool) (stored : List Query) : List Query :=
  (stored.filter matched).filter check

/--
**What a remove of every match leaves**: each stored entity that the query
does not match, and each that it matches and the check of a remove refuses.
-/
def kept (matched check : Query → Bool) (stored : List Query) : List Query :=
  stored.filter fun entity => !(matched entity && check entity)

/-- An entity is removed exactly when it is stored, the query matches it,
and it passes the check of a remove. -/
theorem mem_removed_iff :
    entity ∈ removed matched check stored ↔
      entity ∈ stored ∧ matched entity = true ∧ check entity = true := by
  unfold removed
  rw [List.mem_filter, List.mem_filter, and_assoc]

/-- **The others are left.** An entity is left exactly when it is stored,
and the query does not match it or the check of a remove refuses it. -/
theorem mem_kept_iff :
    entity ∈ kept matched check stored ↔
      entity ∈ stored ∧ (matched entity = false ∨ check entity = false) := by
  unfold kept
  rw [List.mem_filter]
  cases matched entity <;> cases check entity <;> simp

/-- **Each stored entity is removed or left, and none is both.** What is
removed and what is left are, together, the stored entities. -/
theorem removed_append_kept_perm :
    (removed matched check stored ++ kept matched check stored).Perm stored := by
  unfold removed kept
  rw [List.filter_filter]
  have hsame : (stored.filter fun entity => !(matched entity && check entity)) =
      stored.filter fun entity => !(check entity && matched entity) :=
    List.filter_congr fun entity _ => by rw [Bool.and_comm]
  rw [hsame]
  exact List.filter_append_perm (fun entity => check entity && matched entity) stored

/-- A remove of every match removes the same entities from the stored
entities without the matches that the check of a remove refuses. -/
theorem removed_without_refused :
    removed matched check (stored.filter fun entity => !(matched entity && !check entity)) =
      removed matched check stored := by
  unfold removed
  rw [List.filter_filter, List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro entity _
  cases matched entity <;> cases check entity <;> rfl

/--
**What is removed does not turn on the matches that are refused.** Where
two lists of stored entities are the same once the matches that the check
of a remove refuses are taken out of each, a remove of every match removes
the same entities from each.
-/
theorem removed_congr_refused
    (hsame : (stored.filter fun entity => !(matched entity && !check entity)) =
      other.filter fun entity => !(matched entity && !check entity)) :
    removed matched check stored = removed matched check other := by
  rw [← removed_without_refused (stored := stored), hsame, removed_without_refused]

end Listing

namespace Store

variable {store : Store} {condition : Condition} {stored : List Query}
variable {check matched : Query → Bool}

/--
**A remove of every match may be read with a sound condition.** Where the
store keeps the contract, and the condition is of stored fields and is
sound for the check of a remove among the entities that the query matches,
the entities that the store gives of those, each checked as a remove, are
what the remove of every match removes.
-/
theorem filter_read_eq_removed (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) (stored.filter matched)) :
    (store.read (stored.filter matched) condition).filter check =
      Listing.removed matched check stored :=
  filter_read hkeeps hnamed hsound

end Store

end SenecaAccess
