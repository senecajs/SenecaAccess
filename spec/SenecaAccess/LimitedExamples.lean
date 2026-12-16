import SenecaAccess.Limited
import SenecaAccess.DeclaredExamples

/-!
# Worked examples: limits, order and counts

Five issues of `initech`, in an order, with the guest's policy of
`SenecaAccess/DeclaredExamples.lean`. The examples show the list that a
limit means, the count and the first match; a store that takes the limit and
the count where what it gives is the list; a store that gives every entity,
whose count is wrong with a condition that is exact; a condition that is
sound and not exact, with which the store's count is too high and its limit
gives too few; reading on until enough are found; pages, one of which is
empty without being the end; a page that is cut to a limit, and where the
next page then starts; a skip in the store, which is not a skip in the list;
and a remove of every match. The build checks every example, so it fails if
any of them is false. Most are proofs by `decide`. Each of the others
applies a theorem or holds by the definitions.
-/

namespace SenecaAccess.LimitedExamples

open Patrun ContextExamples DeclaredExamples

/-! ## The list that a limit means -/

/-- Five issues of `initech`, in the order asked for. The guest's policy of
`SenecaAccess/DeclaredExamples.lean` shows the second and the fourth: the
issue for which the application works out `%assignee`, and the public one.
The first is assigned to alice as well, and the application works out no
`%assignee` for it. -/
def rows := [away, mine, theirs, shown, spare]

/-- The check of one issue, as the final check of a list makes it. -/
def check (entity : Query) : Bool := decide (guest.AllowsEntity loading facts entity)

example : ids (rows.filter check) = ids [mine, shown] := by decide

/-- The list of one policy is the entities, each checked, and so is the
list of a request in a context. So what is stated of a check is stated of
each. -/
example : guest.visible loading facts rows = rows.filter check := rfl
example : dir.visibleIn kinds DeclaredExamples.forAlice alice [("org", "initech")] issue
      loading (PinnedExamples.facts alice [("org", "initech")]) rows = rows.filter checkIn :=
  rfl

/-- A limit of one means the first issue that the guest may load, and a
limit of two means both. A limit past the count means the whole list. -/
example : ids (Listing.limited check 1 rows) = ids [mine] := by decide
example : ids (Listing.limited check 2 rows) = ids [mine, shown] := by decide
example : Listing.limited check 5 rows = rows.filter check :=
  Listing.limited_of_count_le (by decide)

/-- The count is two, and the first issue that passes is the second. -/
example : Listing.count check rows = 2 := by decide
example : ids (Listing.first check rows).toList = ids [mine] := by decide
example : Listing.first check rows = (Listing.limited check 1 rows).head? :=
  Listing.first_eq_head?_limited

/-! ## Where the store takes the limit and the count -/

/-- With the declaration that says "exactly when", what the exact store
gives of the four issues is already the list
(`DeclaredExamples.read_exactly`). So the store takes the limit and the
count. -/
example : (Store.exact.read issues (guest.declaredCondition known [assigneeExactly])).take 1 =
    Listing.limited check 1 issues :=
  Store.take_read_eq_limited read_exactly
example : (Store.exact.read issues (guest.declaredCondition known [assigneeExactly])).length =
    Listing.count check issues :=
  Store.length_read_eq_count read_exactly

/-- A store that gives every entity, whatever condition it is sent. It keeps
the contract. The same condition is exact for the check among the four
issues, and this store gives four of them where the count is two. So a
condition that is exact is not enough: the store has to make the test as
this specification does. -/
def loose : Store := { test := fun _ _ => true }

example : loose.Keeps := fun _ _ _ _ _ => rfl
example : (loose.sent (guest.declaredCondition known [assigneeExactly])).ExactOn
    (fun entity => check entity = true) issues := by decide
example : (loose.read issues (guest.declaredCondition known [assigneeExactly])).length = 4 := by
  decide
example : Listing.count check issues = 2 := by decide

/-- The condition with the declaration that holds one way is sound for the
five issues, and it is not exact: the store gives three of them. -/
def sent : Condition := guest.declaredCondition known [assignee]

example : sent.SoundOn (fun entity => check entity = true) rows := by decide
example : ids (Store.exact.read rows sent) = ids [away, mine, shown] := by decide

/-- A count that the store takes is then three, where the count is two. It
is never less than the count, and it is more because the store gives an
issue that the check refuses. -/
example : (Store.exact.read rows sent).length = 3 := by decide
example : Listing.count check rows ≤ (Store.exact.read rows sent).length :=
  Store.count_le_length_read Store.keeps_exact (by decide) (by decide)
example : Listing.count check rows < (Store.exact.read rows sent).length :=
  (Store.count_lt_length_read_iff Store.keeps_exact (by decide) (by decide)).mpr
    ⟨away, List.mem_filter.mpr ⟨List.mem_cons_self, by decide⟩, by decide⟩

/-- The store's count is not the count, so what the store gives is not the
list, and the condition is not exact for the check among the five issues. -/
example : ¬ (Store.exact.read rows sent).length = Listing.count check rows := by decide
example : ¬ Store.exact.read rows sent = rows.filter check := fun hread =>
  absurd ((Store.length_read_eq_count_iff Store.keeps_exact (by decide) (by decide)).mpr hread)
    (by decide)
example : ¬ (Store.exact.sent sent).ExactOn (fun entity => check entity = true) rows := by
  decide

/-- A limit of two that the store takes gives two issues, and the final
check leaves one of them. That is a start of the list that the limit
means, and it is one issue short. -/
example : ids (((Store.exact.read rows sent).take 2).filter check) = ids [mine] := by decide
example : ((Store.exact.read rows sent).take 2).filter check <+: Listing.limited check 2 rows :=
  Store.filter_take_read_prefix Store.keeps_exact (by decide) (by decide)

/-- Taken after the final check, the limit, the count and the first are
those of the list. -/
example : Listing.limited check 2 (Store.exact.read rows sent) = Listing.limited check 2 rows :=
  Store.limited_read Store.keeps_exact (by decide) (by decide)
example : Listing.count check (Store.exact.read rows sent) = Listing.count check rows :=
  Store.count_read Store.keeps_exact (by decide) (by decide)
example : Listing.first check (Store.exact.read rows sent) = Listing.first check rows :=
  Store.first_read Store.keeps_exact (by decide) (by decide)

/-! ## Reading on, and pages -/

/-- As far as the second place the reading has found one issue, which is
not enough for a limit of two. As far as the fourth it has found two, and
they are the list that the limit means. -/
example : ids (Listing.page check 0 2 rows) = ids [mine] := by decide
example : ids (Listing.page check 0 4 rows) = ids [mine, shown] := by decide
example : (Listing.page check 0 4 rows).take 2 = Listing.limited check 2 rows :=
  Listing.limited_of_enough (by decide)

/-- Three pages that follow one another. The second is empty and is not
the end: the one issue that it deals with is refused. The third stops at
the end. Together they are the list. -/
example : ids (Listing.page check 2 3 rows) = [] := by decide
example : ids (Listing.page check 3 5 rows) = ids [shown] := by decide
example : Listing.page check 0 2 rows ++ Listing.page check 2 3 rows ++
    Listing.page check 3 5 rows = rows.filter check := by
  rw [Listing.page_append (by decide) (by decide), Listing.page_append (by decide) (by decide),
    Listing.page_of_end (by decide)]
  rfl

/-- A page that has as many issues as a limit of one is the next issue of
the list. -/
example : Listing.page check 0 2 rows = (Listing.rest check 0 rows).take 1 :=
  Listing.page_of_filled (by decide)

/-- A page that is cut to a limit of one. The reading stopped at the fourth
place with two issues. The first of them is the page that stops at the
second place, and with the rest of the list from there it is the list. With
the rest of the list from the fourth place, where the reading stopped, the
issue that was cut is lost. -/
example : ids ((Listing.page check 0 4 rows).take 1) = ids (Listing.page check 0 2 rows) := by
  decide
example : ∃ place, 0 ≤ place ∧ place ≤ 4 ∧
    (Listing.page check 0 4 rows).take 1 = Listing.page check 0 place rows :=
  Listing.take_page_eq_page (by decide)
example : ids ((Listing.page check 0 4 rows).take 1 ++ Listing.rest check 2 rows) =
    ids (rows.filter check) := by decide
example : ids ((Listing.page check 0 4 rows).take 1 ++ Listing.rest check 4 rows) =
    ids [mine] := by decide

/-- A page is the start of the rest of the list from its place, and a page
that stops at the end is that rest. -/
example : ids (Listing.rest check 2 rows) = ids [shown] := by decide
example : Listing.page check 2 3 rows <+: Listing.rest check 2 rows :=
  Listing.page_prefix_rest
example : Listing.page check 2 5 rows = Listing.rest check 2 rows :=
  Listing.page_of_end (by decide)

/-- What the store gives between two places, each checked, is the page. -/
example : (Store.exact.read ((rows.take 2).drop 0) sent).filter check =
    Listing.page check 0 2 rows :=
  Store.filter_read_page Store.keeps_exact (by decide) (by decide)

/-- A count that is taken before the end may be short. At the end it is the
count. -/
example : (Listing.page check 0 2 rows).length = 1 := by decide
example : (Listing.page check 0 5 rows).length = Listing.count check rows :=
  Listing.length_page_eq_count_of_end (by decide)

/-- The same three pages, read in turn. Joined, they are the list. Each
moves the place on and none stops past the five issues, so there are no
more pages than issues. -/
example : (Listing.pages check rows 0 [2, 3, 5]).map ids = [ids [mine], [], ids [shown]] := by
  decide
example : (Listing.pages check rows 0 [2, 3, 5]).flatten = rows.filter check :=
  Listing.flatten_pages_of_end (by decide) (by decide)
example : (Listing.pages check rows 0 [2, 3, 5]).length ≤ rows.length :=
  Listing.length_pages_le (by decide) (by decide)

/-- Reading on until one issue is found gives the first. -/
example : Listing.first check rows = (Listing.page check 0 2 rows).head? :=
  Listing.first_eq_head?_page (by decide)

/-- **A number of rows to skip is not a number of entities to skip.** With
the first row skipped in the store, the final check still shows both
issues: the row that is skipped is one that the guest may not load. The
list after its first entity has one issue. -/
example : ids ((rows.drop 1).filter check) = ids [mine, shown] := by decide
example : ids ((rows.filter check).drop 1) = ids [shown] := by decide

/-! ## A remove of every match -/

/-- A policy that lets its actor remove an issue that is assigned to
alice, and the check of one issue as a remove. -/
def remover : Policy := Policy.grant [[("cmd", "remove"), ("@assignee_id", "alice")]]

def mayRemove (entity : Query) : Bool :=
  decide (remover.AllowsOperation removing facts (.remove entity))

/-- The query of the remove matches the issues that have an assignee: three
of the five. -/
def assigned (entity : Query) : Bool := (entity "@assignee_id").isSome

example : ids (rows.filter assigned) = ids [away, mine, theirs] := by decide

/-- The remove of every match removes the two that are assigned to alice.
The issue that is assigned to bob is left, and so are the two that the
query does not match. -/
example : ids (Listing.removed assigned mayRemove rows) = ids [away, mine] := by decide
example : ids (Listing.kept assigned mayRemove rows) = ids [theirs, shown, spare] := by decide
example : (Listing.removed assigned mayRemove rows ++ Listing.kept assigned mayRemove rows).Perm
    rows :=
  Listing.removed_append_kept_perm

/-- It removes the same two from a store that does not hold bob's issue,
which is the one match that the check refuses. -/
example : ids (Listing.removed assigned mayRemove [away, mine, shown, spare]) =
    ids [away, mine] := by decide
example : Listing.removed assigned mayRemove
      (rows.filter fun entity => !(assigned entity && !mayRemove entity)) =
    Listing.removed assigned mayRemove rows :=
  Listing.removed_without_refused

/-- A remove of one match takes the first issue that the actor may remove.
The actor may load none of the five: the check is that of a remove, and not
that of a load. -/
example : ids (Listing.first mayRemove (rows.filter assigned)).toList = ids [away] := by decide
example : ids (rows.filter fun entity => decide (remover.AllowsEntity loading facts entity)) =
    [] := by decide

end SenecaAccess.LimitedExamples
