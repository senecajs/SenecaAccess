import SenecaAccess.Limited
import SenecaAccess.DeclaredExamples

/-!
# Worked examples: limits, order and counts

Checks `Listing.limited`, `count`, `first`, `page`/`pages`/`rest`, store-level
limits and counts (exact vs sound conditions and loose stores), row-skip vs
entity-skip, and `removed`/`kept` for multi-match removes.
-/

namespace SenecaAccess.LimitedExamples

open Patrun ContextExamples DeclaredExamples

def rows := [away, mine, theirs, shown, spare]
def check (entity : Query) : Bool := decide (guest.AllowsEntity loading facts entity)
def loose : Store := { test := fun _ _ => true }
def sent : Condition := guest.declaredCondition known [assignee]

/-! ## Limits, counts, first, and store-side optimization -/

example : guest.visible loading facts rows = rows.filter check := rfl
example : dir.visibleIn kinds DeclaredExamples.forAlice alice [("org", "initech")] issue
      loading (PinnedExamples.facts alice [("org", "initech")]) rows = rows.filter checkIn := rfl
example : Listing.limited check 5 rows = rows.filter check := Listing.limited_of_count_le (by decide)
example : Listing.first check rows = (Listing.limited check 1 rows).head? :=
  Listing.first_eq_head?_limited
example : (Store.exact.read issues (guest.declaredCondition known [assigneeExactly])).take 1 =
    Listing.limited check 1 issues := Store.take_read_eq_limited read_exactly
example : (Store.exact.read issues (guest.declaredCondition known [assigneeExactly])).length =
    Listing.count check issues := Store.length_read_eq_count read_exactly
example : loose.Keeps := fun _ _ _ _ _ => rfl
example : Listing.count check rows ≤ (Store.exact.read rows sent).length :=
  Store.count_le_length_read Store.keeps_exact (by decide) (by decide)
example : Listing.count check rows < (Store.exact.read rows sent).length :=
  (Store.count_lt_length_read_iff Store.keeps_exact (by decide) (by decide)).mpr
    ⟨away, List.mem_filter.mpr ⟨List.mem_cons_self, by decide⟩, by decide⟩
example : ¬ Store.exact.read rows sent = rows.filter check := fun hread =>
  absurd ((Store.length_read_eq_count_iff Store.keeps_exact (by decide) (by decide)).mpr hread)
    (by decide)
example : ((Store.exact.read rows sent).take 2).filter check <+: Listing.limited check 2 rows :=
  Store.filter_take_read_prefix Store.keeps_exact (by decide) (by decide)
example : Listing.limited check 2 (Store.exact.read rows sent) = Listing.limited check 2 rows :=
  Store.limited_read Store.keeps_exact (by decide) (by decide)
example : Listing.count check (Store.exact.read rows sent) = Listing.count check rows :=
  Store.count_read Store.keeps_exact (by decide) (by decide)
example : Listing.first check (Store.exact.read rows sent) = Listing.first check rows :=
  Store.first_read Store.keeps_exact (by decide) (by decide)

example :
    ids (rows.filter check) = ids [mine, shown] ∧
    ids (Listing.limited check 1 rows) = ids [mine] ∧
    ids (Listing.limited check 2 rows) = ids [mine, shown] ∧
    Listing.count check rows = 2 ∧
    ids (Listing.first check rows).toList = ids [mine] ∧
    (loose.sent (guest.declaredCondition known [assigneeExactly])).ExactOn
      (fun entity => check entity = true) issues ∧
    (loose.read issues (guest.declaredCondition known [assigneeExactly])).length = 4 ∧
    Listing.count check issues = 2 ∧
    sent.SoundOn (fun entity => check entity = true) rows ∧
    ids (Store.exact.read rows sent) = ids [away, mine, shown] ∧
    (Store.exact.read rows sent).length = 3 ∧
    ¬ (Store.exact.read rows sent).length = Listing.count check rows ∧
    ¬ (Store.exact.sent sent).ExactOn (fun entity => check entity = true) rows ∧
    ids (((Store.exact.read rows sent).take 2).filter check) = ids [mine] := by decide

/-! ## Reading on, and pages -/

example : (Listing.page check 0 4 rows).take 2 = Listing.limited check 2 rows :=
  Listing.limited_of_enough (by decide)
example : Listing.page check 0 2 rows ++ Listing.page check 2 3 rows ++
    Listing.page check 3 5 rows = rows.filter check := by
  rw [Listing.page_append (by decide) (by decide), Listing.page_append (by decide) (by decide),
    Listing.page_of_end (by decide)]; rfl
example : Listing.page check 0 2 rows = (Listing.rest check 0 rows).take 1 :=
  Listing.page_of_filled (by decide)
example : ∃ place, 0 ≤ place ∧ place ≤ 4 ∧
    (Listing.page check 0 4 rows).take 1 = Listing.page check 0 place rows :=
  Listing.take_page_eq_page (by decide)
example : Listing.page check 2 3 rows <+: Listing.rest check 2 rows := Listing.page_prefix_rest
example : Listing.page check 2 5 rows = Listing.rest check 2 rows :=
  Listing.page_of_end (by decide)
example : (Store.exact.read ((rows.take 2).drop 0) sent).filter check =
    Listing.page check 0 2 rows :=
  Store.filter_read_page Store.keeps_exact (by decide) (by decide)
example : (Listing.page check 0 5 rows).length = Listing.count check rows :=
  Listing.length_page_eq_count_of_end (by decide)
example : (Listing.pages check rows 0 [2, 3, 5]).flatten = rows.filter check :=
  Listing.flatten_pages_of_end (by decide) (by decide)
example : (Listing.pages check rows 0 [2, 3, 5]).length ≤ rows.length :=
  Listing.length_pages_le (by decide) (by decide)
example : Listing.first check rows = (Listing.page check 0 2 rows).head? :=
  Listing.first_eq_head?_page (by decide)

example :
    ids (Listing.page check 0 2 rows) = ids [mine] ∧
    ids (Listing.page check 0 4 rows) = ids [mine, shown] ∧
    ids (Listing.page check 2 3 rows) = [] ∧
    ids (Listing.page check 3 5 rows) = ids [shown] ∧
    ids ((Listing.page check 0 4 rows).take 1) = ids (Listing.page check 0 2 rows) ∧
    ids ((Listing.page check 0 4 rows).take 1 ++ Listing.rest check 2 rows) =
      ids (rows.filter check) ∧
    ids ((Listing.page check 0 4 rows).take 1 ++ Listing.rest check 4 rows) = ids [mine] ∧
    ids (Listing.rest check 2 rows) = ids [shown] ∧
    (Listing.page check 0 2 rows).length = 1 ∧
    (Listing.pages check rows 0 [2, 3, 5]).map ids = [ids [mine], [], ids [shown]] ∧
    ids ((rows.drop 1).filter check) = ids [mine, shown] ∧
    ids ((rows.filter check).drop 1) = ids [shown] := by decide

/-! ## A remove of every match -/

def remover : Policy := Policy.grant [[("cmd", "remove"), ("@assignee_id", "alice")]]
def mayRemove (entity : Query) : Bool :=
  decide (remover.AllowsOperation removing facts (.remove entity))
def assigned (entity : Query) : Bool := (entity "@assignee_id").isSome

example : (Listing.removed assigned mayRemove rows ++ Listing.kept assigned mayRemove rows).Perm
    rows := Listing.removed_append_kept_perm
example : Listing.removed assigned mayRemove
      (rows.filter fun entity => !(assigned entity && !mayRemove entity)) =
    Listing.removed assigned mayRemove rows := Listing.removed_without_refused

example :
    ids (rows.filter assigned) = ids [away, mine, theirs] ∧
    ids (Listing.removed assigned mayRemove rows) = ids [away, mine] ∧
    ids (Listing.kept assigned mayRemove rows) = ids [theirs, shown, spare] ∧
    ids (Listing.removed assigned mayRemove [away, mine, shown, spare]) = ids [away, mine] ∧
    ids (Listing.first mayRemove (rows.filter assigned)).toList = ids [away] ∧
    ids (rows.filter fun entity => decide (remover.AllowsEntity loading facts entity)) = [] := by
  decide

end SenecaAccess.LimitedExamples
