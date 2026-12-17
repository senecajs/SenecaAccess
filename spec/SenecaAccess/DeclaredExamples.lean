import SenecaAccess.Declared
import SenecaAccess.KnownExamples

/-!
# Worked examples: declared conditions and helper fields

Checks one-way and exact `Declaration`s, wrong declarations, exclusions on
derived values, declared conditions in a context, `Helper` fields on keyed
stores, missing helpers, and helpers under `not`.
-/

namespace SenecaAccess.DeclaredExamples

open Patrun ContextExamples

/-! ## A declared condition -/

def mine := queryOf [("@id", "i1"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@assignee_id", "alice"), ("%assignee", true)]
def theirs := queryOf [("@id", "i2"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@assignee_id", "bob")]
def shown := queryOf [("@id", "i3"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@public", true)]
def spare := queryOf [("@id", "i4"), ("@org_id", "initech"), ("@project_id", "intranet")]
def away := queryOf [("@id", "i5"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@assignee_id", "alice")]
def issues := [mine, theirs, shown, spare]
def known : Known := { message := loading, actor := facts, records := queryOf [], passed := [] }

theorem of_issues : ∀ entity ∈ issues, known.Of entity := by
  intro entity hmem
  simp only [issues, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> exact Known.of_queryOf rfl (by decide)

def guest : Policy :=
  Policy.grant [[("cmd", "load"), ("@public", true)], [("cmd", "load"), ("%assignee", true)]]
def assignee : Declaration :=
  { name := "assignee", value := true, condition := .equals "assignee_id" "alice" }
def assigneeExactly : Declaration := { assignee with exactly := true }
def wrong : Declaration :=
  { name := "assignee", value := true, condition := .equals "assignee_id" "bob" }
def unblocked : Policy := (Policy.grant [[("cmd", "load")]]).excluding [[("%blocked", true)]]
def blocked : Declaration :=
  { name := "blocked", value := true, condition := .equals "blocked" true, exactly := true }

example : (guest.condition known).Weaker (guest.declaredCondition known [assignee]) :=
  Policy.weaker_condition_declaredCondition

example : guest.visible loading facts
      (Store.exact.read issues (guest.declaredCondition known [assignee])) =
    guest.visible loading facts issues :=
  Policy.visible_read_declaredCondition (known := known) Store.keeps_exact (by decide)
    (by decide) of_issues (by decide)

example : guest.declaredSufficient known [assigneeExactly] =
    guest.declaredCondition known [assigneeExactly] :=
  Policy.declaredSufficient_eq_declaredCondition (by decide)

theorem read_exactly : Store.exact.read issues (guest.declaredCondition known [assigneeExactly]) =
    guest.visible loading facts issues :=
  Policy.read_declaredCondition_eq_visible (known := known) (by decide) (by decide)
    (by decide) of_issues (by decide)

example : (Store.exact.read issues (guest.declaredCondition known [assigneeExactly])).length =
    (guest.visible loading facts issues).length := by rw [read_exactly]

example : (guest.visible loading facts
      (Store.exact.read issues (guest.declaredCondition known [wrong]))).Sublist
    (guest.visible loading facts issues) :=
  Policy.visible_read_sublist _ _ _ _ _ _

example :
    ids (guest.visible loading facts issues) = ids [mine, shown] ∧
    (guest.condition known).simplify = .always ∧
    assignee.pair = (("%assignee", true) : Key × Value) ∧
    (∀ entity ∈ issues, assignee.Holds entity) ∧
    known.grantedWith [assignee] false [("cmd", "load"), ("%assignee", true)] =
      .and (.equals "assignee_id" "alice") .always ∧
    known.grantedWith [assignee] false [("cmd", "load"), ("%assignee", false)] = .always ∧
    (guest.declaredCondition known [assignee]).simplify =
      .or (.equals "public" true) (.equals "assignee_id" "alice") ∧
    (guest.declaredCondition known [assignee]).WellNamed ∧
    ids (Store.exact.read issues (guest.declaredCondition known [assignee])) = ids [mine, shown] ∧
    -- One-way declaration on `away` is sound but not exact.
    assignee.Holds away ∧
    (guest.declaredCondition known [assignee]).Holds away ∧
    ¬ guest.AllowsEntity loading facts away ∧
    ids (Store.exact.read (issues ++ [away]) (guest.declaredCondition known [assignee])) =
      ids [mine, shown, away] ∧
    ids (guest.visible loading facts
      (Store.exact.read (issues ++ [away]) (guest.declaredCondition known [assignee]))) =
      ids [mine, shown] ∧
    ¬ guest.CoveredWith known [assignee] ∧
    (guest.declaredSufficient known [assignee]).simplify = .equals "public" true ∧
    -- Exact declaration covers `guest` on `issues`, fails on `away`.
    (∀ entity ∈ issues, assigneeExactly.Holds entity) ∧
    ¬ assigneeExactly.Holds away ∧
    known.coversWith [assignee] [("cmd", "load"), ("%assignee", true)] = false ∧
    known.coversWith [assigneeExactly] [("cmd", "load"), ("%assignee", true)] = true ∧
    guest.CoveredWith known [assigneeExactly] ∧
    -- Wrong declaration loses `mine`; wrong exactness inflates store count but final check recovers.
    ¬ wrong.Holds mine ∧
    ids (guest.visible loading facts
      (Store.exact.read issues (guest.declaredCondition known [wrong]))) = ids [shown] ∧
    (Store.exact.read (issues ++ [away])
      (guest.declaredCondition known [assigneeExactly])).length = 3 ∧
    (guest.visible loading facts (issues ++ [away])).length = 2 ∧
    ids (guest.visible loading facts (Store.exact.read (issues ++ [away])
      (guest.declaredCondition known [assigneeExactly]))) = ids [mine, shown] ∧
    ids (guest.visible loading facts (issues ++ [away])) = ids [mine, shown] ∧
    -- Exclusions ignore declarations: missing derived value still counts as met.
    unblocked.declaredCondition known [blocked] = unblocked.condition known ∧
    unblocked.declaredSufficient known [blocked] = unblocked.sufficient known ∧
    blocked.Holds spare ∧
    ¬ blocked.condition.Holds spare ∧
    ¬ unblocked.AllowsEntity loading facts spare := by decide

/-! ## A request in a context -/

def stored (actor : Actor) : Option StoredPolicy :=
  ([(initechGuests, [([[("cmd", "load"), ("@public", true)],
      [("cmd", "load"), ("%assignee", true)]], [])])] :
    List (Actor × StoredPolicy)).lookup actor
def forAlice : Actor → Policy := Policy.ownedBy stored alice.id
def knownIn : Known := KnownExamples.knownIn loading [("org", "initech")]
def foreign := queryOf [("@id", "i6"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@public", true)]

example :
    dir.conditionIn kinds forAlice alice [("org", "initech")] issue knownIn =
      .equals "org_id" "initech" ∧
    dir.declaredConditionIn kinds forAlice alice [("org", "initech")] issue knownIn [assignee] =
      .and (.equals "org_id" "initech")
        (.or (.equals "public" true) (.equals "assignee_id" "alice")) ∧
    ids (Store.exact.read (issues ++ [foreign])
      (dir.declaredConditionIn kinds forAlice alice [("org", "initech")] issue knownIn
        [assignee])) = ids [mine, shown] := by decide +kernel

example : dir.visibleIn kinds forAlice alice [("org", "initech")] issue loading
      (PinnedExamples.facts alice [("org", "initech")])
      (Store.exact.read (issues ++ [foreign])
        (dir.declaredConditionIn kinds forAlice alice [("org", "initech")] issue knownIn
          [assignee])) =
    dir.visibleIn kinds forAlice alice [("org", "initech")] issue loading
      (PinnedExamples.facts alice [("org", "initech")]) (issues ++ [foreign]) :=
  Directory.visibleIn_read_declaredConditionIn (known := knownIn) Store.keeps_exact
    (fun _ => Policy.definable_ownedBy) (by decide) (by decide)
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar
    (fun entity hmem => by
      simp only [issues, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> exact Known.of_queryOf rfl (by decide))
    (by decide)

/-! ## A helper field -/

def publicK : Helper where
  name := "public_k"
  fields := ["public"]
  token
    | [.boolean true] => some "yes"
    | _ => none

def listed := queryOf [("@id", "i7"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@public", true), ("@public_k", "yes")]
def kept := [mine, theirs, listed, spare]

def table : Index := { partition := ["org_id"], sort := ["id"] }
def byPublic : Index := { partition := ["public_k"] }

def keys : Keys where
  indexes := [table, byPublic]
  required := ["id", "org_id"]
  keyable
    | .boolean _ => false
    | _ => true

def visitor : Policy := Policy.grant [[("cmd", "load"), ("@public", true)]]
def clauses : List Condition := (visitor.condition known).simplify.parts
def check (entity : Query) : Bool := decide (visitor.AllowsEntity loading facts entity)

example : keys.canServe byPublic (publicK.add (.equals "public" true)) = true :=
  Helper.canServe_add (clause := .equals "public" true) (token := "yes") (by decide) (by decide)

example {answer : List Query}
    (hlist : keys.list Store.exact kept (clauses.map (Helper.addAll [publicK])) check =
      some answer) :
    answer = kept.filter check :=
  Helper.list_addAll_eq_some Store.keeps_exact (by decide) (by decide) (by decide) (by decide)
    (by decide) hlist

example :
    publicK.valueOf listed = some "yes" ∧
    publicK.valueOf spare = none ∧
    (∀ entity ∈ kept, publicK.Carries entity) ∧
    clauses = [.equals "public" true] ∧
    keys.plan clauses = none ∧
    publicK.tokenFor (.equals "public" true) = some "yes" ∧
    publicK.add (.equals "public" true) =
      .and (.equals "public" true) (.equals "public_k" "yes") ∧
    (keys.plan (clauses.map (Helper.addAll [publicK]))).isSome = true ∧
    (keys.list Store.exact kept (clauses.map (Helper.addAll [publicK])) check).map ids =
      some (ids [listed]) ∧
    ids (kept.filter check) = ids [listed] ∧
    ¬ publicK.Carries shown ∧
    ids ((kept ++ [shown]).filter check) = ids [listed, shown] ∧
    (keys.list Store.exact (kept ++ [shown]) (clauses.map (Helper.addAll [publicK]))
      check).map ids = some (ids [listed]) := by decide

/-! ### In a context, with the declaration and the helper -/

def parts : List Condition :=
  (dir.declaredConditionIn kinds forAlice alice [("org", "initech")] issue knownIn
    [assignee]).parts.map (Helper.addAll [publicK])

def checkIn (entity : Query) : Bool :=
  decide (dir.AllowsEntityIn kinds forAlice alice [("org", "initech")] issue loading
    (PinnedExamples.facts alice [("org", "initech")]) entity)

theorem of_kept : ∀ entity ∈ kept, knownIn.Of entity := by
  intro entity hmem
  simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> exact Known.of_queryOf rfl (by decide)

example :
    parts =
      [.and (.and (.equals "org_id" "initech") (.equals "public" true))
          (.equals "public_k" "yes"),
        .and (.equals "org_id" "initech") (.equals "assignee_id" "alice")] ∧
    (keys.list Store.exact kept parts checkIn).map ids = some (ids [mine, listed]) := by
  decide +kernel

example {answer : List Query} (hlist : keys.list Store.exact kept parts checkIn = some answer) :
    answer = dir.visibleIn kinds forAlice alice [("org", "initech")] issue loading
      (PinnedExamples.facts alice [("org", "initech")]) kept :=
  Directory.list_declaredConditionIn_eq_some (known := knownIn) (declared := [assignee])
    (helpers := [publicK]) Store.keeps_exact
    (fun _ => Policy.definable_ownedBy) (by decide) (by decide) (by decide)
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide) (by decide) of_kept (by decide) hlist

/-! ### Under "not" -/

def statusK : Helper where
  name := "status_k"
  fields := ["status"]
  token
    | [.text "closed"] => some "end"
    | [.text "done"] => some "end"
    | _ => none

def done := queryOf [("@id", "i8"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@status", "done"), ("@status_k", "end")]
def notClosed : Policy := (Policy.grant [[("cmd", "load")]]).excluding [[("@status", "closed")]]

example :
    statusK.Carries done ∧
    statusK.tokenFor (.equals "status" "closed") = some "end" ∧
    (Condition.equals "status_k" "end").Holds done ∧
    ¬ (Condition.equals "status" "closed").Holds done ∧
    notClosed.AllowsEntity loading facts done ∧
    (notClosed.condition known).Holds done ∧
    ¬ (Condition.not (.equals "status_k" "end")).Holds done ∧
    (notClosed.condition known).simplify = .not (.equals "status" "closed") ∧
    statusK.add (.not (.equals "status" "closed")) = .not (.equals "status" "closed") := by decide

end SenecaAccess.DeclaredExamples
