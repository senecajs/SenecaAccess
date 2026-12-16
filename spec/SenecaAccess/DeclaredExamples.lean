import SenecaAccess.Declared
import SenecaAccess.KnownExamples

/-!
# Worked examples: declared conditions and helper fields

Issues of `initech`, with the organisations and users of
`SenecaAccess/ContextExamples.lean`. The examples show a declaration for a
derived value and the entities that it holds of, the condition of a pattern
and of a policy with the declaration, the list that is read with it, a
declaration that holds one way and is not exact, the same said "exactly
when", a declaration that is wrong, an exclusion on a derived value, and a
request in a context. They then show a helper field, the clause that gains
its pair, a list that is refused without the helper and answered with it, an
entity that does not carry the helper, and a helper under "not". The build
checks every example, so it fails if any of them is false. Most are proofs
by `decide` or by `decide +kernel`, and the others apply a theorem.
-/

namespace SenecaAccess.DeclaredExamples

open Patrun ContextExamples

/-! ## A declared condition -/

/-- Four issues of `initech`. The application works out `%assignee` for the
issue that is assigned to the acting user, alice. One issue is assigned to
bob, one is public, and one is neither. -/
def mine := queryOf [("@id", "i1"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@assignee_id", "alice"), ("%assignee", true)]
def theirs := queryOf [("@id", "i2"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@assignee_id", "bob")]
def shown := queryOf [("@id", "i3"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@public", true)]
def spare := queryOf [("@id", "i4"), ("@org_id", "initech"), ("@project_id", "intranet")]

/-- The entities that the application's query matches. -/
def issues := [mine, theirs, shown, spare]

/-- What is known of a load, where the request has no facts and no record
is passed once. -/
def known : Known := { message := loading, actor := facts, records := queryOf [], passed := [] }

/-- Each of the four issues is an entity of that request. -/
theorem of_issues : ∀ entity ∈ issues, known.Of entity := by
  intro entity hmem
  simp only [issues, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> exact Known.of_queryOf rfl (by decide)

/-- The policy of a guest: the load of a public issue, and of an issue that
is assigned to the acting user. -/
def guest : Policy :=
  Policy.grant [[("cmd", "load"), ("@public", true)], [("cmd", "load"), ("%assignee", true)]]

/-- The plain check shows two of the four issues. -/
example : ids (guest.visible loading facts issues) = ids [mine, shown] := by decide

/-- With no declaration the pair on the derived value gives no test. Every
entity satisfies the policy's condition, and it narrows nothing. -/
example : (guest.condition known).simplify = .always := by decide

/-- The application declares, for this request, that `%assignee` is `true`
only where `assignee_id` is alice. -/
def assignee : Declaration :=
  { name := "assignee", value := true, condition := .equals "assignee_id" "alice" }

example : assignee.pair = (("%assignee", true) : Key × Value) := by decide

/-- The declaration holds of each of the four issues. -/
example : ∀ entity ∈ issues, assignee.Holds entity := by decide

/-- The second pattern now gives the declared condition as a test. A
pattern that asks another value of the derived value gains none: a
declaration is for its own pair. -/
example : known.grantedWith [assignee] false [("cmd", "load"), ("%assignee", true)] =
    .and (.equals "assignee_id" "alice") .always := by decide
example : known.grantedWith [assignee] false [("cmd", "load"), ("%assignee", false)] =
    .always := by decide

/-- The policy's condition with the declaration asks for a public issue, or
for one whose assignee is alice. -/
example : (guest.declaredCondition known [assignee]).simplify =
    .or (.equals "public" true) (.equals "assignee_id" "alice") := by decide

/-- It is of stored fields, and it asks at least what the policy's
condition asks. -/
example : (guest.declaredCondition known [assignee]).WellNamed := by decide
example : (guest.condition known).Weaker (guest.declaredCondition known [assignee]) :=
  Policy.weaker_condition_declaredCondition

/-- The exact store gives two issues for it, and the list is the plain
check's list. -/
example : ids (Store.exact.read issues (guest.declaredCondition known [assignee])) =
    ids [mine, shown] := by decide
example : guest.visible loading facts
      (Store.exact.read issues (guest.declaredCondition known [assignee])) =
    guest.visible loading facts issues :=
  Policy.visible_read_declaredCondition (known := known) Store.keeps_exact (by decide)
    (by decide) of_issues (by decide)

/-! ### One way only -/

/-- An issue that is assigned to alice, for which the application works out
no `%assignee`: alice is on leave, say. The declaration holds of it, since
it says nothing of an issue whose derived value is not `true`. -/
def away := queryOf [("@id", "i5"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@assignee_id", "alice")]

example : assignee.Holds away := by decide

/-- The issue satisfies the condition, and the policy refuses it. So the
condition is sound and not exact: the store gives the issue, and the final
check removes it. -/
example : (guest.declaredCondition known [assignee]).Holds away := by decide
example : ¬ guest.AllowsEntity loading facts away := by decide
example : ids (Store.exact.read (issues ++ [away]) (guest.declaredCondition known [assignee])) =
    ids [mine, shown, away] := by decide
example : ids (guest.visible loading facts
    (Store.exact.read (issues ++ [away]) (guest.declaredCondition known [assignee]))) =
    ids [mine, shown] := by decide

/-- The policy is not covered with the declaration, and its sure condition
with the declaration asks for a public issue. -/
example : ¬ guest.CoveredWith known [assignee] := by decide
example : (guest.declaredSufficient known [assignee]).simplify = .equals "public" true := by
  decide

/-! ### Exactly when -/

/-- The same declaration, said "exactly when". -/
def assigneeExactly : Declaration := { assignee with exactly := true }

/-- It holds of the four issues. It does not hold of the issue of the
assignee who is away, so the application could not say it of that issue. -/
example : ∀ entity ∈ issues, assigneeExactly.Holds entity := by decide
example : ¬ assigneeExactly.Holds away := by decide

/-- With it the pattern on the derived value is covered, and so is the
policy. The two forms of its condition are then one. -/
example : known.coversWith [assignee] [("cmd", "load"), ("%assignee", true)] = false := by
  decide
example : known.coversWith [assigneeExactly] [("cmd", "load"), ("%assignee", true)] = true := by
  decide
example : guest.CoveredWith known [assigneeExactly] := by decide
example : guest.declaredSufficient known [assigneeExactly] =
    guest.declaredCondition known [assigneeExactly] :=
  Policy.declaredSufficient_eq_declaredCondition (by decide)

/-- So what the exact store gives for the condition is already the list,
and a count that the store takes is the count of the list. -/
theorem read_exactly : Store.exact.read issues (guest.declaredCondition known [assigneeExactly]) =
    guest.visible loading facts issues :=
  Policy.read_declaredCondition_eq_visible (known := known) (by decide) (by decide)
    (by decide) of_issues (by decide)

example : (Store.exact.read issues (guest.declaredCondition known [assigneeExactly])).length =
    (guest.visible loading facts issues).length := by rw [read_exactly]

/-! ### A wrong declaration -/

/-- A declaration that is wrong: it says that `%assignee` is `true` only
where `assignee_id` is bob. It does not hold of alice's issue. -/
def wrong : Declaration :=
  { name := "assignee", value := true, condition := .equals "assignee_id" "bob" }

example : ¬ wrong.Holds mine := by decide

/-- The list that is read with it has lost alice's issue. It has gained
none: the final check is made on every entity that is read. -/
example : ids (guest.visible loading facts
    (Store.exact.read issues (guest.declaredCondition known [wrong]))) = ids [shown] := by decide
example : (guest.visible loading facts
      (Store.exact.read issues (guest.declaredCondition known [wrong]))).Sublist
    (guest.visible loading facts issues) :=
  Policy.visible_read_sublist _ _ _ _ _ _

/-- "Exactly when", said of the issue of the assignee who is away, is wrong
as well. The policy is covered with it, and the store then gives one issue
more than the list has: a count that is taken in the store rests on the
declaration alone. The list loses nothing: the final check removes the
issue. -/
example : (Store.exact.read (issues ++ [away])
    (guest.declaredCondition known [assigneeExactly])).length = 3 := by decide
example : (guest.visible loading facts (issues ++ [away])).length = 2 := by decide
example : ids (guest.visible loading facts (Store.exact.read (issues ++ [away])
    (guest.declaredCondition known [assigneeExactly]))) = ids [mine, shown] := by decide
example : ids (guest.visible loading facts (issues ++ [away])) = ids [mine, shown] := by decide

/-! ### An exclusion -/

/-- A policy that loads every issue unless it is blocked, where the
application works out `%blocked`, and a declaration that says "exactly
when" for it. -/
def unblocked : Policy := (Policy.grant [[("cmd", "load")]]).excluding [[("%blocked", true)]]

def blocked : Declaration :=
  { name := "blocked", value := true, condition := .equals "blocked" true, exactly := true }

/-- The excluded pattern gives what it gives with no declaration. -/
example : unblocked.declaredCondition known [blocked] = unblocked.condition known := by decide
example : unblocked.declaredSufficient known [blocked] = unblocked.sufficient known := by decide

/-- The fourth issue is not blocked, and the application works out no
`%blocked` for it. The declaration holds of it, and it does not satisfy the
declared condition. The exclusion takes it out all the same: a derived
value that is missing is left out of what is asked, and its pair then
counts as met. So "not the declared condition" would not be exact here. -/
example : blocked.Holds spare := by decide
example : ¬ blocked.condition.Holds spare := by decide
example : ¬ unblocked.AllowsEntity loading facts spare := by decide

/-! ## A request in a context -/

/-- The stored policy of the guests of `initech`: the guest's policy above.
No other actor has one here. -/
def stored (actor : Actor) : Option StoredPolicy :=
  ([(initechGuests, [([[("cmd", "load"), ("@public", true)],
      [("cmd", "load"), ("%assignee", true)]], [])])] :
    List (Actor × StoredPolicy)).lookup actor

/-- The policy that each actor owns, as built for alice. -/
def forAlice : Actor → Policy := Policy.ownedBy stored alice.id

/-- What is known of a load by alice in the context of `initech`. -/
def knownIn : Known := KnownExamples.knownIn loading [("org", "initech")]

/-- With no declaration the request is sent the context's condition alone.
With the declaration it is sent the organisation, and a public issue or one
whose assignee is alice. -/
example : dir.conditionIn kinds forAlice alice [("org", "initech")] issue knownIn =
    .equals "org_id" "initech" := by decide +kernel
example : dir.declaredConditionIn kinds forAlice alice [("org", "initech")] issue knownIn
      [assignee] =
    .and (.equals "org_id" "initech")
      (.or (.equals "public" true) (.equals "assignee_id" "alice")) := by decide +kernel

/-- The four issues, and an issue of `acme` that is public. -/
def foreign := queryOf [("@id", "i6"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@public", true)]

/-- The condition changes no list in the context. -/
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

example : ids (Store.exact.read (issues ++ [foreign])
    (dir.declaredConditionIn kinds forAlice alice [("org", "initech")] issue knownIn
      [assignee])) = ids [mine, shown] := by decide +kernel

/-! ## A helper field -/

/-- A helper for the public issues. It holds the text `yes` where `public`
is `true`, and no value is worked out for any other issue. -/
def publicK : Helper where
  name := "public_k"
  fields := ["public"]
  token
    | [.boolean true] => some "yes"
    | _ => none

/-- A public issue that carries the helper, and the issues that are stored:
it, and the three that are not public. -/
def listed := queryOf [("@id", "i7"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@public", true), ("@public_k", "yes")]

def kept := [mine, theirs, listed, spare]

example : publicK.valueOf listed = some "yes" := by decide
example : publicK.valueOf spare = none := by decide
example : ∀ entity ∈ kept, publicK.Carries entity := by decide

/-- The key of the table, and an index of the helper's own. Every issue is
required to carry its `id` and its organisation. A boolean cannot be a
key. -/
def table : Index := { partition := ["org_id"], sort := ["id"] }
def byPublic : Index := { partition := ["public_k"] }

def keys : Keys where
  indexes := [table, byPublic]
  required := ["id", "org_id"]
  keyable
    | .boolean _ => false
    | _ => true

/-- A visitor loads a public issue. The one clause of the policy's
condition fixes `public`, which no key can hold. No index can serve it, and
the list is refused. -/
def visitor : Policy := Policy.grant [[("cmd", "load"), ("@public", true)]]

def clauses : List Condition := (visitor.condition known).simplify.parts

example : clauses = [.equals "public" true] := by decide
example : keys.plan clauses = none := by decide

/-- The clause asks for the value `yes` of the helper, and gains the pair.
The index of the helper's own can then serve it. -/
example : publicK.tokenFor (.equals "public" true) = some "yes" := by decide
example : publicK.add (.equals "public" true) =
    .and (.equals "public" true) (.equals "public_k" "yes") := by decide
example : keys.canServe byPublic (publicK.add (.equals "public" true)) = true :=
  Helper.canServe_add (clause := .equals "public" true) (token := "yes") (by decide) (by decide)
example : (keys.plan (clauses.map (Helper.addAll [publicK]))).isSome = true := by decide

/-- The check of one issue, as the final check of a list makes it. -/
def check (entity : Query) : Bool := decide (visitor.AllowsEntity loading facts entity)

/-- The list is answered from the index of the helper, and it is the plain
check's list. -/
example : (keys.list Store.exact kept (clauses.map (Helper.addAll [publicK])) check).map ids =
    some (ids [listed]) := by decide
example : ids (kept.filter check) = ids [listed] := by decide

/-- By the theorem, whatever the list answers is the plain check's list. -/
example {answer : List Query}
    (hlist : keys.list Store.exact kept (clauses.map (Helper.addAll [publicK])) check =
      some answer) :
    answer = kept.filter check :=
  Helper.list_addAll_eq_some Store.keeps_exact (by decide) (by decide) (by decide) (by decide)
    (by decide) hlist

/-- **An issue that does not carry the helper.** The public issue of the
first examples was saved before the helper was declared. The plain check
shows it, and the list by the helper's index does not. -/
example : ¬ publicK.Carries shown := by decide
example : ids ((kept ++ [shown]).filter check) = ids [listed, shown] := by decide
example : (keys.list Store.exact (kept ++ [shown]) (clauses.map (Helper.addAll [publicK]))
    check).map ids = some (ids [listed]) := by decide

/-! ### In a context, with the declaration and the helper -/

/-- The parts of the condition of alice's load in the context of `initech`,
with the declaration, each with the pair of the helper. The part for a
public issue gains the pair. -/
def parts : List Condition :=
  (dir.declaredConditionIn kinds forAlice alice [("org", "initech")] issue knownIn
    [assignee]).parts.map (Helper.addAll [publicK])

example : parts =
    [.and (.and (.equals "org_id" "initech") (.equals "public" true))
        (.equals "public_k" "yes"),
      .and (.equals "org_id" "initech") (.equals "assignee_id" "alice")] := by decide +kernel

/-- The check of one issue in that context, as the final check of a list
makes it. -/
def checkIn (entity : Query) : Bool :=
  decide (dir.AllowsEntityIn kinds forAlice alice [("org", "initech")] issue loading
    (PinnedExamples.facts alice [("org", "initech")]) entity)

/-- The table's key serves both parts, and the list is alice's issue and
the public issue. -/
example : (keys.list Store.exact kept parts checkIn).map ids = some (ids [mine, listed]) := by
  decide +kernel

/-- Each stored issue is an entity of the request. -/
theorem of_kept : ∀ entity ∈ kept, knownIn.Of entity := by
  intro entity hmem
  simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> exact Known.of_queryOf rfl (by decide)

/-- By the theorem, whatever the list answers is the list in the context. -/
example {answer : List Query} (hlist : keys.list Store.exact kept parts checkIn = some answer) :
    answer = dir.visibleIn kinds forAlice alice [("org", "initech")] issue loading
      (PinnedExamples.facts alice [("org", "initech")]) kept :=
  Directory.list_declaredConditionIn_eq_some (known := knownIn) (declared := [assignee])
    (helpers := [publicK]) Store.keeps_exact
    (fun _ => Policy.definable_ownedBy) (by decide) (by decide) (by decide)
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide) (by decide) of_kept (by decide) hlist

/-! ### Under "not" -/

/-- A helper that is worked out from the status, with one value for two
statuses: `closed` and `done` both give `end`. -/
def statusK : Helper where
  name := "status_k"
  fields := ["status"]
  token
    | [.text "closed"] => some "end"
    | [.text "done"] => some "end"
    | _ => none

/-- An issue that is done, and carries the helper. -/
def done := queryOf [("@id", "i8"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@status", "done"), ("@status_k", "end")]

example : statusK.Carries done := by decide

/-- A clause that asks for a closed issue asks for the value `end` of the
helper. The issue that is done has that value too. In the place of the
test of the status, the test of the helper would let it through, and the
final check would remove it. -/
example : statusK.tokenFor (.equals "status" "closed") = some "end" := by decide
example : (Condition.equals "status_k" "end").Holds done := by decide
example : ¬ (Condition.equals "status" "closed").Holds done := by decide

/-- A policy that loads an issue unless it is closed. It allows the issue
that is done. Under "not", the test of the helper in the place of the test
of the status would take that issue out, and no final check brings an
entity back. -/
def notClosed : Policy := (Policy.grant [[("cmd", "load")]]).excluding [[("@status", "closed")]]

example : notClosed.AllowsEntity loading facts done := by decide
example : (notClosed.condition known).Holds done := by decide
example : ¬ (Condition.not (.equals "status_k" "end")).Holds done := by decide

/-- The pair of a helper is taken from what a clause fixes, and a test
under "not" fixes nothing. So the clause of this policy gains no pair. -/
example : (notClosed.condition known).simplify = .not (.equals "status" "closed") := by decide
example : statusK.add (.not (.equals "status" "closed")) = .not (.equals "status" "closed") := by
  decide

end SenecaAccess.DeclaredExamples
