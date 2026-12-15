import SenecaAccess.Condition
import SenecaAccess.ContextExamples

/-!
# Worked examples: the store and conditions

Four issues, one of them with no status, in the organisations and projects
of `SenecaAccess/ContextExamples.lean`. The examples show what satisfies a
condition, the condition that a store with fewer abilities is sent, what a
store gives, the list that is left after the final check, and what becomes
of a list where a store does not keep the contract. The build checks every
example, so it fails if any of them is false. Most are proofs by `decide`.
Twelve apply a theorem, and two show from one entity that a store does not
keep the contract.
-/

namespace SenecaAccess.ConditionExamples

open Patrun ContextExamples

/-- An open issue of the website, a closed issue of the API, an open issue
of `initech`, and an issue of the website that has no status. -/
def openIssue := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "open")]
def closedIssue := queryOf [("@id", "i2"), ("@org_id", "acme"), ("@project_id", "api"),
  ("@status", "closed")]
def otherIssue := queryOf [("@id", "i3"), ("@org_id", "initech"),
  ("@project_id", "intranet"), ("@status", "open")]
def bareIssue := queryOf [("@id", "i4"), ("@org_id", "acme"), ("@project_id", "website")]

/-- The entities that the application's query matches. -/
def issues := [openIssue, closedIssue, otherIssue, bareIssue]

/-! ## What satisfies a condition -/

/-- A field equals a value, or it does not. -/
example : (Condition.equals "status" "open").Holds openIssue := by decide
example : ¬ (Condition.equals "status" "open").Holds closedIssue := by decide

/-- A value of one type is never equal to a value of another: the number
`7` is not the text `"7"`. -/
def urgent := queryOf [("@id", "i5"), ("@priority", (7 : Value))]

example : (Condition.equals "priority" (7 : Value)).Holds urgent := by decide
example : ¬ (Condition.equals "priority" "7").Holds urgent := by decide

/-- A test on a field that has no value fails, and "not" of that test
passes. -/
example : ¬ (Condition.equals "status" "open").Holds bareIssue := by decide
example : ¬ (Condition.oneOf "status" ["open", "closed"]).Holds bareIssue := by decide
example : ¬ (Condition.present "status").Holds bareIssue := by decide
example : (Condition.not (Condition.equals "status" "open")).Holds bareIssue := by decide

/-- "One of", "and", "or" and "not". -/
example : (Condition.oneOf "status" ["open", "closed"]).Holds closedIssue := by decide
example : ((Condition.equals "org_id" "acme").and (Condition.equals "status" "open")).Holds
    openIssue := by decide
example : ¬ ((Condition.equals "org_id" "acme").and (Condition.equals "status" "open")).Holds
    otherIssue := by decide
example : ((Condition.equals "org_id" "acme").or (Condition.equals "status" "open")).Holds
    otherIssue := by decide
example : (Condition.not (Condition.present "status")).Holds bareIssue := by decide

/-! ## The condition that a store is sent -/

/-- A condition that asks for all three of "one of", "or" and "not": an
issue of `acme` that is open or in triage, or has no status. -/
def wanted : Condition :=
  .and (.equals "org_id" "acme")
    (.or (.oneOf "status" ["open", "triage"]) (.not (.present "status")))

example : wanted.Holds openIssue := by decide
example : ¬ wanted.Holds closedIssue := by decide
example : ¬ wanted.Holds otherIssue := by decide
example : wanted.Holds bareIssue := by decide

/-- A store that can test all three is sent the condition as it is. -/
example : wanted.weaken {} = wanted := Condition.weaken_of_fits (by decide)

/-- A store with no "one of" is sent an "or" of equalities. -/
example : wanted.weaken { oneOf := false } =
    .and (.equals "org_id" "acme")
      (.or (.or (.equals "status" "open") (.or (.equals "status" "triage") .never))
        (.not (.present "status"))) := by decide

/-- A store with no "not" is sent the condition without that part. What is
left of this "or" is satisfied by every entity. -/
example : wanted.weaken { not := false } =
    .and (.equals "org_id" "acme") (.or (.oneOf "status" ["open", "triage"]) .always) := by decide

/-- A store with no "or" is sent what stands beside the "or". -/
example : wanted.weaken { or := false } = .and (.equals "org_id" "acme") .always := by decide

/-- Under "not", a test that the store cannot make is replaced by one that
no entity passes, so that the "not" is weaker and not stronger. -/
example : (Condition.not (.oneOf "status" ["closed"])).weaken { oneOf := false, or := false } =
    .not .never := by decide

/-- Each condition that is sent is one that the store can test. -/
example : (wanted.weaken { or := false }).fits { or := false } = true := by decide
example : wanted.fits { or := false } = false := by decide

/-- The weaker condition is satisfied by more: the closed issue of `acme`
satisfies what a store with no "or" is sent. -/
example : (wanted.weaken { or := false }).Holds closedIssue := by decide

/-- A condition that the store can test is sent as it is, whatever else the
store cannot test: a store with no "or" is sent an "and" of two tests
whole. -/
def openOfAcme : Condition := .and (.equals "org_id" "acme") (.equals "status" "open")

example : openOfAcme.weaken { or := false } = openOfAcme :=
  Condition.weaken_of_fits (by decide)

/-! ## What is sent is not always the strongest -/

/-- "One of" a single value, for a store with neither "one of" nor "or", is
sent as "has a value". The store can test that the status equals `open`,
which is the same condition, and stronger than what it is sent. -/
example : (Condition.oneOf "status" ["open"]).weaken { oneOf := false, or := false } =
    .present "status" := by decide
example : (Condition.equals "status" "open").fits { oneOf := false, or := false } = true := by
  decide

/-- An "or" of two values of one field, for a store with "one of" and no
"or", is sent as a condition that every entity satisfies. The store can
test "one of" the two, which is the same condition. -/
def openOrTriage : Condition := .or (.equals "status" "open") (.equals "status" "triage")

example : openOrTriage.weaken { or := false } = .always := by decide
example : (Condition.oneOf "status" ["open", "triage"]).fits { or := false } = true := by decide

/-! ## Parts, and what every part asks -/

/-- The condition has two parts, one for each side of its "or". -/
example : wanted.parts =
    [.and (.equals "org_id" "acme") (.oneOf "status" ["open", "triage"]),
     .and (.equals "org_id" "acme") (.not (.present "status"))] := by decide

/-- Both parts ask for the organisation, and for nothing else alike. -/
example : wanted.shared = .and (.equals "org_id" "acme") .always := by decide

/-- An "and" of two "or"s has a part for each pair of their sides. -/
example : (Condition.and (.or (.present "a") (.present "b"))
    (.or (.present "c") (.present "d"))).parts =
    [.and (.present "a") (.present "c"), .and (.present "a") (.present "d"),
     .and (.present "b") (.present "c"), .and (.present "b") (.present "d")] := by decide

/-- The "or" of a list of conditions has those conditions as its parts. The
condition that no entity satisfies, which ends the list, has no part. -/
def triageOfAcme : Condition := .and (.equals "org_id" "acme") (.equals "status" "triage")

example : (Condition.any [openOfAcme, triageOfAcme]).parts = [openOfAcme, triageOfAcme] := by
  decide
example : Condition.never.parts = [] := by decide

/-- So what every part of that "or" asks is what the two conditions
share. -/
example : (Condition.any [openOfAcme, triageOfAcme]).shared =
    .and (.equals "org_id" "acme") .always := by decide

/-- What every part asks has no "or" at its top. It may have one further
down, which a store with no "or" cannot test. -/
def neither : Condition := .not openOrTriage

example : neither.shared = .and neither .always := by decide
example : neither.shared.fits { or := false } = false := by decide

/-- Two conditions that differ in the value of one field alone are one
condition, with "one of" for the field. -/
example : (Condition.any ((["open", "triage"] : List Value).map fun value =>
    Condition.and (.equals "org_id" "acme") (.equals "status" value))).Holds openIssue ↔
    (Condition.and (.equals "org_id" "acme") (.oneOf "status" ["open", "triage"])).Holds
      openIssue :=
  Condition.holds_any_and_equals_iff

/-! ## What a store gives -/

/-- The store that makes every test as this specification does gives the
two issues that satisfy the condition. -/
example : ids (Store.exact.read issues wanted) = ids [openIssue, bareIssue] := by decide

/-- A store that makes the same tests and declares no "or". It is sent the
weaker condition, and gives the closed issue as well. -/
def noOr : Store := Store.ofTests { or := false } Tests.exact

example : ids (noOr.read issues wanted) = ids [openIssue, closedIssue, bareIssue] := by decide

/-- Sent the condition in parts, one read for each, that store gives the two
issues. -/
example : ids (noOr.readParts issues wanted) = ids [openIssue, bareIssue] := by decide

/-- Sent what every part of the condition asks, it gives every issue of
`acme`. -/
example : ids (noOr.read issues wanted.shared) = ids [openIssue, closedIssue, bareIssue] := by
  decide

/-- That store keeps the contract, since it makes each test as this
specification does. The condition is of stored fields. -/
theorem keeps_noOr : noOr.Keeps := Store.keeps_ofTests_of_exact Tests.exact_exact

example : wanted.WellNamed := by decide

/-- A condition that names the field of a record which is passed with the
entity is not of stored fields, and the contract asks nothing of a store
for it. -/
example : ¬ (Condition.equals "org.plan" "team").WellNamed := by decide

/-- A store's own tests, where the test of the status passes every
entity. -/
def looseTests : Tests where
  equals entity field value :=
    decide (field = "status") || (Condition.equals field value).holds entity
  oneOf entity field values :=
    decide (field = "status") || (Condition.oneOf field values).holds entity
  present entity field := decide (field = "status") || (Condition.present field).holds entity

/-- None of the three is stricter than the specification's. -/
theorem looseTests_noStricter : looseTests.NoStricter :=
  ⟨fun _ _ _ _ hholds => by simp only [looseTests, show _ = true from hholds, Bool.or_true],
    fun _ _ _ _ hholds => by simp only [looseTests, show _ = true from hholds, Bool.or_true],
    fun _ _ _ hholds => by simp only [looseTests, show _ = true from hholds, Bool.or_true]⟩

/-- A store with those tests that declares no "not" keeps the contract. -/
def loose : Store := Store.ofTests { not := false } looseTests

example : loose.Keeps := Store.keeps_ofTests looseTests_noStricter rfl

/-- It gives every issue of `acme`, the closed one among them. -/
example : ids (loose.read issues wanted) = ids [openIssue, closedIssue, bareIssue] := by decide

/-! ## The list after the final check -/

/-- A policy that loads an issue which is open, or which has no status. -/
def triage : Policy :=
  (Policy.grant [[("cmd", "load")]]).excluding [[("@status", "closed")]]

/-- The plain check of the four issues shows three. -/
example : ids (triage.visible loading facts issues) = ids [openIssue, otherIssue, bareIssue] := by
  decide

/-- "Not closed" is exact for that policy among the four issues, and so it
is sound among them. -/
def notClosed : Condition := .not (.equals "status" "closed")

theorem notClosed_exactOn :
    notClosed.ExactOn (fun entity => triage.AllowsEntity loading facts entity) issues := by
  decide

example : notClosed.SoundOn (fun entity => triage.AllowsEntity loading facts entity) issues :=
  notClosed_exactOn.soundOn

/-- The loose store declares no "not", so it is sent a condition that
every entity satisfies, and gives all four issues. The final check leaves
the three. -/
example : loose.sent notClosed = .always := by decide
example : ids (loose.read issues notClosed) = ids issues := by decide
example : ids (triage.visible loading facts (loose.read issues notClosed)) =
    ids [openIssue, otherIssue, bareIssue] := by decide

/-- The exact store gives the three, and the final check refuses none. -/
example : ids (Store.exact.read issues notClosed) = ids [openIssue, otherIssue, bareIssue] := by
  decide

/-- By the theorem for an exact condition, what that store gives is already
the list. -/
example : Store.exact.read issues notClosed =
    issues.filter fun entity => decide (triage.AllowsEntity loading facts entity) :=
  Store.read_eq_filter_of_exact (by decide) (by decide)

/-- A policy that loads an issue of `acme` unless the issue is closed, and
the check of one issue as the final check of a list makes it. -/
def acmeTriage : Policy :=
  (Policy.grant [[("cmd", "load"), ("@org_id", "acme")]]).excluding [[("@status", "closed")]]

def check (entity : Query) : Bool := decide (acmeTriage.AllowsEntity loading facts entity)

/-- The plain check of the four issues shows two, and the condition
`wanted` is sound for the policy among the four. -/
example : ids (issues.filter check) = ids [openIssue, bareIssue] := by decide
example : wanted.SoundOn (fun entity => check entity = true) issues := by decide

/-- So the store with no "or" may be sent the condition made weaker, in
parts, or as what every part asks. By the theorems, each list is the plain
check's. -/
example : (noOr.read issues wanted).filter check = issues.filter check :=
  Store.filter_read keeps_noOr (by decide) (by decide)
example : (noOr.readParts issues wanted).filter check = issues.filter check :=
  Store.filter_readParts keeps_noOr (by decide) (by decide)
example : (noOr.read issues wanted.shared).filter check = issues.filter check :=
  Store.filter_read_shared keeps_noOr (by decide) (by decide)

/-! ## A store that does not keep the contract -/

/-- The loose tests, in a store that declares "not". It is sent "not
closed" as it is. The open issue satisfies that, and the store does not
give it: its test of the status passes every entity, so "not" of the test
passes none. -/
def looseNot : Store := Store.ofTests {} looseTests

example : looseNot.sent notClosed = notClosed := by decide
example : notClosed.Holds openIssue := by decide
example : looseNot.test notClosed openIssue = false := by decide

/-- So that store does not keep the contract, and the list loses each issue
that the plain check shows. -/
example : ¬ looseNot.Keeps := fun hkeeps =>
  absurd (hkeeps notClosed (by decide) (by decide) openIssue (by decide)) (by decide)

example : ids (triage.visible loading facts (looseNot.read issues notClosed)) = [] := by decide

/-- A store whose test of equality is stricter than the specification's: it
never passes. It declares no "not", and does not keep the contract. A list
that is read from it with a sound condition loses each issue. -/
def strictTests : Tests where
  equals _ _ _ := false
  oneOf entity field values := (Condition.oneOf field values).holds entity
  present entity field := (Condition.present field).holds entity

def strict : Store := Store.ofTests { not := false } strictTests

example : ¬ strict.Keeps := fun hkeeps =>
  absurd (hkeeps (.equals "org_id" "acme") (by decide) (by decide) openIssue (by decide))
    (by decide)

example : (Condition.equals "org_id" "acme").SoundOn (fun entity => check entity = true)
    issues := by decide
example : (strict.read issues (.equals "org_id" "acme")).filter check = [] := by decide

/-! ## A store that holds more than this specification reads -/

/-- A stored item: the entity as this specification reads it, and whether
the item holds a null under `status`. The specification reads a null as no
value. -/
structure Item where
  entity : Query
  nullStatus : Bool := false

/-- Three stored issues. The one with no status holds a null there. -/
def items : List Item := [⟨openIssue, false⟩, ⟨closedIssue, false⟩, ⟨bareIssue, true⟩]

/-- A store's own test that an item has a status, which passes a null. -/
def hasStatus (item : Item) : Bool :=
  item.nullStatus || (Condition.present "status").holds item.entity

/-- A policy that loads an issue which has a status, and the check of one
issue. -/
def withStatus : Policy := Policy.grant [[("cmd", "load"), ("@status", "*")]]

def checkStatus (entity : Query) : Bool :=
  decide (withStatus.AllowsEntity loading facts entity)

/-- The store gives the item with the null as well, and the final check
refuses it. -/
example : ids ((items.filter hasStatus).map Item.entity) =
    ids [openIssue, closedIssue, bareIssue] := by decide
example : ids (((items.filter hasStatus).map Item.entity).filter checkStatus) =
    ids [openIssue, closedIssue] := by decide

/-- By the theorem, the list is the plain check's: the store gives each
item whose entity has a status, and "has a status" is sound for the policy
among the entities of the items. -/
example : ((items.filter hasStatus).map Item.entity).filter checkStatus =
    (items.map Item.entity).filter checkStatus :=
  filter_map_filter_of_gives (condition := .present "status") (by decide) (by decide)

/-! ## An entity that is not well named -/

/-- Two issues as the calling code passes them. The second has a field
whose name is no field name. -/
def goodFields : List (String × Value) := [("id", "i1"), ("org_id", "acme")]
def brokenFields : List (String × Value) :=
  [("id", "i9"), ("org_id", "initech"), ("org.plan", "team")]

/-- A policy that loads the issues of `acme`. The check that is passed
names answers for the first issue, and is an error for the second. -/
def onlyAcme : Policy := Policy.grant [[("cmd", "load"), ("@org_id", "acme")]]

example : onlyAcme.check loading [] [] goodFields [] [] = .ok true := by decide
example : onlyAcme.check loading [] [] brokenFields [] [] = .error (.field "org.plan") := by
  decide

/-- The two as the rule reads them. "The organisation is `acme`" is sound
for the policy among them, and a store that is sent it gives the first
alone. So the second is never checked, and its error is never given: the
plain check of the two is an error, and the list that is read with the
condition is not. -/
def good : Query := queryOf (checkedFacts goodFields [] [])
def broken : Query := queryOf (checkedFacts brokenFields [] [])

example : (Condition.equals "org_id" "acme").SoundOn
    (fun entity => onlyAcme.AllowsEntity loading facts entity) [good, broken] := by decide
example : ids (Store.exact.read [good, broken] (.equals "org_id" "acme")) = ids [good] := by
  decide

/-! ## The condition of a context -/

/-- In the context of `acme`, the condition asks for the organisation. In
the context of the website it asks for the project, and for the
organisation, which the completed context gives. -/
example : kinds.withinCondition (dir.withinContext [("org", "acme")]) issue =
    .and (.equals "org_id" "acme") .always := by decide
example : kinds.withinCondition (dir.withinContext [("project", "website")]) issue =
    .and (.equals "project_id" "website") (.and (.equals "org_id" "acme") .always) := by decide

/-- A kind that the kind of entity does not carry adds no test: a profile
carries the user alone. -/
example : kinds.withinCondition (dir.withinContext [("org", "acme")]) profile = .always := by decide

/-- The configuration is well named, so the condition of a context is of
stored fields. -/
example : (kinds.withinCondition (dir.withinContext [("project", "website")]) issue).WellNamed :=
  Kinds.wellNamed_withinCondition (by decide)

/-- Read with the condition of the context of `acme`, the list that alice
is shown is the list of all four issues, checked. -/
example : dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts
    (Store.exact.read issues (kinds.withinCondition (dir.withinContext [("org", "acme")]) issue)) =
    dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts issues :=
  Directory.visibleIn_read_withinCondition Store.keeps_exact (by decide)

/-- The store gives the three issues of `acme`, and alice is shown all
three. -/
example : ids (Store.exact.read issues
    (kinds.withinCondition (dir.withinContext [("org", "acme")]) issue)) =
    ids [openIssue, closedIssue, bareIssue] := by decide
example : ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts issues) =
    ids [openIssue, closedIssue, bareIssue] := by decide

end SenecaAccess.ConditionExamples
