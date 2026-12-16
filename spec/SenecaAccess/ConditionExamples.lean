import SenecaAccess.Condition
import SenecaAccess.ContextExamples

/-!
# Worked examples: the store and conditions

Checks `Condition.Holds`, `weaken`, `parts`/`shared`, `Store.read`/`readParts`,
exact vs sound conditions, broken store contracts, null-passing stores, bad
field names, and `withinCondition`.
-/

namespace SenecaAccess.ConditionExamples

open Patrun ContextExamples

def openIssue := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "open")]
def closedIssue := queryOf [("@id", "i2"), ("@org_id", "acme"), ("@project_id", "api"),
  ("@status", "closed")]
def otherIssue := queryOf [("@id", "i3"), ("@org_id", "initech"),
  ("@project_id", "intranet"), ("@status", "open")]
def bareIssue := queryOf [("@id", "i4"), ("@org_id", "acme"), ("@project_id", "website")]
def issues := [openIssue, closedIssue, otherIssue, bareIssue]
def urgent := queryOf [("@id", "i5"), ("@priority", (7 : Value))]

/-! ## What satisfies a condition -/

example :
    (Condition.equals "status" "open").Holds openIssue ∧
    ¬ (Condition.equals "status" "open").Holds closedIssue ∧
    (Condition.equals "priority" (7 : Value)).Holds urgent ∧
    ¬ (Condition.equals "priority" "7").Holds urgent ∧
    ¬ (Condition.equals "status" "open").Holds bareIssue ∧
    ¬ (Condition.oneOf "status" ["open", "closed"]).Holds bareIssue ∧
    ¬ (Condition.present "status").Holds bareIssue ∧
    (Condition.not (Condition.equals "status" "open")).Holds bareIssue ∧
    (Condition.oneOf "status" ["open", "closed"]).Holds closedIssue ∧
    ((Condition.equals "org_id" "acme").and (Condition.equals "status" "open")).Holds openIssue ∧
    ¬ ((Condition.equals "org_id" "acme").and (Condition.equals "status" "open")).Holds
      otherIssue ∧
    ((Condition.equals "org_id" "acme").or (Condition.equals "status" "open")).Holds otherIssue ∧
    (Condition.not (Condition.present "status")).Holds bareIssue := by decide

/-! ## The condition that a store is sent, parts, and shared -/

def wanted : Condition :=
  .and (.equals "org_id" "acme")
    (.or (.oneOf "status" ["open", "triage"]) (.not (.present "status")))
def openOfAcme : Condition := .and (.equals "org_id" "acme") (.equals "status" "open")
def openOrTriage : Condition := .or (.equals "status" "open") (.equals "status" "triage")
def triageOfAcme : Condition := .and (.equals "org_id" "acme") (.equals "status" "triage")
def neither : Condition := .not openOrTriage

example : wanted.weaken {} = wanted := Condition.weaken_of_fits (by decide)
example : openOfAcme.weaken { or := false } = openOfAcme := Condition.weaken_of_fits (by decide)
example : (Condition.any ((["open", "triage"] : List Value).map fun value =>
    Condition.and (.equals "org_id" "acme") (.equals "status" value))).Holds openIssue ↔
    (Condition.and (.equals "org_id" "acme") (.oneOf "status" ["open", "triage"])).Holds
      openIssue :=
  Condition.holds_any_and_equals_iff

example :
    wanted.Holds openIssue ∧ ¬ wanted.Holds closedIssue ∧
    ¬ wanted.Holds otherIssue ∧ wanted.Holds bareIssue ∧
    wanted.weaken { oneOf := false } =
      .and (.equals "org_id" "acme")
        (.or (.or (.equals "status" "open") (.or (.equals "status" "triage") .never))
          (.not (.present "status"))) ∧
    wanted.weaken { not := false } =
      .and (.equals "org_id" "acme") (.or (.oneOf "status" ["open", "triage"]) .always) ∧
    wanted.weaken { or := false } = .and (.equals "org_id" "acme") .always ∧
    (Condition.not (.oneOf "status" ["closed"])).weaken { oneOf := false, or := false } =
      .not .never ∧
    (wanted.weaken { or := false }).fits { or := false } = true ∧
    wanted.fits { or := false } = false ∧
    (wanted.weaken { or := false }).Holds closedIssue ∧
    (Condition.oneOf "status" ["open"]).weaken { oneOf := false, or := false } =
      .present "status" ∧
    (Condition.equals "status" "open").fits { oneOf := false, or := false } = true ∧
    openOrTriage.weaken { or := false } = .always ∧
    (Condition.oneOf "status" ["open", "triage"]).fits { or := false } = true ∧
    wanted.parts =
      [.and (.equals "org_id" "acme") (.oneOf "status" ["open", "triage"]),
       .and (.equals "org_id" "acme") (.not (.present "status"))] ∧
    wanted.shared = .and (.equals "org_id" "acme") .always ∧
    (Condition.and (.or (.present "a") (.present "b"))
      (.or (.present "c") (.present "d"))).parts =
      [.and (.present "a") (.present "c"), .and (.present "a") (.present "d"),
       .and (.present "b") (.present "c"), .and (.present "b") (.present "d")] ∧
    (Condition.any [openOfAcme, triageOfAcme]).parts = [openOfAcme, triageOfAcme] ∧
    Condition.never.parts = [] ∧
    (Condition.any [openOfAcme, triageOfAcme]).shared = .and (.equals "org_id" "acme") .always ∧
    neither.shared = .and neither .always ∧
    neither.shared.fits { or := false } = false := by decide

/-! ## What a store gives, and the list after the final check -/

def noOr : Store := Store.ofTests { or := false } Tests.exact
theorem keeps_noOr : noOr.Keeps := Store.keeps_ofTests_of_exact Tests.exact_exact

/-- Tests where every `status` test passes. -/
def looseTests : Tests where
  equals entity field value :=
    decide (field = "status") || (Condition.equals field value).holds entity
  oneOf entity field values :=
    decide (field = "status") || (Condition.oneOf field values).holds entity
  present entity field := decide (field = "status") || (Condition.present field).holds entity

theorem looseTests_noStricter : looseTests.NoStricter :=
  ⟨fun _ _ _ _ hholds => by simp only [looseTests, show _ = true from hholds, Bool.or_true],
    fun _ _ _ _ hholds => by simp only [looseTests, show _ = true from hholds, Bool.or_true],
    fun _ _ _ hholds => by simp only [looseTests, show _ = true from hholds, Bool.or_true]⟩

def loose : Store := Store.ofTests { not := false } looseTests
def triage : Policy := (Policy.grant [[("cmd", "load")]]).excluding [[("@status", "closed")]]
def notClosed : Condition := .not (.equals "status" "closed")
theorem notClosed_exactOn :
    notClosed.ExactOn (fun entity => triage.AllowsEntity loading facts entity) issues := by
  decide

def acmeTriage : Policy :=
  (Policy.grant [[("cmd", "load"), ("@org_id", "acme")]]).excluding [[("@status", "closed")]]
def check (entity : Query) : Bool := decide (acmeTriage.AllowsEntity loading facts entity)

example : loose.Keeps := Store.keeps_ofTests looseTests_noStricter rfl
example : notClosed.SoundOn (fun entity => triage.AllowsEntity loading facts entity) issues :=
  notClosed_exactOn.soundOn
example : Store.exact.read issues notClosed =
    issues.filter fun entity => decide (triage.AllowsEntity loading facts entity) :=
  Store.read_eq_filter_of_exact (by decide) (by decide)
example : (noOr.read issues wanted).filter check = issues.filter check :=
  Store.filter_read keeps_noOr (by decide) (by decide)
example : (noOr.readParts issues wanted).filter check = issues.filter check :=
  Store.filter_readParts keeps_noOr (by decide) (by decide)
example : (noOr.read issues wanted.shared).filter check = issues.filter check :=
  Store.filter_read_shared keeps_noOr (by decide) (by decide)

example :
    ids (Store.exact.read issues wanted) = ids [openIssue, bareIssue] ∧
    ids (noOr.read issues wanted) = ids [openIssue, closedIssue, bareIssue] ∧
    ids (noOr.readParts issues wanted) = ids [openIssue, bareIssue] ∧
    ids (noOr.read issues wanted.shared) = ids [openIssue, closedIssue, bareIssue] ∧
    wanted.WellNamed ∧
    ¬ (Condition.equals "org.plan" "team").WellNamed ∧
    ids (loose.read issues wanted) = ids [openIssue, closedIssue, bareIssue] ∧
    ids (triage.visible loading facts issues) = ids [openIssue, otherIssue, bareIssue] ∧
    loose.sent notClosed = .always ∧
    ids (loose.read issues notClosed) = ids issues ∧
    ids (triage.visible loading facts (loose.read issues notClosed)) =
      ids [openIssue, otherIssue, bareIssue] ∧
    ids (Store.exact.read issues notClosed) = ids [openIssue, otherIssue, bareIssue] ∧
    ids (issues.filter check) = ids [openIssue, bareIssue] ∧
    wanted.SoundOn (fun entity => check entity = true) issues := by decide

/-! ## A store that does not keep the contract -/

def looseNot : Store := Store.ofTests {} looseTests

def strictTests : Tests where
  equals _ _ _ := false
  oneOf entity field values := (Condition.oneOf field values).holds entity
  present entity field := (Condition.present field).holds entity

def strict : Store := Store.ofTests { not := false } strictTests

example : ¬ looseNot.Keeps := fun hkeeps =>
  absurd (hkeeps notClosed (by decide) (by decide) openIssue (by decide)) (by decide)
example : ¬ strict.Keeps := fun hkeeps =>
  absurd (hkeeps (.equals "org_id" "acme") (by decide) (by decide) openIssue (by decide))
    (by decide)

example :
    looseNot.sent notClosed = notClosed ∧
    notClosed.Holds openIssue ∧
    looseNot.test notClosed openIssue = false ∧
    ids (triage.visible loading facts (looseNot.read issues notClosed)) = [] ∧
    (Condition.equals "org_id" "acme").SoundOn (fun entity => check entity = true) issues ∧
    (strict.read issues (.equals "org_id" "acme")).filter check = [] := by decide

/-! ## A store that holds more than this specification reads -/

/-- A stored item with an extra flag for a null `status` (read as absent by the spec). -/
structure Item where
  entity : Query
  nullStatus : Bool := false

def items : List Item := [⟨openIssue, false⟩, ⟨closedIssue, false⟩, ⟨bareIssue, true⟩]
def hasStatus (item : Item) : Bool :=
  item.nullStatus || (Condition.present "status").holds item.entity
def withStatus : Policy := Policy.grant [[("cmd", "load"), ("@status", "*")]]
def checkStatus (entity : Query) : Bool := decide (withStatus.AllowsEntity loading facts entity)

example :
    ids ((items.filter hasStatus).map Item.entity) = ids [openIssue, closedIssue, bareIssue] ∧
    ids (((items.filter hasStatus).map Item.entity).filter checkStatus) =
      ids [openIssue, closedIssue] := by decide

example : ((items.filter hasStatus).map Item.entity).filter checkStatus =
    (items.map Item.entity).filter checkStatus :=
  filter_map_filter_of_gives (condition := .present "status") (by decide) (by decide)

/-! ## An entity that is not well named, and the condition of a context -/

def goodFields : List (String × Value) := [("id", "i1"), ("org_id", "acme")]
def brokenFields : List (String × Value) :=
  [("id", "i9"), ("org_id", "initech"), ("org.plan", "team")]
def onlyAcme : Policy := Policy.grant [[("cmd", "load"), ("@org_id", "acme")]]
def good : Query := queryOf (checkedFacts goodFields [] [])
def broken : Query := queryOf (checkedFacts brokenFields [] [])

example : (kinds.withinCondition (dir.withinContext [("project", "website")]) issue).WellNamed :=
  Kinds.wellNamed_withinCondition (by decide)

example : dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts
    (Store.exact.read issues (kinds.withinCondition (dir.withinContext [("org", "acme")]) issue)) =
    dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts issues :=
  Directory.visibleIn_read_withinCondition Store.keeps_exact (by decide)

example :
    onlyAcme.check loading [] [] goodFields [] [] = .ok true ∧
    onlyAcme.check loading [] [] brokenFields [] [] = .error (.field "org.plan") ∧
    (Condition.equals "org_id" "acme").SoundOn
      (fun entity => onlyAcme.AllowsEntity loading facts entity) [good, broken] ∧
    ids (Store.exact.read [good, broken] (.equals "org_id" "acme")) = ids [good] ∧
    kinds.withinCondition (dir.withinContext [("org", "acme")]) issue =
      .and (.equals "org_id" "acme") .always ∧
    kinds.withinCondition (dir.withinContext [("project", "website")]) issue =
      .and (.equals "project_id" "website") (.and (.equals "org_id" "acme") .always) ∧
    kinds.withinCondition (dir.withinContext [("org", "acme")]) profile = .always ∧
    ids (Store.exact.read issues
      (kinds.withinCondition (dir.withinContext [("org", "acme")]) issue)) =
      ids [openIssue, closedIssue, bareIssue] ∧
    ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts issues) =
      ids [openIssue, closedIssue, bareIssue] := by decide

end SenecaAccess.ConditionExamples
