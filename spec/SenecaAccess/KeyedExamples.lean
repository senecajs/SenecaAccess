import SenecaAccess.Keyed
import SenecaAccess.ContextExamples

/-!
# Worked examples: a store that reads by key

A table of issues keyed by `(org_id, id)` with secondary indexes, checking
`holds`, `canServe`, `plan`, `readPlan`, `Keys.list`, and application queries.
-/

namespace SenecaAccess.KeyedExamples

open Patrun ContextExamples

def table : Index := { partition := ["org_id"], sort := ["id"] }
def byProject : Index := { partition := ["project_id"], sort := ["id"] }
def byAssignee : Index := { partition := ["assignee"] }
def byDue : Index := { partition := ["org_id"], sort := ["due"] }
def byArchived : Index := { partition := ["archived"] }

/-- Declared indexes and required attributes for issues; booleans are not keyable. -/
def keys : Keys where
  indexes := [table, byProject, byAssignee, byDue, byArchived]
  required := ["id", "org_id", "project_id"]
  keyable
    | .boolean _ => false
    | _ => true

def assigned := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "open"), ("@assignee", "alice")]
def closed := queryOf [("@id", "i2"), ("@org_id", "acme"), ("@project_id", "api"),
  ("@status", "closed")]
def foreign := queryOf [("@id", "i3"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@status", "open"), ("@assignee", "alice")]
def spare := queryOf [("@id", "i4"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "open")]
def stray := queryOf [("@id", "i5"), ("@org_id", "initech"), ("@project_id", "intranet"),
  ("@status", "open")]
def issues := [assigned, closed, foreign, spare, stray]
def archived := queryOf [("@id", "i6"), ("@org_id", "acme"), ("@project_id", "api"),
  ("@archived", true)]

def ofAcme : Condition := .equals "org_id" "acme"
def ofAlice : Condition := .equals "assignee" "alice"
def isOpen : Condition := .equals "status" "open"
def openOfWebsite : Condition := .and (.equals "project_id" "website") isOpen

/-! ## Indexes, clauses, plans, and reads -/

example :
    (∀ entity ∈ issues, keys.Carries entity) ∧
    issues.all (keys.holds table) = true ∧
    issues.all (keys.holds byProject) = true ∧
    ids (issues.filter (keys.holds byAssignee)) = ids [assigned, foreign] ∧
    issues.filter (keys.holds byDue) = [] ∧
    keys.holds byArchived archived = false ∧
    keys.canServe table ofAcme = true ∧
    keys.canServe byDue ofAcme = false ∧
    keys.canServe byAssignee ofAlice = true ∧
    keys.indexes.all (fun index => !keys.canServe index isOpen) = true ∧
    keys.canServe byArchived (.equals "archived" true) = false ∧
    keys.canServe { partition := [] } ofAcme = false ∧
    keys.canServe byProject openOfWebsite = true ∧
    keys.readOf openOfWebsite =
      some ⟨byProject, [("project_id", "website")], openOfWebsite⟩ ∧
    keys.readOf (.and ofAcme (.equals "id" "i2")) =
      some ⟨table, [("org_id", "acme"), ("id", "i2")], .and ofAcme (.equals "id" "i2")⟩ ∧
    keys.plan [ofAcme, ofAlice] =
      some [⟨table, [("org_id", "acme")], ofAcme⟩,
        ⟨byAssignee, [("assignee", "alice")], ofAlice⟩] ∧
    keys.plan [ofAcme, isOpen] = none ∧
    keys.plan [] = some [] ∧
    (Condition.any [ofAcme, ofAlice]).parts = [ofAcme, ofAlice] ∧
    keys.plan (Condition.any [ofAcme, ofAlice]).parts = keys.plan [ofAcme, ofAlice] ∧
    keys.plan Condition.never.parts = some [] ∧
    keys.plan [.always] = none ∧
    ids (issues.filter ((keys.readOn table ofAcme).gives keys Store.exact)) =
      ids [assigned, closed, spare] ∧
    ids (issues.filter ((keys.readOn byAssignee ofAlice).gives keys Store.exact)) =
      ids [assigned, foreign] ∧
    ids (Store.exact.readPlan keys issues
      [keys.readOn table ofAcme, keys.readOn byAssignee ofAlice]) =
      ids [assigned, closed, foreign, spare] := by decide

/-! ## Lists and application queries -/

def mine : Policy :=
  (Policy.grant [[("cmd", "load"), ("@org_id", "acme")],
    [("cmd", "load"), ("@assignee", "alice")]]).excluding [[("@status", "closed")]]
def check (entity : Query) : Bool := decide (mine.AllowsEntity loading facts entity)
def asked (entity : Query) : Bool := isOpen.holds entity
def reads : List KeyedRead := [keys.readOn table ofAcme, keys.readOn byAssignee ofAlice]

example :
    ids (issues.filter check) = ids [assigned, foreign, spare] ∧
    (Condition.any [ofAcme, ofAlice]).SoundOn (fun entity => check entity = true) issues ∧
    (keys.list Store.exact issues [ofAcme, ofAlice] check).map ids =
      some (ids [assigned, foreign, spare]) ∧
    (keys.list Store.exact issues Condition.never.parts check).map ids = some [] ∧
    keys.plan [ofAcme, ofAlice] = some reads ∧
    ids ((Store.exact.readPlan keys issues reads).filter asked) =
      ids [assigned, foreign, spare] ∧
    ids (mine.visible loading facts (issues.filter asked)) =
      ids [assigned, foreign, spare] := by decide

example {answer : List Query}
    (hlist : keys.list Store.exact issues [ofAcme, ofAlice] check = some answer) :
    answer = issues.filter check :=
  Keys.list_eq_some Store.keeps_exact (by decide) (by decide) (by decide) hlist

example {answer : List Query}
    (hlist : keys.list Store.exact issues (Condition.any [ofAcme, ofAlice]).parts check =
      some answer) :
    answer = issues.filter check :=
  Keys.list_parts_eq_some Store.keeps_exact (by decide) (by decide) (by decide) hlist

example : keys.list Store.exact issues [ofAcme, isOpen] check = none :=
  Keys.list_eq_none_iff.mpr ⟨isOpen, by decide, by decide⟩

example : mine.visible loading facts ((Store.exact.readPlan keys issues reads).filter asked) =
    mine.visible loading facts (issues.filter asked) :=
  Policy.visible_readPlan (clauses := [ofAcme, ofAlice]) Store.keeps_exact (by decide)
    (by decide) (Keys.plan_serves (by decide)) (by decide)

end SenecaAccess.KeyedExamples
