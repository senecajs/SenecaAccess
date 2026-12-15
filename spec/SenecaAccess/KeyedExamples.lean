import SenecaAccess.Keyed
import SenecaAccess.ContextExamples

/-!
# Worked examples: a store that reads by key

A table of issues that is keyed by the organisation and the `id`, with an
index by the project and an index by the assignee. The examples show which
index can serve a clause, the plan of a list, the list that is refused, the
list that the reads of a plan give, and the same with the application's
query. The build checks every example, so it fails if any of them is false.
Most are proofs by `decide`, and four apply a theorem.
-/

namespace SenecaAccess.KeyedExamples

open Patrun ContextExamples

/-- The key of the table: the organisation, and then the `id`. -/
def table : Index := { partition := ["org_id"], sort := ["id"] }

/-- An index by the project, and then the `id`. -/
def byProject : Index := { partition := ["project_id"], sort := ["id"] }

/-- An index by the assignee, which not every issue has. -/
def byAssignee : Index := { partition := ["assignee"] }

/-- An index by the organisation, and then the day on which an issue is
due, which not every issue has. -/
def byDue : Index := { partition := ["org_id"], sort := ["due"] }

/-- An index by whether an issue is archived. -/
def byArchived : Index := { partition := ["archived"] }

/-- What is declared for an issue. Every issue is required to carry its
`id`, its organisation and its project. A boolean cannot be a key. -/
def keys : Keys where
  indexes := [table, byProject, byAssignee, byDue, byArchived]
  required := ["id", "org_id", "project_id"]
  keyable
    | .boolean _ => false
    | _ => true

/-- Five issues: three of `acme` and two of `initech`. Two are assigned to
alice, one is closed, and none has a day on which it is due. -/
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

/-- The entities of the kind. -/
def issues := [assigned, closed, foreign, spare, stray]

/-- Each carries the three required attributes. -/
example : ∀ entity ∈ issues, keys.Carries entity := by decide

/-! ## What an index holds -/

/-- The table and the index by the project hold every issue. The index by
the assignee holds only the issues that have one, and the index by the day
holds none of these. -/
example : issues.all (keys.holds table) = true := by decide
example : issues.all (keys.holds byProject) = true := by decide
example : ids (issues.filter (keys.holds byAssignee)) = ids [assigned, foreign] := by decide
example : issues.filter (keys.holds byDue) = [] := by decide

/-- An archived issue. A boolean cannot be a key, so the index by that
field does not hold it. -/
def archived := queryOf [("@id", "i6"), ("@org_id", "acme"), ("@project_id", "api"),
  ("@archived", true)]

example : keys.holds byArchived archived = false := by decide

/-! ## Which index can serve a clause -/

/-- The clause that asks for the organisation `acme`, the one that asks for
the issues assigned to alice, and the one that asks for the open issues. -/
def ofAcme : Condition := .equals "org_id" "acme"
def ofAlice : Condition := .equals "assignee" "alice"
def isOpen : Condition := .equals "status" "open"

/-- The table serves the first. The clause fixes its partition key, and
every issue is required to carry its sort key. -/
example : keys.canServe table ofAcme = true := by decide

/-- The index by the day cannot. Its sort key is neither fixed by the
clause nor required, so the index lacks the issues of `acme` that have no
day. -/
example : keys.canServe byDue ofAcme = false := by decide

/-- The index by the assignee serves the second clause. It holds every
issue that the clause can match, since such an issue has an assignee. -/
example : keys.canServe byAssignee ofAlice = true := by decide

/-- No index serves the third: none is keyed by the status. -/
example : keys.indexes.all (fun index => !keys.canServe index isOpen) = true := by decide

/-- A clause that fixes a boolean is not served by the index on that field,
since no entity is in the index under a boolean. -/
example : keys.canServe byArchived (.equals "archived" true) = false := by decide

/-- An index with no partition key serves no clause: a read of it would be
a scan. -/
example : keys.canServe { partition := [] } ofAcme = false := by decide

/-- A clause under an "and" is served by what it fixes: the open issues of
the website are read by the project. -/
def openOfWebsite : Condition := .and (.equals "project_id" "website") isOpen

example : keys.canServe byProject openOfWebsite = true := by decide
example : keys.readOf openOfWebsite =
    some ⟨byProject, [("project_id", "website")], openOfWebsite⟩ := by decide

/-- A clause that fixes the sort key as well is read by both. -/
example : keys.readOf (.and ofAcme (.equals "id" "i2")) =
    some ⟨table, [("org_id", "acme"), ("id", "i2")], .and ofAcme (.equals "id" "i2")⟩ := by decide

/-! ## The plan of a list -/

/-- A plan has one read for each clause, on the first declared index that
can serve it. The whole clause is the filter of its read. -/
example : keys.plan [ofAcme, ofAlice] =
    some [⟨table, [("org_id", "acme")], ofAcme⟩,
      ⟨byAssignee, [("assignee", "alice")], ofAlice⟩] := by decide

/-- **A list is refused** where one clause has no index that can serve it,
and nothing is read. -/
example : keys.plan [ofAcme, isOpen] = none := by decide

/-- A list with no clause has a plan of no reads. -/
example : keys.plan [] = some [] := by decide

/-- The clauses of a plan are the parts of a condition. The "or" of the two
clauses has them as its parts, and so it has their plan. -/
example : (Condition.any [ofAcme, ofAlice]).parts = [ofAcme, ofAlice] := by decide
example : keys.plan (Condition.any [ofAcme, ofAlice]).parts = keys.plan [ofAcme, ofAlice] := by
  decide

/-- The condition that no entity satisfies has no part, so its plan has no
read. -/
example : keys.plan Condition.never.parts = some [] := by decide

/-- A clause that fixes no key has no index that can serve it. One that
every entity satisfies is refused so: its read would be a scan. -/
example : keys.plan [.always] = none := by decide

/-! ## What the reads give -/

/-- The read of the table by `acme` gives its three issues, and the read of
the index by the assignee gives alice's two. -/
example : ids (issues.filter ((keys.readOn table ofAcme).gives keys Store.exact)) =
    ids [assigned, closed, spare] := by decide
example : ids (issues.filter ((keys.readOn byAssignee ofAlice).gives keys Store.exact)) =
    ids [assigned, foreign] := by decide

/-- The reads of the plan give four issues, each once: the issue that both
reads give is not given twice, and the issue that neither gives is not
read. -/
example : ids (Store.exact.readPlan keys issues
    [keys.readOn table ofAcme, keys.readOn byAssignee ofAlice]) =
    ids [assigned, closed, foreign, spare] := by decide

/-! ## The list -/

/-- A policy that loads the issues of `acme` and the issues that are
assigned to alice, unless an issue is closed. -/
def mine : Policy :=
  (Policy.grant [[("cmd", "load"), ("@org_id", "acme")],
    [("cmd", "load"), ("@assignee", "alice")]]).excluding [[("@status", "closed")]]

/-- The check of one issue, as the final check of a list makes it. -/
def check (entity : Query) : Bool := decide (mine.AllowsEntity loading facts entity)

/-- The plain check of the five issues shows three. -/
example : ids (issues.filter check) = ids [assigned, foreign, spare] := by decide

/-- The two clauses are sound together for the policy: each issue that it
loads satisfies one of them. -/
example : (Condition.any [ofAcme, ofAlice]).SoundOn (fun entity => check entity = true)
    issues := by decide

/-- The list reads four issues and shows three. The closed issue is read
and refused by the final check. -/
example : (keys.list Store.exact issues [ofAcme, ofAlice] check).map ids =
    some (ids [assigned, foreign, spare]) := by decide

/-- By the theorem, whatever the list answers is the plain check's list. -/
example {answer : List Query}
    (hlist : keys.list Store.exact issues [ofAcme, ofAlice] check = some answer) :
    answer = issues.filter check :=
  Keys.list_eq_some Store.keeps_exact (by decide) (by decide) (by decide) hlist

/-- The same of the "or" of the two clauses, planned by its parts. -/
example {answer : List Query}
    (hlist : keys.list Store.exact issues (Condition.any [ofAcme, ofAlice]).parts check =
      some answer) :
    answer = issues.filter check :=
  Keys.list_parts_eq_some Store.keeps_exact (by decide) (by decide) (by decide) hlist

/-- The list of the condition that no entity satisfies is empty, and
nothing is read for it. -/
example : (keys.list Store.exact issues Condition.never.parts check).map ids = some [] := by
  decide

/-- The list with a clause that no index serves is refused, whatever the
store holds. -/
example : keys.list Store.exact issues [ofAcme, isOpen] check = none :=
  Keys.list_eq_none_iff.mpr ⟨isOpen, by decide, by decide⟩

/-! ## The application's query -/

/-- The application asks for the open issues. Its query is a test of what
the reads give, and the final check follows it. -/
def asked (entity : Query) : Bool := isOpen.holds entity

/-- The reads of the plan. -/
def reads : List KeyedRead := [keys.readOn table ofAcme, keys.readOn byAssignee ofAlice]

example : keys.plan [ofAcme, ofAlice] = some reads := by decide

/-- Of the four issues that the reads give, three are open, and the policy
loads each. -/
example : ids ((Store.exact.readPlan keys issues reads).filter asked) =
    ids [assigned, foreign, spare] := by decide
example : ids (mine.visible loading facts (issues.filter asked)) =
    ids [assigned, foreign, spare] := by decide

/-- By the theorem for the list of one policy, the open issues that the
reads give, each checked, are the open issues, each checked. -/
example : mine.visible loading facts ((Store.exact.readPlan keys issues reads).filter asked) =
    mine.visible loading facts (issues.filter asked) :=
  Policy.visible_readPlan (clauses := [ofAcme, ofAlice]) Store.keeps_exact (by decide)
    (by decide) (Keys.plan_serves (by decide)) (by decide)

end SenecaAccess.KeyedExamples
