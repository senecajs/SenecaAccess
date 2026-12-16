import SenecaAccess.Limited
import SenecaAccess.Saves

/-!
# Worked examples: an issue tracker

The issue tracker of the working paper
`sketch/access-resolution/queries.md`, as that paper sets it up under the
scope rule, and its eleven requests. A user is a member of one organisation
and of a team of one of its projects, and a guest of a second organisation.
For each request the examples give what the plain check answers. For each
list they give the condition of the request, what a store gives for it, and
whether that is already the list.

The examples show a list whose condition is the context's alone; one that
needs the policy's condition, which is exact for a reach whose pinned policy
is not covered, with a store without "not", and with the guard list and the
bounds where no limit is configured; a limit, the next page and a count,
which a store takes where what it gives is the list; a load by id that being
within the context refuses, and a load whose condition is `never`; two lists
with a declared condition, which is sound and not exact, each read in parts
as well by a store without "or"; a list that a derived value with no
declaration widens to the context; an update, and moves that are refused; a
remove of every match, with the record of the project passed once for the
whole request; and a message that names no entity. The build checks each of
them, so it fails if any is false. Most are proved by `decide`. The others
apply a theorem, hold by the definitions, or are proved in full.
-/

namespace SenecaAccess.TrackerExamples

open Patrun

/-! ## The set-up -/

/-- The kinds of actor. An organisation, a project and a user are carried
kinds, with the ownership fields `org_id`, `project_id` and `user_id`, and
a project lies in an organisation. A team is a plain kind: no entity
carries it. -/
def kinds : Kinds :=
  [{ name := "org", sort := .carried "org_id" },
   { name := "project", sort := .carried "project_id", requires := ["org"] },
   { name := "user", sort := .carried "user_id" },
   { name := "team", sort := .plain }]

/-- An issue and a comment each carry their organisation and their project.
The reporter of an issue is a plain field. -/
def issue : EntityKind := { carries := ["org", "project"] }
def comment : EntityKind := { carries := ["org", "project"] }

/-- The user, the team `t0`, the guests `g1` of the organisation `o1`, the
two organisations, the three projects of `o0`, and a project of `o1`, which
the paper does not name. -/
def u0 : Actor := ⟨"user", "u0"⟩
def t0 : Actor := ⟨"team", "t0"⟩
def g1 : Actor := ⟨"team", "g1"⟩
def o0 : Actor := ⟨"org", "o0"⟩
def o1 : Actor := ⟨"org", "o1"⟩
def p0 : Actor := ⟨"project", "p0"⟩
def p1 : Actor := ⟨"project", "p1"⟩
def p2 : Actor := ⟨"project", "p2"⟩
def q0 : Actor := ⟨"project", "q0"⟩

/-- The records. The projects `p0`, `p1` and `p2` lie in `o0`, and `q0` in
`o1`. The team `t0` is held in the project `p0`, and the guests `g1` in the
organisation `o1`. -/
def records (actor : Actor) : Option (List (String × Value)) :=
  ([(u0, []), (o0, []), (o1, []),
    (p0, [("org_id", "o0")]), (p1, [("org_id", "o0")]), (p2, [("org_id", "o0")]),
    (q0, [("org_id", "o1")]),
    (t0, [("org_id", "o0"), ("project_id", "p0")]),
    (g1, [("org_id", "o1")])] : List (Actor × List (String × Value))).lookup actor

/-- The memberships. `u0` is a member of the team `t0`, of the organisation
`o0`, and of the guests `g1`. -/
def memberships : List (Actor × Actor) := [(u0, t0), (u0, o0), (u0, g1)]

/-- What the records and the memberships give. -/
def dir : Directory := Directory.ofRecords kinds records memberships

/-- The reach of `u0`: each actor with the scope that it is held in.
Neither `o1` nor a project is in it. -/
example : dir.reach u0 =
    ([(u0, [("user", "u0")]),
      (t0, [("org", "o0"), ("project", "p0")]),
      (o0, [("org", "o0")]),
      (g1, [("org", "o1")])] : List (Actor × Scope)) := by decide

/--
The stored policy of each actor. No pattern names an organisation or a
project. The organisation `o0` loads an issue unless it is confidential
(A1). The team `t0` loads an issue (T1), saves an issue of a project that
is not archived (T2), removes a closed issue of such a project (T3), and
runs the project report (T4). The guests `g1` load a public issue (G1), and
an issue for which the application works out `%assignee` (G2).
-/
def stored (actor : Actor) : Option StoredPolicy :=
  ([(o0, [([[("sys", "entity"), ("cmd", "load"), ("name", "issue")]],
           [[("@confidential", (true : Value))]])]),
    (t0, [([[("sys", "entity"), ("cmd", "load"), ("name", "issue")],
            [("sys", "entity"), ("cmd", "save"), ("name", "issue"),
              ("@project.archived", (false : Value))],
            [("sys", "entity"), ("cmd", "remove"), ("name", "issue"), ("@state", "closed"),
              ("@project.archived", (false : Value))],
            [("role", "report"), ("cmd", "project")]], [])]),
    (g1, [([[("sys", "entity"), ("cmd", "load"), ("name", "issue"),
              ("@public", (true : Value))],
            [("sys", "entity"), ("cmd", "load"), ("name", "issue"),
              ("%assignee", (true : Value))]], [])])] :
      List (Actor × StoredPolicy)).lookup actor

/-- The policy that each actor owns, as built for `u0`. -/
def owned : Actor → Policy := Policy.ownedBy stored u0.id

/-- The messages: a load, a save and a remove of an issue, a load of a
comment, and the project report. -/
def loading := queryOf [("sys", "entity"), ("cmd", "load"), ("name", "issue")]
def saving := queryOf [("sys", "entity"), ("cmd", "save"), ("name", "issue")]
def removing := queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "issue")]
def loadingComment := queryOf [("sys", "entity"), ("cmd", "load"), ("name", "comment")]
def report := queryOf [("role", "report"), ("cmd", "project")]

/-- The contexts: the projects `p0` and `p1`, and each organisation
alone. -/
def inP0 : Scope := [("org", "o0"), ("project", "p0")]
def inP1 : Scope := [("org", "o0"), ("project", "p1")]
def inO0 : Scope := [("org", "o0")]
def inO1 : Scope := [("org", "o1")]

/-- Each is consistent, by the records of the organisations and of the
projects. A context that names `o1` with a project of `o0` is not. -/
example : dir.Consistent inP0 ∧ dir.Consistent inP1 ∧ dir.Consistent inO0 ∧
    dir.Consistent inO1 := by decide
example : ¬ dir.Consistent [("org", "o1"), ("project", "p0")] := by decide

/-- The facts that the core writes for a request of `u0` in a context: the
system values of the kinds, and nothing else. -/
def facts (context : Scope) : Query :=
  queryOf (requestFacts (kinds.placeValues (dir.completedFor u0 context) ++ []) [])

/-- They say where a message of `u0` is. -/
theorem placed (context : Scope) :
    kinds.Placed (dir.completedFor u0 context) (facts context) :=
  Kinds.placed_requestFacts fun _ hmem => absurd hmem List.not_mem_nil

/-- They say which chosen kinds the completed context gives. -/
theorem placedChosen (context : Scope) :
    kinds.PlacedChosen (dir.completed context) (facts context) :=
  Directory.placedChosen_of_placed_completedFor (by decide) (placed context)

/-- No scope of the reach of `u0` gives a kind the id `*`. -/
theorem noStar : ∀ actor scope, Directory.HeldIn dir u0 actor scope →
    ∀ pair ∈ scope, pair.2 ≠ star :=
  Directory.noStarId_iff.mp (by decide)

/-- What is known of a request of `u0` in a context before the store is
read: the message, the facts about the request, and the records that are
passed once for the whole request. -/
def knownOnce (message : Query) (context : Scope)
    (once : List (String × List (String × Value))) : Known :=
  Known.ofPassed message (kinds.placeValues (dir.completedFor u0 context) ++ []) [] once

/-- The same, where no record is passed once. -/
def knownIn (message : Query) (context : Scope) : Known := knownOnce message context []

/-- The condition of a request of `u0` on an issue, in a context. -/
def conditionFor (message : Query) (context : Scope) : Condition :=
  dir.conditionIn kinds owned u0 context issue (knownIn message context)

/-- The check of one issue as the final check of a list makes it: the load
of the issue by `u0`, in a context. -/
def check (context : Scope) (entity : Query) : Bool :=
  decide (dir.AllowsEntityIn kinds owned u0 context issue loading (facts context) entity)

/-- The list of a request in a context is the entities, each checked. -/
example (context : Scope) (entities : List Query) :
    dir.visibleIn kinds owned u0 context issue loading (facts context) entities =
      entities.filter (check context) := rfl

/-- The limits with no guard list and no bound, and the identification of
`u0`, with no member of staff and no bounded credential. -/
def noLimits : Limits := {}
def asU0 : Identification := { user := u0 }

/-! ## The issues -/

/-- Fourteen issues, oldest first. Three lie in `p0`, six in `p1`, one in
`p2`, and four in the project `q0` of `o1`. An issue holds the derived
values that the application works out for `u0`: `%assignee` where the issue
is open and is assigned to `u0`, and `%watcher` on one issue. -/
def i1 := queryOf [("@id", "i1"), ("@org_id", "o0"), ("@project_id", "p0"),
  ("@reporter_id", "u0"), ("@assignee_id", "u0"), ("@state", "open"),
  ("@created", (1 : Value)), ("%assignee", true)]
def i2 := queryOf [("@id", "i2"), ("@org_id", "o0"), ("@project_id", "p0"),
  ("@reporter_id", "u9"), ("@assignee_id", "u0"), ("@state", "closed"), ("@confidential", true),
  ("@created", (2 : Value))]
def i3 := queryOf [("@id", "i3"), ("@org_id", "o0"), ("@project_id", "p0"),
  ("@reporter_id", "u9"), ("@assignee_id", "u9"), ("@state", "closed"),
  ("@created", (3 : Value))]
def i4 := queryOf [("@id", "i4"), ("@org_id", "o0"), ("@project_id", "p1"),
  ("@reporter_id", "u0"), ("@assignee_id", "u9"), ("@state", "open"),
  ("@created", (4 : Value))]
def i5 := queryOf [("@id", "i5"), ("@org_id", "o0"), ("@project_id", "p1"),
  ("@reporter_id", "u0"), ("@assignee_id", "u0"), ("@state", "open"), ("@confidential", true),
  ("@created", (5 : Value)), ("%assignee", true)]
def i6 := queryOf [("@id", "i6"), ("@org_id", "o0"), ("@project_id", "p1"),
  ("@reporter_id", "u9"), ("@state", "open"), ("@created", (6 : Value))]
def i7 := queryOf [("@id", "i7"), ("@org_id", "o0"), ("@project_id", "p2"),
  ("@reporter_id", "u9"), ("@assignee_id", "u0"), ("@state", "open"),
  ("@created", (7 : Value)), ("%assignee", true)]
def i8 := queryOf [("@id", "i8"), ("@org_id", "o0"), ("@project_id", "p1"),
  ("@reporter_id", "u9"), ("@state", "open"), ("@confidential", "true"),
  ("@created", (8 : Value))]
def i9 := queryOf [("@id", "i9"), ("@org_id", "o1"), ("@project_id", "q0"),
  ("@reporter_id", "u9"), ("@assignee_id", "u9"), ("@state", "open"), ("@public", true),
  ("@created", (9 : Value))]
def i10 := queryOf [("@id", "i10"), ("@org_id", "o1"), ("@project_id", "q0"),
  ("@reporter_id", "u9"), ("@assignee_id", "u0"), ("@state", "open"),
  ("@created", (10 : Value)), ("%assignee", true)]
def i11 := queryOf [("@id", "i11"), ("@org_id", "o1"), ("@project_id", "q0"),
  ("@reporter_id", "u9"), ("@assignee_id", "u9"), ("@state", "open"),
  ("@created", (11 : Value))]
def i12 := queryOf [("@id", "i12"), ("@org_id", "o1"), ("@project_id", "q0"),
  ("@reporter_id", "u9"), ("@assignee_id", "u0"), ("@state", "closed"),
  ("@created", (12 : Value))]
def i13 := queryOf [("@id", "i13"), ("@org_id", "o0"), ("@project_id", "p1"),
  ("@reporter_id", "u9"), ("@state", "closed"), ("@confidential", true), ("@watched", true),
  ("@created", (13 : Value)), ("%watcher", true)]
def i14 := queryOf [("@id", "i14"), ("@org_id", "o0"), ("@project_id", "p1"),
  ("@reporter_id", "u9"), ("@state", "closed"), ("@confidential", true), ("@watched", true),
  ("@created", (14 : Value))]

def issues := [i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14]

/-- An issue holds `%assignee` exactly where it is open and is assigned to
`u0`. -/
example : ∀ entity ∈ issues, (entity "%assignee" = some (true : Value) ↔
    entity "@assignee_id" = some ("u0" : Value) ∧ entity "@state" = some ("open" : Value)) := by
  decide

/-- The ids of some entities, to compare two lists of them. -/
def ids (entities : List Query) : List (Option Value) := entities.map fun entity => entity "@id"

/-- The issues hold no field of a record, so each is an entity of a request
for which no record is passed once. -/
theorem of_issues (known : Known) (hpassed : known.passed = []) :
    ∀ entity ∈ issues, known.Of entity := by
  intro entity hmem
  simp only [issues, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
    exact Known.of_queryOf hpassed (by decide)

/-! ## 1. My assigned issues in this project -/

/-- The issues that the application's query matches: those whose assignee
is `u0`. -/
def mine := issues.filter fun entity => entity "@assignee_id" == some ("u0" : Value)

example : ids mine = ids [i1, i2, i5, i7, i10, i12] := by decide

/-- **The condition is the context's alone.** In the context of the project
`p0` the condition asks for the organisation and for the project, and the
sure condition of the policy's part is `always`. -/
example : conditionFor loading inP0 =
    .and (.equals "org_id" "o0") (.equals "project_id" "p0") := by decide
example : dir.sufficientIn kinds owned u0 inP0 issue (knownIn loading inP0) = .always := by decide

/-- So `u0` may load an issue of the request exactly when the issue is
within the context. -/
example (entity : Query) (hof : (knownIn loading inP0).Of entity) :
    dir.AllowsEntityIn kinds owned u0 inP0 issue loading (facts inP0) entity ↔
      kinds.Within (dir.withinContext inP0) issue entity :=
  Directory.allowsEntityIn_iff_within_of_always (known := knownIn loading inP0)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (by decide) hof

/-- The list is the two issues of `p0` that are assigned to `u0`. One of
them, `i2`, is confidential, and is listed. The policies of the team and of
the organisation are in force for it. The policy of the organisation does
not allow its load, and the policy of the team does. -/
example : ids (dir.visibleIn kinds owned u0 inP0 issue loading (facts inP0) mine) =
    ids [i1, i2] := by decide
example : i2 "@confidential" = some (true : Value) ∧
    dir.inForce kinds u0 inP0 issue i2 = [t0, o0] := by decide
example : ¬ (owned o0).AllowsEntity loading (facts inP0) i2 ∧
    (owned t0).AllowsEntity loading (facts inP0) i2 := by decide

/-- The sure condition of the policy's part is weaker than the condition of
the request: every entity satisfies `always`. -/
theorem sure_inP0 :
    (dir.sufficientIn kinds owned u0 inP0 issue (knownIn loading inP0)).Weaker
      (conditionFor loading inP0) := by
  rw [show dir.sufficientIn kinds owned u0 inP0 issue (knownIn loading inP0) = .always from by
    decide]
  exact fun _ _ => Condition.holds_always

/-- **What the exact store gives for the condition is already the list**,
whichever issues of the request the application's query matches. -/
theorem read_inP0 (entities : List Query)
    (hof : ∀ entity ∈ entities, (knownIn loading inP0).Of entity) :
    Store.exact.read entities (conditionFor loading inP0) = entities.filter (check inP0) :=
  Directory.read_conditionIn_eq_visibleIn_of_weaker
    (known := knownIn loading inP0) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inP0 (by decide)
    (fun entity _ => Tests.test_eq_holds Tests.exact_exact (by decide) entity) hof

/-- So it is for the issues that are assigned to `u0`. -/
theorem read_assigned :
    Store.exact.read mine (conditionFor loading inP0) = mine.filter (check inP0) :=
  read_inP0 mine fun entity hmem => of_issues _ rfl entity (List.mem_filter.mp hmem).1

/-- So the store may take a limit and a count. -/
example : (Store.exact.read mine (conditionFor loading inP0)).take 1 =
    Listing.limited (check inP0) 1 mine :=
  Store.take_read_eq_limited read_assigned
example : (Store.exact.read mine (conditionFor loading inP0)).length =
    Listing.count (check inP0) mine :=
  Store.length_read_eq_count read_assigned

/-! ## 2. My issues over all projects -/

/-- The issues that the application's query matches: those that `u0`
reported. -/
def reported := issues.filter fun entity => entity "@reporter_id" == some ("u0" : Value)

example : ids reported = ids [i1, i4, i5] := by decide

/-- **The policy's condition is needed.** In the context of `o0` alone the
condition asks for the organisation, and for an issue of `p0` or one that
is not confidential. -/
example : conditionFor loading inO0 =
    .and (.equals "org_id" "o0")
      (.or (.equals "project_id" "p0") (.not (.equals "confidential" true))) := by decide

/-- The confidential issue that `u0` reported in `p1` is not listed. No
pattern names the reporter. -/
example : ids (dir.visibleIn kinds owned u0 inO0 issue loading (facts inO0) reported) =
    ids [i1, i4] := by decide

/-- The sure condition of the policy's part is the policy's part of the
condition: the condition of the pinned policy, given what the context's
condition fixes, with what is settled folded away. So it is weaker than the
condition of the request. -/
example : dir.sufficientIn kinds owned u0 inO0 issue (knownIn loading inO0) =
    .or (.equals "project_id" "p0") (.not (.equals "confidential" true)) := by decide
theorem sure_inO0 :
    (dir.sufficientIn kinds owned u0 inO0 issue (knownIn loading inO0)).Weaker
      (conditionFor loading inO0) :=
  Directory.sufficientIn_weaker_of_eq (by decide)

/-- **The condition is exact, and the pinned policy of the reach is not
covered.** A granted pattern of the pinned policy is left for a load and is
not covered: the guests' grant on `%assignee`, pinned to `o1`. `u0` may
load an issue of the request exactly when the issue satisfies the
condition. -/
example : ¬ (dir.pinnedEntity kinds owned u0 issue).Covered (knownIn loading inO0) := by decide
example : ∃ pattern ∈ (dir.pinnedEntity kinds owned u0 issue).grants,
    (knownIn loading inO0).left pattern = true ∧ (knownIn loading inO0).covers pattern = false ∧
      ("%assignee", (true : Value)) ∈ pattern ∧ ("@org_id", ("o1" : Value)) ∈ pattern := by decide
example (entity : Query) (hof : (knownIn loading inO0).Of entity) :
    dir.AllowsEntityIn kinds owned u0 inO0 issue loading (facts inO0) entity ↔
      (conditionFor loading inO0).Holds entity :=
  Directory.allowsEntityIn_iff_holds_conditionIn_of_weaker (known := knownIn loading inO0)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inO0 hof

/-- So on the exact store, which tests "or" and "not", what the store gives
is already the list, whichever issues of the request the application's
query matches. -/
theorem read_inO0 (entities : List Query)
    (hof : ∀ entity ∈ entities, (knownIn loading inO0).Of entity) :
    Store.exact.read entities (conditionFor loading inO0) = entities.filter (check inO0) :=
  Directory.read_conditionIn_eq_visibleIn_of_weaker
    (known := knownIn loading inO0) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inO0 (by decide)
    (fun entity _ => Tests.test_eq_holds Tests.exact_exact (by decide) entity) hof

/-- So it is for the issues that `u0` reported. -/
example : Store.exact.read reported (conditionFor loading inO0) =
    reported.filter (check inO0) :=
  read_inO0 reported fun entity hmem => of_issues _ rfl entity (List.mem_filter.mp hmem).1

/-- **With the guard list and the bounds.** With no guard list, no bound
that a record names, no member of staff and no bounded credential, the
condition for the policies that are asked with the guard list is the
condition of the request, and no bound applies to any of the fourteen
issues. An issue of the request is allowed with the guard list and the
bounds exactly when it satisfies that condition and every bound that
applies allows it. -/
example : dir.conditionIn kinds (dir.guarded noLimits.guard owned u0 loading) u0 inO0 issue
    (knownIn loading inO0) = conditionFor loading inO0 := by decide
example : ∀ entity ∈ issues,
    (dir.entityBounds kinds noLimits asU0 inO0 issue entity).length = 0 := by decide
example (entity : Query) (hof : (knownIn loading inO0).Of entity) :
    dir.AllowsEntityBounded kinds owned noLimits asU0 inO0 issue loading (facts inO0) entity ↔
      (dir.conditionIn kinds (dir.guarded noLimits.guard owned u0 loading) u0 inO0 issue
          (knownIn loading inO0)).Holds entity ∧
        ∀ bound ∈ dir.entityBounds kinds noLimits asU0 inO0 issue entity,
          bound.AllowsEntity loading (facts inO0) entity :=
  Directory.allowsEntityBounded_iff_holds_conditionIn_of_weaker
    (known := knownIn loading inO0) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (Directory.sufficientIn_weaker_of_eq (by decide)) hof

/-- A store that makes each test as this specification does, and declares
no "not". It keeps the contract. -/
def noNot : Store := Store.ofTests { not := false } Tests.exact

theorem keeps_noNot : noNot.Keeps := Store.keeps_ofTests_of_exact Tests.exact_exact

/-- **A store without "not" is sent the condition without the exclusion.**
What it is sent folds to the context's condition. The store gives the
confidential issue as well, and the final check takes it out. -/
example : noNot.sent (conditionFor loading inO0) =
    .and (.equals "org_id" "o0") (.or (.equals "project_id" "p0") .always) := by decide
example : (noNot.sent (conditionFor loading inO0)).simplify = .equals "org_id" "o0" := by decide
example : ids (noNot.read reported (conditionFor loading inO0)) = ids [i1, i4, i5] := by decide
example : dir.visibleIn kinds owned u0 inO0 issue loading (facts inO0)
      (noNot.read reported (conditionFor loading inO0)) =
    dir.visibleIn kinds owned u0 inO0 issue loading (facts inO0) reported :=
  Directory.visibleIn_read_conditionIn (known := knownIn loading inO0) keeps_noNot
    (fun _ => Policy.definable_ownedBy) (by decide) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (fun entity hmem => of_issues _ rfl entity (List.mem_filter.mp hmem).1)

/-! ## 3. Open issues of a project, by pages, newest first -/

/-- The issues that the application's query matches, in the order asked
for: the open issues, newest first. -/
def openNewest :=
  (issues.filter fun entity => entity "@state" == some ("open" : Value)).reverse

example : ids openNewest = ids [i11, i10, i9, i8, i7, i6, i5, i4, i1] := by decide
example : openNewest.map (fun entity => entity "@created") =
    ([some 11, some 10, some 9, some 8, some 7, some 6, some 5, some 4, some 1] :
      List (Option Value)) := by decide

/-- **The condition holds the exclusion.** In the context of `p1` the
policy of the organisation alone is in force, for each of the six issues of
`p1`. The condition there is the context's, and that `confidential` is not
`true`. -/
example : ∀ entity ∈ [i4, i5, i6, i8, i13, i14], dir.inForce kinds u0 inP1 issue entity = [o0] := by
  decide
example : conditionFor loading inP1 =
    .and (.and (.equals "org_id" "o0") (.equals "project_id" "p1"))
      (.not (.equals "confidential" true)) := by decide

/-- An issue with no field `confidential` is allowed, and so is one whose
`confidential` holds the text `true`: the exclusion asks for the boolean. -/
example : i6 "@confidential" = none ∧ check inP1 i6 = true := by decide
example : i8 "@confidential" = some "true" ∧ check inP1 i8 = true := by decide

/-- The list is three issues. -/
example : ids (dir.visibleIn kinds owned u0 inP1 issue loading (facts inP1) openNewest) =
    ids [i8, i6, i4] := by decide

/-- The sure condition of the policy's part is the policy's part of the
condition: the condition of the pinned policy, given what the context's
condition fixes, with what is settled folded away. So it is weaker than the
condition of the request. -/
example : dir.sufficientIn kinds owned u0 inP1 issue (knownIn loading inP1) =
    .not (.equals "confidential" true) := by decide
theorem sure_inP1 :
    (dir.sufficientIn kinds owned u0 inP1 issue (knownIn loading inP1)).Weaker
      (conditionFor loading inP1) :=
  Directory.sufficientIn_weaker_of_eq (by decide)

/-- **The condition is exact, and the pinned policy of the reach is not
covered** here either: the same granted pattern is left for a load and is
not covered. `u0` may load an issue of the request exactly when the issue
satisfies the condition. So what the exact store gives for the condition is
already the list, whichever issues of the request the application's query
matches. -/
example : ¬ (dir.pinnedEntity kinds owned u0 issue).Covered (knownIn loading inP1) := by decide
example : ∃ pattern ∈ (dir.pinnedEntity kinds owned u0 issue).grants,
    (knownIn loading inP1).left pattern = true ∧ (knownIn loading inP1).covers pattern = false ∧
      ("%assignee", (true : Value)) ∈ pattern ∧ ("@org_id", ("o1" : Value)) ∈ pattern := by decide
example (entity : Query) (hof : (knownIn loading inP1).Of entity) :
    dir.AllowsEntityIn kinds owned u0 inP1 issue loading (facts inP1) entity ↔
      (conditionFor loading inP1).Holds entity :=
  Directory.allowsEntityIn_iff_holds_conditionIn_of_weaker (known := knownIn loading inP1)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inP1 hof

theorem read_inP1 (entities : List Query)
    (hof : ∀ entity ∈ entities, (knownIn loading inP1).Of entity) :
    Store.exact.read entities (conditionFor loading inP1) = entities.filter (check inP1) :=
  Directory.read_conditionIn_eq_visibleIn_of_weaker
    (known := knownIn loading inP1) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inP1 (by decide)
    (fun entity _ => Tests.test_eq_holds Tests.exact_exact (by decide) entity) hof

/-- So it is for the open issues, newest first. -/
theorem read_open :
    Store.exact.read openNewest (conditionFor loading inP1) = openNewest.filter (check inP1) :=
  read_inP1 openNewest fun entity hmem =>
    of_issues _ rfl entity (List.mem_filter.mp (List.mem_reverse.mp hmem)).1

/-- So the store takes the limit: with a limit of two, the first two issues
that it gives are the list that the limit means. -/
example : (Store.exact.read openNewest (conditionFor loading inP1)).take 2 =
    Listing.limited (check inP1) 2 openNewest :=
  Store.take_read_eq_limited read_open
example : ids (Listing.limited (check inP1) 2 openNewest) = ids [i8, i6] := by decide

/-- **The next page starts after the last issue returned.** The first page
ends with the sixth of the nine issues. The rest of the list from that
place is one issue, and with the first page it is the list. -/
example : ids (Listing.page (check inP1) 0 6 openNewest) = ids [i8, i6] := by decide
example : ids (Listing.rest (check inP1) 6 openNewest) = ids [i4] := by decide
example : Listing.page (check inP1) 0 6 openNewest ++ Listing.rest (check inP1) 6 openNewest =
    openNewest.filter (check inP1) :=
  Listing.page_append_rest (Nat.zero_le 6)

/-! ## 4. A count of the open issues of a project -/

/-- **A count from the store rests on the condition being exact.** The
exact store gives the list, so the number of issues that it gives is the
count. -/
example : (Store.exact.read openNewest (conditionFor loading inP1)).length =
    Listing.count (check inP1) openNewest :=
  Store.length_read_eq_count read_open
example : Listing.count (check inP1) openNewest = 3 := by decide

/-- What the store without "not" is sent folds to the context's condition.
Its count is four: it counts a confidential issue, which `u0` may not
see. -/
example : (noNot.sent (conditionFor loading inP1)).simplify =
    .and (.equals "org_id" "o0") (.equals "project_id" "p1") := by decide
example : ids (noNot.read openNewest (conditionFor loading inP1)) = ids [i8, i6, i5, i4] := by
  decide
example : (noNot.read openNewest (conditionFor loading inP1)).length = 4 := by decide

/-- Counted after the final check, the issues that this store gives are
the count. -/
example : Listing.count (check inP1) (noNot.read openNewest (conditionFor loading inP1)) =
    Listing.count (check inP1) openNewest :=
  Store.count_read keeps_noNot (by decide) (by decide)

/-! ## 5. Load one issue by id -/

/-- **Being within the context refuses.** The issue `i7` lies in the project
`p2`. In the context of `p0` it is refused. In the context of `o0` alone it
is loaded: the policy of the organisation is in force for it there, and
allows it. -/
example : ¬ kinds.Within (dir.withinContext inP0) issue i7 := by decide
example : ¬ dir.AllowsEntityIn kinds owned u0 inP0 issue loading (facts inP0) i7 := by decide
example : dir.inForce kinds u0 inO0 issue i7 = [o0] := by decide
example : dir.AllowsEntityIn kinds owned u0 inO0 issue loading (facts inO0) i7 := by decide

/-- **The condition of a load of a comment is `never`.** No pattern is for
a comment. No comment of the request is loaded, whatever the store holds. -/
example : dir.conditionIn kinds owned u0 inP0 comment (knownIn loadingComment inP0) =
    .never := by decide
example (entity : Query) (hof : (knownIn loadingComment inP0).Of entity) :
    ¬ dir.AllowsEntityIn kinds owned u0 inP0 comment loadingComment (facts inP0) entity :=
  Directory.not_allowsEntityIn_of_never (known := knownIn loadingComment inP0)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (by decide) hof

/-! ## 6. My assigned issues across every organisation -/

/-- The condition that the application declares, as it reads for a request
of `u0`: `%assignee` is `true` only where `assignee_id` is `u0`. It holds
of every issue. -/
def assignee : Declaration :=
  { name := "assignee", value := true, condition := .equals "assignee_id" "u0" }

example : ∀ entity ∈ issues, assignee.Holds entity := by decide

/-- The condition of a list of `u0` in a context, with the declaration. -/
def declaredFor (context : Scope) : Condition :=
  dir.declaredConditionIn kinds owned u0 context issue (knownIn loading context) [assignee]

/-- **With no context the condition is the "or" of four clauses**, one for
each grant of a load: the team's, the organisation's, and the two of the
guests. The fourth holds the declared condition. -/
example : declaredFor [] =
    .or (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
      (.or (.and (.equals "org_id" "o0") (.not (.equals "confidential" true)))
        (.or (.and (.equals "public" true) (.equals "org_id" "o1"))
          (.and (.equals "org_id" "o1") (.equals "assignee_id" "u0")))) := by decide

/-- Without the declaration the fourth clause asks for the organisation
alone. -/
example : conditionFor loading [] =
    .or (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
      (.or (.and (.equals "org_id" "o0") (.not (.equals "confidential" true)))
        (.or (.and (.equals "public" true) (.equals "org_id" "o1"))
          (.equals "org_id" "o1"))) := by decide

/-- **The declared condition is sound and not exact.** The exact store
gives five issues. The list has four of them: the closed issue of `o1` is
assigned to `u0`, and the application works out no `%assignee` for it. -/
example : ids (Store.exact.read mine (declaredFor [])) = ids [i1, i2, i7, i10, i12] := by decide
example : ids (dir.visibleIn kinds owned u0 [] issue loading (facts []) mine) =
    ids [i1, i2, i7, i10] := by decide
example : i12 "%assignee" = none := by decide

/-- The final check of what the store gives leaves the list. -/
example : dir.visibleIn kinds owned u0 [] issue loading (facts [])
      (Store.exact.read mine (declaredFor [])) =
    dir.visibleIn kinds owned u0 [] issue loading (facts []) mine :=
  Directory.visibleIn_read_declaredConditionIn (known := knownIn loading []) Store.keeps_exact
    (fun _ => Policy.definable_ownedBy) (by decide) (by decide) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (fun entity hmem => of_issues _ rfl entity (List.mem_filter.mp hmem).1) (by decide)

/-- A store that makes each test as this specification does, and declares
no "or". It keeps the contract. -/
def noOr : Store := Store.ofTests { or := false } Tests.exact

theorem keeps_noOr : noOr.Keeps := Store.keeps_ofTests_of_exact Tests.exact_exact

/-- **A store without "or" is read once for each clause.** Sent whole, the
condition asks nothing of that store. Read once for each of the four parts
of the condition, the store gives the same five issues, and the final check
leaves the list. -/
example : noOr.sent (declaredFor []) = .always := by decide
example : (declaredFor []).parts =
    [.and (.equals "org_id" "o0") (.equals "project_id" "p0"),
     .and (.equals "org_id" "o0") (.not (.equals "confidential" true)),
     .and (.equals "public" true) (.equals "org_id" "o1"),
     .and (.equals "org_id" "o1") (.equals "assignee_id" "u0")] := by decide
example : ids (noOr.readParts mine (declaredFor [])) = ids [i1, i2, i7, i10, i12] := by decide
example : (noOr.readParts mine (declaredFor [])).filter (check []) = mine.filter (check []) :=
  Store.filter_readParts keeps_noOr (by decide) (by decide)

/-- **A store without "or" may be sent that the organisation is one of the
two.** That store can test such a condition. Each clause asks for one of
the two organisations, so the condition is weaker than the condition of the
request. Sent it, the store gives every issue that the application's query
matches, and the final check leaves the list. -/
example : (Condition.oneOf "org_id" ["o0", "o1"]).fits noOr.abilities = true := by decide
example : (Condition.oneOf "org_id" ["o0", "o1"]).Weaker (declaredFor []) := by
  have hsame : declaredFor [] =
      .or (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
        (.or (.and (.equals "org_id" "o0") (.not (.equals "confidential" true)))
          (.or (.and (.equals "public" true) (.equals "org_id" "o1"))
            (.and (.equals "org_id" "o1") (.equals "assignee_id" "u0")))) := by decide
  intro entity hholds
  rw [hsame] at hholds
  simp only [Condition.holds_or_iff, Condition.holds_and_iff, Condition.holds_equals_iff]
    at hholds
  rw [Condition.holds_oneOf_iff]
  rcases hholds with ⟨horg, _⟩ | ⟨horg, _⟩ | ⟨_, horg⟩ | ⟨horg, _⟩
  · exact ⟨"o0", by decide, horg⟩
  · exact ⟨"o0", by decide, horg⟩
  · exact ⟨"o1", by decide, horg⟩
  · exact ⟨"o1", by decide, horg⟩
example : ids (noOr.read mine (.oneOf "org_id" ["o0", "o1"])) = ids mine := by decide
example : (noOr.read mine (.oneOf "org_id" ["o0", "o1"])).filter (check []) =
    mine.filter (check []) :=
  Store.filter_read keeps_noOr (by decide) (by decide)

/-- **A limit is taken after the final check.** Newest first, a limit of
two that the store takes gives the closed issue of `o1`, which the check
refuses, and one issue more. The list that the limit means has two. Taken
after the final check, the limit gives that list. -/
example : ids ((Store.exact.read mine.reverse (declaredFor [])).take 2) = ids [i12, i10] := by
  decide
example : ids (((Store.exact.read mine.reverse (declaredFor [])).take 2).filter (check [])) =
    ids [i10] := by decide
example : ids (Listing.limited (check []) 2 mine.reverse) = ids [i10, i7] := by decide
example : Listing.limited (check []) 2 (Store.exact.read mine.reverse (declaredFor [])) =
    Listing.limited (check []) 2 mine.reverse :=
  Store.limited_read Store.keeps_exact (by decide) (by decide)

/-! ## 7. A guest lists the issues of an organisation -/

/-- **In the context of `o1` the guests' policy alone is in force**, for
each of the four issues of `o1`. The policies of `o0` and of the team are
not in force for them. -/
example : ∀ entity ∈ [i9, i10, i11, i12], dir.inForce kinds u0 inO1 issue entity = [g1] := by decide

/-- The condition is the context's, and that the issue is public or is
assigned to `u0`. Without the declaration it is the context's alone. -/
example : declaredFor inO1 =
    .and (.equals "org_id" "o1")
      (.or (.equals "public" true) (.equals "assignee_id" "u0")) := by decide
example : conditionFor loading inO1 = .equals "org_id" "o1" := by decide

/-- The application's query matches every issue. The exact store gives
three, and the list has two: the public issue, and the open issue that is
assigned to `u0`. -/
example : ids (Store.exact.read issues (declaredFor inO1)) = ids [i9, i10, i12] := by decide
example : ids (dir.visibleIn kinds owned u0 inO1 issue loading (facts inO1) issues) =
    ids [i9, i10] := by decide

/-- **No count is taken from the store.** The store's count is three where
the count is two. Counted after the final check, the issues that the store
gives are two. -/
example : (Store.exact.read issues (declaredFor inO1)).length = 3 := by decide
example : Listing.count (check inO1) issues = 2 := by decide
example : Listing.count (check inO1) (Store.exact.read issues (declaredFor inO1)) =
    Listing.count (check inO1) issues :=
  Store.count_read Store.keeps_exact (by decide) (by decide)

/-- **Without "or", two reads, or the organisation alone.** The condition
has two parts. A store without "or" that is sent the condition whole is
sent what every part asks, which is the organisation alone, and gives the
four issues of `o1`. Read once for each part, it gives three. Either way
the final check leaves the list. -/
example : (declaredFor inO1).parts =
    [.and (.equals "org_id" "o1") (.equals "public" true),
     .and (.equals "org_id" "o1") (.equals "assignee_id" "u0")] := by decide
example : noOr.sent (declaredFor inO1) = .and (.equals "org_id" "o1") .always := by decide
example : (declaredFor inO1).shared = noOr.sent (declaredFor inO1) := by decide
example : ids (noOr.read issues (declaredFor inO1)) = ids [i9, i10, i11, i12] := by decide
example : ids (noOr.readParts issues (declaredFor inO1)) = ids [i9, i10, i12] := by decide
example : (noOr.read issues (declaredFor inO1)).filter (check inO1) =
    issues.filter (check inO1) :=
  Store.filter_read keeps_noOr (by decide) (by decide)
example : (noOr.readParts issues (declaredFor inO1)).filter (check inO1) =
    issues.filter (check inO1) :=
  Store.filter_readParts keeps_noOr (by decide) (by decide)

/-! ## 8. A list that a derived value decides -/

/-- The stored policies where `o0` also loads an issue that the actor
watches (A2). The grant is beside A1, and outside its exclusion. -/
def storedWatching (actor : Actor) : Option StoredPolicy :=
  if actor = o0 then
    some [([[("sys", "entity"), ("cmd", "load"), ("name", "issue")]],
            [[("@confidential", (true : Value))]]),
          ([[("sys", "entity"), ("cmd", "load"), ("name", "issue"),
              ("%watcher", (true : Value))]], [])]
  else stored actor

def ownedWatching : Actor → Policy := Policy.ownedBy storedWatching u0.id

/-- **A grant on a derived value with no declaration widens the condition
to the context.** In the context of `p1` the condition is the context's
alone, where it also asked that the issue is not confidential. In the
context of `o0` it is the organisation alone. -/
example : dir.conditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1) =
    .and (.equals "org_id" "o0") (.equals "project_id" "p1") := by decide
example : dir.conditionIn kinds ownedWatching u0 inO0 issue (knownIn loading inO0) =
    .equals "org_id" "o0" := by decide

/-- The store gives the six issues of `p1`. The list has four: the three
that the exclusion does not match, and the confidential one that `u0`
watches. -/
example : ids (Store.exact.read issues
    (dir.conditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1))) =
    ids [i4, i5, i6, i8, i13, i14] := by decide
example : ids (dir.visibleIn kinds ownedWatching u0 inP1 issue loading (facts inP1) issues) =
    ids [i4, i6, i8, i13] := by decide

/-- A condition that the application could declare, where it keeps a field
`watched` that is `true` while any actor watches: `%watcher` is `true` only
where `watched` is `true`. It holds of every issue. -/
def watched : Declaration :=
  { name := "watcher", value := true, condition := .equals "watched" true }

example : ∀ entity ∈ issues, watched.Holds entity := by decide

/-- **The declaration narrows the condition, and it stays sound and not
exact.** The condition asks that the issue is not confidential, or is
watched. The store gives five issues: one of them is watched, and not by
`u0`. -/
example : dir.declaredConditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1)
      [watched] =
    .and (.and (.equals "org_id" "o0") (.equals "project_id" "p1"))
      (.or (.not (.equals "confidential" true)) (.equals "watched" true)) := by decide
example : ids (Store.exact.read issues
    (dir.declaredConditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1)
      [watched])) = ids [i4, i6, i8, i13, i14] := by decide

/-- The final check of what the store gives leaves the list. -/
example : dir.visibleIn kinds ownedWatching u0 inP1 issue loading (facts inP1)
      (Store.exact.read issues
        (dir.declaredConditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1)
          [watched])) =
    dir.visibleIn kinds ownedWatching u0 inP1 issue loading (facts inP1) issues :=
  Directory.visibleIn_read_declaredConditionIn (known := knownIn loading inP1)
    Store.keeps_exact (fun _ => Policy.definable_ownedBy) (by decide) (by decide)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (of_issues _ rfl) (by decide)

/-! ## 9. Change the assignee, and move an issue -/

/-- The record of a project as the calling code passes it, under the name
`project`: one that is not archived, and one that is. -/
def openProject : String × List (String × Value) := ("project", [("archived", false)])
def archivedProject : String × List (String × Value) := ("project", [("archived", true)])

/-- An issue as a check is passed it: its fields, and the record of its
project. -/
def withProject (record : String × List (String × Value)) (fields : List (String × Value)) :
    Query :=
  queryOf (checkedFacts fields [record] [])

/-- The fields of the issue `i3` as the calling code passes them: as the
issue is stored, with `u0` as its assignee, moved to the project `p1`, and
moved to a project `p3`, of which no record is kept. -/
def fields3 : List (String × Value) :=
  [("id", "i3"), ("org_id", "o0"), ("project_id", "p0"), ("reporter_id", "u9"),
   ("assignee_id", "u9"), ("state", "closed"), ("created", (3 : Value))]
def reassigned : List (String × Value) :=
  [("id", "i3"), ("org_id", "o0"), ("project_id", "p0"), ("reporter_id", "u9"),
   ("assignee_id", "u0"), ("state", "closed"), ("created", (3 : Value))]
def movedToP1 : List (String × Value) :=
  [("id", "i3"), ("org_id", "o0"), ("project_id", "p1"), ("reporter_id", "u9"),
   ("assignee_id", "u9"), ("state", "closed"), ("created", (3 : Value))]
def movedToP3 : List (String × Value) :=
  [("id", "i3"), ("org_id", "o0"), ("project_id", "p3"), ("reporter_id", "u9"),
   ("assignee_id", "u9"), ("state", "closed"), ("created", (3 : Value))]

example : records ⟨"project", "p3"⟩ = none := by decide

/-- No stored policy for a record to name. -/
def noPolicies (_ : Value) : Option Scope := none

/-- **A new assignee is saved.** In the context of `p0`, with the project
not archived, the update is allowed. -/
example : dir.AllowsSave kinds owned noLimits noPolicies asU0 inP0 issue saving (facts inP0)
    (.update (withProject openProject fields3) (withProject openProject reassigned)) := by decide

/-- With the record of the project passed once for the whole request, the
sure condition of the policy's part of a save is `always`. So the check of
an update in the context passes exactly when the stored issue and the
updated issue are both within it, for issues of the request. -/
example : dir.sufficientIn kinds owned u0 inP0 issue (knownOnce saving inP0 [openProject]) =
    .always := by decide
example (before after : Query)
    (hof : ∀ entity ∈ (EntityOperation.update before after).entities,
      (knownOnce saving inP0 [openProject]).Of entity) :
    dir.AllowsOperationIn kinds owned u0 inP0 issue saving (facts inP0)
        (.update before after) ↔
      ∀ entity ∈ (EntityOperation.update before after).entities,
        kinds.Within (dir.withinContext inP0) issue entity :=
  Directory.allowsOperationIn_iff_within_of_always
    (known := knownOnce saving inP0 [openProject]) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar (by decide) hof

/-- **A move out of the context is refused.** The updated issue lies in
`p1`, which is not within the context of `p0`. -/
example : ¬ kinds.Within (dir.withinContext inP0) issue (withProject openProject movedToP1) := by
  decide
example : ¬ dir.AllowsSave kinds owned noLimits noPolicies asU0 inP0 issue saving (facts inP0)
    (.update (withProject openProject fields3) (withProject openProject movedToP1)) := by decide

/-- **In the context of `o0` alone the move is refused too.** The updated
issue is within that context. The team's policy is in force for the stored
issue, of `p0`, and not for the updated one, of `p1`. So the stored issue
passes the check of a save, and the updated one does not. -/
example : kinds.Within (dir.withinContext inO0) issue (withProject openProject movedToP1) := by
  decide
example : dir.inForce kinds u0 inO0 issue (withProject openProject fields3) = [t0, o0] := by decide
example : dir.inForce kinds u0 inO0 issue (withProject openProject movedToP1) = [o0] := by decide
example : dir.AllowsEntityIn kinds owned u0 inO0 issue saving (facts inO0)
    (withProject openProject fields3) := by decide
example : ¬ dir.AllowsEntityIn kinds owned u0 inO0 issue saving (facts inO0)
    (withProject openProject movedToP1) := by decide
example : ¬ dir.AllowsSave kinds owned noLimits noPolicies asU0 inO0 issue saving (facts inO0)
    (.update (withProject openProject fields3) (withProject openProject movedToP1)) := by decide

/-- The paper's move as a save: the issue `i3`, moved to `p3`. -/
def moveToP3 : Save :=
  .update (withProject openProject fields3) (withProject openProject movedToP3)

/-- **The paper's move, to a project with no record.** The paper moves the
issue to `p3`, and the set-up keeps no record of such a project. That move
is refused as the move to `p1` is: the updated issue is not within the
context of `p0`, and in the context of `o0` alone it does not pass the
check of a save. As a save in the context of `o0` it fails two of the five
things that a save asks: the issue as it would be stored does not carry
every kind of where it lies, and the operation is not allowed. -/
example : ¬ kinds.Within (dir.withinContext inP0) issue (withProject openProject movedToP3) := by
  decide
example : ¬ dir.AllowsEntityIn kinds owned u0 inO0 issue saving (facts inO0)
    (withProject openProject movedToP3) := by decide
example : ¬ dir.Complete kinds issue (dir.toStore kinds u0 inO0 issue moveToP3) := by decide
example : ¬ dir.AllowsOperationPlaced kinds owned noLimits asU0 inO0 issue saving (facts inO0)
    (dir.operation kinds u0 inO0 issue moveToP3) := by decide
example : ¬ dir.AllowsSave kinds owned noLimits noPolicies asU0 inO0 issue saving (facts inO0)
    moveToP3 := by decide

/-- The stored policies where `o0` also grants the save of an issue,
beside its first grant and outside the exclusion. -/
def storedSaving (actor : Actor) : Option StoredPolicy :=
  if actor = o0 then
    some [([[("sys", "entity"), ("cmd", "load"), ("name", "issue")]],
            [[("@confidential", (true : Value))]]),
          ([[("sys", "entity"), ("cmd", "save"), ("name", "issue")]], [])]
  else stored actor

def ownedSaving : Actor → Policy := Policy.ownedBy storedSaving u0.id

/-- **Where the organisation grants the save as well, the move to `p3` is
still refused.** In the context of `o0` alone the move to `p1` is then
saved, and the rule in the context allows the move to `p3`. As a save that
move still fails two of the five things that a save asks. The issue as it
would be stored does not carry every kind of where it lies. And the
operation is not allowed: the project that the issue names is a place with
no record, and a bound that applies to the issue refuses it. The other
three things hold. -/
example : dir.AllowsSave kinds ownedSaving noLimits noPolicies asU0 inO0 issue saving
    (facts inO0)
    (.update (withProject openProject fields3) (withProject openProject movedToP1)) := by decide
example : dir.AllowsOperationIn kinds ownedSaving u0 inO0 issue saving (facts inO0)
    (dir.operation kinds u0 inO0 issue moveToP3) := by decide
example : ¬ dir.AllowsOperationPlaced kinds ownedSaving noLimits asU0 inO0 issue saving
    (facts inO0) (dir.operation kinds u0 inO0 issue moveToP3) := by decide
example : (⟨"project", "p3"⟩ : Actor) ∈
      dir.entityPlaces kinds issue (dir.toStore kinds u0 inO0 issue moveToP3) ∧
    dir.scope ⟨"project", "p3"⟩ = none := by decide
example : ∃ bound ∈ dir.entityBounds kinds noLimits asU0 inO0 issue
      (dir.toStore kinds u0 inO0 issue moveToP3),
    ¬ bound.AllowsEntity saving (facts inO0) (dir.toStore kinds u0 inO0 issue moveToP3) := by decide
example : kinds.NamedFromAbove issue noPolicies (dir.toStore kinds u0 inO0 issue moveToP3) ∧
    dir.SameEntity kinds u0 inO0 issue moveToP3 ∧
    ¬ kinds.StarRecord issue (dir.toStore kinds u0 inO0 issue moveToP3) := by decide
example : ¬ dir.AllowsSave kinds ownedSaving noLimits noPolicies asU0 inO0 issue saving
    (facts inO0) moveToP3 := by decide

/-- **In an archived project the update is refused.** The team's grant asks
that the project is not archived. With the record of an archived project
passed once for the whole request, the condition of a save is `never`. -/
example : ¬ dir.AllowsSave kinds owned noLimits noPolicies asU0 inP0 issue saving (facts inP0)
    (.update (withProject archivedProject fields3) (withProject archivedProject reassigned)) := by
  decide
example : dir.conditionIn kinds owned u0 inP0 issue (knownOnce saving inP0 [archivedProject]) =
    .never := by decide

/-! ## 10. Remove every closed issue of a project -/

/-- The fields of the other two issues of `p0`, and of the closed issue
`i13` of `p1`, as the calling code passes them. -/
def fields1 : List (String × Value) :=
  [("id", "i1"), ("org_id", "o0"), ("project_id", "p0"), ("reporter_id", "u0"),
   ("assignee_id", "u0"), ("state", "open"), ("created", (1 : Value))]
def fields2 : List (String × Value) :=
  [("id", "i2"), ("org_id", "o0"), ("project_id", "p0"), ("reporter_id", "u9"),
   ("assignee_id", "u0"), ("state", "closed"), ("confidential", true),
   ("created", (2 : Value))]
def fields13 : List (String × Value) :=
  [("id", "i13"), ("org_id", "o0"), ("project_id", "p1"), ("reporter_id", "u9"),
   ("state", "closed"), ("confidential", true), ("watched", true),
   ("created", (13 : Value))]

/-- The stored issues as a check of a remove is passed them. The three of
`p0` are passed the record of `p0`, which is given here. The one of `p1` is
passed the record of `p1`, which is not archived. -/
def storedWith (record : String × List (String × Value)) : List Query :=
  [fields1, fields2, fields3].map (withProject record) ++ [withProject openProject fields13]

/-- They are the issues `i1`, `i2`, `i3` and `i13`, field by field. -/
example : ∀ pair ∈ (storedWith openProject).zip [i1, i2, i3, i13],
    ∀ key ∈ ["@id", "@org_id", "@project_id", "@reporter_id", "@assignee_id", "@state",
      "@confidential", "@watched", "@created"], pair.1 key = pair.2 key := by decide

/-- The application's query: the closed issues. -/
def closed (entity : Query) : Bool := entity "@state" == some ("closed" : Value)

/-- The check of a remove of one issue by `u0`, in the context of `p0`. -/
def mayRemove (entity : Query) : Bool :=
  decide (dir.AllowsEntityIn kinds owned u0 inP0 issue removing (facts inP0) entity)

/-- **The remove takes the closed issues of `p0`.** One of them, `i2`, is
confidential. The open issue is left, and so is the closed issue of
`p1`. -/
example : ids (Listing.removed closed mayRemove (storedWith openProject)) = ids [i2, i3] := by
  decide
example : ids (Listing.kept closed mayRemove (storedWith openProject)) = ids [i1, i13] := by decide

/-- **Where no record is passed once, the sure condition is `never`.** The
condition asks for the context and for a closed issue. -/
example : conditionFor removing inP0 =
    .and (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
      (.equals "state" "closed") := by decide
example : dir.sufficientIn kinds owned u0 inP0 issue (knownIn removing inP0) = .never := by decide

/-- What the store gives for it, each issue checked as a remove, is what
the remove of every match removes: with the project as it is, and with the
project archived. -/
example : (Store.exact.read ((storedWith openProject).filter closed)
      (conditionFor removing inP0)).filter mayRemove =
    Listing.removed closed mayRemove (storedWith openProject) :=
  Store.filter_read_eq_removed Store.keeps_exact (by decide) (by decide)
example : (Store.exact.read ((storedWith archivedProject).filter closed)
      (conditionFor removing inP0)).filter mayRemove =
    Listing.removed closed mayRemove (storedWith archivedProject) :=
  Store.filter_read_eq_removed Store.keeps_exact (by decide) (by decide)

/-- **If the project is archived, every remove is refused, so the
condition is not exact.** The store still gives the two closed issues, and
the check refuses each. -/
example : ids (Store.exact.read ((storedWith archivedProject).filter closed)
    (conditionFor removing inP0)) = ids [i2, i3] := by decide
example : ids (Listing.removed closed mayRemove (storedWith archivedProject)) = [] := by decide

/-- **With the record of an archived project passed once, the condition is
`never`.** No issue of the request may be removed, whatever the store
holds. -/
example : dir.conditionIn kinds owned u0 inP0 issue
    (knownOnce removing inP0 [archivedProject]) = .never := by decide
example (entity : Query) (hof : (knownOnce removing inP0 [archivedProject]).Of entity) :
    ¬ dir.AllowsEntityIn kinds owned u0 inP0 issue removing (facts inP0) entity :=
  Directory.not_allowsEntityIn_of_never (known := knownOnce removing inP0 [archivedProject])
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (by decide) hof

/-- **With the record of a project that is not archived passed once, the
condition is exact.** The pinned policy of the reach of `u0` is covered by
what is known, so an issue of the request may be removed exactly when it
satisfies the condition. -/
example : dir.conditionIn kinds owned u0 inP0 issue (knownOnce removing inP0 [openProject]) =
    .and (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
      (.equals "state" "closed") := by decide
example : (dir.pinnedEntity kinds owned u0 issue).Covered
    (knownOnce removing inP0 [openProject]) := by decide
example (entity : Query) (hof : (knownOnce removing inP0 [openProject]).Of entity) :
    dir.AllowsEntityIn kinds owned u0 inP0 issue removing (facts inP0) entity ↔
      (dir.conditionIn kinds owned u0 inP0 issue
        (knownOnce removing inP0 [openProject])).Holds entity :=
  Directory.allowsEntityIn_iff_holds_conditionIn (known := knownOnce removing inP0 [openProject])
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (by decide) hof

/-- Each of the three issues of `p0`, passed the record of the project, is
an entity of that request. -/
example : ∀ fields ∈ [fields1, fields2, fields3],
    (knownOnce removing inP0 [openProject]).Of (withProject openProject fields) := by
  intro fields hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;>
    exact Known.of_checkedFacts (by decide) (fun _ hmem => hmem) (by decide)

/-! ## 11. Run the project report -/

/-- **The report is allowed in the context of the team's project.** The
message names no entity. The team's policy is in force in the context of
`p0`. A context that names `p0` alone is completed with `o0`, and the
report is allowed there too. -/
example : dir.AllowsMessageIn kinds owned u0 inP0 report (facts inP0) := by decide
example : dir.completed [("project", "p0")] =
    ([("project", "p0"), ("org", "o0")] : Scope) := by decide
example : dir.AllowsMessageIn kinds owned u0 [("project", "p0")] report
    (facts [("project", "p0")]) := by decide
example : dir.inForceMessage u0 inP0 = [u0, t0, o0] := by decide

/-- In the context of `o0` alone, and as a guest in `o1`, the team's policy
is not in force, and the report is refused. -/
example : dir.inForceMessage u0 inO0 = [u0, o0] := by decide
example : dir.inForceMessage u0 inO1 = [u0, g1] := by decide
example : ¬ dir.AllowsMessageIn kinds owned u0 inO0 report (facts inO0) := by decide
example : ¬ dir.AllowsMessageIn kinds owned u0 inO1 report (facts inO1) := by decide

end SenecaAccess.TrackerExamples
