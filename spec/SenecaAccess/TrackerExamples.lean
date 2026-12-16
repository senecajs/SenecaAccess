import SenecaAccess.Limited
import SenecaAccess.Saves

/-!
# Worked examples: an issue tracker

End-to-end issue tracker with eleven requests of user `u0` (member of `o0`,
team `t0` of `p0`, and guest `g1` of `o1`), verifying plain checks, context and
policy conditions, exactness, store limits/pages/counts, declared conditions,
updates/moves, multi-match removes with request-level records, and messages.
-/

namespace SenecaAccess.TrackerExamples

open Patrun

/-! ## The set-up -/

def kinds : Kinds :=
  [{ name := "org", sort := .carried "org_id" },
   { name := "project", sort := .carried "project_id", requires := ["org"] },
   { name := "user", sort := .carried "user_id" },
   { name := "team", sort := .plain }]

def issue : EntityKind := { carries := ["org", "project"] }
def comment : EntityKind := { carries := ["org", "project"] }

def u0 : Actor := ⟨"user", "u0"⟩
def t0 : Actor := ⟨"team", "t0"⟩
def g1 : Actor := ⟨"team", "g1"⟩
def o0 : Actor := ⟨"org", "o0"⟩
def o1 : Actor := ⟨"org", "o1"⟩
def p0 : Actor := ⟨"project", "p0"⟩
def p1 : Actor := ⟨"project", "p1"⟩
def p2 : Actor := ⟨"project", "p2"⟩
def q0 : Actor := ⟨"project", "q0"⟩

def records (actor : Actor) : Option (List (String × Value)) :=
  ([(u0, []), (o0, []), (o1, []),
    (p0, [("org_id", "o0")]), (p1, [("org_id", "o0")]), (p2, [("org_id", "o0")]),
    (q0, [("org_id", "o1")]),
    (t0, [("org_id", "o0"), ("project_id", "p0")]),
    (g1, [("org_id", "o1")])] : List (Actor × List (String × Value))).lookup actor

def memberships : List (Actor × Actor) := [(u0, t0), (u0, o0), (u0, g1)]
def dir : Directory := Directory.ofRecords kinds records memberships

/-- Stored policies: `o0` (A1), `t0` (T1–T4), and `g1` (G1–G2). -/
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

def owned : Actor → Policy := Policy.ownedBy stored u0.id

def loading := queryOf [("sys", "entity"), ("cmd", "load"), ("name", "issue")]
def saving := queryOf [("sys", "entity"), ("cmd", "save"), ("name", "issue")]
def removing := queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "issue")]
def loadingComment := queryOf [("sys", "entity"), ("cmd", "load"), ("name", "comment")]
def report := queryOf [("role", "report"), ("cmd", "project")]

def inP0 : Scope := [("org", "o0"), ("project", "p0")]
def inP1 : Scope := [("org", "o0"), ("project", "p1")]
def inO0 : Scope := [("org", "o0")]
def inO1 : Scope := [("org", "o1")]

def facts (context : Scope) : Query :=
  queryOf (requestFacts (kinds.placeValues (dir.completedFor u0 context) ++ []) [])

theorem placed (context : Scope) :
    kinds.Placed (dir.completedFor u0 context) (facts context) :=
  Kinds.placed_requestFacts fun _ hmem => absurd hmem List.not_mem_nil

theorem placedChosen (context : Scope) :
    kinds.PlacedChosen (dir.completed context) (facts context) :=
  Directory.placedChosen_of_placed_completedFor (by decide) (placed context)

theorem noStar : ∀ actor scope, Directory.HeldIn dir u0 actor scope →
    ∀ pair ∈ scope, pair.2 ≠ star :=
  Directory.noStarId_iff.mp (by decide +kernel)

def knownOnce (message : Query) (context : Scope)
    (once : List (String × List (String × Value))) : Known :=
  Known.ofPassed message (kinds.placeValues (dir.completedFor u0 context) ++ []) [] once

def knownIn (message : Query) (context : Scope) : Known := knownOnce message context []

def conditionFor (message : Query) (context : Scope) : Condition :=
  dir.conditionIn kinds owned u0 context issue (knownIn message context)

def check (context : Scope) (entity : Query) : Bool :=
  decide (dir.AllowsEntityIn kinds owned u0 context issue loading (facts context) entity)

def noLimits : Limits := {}
def asU0 : Identification := { user := u0 }

example (context : Scope) (entities : List Query) :
    dir.visibleIn kinds owned u0 context issue loading (facts context) entities =
      entities.filter (check context) := rfl

example :
    dir.reach u0 =
      ([(u0, [("user", "u0")]),
        (t0, [("org", "o0"), ("project", "p0")]),
        (o0, [("org", "o0")]),
        (g1, [("org", "o1")])] : List (Actor × Scope)) ∧
    dir.Consistent inP0 ∧ dir.Consistent inP1 ∧ dir.Consistent inO0 ∧
    dir.Consistent inO1 ∧ ¬ dir.Consistent [("org", "o1"), ("project", "p0")] := by
  decide +kernel

/-! ## The issues -/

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
def ids (entities : List Query) : List (Option Value) := entities.map fun entity => entity "@id"

example : ∀ entity ∈ issues, (entity "%assignee" = some (true : Value) ↔
    entity "@assignee_id" = some ("u0" : Value) ∧ entity "@state" = some ("open" : Value)) := by
  decide

theorem of_issues (known : Known) (hpassed : known.passed = []) :
    ∀ entity ∈ issues, known.Of entity := by
  intro entity hmem
  simp only [issues, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
    exact Known.of_queryOf hpassed (by decide)

/-! ## 1. My assigned issues in this project -/

def mine := issues.filter fun entity => entity "@assignee_id" == some ("u0" : Value)

example : ids mine = ids [i1, i2, i5, i7, i10, i12] := by decide

example :
    conditionFor loading inP0 = .and (.equals "org_id" "o0") (.equals "project_id" "p0") ∧
    dir.sufficientIn kinds owned u0 inP0 issue (knownIn loading inP0) = .always ∧
    ids (dir.visibleIn kinds owned u0 inP0 issue loading (facts inP0) mine) = ids [i1, i2] ∧
    i2 "@confidential" = some (true : Value) ∧
    dir.inForce kinds u0 inP0 issue i2 = [t0, o0] ∧
    ¬ (owned o0).AllowsEntity loading (facts inP0) i2 ∧
    (owned t0).AllowsEntity loading (facts inP0) i2 := by decide +kernel

example (entity : Query) (hof : (knownIn loading inP0).Of entity) :
    dir.AllowsEntityIn kinds owned u0 inP0 issue loading (facts inP0) entity ↔
      kinds.Within (dir.withinContext inP0) issue entity :=
  Directory.allowsEntityIn_iff_within_of_always (known := knownIn loading inP0)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (by decide +kernel) hof

theorem sure_inP0 :
    (dir.sufficientIn kinds owned u0 inP0 issue (knownIn loading inP0)).Weaker
      (conditionFor loading inP0) := by
  rw [show dir.sufficientIn kinds owned u0 inP0 issue (knownIn loading inP0) = .always from by
    decide +kernel]
  exact fun _ _ => Condition.holds_always

theorem read_inP0 (entities : List Query)
    (hof : ∀ entity ∈ entities, (knownIn loading inP0).Of entity) :
    Store.exact.read entities (conditionFor loading inP0) = entities.filter (check inP0) :=
  Directory.read_conditionIn_eq_visibleIn_of_weaker
    (known := knownIn loading inP0) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inP0 (by decide +kernel)
    (fun entity _ => Tests.test_eq_holds Tests.exact_exact (by decide) entity) hof

theorem read_assigned :
    Store.exact.read mine (conditionFor loading inP0) = mine.filter (check inP0) :=
  read_inP0 mine fun entity hmem => of_issues _ rfl entity (List.mem_filter.mp hmem).1

example : (Store.exact.read mine (conditionFor loading inP0)).take 1 =
    Listing.limited (check inP0) 1 mine := Store.take_read_eq_limited read_assigned
example : (Store.exact.read mine (conditionFor loading inP0)).length =
    Listing.count (check inP0) mine := Store.length_read_eq_count read_assigned

/-! ## 2. My issues over all projects -/

def reported := issues.filter fun entity => entity "@reporter_id" == some ("u0" : Value)
def noNot : Store := Store.ofTests { not := false } Tests.exact
theorem keeps_noNot : noNot.Keeps := Store.keeps_ofTests_of_exact Tests.exact_exact

theorem sure_inO0 :
    (dir.sufficientIn kinds owned u0 inO0 issue (knownIn loading inO0)).Weaker
      (conditionFor loading inO0) :=
  Directory.sufficientIn_weaker_of_eq (by decide +kernel)

theorem read_inO0 (entities : List Query)
    (hof : ∀ entity ∈ entities, (knownIn loading inO0).Of entity) :
    Store.exact.read entities (conditionFor loading inO0) = entities.filter (check inO0) :=
  Directory.read_conditionIn_eq_visibleIn_of_weaker
    (known := knownIn loading inO0) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inO0 (by decide +kernel)
    (fun entity _ => Tests.test_eq_holds Tests.exact_exact (by decide) entity) hof

example (entity : Query) (hof : (knownIn loading inO0).Of entity) :
    dir.AllowsEntityIn kinds owned u0 inO0 issue loading (facts inO0) entity ↔
      (conditionFor loading inO0).Holds entity :=
  Directory.allowsEntityIn_iff_holds_conditionIn_of_weaker (known := knownIn loading inO0)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inO0 hof

example : Store.exact.read reported (conditionFor loading inO0) = reported.filter (check inO0) :=
  read_inO0 reported fun entity hmem => of_issues _ rfl entity (List.mem_filter.mp hmem).1

example (entity : Query) (hof : (knownIn loading inO0).Of entity) :
    dir.AllowsEntityBounded kinds owned noLimits asU0 inO0 issue loading (facts inO0) entity ↔
      (dir.conditionIn kinds (dir.guarded noLimits.guard owned u0 loading) u0 inO0 issue
          (knownIn loading inO0)).Holds entity ∧
        ∀ bound ∈ dir.entityBounds kinds noLimits asU0 inO0 issue entity,
          bound.AllowsEntity loading (facts inO0) entity :=
  Directory.allowsEntityBounded_iff_holds_conditionIn_of_weaker
    (known := knownIn loading inO0) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (Directory.sufficientIn_weaker_of_eq (by decide +kernel)) hof

example : dir.visibleIn kinds owned u0 inO0 issue loading (facts inO0)
      (noNot.read reported (conditionFor loading inO0)) =
    dir.visibleIn kinds owned u0 inO0 issue loading (facts inO0) reported :=
  Directory.visibleIn_read_conditionIn (known := knownIn loading inO0) keeps_noNot
    (fun _ => Policy.definable_ownedBy) (by decide) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (fun entity hmem => of_issues _ rfl entity (List.mem_filter.mp hmem).1)

example : ids reported = ids [i1, i4, i5] := by decide

example :
    conditionFor loading inO0 =
      .and (.equals "org_id" "o0")
        (.or (.equals "project_id" "p0") (.not (.equals "confidential" true))) ∧
    ids (dir.visibleIn kinds owned u0 inO0 issue loading (facts inO0) reported) = ids [i1, i4] ∧
    dir.sufficientIn kinds owned u0 inO0 issue (knownIn loading inO0) =
      .or (.equals "project_id" "p0") (.not (.equals "confidential" true)) ∧
    ¬ (dir.pinnedEntity kinds owned u0 issue).Covered (knownIn loading inO0) ∧
    (∃ pattern ∈ (dir.pinnedEntity kinds owned u0 issue).grants,
      (knownIn loading inO0).left pattern = true ∧ (knownIn loading inO0).covers pattern = false ∧
        ("%assignee", (true : Value)) ∈ pattern ∧ ("@org_id", ("o1" : Value)) ∈ pattern) ∧
    dir.conditionIn kinds (dir.guarded noLimits.guard owned u0 loading) u0 inO0 issue
      (knownIn loading inO0) = conditionFor loading inO0 ∧
    (∀ entity ∈ issues, (dir.entityBounds kinds noLimits asU0 inO0 issue entity).length = 0) ∧
    noNot.sent (conditionFor loading inO0) =
      .and (.equals "org_id" "o0") (.or (.equals "project_id" "p0") .always) ∧
    (noNot.sent (conditionFor loading inO0)).simplify = .equals "org_id" "o0" ∧
    ids (noNot.read reported (conditionFor loading inO0)) = ids [i1, i4, i5] := by decide +kernel

/-! ## 3 & 4. Open issues of a project, pages, and counts -/

def openNewest :=
  (issues.filter fun entity => entity "@state" == some ("open" : Value)).reverse

theorem sure_inP1 :
    (dir.sufficientIn kinds owned u0 inP1 issue (knownIn loading inP1)).Weaker
      (conditionFor loading inP1) :=
  Directory.sufficientIn_weaker_of_eq (by decide +kernel)

theorem read_inP1 (entities : List Query)
    (hof : ∀ entity ∈ entities, (knownIn loading inP1).Of entity) :
    Store.exact.read entities (conditionFor loading inP1) = entities.filter (check inP1) :=
  Directory.read_conditionIn_eq_visibleIn_of_weaker
    (known := knownIn loading inP1) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inP1 (by decide +kernel)
    (fun entity _ => Tests.test_eq_holds Tests.exact_exact (by decide) entity) hof

theorem read_open :
    Store.exact.read openNewest (conditionFor loading inP1) = openNewest.filter (check inP1) :=
  read_inP1 openNewest fun entity hmem =>
    of_issues _ rfl entity (List.mem_filter.mp (List.mem_reverse.mp hmem)).1

example (entity : Query) (hof : (knownIn loading inP1).Of entity) :
    dir.AllowsEntityIn kinds owned u0 inP1 issue loading (facts inP1) entity ↔
      (conditionFor loading inP1).Holds entity :=
  Directory.allowsEntityIn_iff_holds_conditionIn_of_weaker (known := knownIn loading inP1)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar sure_inP1 hof

example : (Store.exact.read openNewest (conditionFor loading inP1)).take 2 =
    Listing.limited (check inP1) 2 openNewest := Store.take_read_eq_limited read_open
example : Listing.page (check inP1) 0 6 openNewest ++ Listing.rest (check inP1) 6 openNewest =
    openNewest.filter (check inP1) := Listing.page_append_rest (Nat.zero_le 6)
example : (Store.exact.read openNewest (conditionFor loading inP1)).length =
    Listing.count (check inP1) openNewest := Store.length_read_eq_count read_open
example : Listing.count (check inP1) (noNot.read openNewest (conditionFor loading inP1)) =
    Listing.count (check inP1) openNewest :=
  Store.count_read keeps_noNot (by decide +kernel) (by decide +kernel)

example :
    ids openNewest = ids [i11, i10, i9, i8, i7, i6, i5, i4, i1] ∧
    openNewest.map (fun entity => entity "@created") =
      ([some 11, some 10, some 9, some 8, some 7, some 6, some 5, some 4, some 1] :
        List (Option Value)) := by decide

example :
    (∀ entity ∈ [i4, i5, i6, i8, i13, i14], dir.inForce kinds u0 inP1 issue entity = [o0]) ∧
    conditionFor loading inP1 =
      .and (.and (.equals "org_id" "o0") (.equals "project_id" "p1"))
        (.not (.equals "confidential" true)) ∧
    i6 "@confidential" = none ∧ check inP1 i6 = true ∧
    i8 "@confidential" = some "true" ∧ check inP1 i8 = true ∧
    ids (dir.visibleIn kinds owned u0 inP1 issue loading (facts inP1) openNewest) =
      ids [i8, i6, i4] ∧
    dir.sufficientIn kinds owned u0 inP1 issue (knownIn loading inP1) =
      .not (.equals "confidential" true) ∧
    ¬ (dir.pinnedEntity kinds owned u0 issue).Covered (knownIn loading inP1) ∧
    (∃ pattern ∈ (dir.pinnedEntity kinds owned u0 issue).grants,
      (knownIn loading inP1).left pattern = true ∧ (knownIn loading inP1).covers pattern = false ∧
        ("%assignee", (true : Value)) ∈ pattern ∧ ("@org_id", ("o1" : Value)) ∈ pattern) := by
  decide +kernel

example :
    ids (Listing.limited (check inP1) 2 openNewest) = ids [i8, i6] ∧
    ids (Listing.page (check inP1) 0 6 openNewest) = ids [i8, i6] ∧
    ids (Listing.rest (check inP1) 6 openNewest) = ids [i4] ∧
    Listing.count (check inP1) openNewest = 3 ∧
    (noNot.sent (conditionFor loading inP1)).simplify =
      .and (.equals "org_id" "o0") (.equals "project_id" "p1") ∧
    ids (noNot.read openNewest (conditionFor loading inP1)) = ids [i8, i6, i5, i4] ∧
    (noNot.read openNewest (conditionFor loading inP1)).length = 4 := by decide +kernel

/-! ## 5. Load one issue by id -/

example :
    ¬ kinds.Within (dir.withinContext inP0) issue i7 ∧
    ¬ dir.AllowsEntityIn kinds owned u0 inP0 issue loading (facts inP0) i7 ∧
    dir.inForce kinds u0 inO0 issue i7 = [o0] ∧
    dir.AllowsEntityIn kinds owned u0 inO0 issue loading (facts inO0) i7 ∧
    dir.conditionIn kinds owned u0 inP0 comment (knownIn loadingComment inP0) = .never := by
  decide +kernel

example (entity : Query) (hof : (knownIn loadingComment inP0).Of entity) :
    ¬ dir.AllowsEntityIn kinds owned u0 inP0 comment loadingComment (facts inP0) entity :=
  Directory.not_allowsEntityIn_of_never (known := knownIn loadingComment inP0)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (by decide +kernel) hof

/-! ## 6 & 7. Declared conditions across organisations and as a guest -/

def assignee : Declaration :=
  { name := "assignee", value := true, condition := .equals "assignee_id" "u0" }
def declaredFor (context : Scope) : Condition :=
  dir.declaredConditionIn kinds owned u0 context issue (knownIn loading context) [assignee]
def noOr : Store := Store.ofTests { or := false } Tests.exact
theorem keeps_noOr : noOr.Keeps := Store.keeps_ofTests_of_exact Tests.exact_exact

example : ∀ entity ∈ issues, assignee.Holds entity := by decide

example : dir.visibleIn kinds owned u0 [] issue loading (facts [])
      (Store.exact.read mine (declaredFor [])) =
    dir.visibleIn kinds owned u0 [] issue loading (facts []) mine :=
  Directory.visibleIn_read_declaredConditionIn (known := knownIn loading []) Store.keeps_exact
    (fun _ => Policy.definable_ownedBy) (by decide) (by decide) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (fun entity hmem => of_issues _ rfl entity (List.mem_filter.mp hmem).1) (by decide)

example : (noOr.readParts mine (declaredFor [])).filter (check []) = mine.filter (check []) :=
  Store.filter_readParts keeps_noOr (by decide +kernel) (by decide +kernel)

example : (Condition.oneOf "org_id" ["o0", "o1"]).Weaker (declaredFor []) := by
  have hsame : declaredFor [] =
      .or (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
        (.or (.and (.equals "org_id" "o0") (.not (.equals "confidential" true)))
          (.or (.and (.equals "public" true) (.equals "org_id" "o1"))
            (.and (.equals "org_id" "o1") (.equals "assignee_id" "u0")))) := by decide +kernel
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

example : (noOr.read mine (.oneOf "org_id" ["o0", "o1"])).filter (check []) =
    mine.filter (check []) :=
  Store.filter_read keeps_noOr (by decide) (by decide +kernel)

example : Listing.limited (check []) 2 (Store.exact.read mine.reverse (declaredFor [])) =
    Listing.limited (check []) 2 mine.reverse :=
  Store.limited_read Store.keeps_exact (by decide +kernel) (by decide +kernel)

example : Listing.count (check inO1) (Store.exact.read issues (declaredFor inO1)) =
    Listing.count (check inO1) issues :=
  Store.count_read Store.keeps_exact (by decide +kernel) (by decide +kernel)

example : (noOr.read issues (declaredFor inO1)).filter (check inO1) = issues.filter (check inO1) :=
  Store.filter_read keeps_noOr (by decide +kernel) (by decide +kernel)

example : (noOr.readParts issues (declaredFor inO1)).filter (check inO1) =
    issues.filter (check inO1) :=
  Store.filter_readParts keeps_noOr (by decide +kernel) (by decide +kernel)

example :
    declaredFor [] =
      .or (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
        (.or (.and (.equals "org_id" "o0") (.not (.equals "confidential" true)))
          (.or (.and (.equals "public" true) (.equals "org_id" "o1"))
            (.and (.equals "org_id" "o1") (.equals "assignee_id" "u0")))) ∧
    conditionFor loading [] =
      .or (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
        (.or (.and (.equals "org_id" "o0") (.not (.equals "confidential" true)))
          (.or (.and (.equals "public" true) (.equals "org_id" "o1"))
            (.equals "org_id" "o1"))) ∧
    ids (Store.exact.read mine (declaredFor [])) = ids [i1, i2, i7, i10, i12] ∧
    ids (dir.visibleIn kinds owned u0 [] issue loading (facts []) mine) = ids [i1, i2, i7, i10] ∧
    i12 "%assignee" = none ∧
    noOr.sent (declaredFor []) = .always ∧
    (declaredFor []).parts =
      [.and (.equals "org_id" "o0") (.equals "project_id" "p0"),
       .and (.equals "org_id" "o0") (.not (.equals "confidential" true)),
       .and (.equals "public" true) (.equals "org_id" "o1"),
       .and (.equals "org_id" "o1") (.equals "assignee_id" "u0")] ∧
    ids (noOr.readParts mine (declaredFor [])) = ids [i1, i2, i7, i10, i12] := by decide +kernel

example :
    (Condition.oneOf "org_id" ["o0", "o1"]).fits noOr.abilities = true ∧
    ids (noOr.read mine (.oneOf "org_id" ["o0", "o1"])) = ids mine ∧
    ids ((Store.exact.read mine.reverse (declaredFor [])).take 2) = ids [i12, i10] ∧
    ids (((Store.exact.read mine.reverse (declaredFor [])).take 2).filter (check [])) = ids [i10] ∧
    ids (Listing.limited (check []) 2 mine.reverse) = ids [i10, i7] := by decide +kernel

example :
    (∀ entity ∈ [i9, i10, i11, i12], dir.inForce kinds u0 inO1 issue entity = [g1]) ∧
    declaredFor inO1 =
      .and (.equals "org_id" "o1") (.or (.equals "public" true) (.equals "assignee_id" "u0")) ∧
    conditionFor loading inO1 = .equals "org_id" "o1" ∧
    ids (Store.exact.read issues (declaredFor inO1)) = ids [i9, i10, i12] ∧
    ids (dir.visibleIn kinds owned u0 inO1 issue loading (facts inO1) issues) = ids [i9, i10] ∧
    (Store.exact.read issues (declaredFor inO1)).length = 3 ∧
    Listing.count (check inO1) issues = 2 ∧
    (declaredFor inO1).parts =
      [.and (.equals "org_id" "o1") (.equals "public" true),
       .and (.equals "org_id" "o1") (.equals "assignee_id" "u0")] ∧
    noOr.sent (declaredFor inO1) = .and (.equals "org_id" "o1") .always ∧
    (declaredFor inO1).shared = noOr.sent (declaredFor inO1) ∧
    ids (noOr.read issues (declaredFor inO1)) = ids [i9, i10, i11, i12] ∧
    ids (noOr.readParts issues (declaredFor inO1)) = ids [i9, i10, i12] := by decide +kernel

/-! ## 8. A list that a derived value decides -/

def storedWatching (actor : Actor) : Option StoredPolicy :=
  if actor = o0 then
    some [([[("sys", "entity"), ("cmd", "load"), ("name", "issue")]],
            [[("@confidential", (true : Value))]]),
          ([[("sys", "entity"), ("cmd", "load"), ("name", "issue"),
              ("%watcher", (true : Value))]], [])]
  else stored actor

def ownedWatching : Actor → Policy := Policy.ownedBy storedWatching u0.id
def watched : Declaration :=
  { name := "watcher", value := true, condition := .equals "watched" true }

example : ∀ entity ∈ issues, watched.Holds entity := by decide

example : dir.visibleIn kinds ownedWatching u0 inP1 issue loading (facts inP1)
      (Store.exact.read issues
        (dir.declaredConditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1)
          [watched])) =
    dir.visibleIn kinds ownedWatching u0 inP1 issue loading (facts inP1) issues :=
  Directory.visibleIn_read_declaredConditionIn (known := knownIn loading inP1)
    Store.keeps_exact (fun _ => Policy.definable_ownedBy) (by decide) (by decide)
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (of_issues _ rfl) (by decide)

example :
    dir.conditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1) =
      .and (.equals "org_id" "o0") (.equals "project_id" "p1") ∧
    dir.conditionIn kinds ownedWatching u0 inO0 issue (knownIn loading inO0) =
      .equals "org_id" "o0" ∧
    ids (Store.exact.read issues
      (dir.conditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1))) =
      ids [i4, i5, i6, i8, i13, i14] ∧
    ids (dir.visibleIn kinds ownedWatching u0 inP1 issue loading (facts inP1) issues) =
      ids [i4, i6, i8, i13] ∧
    dir.declaredConditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1) [watched] =
      .and (.and (.equals "org_id" "o0") (.equals "project_id" "p1"))
        (.or (.not (.equals "confidential" true)) (.equals "watched" true)) ∧
    ids (Store.exact.read issues
      (dir.declaredConditionIn kinds ownedWatching u0 inP1 issue (knownIn loading inP1)
        [watched])) = ids [i4, i6, i8, i13, i14] := by decide +kernel

/-! ## 9. Change the assignee, and move an issue -/

def openProject : String × List (String × Value) := ("project", [("archived", false)])
def archivedProject : String × List (String × Value) := ("project", [("archived", true)])
def withProject (record : String × List (String × Value)) (fields : List (String × Value)) :
    Query :=
  queryOf (checkedFacts fields [record] [])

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

def noPolicies (_ : Value) : Option Scope := none
def moveToP3 : Save :=
  .update (withProject openProject fields3) (withProject openProject movedToP3)

def storedSaving (actor : Actor) : Option StoredPolicy :=
  if actor = o0 then
    some [([[("sys", "entity"), ("cmd", "load"), ("name", "issue")]],
            [[("@confidential", (true : Value))]]),
          ([[("sys", "entity"), ("cmd", "save"), ("name", "issue")]], [])]
  else stored actor

def ownedSaving : Actor → Policy := Policy.ownedBy storedSaving u0.id

private abbrev maySave (pol : Actor → Policy) (ctx : Scope) (op : Save) : Prop :=
  dir.AllowsSave kinds pol noLimits noPolicies asU0 ctx issue saving (facts ctx) op

example (before after : Query)
    (hof : ∀ entity ∈ (EntityOperation.update before after).entities,
      (knownOnce saving inP0 [openProject]).Of entity) :
    dir.AllowsOperationIn kinds owned u0 inP0 issue saving (facts inP0)
        (.update before after) ↔
      ∀ entity ∈ (EntityOperation.update before after).entities,
        kinds.Within (dir.withinContext inP0) issue entity :=
  Directory.allowsOperationIn_iff_within_of_always
    (known := knownOnce saving inP0 [openProject]) (placedChosen _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar (by decide +kernel) hof

example :
    records ⟨"project", "p3"⟩ = none ∧
    maySave owned inP0 (.update (withProject openProject fields3)
      (withProject openProject reassigned)) ∧
    dir.sufficientIn kinds owned u0 inP0 issue (knownOnce saving inP0 [openProject]) = .always ∧
    ¬ kinds.Within (dir.withinContext inP0) issue (withProject openProject movedToP1) ∧
    ¬ maySave owned inP0 (.update (withProject openProject fields3)
      (withProject openProject movedToP1)) ∧
    kinds.Within (dir.withinContext inO0) issue (withProject openProject movedToP1) ∧
    dir.inForce kinds u0 inO0 issue (withProject openProject fields3) = [t0, o0] ∧
    dir.inForce kinds u0 inO0 issue (withProject openProject movedToP1) = [o0] ∧
    dir.AllowsEntityIn kinds owned u0 inO0 issue saving (facts inO0)
      (withProject openProject fields3) ∧
    ¬ dir.AllowsEntityIn kinds owned u0 inO0 issue saving (facts inO0)
      (withProject openProject movedToP1) ∧
    ¬ maySave owned inO0 (.update (withProject openProject fields3)
      (withProject openProject movedToP1)) := by decide +kernel

example :
    ¬ kinds.Within (dir.withinContext inP0) issue (withProject openProject movedToP3) ∧
    ¬ dir.AllowsEntityIn kinds owned u0 inO0 issue saving (facts inO0)
      (withProject openProject movedToP3) ∧
    ¬ dir.Complete kinds issue (dir.toStore kinds u0 inO0 issue moveToP3) ∧
    ¬ dir.AllowsOperationPlaced kinds owned noLimits asU0 inO0 issue saving (facts inO0)
      (dir.operation kinds u0 inO0 issue moveToP3) ∧
    ¬ maySave owned inO0 moveToP3 ∧
    maySave ownedSaving inO0 (.update (withProject openProject fields3)
      (withProject openProject movedToP1)) ∧
    dir.AllowsOperationIn kinds ownedSaving u0 inO0 issue saving (facts inO0)
      (dir.operation kinds u0 inO0 issue moveToP3) ∧
    ¬ dir.AllowsOperationPlaced kinds ownedSaving noLimits asU0 inO0 issue saving (facts inO0)
      (dir.operation kinds u0 inO0 issue moveToP3) := by decide +kernel

example :
    (⟨"project", "p3"⟩ : Actor) ∈
      dir.entityPlaces kinds issue (dir.toStore kinds u0 inO0 issue moveToP3) ∧
    dir.scope ⟨"project", "p3"⟩ = none ∧
    (∃ bound ∈ dir.entityBounds kinds noLimits asU0 inO0 issue
      (dir.toStore kinds u0 inO0 issue moveToP3),
      ¬ bound.AllowsEntity saving (facts inO0) (dir.toStore kinds u0 inO0 issue moveToP3)) ∧
    kinds.NamedFromAbove issue noPolicies (dir.toStore kinds u0 inO0 issue moveToP3) ∧
    dir.SameEntity kinds u0 inO0 issue moveToP3 ∧
    ¬ kinds.StarRecord issue (dir.toStore kinds u0 inO0 issue moveToP3) ∧
    ¬ maySave ownedSaving inO0 moveToP3 ∧
    ¬ maySave owned inP0 (.update (withProject archivedProject fields3)
      (withProject archivedProject reassigned)) ∧
    dir.conditionIn kinds owned u0 inP0 issue (knownOnce saving inP0 [archivedProject]) =
      .never := by decide +kernel

/-! ## 10 & 11. Remove every closed issue, and run the project report -/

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

def storedWith (record : String × List (String × Value)) : List Query :=
  [fields1, fields2, fields3].map (withProject record) ++ [withProject openProject fields13]

def closed (entity : Query) : Bool := entity "@state" == some ("closed" : Value)
def mayRemove (entity : Query) : Bool :=
  decide (dir.AllowsEntityIn kinds owned u0 inP0 issue removing (facts inP0) entity)

example : ∀ pair ∈ (storedWith openProject).zip [i1, i2, i3, i13],
    ∀ key ∈ ["@id", "@org_id", "@project_id", "@reporter_id", "@assignee_id", "@state",
      "@confidential", "@watched", "@created"], pair.1 key = pair.2 key := by decide

example : (Store.exact.read ((storedWith openProject).filter closed)
      (conditionFor removing inP0)).filter mayRemove =
    Listing.removed closed mayRemove (storedWith openProject) :=
  Store.filter_read_eq_removed Store.keeps_exact (by decide +kernel) (by decide +kernel)

example : (Store.exact.read ((storedWith archivedProject).filter closed)
      (conditionFor removing inP0)).filter mayRemove =
    Listing.removed closed mayRemove (storedWith archivedProject) :=
  Store.filter_read_eq_removed Store.keeps_exact (by decide +kernel) (by decide +kernel)

example (entity : Query) (hof : (knownOnce removing inP0 [archivedProject]).Of entity) :
    ¬ dir.AllowsEntityIn kinds owned u0 inP0 issue removing (facts inP0) entity :=
  Directory.not_allowsEntityIn_of_never (known := knownOnce removing inP0 [archivedProject])
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (by decide +kernel) hof

example (entity : Query) (hof : (knownOnce removing inP0 [openProject]).Of entity) :
    dir.AllowsEntityIn kinds owned u0 inP0 issue removing (facts inP0) entity ↔
      (dir.conditionIn kinds owned u0 inP0 issue
        (knownOnce removing inP0 [openProject])).Holds entity :=
  Directory.allowsEntityIn_iff_holds_conditionIn (known := knownOnce removing inP0 [openProject])
    (placedChosen _) (Kinds.statesNoField_requestFacts (by decide) _ _) noStar
    (by decide +kernel) hof

example : ∀ fields ∈ [fields1, fields2, fields3],
    (knownOnce removing inP0 [openProject]).Of (withProject openProject fields) := by
  intro fields hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;>
    exact Known.of_checkedFacts (by decide) (fun _ hmem => hmem) (by decide)

example :
    ids (Listing.removed closed mayRemove (storedWith openProject)) = ids [i2, i3] ∧
    ids (Listing.kept closed mayRemove (storedWith openProject)) = ids [i1, i13] ∧
    conditionFor removing inP0 =
      .and (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
        (.equals "state" "closed") ∧
    dir.sufficientIn kinds owned u0 inP0 issue (knownIn removing inP0) = .never ∧
    ids (Store.exact.read ((storedWith archivedProject).filter closed)
      (conditionFor removing inP0)) = ids [i2, i3] ∧
    ids (Listing.removed closed mayRemove (storedWith archivedProject)) = [] ∧
    dir.conditionIn kinds owned u0 inP0 issue (knownOnce removing inP0 [archivedProject]) =
      .never ∧
    dir.conditionIn kinds owned u0 inP0 issue (knownOnce removing inP0 [openProject]) =
      .and (.and (.equals "org_id" "o0") (.equals "project_id" "p0"))
        (.equals "state" "closed") ∧
    (dir.pinnedEntity kinds owned u0 issue).Covered (knownOnce removing inP0 [openProject]) := by
  decide +kernel

example :
    dir.AllowsMessageIn kinds owned u0 inP0 report (facts inP0) ∧
    dir.completed [("project", "p0")] = ([("project", "p0"), ("org", "o0")] : Scope) ∧
    dir.AllowsMessageIn kinds owned u0 [("project", "p0")] report (facts [("project", "p0")]) ∧
    dir.inForceMessage u0 inP0 = [u0, t0, o0] ∧
    dir.inForceMessage u0 inO0 = [u0, o0] ∧
    dir.inForceMessage u0 inO1 = [u0, g1] ∧
    ¬ dir.AllowsMessageIn kinds owned u0 inO0 report (facts inO0) ∧
    ¬ dir.AllowsMessageIn kinds owned u0 inO1 report (facts inO1) := by decide +kernel

end SenecaAccess.TrackerExamples
