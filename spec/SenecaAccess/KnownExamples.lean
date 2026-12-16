import SenecaAccess.Known
import SenecaAccess.BoundsExamples
import SenecaAccess.ConditionExamples
import SenecaAccess.KeyedExamples
import SenecaAccess.PinnedExamples

/-!
# Worked examples: the policy's condition

Uses `ConditionExamples`, `ContextExamples`, `BoundsExamples`, `KeyedExamples`,
and `PinnedExamples` to check `Known.factOf`, pattern/policy conditions,
simplification, `Covered`, smallest-condition counterexamples, context/bounded
conditions, keyed plans, and `Known.ofPassed`.
-/

namespace SenecaAccess.KnownExamples

open Patrun ContextExamples ConditionExamples

/-! ## What each key reads, and the condition of a pattern -/

def actorFacts := queryOf [("$org", "acme"), ("@actor.plan", "team")]
def known : Known :=
  { message := loading, actor := actorFacts, records := queryOf [], passed := [] }
def projectFacts := queryOf [("@project.", true), ("@project.state", "open")]
def knownProject : Known :=
  { message := loading, actor := actorFacts, records := projectFacts, passed := ["project"] }

example :
    known.factOf "cmd" = .known ∧
    known.factOf "$org" = .known ∧
    known.factOf "$project" = .known ∧
    known.factOf "@actor.plan" = .known ∧
    known.factOf "@actor.team" = .known ∧
    known.factOf "@status" = .field "status" ∧
    known.factOf "%assignee" = .unread ∧
    known.factOf "@project.state" = .unread ∧
    knownProject.factOf "@project.state" = .known ∧
    knownProject.query "@project.state" = some "open" ∧
    knownProject.factOf "@org.plan" = .unread ∧
    known.granted false [("cmd", "save"), ("@status", "open")] = .never ∧
    known.granted false [("cmd", "load"), ("@status", "open")] =
      .and (.equals "status" "open") .always ∧
    known.granted false [("cmd", "load"), ("@status", star)] =
      .and (.present "status") .always ∧
    known.granted false [("@actor.plan", "team"), ("@status", "open")] =
      .and (.equals "status" "open") .always ∧
    known.granted false [("@actor.plan", "free"), ("@status", "open")] = .never ∧
    known.granted false [("cmd", "load"), ("%assignee", true)] = .always ∧
    known.granted true [("cmd", "load"), ("%assignee", true)] = .never ∧
    known.granted false [("@project.state", "open"), ("@status", "open")] =
      .and (.equals "status" "open") .always ∧
    knownProject.granted false [("@project.state", "open"), ("@status", "open")] =
      .and (.equals "status" "open") .always ∧
    knownProject.granted false [("@project.state", "archived"), ("@status", "open")] = .never ∧
    known.granted true [("@project.state", "open"), ("@status", "open")] = .never ∧
    knownProject.granted true [("@project.state", "open"), ("@status", "open")] =
      .and (.equals "status" "open") .always ∧
    known.excluded false [("@status", "closed")] =
      .not (.and (.equals "status" "closed") .always) ∧
    known.excluded false [("$org", "initech"), ("@status", "closed")] = .always ∧
    known.excluded false [("$project", "api"), ("@status", "closed")] =
      .not (.and (.equals "status" "closed") .always) ∧
    known.granted false [("$project", "api"), ("@status", "closed")] = .never ∧
    known.excluded false [("@status", "closed"), ("%late", true)] = .always ∧
    known.excluded true [("@status", "closed"), ("%late", true)] =
      .not (.and (.equals "status" "closed") .always) := by decide

/-! ## The condition of a policy, and the three outcomes -/

def plain : Known := { message := loading, actor := facts, records := queryOf [], passed := [] }
def plainSaving : Known :=
  { message := saving, actor := facts, records := queryOf [], passed := [] }

theorem of_issues (known : Known) (hpassed : known.passed = []) :
    ∀ entity ∈ issues, known.Of entity := by
  intro entity hmem
  simp only [issues, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> exact Known.of_queryOf hpassed (by decide)

def loadsAll : Policy := Policy.grant [[("cmd", "load")]]
def openUnlessOpen : Policy :=
  (Policy.grant [[("cmd", "load"), ("@status", "open")]]).excluding [[("@status", "open")]]

theorem folded_openUnlessOpen : (openUnlessOpen.condition plain).simplify =
    .and (.equals "status" "open") (.not (.equals "status" "open")) := by decide

def assigned : Policy :=
  Policy.grant [[("cmd", "load"), ("%assignee", true)], [("cmd", "load"), ("@status", "open")]]
def mine := queryOf [("@id", "i6"), ("@status", "closed"), ("%assignee", true)]

example : (triage.condition plain).simplify.Settled := Condition.settled_simplify _
example : triage.visible saving facts issues = [] :=
  Policy.visible_eq_nil_of_never (known := plainSaving) (by decide) (of_issues _ rfl)
example : loadsAll.visible loading facts issues = issues :=
  Policy.visible_eq_self_of_always (known := plain) (by decide) (of_issues _ rfl)

example (entity : Query) : ¬ (openUnlessOpen.condition plain).simplify.Holds entity := by
  rw [folded_openUnlessOpen]
  intro hboth
  exact Condition.holds_not_iff.mp (Condition.holds_and_iff.mp hboth).2
    (Condition.holds_and_iff.mp hboth).1

example : ¬ triage.AllowsOperation saving facts (.update openIssue closedIssue) :=
  Policy.not_allowsOperation_of_never (known := plainSaving) (by decide) fun entity hmem => by
    simp only [EntityOperation.entities, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact Known.of_queryOf rfl (by decide)

example : loadsAll.AllowsOperation loading facts (.load closedIssue) :=
  Policy.allowsOperation_of_always (known := plain) (by decide) fun entity hmem => by
    simp only [EntityOperation.entities, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [hmem]; exact Known.of_queryOf rfl (by decide)

example : triage.visible loading facts (noOr.read issues (triage.condition plain)) =
    triage.visible loading facts issues :=
  Policy.visible_read_condition (known := plain) keeps_noOr (by decide) (of_issues _ rfl)
example : triage.visible loading facts (noOr.read issues (triage.condition plain).simplify) =
    triage.visible loading facts issues :=
  Policy.visible_read_simplify (known := plain) keeps_noOr (by decide) (of_issues _ rfl)
example : Store.exact.read issues (triage.condition plain) = triage.visible loading facts issues :=
  Policy.read_condition_eq_visible (known := plain) (by decide) (by decide) (by decide)
    (of_issues _ rfl)

example :
    triage.condition plain =
      .and (.or .always .never)
        (.and (.not (.and (.equals "status" "closed") .always)) .always) ∧
    (triage.condition plain).simplify = .not (.equals "status" "closed") ∧
    (triage.condition plain).simplify.Plain ∧
    (triage.condition plainSaving).simplify = .never ∧
    (loadsAll.sufficient plain).simplify = .always ∧
    Store.exact.read issues (openUnlessOpen.condition plain).simplify = [] ∧
    triage.Covered plain ∧
    ids (Store.exact.read issues (triage.condition plain)) =
      ids [openIssue, otherIssue, bareIssue] ∧
    (assigned.condition plain).simplify = .always ∧
    (assigned.sufficient plain).simplify = .equals "status" "open" ∧
    ¬ assigned.Covered plain ∧
    assigned.AllowsEntity loading facts mine ∧
    ¬ (assigned.sufficient plain).Holds mine ∧
    (assigned.condition plain).Holds mine := by decide

/-! ## The smallest condition -/

example (other : Condition) (hnamed : other.WellNamed)
    (hsound : other.Sound fun entity =>
      plain.Of entity ∧ triage.AllowsEntity loading facts entity) :
    other.Weaker (triage.condition plain) :=
  Policy.weaker_condition_of_sound (known := plain) (by decide) (by decide) hnamed hsound

def twice : Policy := Policy.grant [[("cmd", "load"), ("%team", "a"), ("%team", "b")]]

theorem never_sound_twice :
    Condition.never.Sound fun entity =>
      plain.Of entity ∧ twice.AllowsEntity loading facts entity := by
  rintro entity ⟨_, pattern, hmem, hmatch⟩
  obtain rfl : pattern = ([("cmd", "load"), ("%team", "a"), ("%team", "b")] : Pattern) := by
    simpa using hmem
  obtain ⟨first, hfirst, hone⟩ := hmatch ("%team", "a") (by simp)
  obtain ⟨second, hsecond, htwo⟩ := hmatch ("%team", "b") (by simp)
  rw [hfirst] at hsecond; cases hsecond
  rcases hone with hone | hone
  · exact absurd hone (by decide)
  · rcases htwo with htwo | htwo
    · exact absurd htwo (by decide)
    · exact absurd (hone.trans htwo.symm) (by decide)

def unlessLate : Policy :=
  (Policy.grant [[("cmd", "load")]]).excluding [[("@status", "closed"), ("%late", star)]]

theorem notClosed_sound_unlessLate :
    notClosed.Sound fun entity =>
      plain.Of entity ∧ unlessLate.AllowsEntity loading facts entity := by
  rintro entity ⟨_, _, hclear⟩
  apply Condition.holds_not_iff.mpr
  intro hclosed
  have hstatus : entity "@status" = some "closed" := Condition.holds_equals_iff.mp hclosed
  apply hclear
  refine ⟨_, List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩, fun pair hpair => ?_⟩
  obtain ⟨hmem, hleft⟩ := mem_answerable_iff.mp hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨"closed", by rw [gather_of_stored (by decide)]; exact hstatus, .inr rfl⟩
  · have hsource : sourceOf "%late" = .derived := by decide
    unfold leftOut at hleft
    simp only [hsource, Bool.and_true] at hleft
    cases hvalue : gather loading facts entity "%late" with
    | none => simp [hvalue] at hleft
    | some value => exact ⟨value, rfl, .inl rfl⟩

example : ¬ Condition.never.Weaker (twice.condition plain) :=
  fun hweaker => Condition.not_holds_never (hweaker openIssue (by decide))
example : ¬ notClosed.Weaker (unlessLate.condition plain) :=
  fun hweaker => absurd (hweaker closedIssue (by decide)) (by decide)

example :
    ¬ twice.KeyedOnce ∧
    (twice.condition plain).simplify = .always ∧
    plain.bites [("@status", "closed"), ("%late", star)] = true ∧
    plain.covers [("@status", "closed"), ("%late", star)] = false ∧
    (unlessLate.condition plain).simplify = .always := by decide

/-! ## A request in a context -/

def knownIn (message : Query) (context : Scope) : Known :=
  { message := message, actor := PinnedExamples.facts alice context, records := queryOf [],
    passed := [] }

private abbrev condIn (msg : Query) (ctx : Scope) : Condition :=
  dir.conditionIn kinds forAlice alice ctx issue (knownIn msg ctx)

theorem noExclusions : (dir.pinnedEntity kinds forAlice alice issue).exclusions = [] := by
  decide +kernel

example :
    condIn loading [("org", "acme")] = .equals "org_id" "acme" ∧
    condIn loading [] = .or (.equals "org_id" "acme") (.equals "org_id" "initech") ∧
    condIn saving [("org", "acme")] =
      .and (.equals "org_id" "acme") (.equals "project_id" "website") ∧
    condIn saving [("project", "website")] =
      .and (.equals "project_id" "website") (.equals "org_id" "acme") ∧
    condIn saving [("project", "api")] = .never ∧
    condIn removing [("org", "acme")] = .never ∧
    condIn removing [("org", "acme"), ("duty", "acme-on-call")] = .equals "org_id" "acme" ∧
    dir.sufficientIn kinds forAlice alice [("org", "acme")] issue
      (knownIn loading [("org", "acme")]) = .always ∧
    ids (noOr.read issues (condIn loading [("org", "acme")])) =
      ids [openIssue, closedIssue, bareIssue] := by decide +kernel

example (entity : Query) (hof : (knownIn saving [("project", "api")]).Of entity) :
    ¬ dir.AllowsEntityIn kinds forAlice alice [("project", "api")] issue saving
      (PinnedExamples.facts alice [("project", "api")]) entity :=
  Directory.not_allowsEntityIn_of_never (known := knownIn saving [("project", "api")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) hof

example : dir.visibleIn kinds forAlice alice [("org", "acme")] issue removing
    (PinnedExamples.facts alice [("org", "acme")]) issues = [] :=
  Directory.visibleIn_eq_nil_of_never (known := knownIn removing [("org", "acme")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) (of_issues _ rfl)

example (entity : Query) (hof : (knownIn loading [("org", "acme")]).Of entity) :
    dir.AllowsEntityIn kinds forAlice alice [("org", "acme")] issue loading
        (PinnedExamples.facts alice [("org", "acme")]) entity ↔
      kinds.Within (dir.withinContext [("org", "acme")]) issue entity :=
  Directory.allowsEntityIn_iff_within_of_always (known := knownIn loading [("org", "acme")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) hof

example : dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading
      (PinnedExamples.facts alice [("org", "acme")])
      (noOr.read issues (condIn loading [("org", "acme")])) =
    dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading
      (PinnedExamples.facts alice [("org", "acme")]) issues :=
  Directory.visibleIn_read_conditionIn (known := knownIn loading [("org", "acme")]) keeps_noOr
    (fun _ => Policy.definable_ownedBy) (by decide) (PinnedExamples.placedChosen alice _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) PinnedExamples.noStar (of_issues _ rfl)

example (context : Scope) (message : Query) (other : Condition) (hnamed : other.WellNamed)
    (hsound : other.Sound fun entity => (knownIn message context).Of entity ∧
      dir.AllowsEntityIn kinds forAlice alice context issue message
        (PinnedExamples.facts alice context) entity) :
    other.Weaker (condIn message context) :=
  Directory.weaker_conditionIn_of_sound (known := knownIn message context)
    (fun _ => Policy.definable_ownedBy) (by decide) (PinnedExamples.placedChosen alice context)
    (Kinds.statesNoField_requestFacts (by decide) _ _) PinnedExamples.noStar
    (fun pattern hmem => by rw [noExclusions] at hmem; cases hmem) hnamed hsound

/-! ## An operation, and the guard list and the bounds -/

theorem of_update (known : Known) (hpassed : known.passed = []) :
    ∀ entity ∈ (EntityOperation.update openIssue closedIssue).entities, known.Of entity := by
  intro entity hmem
  simp only [EntityOperation.entities, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> exact Known.of_queryOf hpassed (by decide)

example : ¬ dir.AllowsOperationIn kinds forAlice alice [("project", "api")] issue saving
    (PinnedExamples.facts alice [("project", "api")]) (.update openIssue closedIssue) :=
  Directory.not_allowsOperationIn_of_never (known := knownIn saving [("project", "api")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) (of_update _ rfl)

example : dir.AllowsOperationIn kinds forAlice alice [("project", "website")] issue saving
      (PinnedExamples.facts alice [("project", "website")]) (.update openIssue closedIssue) ↔
    ∀ entity ∈ (EntityOperation.update openIssue closedIssue).entities,
      kinds.Within (dir.withinContext [("project", "website")]) issue entity :=
  Directory.allowsOperationIn_iff_within_of_always
    (known := knownIn saving [("project", "website")]) (PinnedExamples.placedChosen alice _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) PinnedExamples.noStar
    (by decide +kernel) (of_update _ rfl)

example (entity : Query) (hof : (knownIn saving [("project", "api")]).Of entity) :
    ¬ dir.AllowsEntityBounded kinds forAlice BoundsExamples.limits BoundsExamples.asAlice
      [("project", "api")] issue saving (PinnedExamples.facts alice [("project", "api")])
      entity :=
  Directory.not_allowsEntityBounded_of_never (known := knownIn saving [("project", "api")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) hof

example (entity : Query) (hof : (knownIn saving [("project", "website")]).Of entity) :
    dir.AllowsEntityBounded kinds forAlice BoundsExamples.limits BoundsExamples.asAlice
        [("project", "website")] issue saving
        (PinnedExamples.facts alice [("project", "website")]) entity ↔
      kinds.Within (dir.withinContext [("project", "website")]) issue entity ∧
        ∀ bound ∈ dir.entityBounds kinds BoundsExamples.limits BoundsExamples.asAlice
            [("project", "website")] issue entity,
          bound.AllowsEntity saving (PinnedExamples.facts alice [("project", "website")])
            entity :=
  Directory.allowsEntityBounded_iff_within_of_always
    (known := knownIn saving [("project", "website")]) (PinnedExamples.placedChosen alice _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) PinnedExamples.noStar
    (by decide +kernel) hof

example :
    dir.sufficientIn kinds forAlice alice [("project", "website")] issue
      (knownIn saving [("project", "website")]) = .always ∧
    kinds.Within (dir.withinContext [("project", "website")]) issue websiteIssue ∧
    ¬ dir.AllowsEntityBounded kinds forAlice BoundsExamples.limits BoundsExamples.asAlice
      [("project", "website")] issue saving
      (PinnedExamples.facts alice [("project", "website")]) websiteIssue := by decide +kernel

/-! ## A store that reads by key -/

def checkIn (context : Scope) (entity : Query) : Bool :=
  decide (dir.AllowsEntityIn kinds forAlice alice context issue loading
    (PinnedExamples.facts alice context) entity)

def knownBob : Known :=
  { message := loading, actor := PinnedExamples.facts bob [], records := queryOf [],
    passed := [] }

example :
    (condIn loading [("org", "acme")]).parts = [.equals "org_id" "acme"] ∧
    (KeyedExamples.keys.list Store.exact KeyedExamples.issues
      (condIn loading [("org", "acme")]).parts (checkIn [("org", "acme")])).map ids =
      some (ids [KeyedExamples.assigned, KeyedExamples.closed, KeyedExamples.spare]) ∧
    (KeyedExamples.keys.list Store.exact KeyedExamples.issues
      (condIn loading []).parts (checkIn [])).map ids = some (ids KeyedExamples.issues) ∧
    dir.conditionIn kinds forBob bob [] issue knownBob = .always ∧
    KeyedExamples.keys.list Store.exact KeyedExamples.issues
      (dir.conditionIn kinds forBob bob [] issue knownBob).parts
      (fun entity => decide (dir.AllowsEntityIn kinds forBob bob [] issue loading
        (PinnedExamples.facts bob []) entity)) = none := by decide +kernel

example (answer : List Query)
    (hlist : KeyedExamples.keys.list Store.exact KeyedExamples.issues
      (condIn loading [("org", "acme")]).parts (checkIn [("org", "acme")]) = some answer) :
    answer = dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading
      (PinnedExamples.facts alice [("org", "acme")]) KeyedExamples.issues :=
  Directory.list_conditionIn_eq_some (known := knownIn loading [("org", "acme")])
    Store.keeps_exact (fun _ => Policy.definable_ownedBy) (by decide)
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide)
    (fun entity hmem => by
      simp only [KeyedExamples.issues, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> exact Known.of_queryOf rfl (by decide))
    hlist

/-! ## As the check is passed names -/

def openProject : Policy :=
  Policy.grant [[("cmd", "load"), ("@project.state", "open"), ("@status", "open")]]
def openRecord : String × List (String × Value) := ("project", [("state", "open")])
def archivedRecord : String × List (String × Value) := ("project", [("state", "archived")])
def openFields : List (String × Value) := [("id", "i1"), ("status", "open")]
def closedFields : List (String × Value) := [("id", "i2"), ("status", "closed")]
def strayIssue := queryOf (checkedFacts openFields [openRecord] [])
def teamPlan : Policy := Policy.grant [[("cmd", "load"), ("@actor.plan", "team")]]

example : (openProject.condition (Known.ofPassed loading [] [] [openRecord])).Holds
    (queryOf (entityFacts openFields)) :=
  Policy.holds_condition_of_check (records := [openRecord]) (derived := []) (by decide)
    (fun _ hmem => hmem) (by decide) (by decide)

example : openProject.check loading [] [] openFields [archivedRecord] [] = .ok false :=
  Policy.check_eq_false_of_never (once := [archivedRecord]) (by decide) (by decide)
    (fun _ hmem => hmem) (by decide)

example : ¬ (Known.ofPassed loading [] [] [archivedRecord]).Of strayIssue :=
  fun hof => absurd (hof "@project.state" "project" (by decide) (by decide)) (by decide)

example : teamPlan.check loading [] [("plan", "team")] closedFields [] [] = .ok true :=
  Policy.check_eq_true_of_always (once := []) (by decide) (by decide)
    (fun _ hmem => absurd hmem List.not_mem_nil) (by decide)

example :
    (openProject.condition (Known.ofPassed loading [] [] [openRecord])).simplify =
      .equals "status" "open" ∧
    openProject.Covered (Known.ofPassed loading [] [] [openRecord]) ∧
    openProject.check loading [] [] openFields [openRecord] [] = .ok true ∧
    (openProject.condition (Known.ofPassed loading [] [] [archivedRecord])).simplify = .never ∧
    openProject.AllowsEntity loading (queryOf (requestFacts [] [])) strayIssue ∧
    ids (openProject.visible loading (queryOf (requestFacts [] [])) [strayIssue]) =
      ([some "i1"] : List (Option Value)) ∧
    Store.exact.read [strayIssue]
      (openProject.condition (Known.ofPassed loading [] [] [archivedRecord])).simplify = [] ∧
    (openProject.condition (Known.ofPassed loading [] [] [])).simplify =
      .equals "status" "open" ∧
    ¬ openProject.Covered (Known.ofPassed loading [] [] []) ∧
    (openProject.sufficient (Known.ofPassed loading [] [] [])).simplify = .never ∧
    (teamPlan.sufficient (Known.ofPassed loading [] [("plan", "team")] [])).simplify = .always ∧
    (teamPlan.condition (Known.ofPassed loading [] [("plan", "free")] [])).simplify = .never := by
  decide

end SenecaAccess.KnownExamples
