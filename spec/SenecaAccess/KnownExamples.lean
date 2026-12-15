import SenecaAccess.Known
import SenecaAccess.BoundsExamples
import SenecaAccess.ConditionExamples
import SenecaAccess.KeyedExamples
import SenecaAccess.PinnedExamples

/-!
# Worked examples: the policy's condition

The four issues of `SenecaAccess/ConditionExamples.lean`, and the
organisations, projects and users of `SenecaAccess/ContextExamples.lean`,
with the bounds of `SenecaAccess/BoundsExamples.lean`. The examples show
what each key reads before the store is read, the condition of a pattern and
of a policy, the three outcomes, the two policies for which the policy's
condition is not the smallest, the condition of a request in a context, the
answers before a read for an operation and with the bounds, a store that
reads by key, and the check that is passed names. The build checks every
example, so it fails if any of them is false. Most are proofs by `decide` or
by `decide +kernel`, and the others apply a theorem or are proved in full.
-/

namespace SenecaAccess.KnownExamples

open Patrun ContextExamples ConditionExamples

/-! ## What each key reads -/

/-- The facts about a request: a system value, and a field of the actor's
record. -/
def actorFacts := queryOf [("$org", "acme"), ("@actor.plan", "team")]

/-- What is known of a load with those facts. No record is passed once for
the whole request. -/
def known : Known :=
  { message := loading, actor := actorFacts, records := queryOf [], passed := [] }

/-- A key of the message and a system value are known. So is a field of the
actor's record, whether the record has it or not. -/
example : known.factOf "cmd" = .known := by decide
example : known.factOf "$org" = .known := by decide
example : known.factOf "$project" = .known := by decide
example : known.factOf "@actor.plan" = .known := by decide
example : known.factOf "@actor.team" = .known := by decide

/-- A field of the entity itself is a field, which a store can test. -/
example : known.factOf "@status" = .field "status" := by decide

/-- A derived value is unread, and so is a field of a record that is passed
with one entity. -/
example : known.factOf "%assignee" = .unread := by decide
example : known.factOf "@project.state" = .unread := by decide

/-- The record of the project, passed once for the whole request: a list of
the issues of one project. Its fields are then known. -/
def projectFacts := queryOf [("@project.", true), ("@project.state", "open")]

def knownProject : Known :=
  { message := loading, actor := actorFacts, records := projectFacts, passed := ["project"] }

example : knownProject.factOf "@project.state" = .known := by decide
example : knownProject.query "@project.state" = some "open" := by decide

/-- A record that is not passed once stays unread. -/
example : knownProject.factOf "@org.plan" = .unread := by decide

/-! ## The condition of a pattern -/

/-- A granted pattern whose known pair fails is dropped: the message is a
load, and the pattern asks for a save. -/
example : known.granted false [("cmd", "save"), ("@status", "open")] = .never := by decide

/-- A pattern that is left gives a test for each pair on a field of the
entity itself. A value gives "equals", and `*` gives "has a value". -/
example : known.granted false [("cmd", "load"), ("@status", "open")] =
    .and (.equals "status" "open") .always := by decide
example : known.granted false [("cmd", "load"), ("@status", star)] =
    .and (.present "status") .always := by decide

/-- A known pair on the actor's record is judged before the read. -/
example : known.granted false [("@actor.plan", "team"), ("@status", "open")] =
    .and (.equals "status" "open") .always := by decide
example : known.granted false [("@actor.plan", "free"), ("@status", "open")] = .never := by
  decide

/-- An unread pair gives no test. The sure condition counts such a pattern
as dropped, since nothing is known of the pair. -/
example : known.granted false [("cmd", "load"), ("%assignee", true)] = .always := by decide
example : known.granted true [("cmd", "load"), ("%assignee", true)] = .never := by decide

/-- A pair on the record of the project is unread where the record is
passed with each entity, and known where it is passed once. -/
example : known.granted false [("@project.state", "open"), ("@status", "open")] =
    .and (.equals "status" "open") .always := by decide
example : knownProject.granted false [("@project.state", "open"), ("@status", "open")] =
    .and (.equals "status" "open") .always := by decide
example : knownProject.granted false [("@project.state", "archived"), ("@status", "open")] =
    .never := by decide
example : known.granted true [("@project.state", "open"), ("@status", "open")] = .never := by
  decide
example : knownProject.granted true [("@project.state", "open"), ("@status", "open")] =
    .and (.equals "status" "open") .always := by decide

/-- An excluded pattern takes out the entities that pass its tests. -/
example : known.excluded false [("@status", "closed")] =
    .not (.and (.equals "status" "closed") .always) := by decide

/-- An excluded pattern whose known pair fails takes out nothing. -/
example : known.excluded false [("$org", "initech"), ("@status", "closed")] = .always := by
  decide

/-- A known pair of an exclusion whose fact was left out counts as met: no
project is known, so the pair on `$project` is not asked. A granted pattern
with the same pair is dropped. -/
example : known.excluded false [("$project", "api"), ("@status", "closed")] =
    .not (.and (.equals "status" "closed") .always) := by decide
example : known.granted false [("$project", "api"), ("@status", "closed")] = .never := by decide

/-- An excluded pattern with an unread pair is counted as taking out
nothing. The sure condition counts it as taking out every entity that
passes its tests. -/
example : known.excluded false [("@status", "closed"), ("%late", true)] = .always := by decide
example : known.excluded true [("@status", "closed"), ("%late", true)] =
    .not (.and (.equals "status" "closed") .always) := by decide

/-! ## The condition of a policy, and the three outcomes -/

/-- What is known of a load, and of a save, where the request has no facts
and no record is passed once. -/
def plain : Known := { message := loading, actor := facts, records := queryOf [], passed := [] }
def plainSaving : Known :=
  { message := saving, actor := facts, records := queryOf [], passed := [] }

/-- The four issues hold no field of a record, so each is an entity of a
request for which no record is passed once. -/
theorem of_issues (known : Known) (hpassed : known.passed = []) :
    ∀ entity ∈ issues, known.Of entity := by
  intro entity hmem
  simp only [issues, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> exact Known.of_queryOf hpassed (by decide)

/-- The condition of the policy that loads an issue unless it is closed, as
it is built, and with what is settled folded away. -/
example : triage.condition plain =
    .and (.or .always .never) (.and (.not (.and (.equals "status" "closed") .always)) .always) := by
  decide
example : (triage.condition plain).simplify = .not (.equals "status" "closed") := by decide

/-- The folded condition has one of the three outcomes. Here it is neither
`always` nor `never`, and it is sent. -/
example : (triage.condition plain).simplify.Settled := Condition.settled_simplify _
example : (triage.condition plain).simplify.Plain := by decide

/-- **No pattern is left.** The policy grants no save, so its condition
folds to `never`. The list is empty, and the store is not read. -/
example : (triage.condition plainSaving).simplify = .never := by decide
example : triage.visible saving facts issues = [] :=
  Policy.visible_eq_nil_of_never (known := plainSaving) (by decide) (of_issues _ rfl)

/-- **A pattern is left that tests no field.** A policy that loads every
issue: its sure condition folds to `always`, and the list is every issue. -/
def loadsAll : Policy := Policy.grant [[("cmd", "load")]]

example : (loadsAll.sufficient plain).simplify = .always := by decide
example : loadsAll.visible loading facts issues = issues :=
  Policy.visible_eq_self_of_always (known := plain) (by decide) (of_issues _ rfl)

/-- **Folding looks at `always` and `never` alone.** A policy that loads an
open issue, and excludes an open issue. No entity satisfies its condition,
and the condition does not fold to `never`: the store is read, and gives
nothing. -/
def openUnlessOpen : Policy :=
  (Policy.grant [[("cmd", "load"), ("@status", "open")]]).excluding [[("@status", "open")]]

theorem folded_openUnlessOpen : (openUnlessOpen.condition plain).simplify =
    .and (.equals "status" "open") (.not (.equals "status" "open")) := by decide

example (entity : Query) : ¬ (openUnlessOpen.condition plain).simplify.Holds entity := by
  rw [folded_openUnlessOpen]
  intro hboth
  exact Condition.holds_not_iff.mp (Condition.holds_and_iff.mp hboth).2
    (Condition.holds_and_iff.mp hboth).1
example : Store.exact.read issues (openUnlessOpen.condition plain).simplify = [] := by decide

/-- The same two answers, for one operation. -/
example : ¬ triage.AllowsOperation saving facts (.update openIssue closedIssue) :=
  Policy.not_allowsOperation_of_never (known := plainSaving) (by decide) fun entity hmem => by
    simp only [EntityOperation.entities, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact Known.of_queryOf rfl (by decide)
example : loadsAll.AllowsOperation loading facts (.load closedIssue) :=
  Policy.allowsOperation_of_always (known := plain) (by decide) fun entity hmem => by
    simp only [EntityOperation.entities, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [hmem]
    exact Known.of_queryOf rfl (by decide)

/-! ## Sound, and exact where the policy is covered -/

/-- The policy's condition changes no list, for a store that keeps the
contract. The store that declares no "or" is sent it as it is. -/
example : triage.visible loading facts (noOr.read issues (triage.condition plain)) =
    triage.visible loading facts issues :=
  Policy.visible_read_condition (known := plain) keeps_noOr (by decide) (of_issues _ rfl)

/-- So does the folded condition. -/
example : triage.visible loading facts (noOr.read issues (triage.condition plain).simplify) =
    triage.visible loading facts issues :=
  Policy.visible_read_simplify (known := plain) keeps_noOr (by decide) (of_issues _ rfl)

/-- The policy is covered: none of its patterns has an unread pair. So its
condition is exact, and what the exact store gives for it is already the
list. -/
example : triage.Covered plain := by decide
example : Store.exact.read issues (triage.condition plain) =
    triage.visible loading facts issues :=
  Policy.read_condition_eq_visible (known := plain) (by decide) (by decide) (by decide)
    (of_issues _ rfl)
example : ids (Store.exact.read issues (triage.condition plain)) =
    ids [openIssue, otherIssue, bareIssue] := by decide

/-- A policy that loads an issue which is assigned to the actor, or which
is open. The first pattern has an unread pair. -/
def assigned : Policy :=
  Policy.grant [[("cmd", "load"), ("%assignee", true)], [("cmd", "load"), ("@status", "open")]]

/-- Every entity satisfies its condition, since the first pattern may match
for any. Its sure condition asks for an open issue. The policy is not
covered. -/
example : (assigned.condition plain).simplify = .always := by decide
example : (assigned.sufficient plain).simplify = .equals "status" "open" := by decide
example : ¬ assigned.Covered plain := by decide

/-- A closed issue that is assigned to the actor. The policy allows it,
and it does not satisfy the sure condition: that condition is enough, and
is not needed. -/
def mine := queryOf [("@id", "i6"), ("@status", "closed"), ("%assignee", true)]

example : assigned.AllowsEntity loading facts mine := by decide
example : ¬ (assigned.sufficient plain).Holds mine := by decide
example : (assigned.condition plain).Holds mine := by decide

/-! ## The smallest condition -/

/-- The policy that loads an issue unless it is closed gives each key once,
and its one excluded pattern is covered. So every condition of stored
fields that is sound for it is weaker than "not closed". -/
example (other : Condition) (hnamed : other.WellNamed)
    (hsound : other.Sound fun entity =>
      plain.Of entity ∧ triage.AllowsEntity loading facts entity) :
    other.Weaker (triage.condition plain) :=
  Policy.weaker_condition_of_sound (known := plain) (by decide) (by decide) hnamed hsound

/-- **A pattern that gives a key twice.** It asks that one derived value is
both `a` and `b`, so it matches for no entity. Such a policy cannot be
defined. -/
def twice : Policy := Policy.grant [[("cmd", "load"), ("%team", "a"), ("%team", "b")]]

example : ¬ twice.KeyedOnce := by decide

/-- So the condition that no entity satisfies is sound for it. -/
theorem never_sound_twice :
    Condition.never.Sound fun entity =>
      plain.Of entity ∧ twice.AllowsEntity loading facts entity := by
  rintro entity ⟨_, pattern, hmem, hmatch⟩
  have hpattern : pattern = ([("cmd", "load"), ("%team", "a"), ("%team", "b")] : Pattern) := by
    simpa using hmem
  subst hpattern
  obtain ⟨first, hfirst, hone⟩ := hmatch ("%team", "a") (by simp)
  obtain ⟨second, hsecond, htwo⟩ := hmatch ("%team", "b") (by simp)
  rw [hfirst] at hsecond
  cases hsecond
  rcases hone with hone | hone
  · exact absurd hone (by decide)
  · rcases htwo with htwo | htwo
    · exact absurd htwo (by decide)
    · exact absurd (hone.trans htwo.symm) (by decide)

/-- The policy's condition does not see that. Every entity satisfies it, so
it is not the smallest: `never` is sound, and is not weaker than it. -/
example : (twice.condition plain).simplify = .always := by decide
example : ¬ Condition.never.Weaker (twice.condition plain) :=
  fun hweaker => Condition.not_holds_never (hweaker openIssue (by decide))

/-- **An excluded pattern with an unread pair.** The pattern takes out a
closed issue whatever the derived value is: where the value is present the
`*` matches it, and where it is absent the pair is left out. -/
def unlessLate : Policy :=
  (Policy.grant [[("cmd", "load")]]).excluding [[("@status", "closed"), ("%late", star)]]

/-- The pattern bites, and it is not covered. -/
example : plain.bites [("@status", "closed"), ("%late", star)] = true := by decide
example : plain.covers [("@status", "closed"), ("%late", star)] = false := by decide

/-- So "not closed" is sound for the policy. -/
theorem notClosed_sound_unlessLate :
    notClosed.Sound fun entity =>
      plain.Of entity ∧ unlessLate.AllowsEntity loading facts entity := by
  rintro entity ⟨_, _, hclear⟩
  apply Condition.holds_not_iff.mpr
  intro hclosed
  have hstatus : entity "@status" = some "closed" := Condition.holds_equals_iff.mp hclosed
  apply hclear
  refine ⟨_, List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩, ?_⟩
  intro pair hpair
  obtain ⟨hmem, hleft⟩ := mem_answerable_iff.mp hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · refine ⟨"closed", ?_, .inr rfl⟩
    rw [gather_of_stored (by decide)]
    exact hstatus
  · have hsource : sourceOf "%late" = .derived := by decide
    unfold leftOut at hleft
    simp only [hsource, Bool.and_true] at hleft
    cases hvalue : gather loading facts entity "%late" with
    | none => simp [hvalue] at hleft
    | some value => exact ⟨value, rfl, .inl rfl⟩

/-- The policy's condition counts the pattern as taking out nothing. Every
entity satisfies it, so it is not the smallest: "not closed" is sound, and
is not weaker than it. -/
example : (unlessLate.condition plain).simplify = .always := by decide
example : ¬ notClosed.Weaker (unlessLate.condition plain) :=
  fun hweaker => absurd (hweaker closedIssue (by decide)) (by decide)

/-! ## A request in a context -/

/-- What is known of a request of alice in a context: the message, and the
system values that the core writes. -/
def knownIn (message : Query) (context : Scope) : Known :=
  { message := message, actor := PinnedExamples.facts alice context, records := queryOf [],
    passed := [] }

/-- A load in the context of `acme`. Of the five patterns that the pinned
policy of alice's reach grants for an issue, two are left: the load as a
member of `acme`, and the load as a guest of `initech`. The context fixes
the organisation. So the first asks nothing more, and the second is
dropped. What is sent is the context's condition. -/
example : dir.conditionIn kinds forAlice alice [("org", "acme")] issue
    (knownIn loading [("org", "acme")]) = .equals "org_id" "acme" := by decide +kernel

/-- The same load in no context: an issue of either organisation. -/
example : dir.conditionIn kinds forAlice alice [] issue (knownIn loading []) =
    .or (.equals "org_id" "acme") (.equals "org_id" "initech") := by decide +kernel

/-- A save in the context of `acme`. The developers of the website grant
it, pinned to their project. -/
example : dir.conditionIn kinds forAlice alice [("org", "acme")] issue
    (knownIn saving [("org", "acme")]) =
    .and (.equals "org_id" "acme") (.equals "project_id" "website") := by decide +kernel

/-- In the context of the website, that pattern asks nothing more. -/
example : dir.conditionIn kinds forAlice alice [("project", "website")] issue
    (knownIn saving [("project", "website")]) =
    .and (.equals "project_id" "website") (.equals "org_id" "acme") := by decide +kernel

/-- **A pattern that contradicts the context is dropped.** In the context
of the project `api`, the one pattern that grants a save is pinned to the
website. The condition is `never`, and a save is refused before any issue
is read. -/
example : dir.conditionIn kinds forAlice alice [("project", "api")] issue
    (knownIn saving [("project", "api")]) = .never := by decide +kernel

example (entity : Query) (hof : (knownIn saving [("project", "api")]).Of entity) :
    ¬ dir.AllowsEntityIn kinds forAlice alice [("project", "api")] issue saving
      (PinnedExamples.facts alice [("project", "api")]) entity :=
  Directory.not_allowsEntityIn_of_never (known := knownIn saving [("project", "api")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) hof

/-- A remove is granted to whoever is on call. In the context of `acme`
alone no pattern is left. With the duty in the context, the remove asks for
the organisation. -/
example : dir.conditionIn kinds forAlice alice [("org", "acme")] issue
    (knownIn removing [("org", "acme")]) = .never := by decide +kernel
example : dir.conditionIn kinds forAlice alice [("org", "acme"), ("duty", "acme-on-call")] issue
    (knownIn removing [("org", "acme"), ("duty", "acme-on-call")]) =
    .equals "org_id" "acme" := by decide +kernel

example : dir.visibleIn kinds forAlice alice [("org", "acme")] issue removing
    (PinnedExamples.facts alice [("org", "acme")]) issues = [] :=
  Directory.visibleIn_eq_nil_of_never (known := knownIn removing [("org", "acme")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) (of_issues _ rfl)

/-- **Allowed before a read.** For a load in the context of `acme`, the sure
condition of the policy's part is `always`. So alice may load exactly the
issues that are within the context. -/
example : dir.sufficientIn kinds forAlice alice [("org", "acme")] issue
    (knownIn loading [("org", "acme")]) = .always := by decide +kernel

example (entity : Query) (hof : (knownIn loading [("org", "acme")]).Of entity) :
    dir.AllowsEntityIn kinds forAlice alice [("org", "acme")] issue loading
        (PinnedExamples.facts alice [("org", "acme")]) entity ↔
      kinds.Within (dir.withinContext [("org", "acme")]) issue entity :=
  Directory.allowsEntityIn_iff_within_of_always (known := knownIn loading [("org", "acme")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) hof

/-- The condition changes no list in a context. The store gives the three
issues of `acme`, and alice is shown all three. -/
example : dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading
      (PinnedExamples.facts alice [("org", "acme")])
      (noOr.read issues (dir.conditionIn kinds forAlice alice [("org", "acme")] issue
        (knownIn loading [("org", "acme")]))) =
    dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading
      (PinnedExamples.facts alice [("org", "acme")]) issues :=
  Directory.visibleIn_read_conditionIn (known := knownIn loading [("org", "acme")]) keeps_noOr
    (fun _ => Policy.definable_ownedBy) (by decide) (PinnedExamples.placedChosen alice _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) PinnedExamples.noStar (of_issues _ rfl)

example : ids (noOr.read issues (dir.conditionIn kinds forAlice alice [("org", "acme")] issue
    (knownIn loading [("org", "acme")]))) = ids [openIssue, closedIssue, bareIssue] := by
  decide +kernel

/-- The pinned policy of alice's reach excludes nothing. So in every
context, and for every message, the condition of her request is the
smallest. -/
theorem noExclusions : (dir.pinnedEntity kinds forAlice alice issue).exclusions = [] := by
  decide +kernel

example (context : Scope) (message : Query) (other : Condition) (hnamed : other.WellNamed)
    (hsound : other.Sound fun entity => (knownIn message context).Of entity ∧
      dir.AllowsEntityIn kinds forAlice alice context issue message
        (PinnedExamples.facts alice context) entity) :
    other.Weaker (dir.conditionIn kinds forAlice alice context issue (knownIn message context)) :=
  Directory.weaker_conditionIn_of_sound (known := knownIn message context)
    (fun _ => Policy.definable_ownedBy) (by decide) (PinnedExamples.placedChosen alice context)
    (Kinds.statesNoField_requestFacts (by decide) _ _) PinnedExamples.noStar
    (fun pattern hmem => by rw [noExclusions] at hmem; cases hmem) hnamed hsound

/-! ## An operation, and the guard list and the bounds -/

/-- The entities of an update: two of the four issues. Each is an entity of
a request for which no record is passed once. -/
theorem of_update (known : Known) (hpassed : known.passed = []) :
    ∀ entity ∈ (EntityOperation.update openIssue closedIssue).entities, known.Of entity := by
  intro entity hmem
  simp only [EntityOperation.entities, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> exact Known.of_queryOf hpassed (by decide)

/-- **An operation that is refused before a read.** In the context of the
project `api` the condition of a save is `never`. So an update is refused
there before the stored issue is read. -/
example : ¬ dir.AllowsOperationIn kinds forAlice alice [("project", "api")] issue saving
    (PinnedExamples.facts alice [("project", "api")]) (.update openIssue closedIssue) :=
  Directory.not_allowsOperationIn_of_never (known := knownIn saving [("project", "api")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) (of_update _ rfl)

/-- In the context of the website, the sure condition of the policy's part
of a save is `always`. So an update is allowed there exactly when the
stored issue and the updated issue are both within the context. -/
example : dir.sufficientIn kinds forAlice alice [("project", "website")] issue
    (knownIn saving [("project", "website")]) = .always := by decide +kernel

example : dir.AllowsOperationIn kinds forAlice alice [("project", "website")] issue saving
      (PinnedExamples.facts alice [("project", "website")]) (.update openIssue closedIssue) ↔
    ∀ entity ∈ (EntityOperation.update openIssue closedIssue).entities,
      kinds.Within (dir.withinContext [("project", "website")]) issue entity :=
  Directory.allowsOperationIn_iff_within_of_always
    (known := knownIn saving [("project", "website")]) (PinnedExamples.placedChosen alice _)
    (Kinds.statesNoField_requestFacts (by decide) _ _) PinnedExamples.noStar
    (by decide +kernel) (of_update _ rfl)

/-- **With the bounds, `never` refuses still.** The limits of
`SenecaAccess/BoundsExamples.lean` have no guard list, so the policies that
are asked are alice's own. A save in the context of the project `api` is
refused before a read, whatever the bounds are. -/
example (entity : Query) (hof : (knownIn saving [("project", "api")]).Of entity) :
    ¬ dir.AllowsEntityBounded kinds forAlice BoundsExamples.limits BoundsExamples.asAlice
      [("project", "api")] issue saving (PinnedExamples.facts alice [("project", "api")])
      entity :=
  Directory.not_allowsEntityBounded_of_never (known := knownIn saving [("project", "api")])
    (PinnedExamples.placedChosen alice _) (Kinds.statesNoField_requestFacts (by decide) _ _)
    PinnedExamples.noStar (by decide +kernel) hof

/-- **With the bounds, `always` leaves an entity to its bounds.** In the
context of the website the policy's part of a save asks nothing more. The
project is frozen: its bound grants no save. So a save of an issue that is
within the context is allowed exactly when each bound that applies allows
it, and the bound of the project refuses the issue of the website. -/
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

example : kinds.Within (dir.withinContext [("project", "website")]) issue websiteIssue := by
  decide +kernel
example : ¬ dir.AllowsEntityBounded kinds forAlice BoundsExamples.limits BoundsExamples.asAlice
    [("project", "website")] issue saving
    (PinnedExamples.facts alice [("project", "website")]) websiteIssue := by decide +kernel

/-! ## A store that reads by key -/

/-- The check of one issue of `SenecaAccess/KeyedExamples.lean`, for a load
of alice in a context. -/
def checkIn (context : Scope) (entity : Query) : Bool :=
  decide (dir.AllowsEntityIn kinds forAlice alice context issue loading
    (PinnedExamples.facts alice context) entity)

/-- In the context of `acme` the condition has one part, which the table
serves by its partition key. The list is answered. -/
example : (dir.conditionIn kinds forAlice alice [("org", "acme")] issue
    (knownIn loading [("org", "acme")])).parts = [.equals "org_id" "acme"] := by decide +kernel
example : (KeyedExamples.keys.list Store.exact KeyedExamples.issues
    (dir.conditionIn kinds forAlice alice [("org", "acme")] issue
      (knownIn loading [("org", "acme")])).parts (checkIn [("org", "acme")])).map ids =
    some (ids [KeyedExamples.assigned, KeyedExamples.closed, KeyedExamples.spare]) := by
  decide +kernel

/-- By the theorem, a list that the store answers there is the plain
check's list. The five issues hold no field of a record, and each carries
the required attributes. -/
example (answer : List Query)
    (hlist : KeyedExamples.keys.list Store.exact KeyedExamples.issues
      (dir.conditionIn kinds forAlice alice [("org", "acme")] issue
        (knownIn loading [("org", "acme")])).parts (checkIn [("org", "acme")]) = some answer) :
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

/-- In no context it has two parts, one for each organisation, and the
table serves each. -/
example : (KeyedExamples.keys.list Store.exact KeyedExamples.issues
    (dir.conditionIn kinds forAlice alice [] issue (knownIn loading [])).parts
    (checkIn [])).map ids = some (ids KeyedExamples.issues) := by decide +kernel

/-- Bob is a site administrator, and may load every issue. His condition in
no context is `always`, which no index serves: the list is refused. -/
def knownBob : Known :=
  { message := loading, actor := PinnedExamples.facts bob [], records := queryOf [],
    passed := [] }

example : dir.conditionIn kinds forBob bob [] issue knownBob = .always := by decide +kernel
example : KeyedExamples.keys.list Store.exact KeyedExamples.issues
    (dir.conditionIn kinds forBob bob [] issue knownBob).parts
    (fun entity => decide (dir.AllowsEntityIn kinds forBob bob [] issue loading
      (PinnedExamples.facts bob []) entity)) = none := by decide +kernel

/-! ## As the check is passed names -/

/-- A policy that loads an open issue of an open project. -/
def openProject : Policy :=
  Policy.grant [[("cmd", "load"), ("@project.state", "open"), ("@status", "open")]]

/-- The record of a project as the calling code passes it, under the name
`project`: one that is open, and one that is archived. -/
def openRecord : String × List (String × Value) := ("project", [("state", "open")])
def archivedRecord : String × List (String × Value) := ("project", [("state", "archived")])

/-- The fields of two issues, as the calling code passes them. -/
def openFields : List (String × Value) := [("id", "i1"), ("status", "open")]
def closedFields : List (String × Value) := [("id", "i2"), ("status", "closed")]

/-- A list of the issues of one project. The record of the project is
passed once for the whole request, so the pair on its state is known. For
an open project the condition asks for an open issue, and the policy is
covered. -/
example : (openProject.condition (Known.ofPassed loading [] [] [openRecord])).simplify =
    .equals "status" "open" := by decide
example : openProject.Covered (Known.ofPassed loading [] [] [openRecord]) := by decide

/-- A check that answers yes is of an entity that satisfies the condition,
tested on the entity's own fields. -/
example : openProject.check loading [] [] openFields [openRecord] [] = .ok true := by decide
example : (openProject.condition (Known.ofPassed loading [] [] [openRecord])).Holds
    (queryOf (entityFacts openFields)) :=
  Policy.holds_condition_of_check (records := [openRecord]) (derived := []) (by decide)
    (fun _ hmem => hmem) (by decide) (by decide)

/-- For an archived project no pattern is left. The condition folds to
`never`, and each check answers no. -/
example : (openProject.condition (Known.ofPassed loading [] [] [archivedRecord])).simplify =
    .never := by decide
example : openProject.check loading [] [] openFields [archivedRecord] [] = .ok false :=
  Policy.check_eq_false_of_never (once := [archivedRecord]) (by decide) (by decide)
    (fun _ hmem => hmem) (by decide)

/-- **The same record must be passed with every entity.** An issue that is
passed the record of an open project, in a request that passed the record
of an archived project once. The policy allows it, and it is not an entity
of the request. -/
def strayIssue := queryOf (checkedFacts openFields [openRecord] [])

example : openProject.AllowsEntity loading (queryOf (requestFacts [] [])) strayIssue := by decide
example : ¬ (Known.ofPassed loading [] [] [archivedRecord]).Of strayIssue :=
  fun hof => absurd (hof "@project.state" "project" (by decide) (by decide)) (by decide)

/-- So the request's condition, which folds to `never`, loses it: the plain
check's list holds the issue, and the exact store gives nothing for the
folded condition. -/
example : ids (openProject.visible loading (queryOf (requestFacts [] [])) [strayIssue]) =
    ([some "i1"] : List (Option Value)) := by decide
example : Store.exact.read [strayIssue]
    (openProject.condition (Known.ofPassed loading [] [] [archivedRecord])).simplify = [] := by
  decide

/-- Where the record is passed with each entity and not once, the pair on
its state is unread. The condition still asks for an open issue. The policy
is not covered, and the final check refuses an open issue of an archived
project. -/
example : (openProject.condition (Known.ofPassed loading [] [] [])).simplify =
    .equals "status" "open" := by decide
example : ¬ openProject.Covered (Known.ofPassed loading [] [] []) := by decide
example : (openProject.sufficient (Known.ofPassed loading [] [] [])).simplify = .never := by
  decide

/-- A policy that lets an actor on the team plan load an issue. The fields
of the actor's record are known before the read: for an actor on that plan
each check answers yes, and for another no pattern is left. -/
def teamPlan : Policy := Policy.grant [[("cmd", "load"), ("@actor.plan", "team")]]

example : (teamPlan.sufficient (Known.ofPassed loading [] [("plan", "team")] [])).simplify =
    .always := by decide
example : teamPlan.check loading [] [("plan", "team")] closedFields [] [] = .ok true :=
  Policy.check_eq_true_of_always (once := []) (by decide) (by decide)
    (fun _ hmem => absurd hmem List.not_mem_nil) (by decide)
example : (teamPlan.condition (Known.ofPassed loading [] [("plan", "free")] [])).simplify =
    .never := by decide

end SenecaAccess.KnownExamples
