import SenecaAccess.PagedPlan
import SenecaAccess.Prepared

/-!
# Composite cache keys, prepared bounded checks, and end-to-end fast path

This module ties together the earlier optimisation modules (`Normalize.lean`,
`Pushdown.lean`, `SpecialFields.lean`, `PagedPlan.lean`, `Kept.lean`, and
`Prepared.lean`) into an end-to-end, switchable fast path whose answers are
proved identical to the plain reference check `Directory.visibleBounded` and
`Listing.limited`:

1. **Composite bounded cache key (`Directory.boundedEntityKey`,
   `Directory.allowsEntityBounded_congr_boundedEntityKey`).** Extends
   `Policy.entityKey` from a single policy to a full bounded request in a
   context, capturing the guard-list hit, the entity's ownership field values,
   the `entityKey` of the policy in force, and the `entityKey` of every bound
   in `Directory.entityBounds`. Two requests in the same context with equal
   `boundedEntityKey` always receive the same `AllowsEntityBounded` answer.
2. **Prepared Patrun-router checks for bounded requests
   (`Policy.checkPrepared`, `Directory.checkEntityBoundedPrepared`,
   `Directory.checkEntityBoundedPreparedStatic`).** Replaces linear pattern
   scans with `Policy.grantRouter` lookups (`Policy.allowsEntity_iff_collect`)
   for both the pinned reach policy and every applicable bound, proved exact
   against `Directory.AllowsEntityBounded`.
3. **Switchable end-to-end fast-path pipelines (`Directory.fastVisibleBounded`,
   `Directory.fastLimitedBounded`, `Directory.fastKeyedLimitedBounded`).**
   Each pipeline takes a `useFastPath : Bool` switch:
   - `useFastPath = false` runs the plain reference check directly.
   - `useFastPath = true` composes kept copies (`Directory.FreshFor`),
     cross-record mirrors (`Mirror.Synced`), declarations (`Declaration.Holds`),
     bounds pushdown (`Directory.mirroredConditionBounded`), application query
     conjunction and normalization (`Condition.withQuery`, `Condition.normalize`),
     zero-read short-circuiting when the condition folds to `Condition.never`,
     store pushdown (any `Store.Keeps`, including `SqlStore.toStore`) or
     k-way merged keyed index plans with helpers (`limitedPlan`), and
     prepared Patrun-router post-filtering (`checkEntityBoundedPrepared`).
   The master theorems `Directory.fastVisibleBounded_eq_visibleBounded`,
   `Directory.fastLimitedBounded_eq_limited`, and
   `Directory.fastKeyedLimitedBounded_eq_limited` prove exact equality with the
   plain reference check for BOTH `useFastPath = true` and `useFastPath = false`.
-/

namespace SenecaAccess

open Patrun

/-! ## Prepared Patrun-router entity check -/

namespace Policy

variable {order : KeyOrder} {policy : Policy} {message actor entity : Query}

/--
**Computable Patrun-router entity check**: queries `policy.grantRouter order`
with `gather message actor entity`, then verifies that at least one matched
clause does not exclude the gathered query (counting left-out exclusion pairs
as met).
-/
def checkPrepared (order : KeyOrder) (policy : Policy)
    (message actor entity : Query) : Bool :=
  let q := gather message actor entity
  ((policy.grantRouter order).collect q).flatten.any fun place =>
    match policy.clauses[place]? with
    | some clause =>
      !decide (Permission.Permits (clause.2.map (answerable q)) q)
    | none => false

/-- **`Policy.checkPrepared` agrees with `Policy.AllowsEntity` for every
definable policy and every key order.** -/
theorem checkPrepared_eq_decide (hdefinable : policy.Definable) :
    policy.checkPrepared order message actor entity =
      decide (policy.AllowsEntity message actor entity) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, allowsEntity_iff_collect (order := order) hdefinable]
  unfold checkPrepared
  dsimp only
  rw [List.any_eq_true]
  constructor
  · rintro ⟨place, hplace, hpass⟩
    cases hget : policy.clauses[place]? with
    | none => simp [hget] at hpass
    | some clause =>
      simp only [hget, Bool.not_eq_true', decide_eq_false_iff_not] at hpass
      exact ⟨place, hplace, clause, hget, hpass⟩
  · rintro ⟨place, hplace, clause, hget, hclear⟩
    refine ⟨place, hplace, ?_⟩
    simp [hget, hclear]

end Policy

/-! ## Composite bounded cache key -/

namespace Directory

variable {dir keptDir : Directory} {kinds : Kinds} {owned keptOwned : Actor → Policy}
variable {limits : Limits} {who : Identification} {context : Scope}
variable {entityKind : EntityKind} {message acting entity : Query}
variable {otherMessage otherActing otherEntity : Query}

/--
**Composite cache key for a bounded entity check in a context**:
captures whether the message hits the guard list, the entity's ownership
field values, the `Policy.entityKey` of the policy in force, and the
`Policy.entityKey` of every bound in `Directory.entityBounds`.
-/
def boundedEntityKey (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (message acting entity : Query) :
    Bool × List (Option Value) ×
      (List (Option Value) × List Bool) ×
      List (List (Option Value) × List Bool) :=
  let guardHit := decide (limits.guard.Permits message)
  let ownVals := (kinds.ownership entityKind).map entity
  let inForcePol := dir.policyInForce kinds
    (dir.guarded limits.guard owned who.user message) who.user context entityKind entity
  let bounds := dir.entityBounds kinds limits who context entityKind entity
  (guardHit, ownVals,
    inForcePol.entityKey message acting entity,
    bounds.map fun b => b.entityKey message acting entity)

/-- Helper: `dir.guarded` depends on `message` only through `decide (guard.Permits message)`. -/
theorem guarded_congr_permits {guard : Permission} {user : Actor}
    (hsame : decide (guard.Permits message) = decide (guard.Permits otherMessage)) :
    dir.guarded guard owned user message = dir.guarded guard owned user otherMessage := by
  funext actor
  have hiff : guard.Permits message ↔ guard.Permits otherMessage :=
    decide_eq_decide.mp hsame
  unfold guarded
  simp only [hiff]

/-- Helper: two lists of policies with the same `entityKey` map agree on
`∀ b ∈ bounds, b.AllowsEntity ...`. -/
private theorem forall_allowsEntity_of_map_entityKey_eq {bounds : List Policy}
    (heq : bounds.map (fun b => b.entityKey message acting entity) =
      bounds.map (fun b => b.entityKey otherMessage otherActing otherEntity)) :
    (∀ b ∈ bounds, b.AllowsEntity message acting entity) ↔
      (∀ b ∈ bounds, b.AllowsEntity otherMessage otherActing otherEntity) := by
  have hpt := List.map_inj_left.mp heq
  exact forall_congr' fun b => imp_congr_right fun hb =>
    Policy.allowsEntity_congr_entityKey (hpt b hb)

/--
**Cache soundness for bounded entity checks**: two requests in the same
directory/context/configuration with identical `boundedEntityKey` always get
the exact same `Directory.AllowsEntityBounded` answer.
-/
theorem allowsEntityBounded_congr_boundedEntityKey
    (hkey : dir.boundedEntityKey kinds owned limits who context entityKind message acting entity =
      dir.boundedEntityKey kinds owned limits who context entityKind
        otherMessage otherActing otherEntity) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting entity ↔
      dir.AllowsEntityBounded kinds owned limits who context entityKind
        otherMessage otherActing otherEntity := by
  unfold boundedEntityKey at hkey
  dsimp only at hkey
  have h1 := Prod.mk.inj hkey
  have hguard : decide (limits.guard.Permits message) = decide (limits.guard.Permits otherMessage) :=
    h1.1
  have h2 := Prod.mk.inj h1.2
  have hown : ∀ k ∈ kinds.ownership entityKind, entity k = otherEntity k :=
    List.map_inj_left.mp h2.1
  have h3 := Prod.mk.inj h2.2
  have hguardedEq :
      dir.guarded limits.guard owned who.user message =
        dir.guarded limits.guard owned who.user otherMessage :=
    guarded_congr_permits hguard
  have hforceEq :
      dir.inForce kinds who.user context entityKind entity =
        dir.inForce kinds who.user context entityKind otherEntity :=
    dir.inForce_congr_completed (fun _ _ => Iff.rfl) hown
  have hpolEq :
      dir.policyInForce kinds (dir.guarded limits.guard owned who.user message)
          who.user context entityKind entity =
        dir.policyInForce kinds (dir.guarded limits.guard owned who.user otherMessage)
          who.user context entityKind otherEntity := by
    unfold policyInForce
    rw [hguardedEq, hforceEq]
  have hboundsEq :
      dir.entityBounds kinds limits who context entityKind entity =
        dir.entityBounds kinds limits who context entityKind otherEntity :=
    entityBounds_congr hown
  have hpolKey :
      (dir.policyInForce kinds (dir.guarded limits.guard owned who.user message)
          who.user context entityKind entity).entityKey message acting entity =
        (dir.policyInForce kinds (dir.guarded limits.guard owned who.user message)
          who.user context entityKind entity).entityKey otherMessage otherActing otherEntity := by
    simpa only [hpolEq] using h3.1
  have hboundsKey :
      (dir.entityBounds kinds limits who context entityKind entity).map
          (fun b => b.entityKey message acting entity) =
        (dir.entityBounds kinds limits who context entityKind entity).map
          (fun b => b.entityKey otherMessage otherActing otherEntity) := by
    simpa only [hboundsEq] using h3.2
  rw [allowsEntityBounded_iff_bounded, allowsEntityBounded_iff_bounded,
    Policy.allowsEntity_bounded_iff, Policy.allowsEntity_bounded_iff,
    hpolEq, hboundsEq]
  refine and_congr (Kinds.within_congr hown) (and_congr ?_ ?_)
  · rw [← hpolEq]
    exact Policy.allowsEntity_congr_entityKey hpolKey
  · rw [← hboundsEq]
    exact forall_allowsEntity_of_map_entityKey_eq hboundsKey

/-! ## Prepared Patrun-router bounded entity checks -/

/--
**Prepared Patrun-router check for a bounded request**: checks `Within`,
asks the prepared `grantRouter` of the guarded pinned reach policy, and asks
the prepared `grantRouter` of each bound in `entityBounds`.
-/
def checkEntityBoundedPrepared (order : KeyOrder) (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (who : Identification) (context : Scope)
    (entityKind : EntityKind) (message acting entity : Query) : Bool :=
  decide (kinds.Within (dir.withinContext context) entityKind entity) &&
    ((dir.pinnedEntity kinds (dir.guarded limits.guard owned who.user message)
        who.user entityKind).checkPrepared order message acting entity &&
      (dir.entityBounds kinds limits who context entityKind entity).all fun b =>
        b.checkPrepared order message acting entity)

/-- **`checkEntityBoundedPrepared` agrees identically with `AllowsEntityBounded`.** -/
theorem checkEntityBoundedPrepared_eq_decide {order : KeyOrder}
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star) :
    dir.checkEntityBoundedPrepared order kinds owned limits who context entityKind
        message acting entity =
      decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
        message acting entity) := by
  have hpinnedDef :
      (dir.pinnedEntity kinds (dir.guarded limits.guard owned who.user message)
        who.user entityKind).Definable :=
    definable_pinnedEntity (fun a => definable_guarded hall a) hwell
  have hboundsDef :
      ∀ b ∈ dir.entityBounds kinds limits who context entityKind entity, b.Definable :=
    definable_boundsFor hbound hparts
  rw [Bool.eq_iff_iff, decide_eq_true_eq,
    allowsEntityBounded_iff_pinnedEntity hplaced hfields hstar,
    Policy.allowsEntity_bounded_iff]
  unfold checkEntityBoundedPrepared
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Policy.checkPrepared_eq_decide hpinnedDef]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact forall_congr' fun b => imp_congr_right fun hb => by
    rw [Policy.checkPrepared_eq_decide (hboundsDef b hb), decide_eq_true_eq]

/--
**Statically prepared Patrun-router check under `ContextFixesPlaces`**: uses
`dir.requestBounds` (built once per request instead of per entity!).
-/
def checkEntityBoundedPreparedStatic (order : KeyOrder) (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (who : Identification) (context : Scope)
    (entityKind : EntityKind) (message acting entity : Query) : Bool :=
  decide (kinds.Within (dir.withinContext context) entityKind entity) &&
    ((dir.pinnedEntity kinds (dir.guarded limits.guard owned who.user message)
        who.user entityKind).checkPrepared order message acting entity &&
      (dir.requestBounds kinds limits who context entityKind).all fun b =>
        b.checkPrepared order message acting entity)

/-- **`checkEntityBoundedPreparedStatic` agrees identically with
`AllowsEntityBounded` under `ContextFixesPlaces`.** -/
theorem checkEntityBoundedPreparedStatic_eq_decide {order : KeyOrder}
    (hfixes : kinds.ContextFixesPlaces (dir.withinContext context) entityKind)
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star) :
    dir.checkEntityBoundedPreparedStatic order kinds owned limits who context entityKind
        message acting entity =
      decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
        message acting entity) := by
  have hpinnedDef :
      (dir.pinnedEntity kinds (dir.guarded limits.guard owned who.user message)
        who.user entityKind).Definable :=
    definable_pinnedEntity (fun a => definable_guarded hall a) hwell
  have hreqDef :
      ∀ b ∈ dir.requestBounds kinds limits who context entityKind, b.Definable :=
    definable_requestBounds hbound hparts hwell
  rw [Bool.eq_iff_iff, decide_eq_true_eq,
    allowsEntityBounded_iff_requestBounds hfixes hplaced hfields hcredStar,
    allowsEntityIn_iff_pinnedEntity hplaced hfields hstar, and_assoc]
  unfold checkEntityBoundedPreparedStatic
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Policy.checkPrepared_eq_decide hpinnedDef]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact forall_congr' fun b => imp_congr_right fun hb => by
    rw [Policy.checkPrepared_eq_decide (hreqDef b hb), decide_eq_true_eq]

/-! ## Master switchable end-to-end fast paths -/

variable {known : Known} {declared : List Declaration} {mirrors : List Mirror}
variable {appQuery : Condition} {store : Store} {entities : List Query}

/--
**Switchable end-to-end bounded list pipeline**:
- `useFastPath = false`: runs the plain reference check `Directory.visibleBounded`
  on the entities matching `appQuery`.
- `useFastPath = true`: builds the normalized bounded pushdown condition with
  kept copies (`keptDir`, `keptOwned`), declarations, cross-record mirrors,
  and `appQuery` (`Condition.withQuery`); short-circuits with `[]` (0 store
  reads) if it folds to `Condition.never`; otherwise reads from `store` and
  post-filters with the prepared Patrun-router check `checkEntityBoundedPrepared`.
-/
def fastVisibleBounded (useFastPath : Bool) (order : KeyOrder)
    (dir keptDir : Directory) (kinds : Kinds) (owned keptOwned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (known : Known) (declared : List Declaration) (mirrors : List Mirror)
    (appQuery : Condition) (store : Store) (entities : List Query) : List Query :=
  if !useFastPath then
    dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
      (entities.filter fun e => decide (appQuery.Holds e))
  else
    let cond := appQuery.withQuery
      (keptDir.mirroredConditionBounded kinds keptOwned limits who context entityKind
        known declared mirrors)
    if cond = .never then []
    else
      (store.read entities cond).filter fun e =>
        decide (appQuery.Holds e) &&
          keptDir.checkEntityBoundedPrepared order kinds keptOwned limits who context entityKind
            known.message known.actor e

/--
**Master End-to-End Fast-Path Equivalence Theorem (`fastVisibleBounded`)**:
for BOTH `useFastPath = true` and `useFastPath = false`, `fastVisibleBounded`
returns the exact same list as the plain reference check `Directory.visibleBounded`!
-/
theorem fastVisibleBounded_eq_visibleBounded (useFastPath : Bool) {order : KeyOrder}
    (hfresh : dir.FreshFor owned who.user keptDir keptOwned)
    (hkeeps : store.Keeps)
    (happ : appQuery.WellNamed)
    (hall : ∀ actor, (keptOwned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ d ∈ declared, d.condition.WellNamed)
    (hwellM : ∀ m ∈ mirrors, m.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ d ∈ declared, d.Holds entity)
    (hsynced : ∀ entity ∈ entities, ∀ m ∈ mirrors, m.Synced entity) :
    fastVisibleBounded useFastPath order dir keptDir kinds owned keptOwned limits who context
        entityKind known declared mirrors appQuery store entities =
      dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        (entities.filter fun e => decide (appQuery.Holds e)) := by
  cases useFastPath with
  | false =>
    simp [fastVisibleBounded]
  | true =>
    have hcompEq : keptDir.completed context = dir.completed context := by
      rw [eq_withMemberships hfresh.sameScope, completed_withMemberships]
    have hplacedK : kinds.PlacedChosen (keptDir.completed context) known.actor := by
      rw [hcompEq]; exact hplaced
    have hstarK : ∀ actor scope, HeldIn keptDir who.user actor scope →
        ∀ pair ∈ scope, pair.2 ≠ star := by
      intro actor scope hheld
      rw [eq_withMemberships hfresh.sameScope, heldIn_withMemberships hfresh.covers] at hheld
      exact hstar actor scope hheld
    have hprep : ∀ e,
        keptDir.checkEntityBoundedPrepared order kinds keptOwned limits who context entityKind
            known.message known.actor e =
          decide (keptDir.AllowsEntityBounded kinds keptOwned limits who context entityKind
            known.message known.actor e) := fun e =>
      checkEntityBoundedPrepared_eq_decide hall hbound hparts hwell hplacedK hfields hstarK
    have hcondNamed :
        (keptDir.mirroredConditionBounded kinds keptOwned limits who context entityKind
          known declared mirrors).WellNamed :=
      wellNamed_mirroredConditionBounded hall hbound hparts hwell hnamed hwellM
    have hcondSound :
        (keptDir.mirroredConditionBounded kinds keptOwned limits who context entityKind
          known declared mirrors).SoundOn
          (fun e => decide (keptDir.AllowsEntityBounded kinds keptOwned limits who context
            entityKind known.message known.actor e) = true)
          (entities.filter fun e => decide (appQuery.Holds e)) := by
      intro e he hchk
      have heMem : e ∈ entities := (List.mem_filter.mp he).1
      exact holds_mirroredConditionBounded_of_allowsEntityBounded
        hplacedK hfields hstarK hcredStar (hof e heMem) (hdeclared e heMem) (hsynced e heMem)
        (of_decide_eq_true hchk)
    unfold fastVisibleBounded
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hnever
      rw [← visibleBounded_of_kept hfresh]
      symm
      refine List.eq_nil_iff_forall_not_mem.mpr fun e hmem => ?_
      obtain ⟨hfilt, hallows⟩ := mem_visibleBounded.mp hmem
      obtain ⟨heMem, happHolds⟩ := List.mem_filter.mp hfilt
      have hholds :
          (appQuery.withQuery (keptDir.mirroredConditionBounded kinds keptOwned limits who
            context entityKind known declared mirrors)).Holds e :=
        Condition.holds_withQuery_iff.mpr
          ⟨of_decide_eq_true happHolds,
            holds_mirroredConditionBounded_of_allowsEntityBounded
              hplacedK hfields hstarK hcredStar (hof e heMem) (hdeclared e heMem)
              (hsynced e heMem) hallows⟩
      rw [hnever] at hholds
      exact Condition.not_holds_never hholds
    · have hcongr :
          (store.read entities (appQuery.withQuery
              (keptDir.mirroredConditionBounded kinds keptOwned limits who context entityKind
                known declared mirrors))).filter
            (fun e => decide (appQuery.Holds e) &&
              keptDir.checkEntityBoundedPrepared order kinds keptOwned limits who context
                entityKind known.message known.actor e) =
          (store.read entities (appQuery.withQuery
              (keptDir.mirroredConditionBounded kinds keptOwned limits who context entityKind
                known declared mirrors))).filter
            (fun e => decide (appQuery.Holds e) &&
              decide (keptDir.AllowsEntityBounded kinds keptOwned limits who context entityKind
                known.message known.actor e)) :=
        List.filter_congr fun e _ => by rw [hprep e]
      rw [hcongr, Store.filter_read_withQuery hkeeps happ hcondNamed hcondSound]
      exact visibleBounded_of_kept hfresh

/--
**Switchable end-to-end bounded `LIMIT` pipeline** (using early-stopping
`takePassing` over the pushed-down store stream with prepared Patrun routers).
-/
def fastLimitedBounded (useFastPath : Bool) (order : KeyOrder)
    (dir keptDir : Directory) (kinds : Kinds) (owned keptOwned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (known : Known) (declared : List Declaration) (mirrors : List Mirror)
    (appQuery : Condition) (store : Store) (entities : List Query) (limit : Nat) :
    List Query :=
  if !useFastPath then
    Listing.limited
      (fun e => decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
        known.message known.actor e))
      limit (entities.filter fun e => decide (appQuery.Holds e))
  else
    let cond := appQuery.withQuery
      (keptDir.mirroredConditionBounded kinds keptOwned limits who context entityKind
        known declared mirrors)
    if cond = .never then []
    else
      takePassing
        (fun e => decide (appQuery.Holds e) &&
          keptDir.checkEntityBoundedPrepared order kinds keptOwned limits who context entityKind
            known.message known.actor e)
        limit (store.read entities cond)

/-- **Master `LIMIT` equivalence theorem (`fastLimitedBounded`)**: returns
the exact same limited list as `Listing.limited` for BOTH `useFastPath = true`
and `useFastPath = false`. -/
theorem fastLimitedBounded_eq_limited (useFastPath : Bool) {order : KeyOrder} {limit : Nat}
    (hfresh : dir.FreshFor owned who.user keptDir keptOwned)
    (hkeeps : store.Keeps)
    (happ : appQuery.WellNamed)
    (hall : ∀ actor, (keptOwned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ d ∈ declared, d.condition.WellNamed)
    (hwellM : ∀ m ∈ mirrors, m.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ d ∈ declared, d.Holds entity)
    (hsynced : ∀ entity ∈ entities, ∀ m ∈ mirrors, m.Synced entity) :
    fastLimitedBounded useFastPath order dir keptDir kinds owned keptOwned limits who context
        entityKind known declared mirrors appQuery store entities limit =
      Listing.limited
        (fun e => decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
          known.message known.actor e))
        limit (entities.filter fun e => decide (appQuery.Holds e)) := by
  have hvis := fastVisibleBounded_eq_visibleBounded useFastPath (order := order)
    hfresh hkeeps happ hall hbound hparts hwell hnamed hwellM hplaced hfields hstar hcredStar
    hof hdeclared hsynced
  cases useFastPath with
  | false => simp [fastLimitedBounded]
  | true =>
    unfold fastLimitedBounded
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold fastVisibleBounded at hvis
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvis
    split
    · rename_i hnever
      simp only [hnever, ↓reduceIte] at hvis
      unfold Listing.limited
      change [] = (dir.visibleBounded kinds owned limits who context entityKind
        known.message known.actor (entities.filter fun e => decide (appQuery.Holds e))).take limit
      rw [← hvis]
      simp
    · rename_i hne
      simp only [hne, ↓reduceIte] at hvis
      rw [takePassing_eq_limited]
      unfold Listing.limited
      change _ = (dir.visibleBounded kinds owned limits who context entityKind
        known.message known.actor (entities.filter fun e => decide (appQuery.Holds e))).take limit
      rw [hvis]

/--
**Switchable end-to-end keyed + k-way merged `LIMIT` pipeline**:
- `useFastPath = false`: plain `Listing.limited`.
- `useFastPath = true`: builds the normalized pushdown condition with kept
  copies, declarations, mirrors, and `appQuery`; short-circuits on `.never`;
  enriches its `parts` with `helpers` and plans against `keys`; if a keyed
  plan succeeds, executes `limitedPlan` (k-way ordered merge + early-stopping
  `takePassing` + prepared Patrun-router check); if no keyed plan exists,
  falls back to the plain check!
-/
def fastKeyedLimitedBounded (useFastPath : Bool) (order : KeyOrder)
    (rank : Query → Nat) (keys : Keys) (helpers : List Helper)
    (dir keptDir : Directory) (kinds : Kinds) (owned keptOwned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (known : Known) (declared : List Declaration) (mirrors : List Mirror)
    (appQuery : Condition) (store : Store) (entities : List Query) (limit : Nat) :
    List Query :=
  let plain := Listing.limited
    (fun e => decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
      known.message known.actor e))
    limit (entities.filter fun e => decide (appQuery.Holds e))
  if !useFastPath then plain
  else
    let cond := appQuery.withQuery
      (keptDir.mirroredConditionBounded kinds keptOwned limits who context entityKind
        known declared mirrors)
    if cond = .never then []
    else
      match keys.plan (cond.parts.map (Helper.addAll helpers)) with
      | some reads =>
        limitedPlan rank keys store entities reads
          (fun e => decide (appQuery.Holds e) &&
            keptDir.checkEntityBoundedPrepared order kinds keptOwned limits who context entityKind
              known.message known.actor e)
          limit
      | none => plain

/-- **Master Keyed + K-way Merge + Paged `LIMIT` Equivalence Theorem**:
for BOTH `useFastPath = true` and `useFastPath = false` (whether the keyed
plan succeeds or falls back), `fastKeyedLimitedBounded` equals `Listing.limited`
with the plain reference check! -/
theorem fastKeyedLimitedBounded_eq_limited (useFastPath : Bool) {order : KeyOrder}
    {rank : Query → Nat} {keys : Keys} {helpers : List Helper} {limit : Nat}
    (hrank : StrictRank rank entities)
    (hfresh : dir.FreshFor owned who.user keptDir keptOwned)
    (hkeeps : store.Keeps)
    (happ : appQuery.WellNamed)
    (hall : ∀ actor, (keptOwned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ d ∈ declared, d.condition.WellNamed)
    (hwellM : ∀ m ∈ mirrors, m.WellNamed)
    (hhelperNames : ∀ h ∈ helpers, isFieldName h.name = true)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hhelpers : ∀ entity ∈ entities, ∀ h ∈ helpers, h.Carries entity)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ d ∈ declared, d.Holds entity)
    (hsynced : ∀ entity ∈ entities, ∀ m ∈ mirrors, m.Synced entity) :
    fastKeyedLimitedBounded useFastPath order rank keys helpers dir keptDir kinds owned keptOwned
        limits who context entityKind known declared mirrors appQuery store entities limit =
      Listing.limited
        (fun e => decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
          known.message known.actor e))
        limit (entities.filter fun e => decide (appQuery.Holds e)) := by
  cases useFastPath with
  | false => simp [fastKeyedLimitedBounded]
  | true =>
    have hcompEq : keptDir.completed context = dir.completed context := by
      rw [eq_withMemberships hfresh.sameScope, completed_withMemberships]
    have hplacedK : kinds.PlacedChosen (keptDir.completed context) known.actor := by
      rw [hcompEq]; exact hplaced
    have hstarK : ∀ actor scope, HeldIn keptDir who.user actor scope →
        ∀ pair ∈ scope, pair.2 ≠ star := by
      intro actor scope hheld
      rw [eq_withMemberships hfresh.sameScope, heldIn_withMemberships hfresh.covers] at hheld
      exact hstar actor scope hheld
    have hprep : ∀ e,
        keptDir.checkEntityBoundedPrepared order kinds keptOwned limits who context entityKind
            known.message known.actor e =
          decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
            known.message known.actor e) := fun e => by
      rw [checkEntityBoundedPrepared_eq_decide hall hbound hparts hwell hplacedK hfields hstarK,
        decide_eq_decide]
      exact allowsEntityBounded_of_kept hfresh
    let cond := appQuery.withQuery
      (keptDir.mirroredConditionBounded kinds keptOwned limits who context entityKind
        known declared mirrors)
    have hcondNamed : cond.WellNamed :=
      happ.withQuery (wellNamed_mirroredConditionBounded hall hbound hparts hwell hnamed hwellM)
    have hcondSound :
        cond.SoundOn
          (fun e => (decide (appQuery.Holds e) &&
            keptDir.checkEntityBoundedPrepared order kinds keptOwned limits who context entityKind
              known.message known.actor e) = true)
          entities := by
      intro e he hboth
      obtain ⟨happH, hchk⟩ := Bool.and_eq_true_iff.mp hboth
      rw [hprep e] at hchk
      have hallowK : keptDir.AllowsEntityBounded kinds keptOwned limits who context entityKind
          known.message known.actor e :=
        (allowsEntityBounded_of_kept hfresh).mpr (of_decide_eq_true hchk)
      exact Condition.holds_withQuery_iff.mpr
        ⟨of_decide_eq_true happH,
          holds_mirroredConditionBounded_of_allowsEntityBounded
            hplacedK hfields hstarK hcredStar (hof e he) (hdeclared e he) (hsynced e he) hallowK⟩
    unfold fastKeyedLimitedBounded
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hnever
      have hnil :
          dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
            (entities.filter fun e => decide (appQuery.Holds e)) = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun e hmem => ?_
        obtain ⟨hfilt, hallows⟩ := mem_visibleBounded.mp hmem
        obtain ⟨heMem, happH⟩ := List.mem_filter.mp hfilt
        have hholds : cond.Holds e :=
          hcondSound e heMem (by dsimp only; rw [happH, hprep e, decide_eq_true hallows]; rfl)
        have hnever' : cond = .never := hnever
        rw [hnever'] at hholds
        exact Condition.not_holds_never hholds
      unfold Listing.limited
      change [] = (dir.visibleBounded kinds owned limits who context entityKind known.message
        known.actor (entities.filter fun e => decide (appQuery.Holds e))).take limit
      rw [hnil]
      simp
    · cases hplan : keys.plan (cond.parts.map (Helper.addAll helpers)) with
      | none => rfl
      | some reads =>
        dsimp only
        have hclausesNamed : ∀ c ∈ cond.parts.map (Helper.addAll helpers), c.WellNamed := by
          intro c hc
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
          exact Helper.wellNamed_addAll hhelperNames (hcondNamed.of_mem_parts hp)
        have hclausesSound :
            (Condition.any (cond.parts.map (Helper.addAll helpers))).SoundOn
              (fun e => (decide (appQuery.Holds e) &&
                keptDir.checkEntityBoundedPrepared order kinds keptOwned limits who context
                  entityKind known.message known.actor e) = true)
              entities := by
          intro e he hchk
          obtain ⟨p, hp, hpHolds⟩ := Condition.holds_any_iff.mp (hcondSound.parts e he hchk)
          exact Condition.holds_any_iff.mpr
            ⟨Helper.addAll helpers p, List.mem_map_of_mem hp,
              (Helper.holds_addAll_iff (hhelpers e he)).mpr hpHolds⟩
        rw [limitedPlan_eq_limited hrank hkeeps
          (fun r hr => hclausesNamed r.filter (Keys.filter_mem_of_plan hplan r hr))
          hcarries (Keys.plan_serves hplan) hclausesSound]
        unfold Listing.limited
        rw [List.filter_filter]
        congr 1
        apply List.filter_congr
        intro e _
        rw [hprep e, Bool.and_comm]

end Directory

end SenecaAccess
