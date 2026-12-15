import SenecaAccess.Placed
import SenecaAccess.Both

/-!
# A policy with the ids of a scope

The rule for a request in a context asks two things of each actor of the
reach: whether the request lies in a scope that the actor is held in, and
whether the actor's policy allows the request (`Directory.AllowsEntityIn`,
`Directory.AllowsMessageIn`). This module puts the first question into the
policy. A **pinned policy** is a policy with the ids of a scope: each
granted pattern gains a pin for each kind of the scope, and an exclusion
gains none. It allows a request exactly when the request lies in the scope
and the policy allows it (`Policy.allowsEntity_pinnedEntity`,
`Policy.allowsMessage_pinnedMessage`).

A request is placed in two ways, so there are two forms.

- **For a request on an entity of a kind** (`Kinds.pinsEntity`,
  `Policy.pinnedEntity`). A carried kind is pinned on the field by which
  the kind of entity carries it, which is `id` where the entity is the
  record of an actor of that kind. A chosen kind is pinned on the system
  value with its name. Where the kind of entity does not carry a kind of
  the scope, or the scope names a plain kind or what is no kind of the
  configuration, there are no pins and the pinned policy grants nothing:
  no entity of the kind lies in such a scope
  (`Kinds.not_liesIn_of_pinsEntity_eq_none`).
- **For a message that names no entity** (`pinsMessage`,
  `Policy.pinnedMessage`). Each kind of the scope is pinned on the system
  value with its name.

A granted pattern may name a key that is also pinned. `Policy.both` puts
the two together. The key is kept once, with the pin's value, where the
pattern's value agrees with the pin or is the star, and the pattern is left
out where the two differ. So no pattern of a pinned policy gives a key
twice, and the pinned policy can be defined where the policy can
(`Policy.Definable.pinnedEntity`, `Policy.Definable.pinnedMessage`), in a
configuration that is well named (`Kinds.WellNamed`), and for a message
where the scope names only kinds of the configuration. "Can be defined" is
`Policy.Definable`. A pinned policy names system values of kinds, so
`Policy.defineIn` would refuse it, and it is never put to it: that refusal
is of a policy as it is stored or written by hand, before any pin.

**The rule as one policy.** The pinned policy of a reach is the merge, over
the reach, of the policy of each actor with the ids of a scope that the
actor is held in (`Directory.pinnedEntity`, `Directory.pinnedMessage`). It
depends on no context and on no entity. The rule is what the
specification's own check answers for it:

- for an entity, beside "within"
  (`Directory.allowsEntityIn_iff_pinnedEntity`);
- for an operation, beside "within" for each entity of the operation
  (`Directory.allowsOperationIn_iff_pinnedEntity`);
- for a list, of the entities that are within the context
  (`Directory.visibleIn_eq_pinnedEntity`);
- for a message, beside the condition on the message's own ids
  (`Directory.allowsMessageIn_iff_pinnedMessage`).

Each of the four asks three things, and the last of them a fourth.

- The system values say where the request is (`Kinds.Placed`), and for an
  entity it is enough that they say which chosen kinds the context gives
  (`Kinds.PlacedChosen`).
- For an entity, the facts about the request state no ownership field
  (`Kinds.StatesNoField`), which holds for what the core writes in a
  configuration that is well named (`Kinds.statesNoField_requestFacts`).
- No scope that an actor of the reach is held in gives a kind the id `*`,
  which a pin would read as "any value" (`Directory.NoStarId`). The id may
  be one that a record carries, or an actor's own: the acting user's, or
  that of an actor of a chosen kind. An actor of that id is no actor
  (statement 56 of `sketch/access-resolution/plan.md`, section 1), so this
  holds in a directory with no such actor (`Directory.StarFree.noStarId`),
  and for the scopes that records give (`Directory.noStarId_ofRecords`).
- For a message, each such scope names only kinds of the configuration
  (`Directory.NamesKinds`), which holds for the scopes that records give
  (`Directory.namesKinds_ofRecords`).

The last two are read from the reach, and can be computed. **With its
guard**, the pinned policy is used where they hold, and the rule itself
where they do not (`Directory.AllowsEntityPinned`,
`Directory.AllowsMessagePinned`). It then answers as the rule does whatever
ids the reach holds (`Directory.allowsEntityPinned_iff`,
`Directory.allowsMessagePinned_iff`). Among the scopes that records give
both hold, so the guard is never used there, and the answer is the pinned
policy's (`Directory.StarFree.allowsEntityPinned_iff`,
`Directory.allowsMessagePinned_ofRecords_iff`). The guard is for a
directory that is written by hand.

The policies that are built from stored policies (`Policy.ownedByIn`) can
each be defined, so the pinned policy of a reach can be defined for them
with nothing asked of what is stored
(`Directory.definable_pinnedEntity_ownedByIn`,
`Directory.definable_pinnedMessage_ownedByIn`).
-/

namespace SenecaAccess

open Patrun

namespace Kind

/-- What the configuration says of a kind is well named when the name of the
kind is a name by the grammar of keys, and the ownership field of a carried
kind is a field name. -/
def WellNamed (kind : Kind) : Prop :=
  isNameChars kind.name.toList = true ∧
    match kind.sort with
    | .carried field => isFieldName field = true
    | _ => True

/-- Whether a kind is well named can be computed. -/
instance decidableWellNamed (kind : Kind) : Decidable kind.WellNamed := by
  unfold WellNamed
  split <;> infer_instance

end Kind

namespace Kinds

variable {kinds : Kinds} {entityKind : EntityKind} {entity acting message : Query}
variable {completed scope : Scope}

/-- **The configuration is well named** when each of its kinds is. The pins
of a scope are then under keys that a policy may name. -/
def WellNamed (kinds : Kinds) : Prop :=
  ∀ kind ∈ kinds, kind.WellNamed

/-- Whether the configuration is well named can be computed. -/
instance decidableWellNamed (kinds : Kinds) : Decidable kinds.WellNamed := by
  unfold WellNamed
  infer_instance

/-- A kind that the configuration says something of is one of its kinds, and
has the name that was asked for. -/
theorem mem_of_kind {name : String} {kind : Kind} (hkind : kinds.kind name = some kind) :
    kind ∈ kinds ∧ kind.name = name := by
  unfold Kinds.kind at hkind
  have hname := List.find?_some hkind
  simp only [decide_eq_true_eq] at hname
  exact ⟨List.mem_of_find?_eq_some hkind, hname⟩

/-- In a configuration that is well named, the name of each kind is a name
by the grammar of keys. -/
theorem WellNamed.isNameChars (hwell : kinds.WellNamed) {name : String}
    (hname : name ∈ kinds.map (·.name)) : isNameChars name.toList = true := by
  obtain ⟨kind, hmem, rfl⟩ := List.mem_map.mp hname
  exact (hwell kind hmem).1

/-- In a configuration that is well named, the field by which a kind of
entity carries a kind of actor is a field name. -/
theorem WellNamed.isFieldName (hwell : kinds.WellNamed) {name field : String}
    (hfield : kinds.fieldOf entityKind name = some field) : isFieldName field = true := by
  unfold fieldOf at hfield
  split at hfield
  · rename_i carried hsort
    cases hkind : kinds.kind name with
    | none => rw [hkind] at hsort; cases hsort
    | some kind =>
      rw [hkind] at hsort
      simp only [Option.map_some, Option.some.injEq] at hsort
      have hnamed := (hwell kind (mem_of_kind hkind).1).2
      rw [hsort] at hnamed
      split at hfield
      · cases hfield
        decide
      · split at hfield
        · cases hfield
          exact hnamed
        · cases hfield
  · cases hfield

/--
The facts about a request **state no ownership field** of a kind of entity
when they give no value to the key of a field by which that kind of entity
carries a kind of actor. An ownership field is then read as the entity has
it.
-/
def StatesNoField (kinds : Kinds) (entityKind : EntityKind) (acting : Query) : Prop :=
  ∀ name field, kinds.fieldOf entityKind name = some field → acting (markField field) = none

/-- The facts state no ownership field exactly when they state none for a
kind that the configuration names. No other name has such a field. -/
theorem statesNoField_iff :
    kinds.StatesNoField entityKind acting ↔
      ∀ kind ∈ kinds, ((kinds.fieldOf entityKind kind.name).bind fun field =>
        acting (markField field)) = none := by
  constructor
  · intro h kind _
    cases hfield : kinds.fieldOf entityKind kind.name with
    | none => rfl
    | some field => exact h kind.name field hfield
  · intro h name field hfield
    cases hkind : kinds.kind name with
    | none => simp [fieldOf, hkind] at hfield
    | some kind =>
      obtain ⟨hmem, hname⟩ := mem_of_kind hkind
      have hnone := h kind hmem
      rw [hname, hfield] at hnone
      exact hnone

/-- Whether the facts about a request state an ownership field can be
computed. -/
instance decidableStatesNoField (kinds : Kinds) (entityKind : EntityKind) (acting : Query) :
    Decidable (kinds.StatesNoField entityKind acting) :=
  decidable_of_iff _ statesNoField_iff.symm

/--
**What the core writes states no ownership field**, where the configuration
is well named. The core writes the record of the acting user under the name
`actor`, and never under the key of a field of the entity.
-/
theorem statesNoField_requestFacts (hwell : kinds.WellNamed)
    (system actorFields : List (String × Value)) :
    kinds.StatesNoField entityKind (queryOf (requestFacts system actorFields)) := by
  intro name field hfield
  rw [queryOf_requestFacts_of_stored system actorFields (sourceOf_markField field)]
  exact queryOf_actorFacts_markField actorFields (hwell.isFieldName hfield)

/-! ## The pins, for a request on an entity -/

/--
**The pin of one pair of a scope, for a request on an entity of a kind.** A
carried kind is pinned on the field by which the kind of entity carries it,
and has no pin where the kind of entity does not carry it. A chosen kind is
pinned on the system value with its name. No other kind has a pin.
-/
def pinEntity (kinds : Kinds) (entityKind : EntityKind) (pair : String × Value) :
    Option (Key × Value) :=
  match (kinds.kind pair.1).map Kind.sort with
  | some (.carried _) =>
    (kinds.fieldOf entityKind pair.1).map fun field => (markField field, pair.2)
  | some .chosen => some (markSystem pair.1, pair.2)
  | _ => none

/-- **The pins of a scope, for a request on an entity of a kind**: the pin
of each pair of the scope, as one pattern. There are none where some pair
of the scope has no pin. -/
def pinsEntity (kinds : Kinds) (entityKind : EntityKind) : Scope → Option Pattern
  | [] => some []
  | pair :: rest =>
    (kinds.pinEntity entityKind pair).bind fun pin =>
      (pinsEntity kinds entityKind rest).map (pin :: ·)

/-- Each of the pins of a scope is the pin of a pair of the scope. -/
theorem mem_pinsEntity : ∀ {scope : Scope} {pins : Pattern},
    kinds.pinsEntity entityKind scope = some pins →
      ∀ pin ∈ pins, ∃ pair ∈ scope, kinds.pinEntity entityKind pair = some pin
  | [], pins, hpins, pin, hmem => by
    simp only [pinsEntity, Option.some.injEq] at hpins
    subst hpins
    exact absurd hmem List.not_mem_nil
  | pair :: rest, pins, hpins, pin, hmem => by
    simp only [pinsEntity] at hpins
    cases hpin : kinds.pinEntity entityKind pair with
    | none => rw [hpin] at hpins; cases hpins
    | some first =>
      rw [hpin] at hpins
      simp only [Option.bind_some] at hpins
      cases hrest : kinds.pinsEntity entityKind rest with
      | none => rw [hrest] at hpins; cases hpins
      | some restPins =>
        rw [hrest] at hpins
        simp only [Option.map_some, Option.some.injEq] at hpins
        subst hpins
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact ⟨pair, List.mem_cons_self, hpin⟩
        · obtain ⟨other, hother, hsome⟩ := mem_pinsEntity hrest pin htail
          exact ⟨other, List.mem_cons_of_mem _ hother, hsome⟩

/-- In a configuration that is well named, a pin is under a key that a
policy may name. -/
theorem isPolicyKey_of_pinEntity (hwell : kinds.WellNamed) {pair : String × Value}
    {pin : Key × Value} (hpin : kinds.pinEntity entityKind pair = some pin) :
    isPolicyKey pin.1 = true := by
  unfold pinEntity at hpin
  split at hpin
  · cases hfield : kinds.fieldOf entityKind pair.1 with
    | none => rw [hfield] at hpin; cases hpin
    | some held =>
      rw [hfield] at hpin
      simp only [Option.map_some, Option.some.injEq] at hpin
      subst hpin
      exact isPolicyKey_markField (hwell.isFieldName hfield)
  · rename_i hsort
    simp only [Option.some.injEq] at hpin
    subst hpin
    exact isPolicyKey_markSystem (hwell.isNameChars (mem_names_of_sort hsort))
  · cases hpin

/-- The pin of a pair whose id is not `*` matches exactly when the entity
gives the pair. The system values say which chosen kinds the context gives,
the completed context gives each kind one id at most, and the facts about
the request state no ownership field. -/
theorem matches_pinEntity (hplaced : kinds.PlacedChosen completed acting)
    (hone : OneEach completed) (hfields : kinds.StatesNoField entityKind acting)
    {pair : String × Value}
    {pin : Key × Value} (hstar : pair.2 ≠ star)
    (hpin : kinds.pinEntity entityKind pair = some pin) :
    Matches [pin] (gather message acting entity) ↔
      kinds.Gives completed entityKind entity pair := by
  unfold pinEntity at hpin
  unfold Gives
  split at hpin
  · rename_i field hsort
    rw [hsort]
    simp only
    cases hfield : kinds.fieldOf entityKind pair.1 with
    | none => rw [hfield] at hpin; cases hpin
    | some held =>
      rw [hfield] at hpin
      simp only [Option.map_some, Option.some.injEq] at hpin
      subst hpin
      rw [matches_pair_iff, gather_of_stored (sourceOf_markField held),
        hfields pair.1 held hfield, Option.none_or]
      unfold carriedId
      rw [hfield]
      simp only [Option.bind_some]
      constructor
      · rintro ⟨found, hfound, hvalue | hvalue⟩
        · exact absurd hvalue hstar
        · rw [hfound, hvalue]
      · intro hfound
        exact ⟨pair.2, hfound, .inr rfl⟩
  · rename_i hsort
    rw [hsort]
    simp only [Option.some.injEq] at hpin
    subst hpin
    have hgiven := hplaced.eq_some_iff hone (id := pair.2) hsort
    rw [matches_pair_iff, gather_of_system (sourceOf_markSystem pair.1)]
    simp only
    constructor
    · rintro ⟨found, hfound, hvalue | hvalue⟩
      · exact absurd hvalue hstar
      · exact hgiven.mp (by rw [hfound, hvalue])
    · intro hmem
      exact ⟨pair.2, hgiven.mpr hmem, .inr rfl⟩
  · cases hpin

/-- **The pins of a scope match exactly when the entity lies in the
scope**, where the scope has pins and gives no kind the id `*`. The system
values say which chosen kinds the context gives, the completed context
gives each kind one id at most, and the facts about the request state no
ownership field. -/
theorem matches_pinsEntity (hplaced : kinds.PlacedChosen completed acting)
    (hone : OneEach completed) (hfields : kinds.StatesNoField entityKind acting) :
    ∀ {scope : Scope} {pins : Pattern}, (∀ pair ∈ scope, pair.2 ≠ star) →
      kinds.pinsEntity entityKind scope = some pins →
      (Matches pins (gather message acting entity) ↔
        kinds.LiesIn completed entityKind entity scope)
  | [], pins, _, hpins => by
    simp only [pinsEntity, Option.some.injEq] at hpins
    subst hpins
    exact ⟨fun _ => liesIn_nil, fun _ => matches_nil _⟩
  | pair :: rest, pins, hstar, hpins => by
    simp only [pinsEntity] at hpins
    cases hpin : kinds.pinEntity entityKind pair with
    | none => rw [hpin] at hpins; cases hpins
    | some pin =>
      rw [hpin] at hpins
      simp only [Option.bind_some] at hpins
      cases hrest : kinds.pinsEntity entityKind rest with
      | none => rw [hrest] at hpins; cases hpins
      | some restPins =>
        rw [hrest] at hpins
        simp only [Option.map_some, Option.some.injEq] at hpins
        subst hpins
        rw [matches_cons_iff,
          matches_pinEntity hplaced hone hfields (hstar pair List.mem_cons_self) hpin,
          matches_pinsEntity hplaced hone hfields
            (fun other hmem => hstar other (List.mem_cons_of_mem _ hmem)) hrest]
        unfold LiesIn
        constructor
        · rintro ⟨hhead, htail⟩ other hmem
          rcases List.mem_cons.mp hmem with rfl | hin
          · exact hhead
          · exact htail other hin
        · intro hall
          exact ⟨hall pair List.mem_cons_self,
            fun other hmem => hall other (List.mem_cons_of_mem _ hmem)⟩

/-- **No entity of the kind lies in a scope that has no pins.** -/
theorem not_liesIn_of_pinsEntity_eq_none :
    ∀ {scope : Scope}, kinds.pinsEntity entityKind scope = none →
      ¬ kinds.LiesIn completed entityKind entity scope
  | pair :: rest, hnone, hlies => by
    simp only [pinsEntity] at hnone
    cases hpin : kinds.pinEntity entityKind pair with
    | none =>
      have hgives := hlies pair List.mem_cons_self
      unfold pinEntity at hpin
      unfold Gives at hgives
      split at hpin
      · rename_i field hsort
        rw [hsort] at hgives
        simp only at hgives
        unfold carriedId at hgives
        cases hfield : kinds.fieldOf entityKind pair.1 with
        | none => rw [hfield] at hgives; cases hgives
        | some held => rw [hfield] at hpin; cases hpin
      · cases hpin
      · rename_i hcarried hchosen
        split at hgives
        · rename_i field hsort
          exact hcarried field hsort
        · rename_i hsort
          exact hchosen hsort
        · exact hgives
    | some pin =>
      rw [hpin] at hnone
      simp only [Option.bind_some] at hnone
      cases hrest : kinds.pinsEntity entityKind rest with
      | none =>
        exact not_liesIn_of_pinsEntity_eq_none hrest
          fun other hmem => hlies other (List.mem_cons_of_mem _ hmem)
      | some restPins => rw [hrest] at hnone; cases hnone

/-- **The entities of an operation are within a context**: the entity that
is loaded, removed or created, and for an update the entity as it is
stored and the entity as it would be written. -/
def WithinOperation (kinds : Kinds) (context : Scope) (entityKind : EntityKind) :
    EntityOperation → Prop
  | .load stored => kinds.Within context entityKind stored
  | .remove stored => kinds.Within context entityKind stored
  | .create created => kinds.Within context entityKind created
  | .update stored updated =>
    kinds.Within context entityKind stored ∧ kinds.Within context entityKind updated

/-- Whether the entities of an operation are within a context can be
computed. -/
instance decidableWithinOperation (kinds : Kinds) (context : Scope) (entityKind : EntityKind)
    (operation : EntityOperation) :
    Decidable (kinds.WithinOperation context entityKind operation) := by
  cases operation <;> unfold WithinOperation <;> infer_instance

end Kinds

namespace Policy

variable {kinds : Kinds} {entityKind : EntityKind} {entity acting message : Query}
variable {completed scope : Scope} {policy : Policy}

/-- **What a policy and one grant both allow gives each key once where the
policy does**, whatever the grant repeats. -/
theorem KeyedOnce.both_grant (hpolicy : policy.KeyedOnce) (granted : Permission) :
    (Policy.both policy (grant granted)).KeyedOnce := by
  intro pattern hmem
  obtain ⟨left, hleft, right, hright, hcases⟩ := mem_patterns_both hmem
  have hsecond : right = (granted, []) := by simpa [clauses] using hright
  rcases hcases with hgrant | hexcluded | hexcluded
  · exact Permission.nodup_keys_both
      (fun inner hinner => hpolicy inner (mem_patterns_of_mem_clauses hleft (.inl hinner)))
      pattern hgrant
  · exact hpolicy pattern (mem_patterns_of_mem_clauses hleft (.inr hexcluded))
  · rw [hsecond] at hexcluded
    exact absurd hexcluded List.not_mem_nil

/-- **What a policy and one pattern both allow can be defined** where the
policy can, and the pattern is under keys that a policy may name. The
pattern may give a key twice. -/
theorem Definable.both_grant (hpolicy : policy.Definable) {pins : Pattern}
    (hkeys : ∀ pin ∈ pins, isPolicyKey pin.1 = true) :
    (Policy.both policy (grant [pins])).Definable := by
  refine ⟨WellFormed.both hpolicy.1 ?_, KeyedOnce.both_grant hpolicy.2 [pins]⟩
  intro key hkey
  simp only [keys, patterns, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hkey
  obtain ⟨pin, hpin, rfl⟩ := List.mem_map.mp hkey
  exact hkeys pin hpin

/-! ## The pinned policy, for a request on an entity -/

/--
**A policy with the ids of a scope, for a request on an entity of a kind.**
Each granted pattern gains the pins of the scope, and an exclusion gains
none. A granted pattern that names a key which is also pinned keeps it
once, with the pin's value, where its own value agrees with the pin or is
the star. The pattern is left out where the two differ. Where the scope has
no pins for the kind of entity, it is the policy that grants nothing.
-/
def pinnedEntity (kinds : Kinds) (entityKind : EntityKind) (scope : Scope) (policy : Policy) :
    Policy :=
  match kinds.pinsEntity entityKind scope with
  | some pins => both policy (grant [pins])
  | none => nothing

/--
**The pinned policy allows an entity exactly when the entity lies in the
scope and the policy allows it.** The system values say which chosen kinds
the context gives, the completed context gives each kind one id at most,
the facts about the request state no ownership field, and the scope gives
no kind the id `*`.
-/
theorem allowsEntity_pinnedEntity (hplaced : kinds.PlacedChosen completed acting)
    (hone : OneEach completed) (hfields : kinds.StatesNoField entityKind acting)
    (hstar : ∀ pair ∈ scope, pair.2 ≠ star) :
    (policy.pinnedEntity kinds entityKind scope).AllowsEntity message acting entity ↔
      kinds.LiesIn completed entityKind entity scope ∧
        policy.AllowsEntity message acting entity := by
  unfold pinnedEntity
  cases hpins : kinds.pinsEntity entityKind scope with
  | none =>
    simp only
    constructor
    · intro h
      exact absurd h not_allowsEntity_nothing
    · rintro ⟨hlies, _⟩
      exact absurd hlies (Kinds.not_liesIn_of_pinsEntity_eq_none hpins)
  | some pins =>
    simp only
    rw [allowsEntity_both_iff, allowsEntity_grant, Permission.permits_singleton,
      Kinds.matches_pinsEntity hplaced hone hfields hstar hpins]
    exact And.comm

/-- **The pinned policy can be defined where the policy can**, in a
configuration that is well named. No pattern of it gives a key twice,
whatever key the policy names that is also pinned. -/
theorem Definable.pinnedEntity (hpolicy : policy.Definable) (hwell : kinds.WellNamed) :
    (policy.pinnedEntity kinds entityKind scope).Definable := by
  unfold Policy.pinnedEntity
  cases hpins : kinds.pinsEntity entityKind scope with
  | none => exact definable_nothing
  | some pins =>
    refine Definable.both_grant hpolicy fun pin hpin => ?_
    obtain ⟨pair, _, hsome⟩ := Kinds.mem_pinsEntity hpins pin hpin
    exact Kinds.isPolicyKey_of_pinEntity hwell hsome

end Policy

/-! ## The pinned policy, for a message that names no entity -/

/-- **The pins of a scope, for a message that names no entity**: each kind
of the scope on the system value with its name. -/
def pinsMessage (scope : Scope) : Pattern :=
  scope.map fun pair => (markSystem pair.1, pair.2)

namespace Policy

variable {kinds : Kinds} {completed scope : Scope} {acting message : Query} {policy : Policy}

/-- **The pins of a scope match exactly when the message lies in the
scope**, where the scope names only kinds of the configuration and gives
none the id `*`. The system values say where the request is, and the
completed context gives each kind one id at most. -/
theorem matches_pinsMessage (hplaced : kinds.Placed completed acting) (hone : OneEach completed)
    (hkinds : ∀ pair ∈ scope, pair.1 ∈ kinds.map (·.name))
    (hstar : ∀ pair ∈ scope, pair.2 ≠ star) :
    Matches (pinsMessage scope) (gatherMessage message acting) ↔
      MessageLiesIn completed scope := by
  constructor
  · intro hmatch pair hmem
    obtain ⟨found, hfound, hvalue⟩ :=
      hmatch (markSystem pair.1, pair.2) (List.mem_map.mpr ⟨pair, hmem, rfl⟩)
    rw [gatherMessage_of_system (sourceOf_markSystem pair.1)] at hfound
    rcases hvalue with hvalue | hvalue
    · exact absurd hvalue (hstar pair hmem)
    · exact (hplaced.eq_some_iff hone (hkinds pair hmem)).mp (by rw [hfound, hvalue])
  · intro hlies pin hpin
    obtain ⟨pair, hmem, rfl⟩ := List.mem_map.mp hpin
    refine ⟨pair.2, ?_, .inr rfl⟩
    rw [gatherMessage_of_system (sourceOf_markSystem pair.1)]
    exact (hplaced.eq_some_iff hone (hkinds pair hmem)).mpr (hlies pair hmem)

/--
**A policy with the ids of a scope, for a message that names no entity.**
Each granted pattern gains the pins of the scope, and an exclusion gains
none.
-/
def pinnedMessage (scope : Scope) (policy : Policy) : Policy :=
  both policy (grant [pinsMessage scope])

/--
**The pinned policy allows a message exactly when the message lies in the
scope and the policy allows it.** The system values say where the request
is, the completed context gives each kind one id at most, and the scope
names only kinds of the configuration and gives none the id `*`.
-/
theorem allowsMessage_pinnedMessage (hplaced : kinds.Placed completed acting)
    (hone : OneEach completed) (hkinds : ∀ pair ∈ scope, pair.1 ∈ kinds.map (·.name))
    (hstar : ∀ pair ∈ scope, pair.2 ≠ star) :
    (policy.pinnedMessage scope).AllowsMessage message acting ↔
      MessageLiesIn completed scope ∧ policy.AllowsMessage message acting := by
  unfold pinnedMessage
  rw [allowsMessage_both_iff, allowsMessage_grant, Permission.permits_singleton,
    matches_pinsMessage hplaced hone hkinds hstar]
  exact And.comm

/-- **The pinned policy can be defined where the policy can**, in a
configuration that is well named, for a scope that names only kinds of the
configuration. -/
theorem Definable.pinnedMessage (hpolicy : policy.Definable) (hwell : kinds.WellNamed)
    (hkinds : ∀ pair ∈ scope, pair.1 ∈ kinds.map (·.name)) :
    (policy.pinnedMessage scope).Definable := by
  refine Definable.both_grant hpolicy fun pin hpin => ?_
  obtain ⟨pair, hmem, rfl⟩ := List.mem_map.mp hpin
  exact isPolicyKey_markSystem (hwell.isNameChars (hkinds pair hmem))

end Policy

/-! ## The rule as one policy -/

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy}
variable {user actor : Actor} {context scope : Scope} {entityKind : EntityKind}
variable {message acting load entity : Query} {entities : List Query}
variable {operation : EntityOperation}

/--
**No scope of the reach gives a kind the id `*`**: no scope that an actor of
the user's reach is held in. A pin with that id would be read as the star,
which matches every id, while the rule compares the id as a value. The id
may be one that a record carries, or the own id of an actor.
-/
def NoStarId (dir : Directory) (user : Actor) : Prop :=
  ∀ held ∈ dir.reach user, ∀ pair ∈ held.2, pair.2 ≠ star

/-- Whether a scope of the reach gives a kind the id `*` can be computed. -/
instance decidableNoStarId (dir : Directory) (user : Actor) : Decidable (dir.NoStarId user) := by
  unfold NoStarId
  infer_instance

/-- The condition, in the words in which the theorems ask it. -/
theorem noStarId_iff :
    dir.NoStarId user ↔
      ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star :=
  ⟨fun h actor scope hheld => h (actor, scope) (mem_reach.mpr hheld),
    fun h held hmem => h held.1 held.2 (mem_reach.mp hmem)⟩

/-- **In a directory with no actor whose id is the text `*`, no scope of a
reach gives a kind that id** (statement 56 of
`sketch/access-resolution/plan.md`, section 1). -/
theorem StarFree.noStarId (hfree : dir.StarFree) : dir.NoStarId user :=
  noStarId_iff.mpr fun _ _ hheld => hfree.ne_star_of_heldIn hheld

/--
**Each scope of the reach names only kinds of the configuration**: each
scope that an actor of the user's reach is held in.
-/
def NamesKinds (dir : Directory) (kinds : Kinds) (user : Actor) : Prop :=
  ∀ held ∈ dir.reach user, ∀ pair ∈ held.2, pair.1 ∈ kinds.map (·.name)

/-- Whether each scope of the reach names only kinds can be computed. -/
instance decidableNamesKinds (dir : Directory) (kinds : Kinds) (user : Actor) :
    Decidable (dir.NamesKinds kinds user) := by
  unfold NamesKinds
  infer_instance

/-- The condition, in the words in which the theorems ask it. -/
theorem namesKinds_iff :
    dir.NamesKinds kinds user ↔
      ∀ actor scope, HeldIn dir user actor scope →
        ∀ pair ∈ scope, pair.1 ∈ kinds.map (·.name) :=
  ⟨fun h actor scope hheld => h (actor, scope) (mem_reach.mpr hheld),
    fun h held hmem => h held.1 held.2 (mem_reach.mp hmem)⟩

/--
**The pinned policy of a reach, for a kind of entity**: the merge, over the
reach, of the policy of each actor with the ids of a scope that the actor
is held in. An actor that is held in two scopes gives two. It is the same
for every entity of the kind and for every context.
-/
def pinnedEntity (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (user : Actor)
    (entityKind : EntityKind) : Policy :=
  Policy.merge ((dir.reach user).map fun pair =>
    (owned pair.1).pinnedEntity kinds entityKind pair.2)

/--
**For an entity, the rule is what the entity check answers for the merge of
the pinned policies**, beside "within". The system values say which chosen
kinds the context gives, the facts about the request state no ownership
field, and no scope that an actor is held in gives a kind the id `*`.
-/
theorem allowsEntityIn_iff_pinnedEntity
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star) :
    dir.AllowsEntityIn kinds owned user context entityKind message acting entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        (dir.pinnedEntity kinds owned user entityKind).AllowsEntity message acting entity := by
  unfold AllowsEntityIn pinnedEntity InForce
  rw [Policy.allowsEntity_merge]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨actor, ⟨scope, hheld, hlies⟩, hallows⟩
    exact ⟨_, List.mem_map.mpr ⟨(actor, scope), mem_reach.mpr hheld, rfl⟩,
      (Policy.allowsEntity_pinnedEntity hplaced oneEach_completed hfields
        (hstar actor scope hheld)).mpr ⟨hlies, hallows⟩⟩
  · rintro ⟨policy, hmem, hallows⟩
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hmem
    have hheld : HeldIn dir user pair.1 pair.2 := mem_reach.mp hpair
    obtain ⟨hlies, hown⟩ :=
      (Policy.allowsEntity_pinnedEntity hplaced oneEach_completed hfields
        (hstar pair.1 pair.2 hheld)).mp hallows
    exact ⟨pair.1, ⟨pair.2, hheld, hlies⟩, hown⟩

/--
**For an operation, the rule is what the check of the operation answers for
the merge of the pinned policies**, beside "within" for each entity of the
operation. The system values say which chosen kinds the context gives, the
facts about the request state no ownership field, and no scope that an
actor is held in gives a kind the id `*`.
-/
theorem allowsOperationIn_iff_pinnedEntity
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star) :
    dir.AllowsOperationIn kinds owned user context entityKind message acting operation ↔
      kinds.WithinOperation (dir.withinContext context) entityKind operation ∧
        (dir.pinnedEntity kinds owned user entityKind).AllowsOperation message acting
          operation := by
  have hentity : ∀ entity,
      dir.AllowsEntityIn kinds owned user context entityKind message acting entity ↔
        kinds.Within (dir.withinContext context) entityKind entity ∧
          (dir.pinnedEntity kinds owned user entityKind).AllowsEntity message acting entity :=
    fun _ => allowsEntityIn_iff_pinnedEntity hplaced hfields hstar
  cases operation with
  | load stored => exact hentity stored
  | remove stored => exact hentity stored
  | create created => exact hentity created
  | update stored updated =>
    show _ ∧ _ ↔ _
    rw [hentity stored, hentity updated]
    exact ⟨fun ⟨⟨hfirst, hallowed⟩, hsecond, hother⟩ => ⟨⟨hfirst, hsecond⟩, hallowed, hother⟩,
      fun ⟨⟨hfirst, hsecond⟩, hallowed, hother⟩ => ⟨⟨hfirst, hallowed⟩, hsecond, hother⟩⟩

/--
**For a list, the rule shows what the merge of the pinned policies shows,
of the entities that are within the context.** The system values say which
chosen kinds the context gives, the facts about the request state no
ownership field, and no scope that an actor is held in gives a kind the id
`*`.
-/
theorem visibleIn_eq_pinnedEntity
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star) :
    dir.visibleIn kinds owned user context entityKind load acting entities =
      ((dir.pinnedEntity kinds owned user entityKind).visible load acting entities).filter
        fun entity => decide (kinds.Within (dir.withinContext context) entityKind entity) := by
  unfold visibleIn Policy.visible
  rw [List.filter_filter]
  apply List.filter_congr
  intro entity _
  have hentity := allowsEntityIn_iff_pinnedEntity (owned := owned) (message := load)
    (entity := entity) hplaced hfields hstar
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  exact hentity

/-- **The pinned policy of a reach can be defined where the policy of each
actor can**, in a configuration that is well named. -/
theorem definable_pinnedEntity (hall : ∀ actor, (owned actor).Definable)
    (hwell : kinds.WellNamed) : (dir.pinnedEntity kinds owned user entityKind).Definable := by
  apply Policy.Definable.merge
  intro policy hmem
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hmem
  exact (hall pair.1).pinnedEntity hwell

/--
**The pinned policy of a reach, for a message that names no entity**: the
merge, over the reach, of the policy of each actor with the ids of a scope
that the actor is held in. It is the same for every message and for every
context.
-/
def pinnedMessage (dir : Directory) (owned : Actor → Policy) (user : Actor) : Policy :=
  Policy.merge ((dir.reach user).map fun pair => (owned pair.1).pinnedMessage pair.2)

/--
**For a message, the rule is what the message check answers for the merge
of the pinned policies**, beside the condition on the message's own ids.
The system values say where the request is, and each scope that an actor is
held in names only kinds of the configuration and gives none the id `*`.
-/
theorem allowsMessageIn_iff_pinnedMessage
    (hplaced : kinds.Placed (dir.completedFor user context) acting)
    (hkinds : ∀ actor scope, HeldIn dir user actor scope →
      ∀ pair ∈ scope, pair.1 ∈ kinds.map (·.name))
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star) :
    dir.AllowsMessageIn kinds owned user context message acting ↔
      kinds.Repeats (dir.completedFor user context) message ∧
        (dir.pinnedMessage owned user).AllowsMessage message acting := by
  unfold AllowsMessageIn pinnedMessage InForceMessage
  rw [Policy.allowsMessage_merge]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨actor, ⟨scope, hheld, hlies⟩, hallows⟩
    exact ⟨_, List.mem_map.mpr ⟨(actor, scope), mem_reach.mpr hheld, rfl⟩,
      (Policy.allowsMessage_pinnedMessage hplaced oneEach_completedFor (hkinds actor scope hheld)
        (hstar actor scope hheld)).mpr ⟨hlies, hallows⟩⟩
  · rintro ⟨policy, hmem, hallows⟩
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hmem
    have hheld : HeldIn dir user pair.1 pair.2 := mem_reach.mp hpair
    obtain ⟨hlies, hown⟩ :=
      (Policy.allowsMessage_pinnedMessage hplaced oneEach_completedFor
        (hkinds pair.1 pair.2 hheld) (hstar pair.1 pair.2 hheld)).mp hallows
    exact ⟨pair.1, ⟨pair.2, hheld, hlies⟩, hown⟩

/-- **The pinned policy of a reach, for a message, can be defined where the
policy of each actor can**, in a configuration that is well named, where
each scope that an actor is held in names only kinds of the
configuration. -/
theorem definable_pinnedMessage (hall : ∀ actor, (owned actor).Definable)
    (hwell : kinds.WellNamed)
    (hkinds : ∀ actor scope, HeldIn dir user actor scope →
      ∀ pair ∈ scope, pair.1 ∈ kinds.map (·.name)) :
    (dir.pinnedMessage owned user).Definable := by
  apply Policy.Definable.merge
  intro policy hmem
  obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hmem
  exact (hall pair.1).pinnedMessage hwell (hkinds pair.1 pair.2 (mem_reach.mp hpair))

/-! ### The pinned policy with its guard -/

/--
**The answer by the pinned policy, with its guard, for an entity.** Where
no scope of the reach gives a kind the id `*`, it is "within" and the
entity check of the pinned policy of the reach. Where one does, the pinned
policy is not used, and it is the rule itself.
-/
def AllowsEntityPinned (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (user : Actor)
    (context : Scope) (entityKind : EntityKind) (message acting entity : Query) : Prop :=
  if dir.NoStarId user then
    kinds.Within (dir.withinContext context) entityKind entity ∧
      (dir.pinnedEntity kinds owned user entityKind).AllowsEntity message acting entity
  else dir.AllowsEntityIn kinds owned user context entityKind message acting entity

/-- Whether the pinned policy with its guard allows an entity can be
computed. -/
instance decidableAllowsEntityPinned (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (user : Actor) (context : Scope) (entityKind : EntityKind) (message acting entity : Query) :
    Decidable
      (dir.AllowsEntityPinned kinds owned user context entityKind message acting entity) := by
  unfold AllowsEntityPinned
  infer_instance

/--
**With its guard, the pinned policy answers as the rule does for an entity,
whatever ids the reach holds.** The system values say which chosen kinds
the context gives, and the facts about the request state no ownership
field.
-/
theorem allowsEntityPinned_iff
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting) :
    dir.AllowsEntityPinned kinds owned user context entityKind message acting entity ↔
      dir.AllowsEntityIn kinds owned user context entityKind message acting entity := by
  unfold AllowsEntityPinned
  split
  · rename_i hstar
    exact (allowsEntityIn_iff_pinnedEntity hplaced hfields (noStarId_iff.mp hstar)).symm
  · exact Iff.rfl

/--
**In a directory with no actor whose id is the text `*`, the pinned policy
needs no guard for an entity** (statement 56). With its guard, the answer
is "within" and the entity check of the pinned policy of the reach.
-/
theorem StarFree.allowsEntityPinned_iff (hfree : dir.StarFree) :
    dir.AllowsEntityPinned kinds owned user context entityKind message acting entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        (dir.pinnedEntity kinds owned user entityKind).AllowsEntity message acting entity := by
  unfold AllowsEntityPinned
  simp only [hfree.noStarId (user := user), ↓reduceIte]

/-- **The pinned policy of the reach of a user whose id is the text `*`
is the policy that grants nothing**, in a directory with no actor of that
id: the reach is empty. -/
theorem StarFree.pinnedEntity_eq_nothing_of_user_star (hfree : dir.StarFree)
    (hid : user.id = star) :
    dir.pinnedEntity kinds owned user entityKind = Policy.nothing := by
  unfold pinnedEntity
  rw [hfree.reach_eq_nil_of_user_star hid]
  rfl

/-- The same for a message that names no entity. -/
theorem StarFree.pinnedMessage_eq_nothing_of_user_star (hfree : dir.StarFree)
    (hid : user.id = star) : dir.pinnedMessage owned user = Policy.nothing := by
  unfold pinnedMessage
  rw [hfree.reach_eq_nil_of_user_star hid]
  rfl

/--
**The answer by the pinned policy, with its guard, for a message that
names no entity.** Where no scope of the reach gives a kind the id `*`, and
each names only kinds of the configuration, it is the condition on the
message's own ids and the message check of the pinned policy of the reach.
Otherwise the pinned policy is not used, and it is the rule itself.
-/
def AllowsMessagePinned (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (user : Actor) (context : Scope) (message acting : Query) : Prop :=
  if dir.NoStarId user ∧ dir.NamesKinds kinds user then
    kinds.Repeats (dir.completedFor user context) message ∧
      (dir.pinnedMessage owned user).AllowsMessage message acting
  else dir.AllowsMessageIn kinds owned user context message acting

/-- Whether the pinned policy with its guard allows a message can be
computed. -/
instance decidableAllowsMessagePinned (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (user : Actor) (context : Scope) (message acting : Query) :
    Decidable (dir.AllowsMessagePinned kinds owned user context message acting) := by
  unfold AllowsMessagePinned
  infer_instance

/--
**With its guard, the pinned policy answers as the rule does for a message,
whatever the scopes of the reach hold.** The system values say where the
request is.
-/
theorem allowsMessagePinned_iff
    (hplaced : kinds.Placed (dir.completedFor user context) acting) :
    dir.AllowsMessagePinned kinds owned user context message acting ↔
      dir.AllowsMessageIn kinds owned user context message acting := by
  unfold AllowsMessagePinned
  split
  · rename_i hguard
    exact (allowsMessageIn_iff_pinnedMessage hplaced (namesKinds_iff.mp hguard.2)
      (noStarId_iff.mp hguard.1)).symm
  · exact Iff.rfl

/-! ### The policies that are built from stored policies -/

/-- **The pinned policy of a reach can be defined for the policies that are
built from stored policies** (`Policy.ownedByIn`), in a configuration that
is well named. Nothing is asked of the stored policies: one that cannot be
defined, or that names a system value of a kind, gives the policy that
grants nothing. -/
theorem definable_pinnedEntity_ownedByIn {stored : Actor → Option StoredPolicy} {id : Value}
    (hwell : kinds.WellNamed) :
    (dir.pinnedEntity kinds (Policy.ownedByIn kinds stored id) user entityKind).Definable :=
  definable_pinnedEntity (fun _ => Policy.definable_ownedByIn) hwell

/-- **So can the pinned policy of a reach for a message**, in a
configuration that is well named, where each scope of the reach names only
kinds of the configuration. -/
theorem definable_pinnedMessage_ownedByIn {stored : Actor → Option StoredPolicy} {id : Value}
    (hwell : kinds.WellNamed) (hkinds : dir.NamesKinds kinds user) :
    (dir.pinnedMessage (Policy.ownedByIn kinds stored id) user).Definable :=
  definable_pinnedMessage (fun _ => Policy.definable_ownedByIn) hwell (namesKinds_iff.mp hkinds)

/-! ### The scopes that records give -/

variable {records : Actor → Option (List (String × Value))}
variable {memberships : List (Actor × Actor)} {own handed : Scope}

/-- The scope that a record gives an actor names only kinds of the
configuration. -/
theorem names_of_scope_ofRecords
    (hscope : (Directory.ofRecords kinds records memberships).scope actor = some own) :
    ∀ pair ∈ own, pair.1 ∈ kinds.map (·.name) := by
  intro pair hmem
  cases hrecord : records actor with
  | none =>
    simp only [Directory.ofRecords, hrecord, Option.bind_none] at hscope
    cases hscope
  | some record =>
    simp only [Directory.ofRecords, hrecord, Option.bind_some] at hscope
    exact Kinds.mem_names_of_mem_scope hscope hmem

/-- What an actor hands on, among the scopes that records give, names only
kinds of the configuration. -/
theorem names_of_handsOn_ofRecords
    (h : HandsOn (Directory.ofRecords kinds records memberships) user actor handed) :
    ∀ pair ∈ handed, pair.1 ∈ kinds.map (·.name) := by
  induction h with
  | user _ => exact fun _ hmem => absurd hmem List.not_mem_nil
  | member _ _ _ hown ih =>
    intro pair hmem
    unfold handOn at hmem
    split at hmem
    · exact ih pair hmem
    · exact names_of_scope_ofRecords hown pair hmem

/-- **A scope that an actor is held in, among the scopes that records give,
names only kinds of the configuration.** -/
theorem names_of_heldIn_ofRecords
    (h : HeldIn (Directory.ofRecords kinds records memberships) user actor scope) :
    ∀ pair ∈ scope, pair.1 ∈ kinds.map (·.name) := by
  rcases h with ⟨_, hown⟩ | ⟨_, member, handed, own, hhands, _, hown, rfl⟩
  · exact names_of_scope_ofRecords hown
  · intro pair hmem
    unfold handOn at hmem
    split at hmem
    · exact names_of_handsOn_ofRecords hhands pair hmem
    · exact names_of_scope_ofRecords hown pair hmem

/-- **Each scope of a reach names only kinds of the configuration, among
the scopes that records give.** -/
theorem namesKinds_ofRecords :
    (Directory.ofRecords kinds records memberships).NamesKinds kinds user :=
  namesKinds_iff.mpr fun _ _ hheld => names_of_heldIn_ofRecords hheld

/-- **No scope of a reach gives a kind the id `*`, among the scopes that
records give** (statement 56). -/
theorem noStarId_ofRecords :
    (Directory.ofRecords kinds records memberships).NoStarId user :=
  Directory.starFree_ofRecords.noStarId

/--
**Among the scopes that records give, the pinned policy needs no guard for
a message** (statement 56). With its guard, the answer is the condition on
the message's own ids and the message check of the pinned policy of the
reach.
-/
theorem allowsMessagePinned_ofRecords_iff :
    (Directory.ofRecords kinds records memberships).AllowsMessagePinned kinds owned user
        context message acting ↔
      kinds.Repeats ((Directory.ofRecords kinds records memberships).completedFor user context)
          message ∧
        ((Directory.ofRecords kinds records memberships).pinnedMessage owned user).AllowsMessage
          message acting := by
  unfold AllowsMessagePinned
  simp only [noStarId_ofRecords (user := user), namesKinds_ofRecords (user := user), and_self,
    ↓reduceIte]

end Directory

end SenecaAccess
