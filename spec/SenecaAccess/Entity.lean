import SenecaAccess.Allowance
import SenecaAccess.Policy

/-!
# Entities

An entity is a record of named fields. Entities are reached through
messages, so access to entities is the message rule again, applied to more
facts.

The fields of an entity are not in the message that asks for it. They are
known only once the entity has been loaded from the store, so the check
happens after loading: the facts about the context, the actor and the
loaded entity are gathered into one set and put to the policy.

What a caller writes in a message is never taken as a fact about a stored
entity.
-/

namespace SenecaAccess

/-- An entity: a record holding fields with values. -/
abbrev Entity (Value : Type) := Message Value

/--
Facts: the key and value pairs known when a decision is made. They have the
shape of a message, and a policy is asked about them in the same way.
-/
abbrev Facts (Value : Type) := Message Value

namespace Facts

variable {Value : Type}
variable {context actor : Message Value} {entity : Entity Value}

/--
The facts for one decision, gathered from three sources: the context of the
operation, the actor, and the entity.

Key clashes between the sources are not addressed in this layer. So that
the definition is complete, a key found in more than one source takes its
value from the context first, then from the actor, then from the entity.
-/
def collect (context actor : Message Value) (entity : Entity Value) : Facts Value :=
  entity ∪ actor ∪ context

/-- Where each collected fact comes from. -/
theorem getElem?_collect (key : String) :
    (collect context actor entity)[key]? =
      (context[key]?).or ((actor[key]?).or (entity[key]?)) := by
  simp only [collect, Std.ExtTreeMap.getElem?_union]

/-- Every fact of the context is among the collected facts. -/
theorem context_within_collect : context.Within (collect context actor entity) := by
  intro key value hget
  rw [getElem?_collect, hget]
  rfl

end Facts

/--
An operation on one entity, with the entities it involves.

A save is a `create` when the entity is not yet in the store and an
`update` when it is.
-/
inductive EntityOperation (Value : Type) where
  /-- Read an entity. `stored` is the entity as loaded from the store. -/
  | load (stored : Entity Value)
  /-- Delete an entity. `stored` is the entity as loaded from the store. -/
  | remove (stored : Entity Value)
  /-- Save an entity that is not yet stored. `created` is the entity to be written. -/
  | create (created : Entity Value)
  /-- Save an entity that is already stored. `stored` is the entity as loaded from the
  store, and `updated` is the entity as it would be written. -/
  | update (stored updated : Entity Value)

namespace Policy

variable {Value : Type}

/--
**The entity check.** A policy allows an entity, for a given context and
actor, when it allows the facts gathered from all three.
-/
def AllowsEntity (policy : Policy Value) (context actor : Message Value)
    (entity : Entity Value) : Prop :=
  policy.Allows (Facts.collect context actor entity)

instance [DecidableEq Value] (policy : Policy Value) (context actor : Message Value)
    (entity : Entity Value) : Decidable (policy.AllowsEntity context actor entity) :=
  inferInstanceAs (Decidable (policy.Allows (Facts.collect context actor entity)))

/--
**What each operation checks.**

* `load` and `remove` check the stored entity.
* `create` checks the entity to be written.
* `update` checks both the stored entity and the entity to be written. The
  actor must be allowed to touch what is there, and allowed to leave behind
  what they write.
-/
def AllowsOperation (policy : Policy Value) (context actor : Message Value) :
    EntityOperation Value → Prop
  | .load stored => policy.AllowsEntity context actor stored
  | .remove stored => policy.AllowsEntity context actor stored
  | .create created => policy.AllowsEntity context actor created
  | .update stored updated =>
    policy.AllowsEntity context actor stored ∧ policy.AllowsEntity context actor updated

instance [DecidableEq Value] (policy : Policy Value) (context actor : Message Value)
    (operation : EntityOperation Value) :
    Decidable (policy.AllowsOperation context actor operation) := by
  cases operation <;> unfold AllowsOperation <;> infer_instance

/--
**List.** Listing comes down to the read check on each entity. Of the
entities the store returns, the actor is shown those the policy allows them
to read. `context` is the context of that read.
-/
def visible [DecidableEq Value] (policy : Policy Value) (context actor : Message Value)
    (entities : List (Entity Value)) : List (Entity Value) :=
  entities.filter fun entity => decide (policy.AllowsEntity context actor entity)

variable {policy other base : Policy Value} {permission excluded : Permission Value}
variable {context actor : Message Value}
variable {entity stored updated : Entity Value} {entities : List (Entity Value)}
variable {operation : EntityOperation Value}

/--
**A single grant is the core rule.** With one grant and nothing else, an
entity is allowed exactly when the permission permits the gathered facts.
-/
theorem allowsEntity_grant :
    (grant permission).AllowsEntity context actor entity ↔
      permission.Permits (Facts.collect context actor entity) :=
  Iff.rfl

/-- **Default deny.** A policy that grants no pattern allows no entity. -/
theorem not_allowsEntity_of_grants_eq_nil (hnone : policy.grants = []) :
    ¬ policy.AllowsEntity context actor entity :=
  not_allows_of_grants_eq_nil hnone

/-- **Default deny**, for operations. -/
theorem not_allowsOperation_of_grants_eq_nil (hnone : policy.grants = []) :
    ¬ policy.AllowsOperation context actor operation := by
  cases operation with
  | load stored => exact not_allowsEntity_of_grants_eq_nil hnone
  | remove stored => exact not_allowsEntity_of_grants_eq_nil hnone
  | create created => exact not_allowsEntity_of_grants_eq_nil hnone
  | update stored updated => exact fun h => not_allowsEntity_of_grants_eq_nil hnone h.1

/--
**Allowing more messages allows more operations.** A policy that allows
every message another one allows also allows every operation the other one
allows. So merging a policy in only adds operations
(`Policy.Allows.union_left`), and an exclusion only takes operations away
(`Policy.Allows.of_excluding`).
-/
theorem AllowsOperation.mono (h : policy.AllowsOperation context actor operation)
    (hmore : ∀ message, policy.Allows message → other.Allows message) :
    other.AllowsOperation context actor operation := by
  cases operation with
  | load stored => exact hmore _ h
  | remove stored => exact hmore _ h
  | create created => exact hmore _ h
  | update stored updated => exact ⟨hmore _ h.1, hmore _ h.2⟩

/--
An update cannot touch an entity the policy does not allow. Writing allowed
values over someone else's entity is refused.
-/
theorem allowsEntity_stored_of_update
    (h : policy.AllowsOperation context actor (.update stored updated)) :
    policy.AllowsEntity context actor stored :=
  h.1

/--
An update cannot leave behind an entity the policy does not allow. Moving
an entity out of the actor's own reach is refused.
-/
theorem allowsEntity_updated_of_update
    (h : policy.AllowsOperation context actor (.update stored updated)) :
    policy.AllowsEntity context actor updated :=
  h.2

/--
**An exclusion holds on both sides of an update.** An update is refused
when the exclusion permits the stored entity, and when it permits the
entity to be written. So an actor can neither change an excluded entity
into one they may keep, nor turn an entity into an excluded one.
-/
theorem not_allowsOperation_update_of_excluded
    (hexcluded : excluded.Permits (Facts.collect context actor stored) ∨
      excluded.Permits (Facts.collect context actor updated)) :
    ¬ (base.excluding excluded).AllowsOperation context actor (.update stored updated) :=
  fun h => hexcluded.elim (fun hstored => not_allows_excluding_of_permits hstored h.1)
    (fun hupdated => not_allows_excluding_of_permits hupdated h.2)

variable [DecidableEq Value]

/--
**A list shows exactly the readable entities.** An entity is shown when the
store returned it and the policy allows the actor to read it, and never
otherwise.
-/
theorem mem_visible_iff :
    entity ∈ policy.visible context actor entities ↔
      entity ∈ entities ∧ policy.AllowsEntity context actor entity := by
  simp only [visible, List.mem_filter, decide_eq_true_eq]

/-- **Default deny.** A policy that grants no pattern shows nothing in a list. -/
theorem visible_of_grants_eq_nil (hnone : policy.grants = []) :
    policy.visible context actor entities = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro entity hmem
  exact not_allowsEntity_of_grants_eq_nil hnone (mem_visible_iff.mp hmem).2

/-- A policy that allows more messages shows at least the same entities in a list. -/
theorem mem_visible_mono (hmem : entity ∈ policy.visible context actor entities)
    (hmore : ∀ message, policy.Allows message → other.Allows message) :
    entity ∈ other.visible context actor entities :=
  let ⟨hin, hallows⟩ := mem_visible_iff.mp hmem
  mem_visible_iff.mpr ⟨hin, hmore _ hallows⟩

/-- **An excluded entity is never listed.** -/
theorem not_mem_visible_of_excluded
    (hexcluded : excluded.Permits (Facts.collect context actor entity)) :
    entity ∉ (base.excluding excluded).visible context actor entities :=
  fun hmem => not_allows_excluding_of_permits hexcluded (mem_visible_iff.mp hmem).2

end Policy

namespace Allowances

variable {Value Data : Type} [DecidableEq Value]

/-- The allowance found for an entity, in a given context and for a given actor. -/
def findEntity? (allowances : Allowances Value Data) (context actor : Message Value)
    (entity : Entity Value) : Option (Allowance Value Data) :=
  allowances.find? (Facts.collect context actor entity)

/--
Something is found for an entity exactly when a grant of the allowances'
patterns allows the entity.
-/
theorem findEntity?_isSome_iff {allowances : Allowances Value Data}
    {context actor : Message Value} {entity : Entity Value} :
    (allowances.findEntity? context actor entity).isSome ↔
      (Policy.grant allowances.permission).AllowsEntity context actor entity :=
  find?_isSome_iff

end Allowances

end SenecaAccess
