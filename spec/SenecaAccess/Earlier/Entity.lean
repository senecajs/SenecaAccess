import SenecaAccess.Found
import SenecaAccess.Policy

/-!
# Entities, on the earlier check

This is the entity check as it was before a key said which source it reads.
The five coverage analyses are built on it until each is redone (see the
root `Earlier`). The check as it now is, is `SenecaAccess.Entity`, and no
module imports both.

An entity is a record of named fields. Entities are reached through
messages, so access to entities is the message rule again, applied to more
facts.

The fields of an entity are not in the message that asks for it. They are
known only once the entity has been loaded from the store, so the check
happens after loading: the facts about the context, the actor and the
loaded entity are each put as a patrun query (see the module
`SenecaAccess.Query`), gathered into one query, and put to the policy.

What a caller writes in a message is never taken as a fact about a stored
entity.
-/

namespace SenecaAccess

open Patrun

/--
The query for one decision, gathered from three queries: the context of
the operation, the actor, and the entity.

Key clashes between the three are not addressed in this layer. So that the
definition is complete, a key that has a value in more than one of them
takes its value from the context first, then from the actor, then from the
entity.
-/
def gather (context actor entity : Query) : Query :=
  fun key => (context key).or ((actor key).or (entity key))

variable {context actor entity : Query}

/-- Where each value of the gathered query comes from. -/
theorem gather_apply (key : Key) :
    gather context actor entity key = (context key).or ((actor key).or (entity key)) :=
  rfl

/-- Every value of the context is a value of the gathered query. -/
theorem context_within_gather : Within context (gather context actor entity) := by
  intro key value hget
  rw [gather_apply, hget]
  rfl

/--
Gathering finite queries is putting their pairs together, the context's
first, then the actor's, then the entity's.
-/
theorem gather_queryOf (contextPairs actorPairs entityPairs : List (Key × Value)) :
    gather (queryOf contextPairs) (queryOf actorPairs) (queryOf entityPairs) =
      queryOf (contextPairs ++ actorPairs ++ entityPairs) := by
  funext key
  simp only [gather, queryOf, List.append_assoc, List.lookup_append]

/--
An operation on one entity, with the entities it involves, each put as a
query.

A save is a `create` when the entity is not yet in the store and an
`update` when it is.
-/
inductive EntityOperation where
  /-- Read an entity. `stored` is the entity as loaded from the store. -/
  | load (stored : Query)
  /-- Delete an entity. `stored` is the entity as loaded from the store. -/
  | remove (stored : Query)
  /-- Save an entity that is not yet stored. `created` is the entity to be written. -/
  | create (created : Query)
  /-- Save an entity that is already stored. `stored` is the entity as loaded from the
  store, and `updated` is the entity as it would be written. -/
  | update (stored updated : Query)

namespace Policy

/--
**The entity check.** A policy allows an entity, for a given context and
actor, when it allows the query gathered from all three.
-/
def AllowsEntity (policy : Policy) (context actor entity : Query) : Prop :=
  policy.Allows (gather context actor entity)

/-- Whether a policy allows an entity can be computed. -/
instance decidableAllowsEntity (policy : Policy) (context actor entity : Query) :
    Decidable (policy.AllowsEntity context actor entity) :=
  inferInstanceAs (Decidable (policy.Allows (gather context actor entity)))

/--
**What each operation checks.**

* `load` and `remove` check the stored entity.
* `create` checks the entity to be written.
* `update` checks both the stored entity and the entity to be written. The
  actor must be allowed to touch what is there, and allowed to leave behind
  what they write.
-/
def AllowsOperation (policy : Policy) (context actor : Query) : EntityOperation → Prop
  | .load stored => policy.AllowsEntity context actor stored
  | .remove stored => policy.AllowsEntity context actor stored
  | .create created => policy.AllowsEntity context actor created
  | .update stored updated =>
    policy.AllowsEntity context actor stored ∧ policy.AllowsEntity context actor updated

/-- Whether a policy allows an operation can be computed. -/
instance decidableAllowsOperation (policy : Policy) (context actor : Query)
    (operation : EntityOperation) :
    Decidable (policy.AllowsOperation context actor operation) := by
  cases operation <;> unfold AllowsOperation <;> infer_instance

/--
**List.** Listing comes down to the read check on each entity. Of the
entities the store returns, the actor is shown those the policy allows them
to read. `context` is the context of that read.
-/
def visible (policy : Policy) (context actor : Query) (entities : List Query) : List Query :=
  entities.filter fun entity => decide (policy.AllowsEntity context actor entity)

variable {policy other base : Policy} {permission excluded : Permission}
variable {stored updated : Query} {entities : List Query}
variable {operation : EntityOperation}

/--
**A single grant is the core rule.** With one grant and nothing else, an
entity is allowed exactly when the permission permits the gathered query.
-/
theorem allowsEntity_grant :
    (grant permission).AllowsEntity context actor entity ↔
      permission.Permits (gather context actor entity) :=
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
**Allowing more queries allows more operations.** A policy that allows
every query another one allows also allows every operation the other one
allows. So merging a policy in only adds operations
(`Policy.Allows.union_left`), and an exclusion only takes operations away
(`Policy.Allows.of_excluding`).
-/
theorem AllowsOperation.mono (h : policy.AllowsOperation context actor operation)
    (hmore : ∀ query, policy.Allows query → other.Allows query) :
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
    (hexcluded : excluded.Permits (gather context actor stored) ∨
      excluded.Permits (gather context actor updated)) :
    ¬ (base.excluding excluded).AllowsOperation context actor (.update stored updated) :=
  fun h => hexcluded.elim (fun hstored => not_allows_excluding_of_permits hstored h.1)
    (fun hupdated => not_allows_excluding_of_permits hupdated h.2)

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

/-- A policy that allows more queries shows at least the same entities in a list. -/
theorem mem_visible_mono (hmem : entity ∈ policy.visible context actor entities)
    (hmore : ∀ query, policy.Allows query → other.Allows query) :
    entity ∈ other.visible context actor entities :=
  let ⟨hin, hallows⟩ := mem_visible_iff.mp hmem
  mem_visible_iff.mpr ⟨hin, hmore _ hallows⟩

/-- **An excluded entity is never listed.** -/
theorem not_mem_visible_of_excluded
    (hexcluded : excluded.Permits (gather context actor entity)) :
    entity ∉ (base.excluding excluded).visible context actor entities :=
  fun hmem => not_allows_excluding_of_permits hexcluded (mem_visible_iff.mp hmem).2

end Policy

/--
**The found value for an entity.** The value found for an entity, in a
given context and for a given actor, is what a router's `find` answers for
the gathered query. For a valid router, something is found exactly when a
grant of the router's patterns allows the entity.
-/
theorem find_gather_isSome_iff {α : Type} {router : Router α} (hvalid : router.Valid) :
    (router.find (gather context actor entity)).isSome ↔
      (Policy.grant (Permission.ofRouter router)).AllowsEntity context actor entity :=
  find_isSome_iff hvalid

end SenecaAccess
