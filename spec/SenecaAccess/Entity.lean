import SenecaAccess.Found
import SenecaAccess.Key

/-!
# Entities

An entity is a record of named fields. Entities are reached through
messages, so access to entities is the message rule again, applied to more
facts.

The fields of an entity are not in the message that asks for it. They are
known only once the entity has been loaded from the store, so the check
happens after loading. The message, the facts about the actor and the facts
about the loaded entity are each put as a patrun query (see the module
`SenecaAccess.Query`), gathered into one query, and put to the policy.

Each source has its own keys (see the module `SenecaAccess.Key`). A key
with no mark is read from the message and from nowhere else. A key marked
`@` or `%` is read from the facts and never from the message. So what the
sender of a message writes in it is never taken as a fact about a stored
entity, and no stored field is taken for a key of the message.

The calling code works out each derived value before the check, and passes
it with the facts about the entity. If it leaves one out, a grant that
tests it gives nothing, and an exclusion that tests it still applies. So
leaving a derived value out can never help a request
(`Policy.AllowsEntity.supply`).

Only a derived value is counted this way. A stored fact that is left out
is a fact the entity does not have: an exclusion that tests it does not
apply, as it does not for an entity that lacks the field. So an exclusion
that tests a field of a named record keeps nothing out when the calling
code does not pass that record. The calling code passes every record that
an exclusion tests, with a value for each field tested.
-/

namespace SenecaAccess

open Patrun

/--
**The query for one check**, gathered from three queries: the message, the
facts about the actor, and the facts about the entity.

* A key with no mark has the value the message gives it.
* A key marked `@` has the value the stored facts give it. The facts about
  the actor are the fields of the actor's record, each under `@actor.`.
  The facts about the entity are its own fields under `@`, and the fields
  of each record it is passed with under `@` and that record's name. The
  two share no key when the names they were written from are as the
  grammar says (`WellNamed`). Where they do share one, the actor's value
  is read, and where the actor has no value for a key, the entity's is. So
  a record named `actor` that is passed with the entity, or a field of the
  entity with a name such as `actor.role`, states a fact about the actor
  wherever the actor's own record has none.
* A key marked `%` has the value derived for this check, which is passed
  with the facts about the entity. It is not read from the facts about the
  actor, which are the same for every entity.
* A key marked `$` has no value.
-/
def gather (message actor entity : Query) : Query :=
  fun key =>
    match sourceOf key with
    | .message => message key
    | .stored => (actor key).or (entity key)
    | .derived => entity key
    | .system => none

variable {message actor entity : Query}

/-- A key with no mark is read from the message. -/
theorem gather_of_message {key : Key} (hsource : sourceOf key = .message) :
    gather message actor entity key = message key := by
  simp only [gather, hsource]

/-- A key marked `@` is read from the stored facts: the actor's, or else
the entity's. -/
theorem gather_of_stored {key : Key} (hsource : sourceOf key = .stored) :
    gather message actor entity key = (actor key).or (entity key) := by
  simp only [gather, hsource]

/-- A key marked `%` is read from the facts about the entity, where the
values derived for the check are. -/
theorem gather_of_derived {key : Key} (hsource : sourceOf key = .derived) :
    gather message actor entity key = entity key := by
  simp only [gather, hsource]

/-- A key marked `$` has no value, whatever the message and the facts hold. -/
theorem gather_of_system {key : Key} (hsource : sourceOf key = .system) :
    gather message actor entity key = none := by
  simp only [gather, hsource]

/--
**A message cannot state a fact.** The value of a marked key is the same
whatever the message holds, under that key or any other.
-/
theorem gather_congr_message {key : Key} (other : Query) (hmarked : sourceOf key ≠ .message) :
    gather message actor entity key = gather other actor entity key := by
  unfold gather
  cases hsource : sourceOf key with
  | message => exact absurd hsource hmarked
  | stored => rfl
  | derived => rfl
  | system => rfl

/--
**A fact cannot change what the message says.** The value of a key with no
mark is the same whatever the facts hold.
-/
theorem gather_congr_facts {key : Key} (otherActor otherEntity : Query)
    (hmessage : sourceOf key = .message) :
    gather message actor entity key = gather message otherActor otherEntity key := by
  rw [gather_of_message hmessage, gather_of_message hmessage]

/--
Two messages that agree on every key with no mark gather to the same
query. What a message holds under a marked key is never read.
-/
theorem gather_eq_of_message_agree {other : Query}
    (hagree : ∀ key, sourceOf key = .message → message key = other key) :
    gather message actor entity = gather other actor entity := by
  funext key
  by_cases hsource : sourceOf key = .message
  · rw [gather_of_message hsource, gather_of_message hsource, hagree key hsource]
  · exact gather_congr_message other hsource

/-! ## What a check reads of what it is passed

The value each marked key has in the gathered query, when the facts are as
the core writes them (`actorFacts` and `checkedFacts`, in the module
`SenecaAccess.Key`). The names are taken to be as the grammar says
(`WellNamed`): each field of the entity has a field name, each record is
passed under a field name, no two records are passed under one name, and
no record passed with the entity is named `actor`. Each theorem states the
ones it needs. The key that is asked about must be written from names of
the same kind, which the theorem states as well.
-/

section Passed

variable {actorFields fields derived : List (String × Value)}
variable {records : List (String × List (String × Value))}

/--
**A field of the entity is read as the entity has it.** The key of a field
has the value the entity has for that field, and no value when the entity
has none.
-/
theorem gather_markField {field : String} (hfield : isFieldName field = true) :
    gather message (queryOf (actorFacts actorFields))
        (queryOf (checkedFacts fields records derived)) (markField field) =
      queryOf fields field := by
  rw [gather_of_stored (sourceOf_markField field),
    queryOf_actorFacts_markField actorFields hfield, Option.none_or,
    queryOf_checkedFacts_markField fields records derived hfield]

/--
**A derived value is read as the calling code derived it**, whatever the
names are, and whatever the message and the facts about the actor hold.
-/
theorem gather_markDerived (name : String) :
    gather message actor (queryOf (checkedFacts fields records derived)) (markDerived name) =
      queryOf derived name := by
  rw [gather_of_derived (sourceOf_markDerived name),
    queryOf_checkedFacts_markDerived fields records derived name]

/--
**A field of the actor is read as the actor's record has it**, when no
record passed with the entity is named `actor`.
-/
theorem gather_markRecordField_actor (field : String)
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hnot : ∀ entry ∈ records, entry.1 ≠ "actor") :
    gather message (queryOf (actorFacts actorFields))
        (queryOf (checkedFacts fields records derived)) (markRecordField "actor" field) =
      queryOf actorFields field := by
  rw [gather_of_stored (sourceOf_markRecordField "actor" field), queryOf_actorFacts,
    queryOf_checkedFacts_of_not_passed field hfields hnames (by decide) hnot, Option.or_none]

/--
**A field of a named record is read as that record has it**, when no two
records are passed under one name.
-/
theorem gather_markRecordField {record : String} {recordFields : List (String × Value)}
    (field : String)
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hdistinct : (records.map (·.1)).Nodup)
    (hmem : (record, recordFields) ∈ records) (hother : record ≠ "actor") :
    gather message (queryOf (actorFacts actorFields))
        (queryOf (checkedFacts fields records derived)) (markRecordField record field) =
      queryOf recordFields field := by
  rw [gather_of_stored (sourceOf_markRecordField record field),
    queryOf_actorFacts_markRecordField actorFields field (hnames _ hmem) hother, Option.none_or,
    queryOf_checkedFacts_markRecordField field hfields hnames hdistinct hmem]

/--
**A record that is not passed has no value for any field.** So a pattern
that tests one of its fields does not match. In a grant that pattern gives
nothing, and in an exclusion it keeps nothing out.
-/
theorem gather_markRecordField_of_not_passed {record : String} (field : String)
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hrecord : isFieldName record = true) (hother : record ≠ "actor")
    (hnot : ∀ entry ∈ records, entry.1 ≠ record) :
    gather message (queryOf (actorFacts actorFields))
        (queryOf (checkedFacts fields records derived)) (markRecordField record field) =
      none := by
  rw [gather_of_stored (sourceOf_markRecordField record field),
    queryOf_actorFacts_markRecordField actorFields field hrecord hother, Option.none_or,
    queryOf_checkedFacts_of_not_passed field hfields hnames hrecord hnot]

end Passed

/-! ## A derived value that is missing -/

/--
The pairs of a pattern that a query can answer: every pair but those whose
key is marked `%` and has no value in the query.
-/
def answerable (query : Query) (pattern : Pattern) : Pattern :=
  pattern.filter fun pair => sourceOf pair.1 != .derived || (query pair.1).isSome

/-- Which pairs of a pattern a query can answer. -/
theorem mem_answerable_iff {query : Query} {pattern : Pattern} {pair : Key × Value} :
    pair ∈ answerable query pattern ↔
      pair ∈ pattern ∧ (sourceOf pair.1 = .derived → query pair.1 ≠ none) := by
  simp only [answerable, List.mem_filter, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Option.isSome_iff_ne_none]
  constructor
  · intro ⟨hmem, hkeep⟩
    exact ⟨hmem, fun hderived => hkeep.resolve_left (fun hne => hne hderived)⟩
  · intro ⟨hmem, hkeep⟩
    refine ⟨hmem, ?_⟩
    by_cases hderived : sourceOf pair.1 = .derived
    · exact .inr (hkeep hderived)
    · exact .inl hderived

/-- A query that a pattern matches is matched by the pairs it can answer. -/
theorem matches_answerable_of_matches {query : Query} {pattern : Pattern}
    (h : Matches pattern query) : Matches (answerable query pattern) query :=
  fun pair hmem => h pair (mem_answerable_iff.mp hmem).1

/--
A query that has a value for every `%` key of a pattern can answer all of
its pairs.
-/
theorem answerable_eq_self {query : Query} {pattern : Pattern}
    (hpresent : ∀ pair ∈ pattern, sourceOf pair.1 = .derived → query pair.1 ≠ none) :
    answerable query pattern = pattern := by
  apply List.filter_eq_self.mpr
  intro pair hmem
  by_cases hderived : sourceOf pair.1 = .derived
  · simp [Option.isSome_iff_ne_none, hpresent pair hmem hderived]
  · simp [hderived]

/--
Take a query and a wider one that only adds derived values to it. If the
wider query matches the pairs of a pattern that it can answer, then the
first query matches the pairs that it can answer.
-/
theorem matches_answerable_of_wider {query wider : Query} {pattern : Pattern}
    (hsame : Within query wider)
    (honly : ∀ key, query key = none → wider key ≠ none → sourceOf key = .derived)
    (h : Matches (answerable wider pattern) wider) :
    Matches (answerable query pattern) query := by
  intro pair hmem
  obtain ⟨hpattern, hkeep⟩ := mem_answerable_iff.mp hmem
  have hquery : query pair.1 ≠ none := by
    intro hnone
    by_cases hderived : sourceOf pair.1 = .derived
    · exact hkeep hderived hnone
    · have hwider : wider pair.1 ≠ none := by
        obtain ⟨value, hvalue, _⟩ :=
          h pair (mem_answerable_iff.mpr ⟨hpattern, fun hd => absurd hd hderived⟩)
        rw [hvalue]
        exact Option.some_ne_none value
      exact hderived (honly pair.1 hnone hwider)
  obtain ⟨value, hvalue⟩ := Option.ne_none_iff_exists'.mp hquery
  have hwiderValue : wider pair.1 = some value := hsame pair.1 value hvalue
  obtain ⟨found, hfound, hmatch⟩ :=
    h pair (mem_answerable_iff.mpr
      ⟨hpattern, fun _ => by rw [hwiderValue]; exact Option.some_ne_none value⟩)
  rw [hwiderValue] at hfound
  cases hfound
  exact ⟨value, hvalue, hmatch⟩

/--
An operation on one entity, with the facts about the entities it involves,
each put as a query.

A save is a `create` when the entity is not yet in the store and an
`update` when it is. The derived values are worked out for each entity, so
an update has them twice: for the entity as stored and for the entity as it
would be written.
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

variable {policy other base first second : Policy} {permission excluded : Permission}
variable {query wider : Query}

/--
**The policy as it is asked of a query.** In every exclusion, a pair whose
key is marked `%` and has no value in the query is left out, so that it
counts as met. The grants are asked as they are written, and a grant that
tests a missing value gives nothing.
-/
def asked (query : Query) : Policy → Policy
  | .grant permission => .grant permission
  | .union first second => .union (first.asked query) (second.asked query)
  | .excluding base excluded => .excluding (base.asked query) (excluded.map (answerable query))

/-- Asking leaves the grants as they are written. -/
theorem grants_asked : (policy.asked query).grants = policy.grants := by
  induction policy with
  | grant permission => rfl
  | union first second ihFirst ihSecond => simp only [asked, grants, ihFirst, ihSecond]
  | excluding base excluded ih => simpa only [asked, grants] using ih

/-- An exclusion that permits a query permits it as asked. -/
theorem permits_answerable_of_permits (h : excluded.Permits query) :
    Permission.Permits (excluded.map (answerable query)) query := by
  obtain ⟨pattern, hmem, hmatch⟩ := Permission.permits_iff.mp h
  exact Permission.permits_iff.mpr
    ⟨answerable query pattern, List.mem_map.mpr ⟨pattern, hmem, rfl⟩,
      matches_answerable_of_matches hmatch⟩

/--
**Asking never allows more.** A query that the policy allows as asked is
one that it allows as written.
-/
theorem allows_of_asked (h : (policy.asked query).Allows query) : policy.Allows query := by
  induction policy with
  | grant permission => exact h
  | union first second ihFirst ihSecond => exact h.imp ihFirst ihSecond
  | excluding base excluded ih =>
    exact ⟨ih h.1, fun hexcluded => h.2 (permits_answerable_of_permits hexcluded)⟩

/--
**With every derived value present, asking changes nothing.** When the
query has a value for every `%` key that an exclusion tests, the policy as
asked allows the query exactly when the policy as written does.
-/
theorem asked_allows_iff
    (hpresent : ∀ pattern ∈ policy.exclusions, ∀ pair ∈ pattern,
      sourceOf pair.1 = .derived → query pair.1 ≠ none) :
    (policy.asked query).Allows query ↔ policy.Allows query := by
  induction policy with
  | grant permission => exact Iff.rfl
  | union first second ihFirst ihSecond =>
    exact or_congr
      (ihFirst fun pattern hmem => hpresent pattern (List.mem_append.mpr (.inl hmem)))
      (ihSecond fun pattern hmem => hpresent pattern (List.mem_append.mpr (.inr hmem)))
  | excluding base excluded ih =>
    have hsame : excluded.map (answerable query) = excluded := by
      have hmap : excluded.map (answerable query) = excluded.map id :=
        List.map_congr_left fun pattern hmem =>
          answerable_eq_self (hpresent pattern (List.mem_append.mpr (.inr hmem)))
      rw [hmap, List.map_id]
    show (base.asked query).Allows query ∧
      ¬ Permission.Permits (excluded.map (answerable query)) query ↔ _
    rw [hsame]
    exact and_congr (ih fun pattern hmem => hpresent pattern (List.mem_append.mpr (.inl hmem)))
      Iff.rfl

/--
**Leaving a derived value out never helps.** Take a query that the policy
allows as asked, and a wider query that only adds derived values to it.
The policy allows the wider query as asked. So if a request is refused
with a derived value supplied, it is refused with that value left out.
-/
theorem Allows.asked_wider (h : (policy.asked query).Allows query)
    (hsame : Within query wider)
    (honly : ∀ key, query key = none → wider key ≠ none → sourceOf key = .derived) :
    (policy.asked wider).Allows wider := by
  induction policy with
  | grant permission => exact Permission.Permits.extend h hsame
  | union first second ihFirst ihSecond => exact h.imp ihFirst ihSecond
  | excluding base excluded ih =>
    refine ⟨ih h.1, fun hexcluded => h.2 ?_⟩
    obtain ⟨answered, hmem, hmatch⟩ := Permission.permits_iff.mp hexcluded
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact Permission.permits_iff.mpr
      ⟨answerable query pattern, List.mem_map.mpr ⟨pattern, hpattern, rfl⟩,
        matches_answerable_of_wider hsame honly hmatch⟩

/--
The clauses of the policy as it is asked of a query are the clauses of the
policy as written, with the pairs the query cannot answer left out of each
exclusion.
-/
theorem clauses_asked :
    (policy.asked query).clauses =
      policy.clauses.map fun clause => (clause.1, clause.2.map (answerable query)) := by
  induction policy with
  | grant permission => rfl
  | union first second ihFirst ihSecond =>
    simp only [asked, clauses, ihFirst, ihSecond, List.map_append]
  | excluding base excluded ih =>
    simp only [asked, clauses, ih, List.map_map]
    apply List.map_congr_left
    intro clause _
    simp only [Function.comp, List.map_append]

/-- Asking a merge is merging what each policy is when asked. -/
theorem asked_merge {policies : List Policy} :
    (merge policies).asked query = merge (policies.map (asked query)) := by
  induction policies with
  | nil => rfl
  | cons head tail ih =>
    show (head.asked query).union ((merge tail).asked query) = _
    rw [ih]
    rfl

/-! ## The entity check -/

/--
**The entity check.** A policy allows an entity, for a given message and
actor, when it allows, as asked, the query gathered from all three.
-/
def AllowsEntity (policy : Policy) (message actor entity : Query) : Prop :=
  (policy.asked (gather message actor entity)).Allows (gather message actor entity)

/-- Whether a policy allows an entity can be computed. -/
instance decidableAllowsEntity (policy : Policy) (message actor entity : Query) :
    Decidable (policy.AllowsEntity message actor entity) :=
  inferInstanceAs
    (Decidable ((policy.asked (gather message actor entity)).Allows (gather message actor entity)))

/--
**What each operation checks.**

* `load` and `remove` check the stored entity.
* `create` checks the entity to be written.
* `update` checks both the stored entity and the entity to be written. The
  actor must be allowed to touch what is there, and allowed to leave behind
  what they write.
-/
def AllowsOperation (policy : Policy) (message actor : Query) : EntityOperation → Prop
  | .load stored => policy.AllowsEntity message actor stored
  | .remove stored => policy.AllowsEntity message actor stored
  | .create created => policy.AllowsEntity message actor created
  | .update stored updated =>
    policy.AllowsEntity message actor stored ∧ policy.AllowsEntity message actor updated

/-- Whether a policy allows an operation can be computed. -/
instance decidableAllowsOperation (policy : Policy) (message actor : Query)
    (operation : EntityOperation) :
    Decidable (policy.AllowsOperation message actor operation) := by
  cases operation <;> unfold AllowsOperation <;> infer_instance

/--
**List.** Listing comes down to the read check on each entity. Of the
entities the store returns, the actor is shown those the policy allows them
to read. `message` is the message of that read.
-/
def visible (policy : Policy) (message actor : Query) (entities : List Query) : List Query :=
  entities.filter fun entity => decide (policy.AllowsEntity message actor entity)

variable {stored updated : Query} {entities : List Query}
variable {operation : EntityOperation}

/--
**A single grant is the core rule.** With one grant and nothing else, an
entity is allowed exactly when the permission permits the gathered query.
-/
theorem allowsEntity_grant :
    (grant permission).AllowsEntity message actor entity ↔
      permission.Permits (gather message actor entity) :=
  Iff.rfl

/-- A union allows an entity when either side does. -/
theorem allowsEntity_union :
    (first.union second).AllowsEntity message actor entity ↔
      first.AllowsEntity message actor entity ∨ second.AllowsEntity message actor entity :=
  Iff.rfl

/-- An exclusion only takes entities away. -/
theorem AllowsEntity.of_excluding
    (h : (base.excluding excluded).AllowsEntity message actor entity) :
    base.AllowsEntity message actor entity :=
  h.1

/--
**An entity that the policy allows, it allows as written.** The entity
check asks the policy of the gathered query, and asking never allows more.
-/
theorem AllowsEntity.allows (h : policy.AllowsEntity message actor entity) :
    policy.Allows (gather message actor entity) :=
  allows_of_asked h

/--
**With every derived value present, the entity check is the policy as
written.** When the facts give a value for every `%` key that an exclusion
tests, an entity is allowed exactly when the policy allows the gathered
query.
-/
theorem allowsEntity_iff_allows
    (hpresent : ∀ pattern ∈ policy.exclusions, ∀ pair ∈ pattern,
      sourceOf pair.1 = .derived → gather message actor entity pair.1 ≠ none) :
    policy.AllowsEntity message actor entity ↔ policy.Allows (gather message actor entity) :=
  asked_allows_iff hpresent

/--
**The entity check as a flat list of clauses.** An entity is allowed
exactly when some clause of the policy grants the gathered query and, as
asked, does not exclude it.
-/
theorem allowsEntity_iff_clauses :
    policy.AllowsEntity message actor entity ↔
      ∃ clause ∈ policy.clauses, clause.1.Permits (gather message actor entity) ∧
        ¬ Permission.Permits (clause.2.map (answerable (gather message actor entity)))
          (gather message actor entity) := by
  unfold AllowsEntity
  rw [allows_iff_clauses, clauses_asked]
  constructor
  · intro ⟨clause, hmem, hgranted, hclear⟩
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hmem
    exact ⟨original, horiginal, hgranted, hclear⟩
  · intro ⟨clause, hmem, hgranted, hclear⟩
    exact ⟨_, List.mem_map.mpr ⟨clause, hmem, rfl⟩, hgranted, hclear⟩

/--
**A message cannot state a fact.** Two messages that agree on every key
with no mark get the same answer. Whatever a message holds under a key
marked `@`, `%` or `$` changes nothing.
-/
theorem allowsEntity_congr_message {other : Query}
    (hagree : ∀ key, sourceOf key = .message → message key = other key) :
    policy.AllowsEntity message actor entity ↔ policy.AllowsEntity other actor entity := by
  unfold AllowsEntity
  rw [gather_eq_of_message_agree hagree]

/--
**Leaving a derived value out never helps.** Take an entity that the
policy allows, and facts about it that only add derived values. The policy
allows the entity with those facts too. So if a request is refused with a
derived value supplied, it is refused with that value left out.
-/
theorem AllowsEntity.supply {wider : Query}
    (h : policy.AllowsEntity message actor entity)
    (hsame : Within entity wider)
    (honly : ∀ key, entity key = none → wider key ≠ none → sourceOf key = .derived) :
    policy.AllowsEntity message actor wider := by
  refine Allows.asked_wider h ?_ ?_
  · intro key value hvalue
    cases hsource : sourceOf key with
    | message => rw [gather_of_message hsource] at hvalue ⊢; exact hvalue
    | system => rw [gather_of_system hsource] at hvalue; cases hvalue
    | stored =>
      rw [gather_of_stored hsource] at hvalue ⊢
      cases hactor : actor key with
      | some found => rw [hactor] at hvalue; exact hvalue
      | none =>
        rw [hactor] at hvalue
        exact hsame key value hvalue
    | derived =>
      rw [gather_of_derived hsource] at hvalue ⊢
      exact hsame key value hvalue
  · intro key hnone hwider
    cases hsource : sourceOf key with
    | message =>
      rw [gather_of_message hsource] at hnone hwider
      exact absurd hnone hwider
    | system =>
      rw [gather_of_system hsource] at hwider
      exact absurd rfl hwider
    | derived => rfl
    | stored =>
      rw [gather_of_stored hsource] at hnone hwider
      cases hactor : actor key with
      | some found => rw [hactor] at hnone; cases hnone
      | none =>
        rw [hactor] at hnone hwider
        have hderived := honly key hnone hwider
        rw [hsource] at hderived
        cases hderived

/-- **Default deny.** A policy that grants no pattern allows no entity. -/
theorem not_allowsEntity_of_grants_eq_nil (hnone : policy.grants = []) :
    ¬ policy.AllowsEntity message actor entity :=
  not_allows_of_grants_eq_nil (grants_asked.trans hnone)

/-- **Default deny**, for operations. -/
theorem not_allowsOperation_of_grants_eq_nil (hnone : policy.grants = []) :
    ¬ policy.AllowsOperation message actor operation := by
  cases operation with
  | load stored => exact not_allowsEntity_of_grants_eq_nil hnone
  | remove stored => exact not_allowsEntity_of_grants_eq_nil hnone
  | create created => exact not_allowsEntity_of_grants_eq_nil hnone
  | update stored updated => exact fun h => not_allowsEntity_of_grants_eq_nil hnone h.1

/--
**Allowing more entities allows more operations.** A policy that allows
every entity another one allows also allows every operation the other one
allows. So merging a policy in only adds operations
(`Policy.allowsEntity_union`), and an exclusion only takes operations away
(`Policy.AllowsEntity.of_excluding`).
-/
theorem AllowsOperation.mono (h : policy.AllowsOperation message actor operation)
    (hmore : ∀ entity, policy.AllowsEntity message actor entity →
      other.AllowsEntity message actor entity) :
    other.AllowsOperation message actor operation := by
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
    (h : policy.AllowsOperation message actor (.update stored updated)) :
    policy.AllowsEntity message actor stored :=
  h.1

/--
An update cannot leave behind an entity the policy does not allow. Moving
an entity out of the actor's own reach is refused.
-/
theorem allowsEntity_updated_of_update
    (h : policy.AllowsOperation message actor (.update stored updated)) :
    policy.AllowsEntity message actor updated :=
  h.2

/--
**An exclusion applies when it permits the gathered query once its pairs
with a missing derived value are left out.** The entity is then refused.
-/
theorem not_allowsEntity_of_excluded_asked
    (hexcluded : Permission.Permits
      (excluded.map (answerable (gather message actor entity))) (gather message actor entity)) :
    ¬ (base.excluding excluded).AllowsEntity message actor entity :=
  fun h => h.2 hexcluded

/-- **An excluded entity is refused.** -/
theorem not_allowsEntity_of_excluded
    (hexcluded : excluded.Permits (gather message actor entity)) :
    ¬ (base.excluding excluded).AllowsEntity message actor entity :=
  not_allowsEntity_of_excluded_asked (permits_answerable_of_permits hexcluded)

/--
**An exclusion holds on both sides of an update.** An update is refused
when the exclusion permits the stored entity, and when it permits the
entity to be written. So an actor can neither change an excluded entity
into one they may keep, nor turn an entity into an excluded one.
-/
theorem not_allowsOperation_update_of_excluded
    (hexcluded : excluded.Permits (gather message actor stored) ∨
      excluded.Permits (gather message actor updated)) :
    ¬ (base.excluding excluded).AllowsOperation message actor (.update stored updated) :=
  fun h => hexcluded.elim (fun hstored => not_allowsEntity_of_excluded hstored h.1)
    (fun hupdated => not_allowsEntity_of_excluded hupdated h.2)

/--
**A list shows exactly the readable entities.** An entity is shown when the
store returned it and the policy allows the actor to read it, and never
otherwise.
-/
theorem mem_visible_iff :
    entity ∈ policy.visible message actor entities ↔
      entity ∈ entities ∧ policy.AllowsEntity message actor entity := by
  simp only [visible, List.mem_filter, decide_eq_true_eq]

/-- **Default deny.** A policy that grants no pattern shows nothing in a list. -/
theorem visible_of_grants_eq_nil (hnone : policy.grants = []) :
    policy.visible message actor entities = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro entity hmem
  exact not_allowsEntity_of_grants_eq_nil hnone (mem_visible_iff.mp hmem).2

/-- A policy that allows more entities shows at least the same entities in a list. -/
theorem mem_visible_mono (hmem : entity ∈ policy.visible message actor entities)
    (hmore : ∀ entity, policy.AllowsEntity message actor entity →
      other.AllowsEntity message actor entity) :
    entity ∈ other.visible message actor entities :=
  let ⟨hin, hallows⟩ := mem_visible_iff.mp hmem
  mem_visible_iff.mpr ⟨hin, hmore _ hallows⟩

/-- **An excluded entity is never listed.** -/
theorem not_mem_visible_of_excluded
    (hexcluded : excluded.Permits (gather message actor entity)) :
    entity ∉ (base.excluding excluded).visible message actor entities :=
  fun hmem => not_allowsEntity_of_excluded hexcluded (mem_visible_iff.mp hmem).2

end Policy

/--
**The found value for an entity.** The value found for an entity, for a
given message and actor, is what a router's `find` answers for the
gathered query. For a valid router, something is found exactly when a
grant of the router's patterns allows the entity.
-/
theorem find_gather_isSome_iff {α : Type} {router : Router α} (hvalid : router.Valid) :
    (router.find (gather message actor entity)).isSome ↔
      (Policy.grant (Permission.ofRouter router)).AllowsEntity message actor entity :=
  find_isSome_iff hvalid

end SenecaAccess
