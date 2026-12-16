import SenecaAccess.Bounds

/-!
# Saves

The rule with bounds says whether an operation on an entity is allowed
(`Directory.AllowsOperationBounded`). It takes the entity as it is given.
This module says what a save stores, and how the save is checked. It is for
a request that carries an identification: the system's own saves are not
stated. A statement that is cited by its number alone is one of
`sketch/access-resolution/plan.md`, section 1.

**An entity carries every kind of where it lies.** The ownership fields of
an entity name actors: its owners (`Kinds.owners`). On each save the empty
fields are filled from the scopes of the owners' records
(`Directory.completion`). The save is refused unless the result is complete
(`Directory.Complete`): each owner has a record, and the entity carries
each pair of the scope of that record. So it is refused where a field
differs from what a record gives, where an owner has no record, and where
the kind of entity has no field for a kind that a record gives. The records
are read once. Where a field that is filled names an actor whose record
gives more, the result is not complete, and the save is refused.

**A create is filled, and then checked.** Each empty ownership field of a
new entity is filled from the completed context, before the records are
read (`Directory.fillFrom`, `Kinds.fill`). The acting user is among what
fills it only where the kind of entity is configured to say so
(`EntityKind.fillsUser`). A value that the client gives is kept. The
entity as it will be stored (`Directory.toStore`) is the one that is
checked.

**Set from above.** An entity that is the record of an actor carries the
actor's kind by its own `id`. A create is checked with the record placed by
its other ownership fields alone (`EntityKind.above`), and so is an update
that changes a field which names the record's policy or its bound
(`EntityKind.names`, `EntityKind.Renames`, `EntityKind.placedFor`). Placed
so, the record carries its own kind by no field: for "within", for the
policies in force, and for the bounds. A remove is placed so as well, and so
is an update that changes an ownership field (`Kinds.Moves`). The ownership
fields are those of every kind that entities carry
(`Kinds.ownershipFields`), whether or not the kind of entity carries the
kind: a directory that is read from the records (`Directory.ofRecords`)
reads the scope of an actor from those fields of its record, and records
that agree on each of them give the actor one scope (`Kinds.scope_congr`).
Any other update is checked with the record placed as itself, and so is a
load.

**A record names only a policy that lies above it.** Each field that names
a policy or a bound names a stored policy, and the record carries, by its
other ownership fields, every pair that the stored policy carries
(`Kinds.NamedFromAbove`). The pairs that each stored policy carries are
given here as a function of the policy's id. A field that names a policy
which is not stored refuses the save.

**An update is of the stored entity.** An update gives the entity as the
store holds it, and the entity that the client would make of it. The entity
as it will be stored has the `id` of the stored one
(`Directory.SameEntity`), so an update that changes the `id` is refused.
Without that, a record which is placed as itself could be stored under the
id of another record. Its actor would then have the policy and the bound
that the first record names, and nothing would be held above. Nothing is
asked of the `id` of a new entity.

**No record of no actor is saved** (statement 56). An actor whose id is
the text `*`, or whose record gives a kind that text as its id, is no
actor (`Kinds.NoActor`). The record of no actor is an entity that is the
record of an actor, and holds that text as its `id`, or in the ownership
field of a kind other than the actor's own (`Kinds.StarRecord`). It is the
record of an actor that is no actor, and of no other, where the record is
read from the stored entity field by field
(`Kinds.starRecord_iff_noActor`). The field of the record's own kind is not
read, as it is not read for a scope. That is how this specification reads
"gives a kind that text as its id".

**Allowed.** A save is allowed (`Directory.AllowsSave`) when five things
hold. The entity as it will be stored is complete. Each of its naming
fields names a policy that lies above it. The operation that the save is,
placed as above, is allowed with the guard list and the bounds
(`Directory.AllowsOperationPlaced`). An update is of the stored entity. And
the entity as it will be stored is not the record of no actor.

**A membership** is an entity that carries the ownership fields of the
actor which gains the member, and no other (`Directory.CarriesScopeOf`). A
chosen kind of that actor's scope is carried by no entity, and is left out.
The save of a membership is allowed when the membership as it will be
stored carries those fields, and the save is allowed as the save of any
entity is (`Directory.AllowsMembershipSave`). How a membership names the
actor is not stated: the actor is given.

**What is proved.**

- What a save stores. A value that the client gives is kept
  (`Directory.toStore_of_isSome`), and a complete entity is filled with
  nothing (`Directory.completion_of_complete`). The records leave no
  choice: a complete entity that keeps the values of another agrees with
  the completion of the other wherever that has a value
  (`Directory.Complete.agrees`).
- A new entity that is filled lies within a consistent context exactly
  where each ownership field that the client gave agrees with the context
  (`Directory.within_fill_iff`), and a create is refused where one
  differs (`Directory.not_allowsSave_create_of_differs`).
- A save only takes away. A save that is allowed is allowed, on the entity
  as it will be stored, by the policy that applies
  (`Directory.AllowsSave.applies`). No request made with a bounded
  credential saves a kind of entity on the configuration's list
  (`Directory.not_allowsSave_of_barred`).
- The bound of each place that an entity names binds it, by the rule with
  bounds, and so does the bound of each place that the records of those
  places give (`Directory.entityPlaces`). For a complete entity, placed by
  its other ownership fields alone, those places are the ones that it names
  (`Directory.Complete.entityPlaces_eq_places`), since it lies in the scope
  of each (`Directory.Complete.liesIn_owner`). For such an entity the
  bounds of places ask what they would ask if the bound of a place applied
  only where the entity lies in the scope of the place
  (`Directory.Complete.forall_entityPlaces_iff`). The bound of each place
  that an ownership field names binds an entity that is placed as itself
  too, where the kind which the entity is the record of is carried by no
  ownership field (`Directory.AllowsEntityBounded.placeAllows_placed`),
  and a complete one lies in the scope of each
  (`Directory.Complete.liesIn_owner_placed`). A record that is placed as
  itself names its own actor as well, by its `id`. The bound of that actor
  applies to it, whether or not the record lies in the scope of the actor,
  and so do the bounds of the places that the scope of that actor gives,
  which the directory reads from the stored record. So a complete record
  that is placed as itself can be bound by a place which it does not name.
  An update that is placed so changes no ownership field
  (`EntityKind.placedFor_update_of_moves`).
- Set from above. Take a kind that the kind of entity carries by no
  ownership field, and that is not chosen: the kind that a record is the
  record of is one, in an ordinary configuration. A create that is allowed
  is allowed by the policy of an actor which the user's reach holds in a
  scope that does not give the kind
  (`Directory.AllowsSave.heldIn_above_of_create`). So are an update that
  changes a naming field (`Directory.AllowsSave.heldIn_above_of_renames`),
  an update that changes an ownership field
  (`Directory.AllowsSave.heldIn_above_of_moves`) and a remove
  (`Directory.AllowsOperationPlaced.heldIn_above_of_remove`). Such an actor
  is not the user, where the user's own scope gives the kind
  (`Directory.ne_user_of_heldIn_of_not_gives`). Each pair of the scope is of
  a kind that the record carries by another ownership field, with the id
  that the record has in that field, or is of a chosen kind and given by the
  completed context (`Kinds.CarriedOrChosen`,
  `Directory.AllowsEntityBounded.heldIn_carriedOrChosen`). In a
  configuration with no chosen kind each pair is of a kind that the record
  carries (`Kinds.CarriedOrChosen.carries`).
- An update is of the stored entity. One that is allowed stores an entity
  with the `id` of the stored one (`Directory.AllowsSave.sameEntity`), and
  one whose `id` differs from the stored one is refused
  (`Directory.not_allowsSave_update_of_id_differs`). So an update that is
  allowed keeps the `id`, and either keeps each naming field and each
  ownership field or is allowed by such a policy from above
  (`Directory.AllowsSave.kept_or_above`). Each of these is a statement about
  one save. Nothing here states what the store holds after a save, so
  nothing is proved of a sequence of saves.
- A stored policy lies no lower than a record that names it. An actor
  whose policy is in force for a stored policy is in force for each
  record that names it from above, placed by its other ownership fields
  alone (`Directory.InForce.of_namesAbove`).
- A membership is saved by a policy that is held where the joined actor
  lies (`Directory.CarriesScopeOf.liesIn_iff`,
  `Directory.AllowsMembershipSave.heldIn`). The membership of an actor
  with the empty scope carries nothing
  (`Directory.CarriesScopeOf.carries_nothing`), and an entity that carries
  nothing is allowed only by a policy that is held in a scope of chosen
  kinds: in a configuration with no chosen kind, by one that is held
  everywhere (`Directory.AllowsEntityIn.heldIn_chosen_of_carries_nothing`,
  `Directory.AllowsEntityIn.heldIn_nil_of_carries_nothing`). So only such
  a policy creates a record with no other ownership field, names its
  policy or its bound, gives it an ownership field, or removes it
  (`Directory.AllowsSave.heldIn_nil_of_create`,
  `Directory.AllowsSave.heldIn_nil_of_renames`,
  `Directory.AllowsSave.heldIn_nil_of_moves`,
  `Directory.AllowsOperationPlaced.heldIn_nil_of_remove`).
- A kept copy that covers the reach gives the same answer for a save
  (`Directory.allowsSave_withMemberships`), and a new membership never
  takes a save away (`Directory.AllowsSave.mono`).
- No record of no actor is saved (`Directory.AllowsSave.not_starRecord`).
  A save is refused where the client gives the record of an actor the text
  `*` as its `id`, or in the ownership field of another kind
  (`Directory.not_allowsSave_of_id_star`,
  `Directory.not_allowsSave_of_field_star`). So a record that is saved is
  the record of an actor (`Directory.AllowsSave.not_noActor`). In a
  directory with no actor of that id, as a directory that is read from
  records is, three more things hold. An entity that names such an actor by
  an ownership field is not complete, so it is not saved
  (`Directory.StarFree.not_complete_of_owner_star`). A user of that id
  saves nothing (`Directory.StarFree.not_allowsSave_of_user_star`). And no
  membership is saved in an actor of that id
  (`Directory.StarFree.not_allowsMembershipSave_of_joined_star`).
-/

namespace SenecaAccess

open Patrun

/-- An entity with one key set. -/
def setKey (entity : Query) (key : Key) (value : Value) : Query :=
  fun other => if other = key then some value else entity other

/-- The key that was set has the value. -/
theorem setKey_self {entity : Query} {key : Key} {value : Value} :
    setKey entity key value key = some value := by
  simp [setKey]

/-- Every other key is as it was. -/
theorem setKey_of_ne {entity : Query} {key other : Key} {value : Value} (hne : other ≠ key) :
    setKey entity key value other = entity other := by
  simp [setKey, hne]

namespace EntityKind

/--
**A kind of entity, placed by its other ownership fields alone.** It is the
same kind, not read as the record of an actor: an entity of it carries no
kind by its own `id`.
-/
def above (entityKind : EntityKind) : EntityKind := { entityKind with recordOf := none }

/-- A kind of entity that is not the record of an actor is placed by its
ownership fields already. -/
theorem above_eq_self {entityKind : EntityKind} (hnone : entityKind.recordOf = none) :
    entityKind.above = entityKind := by
  cases entityKind
  simp only [above] at *
  subst hnone
  rfl

end EntityKind

namespace Kinds

variable {kinds : Kinds} {entityKind : EntityKind} {entity : Query} {scope : Scope}
variable {name : String} {key : Key}

/-- Placed by its other ownership fields alone, a kind of entity carries a
kind by its ownership field, where it is configured to carry it. -/
theorem fieldOf_above :
    kinds.fieldOf entityKind.above name =
      match (kinds.kind name).map Kind.sort with
      | some (.carried field) => if name ∈ entityKind.carries then some field else none
      | _ => none := by
  unfold fieldOf EntityKind.above
  cases (kinds.kind name).map Kind.sort with
  | none => rfl
  | some sort => cases sort <;> simp

/--
**The configuration gives the kinds that a kind of entity carries a field
each.** No two of them are carried by one ownership field.
-/
def FieldsApart (kinds : Kinds) (entityKind : EntityKind) : Prop :=
  ∀ first ∈ kinds, ∀ second ∈ kinds, (kinds.fieldOf entityKind.above first.name).isSome →
    kinds.fieldOf entityKind.above first.name = kinds.fieldOf entityKind.above second.name →
      first.name = second.name

/-- Whether the carried kinds have a field each can be computed. -/
instance decidableFieldsApart (kinds : Kinds) (entityKind : EntityKind) :
    Decidable (kinds.FieldsApart entityKind) := by
  unfold FieldsApart
  infer_instance

/-- Where the carried kinds have a field each, two names that are carried by
one field are one name. -/
theorem FieldsApart.eq (hapart : kinds.FieldsApart entityKind) {first second field : String}
    (hfirst : kinds.fieldOf entityKind.above first = some field)
    (hsecond : kinds.fieldOf entityKind.above second = some field) : first = second := by
  obtain ⟨one, hone, rfl⟩ := mem_names_of_fieldOf_isSome (by rw [hfirst]; rfl)
  obtain ⟨other, hother, rfl⟩ := mem_names_of_fieldOf_isSome (by rw [hsecond]; rfl)
  exact hapart one hone other hother (by rw [hfirst]; rfl) (hfirst.trans hsecond.symm)

/-! ## Filling the ownership fields -/

/-- An entity with one field filled, where it has no value for it. A value
that the entity has is kept, and with no field nothing is filled. -/
def fillField (entity : Query) (field : Option String) (id : Value) : Query :=
  match field with
  | some field =>
    if (entity (markField field)).isSome then entity else setKey entity (markField field) id
  | none => entity

/-- Filling one field keeps every value that the entity has. -/
theorem fillField_of_isSome {field : Option String} {id : Value} (hsome : (entity key).isSome) :
    fillField entity field id key = entity key := by
  cases field with
  | none => rfl
  | some field =>
    unfold fillField
    simp only
    split
    · rfl
    · rename_i hnone
      apply setKey_of_ne
      rintro rfl
      exact hnone hsome

/-- Filling one field changes no other key. -/
theorem fillField_of_ne {field : Option String} {id : Value}
    (hne : ∀ name, field = some name → key ≠ markField name) :
    fillField entity field id key = entity key := by
  cases field with
  | none => rfl
  | some field =>
    unfold fillField
    simp only
    split
    · rfl
    · exact setKey_of_ne (hne field rfl)

/-- The field that is filled has the value that the entity had, or the id
where it had none. -/
theorem fillField_self {field : String} {id : Value} :
    fillField entity (some field) id (markField field) =
      (entity (markField field)).or (some id) := by
  unfold fillField
  simp only
  cases hvalue : entity (markField field) with
  | some value => simp [hvalue]
  | none => simp [setKey_self]

/--
An entity with one ownership field filled from a pair of a scope. The field
is filled where the kind of entity carries the pair's kind by an ownership
field, and the entity has no value for it.
-/
def fillPair (kinds : Kinds) (entityKind : EntityKind) (entity : Query)
    (pair : String × Value) : Query :=
  fillField entity (kinds.fieldOf entityKind.above pair.1) pair.2

/--
**An entity with its empty ownership fields filled from a scope.** The
pairs are taken in the order of the scope, so a field is filled from the
first pair that gives its kind. A value that the entity has is kept. The
own `id` of a record is not an ownership field, and is never filled.
-/
def fill (kinds : Kinds) (entityKind : EntityKind) (scope : Scope) (entity : Query) : Query :=
  scope.foldl (kinds.fillPair entityKind) entity

/-- **Filling keeps every value that the entity has.** -/
theorem fill_of_isSome : ∀ {scope : Scope} {entity : Query}, (entity key).isSome →
    kinds.fill entityKind scope entity key = entity key
  | [], _, _ => rfl
  | pair :: rest, entity, hsome => by
    have hpair : kinds.fillPair entityKind entity pair key = entity key :=
      fillField_of_isSome hsome
    show kinds.fill entityKind rest (kinds.fillPair entityKind entity pair) key = entity key
    rw [fill_of_isSome (by rw [hpair]; exact hsome), hpair]

/-- **What filling gives comes from the scope.** A key that has no value,
and that filling gives one, is the key of the ownership field of a pair of
the scope, and the value is the id of that pair. -/
theorem fill_source : ∀ {scope : Scope} {entity : Query} {id : Value},
    entity key = none → kinds.fill entityKind scope entity key = some id →
    ∃ pair ∈ scope, ∃ field, kinds.fieldOf entityKind.above pair.1 = some field ∧
      key = markField field ∧ pair.2 = id
  | [], entity, id, hnone, hfill => by
    have hsame : entity key = some id := hfill
    rw [hnone] at hsame
    cases hsame
  | pair :: rest, entity, id, hnone, hfill => by
    have hrest : kinds.fill entityKind rest (kinds.fillPair entityKind entity pair) key =
        some id := hfill
    cases hstep : kinds.fillPair entityKind entity pair key with
    | none =>
      obtain ⟨found, hfound, field, hfield, hkey, hid⟩ := fill_source hstep hrest
      exact ⟨found, List.mem_cons_of_mem _ hfound, field, hfield, hkey, hid⟩
    | some value =>
      rw [fill_of_isSome (by rw [hstep]; rfl), hstep] at hrest
      cases hrest
      refine ⟨pair, List.mem_cons_self, ?_⟩
      unfold fillPair fillField at hstep
      cases hfield : kinds.fieldOf entityKind.above pair.1 with
      | none =>
        rw [hfield] at hstep
        simp only at hstep
        rw [hnone] at hstep
        cases hstep
      | some field =>
        rw [hfield] at hstep
        simp only at hstep
        split at hstep
        · rw [hnone] at hstep
          cases hstep
        · by_cases hkey : key = markField field
          · subst hkey
            rw [setKey_self] at hstep
            cases hstep
            exact ⟨field, rfl, rfl, rfl⟩
          · rw [setKey_of_ne hkey, hnone] at hstep
            cases hstep

/--
**What a filled entity carries.** Where the carried kinds have a field
each, a filled entity carries a kind with the id that the entity had for
it, or, where it had none, with the id that the scope gives the kind first.
-/
theorem carriedId_fill (hapart : kinds.FieldsApart entityKind) :
    ∀ {scope : Scope} {entity : Query},
      kinds.carriedId entityKind.above (kinds.fill entityKind scope entity) name =
        (kinds.carriedId entityKind.above entity name).or
          ((kinds.fieldOf entityKind.above name).bind fun _ => scope.lookup name)
  | [], entity => by
    show kinds.carriedId entityKind.above entity name = _
    cases kinds.fieldOf entityKind.above name <;> simp
  | (kind, id) :: rest, entity => by
    show kinds.carriedId entityKind.above
      (kinds.fill entityKind rest (kinds.fillPair entityKind entity (kind, id))) name = _
    rw [carriedId_fill hapart]
    unfold carriedId
    cases hname : kinds.fieldOf entityKind.above name with
    | none => rfl
    | some field =>
      simp only [Option.bind_some, List.lookup_cons]
      by_cases hsame : name = kind
      · subst hsame
        simp only [fillPair, hname, fillField_self, beq_self_eq_true]
        cases entity (markField field) <;> simp
      · have hbeq : (name == kind) = false := beq_eq_false_iff_ne.mpr hsame
        have hkept : kinds.fillPair entityKind entity (kind, id) (markField field) =
            entity (markField field) :=
          fillField_of_ne fun other hother hkey =>
            hsame (hapart.eq hname (markField_inj hkey ▸ hother))
        rw [hkept, hbeq]

/-- Filling changes nothing where the entity has a value for each field
that the scope would fill. -/
theorem fill_eq_self :
    ∀ {scope : Scope} {entity : Query},
      (∀ pair ∈ scope, ∀ field, kinds.fieldOf entityKind.above pair.1 = some field →
        (entity (markField field)).isSome) →
      kinds.fill entityKind scope entity = entity
  | [], _, _ => rfl
  | pair :: rest, entity, hall => by
    have hpair : kinds.fillPair entityKind entity pair = entity := by
      unfold fillPair fillField
      cases hfield : kinds.fieldOf entityKind.above pair.1 with
      | none => rfl
      | some field => simp [hall pair (List.mem_cons_self ..) field hfield]
    show kinds.fill entityKind rest (kinds.fillPair entityKind entity pair) = entity
    rw [hpair]
    exact fill_eq_self fun other hother => hall other (List.mem_cons_of_mem _ hother)

/-! ## What an entity carries, and the actors that it names -/

/--
**The pairs that an entity carries**: for each kind that its kind of entity
carries, the kind's name with the id that the entity holds for it.
-/
def carried (kinds : Kinds) (entityKind : EntityKind) (entity : Query) : Scope :=
  kinds.filterMap fun kind =>
    (kinds.carriedId entityKind entity kind.name).map fun id => (kind.name, id)

/-- A pair is carried exactly where the entity carries its kind with its
id. -/
theorem mem_carried {pair : String × Value} :
    pair ∈ kinds.carried entityKind entity ↔
      kinds.carriedId entityKind entity pair.1 = some pair.2 := by
  unfold carried
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨kind, -, id, hid, rfl⟩
    exact hid
  · intro hid
    have hsome : (kinds.fieldOf entityKind pair.1).isSome := by
      unfold carriedId at hid
      cases hfield : kinds.fieldOf entityKind pair.1 with
      | none => rw [hfield] at hid; cases hid
      | some field => rfl
    obtain ⟨kind, hkind, hname⟩ := mem_names_of_fieldOf_isSome hsome
    exact ⟨kind, hkind, pair.2, by rw [hname]; exact hid, by rw [hname]⟩

/--
**The actors that the other ownership fields of an entity name.** The own
`id` of a record names the record's own actor, which is not among them.
-/
def owners (kinds : Kinds) (entityKind : EntityKind) (entity : Query) : List Actor :=
  (kinds.carried entityKind.above entity).map fun pair => ⟨pair.1, pair.2⟩

/-- An actor is named by the other ownership fields of an entity exactly
where the entity carries the actor's kind, by such a field, with the
actor's id. -/
theorem mem_owners {actor : Actor} :
    actor ∈ kinds.owners entityKind entity ↔
      kinds.carriedId entityKind.above entity actor.kind = some actor.id := by
  unfold owners
  simp only [List.mem_map]
  constructor
  · rintro ⟨pair, hpair, rfl⟩
    exact mem_carried.mp hpair
  · intro hid
    exact ⟨(actor.kind, actor.id), mem_carried.mpr hid, rfl⟩

/-- A kind that a kind of entity is not configured to carry has no
ownership field, where the entity is placed by its other ownership fields
alone. -/
theorem fieldOf_above_of_not_mem (hnot : name ∉ entityKind.carries) :
    kinds.fieldOf entityKind.above name = none := by
  rw [fieldOf_above]
  cases (kinds.kind name).map Kind.sort with
  | none => rfl
  | some sort => cases sort <;> simp [hnot]

/-- A kind of entity with no ownership field carries nothing, where the
entity is placed by its other ownership fields alone. -/
theorem carriedId_above_of_carries_nil (hnil : entityKind.carries = []) :
    kinds.carriedId entityKind.above entity name = none := by
  unfold carriedId
  rw [fieldOf_above_of_not_mem (by rw [hnil]; exact List.not_mem_nil)]
  rfl

/-- A kind that an entity carries by an ownership field is not the kind
which the entity is the record of, where that kind is carried by no
ownership field. -/
theorem ne_recordOf_of_carriedId_above {id : Value}
    (hnot : ∀ own, entityKind.recordOf = some own → own ∉ entityKind.carries)
    (hid : kinds.carriedId entityKind.above entity name = some id) :
    entityKind.recordOf ≠ some name := by
  intro hrecord
  have hsome := fieldOf_isSome_of_carriedId hid
  rw [fieldOf_above_of_not_mem (hnot name hrecord)] at hsome
  cases hsome

/-- An entity carries the same id for a kind, placed as itself or by its
other ownership fields alone, where the kind is not the one which the
entity is the record of. -/
theorem carriedId_above_of_ne (hne : entityKind.recordOf ≠ some name) :
    kinds.carriedId entityKind.above entity name = kinds.carriedId entityKind entity name := by
  unfold carriedId
  rw [fieldOf_above]
  unfold fieldOf
  cases (kinds.kind name).map Kind.sort with
  | none => rfl
  | some sort => cases sort <;> simp [hne]

/--
**An entity that is placed by its other ownership fields alone lies in no
scope that gives a kind which those fields do not carry**, unless the kind
is chosen.
-/
theorem not_liesIn_above_of_not_mem {completed : Scope} {pair : String × Value}
    (hnot : pair.1 ∉ entityKind.carries)
    (hchosen : (kinds.kind pair.1).map Kind.sort ≠ some .chosen) (hpair : pair ∈ scope) :
    ¬ kinds.LiesIn completed entityKind.above entity scope := by
  intro hlies
  rcases gives_iff.mp (hlies pair hpair) with ⟨field, -, hid⟩ | ⟨hsort, -⟩
  · unfold carriedId at hid
    rw [fieldOf_above_of_not_mem hnot] at hid
    cases hid
  · exact hchosen hsort

/--
**A scope of the kinds that a record carries from above, and of chosen
kinds.** Each pair of the scope is of a kind that the kind of entity carries
by an ownership field, with the id that the entity has in that field, or is
of a chosen kind and given by the completed context.
-/
def CarriedOrChosen (kinds : Kinds) (completed : Scope) (entityKind : EntityKind)
    (entity : Query) (scope : Scope) : Prop :=
  ∀ pair ∈ scope,
    (pair.1 ∈ entityKind.carries ∧
        kinds.carriedId entityKind.above entity pair.1 = some pair.2) ∨
      ((kinds.kind pair.1).map Kind.sort = some .chosen ∧ pair ∈ completed)

/--
**An entity that is placed by its other ownership fields alone lies only in
a scope of the kinds that those fields carry, and of chosen kinds.**
-/
theorem LiesIn.carriedOrChosen {completed : Scope}
    (h : kinds.LiesIn completed entityKind.above entity scope) :
    kinds.CarriedOrChosen completed entityKind entity scope := by
  intro pair hpair
  rcases gives_iff.mp (h pair hpair) with ⟨field, -, hid⟩ | hchosen
  · by_cases hmem : pair.1 ∈ entityKind.carries
    · exact .inl ⟨hmem, hid⟩
    · unfold carriedId at hid
      rw [fieldOf_above_of_not_mem hmem] at hid
      cases hid
  · exact .inr hchosen

/--
**With no chosen kind, such a scope is of the kinds that the record
carries.** In a configuration with no chosen kind, each pair of a scope of
the kinds that a record carries from above, and of chosen kinds, is of a
kind that the kind of entity carries by an ownership field, with the id
that the entity has in that field.
-/
theorem CarriedOrChosen.carries {completed : Scope}
    (hnone : ∀ kind ∈ kinds, kind.sort ≠ .chosen)
    (h : kinds.CarriedOrChosen completed entityKind entity scope) :
    ∀ pair ∈ scope, pair.1 ∈ entityKind.carries ∧
      kinds.carriedId entityKind.above entity pair.1 = some pair.2 := by
  intro pair hpair
  rcases h pair hpair with hcarried | ⟨hsort, -⟩
  · exact hcarried
  · exfalso
    cases hkind : kinds.kind pair.1 with
    | none => rw [hkind] at hsort; cases hsort
    | some found =>
      rw [hkind] at hsort
      have hfound : found.sort = .chosen := by simpa using hsort
      unfold Kinds.kind at hkind
      exact hnone found (List.mem_of_find?_eq_some hkind) hfound

/--
**An entity that carries nothing lies only in a scope of chosen kinds.**
Each pair of a scope that it lies in is of a chosen kind, and the completed
context gives the pair.
-/
theorem LiesIn.chosen_of_carries_nothing {completed : Scope}
    (hnothing : ∀ name, kinds.carriedId entityKind entity name = none)
    (h : kinds.LiesIn completed entityKind entity scope) :
    ∀ pair ∈ scope, (kinds.kind pair.1).map Kind.sort = some .chosen ∧ pair ∈ completed := by
  intro pair hpair
  rcases gives_iff.mp (h pair hpair) with ⟨field, -, hid⟩ | hchosen
  · rw [hnothing] at hid
    cases hid
  · exact hchosen

end Kinds

namespace Directory

variable {dir wider : Directory} {kinds : Kinds} {owned : Actor → Policy}
variable {limits : Limits} {who : Identification}
variable {user actor owner : Actor} {context scope : Scope}
variable {entityKind : EntityKind} {message acting entity sent stored : Query}
variable {key : Key} {copy : List (Actor × Actor)}

/-! ## Completion from the records -/

/--
**What the records of an entity's owners give**: the scopes of the actors
that its other ownership fields name, one after another. An actor with no
record gives nothing.
-/
def ownersGive (dir : Directory) (kinds : Kinds) (entityKind : EntityKind) (entity : Query) :
    Scope :=
  (kinds.owners entityKind entity).flatMap fun owner => (dir.scope owner).getD []

/-- A pair is given exactly where the scope of an owner holds it. -/
theorem mem_ownersGive {pair : String × Value} :
    pair ∈ dir.ownersGive kinds entityKind entity ↔
      ∃ owner ∈ kinds.owners entityKind entity, ∃ scope,
        dir.scope owner = some scope ∧ pair ∈ scope := by
  unfold ownersGive
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨owner, howner, hpair⟩
    cases hscope : dir.scope owner with
    | none => rw [hscope] at hpair; simp at hpair
    | some scope =>
      exact ⟨owner, howner, scope, hscope, by rw [hscope] at hpair; exact hpair⟩
  · rintro ⟨owner, howner, scope, hscope, hpair⟩
    exact ⟨owner, howner, by rw [hscope]; exact hpair⟩

/--
**An entity with its empty ownership fields filled from the records**
(statement 37). Each empty field is filled with the id that the records of
the entity's owners give its kind first. The records are read once: what a
field that is filled here names in its turn is not read, and
`Directory.Complete` says whether the result needs more.
-/
def completion (dir : Directory) (kinds : Kinds) (entityKind : EntityKind) (entity : Query) :
    Query :=
  kinds.fill entityKind (dir.ownersGive kinds entityKind entity) entity

/-- The completion keeps every value that the entity has. -/
theorem completion_of_isSome (hsome : (entity key).isSome) :
    dir.completion kinds entityKind entity key = entity key :=
  Kinds.fill_of_isSome hsome

/--
**An entity carries every kind of where it lies** (statement 37). Each
actor that its other ownership fields name has a record, and the entity
carries each pair that the scope of such a record gives. So a save is
refused where an actor that the fields name has no record, where the kind
of entity has no field for a kind that a record gives, and where a field
differs from what a record gives.
-/
def Complete (dir : Directory) (kinds : Kinds) (entityKind : EntityKind) (entity : Query) :
    Prop :=
  (∀ owner ∈ kinds.owners entityKind entity, (dir.scope owner).isSome) ∧
    ∀ pair ∈ dir.ownersGive kinds entityKind entity,
      kinds.carriedId entityKind.above entity pair.1 = some pair.2

/-- Whether an entity carries every kind of where it lies can be
computed. -/
instance decidableComplete (dir : Directory) (kinds : Kinds) (entityKind : EntityKind)
    (entity : Query) : Decidable (dir.Complete kinds entityKind entity) := by
  unfold Complete
  infer_instance

/-- An entity is complete exactly where each of its owners has a record,
and the entity carries each pair of the record's scope. -/
theorem complete_iff :
    dir.Complete kinds entityKind entity ↔
      ∀ owner ∈ kinds.owners entityKind entity, ∃ scope, dir.scope owner = some scope ∧
        ∀ pair ∈ scope, kinds.carriedId entityKind.above entity pair.1 = some pair.2 := by
  unfold Complete
  constructor
  · rintro ⟨hrecord, hgives⟩ owner howner
    obtain ⟨scope, hscope⟩ := Option.isSome_iff_exists.mp (hrecord owner howner)
    exact ⟨scope, hscope, fun pair hpair =>
      hgives pair (mem_ownersGive.mpr ⟨owner, howner, scope, hscope, hpair⟩)⟩
  · intro hall
    refine ⟨fun owner howner => ?_, fun pair hpair => ?_⟩
    · obtain ⟨scope, hscope, -⟩ := hall owner howner
      rw [hscope]
      rfl
    · obtain ⟨owner, howner, scope, hscope, hmem⟩ := mem_ownersGive.mp hpair
      obtain ⟨other, hother, hcarries⟩ := hall owner howner
      rw [hscope] at hother
      cases hother
      exact hcarries pair hmem

/-- **An entity that names an actor with no record is not complete.** -/
theorem not_complete_of_no_record (howner : owner ∈ kinds.owners entityKind entity)
    (hnone : dir.scope owner = none) : ¬ dir.Complete kinds entityKind entity := by
  intro h
  have hsome := h.1 owner howner
  rw [hnone] at hsome
  cases hsome

/-- **An entity that names an actor whose id is the text `*` is not
complete** (statement 56), in a directory with no actor of that id. So no
entity is saved that names one by an ownership field. -/
theorem StarFree.not_complete_of_owner_star (hfree : dir.StarFree)
    (howner : owner ∈ kinds.owners entityKind entity) (hid : owner.id = star) :
    ¬ dir.Complete kinds entityKind entity :=
  not_complete_of_no_record howner (hfree.scope_eq_none hid)

/-- **An entity is not complete where it differs from what the record of
an owner gives**: it does not carry a pair of the record's scope. -/
theorem not_complete_of_differs {pair : String × Value}
    (howner : owner ∈ kinds.owners entityKind entity) (hscope : dir.scope owner = some scope)
    (hpair : pair ∈ scope)
    (hne : kinds.carriedId entityKind.above entity pair.1 ≠ some pair.2) :
    ¬ dir.Complete kinds entityKind entity :=
  fun h => hne (h.2 pair (mem_ownersGive.mpr ⟨owner, howner, scope, hscope, hpair⟩))

/-- **An entity is not complete where its kind has no field for a kind
that the record of an owner gives.** -/
theorem not_complete_of_no_field {pair : String × Value}
    (howner : owner ∈ kinds.owners entityKind entity) (hscope : dir.scope owner = some scope)
    (hpair : pair ∈ scope) (hnone : kinds.fieldOf entityKind.above pair.1 = none) :
    ¬ dir.Complete kinds entityKind entity := by
  intro h
  have hcarries := h.2 pair (mem_ownersGive.mpr ⟨owner, howner, scope, hscope, hpair⟩)
  unfold Kinds.carriedId at hcarries
  rw [hnone] at hcarries
  cases hcarries

/-- **A complete entity is filled with nothing.** -/
theorem completion_of_complete (h : dir.Complete kinds entityKind entity) :
    dir.completion kinds entityKind entity = entity := by
  unfold completion
  apply Kinds.fill_eq_self
  intro pair hpair field hfield
  have hcarries := h.2 pair hpair
  unfold Kinds.carriedId at hcarries
  rw [hfield] at hcarries
  simp only [Option.bind_some] at hcarries
  rw [hcarries]
  rfl

/--
**The records leave no choice.** Take a complete entity that keeps every
value of another. Wherever the completion of the other has a value, the
complete entity has the same.
-/
theorem Complete.agrees {full : Query} (hfull : dir.Complete kinds entityKind full)
    (hkeeps : ∀ key, (entity key).isSome → full key = entity key) (key : Key)
    (hsome : (dir.completion kinds entityKind entity key).isSome) :
    full key = dir.completion kinds entityKind entity key := by
  by_cases hentity : (entity key).isSome
  · rw [completion_of_isSome hentity]
    exact hkeeps key hentity
  · have hnone : entity key = none := by
      cases hvalue : entity key with
      | none => rfl
      | some _ => rw [hvalue] at hentity; exact absurd rfl hentity
    obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp hsome
    rw [hid]
    obtain ⟨pair, hpair, field, hfield, hkey, hpid⟩ := Kinds.fill_source hnone hid
    subst hkey
    obtain ⟨owner, howner, scope, hscope, hmem⟩ := mem_ownersGive.mp hpair
    have hownerFull : owner ∈ kinds.owners entityKind full := by
      rw [Kinds.mem_owners] at howner ⊢
      unfold Kinds.carriedId at howner ⊢
      cases hownerField : kinds.fieldOf entityKind.above owner.kind with
      | none => rw [hownerField] at howner; cases howner
      | some ownerField =>
        rw [hownerField] at howner
        simp only [Option.bind_some] at howner ⊢
        rw [hkeeps _ (by rw [howner]; rfl)]
        exact howner
    obtain ⟨found, hfound, hcarries⟩ := complete_iff.mp hfull owner hownerFull
    rw [hscope] at hfound
    cases hfound
    have hfullCarries := hcarries pair hmem
    unfold Kinds.carriedId at hfullCarries
    rw [hfield] at hfullCarries
    simp only [Option.bind_some] at hfullCarries
    rw [hfullCarries, hpid]

end Directory

/-! ## A save, as it will be stored -/

/-- A save, as it is sent. -/
inductive Save where
  /-- A new entity, as the client gives it. -/
  | create (sent : Query)
  /-- A stored entity, and the entity that the client would make of it. -/
  | update (stored sent : Query)

/-- The entity that a save sends. -/
def Save.sent : Save → Query
  | .create sent => sent
  | .update _ sent => sent

namespace Kinds

variable {kinds : Kinds} {stored updated : Query}

/-- **The ownership fields of the configuration**: the field of each kind
that entities carry. -/
def ownershipFields (kinds : Kinds) : List String :=
  kinds.filterMap fun kind =>
    match kind.sort with
    | .carried field => some field
    | _ => none

/-- A field is an ownership field exactly where it is the field of a kind
that the configuration names and that entities carry. -/
theorem mem_ownershipFields {field : String} :
    field ∈ kinds.ownershipFields ↔ ∃ kind ∈ kinds, kind.sort = .carried field := by
  unfold ownershipFields
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨kind, hkind, hsome⟩
    refine ⟨kind, hkind, ?_⟩
    cases hsort : kind.sort with
    | carried found =>
      rw [hsort] at hsome
      cases hsome
      rfl
    | chosen => rw [hsort] at hsome; cases hsome
    | plain => rw [hsort] at hsome; cases hsome
  · rintro ⟨kind, hkind, hsort⟩
    exact ⟨kind, hkind, by rw [hsort]⟩

/--
**An update moves an entity** when it changes an ownership field. A
directory that is read from the records reads the scope of an actor from the
ownership fields of its record, so an update that moves the record of an
actor changes where such a directory has the actor lie.
-/
def Moves (kinds : Kinds) (stored updated : Query) : Prop :=
  ∃ field ∈ kinds.ownershipFields, stored (markField field) ≠ updated (markField field)

/-- Whether an update moves an entity can be computed. -/
instance decidableMoves (kinds : Kinds) (stored updated : Query) :
    Decidable (kinds.Moves stored updated) := by
  unfold Moves
  infer_instance

/-- **Records that agree on each ownership field give an actor the same
scope.** So the scope that a record gives its actor is the same after an
update of the record that does not move it, where the record is read from
the stored entity field by field. -/
theorem scope_congr {actor : Actor} {first second : List (String × Value)}
    (h : ∀ field ∈ kinds.ownershipFields, first.lookup field = second.lookup field) :
    kinds.scope actor first = kinds.scope actor second := by
  have hid : ∀ kind ∈ kinds, idOf actor first kind = idOf actor second kind := by
    intro kind hkind
    unfold idOf
    split
    · rfl
    · cases hsort : kind.sort with
      | carried field => exact h field (mem_ownershipFields.mpr ⟨kind, hkind, hsort⟩)
      | chosen => rfl
      | plain => rfl
  have hrequired : ∀ name, (kinds.kind name).bind (idOf actor first) =
      (kinds.kind name).bind (idOf actor second) := by
    intro name
    cases hkind : kinds.kind name with
    | none => rfl
    | some found =>
      unfold Kinds.kind at hkind
      exact hid found (List.mem_of_find?_eq_some hkind)
  have hpairs : ∀ rest : List Kind, (∀ kind ∈ rest, kind ∈ kinds) →
      (rest.filterMap fun kind => (idOf actor first kind).map fun id => (kind.name, id)) =
        rest.filterMap fun kind => (idOf actor second kind).map fun id => (kind.name, id) := by
    intro rest hrest
    induction rest with
    | nil => rfl
    | cons kind rest ih =>
      simp only [List.filterMap_cons]
      rw [hid kind (hrest kind List.mem_cons_self),
        ih fun other hother => hrest other (List.mem_cons_of_mem _ hother)]
  have hgiven : kinds.recordScope actor first = kinds.recordScope actor second := by
    unfold recordScope
    cases kinds.kind actor.kind with
    | none => rfl
    | some own =>
      simp only [hrequired]
      rw [hpairs kinds fun _ hkind => hkind]
  have hnone : kinds.NoActor actor first ↔ kinds.NoActor actor second := by
    unfold NoActor
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨kind, hkind, hstar⟩
      exact ⟨kind, hkind, by rw [← hid kind hkind]; exact hstar⟩
    · rintro ⟨kind, hkind, hstar⟩
      exact ⟨kind, hkind, by rw [hid kind hkind]; exact hstar⟩
  unfold scope
  rw [hgiven]
  by_cases hfirst : kinds.NoActor actor first
  · simp [hfirst, hnone.mp hfirst]
  · have hsecond : ¬ kinds.NoActor actor second := fun hsecond => hfirst (hnone.mpr hsecond)
    simp [hfirst, hsecond]

/-! ### The record of no actor -/

/-- The ownership fields of the kinds other than one: the fields by which
the record of an actor of that kind gives the other kinds an id. -/
def otherFields (kinds : Kinds) (name : String) : List String :=
  Kinds.ownershipFields (kinds.filter fun kind => decide (kind.name ≠ name))

/-- A field is one of them exactly where it is the field of a carried kind
of another name. -/
theorem mem_otherFields {name field : String} :
    field ∈ kinds.otherFields name ↔
      ∃ kind ∈ kinds, kind.name ≠ name ∧ kind.sort = .carried field := by
  unfold otherFields
  rw [mem_ownershipFields]
  constructor
  · rintro ⟨kind, hkind, hsort⟩
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp hkind
    exact ⟨kind, hmem, by simpa using hne, hsort⟩
  · rintro ⟨kind, hkind, hne, hsort⟩
    exact ⟨kind, List.mem_filter.mpr ⟨hkind, by simpa using hne⟩, hsort⟩

/--
**The record of no actor** (statement 56). An entity that is the record of
an actor holds the text `*` as its `id`, or in the ownership field of a
kind other than the actor's own. A directory that is read from the records
counts the actor of such a record as no actor, and of no other
(`Kinds.starRecord_iff_noActor`). An entity that is not the record of an
actor is never one.
-/
def StarRecord (kinds : Kinds) (entityKind : EntityKind) (entity : Query) : Prop :=
  match entityKind.recordOf with
  | none => False
  | some name =>
    entity (markField "id") = some star ∨
      ∃ field ∈ kinds.otherFields name, entity (markField field) = some star

/-- Whether an entity is the record of no actor can be computed. -/
instance decidableStarRecord (kinds : Kinds) (entityKind : EntityKind) (entity : Query) :
    Decidable (kinds.StarRecord entityKind entity) := by
  unfold StarRecord
  split <;> infer_instance

/-- An entity that is not the record of an actor is not the record of no
actor. -/
theorem not_starRecord_of_not_record {entityKind : EntityKind} {entity : Query}
    (hnone : entityKind.recordOf = none) : ¬ kinds.StarRecord entityKind entity := by
  unfold StarRecord
  simp [hnone]

/--
**The record of no actor is the record of an actor that is no actor.** Take
an entity that is the record of an actor of a kind, with an `id`, and a
record that holds each ownership field of the configuration as the entity
does. The entity is the record of no actor exactly where the actor of that
kind with that id, with that record, is no actor (`Kinds.NoActor`).
-/
theorem starRecord_iff_noActor {entityKind : EntityKind} {entity : Query} {name : String}
    {id : Value} {record : List (String × Value)}
    (hrecord : entityKind.recordOf = some name) (hid : entity (markField "id") = some id)
    (hfields : ∀ field ∈ kinds.ownershipFields,
      record.lookup field = entity (markField field)) :
    kinds.StarRecord entityKind entity ↔ kinds.NoActor ⟨name, id⟩ record := by
  unfold StarRecord NoActor
  simp only [hrecord]
  constructor
  · rintro (hstar | ⟨field, hfield, hstar⟩)
    · rw [hid] at hstar
      exact .inl (Option.some.inj hstar)
    · obtain ⟨kind, hkind, hne, hsort⟩ := mem_otherFields.mp hfield
      refine .inr ⟨kind, hkind, ?_⟩
      unfold idOf
      simp only [hne, ↓reduceIte, hsort]
      rw [hfields field (mem_ownershipFields.mpr ⟨kind, hkind, hsort⟩)]
      exact hstar
  · rintro (hstar | ⟨kind, hkind, hgives⟩)
    · exact .inl (by rw [hid]; exact congrArg some hstar)
    · unfold idOf at hgives
      split at hgives
      · split at hgives
        · cases hgives
        · exact .inl (by rw [hid]; exact hgives)
      · rename_i hne
        split at hgives
        · rename_i field hsort
          refine .inr ⟨field, mem_otherFields.mpr ⟨kind, hkind, hne, hsort⟩, ?_⟩
          rw [← hfields field (mem_ownershipFields.mpr ⟨kind, hkind, hsort⟩)]
          exact hgives
        · cases hgives

end Kinds

namespace EntityKind

variable {entityKind : EntityKind} {kinds : Kinds} {stored updated : Query}

/--
**An update changes a field by which a record names its policy or its
bound.**
-/
def Renames (entityKind : EntityKind) (stored updated : Query) : Prop :=
  ∃ field ∈ entityKind.names, stored (markField field) ≠ updated (markField field)

/-- Whether an update changes such a field can be computed. -/
instance decidableRenames (entityKind : EntityKind) (stored updated : Query) :
    Decidable (entityKind.Renames stored updated) := by
  unfold Renames
  infer_instance

/--
**The kind of entity, as an operation places it** (statements 42, 46, 62
and 68). A write that creates an entity places it by its other ownership
fields alone, and so does an update that changes a field by which a record
names its policy or its bound. So does a remove, and so does an update
that changes an ownership field. A load places a record by its own `id` as
well, and so does an update that changes neither a naming field nor an
ownership field.
-/
def placedFor (entityKind : EntityKind) (kinds : Kinds) : EntityOperation → EntityKind
  | .create _ => entityKind.above
  | .update stored updated =>
    if entityKind.Renames stored updated ∨ kinds.Moves stored updated then entityKind.above
    else entityKind
  | .load _ => entityKind
  | .remove _ => entityKind.above

/-- A kind of entity that is not the record of an actor is placed alike by
every operation. -/
theorem placedFor_of_not_record (hnone : entityKind.recordOf = none)
    (operation : EntityOperation) : entityKind.placedFor kinds operation = entityKind := by
  cases operation <;> simp [placedFor, above_eq_self hnone]

/-- **An update that changes a field which names a policy or a bound is
placed by the record's other ownership fields alone.** -/
theorem placedFor_update_of_renames (hrenames : entityKind.Renames stored updated) :
    entityKind.placedFor kinds (.update stored updated) = entityKind.above := by
  simp [placedFor, hrenames]

/-- **An update that changes an ownership field is placed by the record's
other ownership fields alone.** -/
theorem placedFor_update_of_moves (hmoves : kinds.Moves stored updated) :
    entityKind.placedFor kinds (.update stored updated) = entityKind.above := by
  simp [placedFor, hmoves]

/-- **An update that changes neither a naming field nor an ownership field
is placed as the entity itself.** -/
theorem placedFor_update_of_kept (hnames : ¬ entityKind.Renames stored updated)
    (hplace : ¬ kinds.Moves stored updated) :
    entityKind.placedFor kinds (.update stored updated) = entityKind := by
  simp [placedFor, hnames, hplace]

/-- However an operation is placed, the kind is on the configuration's
list of closed kinds or off it as before. -/
theorem closed_placedFor (operation : EntityOperation) :
    (entityKind.placedFor kinds operation).closed = entityKind.closed := by
  cases operation with
  | load stored => rfl
  | remove stored => rfl
  | create created => rfl
  | update stored updated =>
    show (if entityKind.Renames stored updated ∨ kinds.Moves stored updated then
      entityKind.above else entityKind).closed = entityKind.closed
    split <;> rfl

end EntityKind

namespace Kinds

variable {kinds : Kinds} {entityKind : EntityKind} {policies : Value → Option Scope}
variable {record : Query}

/--
One field of a record names a stored policy that lies above the record: the
policy is stored, and the record carries, by its other ownership fields,
every pair that the policy carries. A field with no value names nothing.
-/
def NamesAbove (kinds : Kinds) (entityKind : EntityKind) (policies : Value → Option Scope)
    (record : Query) (field : String) : Prop :=
  match record (markField field) with
  | none => True
  | some id =>
    match policies id with
    | none => False
    | some pairs =>
      ∀ pair ∈ pairs, kinds.carriedId entityKind.above record pair.1 = some pair.2

/-- Whether a field names a policy that lies above the record can be
computed. -/
instance decidableNamesAbove (kinds : Kinds) (entityKind : EntityKind)
    (policies : Value → Option Scope) (record : Query) (field : String) :
    Decidable (kinds.NamesAbove entityKind policies record field) := by
  unfold NamesAbove
  split
  · infer_instance
  · split <;> infer_instance

/--
**The policy and the bound that a record names lie above it** (statements
42, 48 and 64). `policies` gives the pairs that the stored policy with an id
carries, where one is stored. Each field by which the record names a
policy names one that is stored, and that carries only pairs which the
record's other ownership fields give.
-/
def NamedFromAbove (kinds : Kinds) (entityKind : EntityKind)
    (policies : Value → Option Scope) (record : Query) : Prop :=
  ∀ field ∈ entityKind.names, kinds.NamesAbove entityKind policies record field

/-- Whether the policies that a record names lie above it can be
computed. -/
instance decidableNamedFromAbove (kinds : Kinds) (entityKind : EntityKind)
    (policies : Value → Option Scope) (record : Query) :
    Decidable (kinds.NamedFromAbove entityKind policies record) := by
  unfold NamedFromAbove
  infer_instance

/-- The policies that a record names lie above it exactly where each
naming field that has a value names a stored policy, and the record
carries every pair of that policy by its other ownership fields. -/
theorem namedFromAbove_iff :
    kinds.NamedFromAbove entityKind policies record ↔
      ∀ field ∈ entityKind.names, ∀ id, record (markField field) = some id →
        ∃ pairs, policies id = some pairs ∧
          ∀ pair ∈ pairs, kinds.carriedId entityKind.above record pair.1 = some pair.2 := by
  unfold NamedFromAbove NamesAbove
  constructor
  · intro hall field hfield id hid
    have hnames := hall field hfield
    simp only [hid] at hnames
    cases hpolicy : policies id with
    | none => simp only [hpolicy] at hnames
    | some pairs =>
      simp only [hpolicy] at hnames
      exact ⟨pairs, rfl, hnames⟩
  · intro hall field hfield
    cases hid : record (markField field) with
    | none => trivial
    | some id =>
      obtain ⟨pairs, hpolicy, hcarries⟩ := hall field hfield id hid
      simp only [hpolicy]
      exact hcarries

end Kinds

namespace Directory

variable {dir wider : Directory} {kinds : Kinds} {owned : Actor → Policy}
variable {limits : Limits} {who : Identification} {policies : Value → Option Scope}
variable {user actor owner : Actor} {context scope : Scope}
variable {entityKind : EntityKind} {message acting entity sent stored : Query}
variable {key : Key} {copy : List (Actor × Actor)} {save : Save}

/--
**What a new entity is filled from** (statement 39): the completed context.
Where the kind of entity is configured to fill `user` from the acting user,
it is the completed context with the acting user, who is added where the
context gives no user.
-/
def fillFrom (dir : Directory) (user : Actor) (context : Scope) (entityKind : EntityKind) :
    Scope :=
  if entityKind.fillsUser then dir.completedFor user context else dir.completed context

/--
**The entity as it will be stored.** A new entity is filled from the
context (statement 39), and each saved entity is then filled from the
records of the actors that its ownership fields name (statement 37). An
update is not filled from the context.
-/
def toStore (dir : Directory) (kinds : Kinds) (user : Actor) (context : Scope)
    (entityKind : EntityKind) : Save → Query
  | .create sent =>
    dir.completion kinds entityKind
      (kinds.fill entityKind (dir.fillFrom user context entityKind) sent)
  | .update _ sent => dir.completion kinds entityKind sent

/-- The operation that a save is, on the entity as it will be stored. -/
def operation (dir : Directory) (kinds : Kinds) (user : Actor) (context : Scope)
    (entityKind : EntityKind) : Save → EntityOperation
  | .create sent => .create (dir.toStore kinds user context entityKind (.create sent))
  | .update stored sent =>
    .update stored (dir.toStore kinds user context entityKind (.update stored sent))

/-- **A value that the client gives is kept**, on a create and on an
update. -/
theorem toStore_of_isSome :
    ∀ {save : Save}, (save.sent key).isSome →
      dir.toStore kinds user context entityKind save key = save.sent key
  | .create sent, hsome => by
    show dir.completion kinds entityKind _ key = sent key
    have hfilled : kinds.fill entityKind (dir.fillFrom user context entityKind) sent key =
        sent key := Kinds.fill_of_isSome hsome
    rw [completion_of_isSome (by rw [hfilled]; exact hsome), hfilled]
  | .update _ sent, hsome => completion_of_isSome hsome

/--
**The check of an operation, with a record's writes set from above**
(statements 42 and 46). It is the check with bounds, for the kind of entity
as the operation places it.
-/
def AllowsOperationPlaced (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (message acting : Query) (operation : EntityOperation) : Prop :=
  dir.AllowsOperationBounded kinds owned limits who context
    (entityKind.placedFor kinds operation) message acting operation

/-- Whether an operation is allowed, with a record's writes set from above,
can be computed. -/
instance decidableAllowsOperationPlaced (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (who : Identification) (context : Scope)
    (entityKind : EntityKind) (message acting : Query) (operation : EntityOperation) :
    Decidable (dir.AllowsOperationPlaced kinds owned limits who context entityKind message
      acting operation) := by
  unfold AllowsOperationPlaced
  infer_instance

/--
**An update is of the stored entity.** The entity as it will be stored has
the `id` of the stored one. A create asks nothing here.
-/
def SameEntity (dir : Directory) (kinds : Kinds) (user : Actor) (context : Scope)
    (entityKind : EntityKind) : Save → Prop
  | .create _ => True
  | .update stored sent =>
    dir.toStore kinds user context entityKind (.update stored sent) (markField "id") =
      stored (markField "id")

/-- Whether an update is of the stored entity can be computed. -/
instance decidableSameEntity (dir : Directory) (kinds : Kinds) (user : Actor)
    (context : Scope) (entityKind : EntityKind) (save : Save) :
    Decidable (dir.SameEntity kinds user context entityKind save) := by
  cases save with
  | create sent => exact isTrue trivial
  | update stored sent =>
    unfold SameEntity
    infer_instance

/--
**A save is allowed** where five things hold. The entity as it will be
stored carries every kind of where it lies (statement 37). The policy and
the bound that it names lie above it (statements 42 and 48). The operation
is allowed on it, with a record's writes set from above. An update is of
the stored entity. And the entity as it will be stored is not the record of
no actor (statement 56).
-/
def AllowsSave (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (limits : Limits)
    (policies : Value → Option Scope) (who : Identification) (context : Scope)
    (entityKind : EntityKind) (message acting : Query) (save : Save) : Prop :=
  dir.Complete kinds entityKind (dir.toStore kinds who.user context entityKind save) ∧
    kinds.NamedFromAbove entityKind policies
      (dir.toStore kinds who.user context entityKind save) ∧
    dir.AllowsOperationPlaced kinds owned limits who context entityKind message acting
      (dir.operation kinds who.user context entityKind save) ∧
    dir.SameEntity kinds who.user context entityKind save ∧
    ¬ kinds.StarRecord entityKind (dir.toStore kinds who.user context entityKind save)

/-- Whether a save is allowed can be computed. -/
instance decidableAllowsSave (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (policies : Value → Option Scope) (who : Identification)
    (context : Scope) (entityKind : EntityKind) (message acting : Query) (save : Save) :
    Decidable (dir.AllowsSave kinds owned limits policies who context entityKind message
      acting save) := by
  unfold AllowsSave
  infer_instance

/-! ## What follows for a save -/

/-- **What is stored carries every kind of where it lies.** -/
theorem AllowsSave.complete
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      save) :
    dir.Complete kinds entityKind (dir.toStore kinds who.user context entityKind save) :=
  h.1

/--
**Ownership never grants a save.** A save that is allowed is allowed, on
the entity as it will be stored, by the policy that applies: the merge of
the policies of the actors that the user reaches.
-/
theorem AllowsSave.applies
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      save) :
    (dir.applies owned who.user).AllowsOperation message acting
      (dir.operation kinds who.user context entityKind save) :=
  (AllowsOperationBounded.allowsOperationIn h.2.2.1).applies

/-- **An update that is allowed is of the stored entity**: the entity as it
will be stored has the `id` of the stored one. -/
theorem AllowsSave.sameEntity
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.update stored sent)) :
    dir.toStore kinds who.user context entityKind (.update stored sent) (markField "id") =
      stored (markField "id") :=
  h.2.2.2.1

/-- **No record of no actor is saved** (statement 56). What a save that is
allowed stores is not the record of no actor. -/
theorem AllowsSave.not_starRecord
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      save) :
    ¬ kinds.StarRecord entityKind (dir.toStore kinds who.user context entityKind save) :=
  h.2.2.2.2

/--
**A record that is saved is the record of an actor.** Take a save that is
allowed, of an entity that is the record of an actor of a kind, and that is
stored with an `id`. Take a record that holds each ownership field of the
configuration as the stored entity does. The actor of that kind with that
id, with that record, is an actor. So its scope is what the record gives it
(`Kinds.scope_eq_recordScope`).
-/
theorem AllowsSave.not_noActor {name : String} {id : Value} {record : List (String × Value)}
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      save)
    (hrecord : entityKind.recordOf = some name)
    (hid : dir.toStore kinds who.user context entityKind save (markField "id") = some id)
    (hfields : ∀ field ∈ kinds.ownershipFields,
      record.lookup field =
        dir.toStore kinds who.user context entityKind save (markField field)) :
    ¬ kinds.NoActor ⟨name, id⟩ record :=
  fun hnone => h.not_starRecord ((Kinds.starRecord_iff_noActor hrecord hid hfields).mpr hnone)

/-- **No record is saved with the text `*` as its `id`** (statement 56). A
save of an entity that is the record of an actor is refused where the
client gives it that `id`. -/
theorem not_allowsSave_of_id_star (hrecord : entityKind.recordOf.isSome)
    (hid : save.sent (markField "id") = some star) :
    ¬ dir.AllowsSave kinds owned limits policies who context entityKind message acting
      save := by
  intro h
  apply h.not_starRecord
  obtain ⟨name, hname⟩ := Option.isSome_iff_exists.mp hrecord
  unfold Kinds.StarRecord
  simp only [hname]
  left
  rw [toStore_of_isSome (by rw [hid]; rfl), hid]

/-- **No record is saved that gives a kind the text `*` as its id**
(statement 56). A save of an entity that is the record of an actor is
refused where the client gives it that text in the ownership field of a
kind other than the actor's own. -/
theorem not_allowsSave_of_field_star {name field : String}
    (hrecord : entityKind.recordOf = some name) (hfield : field ∈ kinds.otherFields name)
    (hstar : save.sent (markField field) = some star) :
    ¬ dir.AllowsSave kinds owned limits policies who context entityKind message acting
      save := by
  intro h
  apply h.not_starRecord
  unfold Kinds.StarRecord
  simp only [hrecord]
  right
  exact ⟨field, hfield, by rw [toStore_of_isSome (by rw [hstar]; rfl), hstar]⟩

/-- **A user whose id is the text `*` saves nothing** (statement 56), in a
directory with no actor of that id. -/
theorem StarFree.not_allowsSave_of_user_star (hfree : dir.StarFree)
    (hid : who.user.id = star) :
    ¬ dir.AllowsSave kinds owned limits policies who context entityKind message acting
      save :=
  fun h => hfree.not_allowsOperationBounded_of_user_star hid h.2.2.1

/-- **No update stores an entity under the id of another.** An update is
refused where the client gives the entity an `id` that the stored entity
does not have. -/
theorem not_allowsSave_update_of_id_differs {id : Value}
    (hid : sent (markField "id") = some id) (hne : stored (markField "id") ≠ some id) :
    ¬ dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.update stored sent) := by
  intro h
  have hsame := h.sameEntity
  rw [toStore_of_isSome (save := .update stored sent)
    (by show (sent (markField "id")).isSome = true; rw [hid]; rfl)] at hsame
  exact hne (hsame.symm.trans hid)

/-- **No request made with a bounded credential saves a kind of entity on
the configuration's list.** -/
theorem not_allowsSave_of_barred (hbarred : who.Barred entityKind) :
    ¬ dir.AllowsSave kinds owned limits policies who context entityKind message acting
      save := by
  rintro ⟨-, -, hplaced, -⟩
  have hstill : who.Barred (entityKind.placedFor kinds
      (dir.operation kinds who.user context entityKind save)) :=
    ⟨hbarred.1, (EntityKind.closed_placedFor _).trans hbarred.2⟩
  cases save with
  | create sent => exact hplaced.1 hstill
  | update stored sent => exact hplaced.1 hstill

/-- The entity as it will be stored is found from no membership. -/
theorem toStore_withMemberships :
    (dir.withMemberships copy).toStore kinds user context entityKind save =
      dir.toStore kinds user context entityKind save := by
  cases save <;> rfl

/-- The operation that a save is reads no membership. -/
theorem operation_withMemberships :
    (dir.withMemberships copy).operation kinds user context entityKind save =
      dir.operation kinds user context entityKind save := by
  cases save <;> rfl

/-- Whether an update is of the stored entity is found from no
membership. -/
theorem sameEntity_withMemberships :
    (dir.withMemberships copy).SameEntity kinds user context entityKind save =
      dir.SameEntity kinds user context entityKind save := by
  cases save <;> rfl

/-- **A kept copy that covers the reach gives the same answer for a
save.** -/
theorem allowsSave_withMemberships (hcovers : Covers dir who.user copy) :
    (dir.withMemberships copy).AllowsSave kinds owned limits policies who context entityKind
        message acting save ↔
      dir.AllowsSave kinds owned limits policies who context entityKind message acting
        save := by
  unfold AllowsSave AllowsOperationPlaced
  rw [toStore_withMemberships, operation_withMemberships, sameEntity_withMemberships,
    allowsOperationBounded_withMemberships hcovers]
  exact Iff.rfl

/-- Whether an entity is complete is read from the records alone. -/
theorem Complete.of_scope_eq (hscope : wider.scope = dir.scope)
    (h : dir.Complete kinds entityKind entity) : wider.Complete kinds entityKind entity := by
  unfold Complete ownersGive at *
  rw [hscope]
  exact h

/-- **A new membership never takes a save away.** With the same records and
more memberships, a save that was allowed is still allowed. -/
theorem AllowsSave.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      save) :
    wider.AllowsSave kinds owned limits policies who context entityKind message acting
      save := by
  obtain ⟨hcomplete, hnamed, hplaced, hsame, hactor⟩ := h
  have hstore : wider.toStore kinds who.user context entityKind save =
      dir.toStore kinds who.user context entityKind save :=
    (congrArg (fun other => other.toStore kinds who.user context entityKind save)
      (eq_withMemberships hscope)).trans toStore_withMemberships
  have hoperation : wider.operation kinds who.user context entityKind save =
      dir.operation kinds who.user context entityKind save :=
    (congrArg (fun other => other.operation kinds who.user context entityKind save)
      (eq_withMemberships hscope)).trans operation_withMemberships
  have hentity : wider.SameEntity kinds who.user context entityKind save =
      dir.SameEntity kinds who.user context entityKind save :=
    (congrArg (fun other => other.SameEntity kinds who.user context entityKind save)
      (eq_withMemberships hscope)).trans sameEntity_withMemberships
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstore]
    exact hcomplete.of_scope_eq hscope
  · rw [hstore]
    exact hnamed
  · unfold AllowsOperationPlaced
    rw [hoperation]
    exact AllowsOperationBounded.mono hscope hmore hplaced
  · rw [hentity]
    exact hsame
  · rw [hstore]
    exact hactor

/-! ### A new entity, and the context -/

/--
**A new entity lies within a consistent context, once it is filled, exactly
where each ownership field that the client gave agrees with the context.**
The carried kinds have a field each.
-/
theorem within_fill_iff (hapart : kinds.FieldsApart entityKind)
    (hconsistent : dir.Consistent context) :
    kinds.Within (dir.withinContext context) entityKind.above
        (kinds.fill entityKind (dir.fillFrom user context entityKind) sent) ↔
      ∀ pair ∈ dir.completed context, ∀ field,
        kinds.fieldOf entityKind.above pair.1 = some field →
          ∀ id, sent (markField field) = some id → id = pair.2 := by
  have hwithin : dir.withinContext context = dir.completed context := by
    simp [withinContext, hconsistent]
  have hfrom : ∀ pair ∈ dir.completed context,
      (dir.fillFrom user context entityKind).lookup pair.1 = some pair.2 := by
    intro pair hpair
    unfold fillFrom
    split
    · exact (lookup_eq_some_iff_mem oneEach_completedFor).mpr
        (mem_completedFor.mpr (Or.inl hpair))
    · exact (lookup_eq_some_iff_mem oneEach_completed).mpr hpair
  rw [hwithin]
  unfold Kinds.Within
  constructor
  · intro hall pair hpair field hfield id hid
    have hcarried := hall pair hpair (by rw [hfield]; rfl)
    rw [Kinds.carriedId_fill hapart] at hcarried
    unfold Kinds.carriedId at hcarried
    rw [hfield] at hcarried
    simp only [Option.bind_some, hid, Option.some_or] at hcarried
    exact Option.some.inj hcarried
  · intro hall pair hpair hsome
    obtain ⟨field, hfield⟩ := Option.isSome_iff_exists.mp hsome
    rw [Kinds.carriedId_fill hapart]
    unfold Kinds.carriedId
    rw [hfield]
    simp only [Option.bind_some, hfrom pair hpair]
    cases hid : sent (markField field) with
    | none => rfl
    | some id => rw [hall pair hpair field hfield id hid]; rfl

/-- What is within a context is still within it once it is completed from
the records. -/
theorem within_completion {within : Scope}
    (h : kinds.Within within entityKind.above entity) :
    kinds.Within within entityKind.above (dir.completion kinds entityKind entity) := by
  intro pair hpair hsome
  have hcarried := h pair hpair hsome
  unfold Kinds.carriedId at hcarried ⊢
  obtain ⟨field, hfield⟩ := Option.isSome_iff_exists.mp hsome
  rw [hfield] at hcarried ⊢
  simp only [Option.bind_some] at hcarried ⊢
  rw [completion_of_isSome (by rw [hcarried]; rfl)]
  exact hcarried

/-! ### A complete entity, and the bounds of its places -/

/--
**A complete entity lies in the scope of each actor that its ownership
fields name.**
-/
theorem Complete.liesIn_owner {completed : Scope} (h : dir.Complete kinds entityKind entity)
    (howner : owner ∈ kinds.owners entityKind entity) (hscope : dir.scope owner = some scope) :
    kinds.LiesIn completed entityKind.above entity scope := by
  obtain ⟨found, hfound, hcarries⟩ := complete_iff.mp h owner howner
  rw [hscope] at hfound
  cases hfound
  intro pair hpair
  have hid := hcarries pair hpair
  obtain ⟨field, hsort⟩ :=
    Kinds.carried_of_fieldOf_isSome (Kinds.fieldOf_isSome_of_carriedId hid)
  exact Kinds.gives_iff.mpr (Or.inl ⟨field, hsort, hid⟩)

/--
**For a complete entity, the places whose bounds apply are those that it
names**, placed by its other ownership fields alone.
-/
theorem Complete.entityPlaces_eq_places (h : dir.Complete kinds entityKind entity) :
    dir.entityPlaces kinds entityKind.above entity = kinds.places entityKind.above entity :=
  entityPlaces_eq_places_of_liesIn (completed := []) fun _ hnamed _ hscope =>
    h.liesIn_owner (Kinds.mem_owners.mpr (Kinds.mem_places.mp hnamed).2) hscope

/--
**For a complete entity, the bounds of places ask what they would ask if a
bound applied only where the entity lies in the scope of its place.** Take
a complete entity, placed by its other ownership fields alone, and a check
that is put to the bound of a place. These two say the same. Each place
whose bound applies has a record, and its bound passes the check. And each
place that the entity names has a record, and where the entity lies in the
scope of the place, its bound passes the check.
-/
theorem Complete.forall_entityPlaces_iff {completed : Scope} {allows : Policy → Prop}
    (h : dir.Complete kinds entityKind entity) :
    (∀ place ∈ dir.entityPlaces kinds entityKind.above entity, (dir.scope place).isSome ∧
        ∀ policy, limits.bound place = some policy → allows policy) ↔
      ∀ place ∈ kinds.places entityKind.above entity, ∃ scope, dir.scope place = some scope ∧
        (kinds.LiesIn completed entityKind.above entity scope →
          ∀ policy, limits.bound place = some policy → allows policy) := by
  rw [h.entityPlaces_eq_places]
  refine forall_congr' fun place => imp_congr_right fun hmem => ?_
  have howner := Kinds.mem_owners.mpr (Kinds.mem_places.mp hmem).2
  constructor
  · rintro ⟨hsome, hall⟩
    obtain ⟨scope, hscope⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨scope, hscope, fun _ => hall⟩
  · rintro ⟨scope, hscope, himp⟩
    exact ⟨by rw [hscope]; rfl, himp (h.liesIn_owner howner hscope)⟩

/--
**A complete entity lies in the scope of each actor that its ownership
fields name, placed as itself too**, where the kind that it is the record
of is carried by no ownership field.
-/
theorem Complete.liesIn_owner_placed {completed : Scope}
    (hnot : ∀ own, entityKind.recordOf = some own → own ∉ entityKind.carries)
    (h : dir.Complete kinds entityKind entity)
    (howner : owner ∈ kinds.owners entityKind entity) (hscope : dir.scope owner = some scope) :
    kinds.LiesIn completed entityKind entity scope := by
  obtain ⟨found, hfound, hcarries⟩ := complete_iff.mp h owner howner
  rw [hscope] at hfound
  cases hfound
  intro pair hpair
  have hid := hcarries pair hpair
  rw [Kinds.carriedId_above_of_ne (Kinds.ne_recordOf_of_carriedId_above hnot hid)] at hid
  obtain ⟨field, hsort⟩ :=
    Kinds.carried_of_fieldOf_isSome (Kinds.fieldOf_isSome_of_carriedId hid)
  exact Kinds.gives_iff.mpr (Or.inl ⟨field, hsort, hid⟩)

/--
**The bound of each place that an ownership field names binds an entity
that is placed as itself too.** Take a kind of entity that carries, by no
ownership field, the kind which it is the record of, and an entity of it
that is allowed, placed as itself. For each place that an ownership field
of it names, the bound that the record of the place names allows the
request.
-/
theorem AllowsEntityBounded.placeAllows_placed {place : Actor} {policy : Policy}
    (hnot : ∀ own, entityKind.recordOf = some own → own ∉ entityKind.carries)
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity)
    (hmem : place ∈ kinds.places entityKind.above entity)
    (hbound : limits.bound place = some policy) :
    policy.AllowsEntity message acting entity := by
  have hplace := Kinds.mem_places.mp hmem
  have hsame := Kinds.carriedId_above_of_ne (kinds := kinds) (entity := entity)
    (Kinds.ne_recordOf_of_carriedId_above hnot hplace.2)
  have hmem' : place ∈ kinds.places entityKind entity :=
    Kinds.mem_places.mpr ⟨hplace.1, by rw [← hsame]; exact hplace.2⟩
  exact h.placeAllows (mem_entityPlaces_of_mem_places hmem') hbound

/-- **A value that the client gives must lie within the context**
(statement 39). A create is refused where the client gives an ownership
field an id that differs from the one which the context gives its kind. -/
theorem not_allowsSave_create_of_differs {pair : String × Value} {field : String} {id : Value}
    (hpair : pair ∈ dir.withinContext context)
    (hfield : kinds.fieldOf entityKind.above pair.1 = some field)
    (hid : sent (markField field) = some id) (hne : id ≠ pair.2) :
    ¬ dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.create sent) := by
  rintro ⟨-, -, hplaced, -⟩
  have hwithin : kinds.Within (dir.withinContext context) entityKind.above
      (dir.toStore kinds who.user context entityKind (.create sent)) :=
    (AllowsEntityBounded.allowsEntityIn hplaced.2).1
  have hcarried := hwithin pair hpair (by rw [hfield]; rfl)
  unfold Kinds.carriedId at hcarried
  rw [hfield] at hcarried
  simp only [Option.bind_some] at hcarried
  rw [toStore_of_isSome (save := .create sent)
    (by show (sent (markField field)).isSome = true; rw [hid]; rfl)] at hcarried
  exact hne (Option.some.inj (hid.symm.trans hcarried))

/-! ### Set from above -/

/--
**An entity that is placed by its other ownership fields alone is allowed
only by a policy that is held from above.** Take a kind that the kind of
entity does not carry by an ownership field, and that is not chosen. A
request on the entity that is allowed is allowed by the policy of an actor
which the user's reach holds in a scope that does not give the kind.
-/
theorem AllowsEntityBounded.heldIn_above {name : String} (hnot : name ∉ entityKind.carries)
    (hchosen : (kinds.kind name).map Kind.sort ≠ some .chosen)
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind.above message
      acting entity) :
    ∃ actor scope, HeldIn dir who.user actor scope ∧ (∀ pair ∈ scope, pair.1 ≠ name) ∧
      (owned actor).AllowsEntity message acting entity := by
  obtain ⟨-, actor, ⟨scope, hheld, hlies⟩, hallows⟩ := h.allowsEntityIn
  refine ⟨actor, scope, hheld, fun pair hpair hname => ?_, hallows⟩
  subst hname
  exact Kinds.not_liesIn_above_of_not_mem hnot hchosen hpair hlies

/--
**A record is created from above** (statement 46, and statement 7 of
contexts.md). Take a kind that the kind of entity does not carry by an
ownership field, and that is not chosen. A create that is allowed is
allowed, on the entity as it will be stored, by the policy of an actor
which the user's reach holds in a scope that does not give the kind.
-/
theorem AllowsSave.heldIn_above_of_create {name : String} (hnot : name ∉ entityKind.carries)
    (hchosen : (kinds.kind name).map Kind.sort ≠ some .chosen)
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.create sent)) :
    ∃ actor scope, HeldIn dir who.user actor scope ∧ (∀ pair ∈ scope, pair.1 ≠ name) ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind (.create sent)) :=
  AllowsEntityBounded.heldIn_above hnot hchosen h.2.2.1.2

/--
**The policy and the bound of a record are named from above** (statement
46, and statement 7 of contexts.md). Take a kind that the kind of entity
does not carry by an ownership field, and that is not chosen. An update
that changes a field which names a policy or a bound, and that is allowed,
is allowed by policies of actors which the user's reach holds in scopes
that do not give the kind: one for the stored entity, and one for the
entity as it will be stored.
-/
theorem AllowsSave.heldIn_above_of_renames {name : String} (hnot : name ∉ entityKind.carries)
    (hchosen : (kinds.kind name).map Kind.sort ≠ some .chosen)
    (hrenames : entityKind.Renames stored
      (dir.toStore kinds who.user context entityKind (.update stored sent)))
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.update stored sent)) :
    (∃ actor scope, HeldIn dir who.user actor scope ∧ (∀ pair ∈ scope, pair.1 ≠ name) ∧
      (owned actor).AllowsEntity message acting stored) ∧
    ∃ actor scope, HeldIn dir who.user actor scope ∧ (∀ pair ∈ scope, pair.1 ≠ name) ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind (.update stored sent)) := by
  have hplaced := h.2.2.1
  simp only [AllowsOperationPlaced, operation,
    EntityKind.placedFor_update_of_renames hrenames] at hplaced
  exact ⟨AllowsEntityBounded.heldIn_above hnot hchosen hplaced.2.1,
    AllowsEntityBounded.heldIn_above hnot hchosen hplaced.2.2⟩

/--
**A record is moved from above** (statement 68). Take a kind that the kind
of entity does not carry by an ownership field, and that is not chosen. An
update that changes an ownership field, and that is allowed, is allowed by
policies of actors which the user's reach holds in scopes that do not give
the kind: one for the stored entity, and one for the entity as it will be
stored.
-/
theorem AllowsSave.heldIn_above_of_moves {name : String} (hnot : name ∉ entityKind.carries)
    (hchosen : (kinds.kind name).map Kind.sort ≠ some .chosen)
    (hmoves : kinds.Moves stored
      (dir.toStore kinds who.user context entityKind (.update stored sent)))
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.update stored sent)) :
    (∃ actor scope, HeldIn dir who.user actor scope ∧ (∀ pair ∈ scope, pair.1 ≠ name) ∧
      (owned actor).AllowsEntity message acting stored) ∧
    ∃ actor scope, HeldIn dir who.user actor scope ∧ (∀ pair ∈ scope, pair.1 ≠ name) ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind (.update stored sent)) := by
  have hplaced := h.2.2.1
  simp only [AllowsOperationPlaced, operation,
    EntityKind.placedFor_update_of_moves hmoves] at hplaced
  exact ⟨AllowsEntityBounded.heldIn_above hnot hchosen hplaced.2.1,
    AllowsEntityBounded.heldIn_above hnot hchosen hplaced.2.2⟩

/--
**A record is removed from above** (statement 62). Take a kind that the kind
of entity does not carry by an ownership field, and that is not chosen. A
remove that is allowed, with a record's writes set from above, is allowed by
the policy of an actor which the user's reach holds in a scope that does not
give the kind.
-/
theorem AllowsOperationPlaced.heldIn_above_of_remove {name : String}
    (hnot : name ∉ entityKind.carries)
    (hchosen : (kinds.kind name).map Kind.sort ≠ some .chosen)
    (h : dir.AllowsOperationPlaced kinds owned limits who context entityKind message acting
      (.remove stored)) :
    ∃ actor scope, HeldIn dir who.user actor scope ∧ (∀ pair ∈ scope, pair.1 ≠ name) ∧
      (owned actor).AllowsEntity message acting stored :=
  AllowsEntityBounded.heldIn_above hnot hchosen h.2

/--
**An update changes what is set from above only from above** (statement
46, and statement 7 of contexts.md). Take a kind that the kind of entity
does not carry by an ownership field, and that is not chosen. An update
that is allowed stores an entity with the `id` of the stored one. And
either each field that names a policy or a bound, and each ownership field,
keeps the value that the stored entity has, or the update is allowed by
policies of actors which the user's reach holds in scopes that do not give
the kind: one for the stored entity, and one for the entity as it will be
stored.
-/
theorem AllowsSave.kept_or_above {name : String} (hnot : name ∉ entityKind.carries)
    (hchosen : (kinds.kind name).map Kind.sort ≠ some .chosen)
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.update stored sent)) :
    dir.toStore kinds who.user context entityKind (.update stored sent) (markField "id") =
        stored (markField "id") ∧
      (((∀ field ∈ entityKind.names,
            dir.toStore kinds who.user context entityKind (.update stored sent)
              (markField field) = stored (markField field)) ∧
          ∀ field ∈ kinds.ownershipFields,
            dir.toStore kinds who.user context entityKind (.update stored sent)
              (markField field) = stored (markField field)) ∨
        ((∃ actor scope, HeldIn dir who.user actor scope ∧ (∀ pair ∈ scope, pair.1 ≠ name) ∧
            (owned actor).AllowsEntity message acting stored) ∧
          ∃ actor scope, HeldIn dir who.user actor scope ∧ (∀ pair ∈ scope, pair.1 ≠ name) ∧
            (owned actor).AllowsEntity message acting
              (dir.toStore kinds who.user context entityKind (.update stored sent)))) := by
  refine ⟨h.sameEntity, ?_⟩
  by_cases hrenames : entityKind.Renames stored
      (dir.toStore kinds who.user context entityKind (.update stored sent))
  · exact .inr (h.heldIn_above_of_renames hnot hchosen hrenames)
  by_cases hmoves : kinds.Moves stored
      (dir.toStore kinds who.user context entityKind (.update stored sent))
  · exact .inr (h.heldIn_above_of_moves hnot hchosen hmoves)
  refine .inl ⟨fun field hfield => ?_, fun field hfield => ?_⟩
  · apply Classical.byContradiction
    intro hne
    exact hrenames ⟨field, hfield, fun hsame => hne hsame.symm⟩
  · apply Classical.byContradiction
    intro hne
    exact hmoves ⟨field, hfield, fun hsame => hne hsame.symm⟩

/-- **No user's own policy lets the user choose its policy.** An actor that
the user's reach holds in a scope which does not give a kind is not the
user, where the user's own scope gives the kind. -/
theorem ne_user_of_heldIn_of_not_gives {name : String} (hheld : HeldIn dir user actor scope)
    (hnone : ∀ pair ∈ scope, pair.1 ≠ name)
    (hown : ∀ own, dir.scope user = some own → ∃ pair ∈ own, pair.1 = name) :
    actor ≠ user := by
  rintro rfl
  obtain ⟨pair, hpair, hname⟩ := hown scope (heldIn_user_iff.mp hheld)
  exact hnone pair hpair hname

/-! ### The scope in which a write from above is held -/

/--
**An entity that is placed by its other ownership fields alone is allowed
only by a policy that is held in a scope of the kinds which those fields
carry, and of chosen kinds.** A request on the entity that is allowed is
allowed by the policy of an actor which the user's reach holds in such a
scope (`Kinds.CarriedOrChosen`).
-/
theorem AllowsEntityBounded.heldIn_carriedOrChosen
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind.above message
      acting entity) :
    ∃ actor scope, HeldIn dir who.user actor scope ∧
      kinds.CarriedOrChosen (dir.completed context) entityKind entity scope ∧
      (owned actor).AllowsEntity message acting entity := by
  obtain ⟨-, actor, ⟨scope, hheld, hlies⟩, hallows⟩ := h.allowsEntityIn
  exact ⟨actor, scope, hheld, hlies.carriedOrChosen, hallows⟩

/--
**A create is allowed by a policy that is held in a scope of the kinds
which the new entity carries from above, and of chosen kinds.** A create
that is allowed is allowed, on the entity as it will be stored, by the
policy of an actor which the user's reach holds in such a scope
(`Kinds.CarriedOrChosen`).
-/
theorem AllowsSave.heldIn_carriedOrChosen_of_create
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.create sent)) :
    ∃ actor scope, HeldIn dir who.user actor scope ∧
      kinds.CarriedOrChosen (dir.completed context) entityKind
        (dir.toStore kinds who.user context entityKind (.create sent)) scope ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind (.create sent)) :=
  AllowsEntityBounded.heldIn_carriedOrChosen h.2.2.1.2

/--
**The policy and the bound of a record are named by policies that are held
in scopes of the kinds which the record carries from above, and of chosen
kinds.** An update that changes a field which names a policy or a bound,
and that is allowed, is allowed by policies of actors which the user's
reach holds in such scopes (`Kinds.CarriedOrChosen`): one for the stored
entity, and one for the entity as it will be stored.
-/
theorem AllowsSave.heldIn_carriedOrChosen_of_renames
    (hrenames : entityKind.Renames stored
      (dir.toStore kinds who.user context entityKind (.update stored sent)))
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.update stored sent)) :
    (∃ actor scope, HeldIn dir who.user actor scope ∧
      kinds.CarriedOrChosen (dir.completed context) entityKind stored scope ∧
      (owned actor).AllowsEntity message acting stored) ∧
    ∃ actor scope, HeldIn dir who.user actor scope ∧
      kinds.CarriedOrChosen (dir.completed context) entityKind
        (dir.toStore kinds who.user context entityKind (.update stored sent)) scope ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind (.update stored sent)) := by
  have hplaced := h.2.2.1
  simp only [AllowsOperationPlaced, operation,
    EntityKind.placedFor_update_of_renames hrenames] at hplaced
  exact ⟨AllowsEntityBounded.heldIn_carriedOrChosen hplaced.2.1,
    AllowsEntityBounded.heldIn_carriedOrChosen hplaced.2.2⟩

/--
**A record is moved by policies that are held in scopes of the kinds which
it carries from above, and of chosen kinds: one where it lies, and one
where it will lie** (statement 68). An update that changes an ownership
field, and that is allowed, is allowed by policies of actors which the
user's reach holds in such scopes (`Kinds.CarriedOrChosen`): one for the
stored entity, and one for the entity as it will be stored.
-/
theorem AllowsSave.heldIn_carriedOrChosen_of_moves
    (hmoves : kinds.Moves stored
      (dir.toStore kinds who.user context entityKind (.update stored sent)))
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.update stored sent)) :
    (∃ actor scope, HeldIn dir who.user actor scope ∧
      kinds.CarriedOrChosen (dir.completed context) entityKind stored scope ∧
      (owned actor).AllowsEntity message acting stored) ∧
    ∃ actor scope, HeldIn dir who.user actor scope ∧
      kinds.CarriedOrChosen (dir.completed context) entityKind
        (dir.toStore kinds who.user context entityKind (.update stored sent)) scope ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind (.update stored sent)) := by
  have hplaced := h.2.2.1
  simp only [AllowsOperationPlaced, operation,
    EntityKind.placedFor_update_of_moves hmoves] at hplaced
  exact ⟨AllowsEntityBounded.heldIn_carriedOrChosen hplaced.2.1,
    AllowsEntityBounded.heldIn_carriedOrChosen hplaced.2.2⟩

/--
**A record is removed by a policy that is held in a scope of the kinds
which it carries from above, and of chosen kinds** (statement 62). A remove
that is allowed, with a record's writes set from above, is allowed by the
policy of an actor which the user's reach holds in such a scope
(`Kinds.CarriedOrChosen`).
-/
theorem AllowsOperationPlaced.heldIn_carriedOrChosen_of_remove
    (h : dir.AllowsOperationPlaced kinds owned limits who context entityKind message acting
      (.remove stored)) :
    ∃ actor scope, HeldIn dir who.user actor scope ∧
      kinds.CarriedOrChosen (dir.completed context) entityKind stored scope ∧
      (owned actor).AllowsEntity message acting stored :=
  AllowsEntityBounded.heldIn_carriedOrChosen h.2

/-! ### An entity that carries nothing -/

/--
**Only a policy that is held in a scope of chosen kinds allows an entity
that carries nothing.** A request on such an entity that the rule allows
is allowed by the policy of an actor which the user's reach holds in a
scope each of whose pairs is of a chosen kind, and is given by the
completed context.
-/
theorem AllowsEntityIn.heldIn_chosen_of_carries_nothing
    (hnothing : ∀ name, kinds.carriedId entityKind entity name = none)
    (h : dir.AllowsEntityIn kinds owned user context entityKind message acting entity) :
    ∃ actor scope, HeldIn dir user actor scope ∧
      (∀ pair ∈ scope, (kinds.kind pair.1).map Kind.sort = some .chosen ∧
        pair ∈ dir.completed context) ∧
      (owned actor).AllowsEntity message acting entity := by
  obtain ⟨-, actor, ⟨scope, hheld, hlies⟩, hallows⟩ := h
  exact ⟨actor, scope, hheld, hlies.chosen_of_carries_nothing hnothing, hallows⟩

/--
**Only a policy that is held everywhere allows an entity that carries
nothing**, in a configuration with no chosen kind (statement 41). A request
on such an entity that the rule allows is allowed by the policy of an
actor which the user's reach holds in the empty scope.
-/
theorem AllowsEntityIn.heldIn_nil_of_carries_nothing
    (hnone : ∀ kind ∈ kinds, kind.sort ≠ .chosen)
    (hnothing : ∀ name, kinds.carriedId entityKind entity name = none)
    (h : dir.AllowsEntityIn kinds owned user context entityKind message acting entity) :
    ∃ actor, HeldIn dir user actor [] ∧ (owned actor).AllowsEntity message acting entity := by
  obtain ⟨actor, scope, hheld, hall, hallows⟩ := h.heldIn_chosen_of_carries_nothing hnothing
  cases scope with
  | nil => exact ⟨actor, hheld, hallows⟩
  | cons pair rest =>
    exfalso
    obtain ⟨hsort, -⟩ := hall pair List.mem_cons_self
    cases hkind : kinds.kind pair.1 with
    | none => rw [hkind] at hsort; cases hsort
    | some found =>
      rw [hkind] at hsort
      have hfound : found.sort = .chosen := by simpa using hsort
      unfold Kinds.kind at hkind
      exact hnone found (List.mem_of_find?_eq_some hkind) hfound

/--
**Only a policy that is held everywhere creates a record with no other
ownership field**, in a configuration with no chosen kind. The record of an
organisation is one, and so is the record of a user. A create that is
allowed is allowed, on the entity as it will be stored, by the policy of
an actor which the user's reach holds in the empty scope.
-/
theorem AllowsSave.heldIn_nil_of_create (hnone : ∀ kind ∈ kinds, kind.sort ≠ .chosen)
    (hnil : entityKind.carries = [])
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.create sent)) :
    ∃ actor, HeldIn dir who.user actor [] ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind (.create sent)) :=
  have hin : dir.AllowsEntityIn kinds owned who.user context entityKind.above message acting
      (dir.toStore kinds who.user context entityKind (.create sent)) :=
    AllowsEntityBounded.allowsEntityIn h.2.2.1.2
  hin.heldIn_nil_of_carries_nothing hnone fun _ => Kinds.carriedId_above_of_carries_nil hnil

/--
**Only a policy that is held everywhere names the policy or the bound of a
record with no other ownership field**, in a configuration with no chosen
kind. An update that changes a field which names a policy or a bound, and
that is allowed, is allowed on the entity as it will be stored by the
policy of an actor which the user's reach holds in the empty scope.
-/
theorem AllowsSave.heldIn_nil_of_renames (hnone : ∀ kind ∈ kinds, kind.sort ≠ .chosen)
    (hnil : entityKind.carries = [])
    (hrenames : entityKind.Renames stored
      (dir.toStore kinds who.user context entityKind (.update stored sent)))
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.update stored sent)) :
    ∃ actor, HeldIn dir who.user actor [] ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind (.update stored sent)) := by
  have hplaced := h.2.2.1
  simp only [AllowsOperationPlaced, operation,
    EntityKind.placedFor_update_of_renames hrenames] at hplaced
  exact (AllowsEntityBounded.allowsEntityIn hplaced.2.2).heldIn_nil_of_carries_nothing hnone
    fun _ => Kinds.carriedId_above_of_carries_nil hnil

/--
**Only a policy that is held everywhere gives an ownership field to a
record that carries none**, in a configuration with no chosen kind. Take a
kind of entity that the configuration has carry no kind by an ownership
field. An update that changes an ownership field, and that is allowed, is
allowed on the entity as it will be stored by the policy of an actor which
the user's reach holds in the empty scope.
-/
theorem AllowsSave.heldIn_nil_of_moves (hnone : ∀ kind ∈ kinds, kind.sort ≠ .chosen)
    (hnil : entityKind.carries = [])
    (hmoves : kinds.Moves stored
      (dir.toStore kinds who.user context entityKind (.update stored sent)))
    (h : dir.AllowsSave kinds owned limits policies who context entityKind message acting
      (.update stored sent)) :
    ∃ actor, HeldIn dir who.user actor [] ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind (.update stored sent)) := by
  have hplaced := h.2.2.1
  simp only [AllowsOperationPlaced, operation,
    EntityKind.placedFor_update_of_moves hmoves] at hplaced
  exact (AllowsEntityBounded.allowsEntityIn hplaced.2.2).heldIn_nil_of_carries_nothing hnone
    fun _ => Kinds.carriedId_above_of_carries_nil hnil

/--
**Only a policy that is held everywhere removes a record with no other
ownership field**, in a configuration with no chosen kind. A remove that is
allowed, with a record's writes set from above, is allowed by the policy of
an actor which the user's reach holds in the empty scope.
-/
theorem AllowsOperationPlaced.heldIn_nil_of_remove
    (hnone : ∀ kind ∈ kinds, kind.sort ≠ .chosen) (hnil : entityKind.carries = [])
    (h : dir.AllowsOperationPlaced kinds owned limits who context entityKind message acting
      (.remove stored)) :
    ∃ actor, HeldIn dir who.user actor [] ∧ (owned actor).AllowsEntity message acting stored :=
  (AllowsEntityBounded.allowsEntityIn h.2).heldIn_nil_of_carries_nothing hnone
    fun _ => Kinds.carriedId_above_of_carries_nil hnil

/-! ## Memberships -/

/--
**An entity carries the ownership fields of an actor** (statements 41 and
67). The actor has a record. The entity carries each pair of the record's
scope whose kind is not chosen, and it carries nothing else. A membership is
such an entity, for the actor that gains the member.
-/
def CarriesScopeOf (dir : Directory) (kinds : Kinds) (entityKind : EntityKind) (entity : Query)
    (joined : Actor) : Prop :=
  match dir.scope joined with
  | none => False
  | some scope =>
    (∀ pair ∈ scope, (kinds.kind pair.1).map Kind.sort ≠ some .chosen →
      kinds.carriedId entityKind.above entity pair.1 = some pair.2) ∧
    ∀ pair ∈ kinds.carried entityKind.above entity, pair ∈ scope

/-- Whether an entity carries the ownership fields of an actor can be
computed. -/
instance decidableCarriesScopeOf (dir : Directory) (kinds : Kinds) (entityKind : EntityKind)
    (entity : Query) (joined : Actor) :
    Decidable (dir.CarriesScopeOf kinds entityKind entity joined) := by
  unfold CarriesScopeOf
  split <;> infer_instance

/-- An entity carries the ownership fields of an actor exactly where the
actor has a record, the entity carries each pair of the record's scope
whose kind is not chosen, and each pair that the entity carries is one of
that scope. -/
theorem carriesScopeOf_iff {joined : Actor} :
    dir.CarriesScopeOf kinds entityKind entity joined ↔
      ∃ scope, dir.scope joined = some scope ∧
        (∀ pair ∈ scope, (kinds.kind pair.1).map Kind.sort ≠ some .chosen →
          kinds.carriedId entityKind.above entity pair.1 = some pair.2) ∧
        ∀ pair ∈ kinds.carried entityKind.above entity, pair ∈ scope := by
  unfold CarriesScopeOf
  cases hscope : dir.scope joined with
  | none => simp
  | some scope => simp

/--
**The write of a membership is checked where the joined actor lies**
(statement 41). An entity that carries the ownership fields of an actor
lies in a scope exactly where each pair of the scope is of a carried kind
and is a pair of the actor's scope, or is of a chosen kind and is given by
the completed context.
-/
theorem CarriesScopeOf.liesIn_iff {joined : Actor} {completed held : Scope}
    (h : dir.CarriesScopeOf kinds entityKind entity joined)
    (hscope : dir.scope joined = some scope) :
    kinds.LiesIn completed entityKind.above entity held ↔
      ∀ pair ∈ held,
        ((∃ field, (kinds.kind pair.1).map Kind.sort = some (.carried field)) ∧ pair ∈ scope) ∨
          ((kinds.kind pair.1).map Kind.sort = some .chosen ∧ pair ∈ completed) := by
  obtain ⟨found, hfound, hcarries, honly⟩ := carriesScopeOf_iff.mp h
  rw [hscope] at hfound
  cases hfound
  constructor
  · intro hlies pair hpair
    rcases Kinds.gives_iff.mp (hlies pair hpair) with ⟨field, hsort, hid⟩ | hchosen
    · exact .inl ⟨⟨field, hsort⟩, honly pair (Kinds.mem_carried.mpr hid)⟩
    · exact .inr hchosen
  · intro hall pair hpair
    apply Kinds.gives_iff.mpr
    rcases hall pair hpair with ⟨⟨field, hsort⟩, hmem⟩ | hchosen
    · refine .inl ⟨field, hsort, hcarries pair hmem ?_⟩
      rw [hsort]
      intro hsame
      cases hsame
    · exact .inr hchosen

/-- **The membership of an actor with the empty scope carries nothing**
(statement 41). -/
theorem CarriesScopeOf.carries_nothing {joined : Actor}
    (h : dir.CarriesScopeOf kinds entityKind entity joined) (hnil : dir.scope joined = some []) :
    ∀ name, kinds.carriedId entityKind.above entity name = none := by
  obtain ⟨found, hfound, -, honly⟩ := carriesScopeOf_iff.mp h
  rw [hnil] at hfound
  cases hfound
  intro name
  cases hid : kinds.carriedId entityKind.above entity name with
  | none => rfl
  | some id => exact absurd (honly (name, id) (Kinds.mem_carried.mpr hid)) List.not_mem_nil

/--
**The save of a membership** (statements 41 and 67). The membership as it
will be stored carries the ownership fields of the actor that gains the
member, and the save is allowed as the save of any entity is. How a
membership names that actor is not stated, so the actor is given here.
-/
def AllowsMembershipSave (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (policies : Value → Option Scope) (who : Identification)
    (context : Scope) (entityKind : EntityKind) (message acting : Query) (save : Save)
    (joined : Actor) : Prop :=
  dir.CarriesScopeOf kinds entityKind (dir.toStore kinds who.user context entityKind save)
      joined ∧
    dir.AllowsSave kinds owned limits policies who context entityKind message acting save

/-- Whether the save of a membership is allowed can be computed. -/
instance decidableAllowsMembershipSave (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (policies : Value → Option Scope)
    (who : Identification) (context : Scope) (entityKind : EntityKind) (message acting : Query)
    (save : Save) (joined : Actor) :
    Decidable (dir.AllowsMembershipSave kinds owned limits policies who context entityKind
      message acting save joined) := by
  unfold AllowsMembershipSave
  infer_instance

/-- **No membership is saved in an actor whose id is the text `*`**
(statement 56), in a directory with no actor of that id: the actor that
would gain the member has no record. -/
theorem StarFree.not_allowsMembershipSave_of_joined_star {joined : Actor}
    (hfree : dir.StarFree) (hid : joined.id = star) :
    ¬ dir.AllowsMembershipSave kinds owned limits policies who context entityKind message
      acting save joined := by
  rintro ⟨hcarries, -⟩
  obtain ⟨scope, hscope, -⟩ := carriesScopeOf_iff.mp hcarries
  rw [hfree.scope_eq_none hid] at hscope
  cases hscope

/--
**A membership is saved by a policy that is held where the joined actor
lies** (statement 41). Take a kind of entity that is the record of no
actor. The save of a membership that is allowed is allowed, on the
membership as it will be stored, by the policy of an actor which the
user's reach holds in a scope each of whose pairs is of a carried kind and
is a pair of the joined actor's scope, or is of a chosen kind and is given
by the completed context.
-/
theorem AllowsMembershipSave.heldIn {joined : Actor} (hnone : entityKind.recordOf = none)
    (hscope : dir.scope joined = some scope)
    (h : dir.AllowsMembershipSave kinds owned limits policies who context entityKind message
      acting save joined) :
    ∃ actor held, HeldIn dir who.user actor held ∧
      (∀ pair ∈ held,
        ((∃ field, (kinds.kind pair.1).map Kind.sort = some (.carried field)) ∧ pair ∈ scope) ∨
          ((kinds.kind pair.1).map Kind.sort = some .chosen ∧
            pair ∈ dir.completed context)) ∧
      (owned actor).AllowsEntity message acting
        (dir.toStore kinds who.user context entityKind save) := by
  obtain ⟨hcarries, -, -, hplaced, -⟩ := h
  have hentity : dir.AllowsEntityBounded kinds owned limits who context entityKind message
      acting (dir.toStore kinds who.user context entityKind save) := by
    unfold AllowsOperationPlaced at hplaced
    rw [EntityKind.placedFor_of_not_record hnone] at hplaced
    cases save with
    | create sent => exact hplaced.2
    | update stored sent => exact hplaced.2.2
  obtain ⟨-, actor, ⟨held, hheld, hlies⟩, hallows⟩ := hentity.allowsEntityIn
  have habove : kinds.LiesIn (dir.completed context) entityKind.above
      (dir.toStore kinds who.user context entityKind save) held := by
    rw [EntityKind.above_eq_self hnone]
    exact hlies
  exact ⟨actor, held, hheld, (hcarries.liesIn_iff hscope).mp habove, hallows⟩

/-! ## A policy that a record names -/

/--
**A stored policy lies no lower than a record that names it** (statements
42 and 48). Take a record with a field that names a stored policy which
lies above the record, and the stored policy itself: an entity that
carries only pairs which the store says the policy carries. An actor whose
policy is in force for the stored policy is in force for the record,
placed by its other ownership fields alone.
-/
theorem InForce.of_namesAbove {policyKind : EntityKind} {policy record : Query} {id : Value}
    {pairs : Scope} {field : String}
    (hnames : kinds.NamesAbove entityKind policies record field)
    (hid : record (markField field) = some id) (hpairs : policies id = some pairs)
    (hcarries : ∀ pair, kinds.carriedId policyKind policy pair.1 = some pair.2 → pair ∈ pairs)
    (h : dir.InForce kinds user context policyKind policy actor) :
    dir.InForce kinds user context entityKind.above record actor := by
  obtain ⟨scope, hheld, hlies⟩ := h
  have hall : ∀ pair ∈ pairs,
      kinds.carriedId entityKind.above record pair.1 = some pair.2 := by
    simpa only [Kinds.NamesAbove, hid, hpairs] using hnames
  refine ⟨scope, hheld, fun pair hpair => ?_⟩
  rcases Kinds.gives_iff.mp (hlies pair hpair) with ⟨found, hsort, hcarried⟩ | hchosen
  · exact Kinds.gives_iff.mpr (.inl ⟨found, hsort, hall pair (hcarries pair hcarried)⟩)
  · exact Kinds.gives_iff.mpr (.inr hchosen)

end Directory

end SenecaAccess
