import SenecaAccess.Saves

/-!
# What a request in a context reads of an entity

The entity check reads an entity at the keys that the policy names, and at
whether each record that an exclusion names was passed
(`SenecaAccess/Depends.lean`). A request in a context reads two things
more.

It reads the ownership fields of the entity (`Kinds.ownership`): for each
carried kind that the kind of entity is configured to carry, the field of
that kind, and `id` in place of that field for the kind which an entity is
the record of. "Within", "lies in" and the places that an entity names are
read from those fields and from nothing else of the entity
(`Kinds.within_congr`, `Kinds.liesIn_congr`, `Kinds.places_congr`).

And it asks the policy of each actor that is in force, and each bound that
applies. So two entities get the same answer in a context where they agree
on the ownership fields, and on what the policy of each actor that is in
force for them reads (`Directory.allowsEntityIn_congr_entity`). With the
guard list and the bounds they must agree on what each bound that applies
reads as well (`Directory.allowsEntityBounded_congr_entity`).

An entity that is cut down to those keys gets the same answer
(`Directory.allowsEntityIn_onlyKeys_inForce`,
`Directory.allowsEntityBounded_onlyKeys_inForce`). Which actors are in
force differs from one entity to the next, and so does which bounds apply.
The actors of the user's reach are all that can be in force. So in a
context, the ownership fields and the keys that the policy of each actor of
the reach reads serve every entity (`Directory.allowsEntityIn_onlyKeys`),
every operation (`Directory.allowsOperationIn_onlyKeys`) and every list: a
list of entities that are cut down so is the list, cut down
(`Directory.visibleIn_onlyKeys`). With the guard list and the bounds, the
list of keys must hold what each bound reads that applies to an entity
which is checked as well (`Directory.allowsEntityBounded_onlyKeys`,
`Directory.allowsOperationBounded_onlyKeys`,
`Directory.visibleBounded_onlyKeys`). Nothing here gives those bounds
before the entity is read. The system's own request is checked against the
policy that the configuration gives the system, and reads what that policy
reads (`Directory.allowsOperationFrom_onlyKeys`).

The check of a save reads more (`Directory.AllowsSave`). Of the stored
entity of an update it reads the `id` as well. Of the record of an actor it
reads each field that names a policy or a bound and each ownership field of
the configuration, which say how the update is placed. And the bounds are
those that apply to the stored entity as the update places it
(`Directory.allowsSave_update_onlyKeys`). The update of a membership reads
the same (`Directory.allowsMembershipSave_update_onlyKeys`). Nothing is
said of an entity that is sent to be saved: it is stored whole.

The remove of the record of an actor is placed from above
(`EntityKind.placedFor`). So its check reads the ownership fields of the
kind as it is so placed, and the bounds are those that apply to the record
so placed (`Directory.allowsOperationPlaced_remove_onlyKeys`). Where the
kind carries its own kind by no field, those ownership fields are among
the ownership fields of the kind (`Kinds.ownership_above_subset`).
-/

namespace SenecaAccess

open Patrun

namespace Kinds

variable {kinds : Kinds} {entityKind : EntityKind} {entity other : Query}
variable {completed context scope : Scope} {pair : String × Value}

/--
**The ownership fields of a kind of entity**, as keys: the field by which
the kind of entity carries each kind (`Kinds.fieldOf`). That is the field
of each carried kind which the kind of entity is configured to carry, and
`id` in place of that field for the kind which an entity is the record of.
-/
def ownership (kinds : Kinds) (entityKind : EntityKind) : List Key :=
  kinds.filterMap fun kind => (kinds.fieldOf entityKind kind.name).map markField

/-- The field by which a kind of entity carries a kind is an ownership
field. -/
theorem mem_ownership {name field : String}
    (hfield : kinds.fieldOf entityKind name = some field) :
    markField field ∈ kinds.ownership entityKind := by
  obtain ⟨kind, hmem, rfl⟩ :=
    mem_names_of_fieldOf_isSome (kinds := kinds) (entityKind := entityKind) (name := name)
      (by rw [hfield]; rfl)
  exact List.mem_filterMap.mpr ⟨kind, hmem, by rw [hfield]; rfl⟩

/-- An ownership field of a kind of entity is `id`, or an ownership field of
the configuration. -/
theorem ownership_id_or_field {key : Key} (hkey : key ∈ kinds.ownership entityKind) :
    key = markField "id" ∨ ∃ field ∈ kinds.ownershipFields, key = markField field := by
  obtain ⟨kind, _, hsome⟩ := List.mem_filterMap.mp hkey
  obtain ⟨field, hfield, rfl⟩ := Option.map_eq_some_iff.mp hsome
  unfold fieldOf at hfield
  split at hfield
  · rename_i carried hsort
    obtain ⟨found, hfound, hcarried⟩ := Option.map_eq_some_iff.mp hsort
    split at hfield
    · left
      rw [← Option.some.inj hfield]
    · split at hfield
      · right
        refine ⟨carried, mem_ownershipFields.mpr
          ⟨found, List.mem_of_find?_eq_some hfound, hcarried⟩, ?_⟩
        rw [Option.some.inj hfield]
      · cases hfield
  · cases hfield

/-- Placed as itself or from above, a kind of entity carries a kind by the
same field, where the kind is not the one which the entity is the record
of. -/
theorem fieldOf_above_of_ne {name : String} (hne : entityKind.recordOf ≠ some name) :
    kinds.fieldOf entityKind.above name = kinds.fieldOf entityKind name := by
  rw [fieldOf_above]
  unfold fieldOf
  cases (kinds.kind name).map Kind.sort with
  | none => rfl
  | some sort => cases sort <;> simp [hne]

/-- **The ownership fields of a kind of record that is placed from above
are among those of the kind**, where the kind of record does not carry by a
field the kind which it is the record of. -/
theorem ownership_above_subset
    (hnot : ∀ name, entityKind.recordOf = some name → name ∉ entityKind.carries) :
    ∀ key ∈ kinds.ownership entityKind.above, key ∈ kinds.ownership entityKind := by
  intro key hkey
  obtain ⟨kind, hmem, hsome⟩ := List.mem_filterMap.mp hkey
  obtain ⟨field, hfield, rfl⟩ := Option.map_eq_some_iff.mp hsome
  have hne : entityKind.recordOf ≠ some kind.name := by
    intro hrecord
    rw [fieldOf_above_of_not_mem (hnot _ hrecord)] at hfield
    cases hfield
  rw [fieldOf_above_of_ne hne] at hfield
  exact List.mem_filterMap.mpr ⟨kind, hmem, by rw [hfield]; rfl⟩

/-- Two entities that agree on the ownership fields carry each kind
alike. -/
theorem carriedId_congr (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = other key) :
    kinds.carriedId entityKind entity = kinds.carriedId entityKind other := by
  funext name
  unfold carriedId
  cases hfield : kinds.fieldOf entityKind name with
  | none => rfl
  | some field => exact hsame _ (mem_ownership hfield)

/-- **"Within" reads the ownership fields alone.** -/
theorem within_congr (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = other key) :
    kinds.Within context entityKind entity ↔ kinds.Within context entityKind other := by
  unfold Within
  rw [carriedId_congr hsame]

/-- What gives a pair of a scope reads the ownership fields alone. -/
theorem gives_congr (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = other key) :
    kinds.Gives completed entityKind entity pair ↔ kinds.Gives completed entityKind other pair := by
  unfold Gives
  rw [carriedId_congr hsame]

/-- **"Lies in" reads the ownership fields alone.** -/
theorem liesIn_congr (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = other key) :
    kinds.LiesIn completed entityKind entity scope ↔
      kinds.LiesIn completed entityKind other scope := by
  unfold LiesIn
  exact forall_congr' fun _ => imp_congr_right fun _ => gives_congr hsame

/-- **The places that an entity names are read from the ownership fields
alone.** -/
theorem places_congr (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = other key) :
    kinds.places entityKind entity = kinds.places entityKind other := by
  unfold places
  rw [carriedId_congr hsame]

end Kinds

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy} {user actor : Actor}
variable {context : Scope} {entityKind : EntityKind} {message acting entity other : Query}
variable {limits : Limits} {who : Identification} {places : List Actor}
variable {keys : List Key} {entities : List Query} {operation : EntityOperation}

/-- **Which actors are in force is read from the ownership fields
alone.** -/
theorem inForce_congr (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = other key) :
    dir.InForce kinds user context entityKind entity actor ↔
      dir.InForce kinds user context entityKind other actor := by
  unfold InForce
  exact exists_congr fun _ => and_congr_right fun _ => Kinds.liesIn_congr hsame

/--
**What a request in a context reads of an entity.** Two entities get the
same answer where they agree on the ownership fields, and on what the policy
of each actor that is in force for the first reads: each field of a stored
record and each derived value that it names, and whether each record that
one of its exclusions names was passed.
-/
theorem allowsEntityIn_congr_entity
    (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = other key)
    (hfields : ∀ actor, dir.InForce kinds user context entityKind entity actor →
      ∀ key ∈ (owned actor).keys, sourceOf key = .stored ∨ sourceOf key = .derived →
        entity key = other key)
    (hpassed : ∀ actor, dir.InForce kinds user context entityKind entity actor →
      ∀ record ∈ (owned actor).excludedRecords,
        (entity (markRecord record)).isNone = (other (markRecord record)).isNone) :
    dir.AllowsEntityIn kinds owned user context entityKind message acting entity ↔
      dir.AllowsEntityIn kinds owned user context entityKind message acting other := by
  unfold AllowsEntityIn
  refine and_congr (Kinds.within_congr hsame) (exists_congr fun actor => ?_)
  constructor
  · rintro ⟨hforce, hallows⟩
    exact ⟨(inForce_congr hsame).mp hforce,
      (Policy.allowsEntity_congr_entity (hfields actor hforce) (hpassed actor hforce)).mp
        hallows⟩
  · rintro ⟨hforce, hallows⟩
    have hfirst := (inForce_congr hsame).mpr hforce
    exact ⟨hfirst,
      (Policy.allowsEntity_congr_entity (hfields actor hfirst) (hpassed actor hfirst)).mpr
        hallows⟩

/--
**A request in a context reads nothing else of an entity.** An entity that
is cut down to a list of keys gets the answer that the entity gets, where
the list holds the ownership fields and each key that the policy of an actor
which is in force for the entity reads.
-/
theorem allowsEntityIn_onlyKeys_inForce
    (hownership : ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hreads : ∀ actor, dir.InForce kinds user context entityKind entity actor →
      ∀ key ∈ (owned actor).reads, key ∈ keys) :
    dir.AllowsEntityIn kinds owned user context entityKind message acting
        (onlyKeys keys entity) ↔
      dir.AllowsEntityIn kinds owned user context entityKind message acting entity :=
  Iff.symm <| allowsEntityIn_congr_entity
    (fun _ hkey => (onlyKeys_of_mem (hownership _ hkey)).symm)
    (fun actor hforce _ hkey hsource =>
      (onlyKeys_of_mem (hreads actor hforce _ (Policy.mem_reads_of_mem_keys hkey hsource))).symm)
    fun actor hforce _ hrecord => by
      rw [onlyKeys_of_mem (hreads actor hforce _ (Policy.markRecord_mem_reads hrecord))]

/--
**The keys of the reach serve every entity in a context.** An entity that
is cut down to a list of keys gets the answer that the entity gets, where
the list holds the ownership fields and each key that the policy of an actor
of the user's reach reads.
-/
theorem allowsEntityIn_onlyKeys
    (hownership : ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hreads : ∀ actor scope, HeldIn dir user actor scope →
      ∀ key ∈ (owned actor).reads, key ∈ keys) :
    dir.AllowsEntityIn kinds owned user context entityKind message acting
        (onlyKeys keys entity) ↔
      dir.AllowsEntityIn kinds owned user context entityKind message acting entity :=
  allowsEntityIn_onlyKeys_inForce hownership fun actor hforce =>
    let ⟨scope, hheld, _⟩ := hforce
    hreads actor scope hheld

/-- **An operation in a context, on entities that are cut down**, gets the
answer that the operation gets, where the list of keys holds the ownership
fields and each key that the policy of an actor of the user's reach
reads. -/
theorem allowsOperationIn_onlyKeys
    (hownership : ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hreads : ∀ actor scope, HeldIn dir user actor scope →
      ∀ key ∈ (owned actor).reads, key ∈ keys) :
    dir.AllowsOperationIn kinds owned user context entityKind message acting
        (operation.onlyKeys keys) ↔
      dir.AllowsOperationIn kinds owned user context entityKind message acting operation := by
  cases operation with
  | load stored => exact allowsEntityIn_onlyKeys hownership hreads
  | remove stored => exact allowsEntityIn_onlyKeys hownership hreads
  | create created => exact allowsEntityIn_onlyKeys hownership hreads
  | update stored updated =>
    exact and_congr (allowsEntityIn_onlyKeys hownership hreads)
      (allowsEntityIn_onlyKeys hownership hreads)

/-- **A list in a context, of entities that are cut down, is the list, cut
down**, where the list of keys holds the ownership fields and each key that
the policy of an actor of the user's reach reads. -/
theorem visibleIn_onlyKeys
    (hownership : ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hreads : ∀ actor scope, HeldIn dir user actor scope →
      ∀ key ∈ (owned actor).reads, key ∈ keys) :
    dir.visibleIn kinds owned user context entityKind message acting
        (entities.map (onlyKeys keys)) =
      (dir.visibleIn kinds owned user context entityKind message acting entities).map
        (onlyKeys keys) := by
  unfold visibleIn
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro entity _
  exact decide_eq_decide.mpr (allowsEntityIn_onlyKeys hownership hreads)

/-! ## With the guard list and the bounds -/

/-- The policy that an actor is asked for with the guard list names no key
that the actor's own policy does not. -/
theorem mem_keys_of_mem_keys_guarded {guard : Permission} {key : Key}
    (hkey : key ∈ (dir.guarded guard owned user message actor).keys) :
    key ∈ (owned actor).keys := by
  unfold guarded at hkey
  split at hkey
  · exact absurd hkey (by simp [Policy.nothing, Policy.keys, Policy.patterns])
  · exact hkey

/-- The policy that an actor is asked for with the guard list excludes by no
record that the actor's own policy does not. -/
theorem mem_excludedRecords_of_guarded {guard : Permission} {record : String}
    (hrecord : record ∈ (dir.guarded guard owned user message actor).excludedRecords) :
    record ∈ (owned actor).excludedRecords := by
  unfold guarded at hrecord
  split at hrecord
  · exact absurd hrecord (by simp [Policy.nothing, Policy.excludedRecords, Policy.exclusions])
  · exact hrecord

/-- The bounds that apply are the same for two readings of which scopes a
request lies in, where the two agree on every scope. -/
theorem boundsFor_congr {lies otherLies : Scope → Prop} [DecidablePred lies]
    [DecidablePred otherLies] (hsame : ∀ scope, lies scope ↔ otherLies scope) :
    dir.boundsFor limits who lies places = dir.boundsFor limits who otherLies places := by
  have hplace : dir.placeBound limits.bound lies = dir.placeBound limits.bound otherLies := by
    funext place
    unfold placeBound
    cases dir.scope place with
    | none => rfl
    | some scope =>
      by_cases hlies : lies scope
      · have hother : otherLies scope := (hsame scope).mp hlies
        simp [hlies, hother]
      · have hother : ¬ otherLies scope := fun h => hlies ((hsame scope).mpr h)
        simp [hlies, hother]
  have hcredential : ∀ parts : List (Scope × Policy),
      credentialBound lies parts = credentialBound otherLies parts := by
    intro parts
    unfold credentialBound
    have hfilter : (parts.filter fun part => decide (lies part.1)) =
        parts.filter fun part => decide (otherLies part.1) :=
      List.filter_congr fun part _ => decide_eq_decide.mpr (hsame part.1)
    rw [hfilter]
  unfold boundsFor
  rw [hplace]
  cases who.credential with
  | none => rfl
  | some parts =>
    show _ ++ (_ ++ (_ ++ [credentialBound lies parts])) =
      _ ++ (_ ++ (_ ++ [credentialBound otherLies parts]))
    rw [hcredential parts]

/-- **Which bounds apply to an entity is read from the ownership fields
alone.** -/
theorem entityBounds_congr (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = other key) :
    dir.entityBounds kinds limits who context entityKind entity =
      dir.entityBounds kinds limits who context entityKind other := by
  unfold entityBounds
  rw [Kinds.places_congr hsame]
  exact boundsFor_congr fun _ => Kinds.liesIn_congr hsame

/--
**What a request reads of an entity, with the guard list and the bounds.**
Two entities get the same answer where they agree on the ownership fields,
on what the policy of each actor that is in force for the first reads, and
on what each bound that applies to the first reads.
-/
theorem allowsEntityBounded_congr_entity
    (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = other key)
    (hfields : ∀ actor, dir.InForce kinds who.user context entityKind entity actor →
      ∀ key ∈ (owned actor).keys, sourceOf key = .stored ∨ sourceOf key = .derived →
        entity key = other key)
    (hpassed : ∀ actor, dir.InForce kinds who.user context entityKind entity actor →
      ∀ record ∈ (owned actor).excludedRecords,
        (entity (markRecord record)).isNone = (other (markRecord record)).isNone)
    (hboundFields : ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
      ∀ key ∈ bound.keys, sourceOf key = .stored ∨ sourceOf key = .derived →
        entity key = other key)
    (hboundPassed : ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
      ∀ record ∈ bound.excludedRecords,
        (entity (markRecord record)).isNone = (other (markRecord record)).isNone) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting entity ↔
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting other := by
  unfold AllowsEntityBounded
  rw [← entityBounds_congr hsame]
  exact and_congr
    (allowsEntityIn_congr_entity hsame
      (fun actor hforce key hkey =>
        hfields actor hforce key (mem_keys_of_mem_keys_guarded hkey))
      (fun actor hforce record hrecord =>
        hpassed actor hforce record (mem_excludedRecords_of_guarded hrecord)))
    (forall_congr' fun bound => imp_congr_right fun hbound =>
      Policy.allowsEntity_congr_entity (hboundFields bound hbound) (hboundPassed bound hbound))

/--
**A request reads nothing else of an entity, with the guard list and the
bounds.** An entity that is cut down to a list of keys gets the answer that
the entity gets, where the list holds the ownership fields, each key that
the policy of an actor which is in force for the entity reads, and each key
that a bound which applies to the entity reads.
-/
theorem allowsEntityBounded_onlyKeys_inForce
    (hownership : ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hreads : ∀ actor, dir.InForce kinds who.user context entityKind entity actor →
      ∀ key ∈ (owned actor).reads, key ∈ keys)
    (hbounds : ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
      ∀ key ∈ bound.reads, key ∈ keys) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
        (onlyKeys keys entity) ↔
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting entity :=
  Iff.symm <| allowsEntityBounded_congr_entity
    (fun _ hkey => (onlyKeys_of_mem (hownership _ hkey)).symm)
    (fun actor hforce _ hkey hsource =>
      (onlyKeys_of_mem (hreads actor hforce _ (Policy.mem_reads_of_mem_keys hkey hsource))).symm)
    (fun actor hforce _ hrecord => by
      rw [onlyKeys_of_mem (hreads actor hforce _ (Policy.markRecord_mem_reads hrecord))])
    (fun bound hbound _ hkey hsource =>
      (onlyKeys_of_mem (hbounds bound hbound _ (Policy.mem_reads_of_mem_keys hkey hsource))).symm)
    fun bound hbound _ hrecord => by
      rw [onlyKeys_of_mem (hbounds bound hbound _ (Policy.markRecord_mem_reads hrecord))]

/--
**The keys of the reach and of the bounds that apply, with the guard list
and the bounds.** An entity that is cut down to a list of keys gets the
answer that the entity gets, where the list holds the ownership fields, each
key that the policy of an actor of the user's reach reads, and each key that
a bound which applies to the entity reads.
-/
theorem allowsEntityBounded_onlyKeys
    (hownership : ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hreads : ∀ actor scope, HeldIn dir who.user actor scope →
      ∀ key ∈ (owned actor).reads, key ∈ keys)
    (hbounds : ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
      ∀ key ∈ bound.reads, key ∈ keys) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
        (onlyKeys keys entity) ↔
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting entity :=
  allowsEntityBounded_onlyKeys_inForce hownership
    (fun actor hforce =>
      let ⟨scope, hheld, _⟩ := hforce
      hreads actor scope hheld)
    hbounds

/-- **An operation with the guard list and the bounds, on entities that are
cut down**, gets the answer that the operation gets, where the list of keys
holds the ownership fields, each key that the policy of an actor of the
user's reach reads, and each key that a bound which applies to an entity of
the operation reads. -/
theorem allowsOperationBounded_onlyKeys
    (hownership : ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hreads : ∀ actor scope, HeldIn dir who.user actor scope →
      ∀ key ∈ (owned actor).reads, key ∈ keys)
    (hbounds : ∀ entity ∈ operation.entities,
      ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
        ∀ key ∈ bound.reads, key ∈ keys) :
    dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
        (operation.onlyKeys keys) ↔
      dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
        operation := by
  cases operation with
  | load stored =>
    exact allowsEntityBounded_onlyKeys hownership hreads
      (hbounds stored (List.mem_singleton.mpr rfl))
  | remove stored =>
    exact and_congr_right fun _ => allowsEntityBounded_onlyKeys hownership hreads
      (hbounds stored (List.mem_singleton.mpr rfl))
  | create created =>
    exact and_congr_right fun _ => allowsEntityBounded_onlyKeys hownership hreads
      (hbounds created (List.mem_singleton.mpr rfl))
  | update stored updated =>
    exact and_congr_right fun _ => and_congr
      (allowsEntityBounded_onlyKeys hownership hreads
        (hbounds stored (List.mem_cons_self ..)))
      (allowsEntityBounded_onlyKeys hownership hreads
        (hbounds updated (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))

/-- **An operation from wherever it comes, on entities that are cut down**,
gets the answer that the operation gets. For a request that carries an
identification, the list of keys holds what
`Directory.allowsOperationBounded_onlyKeys` names. For the system's own
request, it holds each key that the policy which the configuration gives
the system reads. Nothing is asked for a request with no identification
that arrived from outside. -/
theorem allowsOperationFrom_onlyKeys (origin : Origin)
    (hownership : ∀ who, origin = .identified who →
      ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hreads : ∀ who, origin = .identified who →
      ∀ actor scope, HeldIn dir who.user actor scope →
        ∀ key ∈ (owned actor).reads, key ∈ keys)
    (hbounds : ∀ who, origin = .identified who → ∀ entity ∈ operation.entities,
      ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
        ∀ key ∈ bound.reads, key ∈ keys)
    (hsystem : origin = .system → ∀ key ∈ limits.system.reads, key ∈ keys) :
    dir.AllowsOperationFrom kinds owned limits context entityKind message acting
        (operation.onlyKeys keys) origin ↔
      dir.AllowsOperationFrom kinds owned limits context entityKind message acting
        operation origin := by
  cases origin with
  | identified who =>
    exact allowsOperationBounded_onlyKeys (hownership who rfl) (hreads who rfl) (hbounds who rfl)
  | system => exact Policy.allowsOperation_onlyKeys (hsystem rfl)
  | outside => exact Iff.rfl

/-- **A list with the guard list and the bounds, of entities that are cut
down, is the list, cut down**, where the list of keys holds the ownership
fields, each key that the policy of an actor of the user's reach reads, and
each key that a bound which applies to an entity of the list reads. -/
theorem visibleBounded_onlyKeys
    (hownership : ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hreads : ∀ actor scope, HeldIn dir who.user actor scope →
      ∀ key ∈ (owned actor).reads, key ∈ keys)
    (hbounds : ∀ entity ∈ entities,
      ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
        ∀ key ∈ bound.reads, key ∈ keys) :
    dir.visibleBounded kinds owned limits who context entityKind message acting
        (entities.map (onlyKeys keys)) =
      (dir.visibleBounded kinds owned limits who context entityKind message acting
        entities).map (onlyKeys keys) := by
  unfold visibleBounded
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro entity hentity
  exact decide_eq_decide.mpr
    (allowsEntityBounded_onlyKeys hownership hreads (hbounds entity hentity))

/-! ## The stored entity of an update -/

variable {policies : Value → Option Scope} {stored sent updated : Query}

/-- An update changes a field that names a policy or a bound of the stored
entity cut down to a list of keys exactly where it changes one of the
stored entity, where the list holds each of those fields. -/
theorem _root_.SenecaAccess.EntityKind.renames_onlyKeys
    (hnames : ∀ field ∈ entityKind.names, markField field ∈ keys) :
    entityKind.Renames (onlyKeys keys stored) updated ↔ entityKind.Renames stored updated := by
  unfold EntityKind.Renames
  constructor
  · rintro ⟨field, hfield, hne⟩
    exact ⟨field, hfield, by rwa [onlyKeys_of_mem (hnames field hfield)] at hne⟩
  · rintro ⟨field, hfield, hne⟩
    exact ⟨field, hfield, by rwa [onlyKeys_of_mem (hnames field hfield)]⟩

/-- An update changes an ownership field of the stored entity cut down to a
list of keys exactly where it changes one of the stored entity, where the
list holds each ownership field of the configuration. -/
theorem _root_.SenecaAccess.Kinds.moves_onlyKeys
    (hfields : ∀ field ∈ kinds.ownershipFields, markField field ∈ keys) :
    kinds.Moves (onlyKeys keys stored) updated ↔ kinds.Moves stored updated := by
  unfold Kinds.Moves
  constructor
  · rintro ⟨field, hfield, hne⟩
    exact ⟨field, hfield, by rwa [onlyKeys_of_mem (hfields field hfield)] at hne⟩
  · rintro ⟨field, hfield, hne⟩
    exact ⟨field, hfield, by rwa [onlyKeys_of_mem (hfields field hfield)]⟩

/-- An update is placed alike for the stored entity and for the stored
entity cut down, where the kind of entity is not the record of an actor, or
the list of keys holds each field that names a policy or a bound and each
ownership field of the configuration. -/
theorem _root_.SenecaAccess.EntityKind.placedFor_update_onlyKeys
    (hnames : entityKind.recordOf.isSome → ∀ field ∈ entityKind.names, markField field ∈ keys)
    (hfields : entityKind.recordOf.isSome →
      ∀ field ∈ kinds.ownershipFields, markField field ∈ keys) :
    entityKind.placedFor kinds (.update (onlyKeys keys stored) updated) =
      entityKind.placedFor kinds (.update stored updated) := by
  cases hrecord : entityKind.recordOf with
  | none =>
    rw [EntityKind.placedFor_of_not_record hrecord, EntityKind.placedFor_of_not_record hrecord]
  | some own =>
    have hiff : (entityKind.Renames (onlyKeys keys stored) updated ∨
        kinds.Moves (onlyKeys keys stored) updated) ↔
        (entityKind.Renames stored updated ∨ kinds.Moves stored updated) :=
      or_congr (EntityKind.renames_onlyKeys (hnames (by rw [hrecord]; rfl)))
        (Kinds.moves_onlyKeys (hfields (by rw [hrecord]; rfl)))
    by_cases hchanges : entityKind.Renames stored updated ∨ kinds.Moves stored updated
    · have hcut := hiff.mpr hchanges
      simp only [EntityKind.placedFor, hchanges, hcut, ↓reduceIte]
    · have hcut : ¬ (entityKind.Renames (onlyKeys keys stored) updated ∨
          kinds.Moves (onlyKeys keys stored) updated) := fun h => hchanges (hiff.mp h)
      simp only [EntityKind.placedFor, hchanges, hcut, ↓reduceIte]

/--
**What the check of an update reads of the stored entity.** An update whose
stored entity is cut down to a list of keys gets the answer that the update
gets, where the list holds five things. It holds `id`. Where the kind of
entity is not the record of an actor, it holds the ownership fields of the
kind. Where the kind is the record of an actor, it holds each field that
names a policy or a bound, and each ownership field of the configuration.
It holds each key that the policy of an actor of the user's reach reads.
And it holds each key that a bound which applies to the stored entity, as
the update places it, reads.
-/
theorem allowsSave_update_onlyKeys
    (hid : markField "id" ∈ keys)
    (hownership : entityKind.recordOf = none → ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hnames : entityKind.recordOf.isSome → ∀ field ∈ entityKind.names, markField field ∈ keys)
    (hfields : entityKind.recordOf.isSome →
      ∀ field ∈ kinds.ownershipFields, markField field ∈ keys)
    (hreads : ∀ actor scope, HeldIn dir who.user actor scope →
      ∀ key ∈ (owned actor).reads, key ∈ keys)
    (hbounds : ∀ bound ∈ dir.entityBounds kinds limits who context
        (entityKind.placedFor kinds
          (.update stored (dir.toStore kinds who.user context entityKind (.update stored sent))))
        stored,
      ∀ key ∈ bound.reads, key ∈ keys) :
    dir.AllowsSave kinds owned limits policies who context entityKind message acting
        (.update (onlyKeys keys stored) sent) ↔
      dir.AllowsSave kinds owned limits policies who context entityKind message acting
        (.update stored sent) := by
  have hplaced : ∀ key ∈ kinds.ownership
      (entityKind.placedFor kinds
        (.update stored (dir.toStore kinds who.user context entityKind (.update stored sent)))),
      key ∈ keys := by
    intro key hkey
    cases hrecord : entityKind.recordOf with
    | none =>
      rw [EntityKind.placedFor_of_not_record hrecord] at hkey
      exact hownership hrecord key hkey
    | some own =>
      rcases Kinds.ownership_id_or_field hkey with hkey | ⟨field, hfield, hkey⟩
      · rw [hkey]
        exact hid
      · rw [hkey]
        exact hfields (by rw [hrecord]; rfl) field hfield
  unfold AllowsSave
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (and_congr ?_ Iff.rfl)
  · show dir.AllowsOperationBounded kinds owned limits who context
        (entityKind.placedFor kinds (.update (onlyKeys keys stored)
          (dir.toStore kinds who.user context entityKind (.update stored sent))))
        message acting (.update (onlyKeys keys stored)
          (dir.toStore kinds who.user context entityKind (.update stored sent))) ↔
      dir.AllowsOperationBounded kinds owned limits who context
        (entityKind.placedFor kinds (.update stored
          (dir.toStore kinds who.user context entityKind (.update stored sent))))
        message acting (.update stored
          (dir.toStore kinds who.user context entityKind (.update stored sent)))
    rw [EntityKind.placedFor_update_onlyKeys hnames hfields]
    exact and_congr_right fun _ => and_congr
      (allowsEntityBounded_onlyKeys hplaced hreads hbounds) Iff.rfl
  · show dir.toStore kinds who.user context entityKind (.update stored sent) (markField "id") =
        onlyKeys keys stored (markField "id") ↔
      dir.toStore kinds who.user context entityKind (.update stored sent) (markField "id") =
        stored (markField "id")
    rw [onlyKeys_of_mem hid]

/-- **The update of a membership reads the same of the stored entity.** An
update of a membership whose stored entity is cut down to a list of keys
gets the answer that the update gets, where the list holds the keys that
`Directory.allowsSave_update_onlyKeys` names. -/
theorem allowsMembershipSave_update_onlyKeys {joined : Actor}
    (hid : markField "id" ∈ keys)
    (hownership : entityKind.recordOf = none → ∀ key ∈ kinds.ownership entityKind, key ∈ keys)
    (hnames : entityKind.recordOf.isSome → ∀ field ∈ entityKind.names, markField field ∈ keys)
    (hfields : entityKind.recordOf.isSome →
      ∀ field ∈ kinds.ownershipFields, markField field ∈ keys)
    (hreads : ∀ actor scope, HeldIn dir who.user actor scope →
      ∀ key ∈ (owned actor).reads, key ∈ keys)
    (hbounds : ∀ bound ∈ dir.entityBounds kinds limits who context
        (entityKind.placedFor kinds
          (.update stored (dir.toStore kinds who.user context entityKind (.update stored sent))))
        stored,
      ∀ key ∈ bound.reads, key ∈ keys) :
    dir.AllowsMembershipSave kinds owned limits policies who context entityKind message acting
        (.update (onlyKeys keys stored) sent) joined ↔
      dir.AllowsMembershipSave kinds owned limits policies who context entityKind message
        acting (.update stored sent) joined :=
  and_congr Iff.rfl
    (allowsSave_update_onlyKeys hid hownership hnames hfields hreads hbounds)

/-! ## The stored entity of a remove -/

/--
**What the check of a remove reads of the stored entity.** A remove is
checked with the kind of entity placed from above
(`Directory.AllowsOperationPlaced`). A remove whose stored entity is cut
down to a list of keys gets the answer that the remove gets, where the list
holds the ownership fields of the kind placed from above, each key that the
policy of an actor of the user's reach reads, and each key that a bound
reads which applies to the stored entity so placed.
-/
theorem allowsOperationPlaced_remove_onlyKeys
    (hownership : ∀ key ∈ kinds.ownership entityKind.above, key ∈ keys)
    (hreads : ∀ actor scope, HeldIn dir who.user actor scope →
      ∀ key ∈ (owned actor).reads, key ∈ keys)
    (hbounds : ∀ bound ∈ dir.entityBounds kinds limits who context entityKind.above stored,
      ∀ key ∈ bound.reads, key ∈ keys) :
    dir.AllowsOperationPlaced kinds owned limits who context entityKind message acting
        (.remove (onlyKeys keys stored)) ↔
      dir.AllowsOperationPlaced kinds owned limits who context entityKind message acting
        (.remove stored) := by
  unfold AllowsOperationPlaced
  exact allowsOperationBounded_onlyKeys (operation := .remove stored) hownership hreads
    fun entity hentity => by
      rw [List.mem_singleton.mp hentity]
      exact hbounds

end Directory

end SenecaAccess
