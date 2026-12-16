import SenecaAccess.Pinned

/-!
# Bounds, the guard list, and the system's own messages

The rule for a request in a context says which policies are asked
(`Directory.AllowsEntityIn`, `Directory.AllowsMessageIn`). This module adds
what limits a request that carries an identification beside them, and
**none of that grants anything**. It also says what a request with no
identification is checked against. That is not the rule: the policy that
the configuration gives the system allows the system's own request,
whatever the rule would answer. That is the check of an operation as it is
given. The system's own save is filled first, and more is asked of what it
would store, which `SenecaAccess/Saves.lean` states.

**The identification.** A request carries an identification
(`Identification`): the acting user, the member of staff who acts as that
user where one does, and the bound of the credential where it carries one.
A request with none is the system's own where it began in this process, and
is one from outside otherwise (`Origin`).

**The guard list.** The configuration lists the messages for which only a
policy that is held everywhere is in force (`Limits.guard`). A message is on
the list when a pattern of the list matches it. For such a message, an
actor that the user's reach does not hold in the empty scope is asked as an
actor with no policy (`Directory.guarded`). The list is read for a request
on an entity as it is for a message that names no entity.

**A bound** is a policy that a request must also be allowed by. There are
three sorts.

- **The bound of a place.** An actor of a carried kind other than `user`
  may own one. An entity names places by its ownership fields
  (`Kinds.places`). The bound of each of them applies to the entity, and so
  does the bound of each place that the records of those places give
  (`Directory.entityPlaces`), wherever the entity lies. Statement 63 of
  `sketch/access-resolution/plan.md`, section 1, has it so. The places of a
  message that names no entity are those that the completed context gives
  (`Kinds.placesOf`), and the bound of one applies where the message lies
  in the scope of the place. Each place whose bound would apply must have a
  record, or the request is refused. The bound that the place's record
  names must allow the request (`Directory.placeBound`). It binds whoever
  acts.
- **The bound of a user.** The record of the acting user may name one. It
  must allow every request that the user makes. Where a member of staff
  acts as the user, the member must have a record, and the bound that it
  names must allow the request as well (`Directory.staffBounds`).
- **The bound of a credential.** It has parts, each a scope and a policy. A
  request made with the credential must lie in the scope of a part whose
  policy allows it (`Directory.credentialBound`).

A stored bound is built as a stored policy is (`Policy.boundByIn`). One that
cannot be built, or that names a system value of a kind, is the policy that
grants nothing. As a bound, that policy refuses.

**The kinds of entity that a bounded credential may not write.** The
configuration lists them (`EntityKind.closed`). A request made with a
bounded credential is barred from them (`Identification.Barred`): its
remove, its create and its update of such a kind are refused, whatever its
bound says.

**Allowed.**

- A request on an entity that carries an identification is allowed when the
  rule in the context allows it, with the guard list, and every bound that
  applies allows the entity (`Directory.AllowsEntityBounded`,
  `Directory.allowsEntityBounded_iff`).
- An operation checks each of its entities so, and is refused where the
  request is barred from writing the kind
  (`Directory.AllowsOperationBounded`). A list is checked one entity at a
  time (`Directory.visibleBounded`).
- A message that names no entity is allowed when the rule in the context
  allows it, with the guard list, and every bound that applies allows the
  message (`Directory.AllowsMessageBounded`,
  `Directory.allowsMessageBounded_iff`).
- The system's own request is checked against the policy that the
  configuration gives the system (`Limits.system`), and against nothing
  else. A request with no identification that arrived from outside is
  refused (`Directory.AllowsOperationFrom`, `Directory.AllowsMessageFrom`).
  An operation is checked so as it is given: a save is filled first, and
  more is asked of what it would store (`Directory.AllowsSaveFrom`).

What is proved of them:

- **The guard list and the bounds only take away**
  (`Directory.AllowsEntityBounded.allowsEntityIn`,
  `Directory.AllowsOperationBounded.allowsOperationIn`,
  `Directory.AllowsMessageBounded.allowsMessageIn`,
  `Directory.mem_visibleIn_of_mem_visibleBounded`).
- **Only a policy that is held everywhere grants a message on the guard
  list** (`Directory.allowsMessageIn_guarded_of_permits`), whatever a policy
  that is held in a scope says (`Directory.allowsMessageIn_guarded_congr`).
- **A place with no record refuses**
  (`Directory.not_allowsEntityBounded_of_no_record`,
  `Directory.not_allowsMessageBounded_of_no_record`), and so does a bound
  that is the policy which grants nothing
  (`Directory.not_allowsEntityBounded_of_place_nothing`,
  `Directory.not_allowsEntityBounded_of_user_nothing`).
- **Each bound binds** (`Directory.AllowsEntityBounded.placeAllows`,
  `Directory.AllowsEntityBounded.aboveAllows`,
  `Directory.AllowsEntityBounded.userAllows`,
  `Directory.AllowsEntityBounded.staffAllows`,
  `Directory.AllowsEntityBounded.credentialAllows`, and the same for a
  message).
- **A credential whose every part is scoped to one place reads nothing
  outside that place** (`Directory.AllowsEntityBounded.carries_of_credential`).
- **No request made with a bounded credential writes a kind of entity on
  the configuration's list** (`Directory.not_allowsOperationBounded_of_barred`).
- **In a context that is not consistent, no bound of a place applies to a
  message** (`Directory.allowsMessageBounded_iff_of_not_consistent`).
- **An actor whose id is the text `*` is no actor**, in a directory with no
  actor of that id, as a directory that is read from records is. A user of
  that id is allowed nothing
  (`Directory.StarFree.not_allowsEntityBounded_of_user_star` and the three
  theorems after it). A member of staff of that id acts as no user
  (`Directory.StarFree.not_allowsEntityBounded_of_staff_star`). An entity
  that names a place of that id is refused, whoever acts
  (`Directory.StarFree.not_allowsEntityBounded_of_place_star`). And no
  completed context gives a place of that id
  (`Directory.StarFree.ne_star_of_mem_placesOf`).
- **With bounds, a request is still the check of one policy**: the policy
  in force with the bounds that apply (`Policy.bounded`,
  `Directory.allowsEntityBounded_iff_bounded`,
  `Directory.allowsMessageBounded_iff_bounded`). That policy can be defined
  (`Directory.definable_bounded_policyInForce`). The pinned policy of the
  reach still answers (`Directory.allowsEntityBounded_iff_pinnedEntity`,
  `Directory.allowsMessageBounded_iff_pinnedMessage`), and the bound of a
  credential can be pinned and merged once
  (`Directory.allowsEntity_credentialPinnedEntity`,
  `Directory.allowsMessage_credentialPinnedMessage`).
- **A new membership never takes access away, and a kept copy that covers
  the reach gives the same answers** (`Directory.AllowsEntityBounded.mono`,
  `Directory.allowsEntityBounded_withMemberships`, and the theorems beside
  them).
- **The places whose bounds apply to an entity are those that it names,
  where it names every place that the records of those places give**
  (`Directory.entityPlaces_eq_places`). An entity that lies in the scope of
  each place that it names is such an entity
  (`Directory.entityPlaces_eq_places_of_liesIn`).
- **Among the scopes that records give, a request names every place whose
  scope it lies in** (`Directory.mem_places_of_liesIn_ofRecords`,
  `Directory.mem_placesOf_of_messageLiesIn_ofRecords`).

- **Naming more in a context never allows, with the guard list and the
  bounds, an entity that was refused**, where the context that names more
  is consistent and gives a chosen kind no more
  (`Directory.AllowsEntityBounded.of_more`).

This module does not state saves. `SenecaAccess/Saves.lean` does. Nothing
here completes the ownership fields of an entity, and a write that names a
policy or a bound is checked here as any other write is. Two things follow
for the rule of this module alone.

- The record of an organisation or a project names its own place, by its
  `id`. So the create of such a record is refused here, whoever asks with
  an identification: the place has no record yet. A save places such a
  create by the record's other ownership fields alone
  (`EntityKind.placedFor`).
- The bound of each place that an entity names applies, and of each place
  that the records of those places give, whether or not the entity lies in
  the scope of the place. So the bound of a place applies to an entity that
  names the place and does not carry every kind that the scope of the place
  gives, and so does the bound of each place that the record of the place
  gives. The rule of this module still allows such an entity where no bound
  refuses it. A save refuses it (`Directory.Complete`). For a complete
  entity, placed by its other ownership fields alone, the places whose
  bounds apply are those that it names
  (`Directory.Complete.entityPlaces_eq_places`).
- The bound of a credential asks where the entity lies, and the bound of
  each sort is put to the entity as it is. So nothing here sets an entity
  that names a place and lies outside its scope beside one that lies there.
-/

namespace SenecaAccess

open Patrun

/-! ## A policy with bounds -/

namespace Policy

variable {policy : Policy} {bounds : List Policy} {query message acting entity : Query}

/-- **A policy with bounds**: the policy that allows what the policy and
every one of the bounds allow, built with `Policy.both`. -/
def bounded (policy : Policy) (bounds : List Policy) : Policy :=
  bounds.foldl both policy

/-- **A policy with bounds allows a query exactly when the policy and every
bound allow it.** -/
theorem allows_bounded_iff :
    (policy.bounded bounds).Allows query ↔
      policy.Allows query ∧ ∀ bound ∈ bounds, bound.Allows query := by
  induction bounds generalizing policy with
  | nil => simp [bounded]
  | cons head tail ih =>
    show ((both policy head).bounded tail).Allows query ↔ _
    rw [ih, allows_both_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact and_assoc

/-- The same for an entity. -/
theorem allowsEntity_bounded_iff :
    (policy.bounded bounds).AllowsEntity message acting entity ↔
      policy.AllowsEntity message acting entity ∧
        ∀ bound ∈ bounds, bound.AllowsEntity message acting entity := by
  induction bounds generalizing policy with
  | nil => simp [bounded]
  | cons head tail ih =>
    show ((both policy head).bounded tail).AllowsEntity message acting entity ↔ _
    rw [ih, allowsEntity_both_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact and_assoc

/-- The same for a message that names no entity. -/
theorem allowsMessage_bounded_iff :
    (policy.bounded bounds).AllowsMessage message acting ↔
      policy.AllowsMessage message acting ∧
        ∀ bound ∈ bounds, bound.AllowsMessage message acting :=
  allows_bounded_iff

/-- **A policy with bounds can be defined where the policy and each bound
can.** -/
theorem Definable.bounded (hpolicy : policy.Definable)
    (hall : ∀ bound ∈ bounds, bound.Definable) : (policy.bounded bounds).Definable := by
  induction bounds generalizing policy with
  | nil => exact hpolicy
  | cons head tail ih =>
    exact ih (hpolicy.both (hall head List.mem_cons_self))
      fun bound hmem => hall bound (List.mem_cons_of_mem _ hmem)

/-- The policy that grants nothing allows no message. -/
theorem not_allowsMessage_nothing : ¬ nothing.AllowsMessage message acting :=
  not_allowsMessage_of_grants_eq_nil rfl

/-! ### The bound that a record names -/

variable {kinds : Kinds} {stored : Actor → Option StoredPolicy} {user : Value} {actor : Actor}

/--
**The bound that the record of an actor names, for an acting user.** Where
a bound is stored for the actor, it is that stored policy as it is built
for the user (`ownedByIn`). So a stored bound that cannot be built, or that
names a system value of a kind, is the policy that grants nothing, which
refuses. An actor with no stored bound has none.
-/
def boundByIn (kinds : Kinds) (stored : Actor → Option StoredPolicy) (user : Value)
    (actor : Actor) : Option Policy :=
  (stored actor).map fun _ => ownedByIn kinds stored user actor

/-- An actor with no stored bound has no bound. -/
theorem boundByIn_of_none (hnone : stored actor = none) :
    boundByIn kinds stored user actor = none := by
  simp [boundByIn, hnone]

/-- **A stored bound that cannot be built is the policy that grants
nothing.** -/
theorem boundByIn_of_error {written : StoredPolicy} {error : BuildError}
    (hstored : stored actor = some written) (hbuild : written.build user = .error error) :
    boundByIn kinds stored user actor = some nothing := by
  simp [boundByIn, hstored, ownedByIn, ownedBy_of_error hstored hbuild, namesNoKind_nothing]

/-- **A stored bound that names a system value of a kind is the policy that
grants nothing.** -/
theorem boundByIn_of_not_namesNoKind
    (hnot : ¬ (ownedBy stored user actor).NamesNoKind kinds) :
    boundByIn kinds stored user actor = some nothing := by
  cases hstored : stored actor with
  | none => exact absurd (by rw [ownedBy_of_none hstored]; exact namesNoKind_nothing) hnot
  | some written => simp [boundByIn, hstored, ownedByIn, hnot]

/-- **The bound that a record names can be defined.** -/
theorem definable_boundByIn (hbound : boundByIn kinds stored user actor = some policy) :
    policy.Definable := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hbound
  exact definable_ownedByIn

end Policy

/-! ## The identification, and what limits a request -/

/-- **What identifies a request**: the acting user, the member of staff who
acts as that user where one does, and the bound that the credential carries
where it carries one. -/
structure Identification where
  /-- The acting user. -/
  user : Actor
  /-- The member of staff who acts as the user, where one does. -/
  staff : Option Actor := none
  /-- The parts of the bound that the credential carries, where it carries
  one. Each part is a scope and a policy. -/
  credential : Option (List (Scope × Policy)) := none

/-- **What limits a request beside the policies in force**: the guard list
of the configuration, the bounds that the records name, and the policy that
the configuration gives the system. -/
structure Limits where
  /-- The guard list: the patterns of the messages for which only a policy
  that is held everywhere is in force. -/
  guard : Permission := []
  /-- The bound that the record of an actor names, where it names one. -/
  bound : Actor → Option Policy := fun _ => none
  /-- The policy that the configuration gives the system. -/
  system : Policy := Policy.nothing

/-- **Where a request comes from.** -/
inductive Origin where
  /-- A request that carries an identification. -/
  | identified (who : Identification)
  /-- A request with no identification that began in this process: the
  system's own. -/
  | system
  /-- A request with no identification that arrived from outside. -/
  | outside

namespace Identification

/-- **A request is barred from writing a kind of entity** when it is made
with a bounded credential and the kind is on the configuration's list. -/
def Barred (who : Identification) (entityKind : EntityKind) : Prop :=
  who.credential.isSome = true ∧ entityKind.closed = true

/-- Whether a request is barred from writing a kind can be computed. -/
instance decidableBarred (who : Identification) (entityKind : EntityKind) :
    Decidable (who.Barred entityKind) := by
  unfold Barred
  infer_instance

end Identification

namespace Kinds

variable {kinds : Kinds} {entityKind : EntityKind} {entity : Query} {completed : Scope}
variable {place : Actor}

/--
**The places that an entity names**: for each carried kind other than
`user`, the actor of that kind whose id the entity carries.
-/
def places (kinds : Kinds) (entityKind : EntityKind) (entity : Query) : List Actor :=
  kinds.filterMap fun kind =>
    if kind.name = userKind then none
    else (kinds.carriedId entityKind entity kind.name).map fun id => ⟨kind.name, id⟩

/-- Only a kind that the configuration names has a field on an entity. -/
theorem mem_names_of_fieldOf_isSome {name : String}
    (hsome : (kinds.fieldOf entityKind name).isSome) : ∃ kind ∈ kinds, kind.name = name := by
  unfold fieldOf at hsome
  cases hkind : kinds.kind name with
  | none => simp [hkind] at hsome
  | some found =>
    unfold kind at hkind
    exact ⟨found, List.mem_of_find?_eq_some hkind, by simpa using List.find?_some hkind⟩

/-- **A place that an entity names** is an actor of a kind other than
`user` whose id the entity carries for that kind. -/
theorem mem_places :
    place ∈ kinds.places entityKind entity ↔
      place.kind ≠ userKind ∧ kinds.carriedId entityKind entity place.kind = some place.id := by
  unfold places
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨kind, _, hsome⟩
    split at hsome
    · cases hsome
    · rename_i hne
      obtain ⟨id, hid, rfl⟩ := Option.map_eq_some_iff.mp hsome
      exact ⟨hne, hid⟩
  · rintro ⟨hne, hid⟩
    have hfield : (kinds.fieldOf entityKind place.kind).isSome := by
      unfold carriedId at hid
      cases hfield : kinds.fieldOf entityKind place.kind with
      | none => simp [hfield] at hid
      | some _ => rfl
    obtain ⟨kind, hmem, hname⟩ := mem_names_of_fieldOf_isSome hfield
    refine ⟨kind, hmem, ?_⟩
    simp only [hname, hne, ↓reduceIte, hid, Option.map_some]

/--
**The places that a completed context gives**: for each pair of a carried
kind other than `user`, the actor of that kind with that id.
-/
def placesOf (kinds : Kinds) (completed : Scope) : List Actor :=
  completed.filterMap fun pair =>
    match (kinds.kind pair.1).map Kind.sort with
    | some (.carried _) => if pair.1 = userKind then none else some ⟨pair.1, pair.2⟩
    | _ => none

/-- **A place that a completed context gives** is an actor of a carried
kind other than `user` that the completed context gives. -/
theorem mem_placesOf :
    place ∈ kinds.placesOf completed ↔
      place.kind ≠ userKind ∧ (∃ field, (kinds.kind place.kind).map Kind.sort =
        some (.carried field)) ∧ (place.kind, place.id) ∈ completed := by
  unfold placesOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨pair, hmem, hsome⟩
    split at hsome
    · rename_i field hsort
      split at hsome
      · cases hsome
      · rename_i hne
        cases hsome
        exact ⟨hne, ⟨field, hsort⟩, hmem⟩
    · cases hsome
  · rintro ⟨hne, ⟨field, hsort⟩, hmem⟩
    refine ⟨(place.kind, place.id), hmem, ?_⟩
    simp only [hsort, hne, ↓reduceIte]

end Kinds

namespace Directory

variable {dir wider : Directory} {kinds : Kinds} {owned other : Actor → Policy}
variable {limits : Limits} {who : Identification}
variable {guard : Permission} {bound : Actor → Option Policy}
variable {user actor place : Actor} {context scope : Scope}
variable {entityKind : EntityKind} {message acting entity load : Query}
variable {operation : EntityOperation} {entities : List Query}
variable {copy : List (Actor × Actor)}

/-! ## The guard list -/

/--
**The policies that are asked, with the guard list.** For a message that a
pattern of the list matches, an actor that the user's reach does not hold
in the empty scope is asked as an actor with no policy. For any other
message, each actor is asked for its own policy.
-/
def guarded (dir : Directory) (guard : Permission) (owned : Actor → Policy) (user : Actor)
    (message : Query) : Actor → Policy :=
  fun actor =>
    if guard.Permits message ∧ ¬ HeldIn dir user actor [] then Policy.nothing else owned actor

/-- **The list changes nothing for a message that is not on it.** -/
theorem guarded_of_not_permits (hnot : ¬ guard.Permits message) :
    dir.guarded guard owned user message = owned := by
  funext actor
  simp [guarded, hnot]

/-- An empty guard list changes nothing. -/
theorem guarded_nil : dir.guarded [] owned user message = owned :=
  guarded_of_not_permits Permission.not_permits_nil

/-- With the guard list, the policy of an actor allows an entity exactly
when the actor's own policy allows it and, where the message is on the
list, the user's reach holds the actor in the empty scope. -/
theorem allowsEntity_guarded_iff :
    (dir.guarded guard owned user message actor).AllowsEntity message acting entity ↔
      (guard.Permits message → HeldIn dir user actor []) ∧
        (owned actor).AllowsEntity message acting entity := by
  unfold guarded
  split
  · rename_i h
    exact ⟨fun hallows => absurd hallows Policy.not_allowsEntity_nothing,
      fun ⟨himp, _⟩ => absurd (himp h.1) h.2⟩
  · rename_i h
    exact ⟨fun hallows => ⟨fun hp => Decidable.byContradiction fun hn => h ⟨hp, hn⟩, hallows⟩,
      fun ⟨_, hallows⟩ => hallows⟩

/-- The same for a message that names no entity. -/
theorem allowsMessage_guarded_iff :
    (dir.guarded guard owned user message actor).AllowsMessage message acting ↔
      (guard.Permits message → HeldIn dir user actor []) ∧
        (owned actor).AllowsMessage message acting := by
  unfold guarded
  split
  · rename_i h
    exact ⟨fun hallows => absurd hallows Policy.not_allowsMessage_nothing,
      fun ⟨himp, _⟩ => absurd (himp h.1) h.2⟩
  · rename_i h
    exact ⟨fun hallows => ⟨fun hp => Decidable.byContradiction fun hn => h ⟨hp, hn⟩, hallows⟩,
      fun ⟨_, hallows⟩ => hallows⟩

/-- **A request on an entity, with the guard list.** It is allowed when the
entity is within the context, and the policy of an actor in force allows
it, where that actor is held in the empty scope if the message is on the
list. -/
theorem allowsEntityIn_guarded_iff :
    dir.AllowsEntityIn kinds (dir.guarded guard owned user message) user context entityKind
        message acting entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ∃ actor, dir.InForce kinds user context entityKind entity actor ∧
          (guard.Permits message → HeldIn dir user actor []) ∧
          (owned actor).AllowsEntity message acting entity := by
  unfold AllowsEntityIn
  simp only [allowsEntity_guarded_iff]

/-- **A message that names no entity, with the guard list.** -/
theorem allowsMessageIn_guarded_iff :
    dir.AllowsMessageIn kinds (dir.guarded guard owned user message) user context message
        acting ↔
      kinds.Repeats (sentFor user context) message ∧
        ∃ actor, dir.InForceMessage user context actor ∧
          (guard.Permits message → HeldIn dir user actor []) ∧
          (owned actor).AllowsMessage message acting := by
  unfold AllowsMessageIn
  simp only [allowsMessage_guarded_iff]

/--
**Only a policy that is held everywhere is in force for a message on the
guard list.** Such a message is allowed exactly when its own ids repeat the
context as it was sent, and the policy of an actor that the user's reach
holds in the empty scope allows it.
-/
theorem allowsMessageIn_guarded_of_permits (hpermits : guard.Permits message) :
    dir.AllowsMessageIn kinds (dir.guarded guard owned user message) user context message
        acting ↔
      kinds.Repeats (sentFor user context) message ∧
        ∃ actor, HeldIn dir user actor [] ∧ (owned actor).AllowsMessage message acting := by
  rw [allowsMessageIn_guarded_iff]
  constructor
  · rintro ⟨hrepeats, actor, _, himp, hallows⟩
    exact ⟨hrepeats, actor, himp hpermits, hallows⟩
  · rintro ⟨hrepeats, actor, hheld, hallows⟩
    exact ⟨hrepeats, actor, inForceMessage_of_heldIn_nil hheld, fun _ => hheld, hallows⟩

/-- The same for a request on an entity whose message is on the guard
list. -/
theorem allowsEntityIn_guarded_of_permits (hpermits : guard.Permits message) :
    dir.AllowsEntityIn kinds (dir.guarded guard owned user message) user context entityKind
        message acting entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ∃ actor, HeldIn dir user actor [] ∧
          (owned actor).AllowsEntity message acting entity := by
  rw [allowsEntityIn_guarded_iff]
  constructor
  · rintro ⟨hwithin, actor, _, himp, hallows⟩
    exact ⟨hwithin, actor, himp hpermits, hallows⟩
  · rintro ⟨hwithin, actor, hheld, hallows⟩
    exact ⟨hwithin, actor, inForce_of_heldIn_nil hheld, fun _ => hheld, hallows⟩

/--
**No policy that is held only in a scope grants a message on the guard
list, whatever it says.** Two sets of policies that differ only for actors
which the user's reach does not hold in the empty scope give such a message
the same answer.
-/
theorem allowsMessageIn_guarded_congr (hpermits : guard.Permits message)
    (hsame : ∀ actor, HeldIn dir user actor [] → owned actor = other actor) :
    dir.AllowsMessageIn kinds (dir.guarded guard owned user message) user context message
        acting ↔
      dir.AllowsMessageIn kinds (dir.guarded guard other user message) user context message
        acting := by
  rw [allowsMessageIn_guarded_of_permits hpermits, allowsMessageIn_guarded_of_permits hpermits]
  constructor
  · rintro ⟨hrepeats, actor, hheld, hallows⟩
    exact ⟨hrepeats, actor, hheld, hsame actor hheld ▸ hallows⟩
  · rintro ⟨hrepeats, actor, hheld, hallows⟩
    exact ⟨hrepeats, actor, hheld, (hsame actor hheld).symm ▸ hallows⟩

/-- **The guard list only takes away**, for an entity. -/
theorem AllowsEntityIn.of_guarded
    (h : dir.AllowsEntityIn kinds (dir.guarded guard owned user message) user context
      entityKind message acting entity) :
    dir.AllowsEntityIn kinds owned user context entityKind message acting entity :=
  let ⟨hwithin, actor, hforce, _, hallows⟩ := allowsEntityIn_guarded_iff.mp h
  ⟨hwithin, actor, hforce, hallows⟩

/-- **The guard list only takes away**, for a message. -/
theorem AllowsMessageIn.of_guarded
    (h : dir.AllowsMessageIn kinds (dir.guarded guard owned user message) user context
      message acting) :
    dir.AllowsMessageIn kinds owned user context message acting :=
  let ⟨hrepeats, actor, hforce, _, hallows⟩ := allowsMessageIn_guarded_iff.mp h
  ⟨hrepeats, actor, hforce, hallows⟩

/-- The policies that are asked, with the guard list, are the same where
the memberships are read from a copy that covers the reach. -/
theorem guarded_withMemberships (hcovers : Covers dir user copy) :
    (dir.withMemberships copy).guarded guard owned user message =
      dir.guarded guard owned user message := by
  funext actor
  simp only [guarded, heldIn_withMemberships hcovers]

/-! ## The bounds that apply -/

variable {lies : Scope → Prop} [DecidablePred lies] {allows : Policy → Prop}
variable {places : List Actor} {parts : List (Scope × Policy)} {policy : Policy}

/--
**The bound that a place lays on a request.** A place with no record lays
the bound that grants nothing, which refuses. A place whose scope the
request lies in lays the bound that its record names, where it names one.
Any other place lays none.
-/
def placeBound (dir : Directory) (bound : Actor → Option Policy) (lies : Scope → Prop)
    [DecidablePred lies] (place : Actor) : Option Policy :=
  match dir.scope place with
  | none => some Policy.nothing
  | some scope => if lies scope then bound place else none

/-- What the bounds of some places ask together, of a check that the policy
which grants nothing does not pass: each place has a record, and where the
request lies in the scope of a place, the bound that the place's record
names allows the request. -/
theorem forall_placeBound_iff (hnothing : ¬ allows Policy.nothing) :
    (∀ policy ∈ places.filterMap (dir.placeBound bound lies), allows policy) ↔
      ∀ place ∈ places, ∃ scope, dir.scope place = some scope ∧
        (lies scope → ∀ policy, bound place = some policy → allows policy) := by
  constructor
  · intro h place hmem
    cases hscope : dir.scope place with
    | none =>
      exact absurd (h Policy.nothing (List.mem_filterMap.mpr
        ⟨place, hmem, by simp [placeBound, hscope]⟩)) hnothing
    | some scope =>
      refine ⟨scope, rfl, fun hlies policy hbound =>
        h policy (List.mem_filterMap.mpr ⟨place, hmem, ?_⟩)⟩
      simp [placeBound, hscope, hlies, hbound]
  · intro h policy hmem
    obtain ⟨place, hplace, hsome⟩ := List.mem_filterMap.mp hmem
    obtain ⟨scope, hscope, himp⟩ := h place hplace
    simp only [placeBound, hscope] at hsome
    split at hsome
    · rename_i hlies
      exact himp hlies policy hsome
    · cases hsome

/--
**The bound that a member of staff who acts as the user lays on a
request**: the bound that the member's record names, where it names one. A
member with no record lays the bound that grants nothing.
-/
def staffBounds (dir : Directory) (bound : Actor → Option Policy) : Option Actor → List Policy
  | none => []
  | some member => if (dir.scope member).isSome then (bound member).toList else [Policy.nothing]

/-- What the bound of the member of staff asks, of a check that the policy
which grants nothing does not pass: the member has a record, and the bound
that it names allows the request. -/
theorem forall_staffBounds_iff {staff : Option Actor} (hnothing : ¬ allows Policy.nothing) :
    (∀ policy ∈ dir.staffBounds bound staff, allows policy) ↔
      ∀ member, staff = some member →
        (dir.scope member).isSome ∧ ∀ policy, bound member = some policy → allows policy := by
  cases staff with
  | none => simp [staffBounds]
  | some member =>
    simp only [staffBounds, Option.some.injEq, forall_eq']
    split
    · rename_i hsome
      simp [hsome, Option.mem_toList]
    · rename_i hnone
      simp [hnone, hnothing]

/--
**The bound of a credential, for one request**: the merge of the policies
of the parts whose scope the request lies in.
-/
def credentialBound (lies : Scope → Prop) [DecidablePred lies]
    (parts : List (Scope × Policy)) : Policy :=
  Policy.merge ((parts.filter fun part => decide (lies part.1)).map (·.2))

/-- **The bound of a credential allows an entity exactly when the entity
lies in the scope of one of its parts, and the policy of that part allows
it.** -/
theorem allowsEntity_credentialBound :
    (credentialBound lies parts).AllowsEntity message acting entity ↔
      ∃ part ∈ parts, lies part.1 ∧ part.2.AllowsEntity message acting entity := by
  unfold credentialBound
  rw [Policy.allowsEntity_merge]
  constructor
  · rintro ⟨policy, hmem, hallows⟩
    obtain ⟨part, hpart, rfl⟩ := List.mem_map.mp hmem
    rw [List.mem_filter] at hpart
    exact ⟨part, hpart.1, of_decide_eq_true hpart.2, hallows⟩
  · rintro ⟨part, hmem, hlies, hallows⟩
    exact ⟨part.2, List.mem_map.mpr
      ⟨part, List.mem_filter.mpr ⟨hmem, decide_eq_true hlies⟩, rfl⟩, hallows⟩

/-- The same for a message that names no entity. -/
theorem allowsMessage_credentialBound :
    (credentialBound lies parts).AllowsMessage message acting ↔
      ∃ part ∈ parts, lies part.1 ∧ part.2.AllowsMessage message acting := by
  unfold credentialBound
  rw [Policy.allowsMessage_merge]
  constructor
  · rintro ⟨policy, hmem, hallows⟩
    obtain ⟨part, hpart, rfl⟩ := List.mem_map.mp hmem
    rw [List.mem_filter] at hpart
    exact ⟨part, hpart.1, of_decide_eq_true hpart.2, hallows⟩
  · rintro ⟨part, hmem, hlies, hallows⟩
    exact ⟨part.2, List.mem_map.mpr
      ⟨part, List.mem_filter.mpr ⟨hmem, decide_eq_true hlies⟩, rfl⟩, hallows⟩

/-- The bound of a credential can be defined where the policy of each of
its parts can. -/
theorem definable_credentialBound (hall : ∀ part ∈ parts, part.2.Definable) :
    (credentialBound lies parts).Definable :=
  Policy.Definable.merge fun _ hmem =>
    let ⟨part, hpart, hsame⟩ := List.mem_map.mp hmem
    hsame ▸ hall part (List.mem_filter.mp hpart).1

/--
**The bounds that apply to a request**, as policies. They are the bounds of
the places of the request, the bound of the acting user, the bound of the
member of staff who acts as that user, and the bound of the credential.
`placed` says of which places' scopes the bound applies, and `lies` says
which scopes the request lies in, for the bound of the credential.
-/
def boundsFor (dir : Directory) (limits : Limits) (who : Identification)
    (placed lies : Scope → Prop) [DecidablePred placed] [DecidablePred lies]
    (places : List Actor) : List Policy :=
  places.filterMap (dir.placeBound limits.bound placed) ++
    ((limits.bound who.user).toList ++ (dir.staffBounds limits.bound who.staff ++
      (who.credential.map (credentialBound lies)).toList))

/-- What the bounds that apply ask together, of a check that the policy
which grants nothing does not pass: what the places ask, that the bound of
the acting user allows the request, what the member of staff asks, and that
the bound of the credential allows the request. -/
theorem forall_boundsFor_iff {placed : Scope → Prop} [DecidablePred placed]
    (hnothing : ¬ allows Policy.nothing) :
    (∀ policy ∈ dir.boundsFor limits who placed lies places, allows policy) ↔
      (∀ place ∈ places, ∃ scope, dir.scope place = some scope ∧
        (placed scope → ∀ policy, limits.bound place = some policy → allows policy)) ∧
      (∀ policy, limits.bound who.user = some policy → allows policy) ∧
      (∀ member, who.staff = some member →
        (dir.scope member).isSome ∧
          ∀ policy, limits.bound member = some policy → allows policy) ∧
      (∀ parts, who.credential = some parts → allows (credentialBound lies parts)) := by
  unfold boundsFor
  simp only [List.forall_mem_append, forall_placeBound_iff hnothing,
    forall_staffBounds_iff hnothing]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl ?_))
  · simp [Option.mem_toList]
  · cases who.credential with
    | none => simp
    | some parts => simp

/-- The bounds that apply can be defined where each bound that a record
names can, and the policy of each part of the credential's bound can. -/
theorem definable_boundsFor {placed : Scope → Prop} [DecidablePred placed]
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable) :
    ∀ policy ∈ dir.boundsFor limits who placed lies places, policy.Definable := by
  intro policy hmem
  unfold boundsFor at hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · obtain ⟨place, _, hsome⟩ := List.mem_filterMap.mp hmem
    unfold placeBound at hsome
    split at hsome
    · cases hsome
      exact Policy.definable_nothing
    · split at hsome
      · exact hbound place policy hsome
      · cases hsome
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hbound who.user policy (Option.mem_toList.mp hmem)
  rcases List.mem_append.mp hmem with hmem | hmem
  · cases hstaff : who.staff with
    | none => simp [staffBounds, hstaff] at hmem
    | some member =>
      simp only [staffBounds, hstaff] at hmem
      split at hmem
      · exact hbound member policy (Option.mem_toList.mp hmem)
      · rw [List.mem_singleton.mp hmem]
        exact Policy.definable_nothing
  · cases hcredential : who.credential with
    | none => simp [hcredential] at hmem
    | some parts =>
      simp only [hcredential, Option.map_some, Option.toList_some, List.mem_singleton] at hmem
      rw [hmem]
      exact definable_credentialBound (hparts parts hcredential)

/--
**The places that the record of a place gives**: the places of the scope
of its record. A scope may hold the actor that it is the scope of, so the
place itself can be among them. A place with no record gives none.
-/
def placesAbove (dir : Directory) (kinds : Kinds) (place : Actor) : List Actor :=
  match dir.scope place with
  | none => []
  | some scope => kinds.placesOf scope

/-- A place that the record of a place gives is one that the scope of its
record gives. -/
theorem mem_placesAbove {above : Actor} :
    above ∈ dir.placesAbove kinds place ↔
      ∃ scope, dir.scope place = some scope ∧ above ∈ kinds.placesOf scope := by
  unfold placesAbove
  cases dir.scope place with
  | none => simp
  | some scope => simp

/--
**The places whose bounds apply to an entity** (statement 63 of
`sketch/access-resolution/plan.md`, section 1): each place that the entity
names, and each place that the records of those places give.
-/
def entityPlaces (dir : Directory) (kinds : Kinds) (entityKind : EntityKind) (entity : Query) :
    List Actor :=
  addNew (kinds.places entityKind entity)
    ((kinds.places entityKind entity).flatMap (dir.placesAbove kinds))

/-- A place whose bound applies to an entity is one that the entity names,
or one that the scope of such a place gives. -/
theorem mem_entityPlaces :
    place ∈ dir.entityPlaces kinds entityKind entity ↔
      place ∈ kinds.places entityKind entity ∨
        ∃ named ∈ kinds.places entityKind entity, ∃ scope, dir.scope named = some scope ∧
          place ∈ kinds.placesOf scope := by
  unfold entityPlaces
  rw [mem_addNew, List.mem_flatMap]
  simp only [mem_placesAbove]

/-- A place that an entity names is one whose bound applies to it. -/
theorem mem_entityPlaces_of_mem_places (hmem : place ∈ kinds.places entityKind entity) :
    place ∈ dir.entityPlaces kinds entityKind entity :=
  mem_entityPlaces.mpr (.inl hmem)

/-- A place that the record of a named place gives is one whose bound
applies to the entity. -/
theorem mem_entityPlaces_of_above {named : Actor}
    (hnamed : named ∈ kinds.places entityKind entity) (hscope : dir.scope named = some scope)
    (hmem : place ∈ kinds.placesOf scope) : place ∈ dir.entityPlaces kinds entityKind entity :=
  mem_entityPlaces.mpr (.inr ⟨named, hnamed, scope, hscope, hmem⟩)

/-- An entity that lies in a scope names every place that the scope
gives. -/
theorem mem_places_of_liesIn {completed : Scope}
    (hlies : kinds.LiesIn completed entityKind entity scope)
    (hmem : place ∈ kinds.placesOf scope) : place ∈ kinds.places entityKind entity := by
  obtain ⟨hne, ⟨field, hsort⟩, hpair⟩ := Kinds.mem_placesOf.mp hmem
  have hgives := hlies _ hpair
  unfold Kinds.Gives at hgives
  simp only [hsort] at hgives
  exact Kinds.mem_places.mpr ⟨hne, hgives⟩

/--
**The places whose bounds apply to an entity are those that it names,
where it names every place that the records of those places give.**
-/
theorem entityPlaces_eq_places
    (htrue : ∀ named ∈ kinds.places entityKind entity, ∀ scope, dir.scope named = some scope →
      ∀ place ∈ kinds.placesOf scope, place ∈ kinds.places entityKind entity) :
    dir.entityPlaces kinds entityKind entity = kinds.places entityKind entity := by
  unfold entityPlaces
  refine addNew_eq_self fun place hmem => ?_
  obtain ⟨named, hnamed, habove⟩ := List.mem_flatMap.mp hmem
  obtain ⟨scope, hscope, hplace⟩ := mem_placesAbove.mp habove
  exact htrue named hnamed scope hscope place hplace

/-- **An entity that lies in the scope of each place that it names is
bound by the places that it names alone**: the places whose bounds apply
to it are those that it names. -/
theorem entityPlaces_eq_places_of_liesIn {completed : Scope}
    (hlies : ∀ named ∈ kinds.places entityKind entity, ∀ scope, dir.scope named = some scope →
      kinds.LiesIn completed entityKind entity scope) :
    dir.entityPlaces kinds entityKind entity = kinds.places entityKind entity :=
  entityPlaces_eq_places fun named hnamed scope hscope _ hplace =>
    mem_places_of_liesIn (hlies named hnamed scope hscope) hplace

/-- The bounds that apply to a request on an entity. The places are those
that the entity names and those that the records of such places give, and
the bound of each applies, wherever the entity lies. For the bound of the
credential, a request lies in a scope when the entity does. -/
def entityBounds (dir : Directory) (kinds : Kinds) (limits : Limits) (who : Identification)
    (context : Scope) (entityKind : EntityKind) (entity : Query) : List Policy :=
  dir.boundsFor limits who (fun _ => True)
    (kinds.LiesIn (dir.completed context) entityKind entity)
    (dir.entityPlaces kinds entityKind entity)

/-- The bounds that apply to a message that names no entity. The places are
those that the completed context gives, and a request lies in a scope when
the message does. -/
def messageBounds (dir : Directory) (kinds : Kinds) (limits : Limits) (who : Identification)
    (context : Scope) : List Policy :=
  dir.boundsFor limits who (MessageLiesIn (dir.completedFor who.user context))
    (MessageLiesIn (dir.completedFor who.user context))
    (kinds.placesOf (dir.completedFor who.user context))

/-! ## A request on an entity, with the guard list and the bounds -/

/--
**A request on an entity that carries an identification.** It is allowed
when the rule in the context allows it, with the guard list, and every
bound that applies allows the entity.
-/
def AllowsEntityBounded (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (message acting entity : Query) : Prop :=
  dir.AllowsEntityIn kinds (dir.guarded limits.guard owned who.user message) who.user context
      entityKind message acting entity ∧
    ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
      bound.AllowsEntity message acting entity

/-- Whether such a request is allowed can be computed. -/
instance decidableAllowsEntityBounded (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (who : Identification) (context : Scope)
    (entityKind : EntityKind) (message acting entity : Query) :
    Decidable (dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity) := by
  unfold AllowsEntityBounded
  infer_instance

/--
**The rule with bounds, in full.** A request on an entity is allowed
exactly when all of these hold.

- The rule in the context allows it, with the guard list.
- Each place that the entity names has a record, and so has each place
  that the records of those places give. The bound that the record of each
  names allows the entity.
- The bound that the acting user's record names allows the entity.
- Where a member of staff acts as the user, the member has a record, and
  the bound that it names allows the entity.
- Where the credential carries a bound, the entity lies in the scope of one
  of its parts, and the policy of that part allows the entity.
-/
theorem allowsEntityBounded_iff :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting entity ↔
      dir.AllowsEntityIn kinds (dir.guarded limits.guard owned who.user message) who.user
          context entityKind message acting entity ∧
        (∀ place ∈ dir.entityPlaces kinds entityKind entity, (dir.scope place).isSome ∧
          ∀ policy, limits.bound place = some policy →
            policy.AllowsEntity message acting entity) ∧
        (∀ policy, limits.bound who.user = some policy →
          policy.AllowsEntity message acting entity) ∧
        (∀ member, who.staff = some member → (dir.scope member).isSome ∧
          ∀ policy, limits.bound member = some policy →
            policy.AllowsEntity message acting entity) ∧
        (∀ parts, who.credential = some parts → ∃ part ∈ parts,
          kinds.LiesIn (dir.completed context) entityKind entity part.1 ∧
            part.2.AllowsEntity message acting entity) := by
  unfold AllowsEntityBounded entityBounds
  rw [forall_boundsFor_iff Policy.not_allowsEntity_nothing]
  simp only [allowsEntity_credentialBound, true_imp_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun place => imp_congr Iff.rfl ?_) Iff.rfl)
  cases dir.scope place <;> simp

/--
**With bounds, a request on an entity is still the entity check of one
policy, beside "within"**: the policy in force, with the bounds that apply
(`Policy.bounded`).
-/
theorem allowsEntityBounded_iff_bounded :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ((dir.policyInForce kinds (dir.guarded limits.guard owned who.user message) who.user
          context entityKind entity).bounded
            (dir.entityBounds kinds limits who context entityKind entity)).AllowsEntity
          message acting entity := by
  unfold AllowsEntityBounded
  rw [allowsEntityIn_iff, Policy.allowsEntity_bounded_iff, and_assoc]

/-- **The guard list and the bounds only take away.** A request on an
entity that is allowed with them is allowed by the rule in the context. -/
theorem AllowsEntityBounded.allowsEntityIn
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity) :
    dir.AllowsEntityIn kinds owned who.user context entityKind message acting entity :=
  h.1.of_guarded

/-- **A place with no record refuses.** No request is allowed on an entity
where a place whose bound applies to it has no record, whoever acts. Such
a place is one that the entity names, or one that the record of such a
place gives. -/
theorem not_allowsEntityBounded_of_no_record
    (hmem : place ∈ dir.entityPlaces kinds entityKind entity) (hnone : dir.scope place = none) :
    ¬ dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity := by
  intro h
  have hsome := ((allowsEntityBounded_iff.mp h).2.1 place hmem).1
  rw [hnone] at hsome
  cases hsome

/-- **The bound of a place binds whoever acts, wherever the entity lies**
(statement 63 of `sketch/access-resolution/plan.md`, section 1). A request
on an entity is allowed only where the bound of each place whose bound
applies to it allows the entity. Such a place is one that the entity
names, or one that the record of such a place gives. -/
theorem AllowsEntityBounded.placeAllows
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity)
    (hmem : place ∈ dir.entityPlaces kinds entityKind entity)
    (hbound : limits.bound place = some policy) :
    policy.AllowsEntity message acting entity :=
  ((allowsEntityBounded_iff.mp h).2.1 place hmem).2 policy hbound

/-- **The bound of a place above binds as well.** A request on an entity
that names a place is allowed only where the bound of each place that the
record of that place gives allows the entity. -/
theorem AllowsEntityBounded.aboveAllows {named : Actor}
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity)
    (hnamed : named ∈ kinds.places entityKind entity) (hscope : dir.scope named = some scope)
    (hmem : place ∈ kinds.placesOf scope) (hbound : limits.bound place = some policy) :
    policy.AllowsEntity message acting entity :=
  h.placeAllows (mem_entityPlaces_of_above hnamed hscope hmem) hbound

/-- **The bound of a user binds every request that the user makes**,
whatever the context names and whatever the entity is. -/
theorem AllowsEntityBounded.userAllows
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity)
    (hbound : limits.bound who.user = some policy) :
    policy.AllowsEntity message acting entity :=
  (allowsEntityBounded_iff.mp h).2.2.1 policy hbound

/-- **Where a member of staff acts as the user, the member's bound applies
as well**, and a member with no record is refused. -/
theorem AllowsEntityBounded.staffAllows {member : Actor}
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity)
    (hstaff : who.staff = some member) :
    (dir.scope member).isSome ∧ ∀ policy, limits.bound member = some policy →
      policy.AllowsEntity message acting entity :=
  (allowsEntityBounded_iff.mp h).2.2.2.1 member hstaff

/-- **Every request that is made with a bounded credential must be allowed
by that bound.** -/
theorem AllowsEntityBounded.credentialAllows
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity)
    (hcredential : who.credential = some parts) :
    ∃ part ∈ parts, kinds.LiesIn (dir.completed context) entityKind entity part.1 ∧
      part.2.AllowsEntity message acting entity :=
  (allowsEntityBounded_iff.mp h).2.2.2.2 parts hcredential

/--
**A credential whose every part is scoped to one place reads nothing
outside that place.** Where each part of the bound gives a carried kind one
id, every entity that a request made with the credential is allowed on
carries the kind with that id. So it reads no entity of a kind that does
not carry that kind.
-/
theorem AllowsEntityBounded.carries_of_credential {pair : String × Value} {field : String}
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity)
    (hcredential : who.credential = some parts) (hall : ∀ part ∈ parts, pair ∈ part.1)
    (hcarried : (kinds.kind pair.1).map Kind.sort = some (.carried field)) :
    kinds.carriedId entityKind entity pair.1 = some pair.2 := by
  obtain ⟨part, hpart, hlies, _⟩ := h.credentialAllows hcredential
  have hgives := hlies pair (hall part hpart)
  unfold Kinds.Gives at hgives
  simpa only [hcarried] using hgives

/-- **A bound of a credential with no part refuses every request.** -/
theorem not_allowsEntityBounded_of_no_part (hcredential : who.credential = some []) :
    ¬ dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity := by
  intro h
  obtain ⟨_, hpart, _⟩ := h.credentialAllows hcredential
  cases hpart

/-- **A bound that cannot be defined refuses**, for a place. No request is
allowed on an entity where the bound of a place whose bound applies to it
is the policy that grants nothing. -/
theorem not_allowsEntityBounded_of_place_nothing
    (hmem : place ∈ dir.entityPlaces kinds entityKind entity)
    (hbound : limits.bound place = some Policy.nothing) :
    ¬ dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity :=
  fun h => Policy.not_allowsEntity_nothing (h.placeAllows hmem hbound)

/-- **A bound that cannot be defined refuses**, for a user. No request of a
user is allowed on an entity where the user's bound is the policy that
grants nothing. -/
theorem not_allowsEntityBounded_of_user_nothing
    (hbound : limits.bound who.user = some Policy.nothing) :
    ¬ dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity :=
  fun h => Policy.not_allowsEntity_nothing (h.userAllows hbound)

/--
**Without a bound, the answer is the rule's, where each place has a
record.** Where the message is not on the guard list, no record names a
bound, no member of staff acts as the user and the credential carries no
bound, a request on an entity is allowed exactly when the rule in the
context allows it and each place whose bound would apply has a record:
each place that the entity names, and each place that the records of those
places give.
-/
theorem allowsEntityBounded_iff_of_no_bound (hguard : ¬ limits.guard.Permits message)
    (hnone : ∀ actor, limits.bound actor = none) (hstaff : who.staff = none)
    (hcredential : who.credential = none) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting entity ↔
      dir.AllowsEntityIn kinds owned who.user context entityKind message acting entity ∧
        ∀ place ∈ dir.entityPlaces kinds entityKind entity, (dir.scope place).isSome := by
  rw [allowsEntityBounded_iff, guarded_of_not_permits hguard]
  simp only [hnone, hstaff, hcredential, reduceCtorEq, false_imp_iff, implies_true, and_true]

/-! ### The bound of a credential, pinned and merged -/

/--
**The bound of a credential for a kind of entity, pinned and merged**: the
merge of the policy of each part, pinned with the ids of the part's scope.
It is the same for every entity of the kind.
-/
def credentialPinnedEntity (kinds : Kinds) (entityKind : EntityKind)
    (parts : List (Scope × Policy)) : Policy :=
  Policy.merge (parts.map fun part => part.2.pinnedEntity kinds entityKind part.1)

/--
**Pinned and merged, the bound of a credential answers as it does one
request at a time.** The system values say which chosen kinds the context
gives, the completed context gives each kind one id at most, the facts
about the request state no ownership field, and no part's scope gives a
kind the id `*`.
-/
theorem allowsEntity_credentialPinnedEntity {completed : Scope}
    (hplaced : kinds.PlacedChosen completed acting) (hone : OneEach completed)
    (hfields : kinds.StatesNoField entityKind acting)
    (hstar : ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star) :
    (credentialPinnedEntity kinds entityKind parts).AllowsEntity message acting entity ↔
      (credentialBound (kinds.LiesIn completed entityKind entity) parts).AllowsEntity message
        acting entity := by
  unfold credentialPinnedEntity
  rw [allowsEntity_credentialBound, Policy.allowsEntity_merge]
  constructor
  · rintro ⟨policy, hmem, hallows⟩
    obtain ⟨part, hpart, rfl⟩ := List.mem_map.mp hmem
    exact ⟨part, hpart,
      (Policy.allowsEntity_pinnedEntity hplaced hone hfields (hstar part hpart)).mp hallows⟩
  · rintro ⟨part, hpart, hlies, hallows⟩
    exact ⟨_, List.mem_map.mpr ⟨part, hpart, rfl⟩,
      (Policy.allowsEntity_pinnedEntity hplaced hone hfields (hstar part hpart)).mpr
        ⟨hlies, hallows⟩⟩

/-- The bound of a credential for a message that names no entity, pinned
and merged. It is the same for every message and for every context. -/
def credentialPinnedMessage (parts : List (Scope × Policy)) : Policy :=
  Policy.merge (parts.map fun part => part.2.pinnedMessage part.1)

/--
**The same for a message that names no entity.** The system values say
where the request is, the completed context gives each kind one id at most,
and each part's scope names only kinds of the configuration and gives none
the id `*`.
-/
theorem allowsMessage_credentialPinnedMessage {completed : Scope}
    (hplaced : kinds.Placed completed acting) (hone : OneEach completed)
    (hkinds : ∀ part ∈ parts, ∀ pair ∈ part.1, pair.1 ∈ kinds.map (·.name))
    (hstar : ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star) :
    (credentialPinnedMessage parts).AllowsMessage message acting ↔
      (credentialBound (MessageLiesIn completed) parts).AllowsMessage message acting := by
  unfold credentialPinnedMessage
  rw [allowsMessage_credentialBound, Policy.allowsMessage_merge]
  constructor
  · rintro ⟨policy, hmem, hallows⟩
    obtain ⟨part, hpart, rfl⟩ := List.mem_map.mp hmem
    exact ⟨part, hpart, (Policy.allowsMessage_pinnedMessage hplaced hone (hkinds part hpart)
      (hstar part hpart)).mp hallows⟩
  · rintro ⟨part, hpart, hlies, hallows⟩
    exact ⟨_, List.mem_map.mpr ⟨part, hpart, rfl⟩,
      (Policy.allowsMessage_pinnedMessage hplaced hone (hkinds part hpart)
        (hstar part hpart)).mpr ⟨hlies, hallows⟩⟩

/-! ### With the pinned policy of the reach -/

/--
**With bounds, the pinned policy of the reach still answers for an
entity**, with the policies that are asked under the guard list, and with
the bounds that apply to the entity. The system values say which chosen
kinds the context gives, the facts about the request state no ownership
field, and no scope that an actor is held in gives a kind the id `*`.
-/
theorem allowsEntityBounded_iff_pinnedEntity
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ((dir.pinnedEntity kinds (dir.guarded limits.guard owned who.user message) who.user
          entityKind).bounded
            (dir.entityBounds kinds limits who context entityKind entity)).AllowsEntity
          message acting entity := by
  unfold AllowsEntityBounded
  rw [allowsEntityIn_iff_pinnedEntity hplaced hfields hstar, Policy.allowsEntity_bounded_iff,
    and_assoc]

/-! ## Operations and lists -/

/--
**What each operation checks, with the guard list and the bounds.** A load
checks one entity. A remove, a create and an update are refused where the
request is barred from writing the kind of entity. Otherwise a remove and a
create check one entity, and an update checks the stored entity and the
updated entity, each with the policies in force for it and the bounds that
apply to it.
-/
def AllowsOperationBounded (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (message acting : Query) : EntityOperation → Prop
  | .load stored =>
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting stored
  | .remove stored =>
    ¬ who.Barred entityKind ∧
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting stored
  | .create created =>
    ¬ who.Barred entityKind ∧
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting created
  | .update stored updated =>
    ¬ who.Barred entityKind ∧
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting stored ∧
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting updated

/-- Whether an operation is allowed, with the guard list and the bounds,
can be computed. -/
instance decidableAllowsOperationBounded (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (who : Identification) (context : Scope)
    (entityKind : EntityKind) (message acting : Query) (operation : EntityOperation) :
    Decidable (dir.AllowsOperationBounded kinds owned limits who context entityKind message
      acting operation) := by
  cases operation <;> unfold AllowsOperationBounded <;> infer_instance

/-- **The guard list and the bounds only take away**, for an operation. -/
theorem AllowsOperationBounded.allowsOperationIn
    (h : dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
      operation) :
    dir.AllowsOperationIn kinds owned who.user context entityKind message acting operation := by
  cases operation with
  | load stored => exact AllowsEntityBounded.allowsEntityIn h
  | remove stored => exact AllowsEntityBounded.allowsEntityIn h.2
  | create created => exact AllowsEntityBounded.allowsEntityIn h.2
  | update stored updated =>
    exact ⟨AllowsEntityBounded.allowsEntityIn h.2.1, AllowsEntityBounded.allowsEntityIn h.2.2⟩

/--
**No request made with a bounded credential writes a kind of entity on the
configuration's list, whatever its bound says.** A remove, a create and an
update of such a kind are refused.
-/
theorem not_allowsOperationBounded_of_barred (hbarred : who.Barred entityKind)
    (hwrite : ∀ stored, operation ≠ .load stored) :
    ¬ dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
      operation := by
  cases operation with
  | load stored => exact absurd rfl (hwrite stored)
  | remove stored => exact fun h => h.1 hbarred
  | create created => exact fun h => h.1 hbarred
  | update stored updated => exact fun h => h.1 hbarred

/-- A request that is not barred from writing the kind is checked one
entity at a time, as a load is. -/
theorem allowsOperationBounded_iff_of_not_barred (hfree : ¬ who.Barred entityKind) :
    dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
        operation ↔
      match operation with
      | .load stored | .remove stored | .create stored =>
        dir.AllowsEntityBounded kinds owned limits who context entityKind message acting stored
      | .update stored updated =>
        dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
            stored ∧
          dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
            updated := by
  cases operation <;> simp [AllowsOperationBounded, hfree]

/--
**A list, with the guard list and the bounds.** Each entity is checked as a
load, with the policies in force for that entity and the bounds that apply
to it.
-/
def visibleBounded (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (load acting : Query) (entities : List Query) : List Query :=
  entities.filter fun entity =>
    decide (dir.AllowsEntityBounded kinds owned limits who context entityKind load acting entity)

/-- An entity is in the list exactly when it was among the entities and its
load is allowed, with the guard list and the bounds. -/
theorem mem_visibleBounded :
    entity ∈ dir.visibleBounded kinds owned limits who context entityKind load acting
        entities ↔
      entity ∈ entities ∧
        dir.AllowsEntityBounded kinds owned limits who context entityKind load acting
          entity := by
  unfold visibleBounded
  rw [List.mem_filter, decide_eq_true_iff]

/-- **The guard list and the bounds only take entities out of a list.** -/
theorem mem_visibleIn_of_mem_visibleBounded
    (hmem : entity ∈ dir.visibleBounded kinds owned limits who context entityKind load acting
      entities) :
    entity ∈ dir.visibleIn kinds owned who.user context entityKind load acting entities :=
  let ⟨hentity, hallows⟩ := mem_visibleBounded.mp hmem
  mem_visibleIn.mpr ⟨hentity, hallows.allowsEntityIn⟩

/-! ## A message that names no entity, with the guard list and the bounds -/

/--
**A message that names no entity and carries an identification.** It is
allowed when the rule in the context allows it, with the guard list, and
every bound that applies allows the message.
-/
def AllowsMessageBounded (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (message acting : Query) :
    Prop :=
  dir.AllowsMessageIn kinds (dir.guarded limits.guard owned who.user message) who.user context
      message acting ∧
    ∀ bound ∈ dir.messageBounds kinds limits who context, bound.AllowsMessage message acting

/-- Whether such a message is allowed can be computed. -/
instance decidableAllowsMessageBounded (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (who : Identification) (context : Scope)
    (message acting : Query) :
    Decidable (dir.AllowsMessageBounded kinds owned limits who context message acting) := by
  unfold AllowsMessageBounded
  infer_instance

/--
**The rule with bounds, in full, for a message that names no entity.** It
is allowed exactly when all of these hold.

- The rule in the context allows it, with the guard list.
- Each place that the completed context gives has a record. Where the
  message lies in the scope of that place, the bound that the place's
  record names allows the message.
- The bound that the acting user's record names allows the message.
- Where a member of staff acts as the user, the member has a record, and
  the bound that it names allows the message.
- Where the credential carries a bound, the message lies in the scope of
  one of its parts, and the policy of that part allows the message.
-/
theorem allowsMessageBounded_iff :
    dir.AllowsMessageBounded kinds owned limits who context message acting ↔
      dir.AllowsMessageIn kinds (dir.guarded limits.guard owned who.user message) who.user
          context message acting ∧
        (∀ place ∈ kinds.placesOf (dir.completedFor who.user context),
          ∃ scope, dir.scope place = some scope ∧
            (MessageLiesIn (dir.completedFor who.user context) scope →
              ∀ policy, limits.bound place = some policy →
                policy.AllowsMessage message acting)) ∧
        (∀ policy, limits.bound who.user = some policy →
          policy.AllowsMessage message acting) ∧
        (∀ member, who.staff = some member → (dir.scope member).isSome ∧
          ∀ policy, limits.bound member = some policy →
            policy.AllowsMessage message acting) ∧
        (∀ parts, who.credential = some parts → ∃ part ∈ parts,
          MessageLiesIn (dir.completedFor who.user context) part.1 ∧
            part.2.AllowsMessage message acting) := by
  unfold AllowsMessageBounded messageBounds
  rw [forall_boundsFor_iff Policy.not_allowsMessage_nothing]
  simp only [allowsMessage_credentialBound]

/--
**With bounds, a message is still the message check of one policy, beside
the condition on its own ids**: the policy in force, with the bounds that
apply (`Policy.bounded`).
-/
theorem allowsMessageBounded_iff_bounded :
    dir.AllowsMessageBounded kinds owned limits who context message acting ↔
      kinds.Repeats (sentFor who.user context) message ∧
        ((dir.policyInForceMessage (dir.guarded limits.guard owned who.user message) who.user
          context).bounded (dir.messageBounds kinds limits who context)).AllowsMessage
            message acting := by
  unfold AllowsMessageBounded
  rw [allowsMessageIn_iff, Policy.allowsMessage_bounded_iff, and_assoc]

/-- **The guard list and the bounds only take away**, for a message. -/
theorem AllowsMessageBounded.allowsMessageIn
    (h : dir.AllowsMessageBounded kinds owned limits who context message acting) :
    dir.AllowsMessageIn kinds owned who.user context message acting :=
  h.1.of_guarded

/-- **The bound of a place binds whoever acts**, for a message. A message
that lies in the scope of a place which the completed context gives is
allowed only where the bound of that place allows it. -/
theorem AllowsMessageBounded.placeAllows
    (h : dir.AllowsMessageBounded kinds owned limits who context message acting)
    (hmem : place ∈ kinds.placesOf (dir.completedFor who.user context))
    (hscope : dir.scope place = some scope)
    (hlies : MessageLiesIn (dir.completedFor who.user context) scope)
    (hbound : limits.bound place = some policy) :
    policy.AllowsMessage message acting := by
  obtain ⟨found, hfound, himp⟩ := (allowsMessageBounded_iff.mp h).2.1 place hmem
  rw [hscope] at hfound
  cases hfound
  exact himp hlies policy hbound

/-- **The bound of a user binds every message that the user sends**,
whatever the context names. -/
theorem AllowsMessageBounded.userAllows
    (h : dir.AllowsMessageBounded kinds owned limits who context message acting)
    (hbound : limits.bound who.user = some policy) :
    policy.AllowsMessage message acting :=
  (allowsMessageBounded_iff.mp h).2.2.1 policy hbound

/-- Where a member of staff acts as the user, the member's bound applies to
a message as well, and a member with no record is refused. -/
theorem AllowsMessageBounded.staffAllows {member : Actor}
    (h : dir.AllowsMessageBounded kinds owned limits who context message acting)
    (hstaff : who.staff = some member) :
    (dir.scope member).isSome ∧ ∀ policy, limits.bound member = some policy →
      policy.AllowsMessage message acting :=
  (allowsMessageBounded_iff.mp h).2.2.2.1 member hstaff

/-- Every message that is sent with a bounded credential must be allowed by
that bound. -/
theorem AllowsMessageBounded.credentialAllows
    (h : dir.AllowsMessageBounded kinds owned limits who context message acting)
    (hcredential : who.credential = some parts) :
    ∃ part ∈ parts, MessageLiesIn (dir.completedFor who.user context) part.1 ∧
      part.2.AllowsMessage message acting :=
  (allowsMessageBounded_iff.mp h).2.2.2.2 parts hcredential

/--
**A message on the guard list is granted only by a policy that is held
everywhere.** Where it is allowed, the policy of an actor that the user's
reach holds in the empty scope allows it.
-/
theorem AllowsMessageBounded.heldIn_nil_of_permits
    (h : dir.AllowsMessageBounded kinds owned limits who context message acting)
    (hpermits : limits.guard.Permits message) :
    ∃ actor, HeldIn dir who.user actor [] ∧ (owned actor).AllowsMessage message acting :=
  ((allowsMessageIn_guarded_of_permits hpermits).mp h.1).2

/-- The same for a request on an entity whose message is on the guard
list. -/
theorem AllowsEntityBounded.heldIn_nil_of_permits
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity)
    (hpermits : limits.guard.Permits message) :
    ∃ actor, HeldIn dir who.user actor [] ∧
      (owned actor).AllowsEntity message acting entity :=
  ((allowsEntityIn_guarded_of_permits hpermits).mp h.1).2

/-- **A place with no record refuses a message.** No message is allowed in
a context whose completed context gives a place which has no record. -/
theorem not_allowsMessageBounded_of_no_record
    (hmem : place ∈ kinds.placesOf (dir.completedFor who.user context))
    (hnone : dir.scope place = none) :
    ¬ dir.AllowsMessageBounded kinds owned limits who context message acting := by
  intro h
  obtain ⟨scope, hscope, _⟩ := (allowsMessageBounded_iff.mp h).2.1 place hmem
  rw [hnone] at hscope
  cases hscope

/-- **A context that is not consistent gives no place.** Its completed
context gives the kind `user` alone. -/
theorem placesOf_completedFor_of_not_consistent (hnot : ¬ dir.Consistent context) :
    kinds.placesOf (dir.completedFor user context) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hmem =>
    let ⟨hne, _, hpair⟩ := Kinds.mem_placesOf.mp hmem
    hne (fst_of_mem_completedFor hnot hpair)

/--
**In a context that is not consistent, no bound of a place applies to a
message.** The message is allowed exactly when the rule allows it, with the
guard list, and the bound of the acting user, the bound of the member of
staff and the bound of the credential allow it.
-/
theorem allowsMessageBounded_iff_of_not_consistent (hnot : ¬ dir.Consistent context) :
    dir.AllowsMessageBounded kinds owned limits who context message acting ↔
      dir.AllowsMessageIn kinds (dir.guarded limits.guard owned who.user message) who.user
          context message acting ∧
        (∀ policy, limits.bound who.user = some policy →
          policy.AllowsMessage message acting) ∧
        (∀ member, who.staff = some member → (dir.scope member).isSome ∧
          ∀ policy, limits.bound member = some policy →
            policy.AllowsMessage message acting) ∧
        (∀ parts, who.credential = some parts → ∃ part ∈ parts,
          MessageLiesIn (dir.completedFor who.user context) part.1 ∧
            part.2.AllowsMessage message acting) := by
  rw [allowsMessageBounded_iff, placesOf_completedFor_of_not_consistent hnot]
  simp only [List.not_mem_nil, false_imp_iff, implies_true, true_and]

/--
**With bounds, the pinned policy of the reach still answers for a
message**, with the policies that are asked under the guard list, and with
the bounds that apply. The system values say where the request is, and each
scope that an actor is held in names only kinds of the configuration and
gives none the id `*`.
-/
theorem allowsMessageBounded_iff_pinnedMessage
    (hplaced : kinds.Placed (dir.completedFor who.user context) acting)
    (hkinds : ∀ actor scope, HeldIn dir who.user actor scope →
      ∀ pair ∈ scope, pair.1 ∈ kinds.map (·.name))
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star) :
    dir.AllowsMessageBounded kinds owned limits who context message acting ↔
      kinds.Repeats (sentFor who.user context) message ∧
        ((dir.pinnedMessage (dir.guarded limits.guard owned who.user message) who.user).bounded
          (dir.messageBounds kinds limits who context)).AllowsMessage message acting := by
  unfold AllowsMessageBounded
  rw [allowsMessageIn_iff_pinnedMessage hplaced hkinds hstar, Policy.allowsMessage_bounded_iff,
    and_assoc]

/-! ## Where a request comes from -/

/--
**A request on an entity, from wherever it comes.** One that carries an
identification is checked by the rule, with the guard list and the bounds.
The system's own is checked against the policy that the configuration gives
the system, and against nothing else. One with no identification that
arrived from outside is refused. The operation is checked as it is given: a
save is filled first, and more is asked of what it would store
(`Directory.AllowsSaveFrom`).
-/
def AllowsOperationFrom (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (context : Scope) (entityKind : EntityKind) (message acting : Query)
    (operation : EntityOperation) : Origin → Prop
  | .identified who =>
    dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
      operation
  | .system => limits.system.AllowsOperation message acting operation
  | .outside => False

/-- Whether a request on an entity is allowed can be computed, from
wherever it comes. -/
instance decidableAllowsOperationFrom (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (context : Scope) (entityKind : EntityKind)
    (message acting : Query) (operation : EntityOperation) (origin : Origin) :
    Decidable (dir.AllowsOperationFrom kinds owned limits context entityKind message acting
      operation origin) := by
  cases origin <;> unfold AllowsOperationFrom <;> infer_instance

/-- **A message that names no entity, from wherever it comes.** -/
def AllowsMessageFrom (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (context : Scope) (message acting : Query) : Origin → Prop
  | .identified who => dir.AllowsMessageBounded kinds owned limits who context message acting
  | .system => limits.system.AllowsMessage message acting
  | .outside => False

/-- Whether a message is allowed can be computed, from wherever it
comes. -/
instance decidableAllowsMessageFrom (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (context : Scope) (message acting : Query)
    (origin : Origin) :
    Decidable (dir.AllowsMessageFrom kinds owned limits context message acting origin) := by
  cases origin <;> unfold AllowsMessageFrom <;> infer_instance

/--
**The system's own request, on an operation as it is given, is checked
against the system's policy and against no bound.** Its answer reads no
record, no membership, no context and no list of the configuration.
-/
theorem allowsOperationFrom_system :
    dir.AllowsOperationFrom kinds owned limits context entityKind message acting operation
        .system ↔
      limits.system.AllowsOperation message acting operation :=
  Iff.rfl

/-- The same for the system's own message that names no entity. -/
theorem allowsMessageFrom_system :
    dir.AllowsMessageFrom kinds owned limits context message acting .system ↔
      limits.system.AllowsMessage message acting :=
  Iff.rfl

/-- **A request with no identification that arrived from outside is
refused.** -/
theorem not_allowsOperationFrom_outside :
    ¬ dir.AllowsOperationFrom kinds owned limits context entityKind message acting operation
      .outside :=
  fun h => h

/-- The same for a message that names no entity. -/
theorem not_allowsMessageFrom_outside :
    ¬ dir.AllowsMessageFrom kinds owned limits context message acting .outside :=
  fun h => h

/-! ## An actor whose id is the text `*` -/

/-- **A user whose id is the text `*` is allowed nothing** (statement 56 of
`sketch/access-resolution/plan.md`, section 1), with the guard list and the
bounds as without them, in a directory with no actor of that id. No request
of such a user on an entity is allowed. -/
theorem StarFree.not_allowsEntityBounded_of_user_star (hfree : dir.StarFree)
    (hid : who.user.id = star) :
    ¬ dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity :=
  fun h => hfree.not_allowsEntityIn_of_user_star hid h.allowsEntityIn

/-- No operation of such a user is allowed, in such a directory. -/
theorem StarFree.not_allowsOperationBounded_of_user_star (hfree : dir.StarFree)
    (hid : who.user.id = star) :
    ¬ dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
      operation :=
  fun h => hfree.not_allowsOperationIn_of_user_star hid h.allowsOperationIn

/-- A list is empty for such a user, in such a directory. -/
theorem StarFree.visibleBounded_eq_nil_of_user_star (hfree : dir.StarFree)
    (hid : who.user.id = star) :
    dir.visibleBounded kinds owned limits who context entityKind load acting entities = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hmem =>
    hfree.not_allowsEntityBounded_of_user_star hid (mem_visibleBounded.mp hmem).2

/-- No message of such a user that names no entity is allowed, in such a
directory. -/
theorem StarFree.not_allowsMessageBounded_of_user_star (hfree : dir.StarFree)
    (hid : who.user.id = star) :
    ¬ dir.AllowsMessageBounded kinds owned limits who context message acting :=
  fun h => hfree.not_allowsMessageIn_of_user_star hid h.allowsMessageIn

/-- **A member of staff whose id is the text `*` acts as no user**, in such
a directory: no request on an entity is allowed where such a member acts as
the user. -/
theorem StarFree.not_allowsEntityBounded_of_staff_star {member : Actor} (hfree : dir.StarFree)
    (hstaff : who.staff = some member) (hid : member.id = star) :
    ¬ dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity := by
  intro h
  have hsome := (h.staffAllows hstaff).1
  rw [hfree.scope_eq_none hid] at hsome
  cases hsome

/-- The same for a message that names no entity. -/
theorem StarFree.not_allowsMessageBounded_of_staff_star {member : Actor}
    (hfree : dir.StarFree) (hstaff : who.staff = some member) (hid : member.id = star) :
    ¬ dir.AllowsMessageBounded kinds owned limits who context message acting := by
  intro h
  have hsome := (h.staffAllows hstaff).1
  rw [hfree.scope_eq_none hid] at hsome
  cases hsome

/-- **An entity that names a place whose id is the text `*` is refused,
whoever acts**, in such a directory: a place with no record refuses. So is
an entity where the record of a place that it names gives such a place. -/
theorem StarFree.not_allowsEntityBounded_of_place_star (hfree : dir.StarFree)
    (hmem : place ∈ dir.entityPlaces kinds entityKind entity) (hid : place.id = star) :
    ¬ dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity :=
  not_allowsEntityBounded_of_no_record hmem (hfree.scope_eq_none hid)

/-- **No completed context gives a place whose id is the text `*`**, in
such a directory. A context that names an actor of that id is not
consistent, and its completed context gives the kind `user` alone. So the
bound of no such place is asked for a message that names no entity. -/
theorem StarFree.ne_star_of_mem_placesOf (hfree : dir.StarFree)
    (hmem : place ∈ kinds.placesOf (dir.completedFor user context)) : place.id ≠ star := by
  obtain ⟨hkind, -, hpair⟩ := Kinds.mem_placesOf.mp hmem
  unfold completedFor at hpair
  split at hpair
  · exact hfree.ne_star_of_mem_completed hpair hkind
  · rcases List.mem_append.mp hpair with hin | hlast
    · exact hfree.ne_star_of_mem_completed hin hkind
    · exact absurd (congrArg Prod.fst (List.mem_singleton.mp hlast)) hkind

/-! ## More memberships, and a kept copy -/

/-- The bounds that apply to an entity read no membership. -/
theorem entityBounds_withMemberships :
    (dir.withMemberships copy).entityBounds kinds limits who context entityKind entity =
      dir.entityBounds kinds limits who context entityKind entity :=
  rfl

/-- The bounds that apply to a message read no membership. -/
theorem messageBounds_withMemberships :
    (dir.withMemberships copy).messageBounds kinds limits who context =
      dir.messageBounds kinds limits who context :=
  rfl

/-- **A kept copy that covers the reach gives the same answer for an
entity, with the guard list and the bounds.** -/
theorem allowsEntityBounded_withMemberships (hcovers : Covers dir who.user copy) :
    (dir.withMemberships copy).AllowsEntityBounded kinds owned limits who context entityKind
        message acting entity ↔
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
        entity := by
  unfold AllowsEntityBounded
  rw [guarded_withMemberships hcovers, allowsEntityIn_withMemberships hcovers,
    entityBounds_withMemberships]

/-- The same for an operation. -/
theorem allowsOperationBounded_withMemberships (hcovers : Covers dir who.user copy) :
    (dir.withMemberships copy).AllowsOperationBounded kinds owned limits who context entityKind
        message acting operation ↔
      dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
        operation := by
  cases operation <;>
    simp only [AllowsOperationBounded, allowsEntityBounded_withMemberships hcovers]

/-- The same for a message that names no entity. -/
theorem allowsMessageBounded_withMemberships (hcovers : Covers dir who.user copy) :
    (dir.withMemberships copy).AllowsMessageBounded kinds owned limits who context message
        acting ↔
      dir.AllowsMessageBounded kinds owned limits who context message acting := by
  unfold AllowsMessageBounded
  rw [guarded_withMemberships hcovers, allowsMessageIn_withMemberships hcovers,
    messageBounds_withMemberships]

/--
**Naming more in a context never allows, with the guard list and the
bounds, an entity that was refused** (statement 2 of contexts.md section 6,
with bounds). The context that names more is consistent, and gives a chosen
kind no more.
-/
theorem AllowsEntityBounded.of_more {more : Scope} (hconsistent : dir.Consistent more)
    (hsub : ∀ pair ∈ context, pair ∈ more)
    (hchosen : ∀ pair ∈ dir.completed more, (kinds.kind pair.1).map Kind.sort = some .chosen →
      pair ∈ dir.completed context)
    (h : dir.AllowsEntityBounded kinds owned limits who more entityKind message acting
      entity) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity := by
  rw [allowsEntityBounded_iff] at h ⊢
  obtain ⟨hrule, hplaces, huser, hstaff, hcredential⟩ := h
  refine ⟨hrule.of_more hconsistent hsub hchosen, hplaces, huser, hstaff, ?_⟩
  intro parts hparts
  obtain ⟨part, hpart, hlies, hallows⟩ := hcredential parts hparts
  exact ⟨part, hpart, hlies.of_chosen fun pair _ hsort hmem => hchosen pair hmem hsort,
    hallows⟩

/-- Naming more in a context never allows, with the guard list and the
bounds, an operation that was refused. The context that names more is
consistent, and gives a chosen kind no more. -/
theorem AllowsOperationBounded.of_more {more : Scope} (hconsistent : dir.Consistent more)
    (hsub : ∀ pair ∈ context, pair ∈ more)
    (hchosen : ∀ pair ∈ dir.completed more, (kinds.kind pair.1).map Kind.sort = some .chosen →
      pair ∈ dir.completed context)
    (h : dir.AllowsOperationBounded kinds owned limits who more entityKind message acting
      operation) :
    dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
      operation := by
  cases operation with
  | load stored => exact AllowsEntityBounded.of_more hconsistent hsub hchosen h
  | remove stored => exact ⟨h.1, AllowsEntityBounded.of_more hconsistent hsub hchosen h.2⟩
  | create created => exact ⟨h.1, AllowsEntityBounded.of_more hconsistent hsub hchosen h.2⟩
  | update stored updated =>
    exact ⟨h.1, AllowsEntityBounded.of_more hconsistent hsub hchosen h.2.1,
      AllowsEntityBounded.of_more hconsistent hsub hchosen h.2.2⟩

/--
**A new membership never takes an entity away, with the guard list and the
bounds.** With the same records and more memberships, a request on an
entity that was allowed is still allowed.
-/
theorem AllowsEntityBounded.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity) :
    wider.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity := by
  obtain ⟨hin, hbounds⟩ := h
  obtain ⟨hwithin, actor, hforce, himp, hallows⟩ := allowsEntityIn_guarded_iff.mp hin
  refine ⟨allowsEntityIn_guarded_iff.mpr ⟨?_, actor, hforce.mono hscope hmore,
    fun hpermits => (himp hpermits).mono hscope hmore, hallows⟩, ?_⟩
  · rw [eq_withMemberships hscope]
    exact hwithin
  · rw [eq_withMemberships hscope]
    exact hbounds

/-- The same for a message that names no entity. -/
theorem AllowsMessageBounded.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : dir.AllowsMessageBounded kinds owned limits who context message acting) :
    wider.AllowsMessageBounded kinds owned limits who context message acting := by
  obtain ⟨hin, hbounds⟩ := h
  obtain ⟨hrepeats, actor, hforce, himp, hallows⟩ := allowsMessageIn_guarded_iff.mp hin
  refine ⟨allowsMessageIn_guarded_iff.mpr ⟨hrepeats, actor, hforce.mono hscope hmore,
    fun hpermits => (himp hpermits).mono hscope hmore, hallows⟩, ?_⟩
  rw [eq_withMemberships hscope]
  exact hbounds

/-- The same for an operation. -/
theorem AllowsOperationBounded.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
      operation) :
    wider.AllowsOperationBounded kinds owned limits who context entityKind message acting
      operation := by
  cases operation with
  | load stored => exact AllowsEntityBounded.mono hscope hmore h
  | remove stored => exact ⟨h.1, AllowsEntityBounded.mono hscope hmore h.2⟩
  | create created => exact ⟨h.1, AllowsEntityBounded.mono hscope hmore h.2⟩
  | update stored updated =>
    exact ⟨h.1, AllowsEntityBounded.mono hscope hmore h.2.1,
      AllowsEntityBounded.mono hscope hmore h.2.2⟩

/-- A new membership never takes an entity out of a list, with the guard
list and the bounds. -/
theorem mem_visibleBounded_mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (hmem : entity ∈ dir.visibleBounded kinds owned limits who context entityKind load acting
      entities) :
    entity ∈ wider.visibleBounded kinds owned limits who context entityKind load acting
      entities :=
  let ⟨hentity, hallows⟩ := mem_visibleBounded.mp hmem
  mem_visibleBounded.mpr ⟨hentity, hallows.mono hscope hmore⟩

/-- **A kept copy that covers the reach gives the same list, with the guard
list and the bounds.** -/
theorem visibleBounded_withMemberships (hcovers : Covers dir who.user copy) :
    (dir.withMemberships copy).visibleBounded kinds owned limits who context entityKind load
        acting entities =
      dir.visibleBounded kinds owned limits who context entityKind load acting entities := by
  unfold visibleBounded
  apply List.filter_congr
  intro entity _
  rw [decide_eq_decide]
  exact allowsEntityBounded_withMemberships hcovers

/-! ## What can be defined -/

/-- With the guard list, the policy that is asked of an actor can be
defined where the actor's own can. -/
theorem definable_guarded (hall : ∀ actor, (owned actor).Definable) (actor : Actor) :
    (dir.guarded guard owned user message actor).Definable := by
  unfold guarded
  split
  · exact Policy.definable_nothing
  · exact hall actor

/--
**The one policy that answers for an entity can be defined** where the
policy of each actor can, each bound that a record names can, and the
policy of each part of the credential's bound can.
-/
theorem definable_bounded_policyInForce (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable) :
    ((dir.policyInForce kinds (dir.guarded limits.guard owned who.user message) who.user
      context entityKind entity).bounded
        (dir.entityBounds kinds limits who context entityKind entity)).Definable :=
  (definable_policyInForce (definable_guarded hall)).bounded
    (definable_boundsFor hbound hparts)

/-- The same for the one policy that answers for a message that names no
entity. -/
theorem definable_bounded_policyInForceMessage (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable) :
    ((dir.policyInForceMessage (dir.guarded limits.guard owned who.user message) who.user
      context).bounded (dir.messageBounds kinds limits who context)).Definable :=
  Policy.Definable.bounded
    (Policy.definable_ofActors fun actor _ => definable_guarded hall actor)
    (definable_boundsFor hbound hparts)

/-! ## The bounds of a place, among the scopes that records give -/

/-- The scope that a record gives its actor gives the actor's own kind the
actor's id, where that kind is carried. -/
theorem _root_.SenecaAccess.Kinds.own_mem_scope {record : List (String × Value)}
    {given : Scope} {field : String} (hscope : kinds.scope actor record = some given)
    (hcarried : (kinds.kind actor.kind).map Kind.sort = some (.carried field)) :
    (actor.kind, actor.id) ∈ given := by
  have hscope := Kinds.recordScope_of_scope hscope
  unfold Kinds.recordScope at hscope
  cases hkind : kinds.kind actor.kind with
  | none => simp [hkind] at hcarried
  | some own =>
    simp only [hkind, Option.map_some, Option.some.injEq] at hcarried
    simp only [hkind] at hscope
    split at hscope
    · cases hscope
      have hmem : own ∈ kinds := List.mem_of_find?_eq_some hkind
      have hname : own.name = actor.kind := by simpa using List.find?_some hkind
      refine List.mem_filterMap.mpr ⟨own, hmem, ?_⟩
      simp [Kinds.idOf, hname, hcarried]
    · cases hscope

/--
**An entity names every place whose scope it lies in.** Among the scopes
that records give, an actor of a carried kind other than `user` whose scope
an entity lies in is a place that the entity names. So the rule leaves out
no bound of a place that the entity lies in.
-/
theorem mem_places_of_liesIn_ofRecords {records : Actor → Option (List (String × Value))}
    {memberships : List (Actor × Actor)} {completed : Scope} {field : String}
    (hscope : (Directory.ofRecords kinds records memberships).scope place = some scope)
    (hcarried : (kinds.kind place.kind).map Kind.sort = some (.carried field))
    (hne : place.kind ≠ userKind)
    (hlies : kinds.LiesIn completed entityKind entity scope) :
    place ∈ kinds.places entityKind entity := by
  obtain ⟨record, _, hgiven⟩ := Option.bind_eq_some_iff.mp hscope
  have hgives := hlies _ (Kinds.own_mem_scope hgiven hcarried)
  unfold Kinds.Gives at hgives
  simp only [hcarried] at hgives
  exact Kinds.mem_places.mpr ⟨hne, hgives⟩

/-- The same for a message that names no entity: an actor of a carried
kind other than `user` whose scope the message lies in is a place that the
completed context gives. -/
theorem mem_placesOf_of_messageLiesIn_ofRecords
    {records : Actor → Option (List (String × Value))} {memberships : List (Actor × Actor)}
    {completed : Scope} {field : String}
    (hscope : (Directory.ofRecords kinds records memberships).scope place = some scope)
    (hcarried : (kinds.kind place.kind).map Kind.sort = some (.carried field))
    (hne : place.kind ≠ userKind) (hlies : MessageLiesIn completed scope) :
    place ∈ kinds.placesOf completed := by
  obtain ⟨record, _, hgiven⟩ := Option.bind_eq_some_iff.mp hscope
  exact Kinds.mem_placesOf.mpr
    ⟨hne, ⟨field, hcarried⟩, hlies _ (Kinds.own_mem_scope hgiven hcarried)⟩

end Directory

end SenecaAccess
