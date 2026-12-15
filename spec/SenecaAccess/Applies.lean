import SenecaAccess.Reach

/-!
# The policy that applies

**Each actor owns one policy.** An actor with none owns the policy that
grants nothing (`Policy.nothing`). The policy that an actor owns is its
stored policy, as it is built for the acting user (`Policy.ownedBy`). An
actor whose stored policy is not built owns the policy that grants nothing,
so one stored policy that cannot be built takes away only what it would
have granted. Whatever is stored, what an actor owns can be defined
(`Policy.definable_ownedBy`).

**The policy that applies** to a user is the merge of the policies that the
actors of the user's reach own (`Directory.applies`). It allows what the
policy of some actor of the reach allows: by the rule, for an entity, and
for a message that names no entity (`Directory.allows_applies`,
`Directory.allowsEntity_applies`, `Directory.allowsMessage_applies`).

No scope is read here. The policy that applies counts the policy of every
actor of the reach, wherever the actor is held. So it is not by itself the
answer to a request: each policy holds only in a scope that its actor is
held in, and this module does not state that.

- **The order in which the actors are found, and an actor found twice,
  change no answer** (`Policy.allows_ofActors_congr` and the four theorems
  after it).
- **A new membership never takes access away**
  (`Directory.allows_applies_mono` and the four theorems after it).
- **The policy that applies can be defined where each owned policy can**
  (`Directory.definable_applies`), and so whatever is stored
  (`Directory.definable_appliesStored`).
- **The id that fills an open value is the acting user's.**
  `Directory.appliesStored` builds the stored policy of each actor of a
  user's reach for the id of that user.
- **No policy is asked for a user whose id is the text `*`**, in a
  directory with no actor of that id. The reach of such a user holds no
  actor, so the policy that applies to it is the policy that grants nothing
  (`Directory.StarFree.applies_eq_nothing_of_user_star`).
- **A kept copy that covers the reach gives the same answers**
  (`Directory.allows_applies_withMemberships` and the four theorems after
  it), and a faithful copy covers it (`Directory.Faithful.covers`).
-/

namespace SenecaAccess

open Patrun

namespace Directory

variable {dir wider : Directory} {user actor : Actor} {scope : Scope}
variable {copy : List (Actor × Actor)}

/-- The actors of a reach, as a list. An actor that is held in two scopes
is listed twice. -/
def actors (dir : Directory) (user : Actor) : List Actor :=
  (dir.reach user).map (·.1)

/-- **The list holds exactly the actors that the user reaches.** -/
theorem mem_actors : actor ∈ dir.actors user ↔ Reaches dir user actor := by
  unfold actors Reaches
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨found, scope⟩, hmem, rfl⟩
    exact ⟨scope, mem_reach.mp hmem⟩
  · rintro ⟨scope, hheld⟩
    exact ⟨(actor, scope), mem_reach.mpr hheld, rfl⟩

/-- Whether an actor is held in a scope can be computed. -/
instance decidableHeldIn (dir : Directory) (user actor : Actor) (scope : Scope) :
    Decidable (HeldIn dir user actor scope) :=
  decidable_of_iff _ mem_reach

/-- Whether a user reaches an actor can be computed. -/
instance decidableReaches (dir : Directory) (user actor : Actor) :
    Decidable (Reaches dir user actor) :=
  decidable_of_iff _ mem_actors

/-- Whether a copy covers a reach can be computed. -/
instance decidableCovers (dir : Directory) (user : Actor) (copy : List (Actor × Actor)) :
    Decidable (Covers dir user copy) :=
  inferInstanceAs (Decidable ((∀ pair ∈ copy, pair ∈ dir.memberships) ∧
    ∀ pair ∈ dir.memberships, Reaches dir user pair.1 → pair ∈ copy))

end Directory

namespace Policy

variable {owned : Actor → Policy} {actors first second : List Actor}
variable {query message acting entity load : Query} {operation : EntityOperation}
variable {entities : List Query}

/-- **The policy that grants nothing.** An actor with no policy owns it. -/
def nothing : Policy := grant []

/-- The policy that grants nothing allows nothing. -/
theorem not_allows_nothing : ¬ nothing.Allows query :=
  Permission.not_permits_nil

/-- The policy that grants nothing allows no entity. -/
theorem not_allowsEntity_nothing : ¬ nothing.AllowsEntity message acting entity :=
  not_allowsEntity_of_grants_eq_nil rfl

/-- The policy that grants nothing can be defined. -/
theorem definable_nothing : nothing.Definable := by decide

/-- A merge allows an entity when one of its policies does. -/
theorem allowsEntity_merge {policies : List Policy} :
    (merge policies).AllowsEntity message acting entity ↔
      ∃ policy ∈ policies, policy.AllowsEntity message acting entity := by
  induction policies with
  | nil =>
    exact ⟨fun h => absurd h (not_allowsEntity_of_grants_eq_nil rfl),
      fun ⟨_, hmem, _⟩ => nomatch hmem⟩
  | cons head tail ih =>
    show head.AllowsEntity message acting entity ∨
      (merge tail).AllowsEntity message acting entity ↔ _
    rw [ih]
    simp

/-- **The policy that a list of actors gives**: the merge of the policies
that they own. -/
def ofActors (owned : Actor → Policy) (actors : List Actor) : Policy :=
  merge (actors.map owned)

/-- One of the policies that a list of actors own has a property exactly
when the policy of one of the actors has it. -/
theorem exists_mem_map_owned {holds : Policy → Prop} :
    (∃ policy ∈ actors.map owned, holds policy) ↔ ∃ actor ∈ actors, holds (owned actor) := by
  constructor
  · rintro ⟨policy, hmem, hholds⟩
    obtain ⟨actor, hactor, rfl⟩ := List.mem_map.mp hmem
    exact ⟨actor, hactor, hholds⟩
  · rintro ⟨actor, hactor, hholds⟩
    exact ⟨owned actor, List.mem_map.mpr ⟨actor, hactor, rfl⟩, hholds⟩

/-- **The policy of a list of actors allows what the policy of one of them
allows.** The answer depends on which actors are listed, and not on their
order or on how often each is listed. -/
theorem allows_ofActors :
    (ofActors owned actors).Allows query ↔ ∃ actor ∈ actors, (owned actor).Allows query :=
  allows_merge.trans exists_mem_map_owned

/-- The policy of a list of actors allows an entity when the policy of one
of them does. -/
theorem allowsEntity_ofActors :
    (ofActors owned actors).AllowsEntity message acting entity ↔
      ∃ actor ∈ actors, (owned actor).AllowsEntity message acting entity :=
  allowsEntity_merge.trans exists_mem_map_owned

/-- The policy of a list of actors allows a message that names no entity
when the policy of one of them does. -/
theorem allowsMessage_ofActors :
    (ofActors owned actors).AllowsMessage message acting ↔
      ∃ actor ∈ actors, (owned actor).AllowsMessage message acting :=
  allowsMessage_merge.trans exists_mem_map_owned

/-! ### More actors -/

/-- A list that holds more actors allows no less by the rule. -/
theorem Allows.ofActors_mono (h : (ofActors owned first).Allows query)
    (hmore : ∀ actor ∈ first, actor ∈ second) : (ofActors owned second).Allows query :=
  let ⟨actor, hmem, hallows⟩ := allows_ofActors.mp h
  allows_ofActors.mpr ⟨actor, hmore actor hmem, hallows⟩

/-- A list that holds more actors allows no fewer entities. -/
theorem AllowsEntity.ofActors_mono (h : (ofActors owned first).AllowsEntity message acting entity)
    (hmore : ∀ actor ∈ first, actor ∈ second) :
    (ofActors owned second).AllowsEntity message acting entity :=
  let ⟨actor, hmem, hallows⟩ := allowsEntity_ofActors.mp h
  allowsEntity_ofActors.mpr ⟨actor, hmore actor hmem, hallows⟩

/-! ### The order of the actors, and an actor listed twice -/

/-- **The order of the actors, and an actor listed twice, change no answer
of the rule.** Two lists that hold the same actors give policies that allow
the same queries. -/
theorem allows_ofActors_congr (hsame : ∀ actor, actor ∈ first ↔ actor ∈ second) :
    (ofActors owned first).Allows query ↔ (ofActors owned second).Allows query :=
  ⟨fun h => h.ofActors_mono fun actor => (hsame actor).mp,
    fun h => h.ofActors_mono fun actor => (hsame actor).mpr⟩

/-- **The order of the actors, and an actor listed twice, change no answer
of the entity check.** -/
theorem allowsEntity_ofActors_congr (hsame : ∀ actor, actor ∈ first ↔ actor ∈ second) :
    (ofActors owned first).AllowsEntity message acting entity ↔
      (ofActors owned second).AllowsEntity message acting entity :=
  ⟨fun h => h.ofActors_mono fun actor => (hsame actor).mp,
    fun h => h.ofActors_mono fun actor => (hsame actor).mpr⟩

/-- The order of the actors, and an actor listed twice, change no answer
for a message that names no entity. -/
theorem allowsMessage_ofActors_congr (hsame : ∀ actor, actor ∈ first ↔ actor ∈ second) :
    (ofActors owned first).AllowsMessage message acting ↔
      (ofActors owned second).AllowsMessage message acting :=
  allows_ofActors_congr hsame

/-- The order of the actors, and an actor listed twice, change no answer
for an operation. -/
theorem allowsOperation_ofActors_congr (hsame : ∀ actor, actor ∈ first ↔ actor ∈ second) :
    (ofActors owned first).AllowsOperation message acting operation ↔
      (ofActors owned second).AllowsOperation message acting operation :=
  ⟨fun h => h.mono fun _ => (allowsEntity_ofActors_congr hsame).mp,
    fun h => h.mono fun _ => (allowsEntity_ofActors_congr hsame).mpr⟩

/-- The order of the actors, and an actor listed twice, change no list. -/
theorem visible_ofActors_congr (hsame : ∀ actor, actor ∈ first ↔ actor ∈ second) :
    (ofActors owned first).visible load acting entities =
      (ofActors owned second).visible load acting entities := by
  unfold visible
  apply List.filter_congr
  intro entity _
  exact decide_eq_decide.mpr (allowsOperation_ofActors_congr hsame)

/-- **The policy of a list of actors can be defined where the policy of
each can.** -/
theorem definable_ofActors (hall : ∀ actor ∈ actors, (owned actor).Definable) :
    (ofActors owned actors).Definable :=
  Definable.merge fun _ hmem =>
    let ⟨actor, hactor, hsame⟩ := List.mem_map.mp hmem
    hsame ▸ hall actor hactor

/-! ### The policy that an actor owns -/

/--
**The policy that an actor owns, for an acting user**: the actor's stored
policy as it is built for the user. An actor with no stored policy owns the
policy that grants nothing, and so does an actor whose stored policy is not
built for the user.
-/
def ownedBy (stored : Actor → Option StoredPolicy) (user : Value) (actor : Actor) : Policy :=
  match stored actor with
  | none => nothing
  | some policy =>
    match policy.build user with
    | .ok built => built
    | .error _ => nothing

variable {stored : Actor → Option StoredPolicy} {user : Value} {actor : Actor}
variable {policy : StoredPolicy} {built : Policy}

/-- An actor with no stored policy owns the policy that grants nothing. -/
theorem ownedBy_of_none (hnone : stored actor = none) : ownedBy stored user actor = nothing := by
  simp [ownedBy, hnone]

/-- An actor whose stored policy is built owns what is built. -/
theorem ownedBy_of_build (hstored : stored actor = some policy)
    (hbuild : policy.build user = .ok built) : ownedBy stored user actor = built := by
  simp [ownedBy, hstored, hbuild]

/-- **An actor whose stored policy is not built owns the policy that grants
nothing.** -/
theorem ownedBy_of_error {error : BuildError} (hstored : stored actor = some policy)
    (hbuild : policy.build user = .error error) : ownedBy stored user actor = nothing := by
  simp [ownedBy, hstored, hbuild]

/-- **The policy that an actor owns can be defined**, whatever is stored. -/
theorem definable_ownedBy : (ownedBy stored user actor).Definable := by
  unfold ownedBy
  split
  · exact definable_nothing
  · split
    · rename_i built hbuild
      obtain ⟨_, hdefinable, rfl⟩ := StoredPolicy.build_eq_ok_iff.mp hbuild
      exact hdefinable
    · exact definable_nothing

end Policy

namespace Directory

variable {dir wider : Directory} {user actor : Actor} {owned : Actor → Policy}
variable {copy : List (Actor × Actor)}
variable {query message acting entity load : Query} {operation : EntityOperation}
variable {entities : List Query}

/--
**The policy that applies to a user**: the merge of the policies that the
actors of the user's reach own.
-/
def applies (dir : Directory) (owned : Actor → Policy) (user : Actor) : Policy :=
  Policy.ofActors owned (dir.actors user)

/-- **The policy that applies allows what the policy of an actor of the
reach allows.** -/
theorem allows_applies :
    (dir.applies owned user).Allows query ↔
      ∃ actor, Reaches dir user actor ∧ (owned actor).Allows query := by
  simp only [applies, Policy.allows_ofActors, mem_actors]

/-- The policy that applies allows an entity when the policy of an actor of
the reach does. -/
theorem allowsEntity_applies :
    (dir.applies owned user).AllowsEntity message acting entity ↔
      ∃ actor, Reaches dir user actor ∧ (owned actor).AllowsEntity message acting entity := by
  simp only [applies, Policy.allowsEntity_ofActors, mem_actors]

/-- The policy that applies allows a message that names no entity when the
policy of an actor of the reach does. -/
theorem allowsMessage_applies :
    (dir.applies owned user).AllowsMessage message acting ↔
      ∃ actor, Reaches dir user actor ∧ (owned actor).AllowsMessage message acting := by
  simp only [applies, Policy.allowsMessage_ofActors, mem_actors]

/-- **The policy that applies can be defined where the policy of each actor
can.** -/
theorem definable_applies (hall : ∀ actor, (owned actor).Definable) :
    (dir.applies owned user).Definable :=
  Policy.definable_ofActors fun actor _ => hall actor

/--
**The policy that applies to a user, from what is stored.** Each actor of
the user's reach owns its stored policy as it is built for the id of that
user. So the id that fills an open value is the id of the user whose reach
it is.
-/
def appliesStored (dir : Directory) (stored : Actor → Option StoredPolicy) (user : Actor) :
    Policy :=
  dir.applies (Policy.ownedBy stored user.id) user

/-- From what is stored, a query is allowed exactly when the policy that
some actor of the user's reach owns, built for the user's id, allows it. -/
theorem allows_appliesStored {stored : Actor → Option StoredPolicy} :
    (dir.appliesStored stored user).Allows query ↔
      ∃ actor, Reaches dir user actor ∧ (Policy.ownedBy stored user.id actor).Allows query :=
  allows_applies

/-- **The policy that applies can be defined, whatever is stored.** -/
theorem definable_appliesStored {stored : Actor → Option StoredPolicy} :
    (dir.appliesStored stored user).Definable :=
  definable_applies fun _ => Policy.definable_ownedBy

/-- **No policy is asked for a user whose id is the text `*`** (statement
56 of `sketch/access-resolution/plan.md`, section 1), in a directory with
no actor of that id. The reach of such a user holds no actor, so the policy
that applies to it is the policy that grants nothing, whatever each actor
owns. -/
theorem StarFree.applies_eq_nothing_of_user_star (hfree : dir.StarFree)
    (hid : user.id = star) : dir.applies owned user = Policy.nothing := by
  unfold applies actors
  rw [hfree.reach_eq_nil_of_user_star hid]
  rfl

/-! ### A new membership -/

/-- With the same records and more memberships, the list of the reach
holds every actor that it held. -/
theorem mem_actors_mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (hmem : actor ∈ dir.actors user) : actor ∈ wider.actors user :=
  mem_actors.mpr ((mem_actors.mp hmem).mono hscope hmore)

/--
**A new membership never takes access away, by the rule.** With the same
records and more memberships, the policy that applies allows every query
that it allowed.
-/
theorem allows_applies_mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : (dir.applies owned user).Allows query) : (wider.applies owned user).Allows query :=
  Policy.Allows.ofActors_mono h fun _ => mem_actors_mono hscope hmore

/-- **A new membership never takes an entity away.** With the same records
and more memberships, the policy that applies allows every entity that it
allowed. -/
theorem allowsEntity_applies_mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : (dir.applies owned user).AllowsEntity message acting entity) :
    (wider.applies owned user).AllowsEntity message acting entity :=
  Policy.AllowsEntity.ofActors_mono h fun _ => mem_actors_mono hscope hmore

/-- A new membership never takes away a message that names no entity. -/
theorem allowsMessage_applies_mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : (dir.applies owned user).AllowsMessage message acting) :
    (wider.applies owned user).AllowsMessage message acting :=
  allows_applies_mono hscope hmore h

/-- A new membership never takes an operation away. -/
theorem allowsOperation_applies_mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : (dir.applies owned user).AllowsOperation message acting operation) :
    (wider.applies owned user).AllowsOperation message acting operation :=
  h.mono fun _ => allowsEntity_applies_mono hscope hmore

/-- A new membership never takes an entity out of a list. -/
theorem mem_visible_applies_mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (hmem : entity ∈ (dir.applies owned user).visible load acting entities) :
    entity ∈ (wider.applies owned user).visible load acting entities :=
  Policy.mem_visible_mono hmem fun _ => allowsEntity_applies_mono hscope hmore

/-! ### The kept copy -/

/-- A copy that covers the reach gives the list of the reach the same
actors. -/
theorem mem_actors_withMemberships (hcovers : Covers dir user copy) :
    actor ∈ (dir.withMemberships copy).actors user ↔ actor ∈ dir.actors user := by
  simp only [mem_actors, Reaches, heldIn_withMemberships hcovers]

/-- **A copy that covers the reach changes no answer of the rule.** The
policy that applies by the memberships of the copy allows the queries that
the policy which applies by all the memberships allows. -/
theorem allows_applies_withMemberships (hcovers : Covers dir user copy) :
    ((dir.withMemberships copy).applies owned user).Allows query ↔
      (dir.applies owned user).Allows query :=
  Policy.allows_ofActors_congr fun _ => mem_actors_withMemberships hcovers

/-- **A copy that covers the reach changes no answer of the entity
check.** -/
theorem allowsEntity_applies_withMemberships (hcovers : Covers dir user copy) :
    ((dir.withMemberships copy).applies owned user).AllowsEntity message acting entity ↔
      (dir.applies owned user).AllowsEntity message acting entity :=
  Policy.allowsEntity_ofActors_congr fun _ => mem_actors_withMemberships hcovers

/-- A copy that covers the reach changes no answer for a message that names
no entity. -/
theorem allowsMessage_applies_withMemberships (hcovers : Covers dir user copy) :
    ((dir.withMemberships copy).applies owned user).AllowsMessage message acting ↔
      (dir.applies owned user).AllowsMessage message acting :=
  Policy.allowsMessage_ofActors_congr fun _ => mem_actors_withMemberships hcovers

/-- A copy that covers the reach changes no answer for an operation. -/
theorem allowsOperation_applies_withMemberships (hcovers : Covers dir user copy) :
    ((dir.withMemberships copy).applies owned user).AllowsOperation message acting operation ↔
      (dir.applies owned user).AllowsOperation message acting operation :=
  Policy.allowsOperation_ofActors_congr fun _ => mem_actors_withMemberships hcovers

/-- A copy that covers the reach changes no list. -/
theorem visible_applies_withMemberships (hcovers : Covers dir user copy) :
    ((dir.withMemberships copy).applies owned user).visible load acting entities =
      (dir.applies owned user).visible load acting entities :=
  Policy.visible_ofActors_congr fun _ => mem_actors_withMemberships hcovers

end Directory

end SenecaAccess
