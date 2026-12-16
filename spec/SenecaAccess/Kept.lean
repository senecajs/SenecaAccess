import SenecaAccess.Reads

/-!
# Kept copies

A process that answers many requests may keep what it has read between
them: the memberships of a user's reach, the policy of each actor, the
actors in force, and answers that it has worked out. This module states
conditions under which an answer that is worked out from what is kept is
the answer that a fresh read gives. How a copy is kept, and how it is
brought up to date, are not stated.

## What a request reads of what is kept

A fresh read gives the rule a directory, the policy that each actor owns,
and the limits. What a process keeps is given here in the same shape:
another directory, other policies and other limits. That shape is the
specification's own reading.

* **Policies.** A request of a user reads the policies of the actors that
  the user reaches, alone. Two sets of policies that give each actor of the
  user's reach the same policy answer alike: in a context
  (`Directory.allowsEntityIn_congr_owned`,
  `Directory.allowsMessageIn_congr_owned`), and with the guard list and the
  bounds, the limits being the same
  (`Directory.allowsEntityBounded_congr_owned` and the four theorems after
  it).
* **Memberships.** Statement 36 of `sketch/access-resolution/plan.md`,
  section 1, has the kept copy of a reach hold memberships alone.
  `Reach.lean` and the modules after it state that a copy which covers the
  reach changes no answer. A copy that holds the pairs which
  `Directory.keptCopy` gives of the memberships as they are stored, and no
  others, covers the reach (`Directory.covers_of_keptCopy`). That is how the
  specification reads "equal to a fresh read" of a kept reach. Those pairs
  are the memberships of every actor that the memberships lead to from the
  user, which can be more than those of the actors that the user reaches.
* **Policies and memberships together.** What is kept is a fresh read for a
  user where three things hold (`Directory.FreshFor`): the kept directory
  gives each actor the scope that the fresh one gives, its memberships cover
  the user's reach, and the kept policies give each actor of that reach the
  policy that the fresh ones give. What is kept then answers as the fresh
  read does for the acting user, with the guard list and the bounds, the
  limits being the same (`Directory.allowsEntityBounded_of_kept` and the
  four theorems after it). The first of the three is asked of every actor,
  which is the specification's own choice: which records a request reads is
  not stated.
* **Bounds.** Of the bounds that the records name, a request on an entity
  reads those of the places whose bounds apply to the entity, of the acting
  user and of the member of staff who acts as that user, alone: two sets of
  limits that have the same guard list and give each of those the same bound
  answer alike (`Directory.allowsEntityBounded_congr_bound`). For a message
  that names no entity the places are those that the completed context gives
  (`Directory.allowsMessageBounded_congr_bound`).
* **The actors in force.** The list of the actors in force for an entity is
  the same for two requests of a user whose completed contexts give the same
  pairs of chosen kinds, and whose entities agree on the ownership fields
  (`Directory.inForce_congr_completed`). For a message that names no entity
  it is the same where the two contexts, as they are completed for the user,
  give the same pairs (`Directory.inForceMessage_congr_completed`). Both are
  stated of one directory. `sketch/access-resolution/loading.md`, section 5,
  proposes that such a list is kept, under the completed context and the
  entity's ownership fields, with two numbers. That the pairs of chosen
  kinds are enough of the completed context is the specification's own, and
  the numbers are not stated here.
* **Entities.** `Directory.allowsEntityBounded_congr_entity` of `Reads.lean`
  states what a request reads of an entity. Nothing more is stated here of a
  kept entity.

## A version is fixed once it is written

Statement 73 has a version of a stored policy fixed once it is written.
`Kept.Versions` is the versions of one policy, each under a number, and its
head, which is a number where the policy has one. That shape is the
specification's own reading, and what a version holds is left open.
`Kept.Versions.Fixed` says of two states that each version which the earlier
holds is in the later under the same number, and is the same there, which is
how the statement is read here. Where it holds, a copy of a version that was
taken in the earlier state is what the policy currently is in the later one,
wherever the head there names that version
(`Kept.Versions.Fixed.current_eq`). So only the head has to be known to be
current, as the statement has it. That a write leaves every version fixed is
a condition: how a version is written is not stated.

## Stamps

Statement 18 has each request stamped with numbers that are read when it
arrives, and has a kept copy used only where it is as new as the stamp. It
also has a kept copy read again after a minute, whatever the numbers say.
Statements 74 and 75 bear on the numbers. The plugin writes the kept copy of
a reach, and raises the policy number where it writes an actor's record.
Another process finishes a change of membership that stops part way. And the
policy number is one number for the installation. None of that is stated
here as a rule.

`Kept.History` is the specification's own model of what is stored under one
number. Moments are natural numbers. The changes are taken in the order in
which they are stored, and each write is one of them. At each moment what
is stored holds the first so many, and each change that the number counts
is one of the first so many. What is stored at a moment is the state after
the changes that it holds, and that is what a fresh read gives then. A part
of what is stored has a history with the same counts (`Kept.History.map`):
one number may count the changes of many things, of which a process keeps
some.

`loading.md`, section 5, proposes an order of writing and of reading. It is
not a ruling, and it is taken here as hypotheses, of which each theorem asks
only those that it needs. A writer puts the data first and the number last
(`Kept.History.DataFirst`). A reader takes the number first and the data
after, which is the hypothesis `numbered ≤ read` of
`Kept.History.holds_of_numbered`. The paper has every read be up to date.
The model has that in what a read gives: what is stored at its moment, and
the number as it counts then. Two conditions are asked of a history beside,
which are the specification's own. What is stored holds at a later moment at
least as many of the changes as at an earlier one, and the number counts at
least as far (`Kept.History.NeverBack`, `Kept.History.NeverFalls`). The
paper's rule that no write overwrites blindly is not stated here, beyond
`Kept.Versions.Fixed`. In the model each write is one more change, and what
is stored is what a fresh read gives, whatever was written.

The reading of "as new as the stamp" is the specification's own as well, and
it is read in two ways. A copy that is kept under a number is as new as a
stamp where that number is no lower than the stamp's. A copy that carries
its own version, as a kept reach does in `loading.md`, is as new as a stamp
where it holds at least the changes that the stamp counts, which is
`Kept.History.Holds` itself. A process compares numbers, and the theorems
compare what the numbers count. A number that rises with what it counts
(`Kept.History.Rises`), and never falls in what it counts, counts no less
where it stands no lower (`Kept.History.Rises.counted_le`). That reading of
a number which each change raises is the specification's own.

* A copy that is kept under a number which was read no later than its data
  holds every change that a stamp counts, where that number counts no less
  than the stamp's, the data is written first and what is stored never goes
  back (`Kept.History.holds_of_numbered`).
* What holds every change that the number counts at one moment holds every
  change that it counted at any earlier moment, where the number never falls
  (`Kept.History.Holds.earlier`). So a change that the number counted at any
  moment up to the reading of a request's numbers is held by each copy that
  holds every change which the request's stamp counts. That is how the
  specification reads "a change takes effect at the next request".
* A copy that holds every change which a stamp counts is what a fresh read
  gives when the copy is used, where nothing changes beyond what the stamp
  counts, up to the use (`Kept.History.Unchanged`), what is stored never
  goes back, and the use is no earlier than the read of the copy
  (`Kept.History.stored_eq_of_holds`).
* Such a copy is what a fresh read gives at some moment from the reading of
  the numbers to its use, where no change is under way when the numbers are
  read: nothing changes beyond what the stamp counts, up to that moment
  (`Kept.History.exists_stored_eq_of_holds`). The theorem asks as well that
  what is stored never goes back, that the use is no earlier than the read
  of the copy, and that it is no earlier than the reading of the numbers.
  Where a change is under way when the numbers are read, the copy can be the
  state before that change, which no fresh read gives from then on.
  `KeptExamples.lean` has such a copy, and a request that is allowed from
  one as the plain check allowed before the change.
* A copy that was read no longer before its use than a greatest age holds
  every change that was stored that long before the use, where what is
  stored never goes back (`Kept.History.written_le_of_age`). The minute of
  the statement is here a number of moments.

The model does not say when the number comes to count a change that is
written.

## From a stamp to an answer

`Kept.Records` is what the records of the actors give a check: the scope of
each actor, and the policy that each owns. Take a history of the stored copy
of a user's reach, and a history of the records. A process keeps a copy of
the reach, and for each actor what the records gave when it read them. Those
copies are a fresh read for the user, of the moment when they are used,
under the conditions of `Kept.freshFor_of_stamped`. The fresh read is the
scopes and the policies that the records give at that moment, with a list of
memberships, which stands for the memberships as they are stored then. The
conditions are that each copy holds every change which its stamp counts and
was read no later than the use, that what is stored never goes back, that
neither the stored copy of the reach, nor the scope that the records give
any actor, nor the policy that they give any actor of the user's reach
changes beyond what its stamp counts, up to the use, and that the stored
copy of the reach then holds the pairs which `Directory.keptCopy` gives of
that list, and no others. With `Directory.allowsEntityBounded_of_kept` and
the four theorems after it, a request that is answered from the copies then
gets the answer that the plain check gives on that fresh read, the limits
being the same. The part on the reach is stated alone as well
(`Kept.covers_of_stamped`).

Those shapes are the specification's own reading. When the stored copy of a
reach holds the pairs of `Directory.keptCopy` is not stated. The scopes are
asked of every actor, as `Directory.FreshFor` asks them. `KeptExamples.lean`
has the record of a user removed, which breaks that condition, where a load
is still answered from the copies as the plain check answers at the use.

The copies of one request are read at different moments. Where the stored
copy of the reach, a scope or a policy changes beyond what its stamp counts,
they can be a combination that was never stored together, and nothing is
stated of such a combination. `KeptExamples.lean` has a request whose reach
and whose records change after its numbers are read. It is allowed from such
copies, and the plain check refuses it on what is stored at every moment.

## Kept answers

An answer of one policy may be kept under what the check reads. For an
entity that is the value of each key that the policy names, in the query
that is gathered from the request, and whether each record that an exclusion
of the policy names was passed (`Policy.entityKey`,
`Policy.allowsEntity_congr_entityKey`). For a message that names no entity
it is the value of each key that the policy names (`Policy.messageKey`,
`Policy.allowsMessage_congr_messageKey`). That an answer is kept so is the
specification's own reading, which `plan.md`, section 6, proposes. The
answer of the rule in a context, with the guard list and the bounds, reads
more, and no key is stated for it.
-/

namespace SenecaAccess

open Patrun

namespace Directory

variable {dir other : Directory} {kinds : Kinds} {owned kept : Actor → Policy}
variable {limits held : Limits} {who : Identification} {guard : Permission}
variable {policies : Value → Option Scope}
variable {user actor : Actor} {context otherContext : Scope} {entityKind : EntityKind}
variable {message acting entity otherEntity load : Query} {operation : EntityOperation}
variable {entities : List Query} {copy : List (Actor × Actor)} {save : Save}
variable {places : List Actor}

/-! ## Kept policies -/

/--
**A request on an entity reads the policies of the actors that the user
reaches, alone.** Two sets of policies that give each actor of the user's
reach the same policy answer alike, in a context.
-/
theorem allowsEntityIn_congr_owned
    (hsame : ∀ actor, Reaches dir user actor → kept actor = owned actor) :
    dir.AllowsEntityIn kinds kept user context entityKind message acting entity ↔
      dir.AllowsEntityIn kinds owned user context entityKind message acting entity := by
  unfold AllowsEntityIn
  refine and_congr Iff.rfl (exists_congr fun actor => and_congr_right fun hforce => ?_)
  rw [hsame actor hforce.reaches]

/--
**A message that names no entity reads the policies of the actors that the
user reaches, alone.** Two sets of policies that give each actor of the
user's reach the same policy answer alike, in a context.
-/
theorem allowsMessageIn_congr_owned
    (hsame : ∀ actor, Reaches dir user actor → kept actor = owned actor) :
    dir.AllowsMessageIn kinds kept user context message acting ↔
      dir.AllowsMessageIn kinds owned user context message acting := by
  unfold AllowsMessageIn
  refine and_congr Iff.rfl (exists_congr fun actor => and_congr_right fun hforce => ?_)
  rw [hsame actor hforce.reaches]

/-- With the guard list, two sets of policies that give each actor of the
user's reach the same policy ask the same policy of each actor of that
reach. -/
theorem guarded_congr_owned
    (hsame : ∀ actor, Reaches dir user actor → kept actor = owned actor)
    (hreaches : Reaches dir user actor) :
    dir.guarded guard kept user message actor = dir.guarded guard owned user message actor := by
  unfold guarded
  rw [hsame actor hreaches]

/--
**With the guard list and the bounds, a request on an entity reads the
policies of the actors that the acting user reaches, alone.** Two sets of
policies that give each actor of that reach the same policy answer alike,
with the same limits.
-/
theorem allowsEntityBounded_congr_owned
    (hsame : ∀ actor, Reaches dir who.user actor → kept actor = owned actor) :
    dir.AllowsEntityBounded kinds kept limits who context entityKind message acting entity ↔
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
        entity := by
  unfold AllowsEntityBounded
  exact and_congr
    (allowsEntityIn_congr_owned fun _ hreaches => guarded_congr_owned hsame hreaches) Iff.rfl

/-- The same for an operation. -/
theorem allowsOperationBounded_congr_owned
    (hsame : ∀ actor, Reaches dir who.user actor → kept actor = owned actor) :
    dir.AllowsOperationBounded kinds kept limits who context entityKind message acting
        operation ↔
      dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
        operation := by
  cases operation <;>
    simp only [AllowsOperationBounded, allowsEntityBounded_congr_owned hsame]

/-- The same for a list: the two sets of policies give the same list. -/
theorem visibleBounded_congr_owned
    (hsame : ∀ actor, Reaches dir who.user actor → kept actor = owned actor) :
    dir.visibleBounded kinds kept limits who context entityKind load acting entities =
      dir.visibleBounded kinds owned limits who context entityKind load acting entities := by
  unfold visibleBounded
  apply List.filter_congr
  intro entity _
  rw [decide_eq_decide]
  exact allowsEntityBounded_congr_owned hsame

/-- The same for a message that names no entity. -/
theorem allowsMessageBounded_congr_owned
    (hsame : ∀ actor, Reaches dir who.user actor → kept actor = owned actor) :
    dir.AllowsMessageBounded kinds kept limits who context message acting ↔
      dir.AllowsMessageBounded kinds owned limits who context message acting := by
  unfold AllowsMessageBounded
  exact and_congr
    (allowsMessageIn_congr_owned fun _ hreaches => guarded_congr_owned hsame hreaches) Iff.rfl

/-- The same for a save. -/
theorem allowsSave_congr_owned
    (hsame : ∀ actor, Reaches dir who.user actor → kept actor = owned actor) :
    dir.AllowsSave kinds kept limits policies who context entityKind message acting save ↔
      dir.AllowsSave kinds owned limits policies who context entityKind message acting
        save := by
  unfold AllowsSave AllowsOperationPlaced
  rw [allowsOperationBounded_congr_owned hsame]

/-! ## Kept memberships -/

/--
**A kept copy that holds the pairs which a fresh read of the memberships
gives covers the user's reach**, whatever the records are. The pairs are
those of `Directory.keptCopy`, of the memberships as they are stored.
-/
theorem covers_of_keptCopy
    (hsame : ∀ pair, pair ∈ copy ↔ pair ∈ keptCopy dir.memberships user) :
    Covers dir user copy :=
  Faithful.covers fun pair => (hsame pair).trans (faithful_keptCopy pair)

/-! ## Kept bounds -/

/-- The bounds that apply are the same for two sets of limits that give the
same bound to each of the places, to the acting user, and to the member of
staff who acts as that user, where one does. -/
theorem boundsFor_congr_bound {placed lies : Scope → Prop} [DecidablePred placed]
    [DecidablePred lies]
    (hplaces : ∀ place ∈ places, held.bound place = limits.bound place)
    (huser : held.bound who.user = limits.bound who.user)
    (hstaff : ∀ member, who.staff = some member → held.bound member = limits.bound member) :
    dir.boundsFor held who placed lies places = dir.boundsFor limits who placed lies places := by
  have hfirst : ∀ list : List Actor,
      (∀ place ∈ list, held.bound place = limits.bound place) →
        list.filterMap (dir.placeBound held.bound placed) =
          list.filterMap (dir.placeBound limits.bound placed) := by
    intro list
    induction list with
    | nil => intro _; rfl
    | cons place rest ih =>
      intro hall
      have hplace : dir.placeBound held.bound placed place =
          dir.placeBound limits.bound placed place := by
        unfold placeBound
        rw [hall place List.mem_cons_self]
      simp only [List.filterMap_cons, hplace,
        ih fun later hlater => hall later (List.mem_cons_of_mem _ hlater)]
  have hthird : ∀ staff : Option Actor,
      (∀ member, staff = some member → held.bound member = limits.bound member) →
        dir.staffBounds held.bound staff = dir.staffBounds limits.bound staff := by
    intro staff hsame
    cases staff with
    | none => rfl
    | some member => simp only [staffBounds, hsame member rfl]
  unfold boundsFor
  rw [hfirst places hplaces, huser, hthird who.staff hstaff]

/--
**Which bounds of the records a request on an entity reads.** Two sets of
limits answer alike where they have the same guard list, and give the same
bound to each place of the entity (`Directory.entityPlaces`), to the acting
user, and to the member of staff who acts as that user, where one does.
-/
theorem allowsEntityBounded_congr_bound (hguard : held.guard = limits.guard)
    (hplaces : ∀ place ∈ dir.entityPlaces kinds entityKind entity,
      held.bound place = limits.bound place)
    (huser : held.bound who.user = limits.bound who.user)
    (hstaff : ∀ member, who.staff = some member → held.bound member = limits.bound member) :
    dir.AllowsEntityBounded kinds owned held who context entityKind message acting entity ↔
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
        entity := by
  unfold AllowsEntityBounded entityBounds
  rw [hguard, boundsFor_congr_bound hplaces huser hstaff]

/--
**Which bounds of the records a message that names no entity reads.** Two
sets of limits answer alike where they have the same guard list, and give
the same bound to each place that the completed context gives
(`Kinds.placesOf`), to the acting user, and to the member of staff who acts
as that user, where one does.
-/
theorem allowsMessageBounded_congr_bound (hguard : held.guard = limits.guard)
    (hplaces : ∀ place ∈ kinds.placesOf (dir.completedFor who.user context),
      held.bound place = limits.bound place)
    (huser : held.bound who.user = limits.bound who.user)
    (hstaff : ∀ member, who.staff = some member → held.bound member = limits.bound member) :
    dir.AllowsMessageBounded kinds owned held who context message acting ↔
      dir.AllowsMessageBounded kinds owned limits who context message acting := by
  unfold AllowsMessageBounded messageBounds
  rw [hguard, boundsFor_congr_bound hplaces huser hstaff]

/-! ## Kept policies and kept memberships together -/

/--
**What is kept is a fresh read for a user**, as three conditions. The kept
directory gives each actor the scope that the fresh one gives. Its
memberships cover the user's reach. And the kept policies give each actor of
that reach the policy that the fresh ones give.
-/
structure FreshFor (dir : Directory) (owned : Actor → Policy) (user : Actor)
    (other : Directory) (kept : Actor → Policy) : Prop where
  /-- The kept directory gives each actor the scope that the fresh one
  gives. -/
  sameScope : other.scope = dir.scope
  /-- The memberships of the kept directory cover the user's reach. -/
  covers : Covers dir user other.memberships
  /-- The kept policies give each actor of the user's reach the policy that
  the fresh ones give. -/
  samePolicies : ∀ actor, Reaches dir user actor → kept actor = owned actor

/--
**What is kept answers as a fresh read does, for a request on an entity**,
with the guard list and the bounds, where it is a fresh read for the acting
user (`Directory.FreshFor`). The limits are the same.
-/
theorem allowsEntityBounded_of_kept (hfresh : dir.FreshFor owned who.user other kept) :
    other.AllowsEntityBounded kinds kept limits who context entityKind message acting entity ↔
      dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
        entity := by
  rw [eq_withMemberships hfresh.sameScope]
  exact (allowsEntityBounded_withMemberships hfresh.covers).trans
    (allowsEntityBounded_congr_owned hfresh.samePolicies)

/-- The same for an operation. -/
theorem allowsOperationBounded_of_kept (hfresh : dir.FreshFor owned who.user other kept) :
    other.AllowsOperationBounded kinds kept limits who context entityKind message acting
        operation ↔
      dir.AllowsOperationBounded kinds owned limits who context entityKind message acting
        operation := by
  rw [eq_withMemberships hfresh.sameScope]
  exact (allowsOperationBounded_withMemberships hfresh.covers).trans
    (allowsOperationBounded_congr_owned hfresh.samePolicies)

/-- The same for a list: what is kept gives the list that a fresh read
gives. -/
theorem visibleBounded_of_kept (hfresh : dir.FreshFor owned who.user other kept) :
    other.visibleBounded kinds kept limits who context entityKind load acting entities =
      dir.visibleBounded kinds owned limits who context entityKind load acting entities := by
  rw [eq_withMemberships hfresh.sameScope]
  exact (visibleBounded_withMemberships hfresh.covers).trans
    (visibleBounded_congr_owned hfresh.samePolicies)

/-- The same for a message that names no entity. -/
theorem allowsMessageBounded_of_kept (hfresh : dir.FreshFor owned who.user other kept) :
    other.AllowsMessageBounded kinds kept limits who context message acting ↔
      dir.AllowsMessageBounded kinds owned limits who context message acting := by
  rw [eq_withMemberships hfresh.sameScope]
  exact (allowsMessageBounded_withMemberships hfresh.covers).trans
    (allowsMessageBounded_congr_owned hfresh.samePolicies)

/-- The same for a save. -/
theorem allowsSave_of_kept (hfresh : dir.FreshFor owned who.user other kept) :
    other.AllowsSave kinds kept limits policies who context entityKind message acting save ↔
      dir.AllowsSave kinds owned limits policies who context entityKind message acting
        save := by
  rw [eq_withMemberships hfresh.sameScope]
  exact (allowsSave_withMemberships hfresh.covers).trans
    (allowsSave_congr_owned hfresh.samePolicies)

/-! ## The actors in force, kept -/

/--
**The list of the actors in force for an entity is the same for two
requests of a user** where the two completed contexts give the same pairs
of chosen kinds, and the two entities agree on the ownership fields.
-/
theorem inForce_congr_completed
    (hcompleted : ∀ pair, (kinds.kind pair.1).map Kind.sort = some .chosen →
      (pair ∈ dir.completed context ↔ pair ∈ dir.completed otherContext))
    (hsame : ∀ key ∈ kinds.ownership entityKind, entity key = otherEntity key) :
    dir.inForce kinds user context entityKind entity =
      dir.inForce kinds user otherContext entityKind otherEntity := by
  unfold inForce
  refine congrArg _ (List.filter_congr fun _ _ => decide_eq_decide.mpr ?_)
  exact Iff.trans
    ⟨fun h => h.of_chosen fun pair _ hsort hmem => (hcompleted pair hsort).mp hmem,
      fun h => h.of_chosen fun pair _ hsort hmem => (hcompleted pair hsort).mpr hmem⟩
    (Kinds.liesIn_congr hsame)

/-- **The list of the actors in force for a message that names no entity is
the same for two requests of a user** where the two contexts, as they are
completed for that user, give the same pairs. -/
theorem inForceMessage_congr_completed
    (hcompleted : ∀ pair,
      pair ∈ dir.completedFor user context ↔ pair ∈ dir.completedFor user otherContext) :
    dir.inForceMessage user context = dir.inForceMessage user otherContext := by
  unfold inForceMessage
  refine congrArg _ (List.filter_congr fun _ _ => decide_eq_decide.mpr ?_)
  unfold MessageLiesIn
  exact forall_congr' fun given => imp_congr_right fun _ => hcompleted given

end Directory

namespace Kept

/-! ## A version is fixed once it is written -/

/-- **The versions of one stored policy, and its head.** What a version
holds is left open. -/
structure Versions (α : Type) where
  /-- What is stored under each number, where a version is stored under
  it. -/
  version : Nat → Option α
  /-- The number of the version that the policy currently is, where the
  policy has a head. -/
  head : Option Nat

namespace Versions

variable {α : Type} {earlier later last store : Versions α} {number : Nat} {value : α}

/-- **What the policy currently is**: the version that its head names. -/
def current (store : Versions α) : Option α :=
  store.head.bind store.version

/--
**Every version is fixed once it is written**, from an earlier state to a
later one: each version that the earlier state holds is in the later state
under the same number, and is the same there.
-/
def Fixed (earlier later : Versions α) : Prop :=
  ∀ number value, earlier.version number = some value → later.version number = some value

/-- Every version is fixed from a state to itself. -/
theorem Fixed.refl : Fixed store store :=
  fun _ _ hkept => hkept

/-- Where every version is fixed from a first state to a second, and from
the second to a third, every version is fixed from the first to the
third. -/
theorem Fixed.trans (hfirst : Fixed earlier later) (hsecond : Fixed later last) :
    Fixed earlier last :=
  fun number value hkept => hsecond number value (hfirst number value hkept)

/--
**A copy of a version is what the policy currently is, wherever the head
names that version.** Take what an earlier state holds under a number.
Where every version is fixed from that state to a later one, and the head
of the later state names the number, it is what the policy currently is in
the later state.
-/
theorem Fixed.current_eq (hfixed : Fixed earlier later)
    (hkept : earlier.version number = some value) (hhead : later.head = some number) :
    later.current = some value := by
  unfold current
  rw [hhead]
  exact hfixed number value hkept

end Versions

/-! ## Stamps -/

/--
**What is stored under one number, moment by moment, and how far the number
counts.** The changes are taken in the order in which they are stored.
Moments and changes are counted by natural numbers.
-/
structure History (α : Type) where
  /-- What is stored once a number of changes are written. -/
  states : Nat → α
  /-- How many of the changes are stored, at each moment. What is stored
  then holds the first so many. -/
  written : Nat → Nat
  /-- How far the number counts, at each moment: each change that it counts
  is one of the first so many. A stamp reads the number. -/
  counted : Nat → Nat

namespace History

variable {α β : Type} {history : History α} {moment before read use numbered age : Nat}
variable {number : Nat → Nat}

/-- **What is stored at a moment**, which is what a fresh read gives
then. -/
def stored (history : History α) (moment : Nat) : α :=
  history.states (history.written moment)

/-- **A part of what is stored**, with the same changes and the same
number. -/
def map (part : α → β) (history : History α) : History β where
  states changes := part (history.states changes)
  written := history.written
  counted := history.counted

/-- What is stored of a part at a moment is the part of what is stored
then. -/
theorem stored_map (part : α → β) (history : History α) (moment : Nat) :
    (history.map part).stored moment = part (history.stored moment) :=
  rfl

/-- **The data first and the number last**: at no moment does the number
count further than what is stored holds. -/
def DataFirst (history : History α) : Prop :=
  ∀ moment, history.counted moment ≤ history.written moment

/-- **What is stored never goes back**: it holds at a later moment at least
as many of the changes as at an earlier one. -/
def NeverBack (history : History α) : Prop :=
  ∀ earlier later, earlier ≤ later → history.written earlier ≤ history.written later

/-- **The number never falls** in what it counts: it counts at a later
moment at least as far as at an earlier one. -/
def NeverFalls (history : History α) : Prop :=
  ∀ earlier later, earlier ≤ later → history.counted earlier ≤ history.counted later

/-- **What was read at one moment holds every change that the number counts
at another**: what is stored at the first holds at least as many of the
changes as the number counts up to at the second. -/
def Holds (history : History α) (read moment : Nat) : Prop :=
  history.counted moment ≤ history.written read

/-- Whether what was read at one moment holds every change that the number
counts at another can be computed. -/
instance decidableHolds (history : History α) (read moment : Nat) :
    Decidable (history.Holds read moment) := by
  unfold Holds
  infer_instance

/--
**A number rises with what it counts.** The number is given as it stands at
each moment. From a moment to a later one, where it counts further at the
later, it is higher there.
-/
def Rises (history : History α) (number : Nat → Nat) : Prop :=
  ∀ earlier later, earlier ≤ later → history.counted earlier < history.counted later →
    number earlier < number later

/--
**A number that stands no lower counts no less**, where it rises with what
it counts and never falls in what it counts. Take the number as it stands
at two moments. Where it is no lower at the second than at the first, it
counts at the second at least as far as at the first.
-/
theorem Rises.counted_le (hrises : history.Rises number) (hfalls : history.NeverFalls)
    (hnew : number moment ≤ number numbered) :
    history.counted moment ≤ history.counted numbered := by
  by_cases horder : moment ≤ numbered
  · exact hfalls moment numbered horder
  · refine Nat.le_of_not_lt fun hless => ?_
    exact absurd (hrises numbered moment (Nat.le_of_lt (Nat.lt_of_not_ge horder)) hless)
      (Nat.not_lt.mpr hnew)

/--
**Nothing changes beyond what a stamp counts, up to a moment**: the state
is the same after every number of changes from what the number counts at
the stamp to what is stored at the moment.
-/
def Unchanged (history : History α) (moment use : Nat) : Prop :=
  ∀ changes, history.counted moment ≤ changes → changes ≤ history.written use →
    history.states changes = history.states (history.written use)

/--
**A copy that is kept under a number which was read no later than its data
holds every change that a stamp counts**, where that number counts no less
than the stamp's, the data is written first and what is stored never goes
back. The copy's data was read at one moment, and the copy is kept under the
number as it stood at a moment no later.
-/
theorem holds_of_numbered (hfirst : history.DataFirst) (hback : history.NeverBack)
    (horder : numbered ≤ read) (hnew : history.counted moment ≤ history.counted numbered) :
    history.Holds read moment :=
  Nat.le_trans hnew (Nat.le_trans (hfirst numbered) (hback numbered read horder))

/-- **What holds every change that the number counts at a moment holds every
change that it counted at any earlier moment**, where the number never
falls. -/
theorem Holds.earlier (hfalls : history.NeverFalls) (hbefore : before ≤ moment)
    (hholds : history.Holds read moment) : history.Holds read before :=
  Nat.le_trans (hfalls before moment hbefore) hholds

/--
**Where nothing changes beyond what the stamp counts, up to the use, a copy
that is used is what a fresh read gives then.** Take a copy that holds
every change which the number counts at the moment of a stamp, and a moment
of use that is no earlier than the read of the copy. Where what is stored
never goes back, and nothing changes beyond what the stamp counts, up to the
moment of use (`Kept.History.Unchanged`), the copy is what is stored at the
moment of use.
-/
theorem stored_eq_of_holds (hback : history.NeverBack) (hholds : history.Holds read moment)
    (hread : read ≤ use) (hsame : history.Unchanged moment use) :
    history.stored read = history.stored use :=
  hsame (history.written read) hholds (hback read use hread)

/--
**Where no change is under way when the numbers are read, a copy that is
used is what a fresh read gives at some moment from then to its use.** Take
a copy that holds every change which the number counts at the moment of a
stamp, and a moment of use that is no earlier than the read of the copy and
no earlier than the stamp. Where what is stored never goes back, and nothing
changes beyond what the stamp counts, up to the moment of the stamp
(`Kept.History.Unchanged`), the copy is what is stored at some moment from
the stamp to the use.
-/
theorem exists_stored_eq_of_holds (hback : history.NeverBack)
    (hholds : history.Holds read moment) (hread : read ≤ use) (hbegan : moment ≤ use)
    (hsame : history.Unchanged moment moment) :
    ∃ fresh, moment ≤ fresh ∧ fresh ≤ use ∧ history.stored read = history.stored fresh := by
  by_cases hlater : moment ≤ read
  · exact ⟨read, hlater, hread, rfl⟩
  · exact ⟨moment, Nat.le_refl moment, hbegan,
      stored_eq_of_holds hback hholds (Nat.le_of_lt (Nat.lt_of_not_ge hlater)) hsame⟩

/--
**A copy that is no older than a greatest age holds every change that was
stored that long before its use.** Take a copy that was read no longer
before its use than the age. Where what is stored never goes back, the copy
holds at least the changes that what was stored held at the moment that is
earlier than the use by the age. That moment is the first one where the use
is earlier than the age.
-/
theorem written_le_of_age (hback : history.NeverBack) (hage : use ≤ read + age) :
    history.written (use - age) ≤ history.written read :=
  hback (use - age) read (by omega)

end History

/-! ## From a stamp to an answer -/

/-- **What the records of the actors give a check**: the scope of each
actor, and the policy that each owns. -/
structure Records where
  /-- The scope of an actor, where the actor has a record. -/
  scope : Actor → Option Scope
  /-- The policy that each actor owns. -/
  owned : Actor → Policy

variable {reach : History (List (Actor × Actor))} {records : History Records}
variable {dir : Directory} {user : Actor} {memberships : List (Actor × Actor)}
variable {moment read use reachStamp recordsStamp readReach : Nat} {readRecord : Actor → Nat}

/--
**A kept copy of a reach that holds what a stamp counts covers the user's
reach in a directory**, where four things hold. What is stored of the reach
never goes back. The copy was read no later than a moment of use. Nothing of
what is stored of the reach changes beyond what the stamp counts, up to that
moment. And what is stored of it then holds the pairs that
`Directory.keptCopy` gives of the directory's memberships, and no others.
-/
theorem covers_of_stamped (hback : reach.NeverBack) (hholds : reach.Holds read moment)
    (hread : read ≤ use) (hsame : reach.Unchanged moment use)
    (hcopy : ∀ pair, pair ∈ reach.stored use ↔ pair ∈ Directory.keptCopy dir.memberships user) :
    Directory.Covers dir user (reach.stored read) := by
  rw [History.stored_eq_of_holds hback hholds hread hsame]
  exact Directory.covers_of_keptCopy hcopy

/--
**Copies that hold what their stamps count are a fresh read for a user when
they are used**, under the conditions below. One history is of the stored
copy of the user's reach, and one is of the records. The process keeps a
copy of the reach, and for each actor what the records gave at the moment
when it read them. The fresh read is of the moment of use: the scopes and
the policies that the records give then, with a list of memberships, which
stands for the memberships as they are stored then.

The conditions are these. What is stored never goes back, in either history.
Each copy holds every change that its stamp counts, and was read no later
than the use. Nothing of the stored copy of the reach changes beyond what
its stamp counts, up to the use, and at the use it holds the pairs that
`Directory.keptCopy` gives of that list, and no others. The scope that
the records give each actor does not change beyond what their stamp counts,
up to the use. Nor does the policy that they give each actor of the user's
reach.
-/
theorem freshFor_of_stamped
    (hreachBack : reach.NeverBack) (hreachHolds : reach.Holds readReach reachStamp)
    (hreachRead : readReach ≤ use) (hreachSame : reach.Unchanged reachStamp use)
    (hcopy : ∀ pair, pair ∈ reach.stored use ↔ pair ∈ Directory.keptCopy memberships user)
    (hback : records.NeverBack) (hholds : ∀ actor, records.Holds (readRecord actor) recordsStamp)
    (hread : ∀ actor, readRecord actor ≤ use)
    (hscope : ∀ actor, (records.map fun state => state.scope actor).Unchanged recordsStamp use)
    (howned : ∀ actor,
      Directory.Reaches ⟨(records.stored use).scope, memberships⟩ user actor →
        (records.map fun state => state.owned actor).Unchanged recordsStamp use) :
    Directory.FreshFor ⟨(records.stored use).scope, memberships⟩ (records.stored use).owned user
      ⟨fun actor => (records.stored (readRecord actor)).scope actor, reach.stored readReach⟩
      (fun actor => (records.stored (readRecord actor)).owned actor) where
  sameScope := funext fun actor =>
    History.stored_eq_of_holds (history := records.map fun state : Records => state.scope actor)
      hback (hholds actor) (hread actor) (hscope actor)
  covers := covers_of_stamped (dir := ⟨(records.stored use).scope, memberships⟩) hreachBack
    hreachHolds hreachRead hreachSame hcopy
  samePolicies := fun actor hreaches =>
    History.stored_eq_of_holds (history := records.map fun state : Records => state.owned actor)
      hback (hholds actor) (hread actor) (howned actor hreaches)

end Kept

namespace Policy

variable {policy : Policy} {message actor entity otherMessage otherActor otherEntity : Query}

/-! ## Kept answers -/

/--
**What an answer of a policy for an entity is kept under**: the value of
each key that the policy names, in the query that is gathered from the
request, and whether that query has no value at the key which says that a
record was passed, for each record that an exclusion of the policy names.
-/
def entityKey (policy : Policy) (message actor entity : Query) :
    List (Option Value) × List Bool :=
  (policy.keys.map (gather message actor entity),
    policy.excludedRecords.map fun record =>
      (gather message actor entity (markRecord record)).isNone)

/-- **Two requests that an answer for an entity is kept under alike get the
same answer from the policy.** -/
theorem allowsEntity_congr_entityKey
    (hkey : policy.entityKey message actor entity =
      policy.entityKey otherMessage otherActor otherEntity) :
    policy.AllowsEntity message actor entity ↔
      policy.AllowsEntity otherMessage otherActor otherEntity := by
  unfold entityKey at hkey
  have hboth := Prod.mk.inj hkey
  exact allowsEntity_congr (List.map_inj_left.mp hboth.1) (List.map_inj_left.mp hboth.2)

/-- **What an answer of a policy for a message that names no entity is kept
under**: the value of each key that the policy names, in the query that is
gathered from the message and the facts about the request. -/
def messageKey (policy : Policy) (message actor : Query) : List (Option Value) :=
  policy.keys.map (gatherMessage message actor)

/-- **Two requests that an answer for a message is kept under alike get the
same answer from the policy.** -/
theorem allowsMessage_congr_messageKey
    (hkey : policy.messageKey message actor = policy.messageKey otherMessage otherActor) :
    policy.AllowsMessage message actor ↔ policy.AllowsMessage otherMessage otherActor :=
  allows_congr_keys (List.map_inj_left.mp hkey)

end Policy

end SenecaAccess
