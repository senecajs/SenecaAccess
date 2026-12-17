import SenecaAccess.Stored

/-!
# Actors, and the reach of a user

Whose policies a user holds, and the scope that each is held in.

**An actor** is a kind and an id (`Actor`): a user, an organisation, a
project, a role, a group. The acting user is an actor of the kind `user`.
Nothing here asks that of the user: a reach is defined for any actor.

**Membership** says whose policies a user holds. A membership is a pair: a
member, and the actor that it is a member of (`Directory.memberships`). The
**reach** of a user is the user, and every actor that a chain of
memberships leads to from the user, in any number of steps
(`Directory.Reaches`). Every actor of the reach has a record
(`Directory.Reaches.isSome`), and so has every actor on the chain that
leads to it (`Directory.HandsOn.isSome`). So a user with no record has an
empty reach (`Directory.not_reaches_of_no_record`,
`Directory.reach_eq_nil_of_no_record`), and a membership of an actor with
no record leads nowhere.

**Scope** says where a policy holds. The scope of an actor gives some kinds
an id (`Scope`). **The reach lists each actor with a scope that it is held
in** (`Directory.HeldIn`):

- The user is held in its own scope, and in no other
  (`Directory.heldIn_user_iff`).
- An actor with a scope of its own is held in that scope, however it was
  reached.
- An actor with the empty scope is held where the actor that led to it is
  held.
- The user hands on the empty scope, and not its own
  (`Directory.HandsOn.eq_nil_of_user`). So a group that the user is a
  member of directly is held in the empty scope.
- No step of a chain leads to the user. A membership of another actor in
  the user is not followed in the user's own reach.
- An actor that two chains lead to can be held in two scopes.

This module says who is reached, and in which scope. It does not say what a
scope means for a request: where an entity or a message lies, and which
policies are in force for it.

**The reach is a finite list**, and the function that gives it ends,
whatever cycles the memberships hold (`Directory.reach`,
`Directory.mem_reach`). The list holds each pair once
(`Directory.nodup_reach`).

**More memberships never take an actor out of a reach**, nor out of a scope
that it is held in (`Directory.HeldIn.mono`,
`Directory.HeldIn.addMembership`).

**A kept copy of a user's reach** holds memberships, and nothing of any
record. It **covers** the reach when it holds only memberships, and holds
every membership of each actor that the user reaches (`Directory.Covers`).
A copy that covers the reach gives the reach that all the memberships give
(`Directory.heldIn_withMemberships`). The records are read as they are, and
not from the copy. Which copies cover a reach depends on the records, since
the records say which actors are reached. A copy is **faithful** when it
lists exactly the memberships of the actors that the memberships lead to
from the user, whatever records there are (`Directory.Faithful`). A
faithful copy covers the reach under any records
(`Directory.Faithful.covers`). `Directory.keptCopy` gives the faithful
copy, so a copy that is kept can be compared with it
(`Directory.faithful_keptCopy`).

**The scope of an actor comes from its own record**, under a configuration
that gives each kind of actor a sort (`KindSort`, `Kinds.scope`,
`Directory.ofRecords`). The scope gives the actor's own kind the actor's
id, where that kind is carried or chosen, and gives each other carried kind
the value of its ownership field on the record. A scope gives each kind one
id at most, where the configuration names each kind once
(`Kinds.nodup_kinds_scope`).

**Five actors have no scope**: an actor with no record, an actor of a kind
that the configuration does not name, an actor whose record lacks an
ownership field that the configuration says its kind must carry
(`Kind.requires`), an actor of a kind for which the configuration requires
what no record can give, and an actor that is no actor. A record gives an
id to a carried kind alone. So no actor has a scope where its kind requires
a plain kind, a chosen kind that is not its own, or a kind that the
configuration does not name.

**An actor whose id is the text `*` is no actor.** A pattern reads that text
as the star, which takes any value. An actor whose id is that text, or
whose record gives a kind that text as its id, counts as having no record
(`Kinds.NoActor`, `Kinds.scope_eq_none_of_noActor`). So a directory that is
read from records holds no such actor (`Directory.StarFree`,
`Directory.starFree_ofRecords`). In a directory that holds none, an actor
of that id is in no reach, and nothing is reached through it
(`Directory.StarFree.not_reaches_of_star`,
`Directory.StarFree.not_handsOn_of_star`). A user of that id reaches
nothing (`Directory.StarFree.reach_eq_nil_of_user_star`). And no scope that
an actor is held in gives a kind that id
(`Directory.StarFree.ne_star_of_heldIn`). A directory that is written by
hand may hold such an actor. Nothing here refuses it, and a theorem that
needs a directory with none says so.

**The configuration is not checked here.** Nothing refuses a configuration
that names a kind twice, or one that requires what no record can give. A
theorem that needs each kind named once says so.
-/

namespace SenecaAccess

open Patrun

variable {α : Type} [DecidableEq α]

/-- A list with one more element at its end, unless it holds it already. -/
def insertNew (found : List α) (item : α) : List α :=
  if item ∈ found then found else found ++ [item]

/-- A list with each element of another that it does not hold, added at its
end. -/
def addNew (found more : List α) : List α :=
  more.foldl insertNew found

/-- What `insertNew` holds: what the list held, and the element. -/
theorem mem_insertNew {found : List α} {item other : α} :
    other ∈ insertNew found item ↔ other ∈ found ∨ other = item := by
  unfold insertNew; split <;> simp_all [or_comm]

/-- What `addNew` holds: what the list held, and what was added. -/
theorem mem_addNew : ∀ {more found : List α} {item : α},
    item ∈ addNew found more ↔ item ∈ found ∨ item ∈ more
  | [], _, _ => by simp [addNew]
  | head :: tail, found, item => by
    show item ∈ addNew (insertNew found head) tail ↔ _
    rw [mem_addNew, mem_insertNew, List.mem_cons, or_assoc]

/-- Adding what a list holds already leaves it as it was. -/
theorem addNew_eq_self : ∀ {more found : List α}, (∀ item ∈ more, item ∈ found) →
    addNew found more = found
  | [], _, _ => rfl
  | head :: tail, found, hall => by
    show addNew (insertNew found head) tail = found
    rw [show insertNew found head = found by simp [insertNew, hall head List.mem_cons_self]]
    exact addNew_eq_self fun item hmem => hall item (List.mem_cons_of_mem _ hmem)

/-- `insertNew` keeps a list free of repeats. -/
theorem nodup_insertNew {found : List α} {item : α} (hnodup : found.Nodup) :
    (insertNew found item).Nodup := by
  unfold insertNew; split
  · exact hnodup
  · rename_i hout
    exact List.nodup_append.mpr ⟨hnodup, List.pairwise_singleton _ _,
      fun a ha b hb => by rw [List.mem_singleton.mp hb]; rintro rfl; exact hout ha⟩

/-- `addNew` keeps a list free of repeats. -/
theorem nodup_addNew : ∀ {more found : List α}, found.Nodup → (addNew found more).Nodup
  | [], _, hnodup => hnodup
  | _ :: tail, _, hnodup => nodup_addNew (more := tail) (nodup_insertNew hnodup)

/-- `insertNew` makes no list shorter. -/
theorem length_le_insertNew {found : List α} {item : α} :
    found.length ≤ (insertNew found item).length := by
  unfold insertNew; split <;> simp

/-- `addNew` makes no list shorter. -/
theorem length_le_addNew : ∀ {more found : List α}, found.length ≤ (addNew found more).length
  | [], _ => Nat.le_refl _
  | _ :: tail, _ => Nat.le_trans length_le_insertNew (length_le_addNew (more := tail))

/-- Adding something that a list does not hold makes it longer. -/
theorem length_lt_addNew : ∀ {more found : List α} {item : α}, item ∈ more → item ∉ found →
    found.length < (addNew found more).length
  | head :: tail, found, item, hmem, hout => by
    show found.length < (addNew (insertNew found head) tail).length
    by_cases hhead : head ∈ found
    · rw [show insertNew found head = found by simp [insertNew, hhead]]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact absurd hhead hout
      · exact length_lt_addNew htail hout
    · exact Nat.lt_of_lt_of_le (by simp [insertNew, hhead]) (length_le_addNew (more := tail))


/-- An actor: a kind and an id. -/
structure Actor where
  /-- The kind of the actor, a name from the configuration. -/
  kind : String
  /-- The id of the actor, a value. -/
  id : Value
  deriving DecidableEq, Repr

/-- A scope gives some kinds an id. The empty scope gives none. -/
abbrev Scope := List (String × Value)

/-- What the application's records say of actors: the scope of each actor
that has a record, and the memberships. -/
structure Directory where
  /-- The scope of an actor, where the actor has a record. -/
  scope : Actor → Option Scope
  /-- The memberships: each pair is a member and the actor it is a member
  of. -/
  memberships : List (Actor × Actor)

/-- The scope that an actor hands on: its own, or what it was handed where
its own is empty. -/
def handOn (own handed : Scope) : Scope :=
  if own = [] then handed else own

namespace Directory

variable {dir : Directory} {user actor member : Actor} {scope handed own : Scope}

/--
**What an actor hands on, along a chain of memberships from the user.** The
user hands on the empty scope. An actor that the chain reaches hands on its
own scope, or what it was handed where its own is empty. Every actor on the
chain has a record, and no step of a chain leads to the user.
-/
inductive HandsOn (dir : Directory) (user : Actor) : Actor → Scope → Prop
  /-- The user hands on the empty scope. -/
  | user {own : Scope} : dir.scope user = some own → HandsOn dir user user []
  /-- An actor that a member is a member of, and that is not the user. -/
  | member {member actor : Actor} {handed own : Scope} :
      HandsOn dir user member handed → (member, actor) ∈ dir.memberships →
      actor ≠ user → dir.scope actor = some own →
      HandsOn dir user actor (handOn own handed)

/--
**An actor of the reach, with a scope that it is held in.** The user is held
in its own scope. Any other actor that a chain of memberships leads to is
held in its own scope, or where its own is empty, in the scope that the
actor which led to it hands on.
-/
def HeldIn (dir : Directory) (user actor : Actor) (scope : Scope) : Prop :=
  (actor = user ∧ dir.scope user = some scope) ∨
    (actor ≠ user ∧ ∃ member handed own, HandsOn dir user member handed ∧
      (member, actor) ∈ dir.memberships ∧ dir.scope actor = some own ∧
      scope = handOn own handed)

/-- An actor is in the reach of a user when it is held in some scope. -/
def Reaches (dir : Directory) (user actor : Actor) : Prop :=
  ∃ scope, HeldIn dir user actor scope

/-- Every actor that hands on has a record. -/
theorem HandsOn.isSome (h : HandsOn dir user actor handed) : (dir.scope actor).isSome := by
  cases h with
  | user hown => simp [hown]
  | member _ _ _ hown => simp [hown]

/-- Nothing is handed on from a user with no record. -/
theorem not_handsOn_of_no_record (hnone : dir.scope user = none) :
    ¬ HandsOn dir user actor handed := by
  intro h
  induction h with
  | user hown => rw [hnone] at hown; cases hown
  | member _ _ _ _ ih => exact ih

/-- **The user hands on the empty scope, and no other.** -/
theorem HandsOn.eq_nil_of_user (h : HandsOn dir user user handed) : handed = [] := by
  cases h with
  | user _ => rfl
  | member _ _ hne _ => exact absurd rfl hne

/-- **The user is held in its own scope, and in no other.** -/
theorem heldIn_user_iff : HeldIn dir user user scope ↔ dir.scope user = some scope :=
  ⟨fun h => h.elim (fun hown => hown.2) (fun hchain => absurd rfl hchain.1),
    fun hown => .inl ⟨rfl, hown⟩⟩

/-- An actor that is held in a scope has a record. -/
theorem HeldIn.isSome (h : HeldIn dir user actor scope) : (dir.scope actor).isSome := by
  rcases h with ⟨hsame, hown⟩ | ⟨_, _, _, own, _, _, hown, _⟩
  · rw [hsame, hown]; rfl
  · rw [hown]; rfl

/-- **Every actor of a reach has a record.** -/
theorem Reaches.isSome (h : Reaches dir user actor) : (dir.scope actor).isSome :=
  let ⟨_, hheld⟩ := h
  hheld.isSome

/-- An actor is reached exactly when it hands on. -/
theorem reaches_iff_handsOn :
    Reaches dir user actor ↔ ∃ handed, HandsOn dir user actor handed := by
  constructor
  · rintro ⟨scope, ⟨hsame, hown⟩ | ⟨hne, member, handed, own, hhands, hmember, hown, _⟩⟩
    · rw [hsame]
      exact ⟨[], .user hown⟩
    · exact ⟨handOn own handed, .member hhands hmember hne hown⟩
  · rintro ⟨handed, h⟩
    cases h with
    | user hown => exact ⟨_, .inl ⟨rfl, hown⟩⟩
    | member hhands hmember hne hown =>
      exact ⟨_, .inr ⟨hne, _, _, _, hhands, hmember, hown, rfl⟩⟩

/-- **A user with no record reaches nothing**, not even itself. -/
theorem not_reaches_of_no_record (hnone : dir.scope user = none) :
    ¬ Reaches dir user actor := by
  intro h
  obtain ⟨handed, hhands⟩ := reaches_iff_handsOn.mp h
  exact not_handsOn_of_no_record hnone hhands

/-- The steps one membership adds from what an actor hands on. No step
leads to the user. -/
def next (dir : Directory) (user : Actor) (from_ : Actor × Scope) : List (Actor × Scope) :=
  dir.memberships.filterMap fun pair =>
    if pair.1 = from_.1 ∧ pair.2 ≠ user then
      (dir.scope pair.2).map fun own => (pair.2, handOn own from_.2)
    else none

/-- What `next` lists. -/
theorem mem_next {from_ to : Actor × Scope} :
    to ∈ dir.next user from_ ↔ ∃ own, (from_.1, to.1) ∈ dir.memberships ∧ to.1 ≠ user ∧
      dir.scope to.1 = some own ∧ to.2 = handOn own from_.2 := by
  unfold next
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨pair, hpair, hsome⟩
    split at hsome
    · rename_i hsame
      obtain ⟨own, hown, rfl⟩ := Option.map_eq_some_iff.mp hsome
      exact ⟨own, by rw [← hsame.1]; exact hpair, hsame.2, hown, rfl⟩
    · cases hsome
  · rintro ⟨own, hmember, hne, hown, hscope⟩
    refine ⟨(from_.1, to.1), hmember, ?_⟩
    show (if from_.1 = from_.1 ∧ to.1 ≠ user then
      (dir.scope to.1).map fun own => (to.1, handOn own from_.2) else none) = some to
    split
    · rw [hown]
      show some (to.1, handOn own from_.2) = some to
      rw [← hscope]
    · rename_i hnot
      exact absurd ⟨rfl, hne⟩ hnot


/-! ### Listing what hands on -/

/-- A list of what hands on is closed when it holds every step from what it
holds. -/
def Closed (dir : Directory) (user : Actor) (found : List (Actor × Scope)) : Prop :=
  ∀ from_ ∈ found, ∀ to ∈ dir.next user from_, to ∈ found

/-- One round of the walk: every step from what is found is added. -/
def grow (dir : Directory) (user : Actor) (found : List (Actor × Scope)) :
    List (Actor × Scope) :=
  addNew found (found.flatMap (dir.next user))

/-- The walk: rounds until one finds nothing new, and as many as the fuel
at most. -/
def closure (dir : Directory) (user : Actor) :
    Nat → List (Actor × Scope) → List (Actor × Scope)
  | 0, found => found
  | fuel + 1, found =>
    if (dir.grow user found).length = found.length then found
    else closure dir user fuel (dir.grow user found)

/-- Every pair that a walk from a user can find: the user and each actor
that some actor is a member of, each with the empty scope and with the scope
of each such actor. -/
def candidates (dir : Directory) (user : Actor) : List (Actor × Scope) :=
  (user :: dir.memberships.map (·.2)).flatMap fun actor =>
    ([] :: (dir.memberships.map (·.2)).filterMap dir.scope).map fun scope => (actor, scope)

/-- What the candidates are: the actor is the user or one that some actor is
a member of, and the scope is empty or that of such an actor. -/
theorem mem_candidates {pair : Actor × Scope} :
    pair ∈ dir.candidates user ↔
      (pair.1 = user ∨ ∃ member, (member, pair.1) ∈ dir.memberships) ∧
        (pair.2 = [] ∨ ∃ member actor, (member, actor) ∈ dir.memberships ∧
          dir.scope actor = some pair.2) := by
  obtain ⟨actor, scope⟩ := pair
  simp only [candidates, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq, Prod.exists, exists_eq_right]
  constructor
  · rintro ⟨found, hfound, held, hscope, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases hfound with rfl | ⟨member, hmember⟩
      · exact .inl rfl
      · exact .inr ⟨member, hmember⟩
    · rcases hscope with rfl | ⟨other, ⟨member, hmember⟩, hown⟩
      · exact .inl rfl
      · exact .inr ⟨member, other, hmember, hown⟩
  · rintro ⟨hactor, hscope⟩
    refine ⟨actor, ?_, scope, ?_, rfl, rfl⟩
    · rcases hactor with rfl | ⟨member, hmember⟩
      · exact .inl rfl
      · exact .inr ⟨member, hmember⟩
    · rcases hscope with rfl | ⟨member, other, hmember, hown⟩
      · exact .inl rfl
      · exact .inr ⟨other, ⟨member, hmember⟩, hown⟩

/-- A step from a candidate is a candidate. -/
theorem next_mem_candidates {from_ to : Actor × Scope} (hfrom : from_ ∈ dir.candidates user)
    (hto : to ∈ dir.next user from_) : to ∈ dir.candidates user := by
  obtain ⟨own, hmember, _, hown, hscope⟩ := mem_next.mp hto
  refine mem_candidates.mpr ⟨.inr ⟨from_.1, hmember⟩, ?_⟩
  rw [hscope]
  unfold handOn
  split
  · exact (mem_candidates.mp hfrom).2
  · exact .inr ⟨from_.1, to.1, hmember, hown⟩

/-- What a round finds: what was found, and every step from it. -/
theorem mem_grow {found : List (Actor × Scope)} {pair : Actor × Scope} :
    pair ∈ dir.grow user found ↔
      pair ∈ found ∨ ∃ from_ ∈ found, pair ∈ dir.next user from_ := by
  simp [grow, mem_addNew, List.mem_flatMap]

/-- A list that a round does not make longer is closed. -/
theorem closed_of_length_grow_eq {found : List (Actor × Scope)}
    (hsame : (dir.grow user found).length = found.length) : dir.Closed user found := by
  intro from_ hfrom to hto
  apply Decidable.byContradiction
  intro hout
  have hlonger : found.length < (dir.grow user found).length :=
    length_lt_addNew (List.mem_flatMap.mpr ⟨from_, hfrom, hto⟩) hout
  omega

/-- **The walk ends.** With fuel for every candidate that is not yet found,
the walk gives a closed list, whatever cycles the memberships hold. -/
theorem closed_closure : ∀ (fuel : Nat) {found : List (Actor × Scope)},
    found.Nodup → (∀ pair ∈ found, pair ∈ dir.candidates user) →
    (dir.candidates user).length ≤ found.length + fuel →
    dir.Closed user (dir.closure user fuel found)
  | 0, found, hnodup, hsub, hfull => by
    intro from_ hfrom to hto
    show to ∈ found
    apply Decidable.byContradiction
    intro hout
    have hlonger : (to :: found).length ≤ (dir.candidates user).length :=
      List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hout, hnodup⟩)
        (fun pair hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact next_mem_candidates (hsub from_ hfrom) hto
          · exact hsub pair hmem)
    simp only [List.length_cons] at hlonger
    omega
  | fuel + 1, found, hnodup, hsub, hfull => by
    show dir.Closed user (if (dir.grow user found).length = found.length then found
      else dir.closure user fuel (dir.grow user found))
    by_cases hsame : (dir.grow user found).length = found.length
    · simp only [hsame, ↓reduceIte]
      exact closed_of_length_grow_eq hsame
    · simp only [hsame, ↓reduceIte]
      have hle : found.length ≤ (dir.grow user found).length := length_le_addNew
      refine closed_closure fuel (nodup_addNew hnodup) ?_ (by omega)
      intro pair hmem
      rcases mem_grow.mp hmem with hmem | ⟨from_, hfrom, hto⟩
      · exact hsub pair hmem
      · exact next_mem_candidates (hsub from_ hfrom) hto

/-- A step from what hands on hands on. -/
theorem HandsOn.next {from_ to : Actor × Scope} (hfrom : HandsOn dir user from_.1 from_.2)
    (hto : to ∈ dir.next user from_) : HandsOn dir user to.1 to.2 := by
  obtain ⟨own, hmember, hne, hown, hscope⟩ := mem_next.mp hto
  rw [hscope]
  exact .member hfrom hmember hne hown

/-- The walk finds only what hands on, where it starts from such. -/
theorem handsOn_of_mem_closure : ∀ (fuel : Nat) {found : List (Actor × Scope)},
    (∀ pair ∈ found, HandsOn dir user pair.1 pair.2) →
    ∀ pair ∈ dir.closure user fuel found, HandsOn dir user pair.1 pair.2
  | 0, _, hall => hall
  | fuel + 1, found, hall => by
    show ∀ pair ∈ (if (dir.grow user found).length = found.length then found
      else dir.closure user fuel (dir.grow user found)), HandsOn dir user pair.1 pair.2
    split
    · exact hall
    · refine handsOn_of_mem_closure fuel (found := dir.grow user found) ?_
      intro pair hmem
      rcases mem_grow.mp hmem with hmem | ⟨from_, hfrom, hto⟩
      · exact hall pair hmem
      · exact (hall from_ hfrom).next hto

/-- The walk keeps what it starts from. -/
theorem mem_closure_of_mem : ∀ (fuel : Nat) {found : List (Actor × Scope)} {pair : Actor × Scope},
    pair ∈ found → pair ∈ dir.closure user fuel found
  | 0, _, _, hmem => hmem
  | fuel + 1, found, pair, hmem => by
    show pair ∈ (if (dir.grow user found).length = found.length then found
      else dir.closure user fuel (dir.grow user found))
    split
    · exact hmem
    · exact mem_closure_of_mem fuel (mem_grow.mpr (.inl hmem))

/-- A closed list that holds the user's start holds everything that hands
on. -/
theorem mem_of_closed {found : List (Actor × Scope)} (hclosed : dir.Closed user found)
    (hstart : (user, []) ∈ found) (h : HandsOn dir user actor handed) :
    (actor, handed) ∈ found := by
  induction h with
  | user _ => exact hstart
  | member _ hmember hne hown ih =>
    exact hclosed _ ih _ (mem_next.mpr ⟨_, hmember, hne, hown, rfl⟩)

/-- **What hands on from a user, as a list.** The walk starts from the user
with the empty scope, and has fuel for every candidate. A user with no
record gives nothing. -/
def handsOn (dir : Directory) (user : Actor) : List (Actor × Scope) :=
  if (dir.scope user).isSome then
    dir.closure user (dir.candidates user).length [(user, [])]
  else []

/-- **The walk lists exactly what hands on.** -/
theorem mem_handsOn : (actor, handed) ∈ dir.handsOn user ↔ HandsOn dir user actor handed := by
  unfold handsOn
  cases hown : dir.scope user with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
    exact not_handsOn_of_no_record hown
  | some own =>
    simp only [Option.isSome_some, ↓reduceIte]
    constructor
    · intro hmem
      exact handsOn_of_mem_closure _ (found := [(user, [])])
        (fun pair hpair => by
          rw [List.mem_singleton.mp hpair]
          exact .user hown) (actor, handed) hmem
    · intro h
      have hclosed :
          dir.Closed user (dir.closure user (dir.candidates user).length [(user, [])]) :=
        closed_closure (user := user) _ (List.pairwise_singleton _ _)
          (fun pair hpair => by
            rw [List.mem_singleton.mp hpair]
            exact mem_candidates.mpr ⟨.inl rfl, .inl rfl⟩)
          (by simp)
      exact mem_of_closed hclosed (mem_closure_of_mem _ (List.mem_singleton.mpr rfl)) h

/--
**The reach of a user, as a list**: each actor with a scope that it is held
in, each pair once. The user comes first, with its own scope. A user with no
record has an empty reach.
-/
def reach (dir : Directory) (user : Actor) : List (Actor × Scope) :=
  match dir.scope user with
  | none => []
  | some own => addNew [(user, own)] ((dir.handsOn user).flatMap (dir.next user))

/--
**The list is the reach.** An actor is listed with a scope exactly when it
is held in that scope. The list is finite, and the function ends, whatever
cycles the memberships hold.
-/
theorem mem_reach : (actor, scope) ∈ dir.reach user ↔ HeldIn dir user actor scope := by
  unfold reach HeldIn
  cases hown : dir.scope user with
  | none =>
    simp only [List.not_mem_nil, false_iff]
    rintro (⟨_, hsome⟩ | ⟨_, member, handed, own, hhands, _⟩)
    · cases hsome
    · exact not_handsOn_of_no_record hown hhands
  | some own =>
    simp only [mem_addNew, List.mem_singleton, Prod.mk.injEq, List.mem_flatMap,
      Option.some.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨from_, hfrom, hto⟩)
      · exact .inl ⟨rfl, rfl⟩
      · obtain ⟨found, hmember, hne, hfound, hscope⟩ := mem_next.mp hto
        exact .inr ⟨hne, from_.1, from_.2, found, mem_handsOn.mp hfrom, hmember, hfound,
          hscope⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, member, handed, found, hhands, hmember, hfound, hscope⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨(member, handed), mem_handsOn.mpr hhands,
          mem_next.mpr ⟨found, hmember, hne, hfound, hscope⟩⟩

/-- The list of a reach holds each pair once. -/
theorem nodup_reach : (dir.reach user).Nodup := by
  unfold reach
  split
  · exact List.nodup_nil
  · exact nodup_addNew (List.pairwise_singleton _ _)

/-- **A user with no record has an empty reach.** -/
theorem reach_eq_nil_of_no_record (hnone : dir.scope user = none) : dir.reach user = [] := by
  unfold reach
  rw [hnone]

/-! ### An id that is the text `*` -/

/--
**A directory with no actor whose id is the text `*`.** No actor with that id has a
record, and no scope of an actor gives a kind that id. A directory that is
read from records is one (`Directory.starFree_ofRecords`).
-/
def StarFree (dir : Directory) : Prop :=
  ∀ actor own, dir.scope actor = some own → actor.id ≠ star ∧ ∀ pair ∈ own, pair.2 ≠ star

/-- In such a directory, an actor whose id is the text `*` has no record. -/
theorem StarFree.scope_eq_none (hfree : dir.StarFree) (hid : actor.id = star) :
    dir.scope actor = none := by
  cases hscope : dir.scope actor with
  | none => rfl
  | some own => exact absurd hid (hfree actor own hscope).1

/-- **Nothing is reached through an actor whose id is the text `*`**: in
such a directory it is on no chain of memberships, and hands nothing on. -/
theorem StarFree.not_handsOn_of_star (hfree : dir.StarFree) (hid : actor.id = star) :
    ¬ HandsOn dir user actor handed := by
  intro h
  have hsome := h.isSome
  rw [hfree.scope_eq_none hid] at hsome
  cases hsome

/-- **An actor whose id is the text `*` is in no reach**, in such a
directory. -/
theorem StarFree.not_reaches_of_star (hfree : dir.StarFree) (hid : actor.id = star) :
    ¬ Reaches dir user actor := by
  intro h
  have hsome := h.isSome
  rw [hfree.scope_eq_none hid] at hsome
  cases hsome

/-- **A user whose id is the text `*` reaches nothing**, in such a
directory: not even itself. -/
theorem StarFree.not_reaches_of_user_star (hfree : dir.StarFree) (hid : user.id = star) :
    ¬ Reaches dir user actor :=
  not_reaches_of_no_record (hfree.scope_eq_none hid)

/-- So the reach of such a user is empty. -/
theorem StarFree.reach_eq_nil_of_user_star (hfree : dir.StarFree) (hid : user.id = star) :
    dir.reach user = [] :=
  reach_eq_nil_of_no_record (hfree.scope_eq_none hid)

/-- Any pair property held by every actor's own scope is held by every pair handed on. -/
theorem HandsOn.forall_mem {P : String × Value → Prop}
    (hall : ∀ actor own, dir.scope actor = some own → ∀ pair ∈ own, P pair)
    (h : HandsOn dir user actor handed) : ∀ pair ∈ handed, P pair := by
  induction h with
  | user _ => exact fun _ hmem => absurd hmem List.not_mem_nil
  | member _ _ _ hown ih =>
    intro pair hmem; unfold handOn at hmem; split at hmem
    · exact ih pair hmem
    · exact hall _ _ hown pair hmem

/-- Any pair property held by every actor's own scope is held by every pair in a held scope. -/
theorem HeldIn.forall_mem {P : String × Value → Prop}
    (hall : ∀ actor own, dir.scope actor = some own → ∀ pair ∈ own, P pair)
    (h : HeldIn dir user actor scope) : ∀ pair ∈ scope, P pair := by
  rcases h with ⟨_, hown⟩ | ⟨_, _, _, _, hhands, _, hown, rfl⟩
  · exact hall _ _ hown
  · intro pair hmem; unfold handOn at hmem; split at hmem
    · exact hhands.forall_mem hall pair hmem
    · exact hall _ _ hown pair hmem

/-- In such a directory, what an actor hands on gives no kind the id
`*`. -/
theorem StarFree.ne_star_of_handsOn (hfree : dir.StarFree)
    (h : HandsOn dir user actor handed) : ∀ pair ∈ handed, pair.2 ≠ star :=
  h.forall_mem fun a o hs => (hfree a o hs).2

/-- **In such a directory, no scope that an actor is held in gives a kind
the id `*`.** -/
theorem StarFree.ne_star_of_heldIn (hfree : dir.StarFree) (h : HeldIn dir user actor scope) :
    ∀ pair ∈ scope, pair.2 ≠ star :=
  h.forall_mem fun a o hs => (hfree a o hs).2

/-! ### More memberships -/

variable {wider : Directory} {memberships copy : List (Actor × Actor)}

/-- With the same records and more memberships, what handed on still hands
on. -/
theorem HandsOn.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : HandsOn dir user actor handed) : HandsOn wider user actor handed := by
  induction h with
  | user hown => exact .user (by rw [hscope]; exact hown)
  | member _ hmember hne hown ih =>
    exact .member ih (hmore _ hmember) hne (by rw [hscope]; exact hown)

/--
**More memberships never take an actor out of a reach.** With the same
records and more memberships, an actor that was held in a scope is still
held in it.
-/
theorem HeldIn.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : HeldIn dir user actor scope) : HeldIn wider user actor scope := by
  rcases h with ⟨rfl, hown⟩ | ⟨hne, member, handed, own, hhands, hmember, hown, hsame⟩
  · exact .inl ⟨rfl, by rw [hscope]; exact hown⟩
  · exact .inr ⟨hne, member, handed, own, hhands.mono hscope hmore, hmore _ hmember,
      by rw [hscope]; exact hown, hsame⟩

/-- With the same records and more memberships, an actor that was reached
is still reached. -/
theorem Reaches.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : Reaches dir user actor) : Reaches wider user actor :=
  let ⟨scope, hheld⟩ := h
  ⟨scope, hheld.mono hscope hmore⟩

/-- A directory with one more membership. -/
def addMembership (dir : Directory) (member joined : Actor) : Directory :=
  { dir with memberships := (member, joined) :: dir.memberships }

/-- **A new membership never takes an actor out of a reach**, nor out of a
scope that it is held in. -/
theorem HeldIn.addMembership (h : HeldIn dir user actor scope) (member joined : Actor) :
    HeldIn (dir.addMembership member joined) user actor scope :=
  HeldIn.mono (dir := dir) (wider := dir.addMembership member joined) rfl
    (fun _ hmem => List.mem_cons_of_mem _ hmem) h

/-! ### The kept copy -/

/-- A chain of memberships leads from a user to an actor, whatever records
there are. -/
inductive Leads (memberships : List (Actor × Actor)) (user : Actor) : Actor → Prop
  /-- The user is led to by the chain of no steps. -/
  | user : Leads memberships user user
  /-- An actor that a member is a member of. -/
  | member {member actor : Actor} :
      Leads memberships user member → (member, actor) ∈ memberships →
      Leads memberships user actor

/-- What hands on is led to. -/
theorem HandsOn.leads (h : HandsOn dir user actor handed) :
    Leads dir.memberships user actor := by
  induction h with
  | user _ => exact .user
  | member _ hmember _ _ ih => exact .member ih hmember

/-- What is reached is led to. -/
theorem Reaches.leads (h : Reaches dir user actor) : Leads dir.memberships user actor :=
  let ⟨_, hhands⟩ := reaches_iff_handsOn.mp h
  hhands.leads

/--
**A kept copy covers a user's reach** when it holds only memberships, and
holds every membership of each actor that the user reaches. The copy holds
nothing of any record.
-/
def Covers (dir : Directory) (user : Actor) (copy : List (Actor × Actor)) : Prop :=
  (∀ pair ∈ copy, pair ∈ dir.memberships) ∧
    ∀ pair ∈ dir.memberships, Reaches dir user pair.1 → pair ∈ copy

/--
**A kept copy is faithful** when it lists exactly the memberships of the
actors that the memberships lead to from the user, whatever records there
are. Each pair is an actor that is led to, and an actor that it is a member
of. Which copy is faithful depends on no record.
-/
def Faithful (memberships : List (Actor × Actor)) (user : Actor)
    (copy : List (Actor × Actor)) : Prop :=
  ∀ pair, pair ∈ copy ↔ pair ∈ memberships ∧ Leads memberships user pair.1

/-- **A faithful copy covers the reach, whatever the records are.** -/
theorem Faithful.covers (hfaithful : Faithful dir.memberships user copy) :
    Covers dir user copy :=
  ⟨fun pair hmem => ((hfaithful pair).mp hmem).1,
    fun pair hmem hreaches => (hfaithful pair).mpr ⟨hmem, hreaches.leads⟩⟩

/-- A directory that reads its memberships from a kept copy, and its
records as before. -/
def withMemberships (dir : Directory) (copy : List (Actor × Actor)) : Directory :=
  { dir with memberships := copy }

/-- What hands on in a directory hands on where the memberships are read
from a copy that covers the reach. -/
theorem HandsOn.withMemberships (hcovers : Covers dir user copy)
    (h : HandsOn dir user actor handed) :
    HandsOn (dir.withMemberships copy) user actor handed := by
  induction h with
  | user hown => exact .user hown
  | member hprev hmember hne hown ih =>
    exact .member ih (hcovers.2 _ hmember (reaches_iff_handsOn.mpr ⟨_, hprev⟩)) hne hown

/--
**A copy that covers the reach gives the reach that the memberships give.**
An actor is held in a scope by the memberships of the copy exactly when it
is held in that scope by all the memberships. The records are read as they
are, so an actor that the copy lists and that has no record is not reached.
-/
theorem heldIn_withMemberships (hcovers : Covers dir user copy) :
    HeldIn (dir.withMemberships copy) user actor scope ↔ HeldIn dir user actor scope := by
  constructor
  · exact HeldIn.mono (dir := dir.withMemberships copy) (wider := dir) rfl hcovers.1
  · rintro (⟨rfl, hown⟩ | ⟨hne, member, handed, own, hhands, hmember, hown, hsame⟩)
    · exact .inl ⟨rfl, hown⟩
    · exact .inr ⟨hne, member, handed, own, hhands.withMemberships hcovers,
        hcovers.2 _ hmember (reaches_iff_handsOn.mpr ⟨_, hhands⟩), hown, hsame⟩

/-- A copy that covers the reach gives the list of the reach the same
members. -/
theorem mem_reach_withMemberships (hcovers : Covers dir user copy) :
    (actor, scope) ∈ (dir.withMemberships copy).reach user ↔ (actor, scope) ∈ dir.reach user := by
  rw [mem_reach, mem_reach, heldIn_withMemberships hcovers]

/-- The directory in which every actor has a record with the empty scope.
Its walk follows the memberships alone. -/
def bare (memberships : List (Actor × Actor)) : Directory :=
  { scope := fun _ => some [], memberships := memberships }

/-- In the bare directory, what hands on is what the memberships lead to,
and it hands on the empty scope. -/
theorem handsOn_bare_iff :
    HandsOn (bare memberships) user actor handed ↔
      Leads memberships user actor ∧ handed = [] := by
  constructor
  · intro h
    induction h with
    | user _ => exact ⟨.user, rfl⟩
    | member _ hmember _ hown ih =>
      obtain ⟨hleads, rfl⟩ := ih
      have hempty : _ = _ := Option.some.inj hown
      subst hempty
      exact ⟨.member hleads hmember, rfl⟩
  · rintro ⟨hleads, rfl⟩
    induction hleads with
    | user => exact .user (own := []) rfl
    | @member _ actor _ hmember ih =>
      by_cases hsame : actor = user
      · rw [hsame]
        exact .user (own := []) rfl
      · exact .member (own := []) ih hmember hsame rfl

/--
**A copy covers the reach under every state of the records exactly when**
it holds only memberships, and holds every membership of each actor that
the memberships lead to from the user.
-/
theorem covers_of_any_records_iff :
    (∀ records : Actor → Option Scope,
        Covers { scope := records, memberships := memberships } user copy) ↔
      (∀ pair ∈ copy, pair ∈ memberships) ∧
        ∀ pair ∈ memberships, Leads memberships user pair.1 → pair ∈ copy := by
  constructor
  · intro h
    refine ⟨(h fun _ => some []).1, fun pair hmem hleads => ?_⟩
    exact (h fun _ => some []).2 pair hmem
      (reaches_iff_handsOn.mpr ⟨[], handsOn_bare_iff.mpr ⟨hleads, rfl⟩⟩)
  · rintro ⟨honly, hall⟩ records
    exact ⟨honly, fun pair hmem hreaches => hall pair hmem hreaches.leads⟩

/-- **The faithful copy, as a function of the memberships**: the memberships
of the actors that a walk of the memberships alone finds. A kept copy can be
compared with it. -/
def keptCopy (memberships : List (Actor × Actor)) (user : Actor) : List (Actor × Actor) :=
  memberships.filter fun pair => decide ((pair.1, ([] : Scope)) ∈ (bare memberships).handsOn user)

/-- **The copy that the function gives is faithful.** -/
theorem faithful_keptCopy : Faithful memberships user (keptCopy memberships user) := by
  intro pair
  simp only [keptCopy, List.mem_filter, decide_eq_true_eq]
  rw [mem_handsOn, handsOn_bare_iff]
  simp

end Directory

/-! ## Kinds, and the scope of an actor -/

/-- The sort of a kind of actor. The configuration gives each kind one. -/
inductive KindSort where
  /-- Entities carry an ownership field for the kind, under this name. -/
  | carried (field : String)
  /-- No entity carries the kind, and a context may name it. -/
  | chosen
  /-- No entity carries the kind, and no context is to name it. -/
  | plain
  deriving DecidableEq, Repr

/-- What the configuration says of one kind of actor. -/
structure Kind where
  /-- The name of the kind. -/
  name : String
  /-- The sort of the kind. -/
  sort : KindSort
  /-- The kinds that the record of an actor of this kind must give an id,
  by the ownership field of each. -/
  requires : List String := []
  deriving DecidableEq, Repr

/-- The kinds of actor that the configuration names. -/
abbrev Kinds := List Kind

namespace Kinds

variable {kinds : Kinds} {actor : Actor} {record : List (String × Value)} {given : Scope}

/-- What the configuration says of a kind, by its name. -/
def kind (kinds : Kinds) (name : String) : Option Kind :=
  kinds.find? fun kind => kind.name = name

/--
The id that an actor and its record give a kind. The actor's own kind is
given the actor's id, where that kind is carried or chosen. Any other
carried kind is given the value of its ownership field, where the record
holds that field. No other kind is given an id.
-/
def idOf (actor : Actor) (record : List (String × Value)) (kind : Kind) : Option Value :=
  if kind.name = actor.kind then
    match kind.sort with
    | .plain => none
    | _ => some actor.id
  else
    match kind.sort with
    | .carried field => record.lookup field
    | _ => none

/--
**What a record gives an actor, whatever its ids are.** It gives each kind
the id that the actor and its record give it (`idOf`), in the order in
which the configuration names the kinds. It gives nothing where the
configuration does not name the actor's kind, or where the actor and its
record do not give an id to a kind that the configuration says they must.
No record gives one where that kind is plain, is chosen and not the actor's
own, or is not named.
-/
def recordScope (kinds : Kinds) (actor : Actor) (record : List (String × Value)) :
    Option Scope :=
  match kinds.kind actor.kind with
  | none => none
  | some own =>
    if own.requires.all (fun name => ((kinds.kind name).bind (idOf actor record)).isSome) then
      some (kinds.filterMap fun kind => (idOf actor record kind).map fun id => (kind.name, id))
    else none

/-- A pair is of what a record gives an actor exactly where the actor and
the record give a kind of that name that id. -/
theorem mem_recordScope {pair : String × Value}
    (hgiven : kinds.recordScope actor record = some given) :
    pair ∈ given ↔
      ∃ kind ∈ kinds, kind.name = pair.1 ∧ idOf actor record kind = some pair.2 := by
  unfold recordScope at hgiven
  split at hgiven
  · cases hgiven
  · split at hgiven
    · cases hgiven
      simp only [List.mem_filterMap, Option.map_eq_some_iff]
      constructor
      · rintro ⟨kind, hkind, id, hid, rfl⟩
        exact ⟨kind, hkind, rfl, hid⟩
      · rintro ⟨kind, hkind, hname, hid⟩
        exact ⟨kind, hkind, pair.2, hid, by rw [hname]⟩
    · cases hgiven

/--
**An actor that is no actor.** Its id is the text `*`, or
the actor and its record give a kind that text as its id (`idOf`): a
carried kind other than the actor's own, by the ownership field of the
record.
-/
def NoActor (kinds : Kinds) (actor : Actor) (record : List (String × Value)) : Prop :=
  actor.id = star ∨ ∃ kind ∈ kinds, idOf actor record kind = some star

/-- Whether an actor is no actor can be computed. -/
instance decidableNoActor (kinds : Kinds) (actor : Actor) (record : List (String × Value)) :
    Decidable (kinds.NoActor actor record) := by
  unfold NoActor
  infer_instance

/-- Where a record gives an actor something, the actor is no actor exactly
where its id is the text `*`, or what the record gives it gives a kind that
text as its id. -/
theorem noActor_iff_of_recordScope (hgiven : kinds.recordScope actor record = some given) :
    kinds.NoActor actor record ↔ actor.id = star ∨ ∃ pair ∈ given, pair.2 = star := by
  unfold NoActor
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨kind, hkind, hstar⟩
    exact ⟨(kind.name, star), (mem_recordScope hgiven).mpr ⟨kind, hkind, rfl, hstar⟩, rfl⟩
  · rintro ⟨pair, hmem, hstar⟩
    obtain ⟨kind, hkind, -, hid⟩ := (mem_recordScope hgiven).mp hmem
    exact ⟨kind, hkind, by rw [hid, hstar]⟩

/--
**The scope of an actor, from its own record.** It is what the record gives
the actor (`recordScope`), unless the actor is no actor (`NoActor`). An
actor that is no actor has no scope, as an actor with no record has none
(statement 56).
-/
def scope (kinds : Kinds) (actor : Actor) (record : List (String × Value)) : Option Scope :=
  if kinds.NoActor actor record then none else kinds.recordScope actor record

/-- **An actor has a scope exactly when** it is an actor, and its record
gives it that scope. -/
theorem scope_eq_some_iff :
    kinds.scope actor record = some given ↔
      ¬ kinds.NoActor actor record ∧ kinds.recordScope actor record = some given := by
  unfold scope
  split
  · rename_i hnone
    simp [hnone]
  · rename_i hactor
    simp [hactor]

/-- The scope of an actor is what its record gives it. -/
theorem recordScope_of_scope (hscope : kinds.scope actor record = some given) :
    kinds.recordScope actor record = some given :=
  (scope_eq_some_iff.mp hscope).2

/-- **An actor that is no actor has no scope**, whatever its record
holds. -/
theorem scope_eq_none_of_noActor (hnone : kinds.NoActor actor record) :
    kinds.scope actor record = none := by
  unfold scope
  simp [hnone]

/-- An actor that is one has the scope that its record gives it. -/
theorem scope_eq_recordScope (hactor : ¬ kinds.NoActor actor record) :
    kinds.scope actor record = kinds.recordScope actor record := by
  unfold scope
  simp [hactor]

/-- **An actor whose id is the text `*` has no scope**, whatever its record
holds. -/
theorem scope_eq_none_of_id_star (hid : actor.id = star) : kinds.scope actor record = none :=
  scope_eq_none_of_noActor (.inl hid)

/-- **An actor whose record gives a kind the text `*` as its id has no
scope.** -/
theorem scope_eq_none_of_gives_star {kind : Kind} (hkind : kind ∈ kinds)
    (hstar : idOf actor record kind = some star) : kinds.scope actor record = none :=
  scope_eq_none_of_noActor (.inr ⟨kind, hkind, hstar⟩)

/-- An actor that has a scope has an id that is not the text `*`. -/
theorem id_ne_star_of_scope (hscope : kinds.scope actor record = some given) :
    actor.id ≠ star :=
  fun hid => (scope_eq_some_iff.mp hscope).1 (.inl hid)

/-- **No scope from a record gives a kind the text `*` as its id.** -/
theorem ne_star_of_mem_scope {pair : String × Value}
    (hscope : kinds.scope actor record = some given) (hmem : pair ∈ given) : pair.2 ≠ star := by
  obtain ⟨hactor, hgiven⟩ := scope_eq_some_iff.mp hscope
  exact fun hstar => hactor ((noActor_iff_of_recordScope hgiven).mpr (.inr ⟨pair, hmem, hstar⟩))

/-- **A scope from a record gives the actor itself exactly where its kind
is not plain.** It gives the actor's kind the actor's id exactly where the
configuration names a kind of the actor's name that is carried or chosen. -/
theorem own_mem_scope_iff (hscope : kinds.scope actor record = some given) :
    (actor.kind, actor.id) ∈ given ↔
      ∃ kind ∈ kinds, kind.name = actor.kind ∧ kind.sort ≠ .plain := by
  rw [mem_recordScope (recordScope_of_scope hscope)]
  constructor
  · rintro ⟨kind, hkind, hname, hid⟩
    refine ⟨kind, hkind, hname, fun hplain => ?_⟩
    unfold idOf at hid
    simp [show kind.name = actor.kind from hname, hplain] at hid
  · rintro ⟨kind, hkind, hname, hsort⟩
    refine ⟨kind, hkind, hname, ?_⟩
    unfold idOf
    cases hcase : kind.sort with
    | plain => exact absurd hcase hsort
    | chosen => simp [show kind.name = actor.kind from hname]
    | carried field => simp [show kind.name = actor.kind from hname]

/-- A scope from a record names only kinds of the configuration. -/
theorem mem_names_of_mem_scope {pair : String × Value}
    (hscope : kinds.scope actor record = some given) (hmem : pair ∈ given) :
    pair.1 ∈ kinds.map (·.name) := by
  have hscope := recordScope_of_scope hscope
  unfold recordScope at hscope
  split at hscope
  · cases hscope
  · split at hscope
    · cases hscope
      obtain ⟨kind, hkind, hsome⟩ := List.mem_filterMap.mp hmem
      obtain ⟨id, _, rfl⟩ := Option.map_eq_some_iff.mp hsome
      exact List.mem_map.mpr ⟨kind, hkind, rfl⟩
    · cases hscope

/-- The pairs that a list of kinds gives, for an actor and its record, name
each kind once where the kinds are named once. -/
theorem nodup_scope_aux : ∀ (kinds : Kinds), (kinds.map (·.name)).Nodup →
    ((kinds.filterMap fun kind =>
      (idOf actor record kind).map fun id => (kind.name, id)).map (·.1)).Nodup
  | [], _ => List.nodup_nil
  | kind :: rest, hnodup => by
    obtain ⟨hout, hrest⟩ := List.nodup_cons.mp hnodup
    have ih := nodup_scope_aux rest hrest
    rw [List.filterMap_cons]
    cases hid : idOf actor record kind with
    | none => simpa [hid] using ih
    | some id =>
      simp only [Option.map_some, List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      obtain ⟨pair, hpair, hname⟩ := List.mem_map.mp hmem
      obtain ⟨other, hother, hsome⟩ := List.mem_filterMap.mp hpair
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hsome
      exact hout (List.mem_map.mpr ⟨other, hother, hname⟩)

/-- **A scope from a record gives each kind one id at most**, where the
configuration names each kind once. -/
theorem nodup_kinds_scope (hnodup : (kinds.map (·.name)).Nodup)
    (hscope : kinds.scope actor record = some given) : (given.map (·.1)).Nodup := by
  have hscope := recordScope_of_scope hscope
  unfold Kinds.recordScope at hscope
  split at hscope
  · cases hscope
  · split at hscope
    · cases hscope
      exact nodup_scope_aux kinds hnodup
    · cases hscope

end Kinds

/-- **The directory that records and memberships give**, under a
configuration of kinds. The scope of an actor is the scope that it has from
its own record (`Kinds.scope`). An actor with no record has none, and
neither has an actor that is no actor. -/
def Directory.ofRecords (kinds : Kinds) (records : Actor → Option (List (String × Value)))
    (memberships : List (Actor × Actor)) : Directory :=
  { scope := fun actor => (records actor).bind (kinds.scope actor), memberships := memberships }

/-- **A directory that is read from records has no actor with the id `*`**
(statement 56): no actor with that id has a scope, and no scope gives a
kind that id. -/
theorem Directory.starFree_ofRecords {kinds : Kinds}
    {records : Actor → Option (List (String × Value))} {memberships : List (Actor × Actor)} :
    (Directory.ofRecords kinds records memberships).StarFree := by
  intro actor own hscope
  cases hrecord : records actor with
  | none =>
    simp only [Directory.ofRecords, hrecord, Option.bind_none] at hscope
    cases hscope
  | some record =>
    simp only [Directory.ofRecords, hrecord, Option.bind_some] at hscope
    exact ⟨Kinds.id_ne_star_of_scope hscope,
      fun _ hmem => Kinds.ne_star_of_mem_scope hscope hmem⟩

end SenecaAccess
