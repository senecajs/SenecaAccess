import SenecaAccess.Stored

/-!
# Actors, and the reach of a user

Whose policies a user holds, and the scope that each is held in.

**An actor** is a kind and an id (`Actor`): a user, an organisation, a
project, a role, a group. The acting user is an actor of the kind `user`.

**Membership** says whose policies a user holds. A membership is a pair: a
member, and the actor that it is a member of (`Directory.memberships`). The
**reach** of a user is the user, and every actor that a chain of
memberships leads to from the user, in any number of steps
(`Directory.Reaches`). Every actor of the reach has a record, and so has
every actor on the chain that leads to it. So a user with no record has an
empty reach (`Directory.not_handsOn_of_no_record`), and a membership of an
actor with no record leads nowhere.

**Scope** says where a policy holds. The scope of an actor gives some kinds
an id (`Scope`). **The reach lists each actor with a scope that it is held
in** (`Directory.HeldIn`):

- The user is held in its own scope.
- An actor with a scope of its own is held in that scope, however it was
  reached.
- An actor with the empty scope is held where the actor that led to it is
  held.
- The user hands on the empty scope, and not its own. So a group that the
  user is a member of directly is held in the empty scope.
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

**A kept copy of a user's reach** lists the memberships of the actors that
the memberships lead to from the user, and nothing of any record
(`Directory.Faithful`). A faithful copy gives the reach that all the
memberships give (`Directory.heldIn_withMemberships`). The records are read
as they are, and not from the copy. `Directory.keptCopy` gives the faithful
copy, so a copy that is kept can be compared with it
(`Directory.faithful_keptCopy`).

**The scope of an actor comes from its own record**, under a configuration
that gives each kind of actor a sort (`KindSort`, `Kinds.scope`,
`Directory.ofRecords`). The scope gives the actor's own kind the actor's
id, where that kind is carried or chosen, and gives each other carried kind
the value of its ownership field on the record. A scope gives each kind one
id at most, where the configuration names each kind once
(`Kinds.nodup_kinds_scope`). An actor of a kind that the configuration does
not name has no scope, as an actor with no record has none.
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

theorem mem_insertNew {found : List α} {item other : α} :
    other ∈ insertNew found item ↔ other ∈ found ∨ other = item := by
  unfold insertNew
  split
  · rename_i hin
    constructor
    · exact .inl
    · rintro (hmem | rfl)
      · exact hmem
      · exact hin
  · simp

theorem mem_addNew : ∀ {more found : List α} {item : α},
    item ∈ addNew found more ↔ item ∈ found ∨ item ∈ more
  | [], found, item => by simp [addNew]
  | head :: tail, found, item => by
    show item ∈ addNew (insertNew found head) tail ↔ _
    rw [mem_addNew, mem_insertNew, List.mem_cons, or_assoc]

theorem nodup_insertNew {found : List α} {item : α} (hnodup : found.Nodup) :
    (insertNew found item).Nodup := by
  unfold insertNew
  split
  · exact hnodup
  · rename_i hout
    exact List.nodup_append.mpr ⟨hnodup, List.pairwise_singleton _ _,
      fun a ha b hb => by rw [List.mem_singleton.mp hb]; rintro rfl; exact hout ha⟩

theorem nodup_addNew : ∀ {more found : List α}, found.Nodup → (addNew found more).Nodup
  | [], _, hnodup => hnodup
  | _ :: tail, _, hnodup => nodup_addNew (more := tail) (nodup_insertNew hnodup)

theorem length_le_insertNew {found : List α} {item : α} :
    found.length ≤ (insertNew found item).length := by
  unfold insertNew
  split
  · exact Nat.le_refl _
  · simp

theorem length_le_addNew : ∀ {more found : List α}, found.length ≤ (addNew found more).length
  | [], _ => Nat.le_refl _
  | _ :: tail, _ => Nat.le_trans length_le_insertNew (length_le_addNew (more := tail))

/-- Adding only what a list holds already leaves it as it was. -/
theorem addNew_eq_self : ∀ {more found : List α}, (∀ item ∈ more, item ∈ found) →
    addNew found more = found
  | [], _, _ => rfl
  | head :: tail, found, hall => by
    show addNew (insertNew found head) tail = found
    have hhead : insertNew found head = found := by
      simp [insertNew, hall head List.mem_cons_self]
    rw [hhead]
    exact addNew_eq_self fun item hmem => hall item (List.mem_cons_of_mem _ hmem)

/-- Adding something that a list does not hold makes it longer. -/
theorem length_lt_addNew : ∀ {more found : List α} {item : α}, item ∈ more → item ∉ found →
    found.length < (addNew found more).length
  | head :: tail, found, item, hmem, hout => by
    show found.length < (addNew (insertNew found head) tail).length
    by_cases hhead : head ∈ found
    · have hsame : insertNew found head = found := by simp [insertNew, hhead]
      rw [hsame]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact absurd hhead hout
      · exact length_lt_addNew htail hout
    · have hlonger : found.length < (insertNew found head).length := by
        simp [insertNew, hhead]
      exact Nat.lt_of_lt_of_le hlonger (length_le_addNew (more := tail))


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
chain has a record.
-/
inductive HandsOn (dir : Directory) (user : Actor) : Actor → Scope → Prop
  /-- The user hands on the empty scope. -/
  | user {own : Scope} : dir.scope user = some own → HandsOn dir user user []
  /-- An actor that a member is a member of. -/
  | member {member actor : Actor} {handed own : Scope} :
      HandsOn dir user member handed → (member, actor) ∈ dir.memberships →
      dir.scope actor = some own → HandsOn dir user actor (handOn own handed)

/--
**An actor of the reach, with a scope that it is held in.** The user is held
in its own scope. An actor that a chain of memberships leads to is held in
its own scope, or where its own is empty, in the scope that the actor which
led to it hands on.
-/
def HeldIn (dir : Directory) (user actor : Actor) (scope : Scope) : Prop :=
  (actor = user ∧ dir.scope user = some scope) ∨
    ∃ member handed own, HandsOn dir user member handed ∧
      (member, actor) ∈ dir.memberships ∧ dir.scope actor = some own ∧
      scope = handOn own handed

/-- An actor is in the reach of a user when it is held in some scope. -/
def Reaches (dir : Directory) (user actor : Actor) : Prop :=
  ∃ scope, HeldIn dir user actor scope

/-- Every actor that hands on has a record. -/
theorem HandsOn.isSome (h : HandsOn dir user actor handed) : (dir.scope actor).isSome := by
  cases h with
  | user hown => simp [hown]
  | member _ _ hown => simp [hown]

/-- A user with no record reaches nothing, not even itself. -/
theorem not_handsOn_of_no_record (hnone : dir.scope user = none) :
    ¬ HandsOn dir user actor handed := by
  intro h
  induction h with
  | user hown => rw [hnone] at hown; cases hown
  | member _ _ _ ih => exact ih

/-- The steps one membership adds from what an actor hands on. -/
def next (dir : Directory) (from_ : Actor × Scope) : List (Actor × Scope) :=
  dir.memberships.filterMap fun pair =>
    if pair.1 = from_.1 then (dir.scope pair.2).map fun own => (pair.2, handOn own from_.2)
    else none

/-- What `next` lists. -/
theorem mem_next {from_ to : Actor × Scope} :
    to ∈ dir.next from_ ↔ ∃ own, (from_.1, to.1) ∈ dir.memberships ∧
      dir.scope to.1 = some own ∧ to.2 = handOn own from_.2 := by
  unfold next
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨pair, hpair, hsome⟩
    by_cases hsame : pair.1 = from_.1
    · simp only [hsame, ↓reduceIte, Option.map_eq_some_iff] at hsome
      obtain ⟨own, hown, rfl⟩ := hsome
      exact ⟨own, by rw [← hsame]; exact hpair, hown, rfl⟩
    · simp [hsame] at hsome
  · rintro ⟨own, hmember, hown, hscope⟩
    refine ⟨(from_.1, to.1), hmember, ?_⟩
    simp only [↓reduceIte, hown, Option.map_some]
    rw [← hscope]


/-! ### Listing what hands on -/

/-- A list of what hands on is closed when it holds every step from what it
holds. -/
def Closed (dir : Directory) (found : List (Actor × Scope)) : Prop :=
  ∀ from_ ∈ found, ∀ to ∈ dir.next from_, to ∈ found

/-- One round of the walk: every step from what is found is added. -/
def grow (dir : Directory) (found : List (Actor × Scope)) : List (Actor × Scope) :=
  addNew found (found.flatMap dir.next)

/-- The walk: rounds until one finds nothing new, and as many as the fuel
at most. -/
def closure (dir : Directory) : Nat → List (Actor × Scope) → List (Actor × Scope)
  | 0, found => found
  | fuel + 1, found =>
    if (dir.grow found).length = found.length then found else closure dir fuel (dir.grow found)

/-- Every pair that a walk from a user can find: the user and each actor
that some actor is a member of, each with the empty scope and with the scope
of each such actor. -/
def candidates (dir : Directory) (user : Actor) : List (Actor × Scope) :=
  (user :: dir.memberships.map (·.2)).flatMap fun actor =>
    ([] :: (dir.memberships.map (·.2)).filterMap dir.scope).map fun scope => (actor, scope)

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
    (hto : to ∈ dir.next from_) : to ∈ dir.candidates user := by
  obtain ⟨own, hmember, hown, hscope⟩ := mem_next.mp hto
  refine mem_candidates.mpr ⟨.inr ⟨from_.1, hmember⟩, ?_⟩
  rw [hscope]
  unfold handOn
  split
  · exact (mem_candidates.mp hfrom).2
  · exact .inr ⟨from_.1, to.1, hmember, hown⟩

/-- What a round finds: what was found, and every step from it. -/
theorem mem_grow {found : List (Actor × Scope)} {pair : Actor × Scope} :
    pair ∈ dir.grow found ↔ pair ∈ found ∨ ∃ from_ ∈ found, pair ∈ dir.next from_ := by
  simp [grow, mem_addNew, List.mem_flatMap]

/-- A round changes nothing in a closed list. -/
theorem grow_eq_self {found : List (Actor × Scope)} (hclosed : dir.Closed found) :
    dir.grow found = found :=
  addNew_eq_self fun pair hmem => by
    obtain ⟨from_, hfrom, hto⟩ := List.mem_flatMap.mp hmem
    exact hclosed from_ hfrom pair hto

/-- A list that a round does not make longer is closed. -/
theorem closed_of_length_grow_eq {found : List (Actor × Scope)}
    (hsame : (dir.grow found).length = found.length) : dir.Closed found := by
  intro from_ hfrom to hto
  apply Classical.byContradiction
  intro hout
  have hlonger : found.length < (dir.grow found).length :=
    length_lt_addNew (List.mem_flatMap.mpr ⟨from_, hfrom, hto⟩) hout
  omega

/-- The walk changes nothing in a closed list. -/
theorem closure_eq_self : ∀ (fuel : Nat) {found : List (Actor × Scope)},
    dir.Closed found → dir.closure fuel found = found
  | 0, _, _ => rfl
  | fuel + 1, found, hclosed => by
    show (if (dir.grow found).length = found.length then found
      else dir.closure fuel (dir.grow found)) = found
    rw [grow_eq_self hclosed]
    simp

/-- **The walk ends.** With fuel for every candidate that is not yet found,
the walk gives a closed list, whatever cycles the memberships hold. -/
theorem closed_closure : ∀ (fuel : Nat) {found : List (Actor × Scope)},
    found.Nodup → (∀ pair ∈ found, pair ∈ dir.candidates user) →
    (dir.candidates user).length ≤ found.length + fuel →
    dir.Closed (dir.closure fuel found)
  | 0, found, hnodup, hsub, hfull => by
    intro from_ hfrom to hto
    show to ∈ found
    apply Classical.byContradiction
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
    show dir.Closed (if (dir.grow found).length = found.length then found
      else dir.closure fuel (dir.grow found))
    by_cases hsame : (dir.grow found).length = found.length
    · simp only [hsame, ↓reduceIte]
      exact closed_of_length_grow_eq hsame
    · simp only [hsame, ↓reduceIte]
      have hle : found.length ≤ (dir.grow found).length := length_le_addNew
      refine closed_closure fuel (nodup_addNew hnodup) ?_ (by omega)
      intro pair hmem
      rcases mem_grow.mp hmem with hmem | ⟨from_, hfrom, hto⟩
      · exact hsub pair hmem
      · exact next_mem_candidates (hsub from_ hfrom) hto

/-- A step from what hands on hands on. -/
theorem HandsOn.next {from_ to : Actor × Scope} (hfrom : HandsOn dir user from_.1 from_.2)
    (hto : to ∈ dir.next from_) : HandsOn dir user to.1 to.2 := by
  obtain ⟨own, hmember, hown, hscope⟩ := mem_next.mp hto
  rw [hscope]
  exact .member hfrom hmember hown

/-- The walk finds only what hands on, where it starts from such. -/
theorem handsOn_of_mem_closure : ∀ (fuel : Nat) {found : List (Actor × Scope)},
    (∀ pair ∈ found, HandsOn dir user pair.1 pair.2) →
    ∀ pair ∈ dir.closure fuel found, HandsOn dir user pair.1 pair.2
  | 0, _, hall => hall
  | fuel + 1, found, hall => by
    show ∀ pair ∈ (if (dir.grow found).length = found.length then found
      else dir.closure fuel (dir.grow found)), HandsOn dir user pair.1 pair.2
    split
    · exact hall
    · refine handsOn_of_mem_closure fuel (found := dir.grow found) ?_
      intro pair hmem
      rcases mem_grow.mp hmem with hmem | ⟨from_, hfrom, hto⟩
      · exact hall pair hmem
      · exact (hall from_ hfrom).next hto

/-- The walk keeps what it starts from. -/
theorem mem_closure_of_mem : ∀ (fuel : Nat) {found : List (Actor × Scope)} {pair : Actor × Scope},
    pair ∈ found → pair ∈ dir.closure fuel found
  | 0, _, _, hmem => hmem
  | fuel + 1, found, pair, hmem => by
    show pair ∈ (if (dir.grow found).length = found.length then found
      else dir.closure fuel (dir.grow found))
    split
    · exact hmem
    · exact mem_closure_of_mem fuel (mem_grow.mpr (.inl hmem))

/-- A closed list that holds the user's start holds everything that hands
on. -/
theorem mem_of_closed {found : List (Actor × Scope)} (hclosed : dir.Closed found)
    (hstart : (user, []) ∈ found) (h : HandsOn dir user actor handed) :
    (actor, handed) ∈ found := by
  induction h with
  | user _ => exact hstart
  | member _ hmember hown ih => exact hclosed _ ih _ (mem_next.mpr ⟨_, hmember, hown, rfl⟩)

/-- **What hands on from a user, as a list.** The walk starts from the user
with the empty scope, and has fuel for every candidate. A user with no
record gives nothing. -/
def handsOn (dir : Directory) (user : Actor) : List (Actor × Scope) :=
  if (dir.scope user).isSome then dir.closure (dir.candidates user).length [(user, [])] else []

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
      have hclosed : dir.Closed (dir.closure (dir.candidates user).length [(user, [])]) :=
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
  | some own => addNew [(user, own)] ((dir.handsOn user).flatMap dir.next)

/--
**The list is the reach.** An actor is listed with a scope exactly when it
is held in that scope. The list is finite, and the function ends, whatever
cycles the memberships hold.
-/
theorem mem_reach : (actor, scope) ∈ dir.reach user ↔ HeldIn dir user actor scope := by
  unfold reach HeldIn
  cases hown : dir.scope user with
  | none =>
    simp only [List.not_mem_nil, false_iff, reduceCtorEq, and_false, false_or, not_exists]
    rintro member handed own ⟨hhands, _⟩
    exact not_handsOn_of_no_record hown hhands
  | some own =>
    simp only [mem_addNew, List.mem_singleton, Prod.mk.injEq, List.mem_flatMap,
      Option.some.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨from_, hfrom, hto⟩)
      · exact .inl ⟨rfl, rfl⟩
      · obtain ⟨found, hmember, hfound, hscope⟩ := mem_next.mp hto
        exact .inr ⟨from_.1, from_.2, found, mem_handsOn.mp hfrom, hmember, hfound, hscope⟩
    · rintro (⟨rfl, rfl⟩ | ⟨member, handed, found, hhands, hmember, hfound, hscope⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨(member, handed), mem_handsOn.mpr hhands,
          mem_next.mpr ⟨found, hmember, hfound, hscope⟩⟩

/-- The list of a reach holds each pair once. -/
theorem nodup_reach : (dir.reach user).Nodup := by
  unfold reach
  split
  · exact List.nodup_nil
  · exact nodup_addNew (List.pairwise_singleton _ _)

/-! ### More memberships -/

variable {wider : Directory} {memberships copy : List (Actor × Actor)}

/-- With the same records and more memberships, what handed on still hands
on. -/
theorem HandsOn.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : HandsOn dir user actor handed) : HandsOn wider user actor handed := by
  induction h with
  | user hown => exact .user (by rw [hscope]; exact hown)
  | member _ hmember hown ih =>
    exact .member ih (hmore _ hmember) (by rw [hscope]; exact hown)

/--
**More memberships never take an actor out of a reach.** With the same
records and more memberships, an actor that was held in a scope is still
held in it.
-/
theorem HeldIn.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : HeldIn dir user actor scope) : HeldIn wider user actor scope := by
  rcases h with ⟨rfl, hown⟩ | ⟨member, handed, own, hhands, hmember, hown, hsame⟩
  · exact .inl ⟨rfl, by rw [hscope]; exact hown⟩
  · exact .inr ⟨member, handed, own, hhands.mono hscope hmore, hmore _ hmember,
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
  | member _ hmember _ ih => exact .member ih hmember

/--
**A kept copy of a user's reach is faithful** when it lists exactly the
memberships of the actors that the memberships lead to from the user. Each
pair is an actor that is led to, and an actor that it is a member of. The
copy holds nothing of any record.
-/
def Faithful (memberships : List (Actor × Actor)) (user : Actor)
    (copy : List (Actor × Actor)) : Prop :=
  ∀ pair, pair ∈ copy ↔ pair ∈ memberships ∧ Leads memberships user pair.1

/-- A directory that reads its memberships from a kept copy, and its
records as before. -/
def withMemberships (dir : Directory) (copy : List (Actor × Actor)) : Directory :=
  { dir with memberships := copy }

/-- What hands on in a directory hands on where the memberships are read
from a faithful copy. -/
theorem HandsOn.withMemberships (hfaithful : Faithful dir.memberships user copy)
    (h : HandsOn dir user actor handed) :
    HandsOn (dir.withMemberships copy) user actor handed := by
  induction h with
  | user hown => exact .user hown
  | member hprev hmember hown ih =>
    exact .member ih ((hfaithful _).mpr ⟨hmember, hprev.leads⟩) hown

/--
**A faithful copy gives the reach that the memberships give.** An actor is
held in a scope by the memberships of a faithful copy exactly when it is
held in that scope by all the memberships. The records are read as they
are, so an actor that the copy lists and that has no record is not reached.
-/
theorem heldIn_withMemberships (hfaithful : Faithful dir.memberships user copy) :
    HeldIn (dir.withMemberships copy) user actor scope ↔ HeldIn dir user actor scope := by
  constructor
  · exact HeldIn.mono (dir := dir.withMemberships copy) (wider := dir) rfl
      fun pair hmem => ((hfaithful pair).mp hmem).1
  · rintro (⟨rfl, hown⟩ | ⟨member, handed, own, hhands, hmember, hown, hsame⟩)
    · exact .inl ⟨rfl, hown⟩
    · exact .inr ⟨member, handed, own, hhands.withMemberships hfaithful,
        (hfaithful _).mpr ⟨hmember, hhands.leads⟩, hown, hsame⟩

/-- A faithful copy gives the list of the reach the same members. -/
theorem mem_reach_withMemberships (hfaithful : Faithful dir.memberships user copy) :
    (actor, scope) ∈ (dir.withMemberships copy).reach user ↔ (actor, scope) ∈ dir.reach user := by
  rw [mem_reach, mem_reach, heldIn_withMemberships hfaithful]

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
    | member _ hmember hown ih =>
      obtain ⟨hleads, rfl⟩ := ih
      have hempty : _ = _ := Option.some.inj hown
      subst hempty
      exact ⟨.member hleads hmember, rfl⟩
  · rintro ⟨hleads, rfl⟩
    induction hleads with
    | user => exact .user (own := []) rfl
    | member _ hmember ih => exact .member (own := []) ih hmember rfl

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
  /-- No entity carries the kind, and no context names it. -/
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

/-- The kinds of actor that the configuration names, each once. -/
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
**The scope of an actor, from its own record.** It gives each kind the id
that the actor and its record give it (`idOf`), in the order in which the
configuration names the kinds. There is no scope, as for an actor with no
record, where the configuration does not name the actor's kind, or where
the record does not give an id to a kind that the configuration says it
must.
-/
def scope (kinds : Kinds) (actor : Actor) (record : List (String × Value)) : Option Scope :=
  match kinds.kind actor.kind with
  | none => none
  | some own =>
    if own.requires.all (fun name => ((kinds.kind name).bind (idOf actor record)).isSome) then
      some (kinds.filterMap fun kind => (idOf actor record kind).map fun id => (kind.name, id))
    else none

/-- A scope from a record names only kinds of the configuration. -/
theorem mem_names_of_mem_scope {pair : String × Value}
    (hscope : kinds.scope actor record = some given) (hmem : pair ∈ given) :
    pair.1 ∈ kinds.map (·.name) := by
  unfold scope at hscope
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
  unfold Kinds.scope at hscope
  split at hscope
  · cases hscope
  · split at hscope
    · cases hscope
      exact nodup_scope_aux kinds hnodup
    · cases hscope

end Kinds

/-- **The directory that records and memberships give**, under a
configuration of kinds. The scope of an actor is the scope that its record
gives it, and an actor with no record has none. -/
def Directory.ofRecords (kinds : Kinds) (records : Actor → Option (List (String × Value)))
    (memberships : List (Actor × Actor)) : Directory :=
  { scope := fun actor => (records actor).bind (kinds.scope actor), memberships := memberships }

end SenecaAccess
