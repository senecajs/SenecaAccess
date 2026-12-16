import SenecaAccess.Naming
import SenecaAccess.Depends

/-!
# Where a request is, as the core writes it

A policy that is built for a scope reads where a request is from system
values, which the core writes and no caller can state. For each kind of
actor that the configuration names, the system value with the kind's name,
such as `$org`, holds the id that the completed context gives the kind, and
has no value where the completed context gives the kind none
(`Kinds.Placed`). `Kinds.placeValues` is what the core writes, and what it
writes says where the request is, whatever other system values it fills
(`Kinds.placed_requestFacts`). A name in a context that is not the name of
a kind writes nothing.

A request on an entity is placed by the system values of the chosen kinds
alone (`Kinds.PlacedChosen`). So the values that are written for a message,
where the completed context has the acting user, serve a request on an
entity as well, where the kind `user` is not a chosen kind
(`Kinds.UserNotChosen`, `Directory.placedChosen_of_placed_completedFor`).

**No stored pattern tests the context.** A policy as it is stored, or as
it is written by hand and defined, names no system value of a kind
(`Policy.NamesNoKind`). One that does is refused when it is defined
(`Policy.defineIn`, with the error `Policy.KindError.kind`), and the actor
of a stored policy that names one owns the policy that grants nothing
(`Policy.ownedByIn`). Whether a stored policy names one does not depend on
the user that it is built for (`StoredPolicy.namesNoKind_policy_congr`).

So the answer of such a policy is the same wherever the request is. Two
sets of facts about a request that differ only in the system values of the
kinds (`Kinds.SameApart`) get the same answer: from the entity check and
the message check of one policy (`Policy.allowsEntity_congr_placed`,
`Policy.allowsMessage_congr_placed`), and from a check in a context
(`Directory.allowsEntityIn_congr_placed`,
`Directory.allowsMessageIn_congr_placed`). The policies that
`Policy.ownedByIn` builds are such policies, so both hold of them with no
condition on the policies (`Directory.allowsEntityIn_ownedByIn_congr_placed`,
`Directory.allowsMessageIn_ownedByIn_congr_placed`). A context then changes
an answer only through "within", through the condition on a message's own
ids, and through which policies are in force. Where the context that names
more is consistent, and gives a chosen kind no more, naming more never
allows an entity that was refused, whatever the core writes for either
context (`Directory.AllowsEntityIn.of_more_placed`).

The pins that read these values are added when a policy is built for a
scope. They are in `SenecaAccess/Pinned.lean`. A pinned policy names system
values of kinds by construction, so it is never put to `Policy.defineIn`.
It can be defined in the sense of `Policy.Definable`.
-/

namespace SenecaAccess

open Patrun

/-- A lookup among the pairs whose key a test keeps finds what the lookup
finds among all the pairs, for a key that the test keeps. -/
theorem lookup_filter_fst {keep : String → Bool} {key : String} (hkeep : keep key = true) :
    ∀ (list : List (String × Value)),
      (list.filter fun pair => keep pair.1).lookup key = list.lookup key
  | [] => rfl
  | (name, id) :: tail => by
    have ih := lookup_filter_fst hkeep tail
    by_cases hhead : keep name = true
    · simp only [List.filter_cons, hhead, ↓reduceIte, List.lookup_cons, ih]
    · have hne : (key == name) = false :=
        beq_eq_false_iff_ne.mpr fun heq => hhead (heq ▸ hkeep)
      simp only [List.filter_cons, hhead, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, ih,
        hne]

/-- A list of pairs that gives each key one value at most gives a key the
value that a lookup finds for it. -/
theorem lookup_eq_some_iff_mem {scope : Scope} (hone : OneEach scope) {name : String}
    {id : Value} : scope.lookup name = some id ↔ (name, id) ∈ scope := by
  constructor
  · exact mem_of_lookup_eq_some
  · intro hmem
    cases hfound : scope.lookup name with
    | none =>
      have hsome := Directory.lookup_isSome_of_mem hmem
      rw [hfound] at hsome
      cases hsome
    | some found =>
      exact congrArg some (hone (name, found) (mem_of_lookup_eq_some hfound) (name, id) hmem rfl)

namespace Kinds

variable {kinds : Kinds} {completed : Scope} {acting other : Query}

/-- A kind that the configuration says something of is a kind that it
names. -/
theorem mem_names_of_kind {name : String} {kind : Kind} (hkind : kinds.kind name = some kind) :
    name ∈ kinds.map (·.name) := by
  unfold Kinds.kind at hkind
  have hname := List.find?_some hkind
  simp only [decide_eq_true_eq] at hname
  exact List.mem_map.mpr ⟨kind, List.mem_of_find?_eq_some hkind, hname⟩

/-- A kind that has a sort is a kind that the configuration names. -/
theorem mem_names_of_sort {name : String} {sort : KindSort}
    (hsort : (kinds.kind name).map Kind.sort = some sort) : name ∈ kinds.map (·.name) := by
  cases hkind : kinds.kind name with
  | none => rw [hkind] at hsort; cases hsort
  | some kind => exact mem_names_of_kind hkind

/--
**The system values say where a request is** when, for each kind that the
configuration names, the system value with the kind's name holds the id
that the completed context gives the kind, and has no value where the
completed context gives the kind none.
-/
def Placed (kinds : Kinds) (completed : Scope) (acting : Query) : Prop :=
  ∀ name ∈ kinds.map (·.name), acting (markSystem name) = completed.lookup name

/-- Whether the system values say where a request is can be computed. -/
instance decidablePlaced (kinds : Kinds) (completed : Scope) (acting : Query) :
    Decidable (kinds.Placed completed acting) := by
  unfold Placed
  infer_instance

/-- Where the system values say where a request is, and the completed
context gives each kind one id at most, the system value of a kind holds an
id exactly when the completed context gives the kind that id. -/
theorem Placed.eq_some_iff (hplaced : kinds.Placed completed acting) (hone : OneEach completed)
    {name : String} {id : Value} (hname : name ∈ kinds.map (·.name)) :
    acting (markSystem name) = some id ↔ (name, id) ∈ completed := by
  rw [hplaced name hname]
  exact lookup_eq_some_iff_mem hone

/--
**The system values say which chosen kinds a context gives** when that
holds of each chosen kind: the system value with the kind's name holds the
id that the completed context gives the kind, and has no value where the
completed context gives the kind none. A request on an entity is placed by
no other system value.
-/
def PlacedChosen (kinds : Kinds) (completed : Scope) (acting : Query) : Prop :=
  ∀ name ∈ kinds.map (·.name), (kinds.kind name).map Kind.sort = some .chosen →
    acting (markSystem name) = completed.lookup name

/-- **The kind `user` is not a chosen kind**: the configuration gives it
another sort, or does not name it. The completed context of a message gains
the acting user, and that then changes what no chosen kind is given. -/
def UserNotChosen (kinds : Kinds) : Prop :=
  (kinds.kind userKind).map Kind.sort ≠ some .chosen

/-- Whether the kind `user` is a chosen kind can be computed. -/
instance decidableUserNotChosen (kinds : Kinds) : Decidable kinds.UserNotChosen := by
  unfold UserNotChosen
  infer_instance

/-- Whether the system values say which chosen kinds a context gives can be
computed. -/
instance decidablePlacedChosen (kinds : Kinds) (completed : Scope) (acting : Query) :
    Decidable (kinds.PlacedChosen completed acting) := by
  unfold PlacedChosen
  infer_instance

/-- System values that say where a request is say which chosen kinds the
context gives. -/
theorem Placed.chosen (hplaced : kinds.Placed completed acting) :
    kinds.PlacedChosen completed acting :=
  fun name hname _ => hplaced name hname

/-- Where the system values say which chosen kinds a context gives, and the
completed context gives each kind one id at most, the system value of a
chosen kind holds an id exactly when the completed context gives the kind
that id. -/
theorem PlacedChosen.eq_some_iff (hplaced : kinds.PlacedChosen completed acting)
    (hone : OneEach completed) {name : String} {id : Value}
    (hsort : (kinds.kind name).map Kind.sort = some .chosen) :
    acting (markSystem name) = some id ↔ (name, id) ∈ completed := by
  rw [hplaced name (mem_names_of_sort hsort) hsort]
  exact lookup_eq_some_iff_mem hone

/--
**The system values that the core writes for where a request is**: each
pair of the completed context whose kind the configuration names, under the
kind's name. A pair whose name is not the name of a kind writes none.
-/
def placeValues (kinds : Kinds) (completed : Scope) : List (String × Value) :=
  completed.filter fun pair => decide (pair.1 ∈ kinds.map (·.name))

/--
**What the core writes says where the request is.** That holds whatever
other system values the core fills, where none of them has the name of a
kind, and whatever the record of the acting user holds.
-/
theorem placed_requestFacts {others actorFields : List (String × Value)}
    (hothers : ∀ pair ∈ others, pair.1 ∉ kinds.map (·.name)) :
    kinds.Placed completed
      (queryOf (requestFacts (kinds.placeValues completed ++ others) actorFields)) := by
  intro name hname
  rw [queryOf_requestFacts_markSystem]
  show (kinds.placeValues completed ++ others).lookup name = completed.lookup name
  have hnone : others.lookup name = none :=
    List.lookup_eq_none_iff.mpr fun pair hmem =>
      bne_iff_ne.mpr fun heq => hothers pair hmem (heq ▸ hname)
  rw [List.lookup_append, hnone, Option.or_none]
  exact lookup_filter_fst (keep := fun key => decide (key ∈ kinds.map (·.name)))
    (decide_eq_true hname) completed

/--
Two sets of facts about a request **differ only in where the request is**
when they give every key the same value, the system values of the kinds
apart.
-/
def SameApart (kinds : Kinds) (acting other : Query) : Prop :=
  ∀ key, (∀ name ∈ kinds.map (·.name), key ≠ markSystem name) → acting key = other key

end Kinds

/-- The gathered query has the same value for a key under two sets of facts
about the request that give the key the same value. -/
theorem gather_congr_acting {message acting other entity : Query} {key : Key}
    (hkey : acting key = other key) :
    gather message acting entity key = gather message other entity key := by
  simp only [gather, hkey]

/-! ## No stored pattern tests the context -/

namespace Policy

variable {kinds : Kinds} {policy : Policy} {message acting other entity : Query}

/--
**A policy names no system value of a kind** when no key of a pattern of the
policy is the system value with the name of a kind that the configuration
names.
-/
def NamesNoKind (kinds : Kinds) (policy : Policy) : Prop :=
  ∀ name ∈ kinds.map (·.name), markSystem name ∉ policy.keys

/-- Whether a policy names no system value of a kind can be computed. -/
instance decidableNamesNoKind (kinds : Kinds) (policy : Policy) :
    Decidable (policy.NamesNoKind kinds) := by
  unfold NamesNoKind
  infer_instance

/-- The policy that grants nothing names no system value of a kind. -/
theorem namesNoKind_nothing : nothing.NamesNoKind kinds :=
  fun _ _ hmem => absurd hmem List.not_mem_nil

/--
**The entity check of a policy that names no system value of a kind does
not read where the request is.** Two sets of facts about the request that
differ only in the system values of the kinds get the same answer.
-/
theorem allowsEntity_congr_placed (hnames : policy.NamesNoKind kinds)
    (hsame : kinds.SameApart acting other) :
    policy.AllowsEntity message acting entity ↔ policy.AllowsEntity message other entity := by
  have hkey : ∀ key ∈ policy.keys, acting key = other key := fun key hmem =>
    hsame key fun name hname heq => hnames name hname (heq ▸ hmem)
  have hmark : ∀ record, acting (markRecord record) = other (markRecord record) :=
    fun record => hsame _ fun name _ => markRecordField_ne_markSystem record "" name
  exact allows_asked_congr (fun key hmem => gather_congr_acting (hkey key hmem))
    fun key hmem => leftOut_congr (gather_congr_acting (hkey key hmem))
      fun record _ => gather_congr_acting (hmark record)

/--
**The message check of a policy that names no system value of a kind does
not read where the request is.**
-/
theorem allowsMessage_congr_placed (hnames : policy.NamesNoKind kinds)
    (hsame : kinds.SameApart acting other) :
    policy.AllowsMessage message acting ↔ policy.AllowsMessage message other :=
  allows_congr_keys fun key hmem =>
    gather_congr_acting (hsame key fun name hname heq => hnames name hname (heq ▸ hmem))

/-! ### The refusal when a policy is defined -/

/-- What is wrong with a policy that is not defined, where the
configuration names kinds. -/
inductive KindError where
  /-- The policy cannot be defined, for this reason. -/
  | policy (error : PolicyError)
  /-- The policy names the system value of the kind with this name. -/
  | kind (name : String)
  deriving DecidableEq, Repr

namespace KindError

/--
**An error is true of a policy.** `policy` is true when its error is true
of the policy. `kind` is true when the configuration names a kind with the
name that the error gives, and the policy names the system value with that
name.
-/
def Holds (kinds : Kinds) (policy : Policy) : KindError → Prop
  | .policy error => error.Holds policy
  | .kind name => name ∈ kinds.map (·.name) ∧ markSystem name ∈ policy.keys

end KindError

/--
**A policy as it is defined, where the configuration names kinds.** The
policy itself when it can be defined and names no system value of a kind.
Otherwise an error.

Which error an implementation reports, when several are true, is not
fixed. Any error that is true of the policy (`KindError.Holds`) is a right
one.
-/
def defineIn (kinds : Kinds) (policy : Policy) : Except KindError Policy :=
  match (kinds.map (·.name)).find? fun name => decide (markSystem name ∈ policy.keys) with
  | some name => .error (.kind name)
  | none =>
    match policy.define with
    | .ok defined => .ok defined
    | .error error => .error (.policy error)

/--
**A policy is defined exactly when** it names no system value of a kind and
can be defined. What is given back is the policy.
-/
theorem defineIn_eq_ok_iff {defined : Policy} :
    policy.defineIn kinds = .ok defined ↔
      policy.NamesNoKind kinds ∧ policy.Definable ∧ defined = policy := by
  unfold defineIn
  cases hfind : (kinds.map (·.name)).find? fun name => decide (markSystem name ∈ policy.keys) with
  | some name =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hnames
    have hbad := List.find?_some hfind
    simp only [decide_eq_true_eq] at hbad
    exact absurd hbad (hnames name (List.mem_of_find?_eq_some hfind))
  | none =>
    have hnames : policy.NamesNoKind kinds := fun name hname hmem => by
      have hall := List.find?_eq_none.mp hfind name hname
      simp only [decide_eq_true_eq] at hall
      exact hall hmem
    cases hdefine : policy.define with
    | ok given =>
      obtain ⟨hdefinable, rfl⟩ := define_eq_ok_iff.mp hdefine
      constructor
      · intro hok
        cases hok
        exact ⟨hnames, hdefinable, rfl⟩
      · rintro ⟨_, _, rfl⟩
        rfl
    | error raised =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hdefinable
      rw [define_of_definable hdefinable] at hdefine
      cases hdefine

/-- **An error of the definition is true of the policy.** -/
theorem holds_of_defineIn {error : KindError} (h : policy.defineIn kinds = .error error) :
    error.Holds kinds policy := by
  unfold defineIn at h
  cases hfind : (kinds.map (·.name)).find? fun name => decide (markSystem name ∈ policy.keys) with
  | some name =>
    rw [hfind] at h
    cases h
    have hbad := List.find?_some hfind
    simp only [decide_eq_true_eq] at hbad
    exact ⟨List.mem_of_find?_eq_some hfind, hbad⟩
  | none =>
    rw [hfind] at h
    cases hdefine : policy.define with
    | ok given =>
      rw [hdefine] at h
      cases h
    | error raised =>
      rw [hdefine] at h
      cases h
      exact holds_of_define hdefine

/--
**There is an error to raise exactly when a policy is not defined.** Some
error is true of a policy exactly when the policy names a system value of a
kind, or cannot be defined.
-/
theorem exists_holds_iff_not_defined :
    (∃ error : KindError, error.Holds kinds policy) ↔
      ¬ (policy.NamesNoKind kinds ∧ policy.Definable) := by
  constructor
  · rintro ⟨error, hholds⟩ ⟨hnames, hdefinable⟩
    cases error with
    | policy error => exact exists_holds_iff_not_definable.mp ⟨error, hholds⟩ hdefinable
    | kind name => exact hnames name hholds.1 hholds.2
  · intro hnot
    cases hdefine : policy.defineIn kinds with
    | ok given =>
      obtain ⟨hnames, hdefinable, _⟩ := defineIn_eq_ok_iff.mp hdefine
      exact absurd ⟨hnames, hdefinable⟩ hnot
    | error error => exact ⟨error, holds_of_defineIn hdefine⟩

/-! ### The policy that an actor owns -/

variable {stored : Actor → Option StoredPolicy} {user : Value} {actor : Actor}

/--
**The policy that an actor owns, where the configuration names kinds.** The
policy that the actor owns (`ownedBy`), where that policy names no system
value of a kind. Otherwise the policy that grants nothing, as for a stored
policy that cannot be built.
-/
def ownedByIn (kinds : Kinds) (stored : Actor → Option StoredPolicy) (user : Value)
    (actor : Actor) : Policy :=
  if (ownedBy stored user actor).NamesNoKind kinds then ownedBy stored user actor else nothing

/-- Where the policy that an actor owns names no system value of a kind, it
is the policy that the actor owns. -/
theorem ownedByIn_of_namesNoKind (hnames : (ownedBy stored user actor).NamesNoKind kinds) :
    ownedByIn kinds stored user actor = ownedBy stored user actor := by
  simp only [ownedByIn, hnames, ↓reduceIte]

/-- An actor with no stored policy owns the policy that grants nothing. -/
theorem ownedByIn_of_none (hnone : stored actor = none) :
    ownedByIn kinds stored user actor = nothing := by
  simp [ownedByIn, ownedBy_of_none hnone]

/-- **The policy that an actor owns names no system value of a kind.** -/
theorem namesNoKind_ownedByIn : (ownedByIn kinds stored user actor).NamesNoKind kinds := by
  unfold ownedByIn
  split
  · rename_i hnames
    exact hnames
  · exact namesNoKind_nothing

/-- **The policy that an actor owns can be defined.** -/
theorem definable_ownedByIn : (ownedByIn kinds stored user actor).Definable := by
  unfold ownedByIn
  split
  · exact definable_ownedBy
  · exact definable_nothing

end Policy

namespace StoredPolicy

variable {kinds : Kinds} {stored : StoredPolicy} {user other : Value}

/-- **Whether a stored policy names a system value of a kind does not
depend on the user.** -/
theorem namesNoKind_policy_congr :
    (stored.policy user).NamesNoKind kinds ↔ (stored.policy other).NamesNoKind kinds := by
  have hkeys : ∀ first second : Value, (stored.policy first).keys = (stored.policy second).keys :=
    fun first second => by
      unfold Policy.keys
      rw [List.flatMap_def, List.flatMap_def, keys_patterns_policy, keys_patterns_policy]
  unfold Policy.NamesNoKind
  rw [hkeys user other]

end StoredPolicy

/-! ## A check in a context -/

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy}
variable {user : Actor} {context more : Scope} {entityKind : EntityKind}
variable {message acting other entity : Query}

/--
**The system values that say where a message is serve a request on an
entity as well**, where the kind `user` is not a chosen kind. For a message
the completed context gains the acting user where it names no user, and
that changes what no chosen kind is given.
-/
theorem placedChosen_of_placed_completedFor (huser : kinds.UserNotChosen)
    (hplaced : kinds.Placed (dir.completedFor user context) acting) :
    kinds.PlacedChosen (dir.completed context) acting := by
  intro name hname hsort
  rw [hplaced name hname]
  unfold completedFor
  split
  · rfl
  · have hne : name ≠ userKind := fun heq => huser (heq ▸ hsort)
    have hnone : [(userKind, user.id)].lookup name = none :=
      List.lookup_eq_none_iff.mpr fun pair hmem =>
        bne_iff_ne.mpr fun heq =>
          hne (heq.trans (congrArg Prod.fst (List.mem_singleton.mp hmem)))
    rw [List.lookup_append, hnone, Option.or_none]

/--
**A request on an entity in a context does not read the system values of
the kinds**, where no policy names one. Two sets of facts about the request
that differ only in those values get the same answer.
-/
theorem allowsEntityIn_congr_placed (hnames : ∀ actor, (owned actor).NamesNoKind kinds)
    (hsame : kinds.SameApart acting other) :
    dir.AllowsEntityIn kinds owned user context entityKind message acting entity ↔
      dir.AllowsEntityIn kinds owned user context entityKind message other entity := by
  unfold AllowsEntityIn
  exact and_congr Iff.rfl (exists_congr fun actor =>
    and_congr Iff.rfl (Policy.allowsEntity_congr_placed (hnames actor) hsame))

/--
**A message in a context does not read the system values of the kinds**,
where no policy names one.
-/
theorem allowsMessageIn_congr_placed (hnames : ∀ actor, (owned actor).NamesNoKind kinds)
    (hsame : kinds.SameApart acting other) :
    dir.AllowsMessageIn kinds owned user context message acting ↔
      dir.AllowsMessageIn kinds owned user context message other := by
  unfold AllowsMessageIn
  exact and_congr Iff.rfl (exists_congr fun actor =>
    and_congr Iff.rfl (Policy.allowsMessage_congr_placed (hnames actor) hsame))

/--
**The policies that are built from stored policies do not read where the
request is.** For a request on an entity in a context, under the policies
that `Policy.ownedByIn` builds for a user, two sets of facts about the
request that differ only in the system values of the kinds get the same
answer. Nothing is asked of the stored policies: one that names such a
value gives the policy that grants nothing.
-/
theorem allowsEntityIn_ownedByIn_congr_placed {stored : Actor → Option StoredPolicy}
    {id : Value} (hsame : kinds.SameApart acting other) :
    dir.AllowsEntityIn kinds (Policy.ownedByIn kinds stored id) user context entityKind
        message acting entity ↔
      dir.AllowsEntityIn kinds (Policy.ownedByIn kinds stored id) user context entityKind
        message other entity :=
  allowsEntityIn_congr_placed (fun _ => Policy.namesNoKind_ownedByIn) hsame

/-- **Nor do they for a message that names no entity**, in a context. -/
theorem allowsMessageIn_ownedByIn_congr_placed {stored : Actor → Option StoredPolicy}
    {id : Value} (hsame : kinds.SameApart acting other) :
    dir.AllowsMessageIn kinds (Policy.ownedByIn kinds stored id) user context message acting ↔
      dir.AllowsMessageIn kinds (Policy.ownedByIn kinds stored id) user context message other :=
  allowsMessageIn_congr_placed (fun _ => Policy.namesNoKind_ownedByIn) hsame

/--
**Naming more never allows, whatever the core writes for where the request
is.** Take a consistent context that names more than another, and gives no
chosen kind that the other does not give. Where no policy names a system
value of a kind, a request that is allowed in it, under the system values
that are written for it, is allowed in the other, under those that are
written for the other.
-/
theorem AllowsEntityIn.of_more_placed (hnames : ∀ actor, (owned actor).NamesNoKind kinds)
    (hsame : kinds.SameApart acting other) (hconsistent : dir.Consistent more)
    (hsub : ∀ pair ∈ context, pair ∈ more)
    (hchosen : ∀ pair ∈ dir.completed more, (kinds.kind pair.1).map Kind.sort = some .chosen →
      pair ∈ dir.completed context)
    (h : dir.AllowsEntityIn kinds owned user more entityKind message other entity) :
    dir.AllowsEntityIn kinds owned user context entityKind message acting entity :=
  (allowsEntityIn_congr_placed hnames hsame).mpr (h.of_more hconsistent hsub hchosen)

end Directory

theorem EntityOperation.forall_iff_mem_entities {P : Query → Prop} {operation : EntityOperation} :
    operation.Forall P ↔ ∀ entity ∈ operation.entities, P entity := by
  cases operation <;> simp [EntityOperation.Forall, EntityOperation.entities]

theorem EntityOperation.forall_onlyKeys_iff {P : Query → Prop} {keys : List Key}
    {operation : EntityOperation} :
    (operation.onlyKeys keys).Forall P ↔
      operation.Forall (fun e => P (SenecaAccess.onlyKeys keys e)) := by
  cases operation <;> rfl

end SenecaAccess
