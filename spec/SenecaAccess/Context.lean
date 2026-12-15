import SenecaAccess.Applies

/-!
# The operation context, and the policies in force

The policy that applies counts every policy that a user holds
(`Directory.applies`). This module says which of them are asked for one
request. **A policy holds only inside a scope that its actor is held in.**

**The operation context** names some actors, one of a kind at most: the
organisation, the project or the user that the work is in. It is a scope
(`Scope`), and it is sent with the request. A sender cannot state it in the
message.

**Consistent, and completed.** The context is taken together with the
records of the actors that it names (`Directory.together`). They are
consistent when every actor that the context names has a record which
gives the actor itself (`Directory.GivesItself`), and together they give
each kind one id at most (`Directory.Consistent`). What they give together
is the completed context (`Directory.completed`). So a context that names
a project alone is completed with the organisation that the project lies
in. A context that is not consistent is not refused. Its completed context
gives the kind `user` alone, with the id that the context names for it.
For a message that names no entity, a completed context that gives no user
also gives the acting user (`Directory.completedFor`). The completed
context gives each kind one id at most, whatever was sent
(`Directory.oneEach_completed`, `Directory.oneEach_completedFor`).

**A plain kind.** The scope of a record gives the actor itself exactly
where the configuration names the actor's kind as carried or chosen
(`Kinds.own_mem_scope_iff`). So, among the scopes that records give, a
context that names a kind is not consistent where every kind of that name
in the configuration is plain
(`Directory.not_consistent_ofRecords_of_plain`). It is completed as its
user alone (`Directory.completed_ofRecords_of_plain`). Nothing else is
asked of a context: one that names only kinds which the configuration
names as carried or chosen is consistent exactly when every actor that it
names has a scope, and together they give each kind one id at most
(`Directory.consistent_ofRecords_iff`).

**Where a request lies.** The configuration says, for each kind of entity,
which kinds of actor it carries (`EntityKind`), and an entity carries a kind
by the value of one field (`Kinds.fieldOf`, `Kinds.carriedId`).

- An entity lies in a scope when it carries every carried kind of the
  scope, with the scope's id, and the completed context gives every chosen
  kind of the scope, with the scope's id (`Kinds.LiesIn`).
- A message that names no entity lies in a scope when the completed context
  gives every kind of the scope, with the scope's id (`MessageLiesIn`).
- Everything lies in the empty scope.

**Within.** An entity is within a context when, for each kind that the
context gives and the kind of entity carries, the entity carries the kind
with that id (`Kinds.Within`). A field with no value is not a match. This is
a condition of its own, beside the policy. It reads the completed context
where the context is consistent, and the context as it was sent where it is
not (`Directory.withinContext`).

**In force, and allowed.**

- The policy of an actor of the user's reach is in force for a request when
  the request lies in a scope that the actor is held in
  (`Directory.InForce`, `Directory.InForceMessage`).
- A request on an entity is allowed when the entity is within the context
  and a policy in force allows the entity (`Directory.AllowsEntityIn`). That
  is the entity check of the merge of the policies in force
  (`Directory.allowsEntityIn_iff`).
- An update is checked twice: the stored entity with the policies in force
  for it, and the updated entity with the policies in force for it
  (`Directory.AllowsOperationIn`).
- A list is checked one entity at a time, each with the policies in force
  for that entity (`Directory.visibleIn`).
- A message that names no entity is allowed when its own ids repeat the
  context as it was sent (`sentFor`, `Kinds.Repeats`), and a policy in
  force allows it by the message check (`Directory.AllowsMessageIn`). The
  context as it was sent is read from no record.

What is proved of them:

- **Ownership never grants.** Whatever is allowed in a context is allowed by
  the policy that applies to the user (`Directory.AllowsEntityIn.applies`,
  `Directory.AllowsOperationIn.applies`, `Directory.AllowsMessageIn.applies`,
  `Directory.mem_visible_of_mem_visibleIn`). Where an entity lies, and what
  the context names, only choose which of the policies that the user holds
  are asked.
- **An actor that is held only in scopes which contradict the completed
  context is in force for no entity that is within the context, and for no
  message in it** (`Directory.not_inForce_of_contradicts`,
  `Directory.not_inForceMessage_of_contradicts`).
- **A message's own ids are compared with what was sent.** A message that
  is allowed holds, in each ownership field, the id that the context names
  for the kind of the field, and the acting user's id in the user's field
  where the context names no user (`Directory.AllowsMessageIn.eq_of_mem`,
  `Directory.AllowsMessageIn.eq_user_of_lookup_eq_none`). A key for a kind
  that the context does not name is refused
  (`Directory.not_allowsMessageIn_of_not_named`). The rule then reads the
  directory for the actors in force alone: two directories in which the
  same actors are in force answer a message alike, with the same policy
  for each actor and the same facts about the request
  (`Directory.allowsMessageIn_congr_inForceMessage`).
- **A new membership never takes access away**, in a context as without one
  (`Directory.AllowsEntityIn.mono` and the theorems after it).
- **A kept copy that covers the reach gives the same answers**
  (`Directory.allowsEntityIn_withMemberships` and the theorems after it).
- **A context that is not consistent** is answered with the policies in
  force of the context that names its user alone. A message's own ids
  still have to repeat the context as it was sent, and an entity still has
  to be within it (`Directory.allowsMessageIn_of_not_consistent`,
  `Directory.allowsEntityIn_of_not_consistent`). Both ask that the record
  of the user which the context names gives that user and nothing else.
- **A user with no record is allowed nothing**
  (`Directory.not_allowsEntityIn_of_no_record`,
  `Directory.not_allowsMessageIn_of_no_record`).
- **A user whose id is the text `*` is allowed nothing**, in a directory
  with no actor of that id: no entity, no operation, no list and no message
  (`Directory.StarFree.not_allowsEntityIn_of_user_star` and the three
  theorems after it). A directory that is read from records is one
  (`Directory.starFree_ofRecords`). A context that names an actor of that
  id is not consistent there
  (`Directory.StarFree.not_consistent_of_names_star`).

This module states the rule. It does not state a bound, which a request
must also be allowed by. The policy that is built with the ids of a scope,
which gives the same answers from one merge, is in
`SenecaAccess/Pinned.lean`.
-/

namespace SenecaAccess

open Patrun

/-- The kind of the acting user. The configuration always names it. -/
def userKind : String := "user"

/-- A scope gives each kind one id at most. -/
def OneEach (scope : Scope) : Prop :=
  ∀ first ∈ scope, ∀ second ∈ scope, first.1 = second.1 → first.2 = second.2

/-- Whether a scope gives each kind one id at most can be computed. -/
instance decidableOneEach (scope : Scope) : Decidable (OneEach scope) := by
  unfold OneEach
  infer_instance

/-- A scope that holds one pair at most gives each kind one id at most. -/
theorem oneEach_of_length_le_one {scope : Scope} (hlength : scope.length ≤ 1) : OneEach scope := by
  intro first hfirst second hsecond _
  match scope, hlength, hfirst, hsecond with
  | [only], _, hfirst, hsecond =>
    rw [List.mem_singleton.mp hfirst, List.mem_singleton.mp hsecond]

/-- A scope whose pairs are all pairs of another gives each kind one id at
most where the other does. -/
theorem OneEach.of_subset {scope wider : Scope} (h : OneEach wider)
    (hsub : ∀ pair ∈ scope, pair ∈ wider) : OneEach scope :=
  fun first hfirst second hsecond hkind =>
    h first (hsub first hfirst) second (hsub second hsecond) hkind

/-- A pair that a lookup finds is a pair of the list. -/
theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {list : List (α × β)} {key : α} {value : β}, list.lookup key = some value →
      (key, value) ∈ list
  | head :: tail, key, value, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i heq
      have hhead : head = (key, value) := by
        cases head with
        | mk first second =>
          simp only [beq_iff_eq] at heq
          simp only [Option.some.injEq] at h
          rw [heq, h]
      rw [hhead]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

/-- The pair that a context names for the kind `user`, where it names one:
the first, should it name two. -/
def userAlone (context : Scope) : Scope :=
  match context.lookup userKind with
  | some id => [(userKind, id)]
  | none => []

/-- The pair is a pair of the context. -/
theorem mem_of_mem_userAlone {context : Scope} {pair : String × Value}
    (hmem : pair ∈ userAlone context) : pair ∈ context := by
  unfold userAlone at hmem
  split at hmem
  · rename_i id hlookup
    rw [List.mem_singleton.mp hmem]
    exact mem_of_lookup_eq_some hlookup
  · exact absurd hmem List.not_mem_nil

/-- It names the kind `user` alone. -/
theorem fst_of_mem_userAlone {context : Scope} {pair : String × Value}
    (hmem : pair ∈ userAlone context) : pair.1 = userKind := by
  unfold userAlone at hmem
  split at hmem
  · rw [List.mem_singleton.mp hmem]
  · exact absurd hmem List.not_mem_nil

namespace Directory

variable {dir wider : Directory} {user actor : Actor} {context scope : Scope}
variable {copy : List (Actor × Actor)}

/--
What a context and the records of the actors that it names give together:
each pair of the context, and each pair of the scope of each actor that it
names.
-/
def together (dir : Directory) (context : Scope) : Scope :=
  context ++ context.flatMap fun pair => (dir.scope ⟨pair.1, pair.2⟩).getD []

/-- What they give together: a pair of the context, or a pair of the scope
of an actor that the context names. -/
theorem mem_together {pair : String × Value} :
    pair ∈ dir.together context ↔ pair ∈ context ∨
      ∃ named ∈ context, ∃ own, dir.scope ⟨named.1, named.2⟩ = some own ∧ pair ∈ own := by
  unfold together
  rw [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hmem | ⟨named, hnamed, hpair⟩)
    · exact .inl hmem
    · cases hown : dir.scope ⟨named.1, named.2⟩ with
      | none => rw [hown] at hpair; exact absurd hpair List.not_mem_nil
      | some own => rw [hown] at hpair; exact .inr ⟨named, hnamed, own, hown, hpair⟩
  · rintro (hmem | ⟨named, hnamed, own, hown, hpair⟩)
    · exact .inl hmem
    · exact .inr ⟨named, hnamed, by rw [hown]; exact hpair⟩

/--
**An actor that its own record gives.** The actor has a record, and the
scope of the record gives the actor's kind the actor's id. A scope from a
record gives its actor exactly where the configuration names the actor's
kind as carried or chosen (`Kinds.own_mem_scope_iff`).
-/
def GivesItself (dir : Directory) (actor : Actor) : Prop :=
  match dir.scope actor with
  | some own => (actor.kind, actor.id) ∈ own
  | none => False

/-- Whether an actor's own record gives it can be computed. -/
instance decidableGivesItself (dir : Directory) (actor : Actor) :
    Decidable (dir.GivesItself actor) := by
  unfold GivesItself
  split <;> infer_instance

/-- An actor's own record gives it exactly when the actor has a scope, and
the scope gives the actor's kind the actor's id. -/
theorem givesItself_iff :
    dir.GivesItself actor ↔
      ∃ own, dir.scope actor = some own ∧ (actor.kind, actor.id) ∈ own := by
  unfold GivesItself
  cases dir.scope actor with
  | none => simp
  | some own => simp

/-- An actor that its own record gives has a record. -/
theorem GivesItself.isSome (h : dir.GivesItself actor) : (dir.scope actor).isSome := by
  obtain ⟨own, hown, -⟩ := givesItself_iff.mp h
  rw [hown]
  rfl

/--
**A context is consistent** when every actor that it names has a record
which gives the actor itself, and the context and those records together
give each kind one id at most. The first condition also states statement 58
of `sketch/access-resolution/plan.md`, section 1. By
`not_consistent_ofRecords_of_plain`, among the scopes that records give, a
context that names a kind is not consistent where every kind of that name
in the configuration is plain.
-/
def Consistent (dir : Directory) (context : Scope) : Prop :=
  (∀ pair ∈ context, dir.GivesItself ⟨pair.1, pair.2⟩) ∧ OneEach (dir.together context)

/-- Whether a context is consistent can be computed. -/
instance decidableConsistent (dir : Directory) (context : Scope) :
    Decidable (dir.Consistent context) := by
  unfold Consistent
  infer_instance

/-- Every actor that a consistent context names has a record. -/
theorem Consistent.isSome (h : dir.Consistent context) {pair : String × Value}
    (hmem : pair ∈ context) : (dir.scope ⟨pair.1, pair.2⟩).isSome :=
  (h.1 pair hmem).isSome

/-- **A context that names an actor which its own record does not give is
not consistent.** -/
theorem not_consistent_of_not_givesItself {pair : String × Value} (hmem : pair ∈ context)
    (hnot : ¬ dir.GivesItself ⟨pair.1, pair.2⟩) : ¬ dir.Consistent context :=
  fun h => hnot (h.1 pair hmem)

/--
**The completed context**, for a request on an entity. Where the context is
consistent, it is what the context and the records of the actors that it
names give together, each pair once. Where the context is not consistent,
it gives the kind `user` alone, with the id that the context names for it.
-/
def completed (dir : Directory) (context : Scope) : Scope :=
  if dir.Consistent context then addNew [] (dir.together context) else userAlone context

/-- The completed context of a consistent context. -/
theorem mem_completed_of_consistent (hconsistent : dir.Consistent context)
    {pair : String × Value} : pair ∈ dir.completed context ↔ pair ∈ dir.together context := by
  simp only [completed, hconsistent, ↓reduceIte, mem_addNew, List.not_mem_nil, false_or]

/-- **Completing a consistent context keeps what it names.** -/
theorem mem_completed_of_mem (hconsistent : dir.Consistent context) {pair : String × Value}
    (hmem : pair ∈ context) : pair ∈ dir.completed context :=
  (mem_completed_of_consistent hconsistent).mpr (mem_together.mpr (.inl hmem))

/-- **A context that is not consistent is completed with the kind `user`
alone.** It gives no organisation, no project and no chosen kind. -/
theorem fst_of_mem_completed (hnot : ¬ dir.Consistent context) {pair : String × Value}
    (hmem : pair ∈ dir.completed context) : pair.1 = userKind := by
  simp only [completed, hnot, ↓reduceIte] at hmem
  exact fst_of_mem_userAlone hmem

/-- **The completed context gives each kind one id at most**, whatever the
context. -/
theorem oneEach_completed : OneEach (dir.completed context) := by
  unfold completed
  split
  · rename_i hconsistent
    exact hconsistent.2.of_subset fun pair hmem => by simpa [mem_addNew] using hmem
  · apply oneEach_of_length_le_one
    unfold userAlone
    split <;> simp

/--
**The context that "within" reads**: the completed context where the
context is consistent, and the context as it was sent where it is not.
-/
def withinContext (dir : Directory) (context : Scope) : Scope :=
  if dir.Consistent context then dir.completed context else context

/-- What the completed context gives, the context that "within" reads gives
as well. -/
theorem mem_withinContext_of_mem_completed {pair : String × Value}
    (hmem : pair ∈ dir.completed context) : pair ∈ dir.withinContext context := by
  unfold withinContext
  split
  · exact hmem
  · rename_i hnot
    simp only [completed, hnot, ↓reduceIte] at hmem
    exact mem_of_mem_userAlone hmem

/-- What the context names, the context that "within" reads gives as
well. -/
theorem mem_withinContext_of_mem {pair : String × Value} (hmem : pair ∈ context) :
    pair ∈ dir.withinContext context := by
  unfold withinContext
  split
  · rename_i hconsistent
    exact mem_completed_of_mem hconsistent hmem
  · exact hmem

/--
**The completed context, for a message that names no entity.** Where the
completed context gives the kind `user` no id, it also gives that kind the
acting user's id.
-/
def completedFor (dir : Directory) (user : Actor) (context : Scope) : Scope :=
  if ((dir.completed context).lookup userKind).isSome then dir.completed context
  else dir.completed context ++ [(userKind, user.id)]

/-- **For a message, the completed context gives each kind one id at
most.** -/
theorem oneEach_completedFor : OneEach (dir.completedFor user context) := by
  unfold completedFor
  split
  · exact oneEach_completed
  · rename_i hnone
    have hno : ∀ pair ∈ dir.completed context, pair.1 ≠ userKind := by
      intro pair hmem hkind
      apply hnone
      cases hlookup : (dir.completed context).lookup userKind with
      | some _ => rfl
      | none =>
        have := List.lookup_eq_none_iff.mp hlookup pair hmem
        simp [hkind] at this
    intro first hfirst second hsecond hkind
    rcases List.mem_append.mp hfirst with hfirst | hfirst <;>
      rcases List.mem_append.mp hsecond with hsecond | hsecond
    · exact oneEach_completed first hfirst second hsecond hkind
    · rw [List.mem_singleton.mp hsecond] at hkind
      exact absurd hkind (hno first hfirst)
    · rw [List.mem_singleton.mp hfirst] at hkind
      exact absurd hkind.symm (hno second hsecond)
    · rw [List.mem_singleton.mp hfirst, List.mem_singleton.mp hsecond]

end Directory

/-- What the configuration says of one kind of entity. -/
structure EntityKind where
  /-- The kinds of actor whose ownership fields an entity of this kind
  carries. -/
  carries : List String := []
  /-- The kind of actor that an entity of this kind is the record of, where
  it is the record of an actor. -/
  recordOf : Option String := none
  /-- Whether the kind is on the configuration's list of the kinds of entity
  that no request made with a bounded credential may write. -/
  closed : Bool := false
  /-- Whether an empty `user` field of a new entity of this kind is filled
  from the acting user. The setting is for a kind of entity that a user
  alone owns. -/
  fillsUser : Bool := false
  /-- The fields by which a record of this kind names its policy and its
  bound. -/
  names : List String := []
  deriving DecidableEq, Repr

namespace Kinds

variable {kinds : Kinds} {entityKind : EntityKind} {entity : Query}
variable {context completed scope : Scope}

/--
**The field by which a kind of entity carries a kind of actor.** An entity
that is the record of an actor of the kind carries the kind by its own
`id`. Any other entity carries the kind by the kind's ownership field,
where the kind of entity is configured to carry it. Only a carried kind has
such a field: no entity carries a kind that is chosen or plain.
-/
def fieldOf (kinds : Kinds) (entityKind : EntityKind) (name : String) : Option String :=
  match (kinds.kind name).map Kind.sort with
  | some (.carried field) =>
    if entityKind.recordOf = some name then some "id"
    else if name ∈ entityKind.carries then some field else none
  | _ => none

/-- The id that an entity carries for a kind of actor: the value of the
field by which its kind carries that kind. -/
def carriedId (kinds : Kinds) (entityKind : EntityKind) (entity : Query) (name : String) :
    Option Value :=
  (kinds.fieldOf entityKind name).bind fun field => entity (markField field)

/--
**An entity is within a context** when, for each kind that the context
gives and the kind of entity carries, the entity carries the kind with that
id. A field with no value is not a match. A kind that the context does not
give puts no condition, and neither does a kind that the kind of entity
does not carry.
-/
def Within (kinds : Kinds) (context : Scope) (entityKind : EntityKind) (entity : Query) : Prop :=
  ∀ pair ∈ context, (kinds.fieldOf entityKind pair.1).isSome →
    kinds.carriedId entityKind entity pair.1 = some pair.2

/-- Whether an entity is within a context can be computed. -/
instance decidableWithin (kinds : Kinds) (context : Scope) (entityKind : EntityKind)
    (entity : Query) : Decidable (kinds.Within context entityKind entity) := by
  unfold Within
  infer_instance

/-- An entity that is within a context is within every context that gives
no more. -/
theorem Within.of_subset {narrower : Scope} (h : kinds.Within context entityKind entity)
    (hsub : ∀ pair ∈ narrower, pair ∈ context) : kinds.Within narrower entityKind entity :=
  fun pair hmem => h pair (hsub pair hmem)

/-- Everything is within the context that names nothing. -/
theorem within_nil : kinds.Within [] entityKind entity :=
  fun _ hmem => absurd hmem List.not_mem_nil

/--
What an entity and the completed context give one pair of a scope. A
carried kind is given by the entity, which carries it with the pair's id. A
chosen kind is given by the completed context. A kind that is neither is
given by nothing.
-/
def Gives (kinds : Kinds) (completed : Scope) (entityKind : EntityKind) (entity : Query)
    (pair : String × Value) : Prop :=
  match (kinds.kind pair.1).map Kind.sort with
  | some (.carried _) => kinds.carriedId entityKind entity pair.1 = some pair.2
  | some .chosen => pair ∈ completed
  | _ => False

/-- Whether a pair of a scope is given can be computed. -/
instance decidableGives (kinds : Kinds) (completed : Scope) (entityKind : EntityKind)
    (entity : Query) (pair : String × Value) :
    Decidable (kinds.Gives completed entityKind entity pair) := by
  unfold Gives
  split <;> infer_instance

/--
**An entity lies in a scope** when it carries every carried kind of the
scope, with the scope's id, and the completed context gives every chosen
kind of the scope, with the scope's id. Everything lies in the empty scope.
Nothing lies in a scope that names a kind which is neither carried nor
chosen.
-/
def LiesIn (kinds : Kinds) (completed : Scope) (entityKind : EntityKind) (entity : Query)
    (scope : Scope) : Prop :=
  ∀ pair ∈ scope, kinds.Gives completed entityKind entity pair

/-- Whether an entity lies in a scope can be computed. -/
instance decidableLiesIn (kinds : Kinds) (completed : Scope) (entityKind : EntityKind)
    (entity : Query) (scope : Scope) :
    Decidable (kinds.LiesIn completed entityKind entity scope) := by
  unfold LiesIn
  infer_instance

/-- **Everything lies in the empty scope.** -/
theorem liesIn_nil : kinds.LiesIn completed entityKind entity [] :=
  fun _ hmem => absurd hmem List.not_mem_nil

end Kinds

/--
**A message that names no entity lies in a scope** when the completed
context gives every kind of the scope, with the scope's id.
-/
def MessageLiesIn (completed scope : Scope) : Prop :=
  ∀ pair ∈ scope, pair ∈ completed

/-- Whether a message lies in a scope can be computed. -/
instance decidableMessageLiesIn (completed scope : Scope) :
    Decidable (MessageLiesIn completed scope) := by
  unfold MessageLiesIn
  infer_instance

/-- **Every message lies in the empty scope.** -/
theorem messageLiesIn_nil {completed : Scope} : MessageLiesIn completed [] :=
  fun _ hmem => absurd hmem List.not_mem_nil

/-- A scope and a completed context **contradict** each other when they
give one kind different ids. -/
def Contradicts (scope completed : Scope) : Prop :=
  ∃ first ∈ scope, ∃ second ∈ completed, first.1 = second.1 ∧ first.2 ≠ second.2

/-- Whether a scope contradicts a completed context can be computed. -/
instance decidableContradicts (scope completed : Scope) :
    Decidable (Contradicts scope completed) := by
  unfold Contradicts
  infer_instance

/--
**The context as it was sent, for a message that names no entity.** Where
the context names no user, it also gives the kind `user` the acting user's
id. No record is read.
-/
def sentFor (user : Actor) (context : Scope) : Scope :=
  if (context.lookup userKind).isSome then context else context ++ [(userKind, user.id)]

/-- What the context as it was sent gives: a pair of the context, or the
acting user where the context names no user. -/
theorem mem_sentFor {user : Actor} {context : Scope} {pair : String × Value} :
    pair ∈ sentFor user context ↔
      pair ∈ context ∨ (context.lookup userKind = none ∧ pair = (userKind, user.id)) := by
  unfold sentFor
  cases context.lookup userKind with
  | none => simp
  | some id => simp

/-- The context as it was sent holds every pair of the context. -/
theorem mem_sentFor_of_mem {user : Actor} {context : Scope} {pair : String × Value}
    (hmem : pair ∈ context) : pair ∈ sentFor user context :=
  mem_sentFor.mpr (.inl hmem)

namespace Kinds

variable {kinds : Kinds} {sent : Scope} {message : Query}

/-- What one kind asks of a message: where the kind is carried and the
message holds its ownership field as a key, the context names the kind
with that id, and with no other. -/
def RepeatsKind (sent : Scope) (message : Query) (kind : Kind) : Prop :=
  match kind.sort with
  | .carried field =>
    match message field with
    | some id => (kind.name, id) ∈ sent ∧ ∀ pair ∈ sent, pair.1 = kind.name → pair.2 = id
    | none => True
  | _ => True

/-- Whether a message repeats the context for one kind can be computed. -/
instance decidableRepeatsKind (sent : Scope) (message : Query) (kind : Kind) :
    Decidable (RepeatsKind sent message kind) := by
  unfold RepeatsKind
  split
  · split <;> infer_instance
  · infer_instance

/--
**A message's own ids repeat the context as it was sent.** Each key of the
message that the configuration names as an ownership field holds the id
that the context names for the kind of that field. A key for a kind that
the context does not name does not repeat it, and neither does a key that
holds another id. Statement 55 of `sketch/access-resolution/plan.md`,
section 1, has both. A key for a kind that the context names with two ids
does not repeat it either, whichever of the two it holds. That is this
specification's own reading: the statement does not word that case.
-/
def Repeats (kinds : Kinds) (sent : Scope) (message : Query) : Prop :=
  ∀ kind ∈ kinds, RepeatsKind sent message kind

/-- Whether a message's own ids repeat the context can be computed. -/
instance decidableRepeats (kinds : Kinds) (sent : Scope) (message : Query) :
    Decidable (kinds.Repeats sent message) := by
  unfold Repeats
  infer_instance

/-- What it is for a message's own ids to repeat the context, one key at a
time: the context names the kind of the key with that id, and with no
other. -/
theorem repeats_iff :
    kinds.Repeats sent message ↔
      ∀ kind ∈ kinds, ∀ field, kind.sort = .carried field → ∀ id, message field = some id →
        (kind.name, id) ∈ sent ∧ ∀ pair ∈ sent, pair.1 = kind.name → pair.2 = id := by
  unfold Repeats RepeatsKind
  constructor
  · intro h kind hkind field hsort id hid
    have := h kind hkind
    simp only [hsort, hid] at this
    exact this
  · intro h kind hkind
    split
    · rename_i field hsort
      split
      · rename_i id hid
        exact h kind hkind field hsort id hid
      · trivial
    · trivial

/-- Where a context gives each kind one id at most, a message's own ids
repeat it exactly when the context holds each. -/
theorem repeats_iff_of_oneEach (hone : OneEach sent) :
    kinds.Repeats sent message ↔
      ∀ kind ∈ kinds, ∀ field, kind.sort = .carried field → ∀ id, message field = some id →
        (kind.name, id) ∈ sent := by
  rw [repeats_iff]
  constructor
  · intro h kind hkind field hsort id hid
    exact (h kind hkind field hsort id hid).1
  · intro h kind hkind field hsort id hid
    have hmem := h kind hkind field hsort id hid
    exact ⟨hmem, fun pair hpair hname => hone pair hpair (kind.name, id) hmem hname⟩

/-- **A message that holds no ownership field repeats every context.** -/
theorem repeats_of_no_field
    (hnone : ∀ kind ∈ kinds, ∀ field, kind.sort = .carried field → message field = none) :
    kinds.Repeats sent message := by
  rw [repeats_iff]
  intro kind hkind field hsort id hid
  rw [hnone kind hkind field hsort] at hid
  cases hid

/-- **A key holds the id that the context names for its kind.** Where a
message's own ids repeat a context, and the message holds the ownership
field of a kind, each id that the context names for the kind is the id
that the message holds. -/
theorem Repeats.eq_of_mem {kind : Kind} {field : String} {id other : Value}
    (h : kinds.Repeats sent message) (hkind : kind ∈ kinds)
    (hsort : kind.sort = .carried field) (hid : message field = some id)
    (hpair : (kind.name, other) ∈ sent) : other = id :=
  ((repeats_iff.mp h) kind hkind field hsort id hid).2 _ hpair rfl

/-- **A key for a kind that the context does not name does not repeat
it.** Where a message holds the ownership field of a kind of the
configuration, and the context names no pair of that kind, the message's
own ids do not repeat the context. -/
theorem not_repeats_of_not_named {kind : Kind} {field : String} {id : Value}
    (hkind : kind ∈ kinds) (hsort : kind.sort = .carried field)
    (hid : message field = some id) (hnone : ∀ pair ∈ sent, pair.1 ≠ kind.name) :
    ¬ kinds.Repeats sent message :=
  fun h => hnone _ ((repeats_iff.mp h) kind hkind field hsort id hid).1 rfl

/-- **The user's field holds the acting user's id where the context names
no user.** Where a message's own ids repeat the context as it was sent,
the context names no user, and the message holds the ownership field of
the kind `user`, the id that it holds is the acting user's. -/
theorem Repeats.eq_user_of_lookup_eq_none {user : Actor} {context : Scope} {kind : Kind}
    {field : String} {id : Value} (h : kinds.Repeats (sentFor user context) message)
    (hkind : kind ∈ kinds) (hname : kind.name = userKind)
    (hsort : kind.sort = .carried field) (hid : message field = some id)
    (hnone : context.lookup userKind = none) : id = user.id := by
  have hpair : (kind.name, user.id) ∈ sentFor user context := by
    rw [hname]
    exact mem_sentFor.mpr (.inr ⟨hnone, rfl⟩)
  exact (h.eq_of_mem hkind hsort hid hpair).symm

end Kinds

namespace Directory

variable {dir wider other : Directory} {kinds : Kinds} {owned : Actor → Policy}
variable {user actor : Actor} {context scope : Scope} {entityKind : EntityKind}
variable {message acting entity load : Query} {operation : EntityOperation}
variable {entities : List Query} {copy : List (Actor × Actor)}

/-! ## The policies in force for an entity -/

/--
**The policy of an actor is in force for an entity** when the user's reach
holds the actor in a scope that the entity lies in.
-/
def InForce (dir : Directory) (kinds : Kinds) (user : Actor) (context : Scope)
    (entityKind : EntityKind) (entity : Query) (actor : Actor) : Prop :=
  ∃ scope, HeldIn dir user actor scope ∧
    kinds.LiesIn (dir.completed context) entityKind entity scope

/-- An actor whose policy is in force is an actor of the user's reach. -/
theorem InForce.reaches (h : dir.InForce kinds user context entityKind entity actor) :
    Reaches dir user actor :=
  let ⟨scope, hheld, _⟩ := h
  ⟨scope, hheld⟩

/-- **The policy of an actor that is held in the empty scope is in force
for every entity.** -/
theorem inForce_of_heldIn_nil (hheld : HeldIn dir user actor []) :
    dir.InForce kinds user context entityKind entity actor :=
  ⟨[], hheld, Kinds.liesIn_nil⟩

/-- The actors whose policies are in force for an entity, as a list. An
actor that is held in two scopes which the entity lies in is listed twice. -/
def inForce (dir : Directory) (kinds : Kinds) (user : Actor) (context : Scope)
    (entityKind : EntityKind) (entity : Query) : List Actor :=
  ((dir.reach user).filter fun pair =>
    decide (kinds.LiesIn (dir.completed context) entityKind entity pair.2)).map (·.1)

/-- **The list holds exactly the actors whose policies are in force.** -/
theorem mem_inForce :
    actor ∈ dir.inForce kinds user context entityKind entity ↔
      dir.InForce kinds user context entityKind entity actor := by
  unfold inForce InForce
  rw [List.mem_map]
  constructor
  · rintro ⟨pair, hpair, rfl⟩
    rw [List.mem_filter] at hpair
    exact ⟨pair.2, mem_reach.mp hpair.1, of_decide_eq_true hpair.2⟩
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨(actor, scope), List.mem_filter.mpr ⟨mem_reach.mpr hheld, decide_eq_true hlies⟩, rfl⟩

/-- Whether the policy of an actor is in force for an entity can be
computed. -/
instance decidableInForce (dir : Directory) (kinds : Kinds) (user : Actor) (context : Scope)
    (entityKind : EntityKind) (entity : Query) (actor : Actor) :
    Decidable (dir.InForce kinds user context entityKind entity actor) :=
  decidable_of_iff _ mem_inForce

/--
**The policy in force for an entity**: the merge of the policies that the
actors in force own.
-/
def policyInForce (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (user : Actor)
    (context : Scope) (entityKind : EntityKind) (entity : Query) : Policy :=
  Policy.ofActors owned (dir.inForce kinds user context entityKind entity)

/-- **The policy in force can be defined where the policy of each actor
can.** -/
theorem definable_policyInForce (hall : ∀ actor, (owned actor).Definable) :
    (dir.policyInForce kinds owned user context entityKind entity).Definable :=
  Policy.definable_ofActors fun actor _ => hall actor

/--
**A request on an entity, in a context.** It is allowed when the entity is
within the context, and the policy of an actor that is in force for the
entity allows the entity.
-/
def AllowsEntityIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (user : Actor)
    (context : Scope) (entityKind : EntityKind) (message acting entity : Query) : Prop :=
  kinds.Within (dir.withinContext context) entityKind entity ∧
    ∃ actor, dir.InForce kinds user context entityKind entity actor ∧
      (owned actor).AllowsEntity message acting entity

/-- **A request on an entity is allowed in a context exactly when the
entity is within the context and the policy in force allows it.** -/
theorem allowsEntityIn_iff :
    dir.AllowsEntityIn kinds owned user context entityKind message acting entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        (dir.policyInForce kinds owned user context entityKind entity).AllowsEntity
          message acting entity := by
  unfold AllowsEntityIn policyInForce
  rw [Policy.allowsEntity_ofActors]
  constructor
  · rintro ⟨hwithin, actor, hforce, hallows⟩
    exact ⟨hwithin, actor, mem_inForce.mpr hforce, hallows⟩
  · rintro ⟨hwithin, actor, hmem, hallows⟩
    exact ⟨hwithin, actor, mem_inForce.mp hmem, hallows⟩

/-- Whether a request on an entity is allowed in a context can be
computed. -/
instance decidableAllowsEntityIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (user : Actor) (context : Scope) (entityKind : EntityKind) (message acting entity : Query) :
    Decidable (dir.AllowsEntityIn kinds owned user context entityKind message acting entity) :=
  decidable_of_iff _ allowsEntityIn_iff.symm

/-- An entity that is allowed in a context is within the context. -/
theorem AllowsEntityIn.within
    (h : dir.AllowsEntityIn kinds owned user context entityKind message acting entity) :
    kinds.Within (dir.withinContext context) entityKind entity :=
  h.1

/--
**Ownership never grants.** A request on an entity that is allowed in a
context is allowed by the policy that applies to the user: the policy of an
actor of the user's reach allows it. Where an entity lies, and what the
context names, only choose which of those policies are asked.
-/
theorem AllowsEntityIn.applies
    (h : dir.AllowsEntityIn kinds owned user context entityKind message acting entity) :
    (dir.applies owned user).AllowsEntity message acting entity :=
  let ⟨_, actor, hforce, hallows⟩ := h
  allowsEntity_applies.mpr ⟨actor, hforce.reaches, hallows⟩

/--
**What each operation checks, in a context.** A load, a remove and a create
check one entity. An update checks the stored entity with the policies in
force for it, and the updated entity with the policies in force for it, and
both are within the context.
-/
def AllowsOperationIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (user : Actor)
    (context : Scope) (entityKind : EntityKind) (message acting : Query) :
    EntityOperation → Prop
  | .load stored => dir.AllowsEntityIn kinds owned user context entityKind message acting stored
  | .remove stored => dir.AllowsEntityIn kinds owned user context entityKind message acting stored
  | .create created =>
    dir.AllowsEntityIn kinds owned user context entityKind message acting created
  | .update stored updated =>
    dir.AllowsEntityIn kinds owned user context entityKind message acting stored ∧
      dir.AllowsEntityIn kinds owned user context entityKind message acting updated

/-- Whether an operation is allowed in a context can be computed. -/
instance decidableAllowsOperationIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (user : Actor) (context : Scope) (entityKind : EntityKind) (message acting : Query)
    (operation : EntityOperation) :
    Decidable (dir.AllowsOperationIn kinds owned user context entityKind message acting
      operation) := by
  cases operation <;> unfold AllowsOperationIn <;> infer_instance

/-- **Ownership never grants an operation.** An operation that is allowed
in a context is allowed by the policy that applies to the user. -/
theorem AllowsOperationIn.applies
    (h : dir.AllowsOperationIn kinds owned user context entityKind message acting operation) :
    (dir.applies owned user).AllowsOperation message acting operation := by
  cases operation with
  | load stored => exact AllowsEntityIn.applies h
  | remove stored => exact AllowsEntityIn.applies h
  | create created => exact AllowsEntityIn.applies h
  | update stored updated => exact ⟨AllowsEntityIn.applies h.1, AllowsEntityIn.applies h.2⟩

/--
**A list, in a context.** Each entity is checked as a load, with the
policies in force for that entity.
-/
def visibleIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (user : Actor)
    (context : Scope) (entityKind : EntityKind) (load acting : Query) (entities : List Query) :
    List Query :=
  entities.filter fun entity =>
    decide (dir.AllowsEntityIn kinds owned user context entityKind load acting entity)

/-- An entity is in the list exactly when it was among the entities and its
load is allowed in the context. -/
theorem mem_visibleIn :
    entity ∈ dir.visibleIn kinds owned user context entityKind load acting entities ↔
      entity ∈ entities ∧
        dir.AllowsEntityIn kinds owned user context entityKind load acting entity := by
  unfold visibleIn
  rw [List.mem_filter, decide_eq_true_iff]

/-- **Ownership never adds to a list.** Every entity of a list in a context
is in the list that the policy which applies to the user gives. -/
theorem mem_visible_of_mem_visibleIn
    (hmem : entity ∈ dir.visibleIn kinds owned user context entityKind load acting entities) :
    entity ∈ (dir.applies owned user).visible load acting entities := by
  obtain ⟨hentity, hallows⟩ := mem_visibleIn.mp hmem
  unfold Policy.visible
  exact List.mem_filter.mpr ⟨hentity, decide_eq_true (AllowsEntityIn.applies hallows)⟩

/--
**An actor that is held only in scopes which contradict the completed
context is in force for no entity that is within the context.**
-/
theorem not_inForce_of_contradicts
    (hwithin : kinds.Within (dir.withinContext context) entityKind entity)
    (hall : ∀ scope, HeldIn dir user actor scope → Contradicts scope (dir.completed context)) :
    ¬ dir.InForce kinds user context entityKind entity actor := by
  rintro ⟨scope, hheld, hlies⟩
  obtain ⟨first, hfirst, second, hsecond, hkind, hid⟩ := hall scope hheld
  have hgives := hlies first hfirst
  unfold Kinds.Gives at hgives
  split at hgives
  · have hsome : (kinds.fieldOf entityKind first.1).isSome := by
      unfold Kinds.carriedId at hgives
      cases hfield : kinds.fieldOf entityKind first.1 with
      | none => rw [hfield] at hgives; exact absurd hgives (by simp)
      | some _ => rfl
    have hw := hwithin second (mem_withinContext_of_mem_completed hsecond)
    rw [← hkind] at hw
    have hsame := (hw hsome).symm.trans hgives
    exact hid (Option.some.inj hsame).symm
  · exact hid (oneEach_completed first hgives second hsecond hkind)
  · exact hgives

/-! ## The policies in force for a message that names no entity -/

/--
**The policy of an actor is in force for a message that names no entity**
when the user's reach holds the actor in a scope that the message lies in.
-/
def InForceMessage (dir : Directory) (user : Actor) (context : Scope) (actor : Actor) : Prop :=
  ∃ scope, HeldIn dir user actor scope ∧ MessageLiesIn (dir.completedFor user context) scope

/-- An actor whose policy is in force for a message is an actor of the
user's reach. -/
theorem InForceMessage.reaches (h : dir.InForceMessage user context actor) :
    Reaches dir user actor :=
  let ⟨scope, hheld, _⟩ := h
  ⟨scope, hheld⟩

/-- **The policy of an actor that is held in the empty scope is in force
for every message.** -/
theorem inForceMessage_of_heldIn_nil (hheld : HeldIn dir user actor []) :
    dir.InForceMessage user context actor :=
  ⟨[], hheld, messageLiesIn_nil⟩

/-- The actors whose policies are in force for a message, as a list. -/
def inForceMessage (dir : Directory) (user : Actor) (context : Scope) : List Actor :=
  ((dir.reach user).filter fun pair =>
    decide (MessageLiesIn (dir.completedFor user context) pair.2)).map (·.1)

/-- **The list holds exactly the actors whose policies are in force for a
message.** -/
theorem mem_inForceMessage :
    actor ∈ dir.inForceMessage user context ↔ dir.InForceMessage user context actor := by
  unfold inForceMessage InForceMessage
  rw [List.mem_map]
  constructor
  · rintro ⟨pair, hpair, rfl⟩
    rw [List.mem_filter] at hpair
    exact ⟨pair.2, mem_reach.mp hpair.1, of_decide_eq_true hpair.2⟩
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨(actor, scope), List.mem_filter.mpr ⟨mem_reach.mpr hheld, decide_eq_true hlies⟩, rfl⟩

/-- Whether the policy of an actor is in force for a message can be
computed. -/
instance decidableInForceMessage (dir : Directory) (user : Actor) (context : Scope)
    (actor : Actor) : Decidable (dir.InForceMessage user context actor) :=
  decidable_of_iff _ mem_inForceMessage

/-- **The policy in force for a message that names no entity**: the merge
of the policies that the actors in force own. -/
def policyInForceMessage (dir : Directory) (owned : Actor → Policy) (user : Actor)
    (context : Scope) : Policy :=
  Policy.ofActors owned (dir.inForceMessage user context)

/--
**A message that names no entity, in a context.** It is allowed when its
own ids repeat the context as it was sent, and the policy of an actor that
is in force for it allows it, by the message check.
-/
def AllowsMessageIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (user : Actor)
    (context : Scope) (message acting : Query) : Prop :=
  kinds.Repeats (sentFor user context) message ∧
    ∃ actor, dir.InForceMessage user context actor ∧ (owned actor).AllowsMessage message acting

/-- **A message is allowed in a context exactly when its own ids repeat the
context as it was sent and the policy in force allows it.** -/
theorem allowsMessageIn_iff :
    dir.AllowsMessageIn kinds owned user context message acting ↔
      kinds.Repeats (sentFor user context) message ∧
        (dir.policyInForceMessage owned user context).AllowsMessage message acting := by
  unfold AllowsMessageIn policyInForceMessage
  rw [Policy.allowsMessage_ofActors]
  constructor
  · rintro ⟨hrepeats, actor, hforce, hallows⟩
    exact ⟨hrepeats, actor, mem_inForceMessage.mpr hforce, hallows⟩
  · rintro ⟨hrepeats, actor, hmem, hallows⟩
    exact ⟨hrepeats, actor, mem_inForceMessage.mp hmem, hallows⟩

/-- **A message that holds a key for a kind which the context does not
name is refused**, for a kind other than `user`. -/
theorem not_allowsMessageIn_of_not_named {kind : Kind} {field : String} {id : Value}
    (hkind : kind ∈ kinds) (hsort : kind.sort = .carried field)
    (hid : message field = some id) (hname : kind.name ≠ userKind)
    (hnone : ∀ pair ∈ context, pair.1 ≠ kind.name) :
    ¬ dir.AllowsMessageIn kinds owned user context message acting := by
  intro h
  refine Kinds.not_repeats_of_not_named hkind hsort hid ?_ h.1
  intro pair hpair
  rcases mem_sentFor.mp hpair with hmem | ⟨-, rfl⟩
  · exact hnone pair hmem
  · exact fun heq => hname heq.symm

/-- **A message that is allowed holds, in each ownership field, the id
that the context names for the kind of the field**: each id that the
context names for the kind is the id that the message holds. -/
theorem AllowsMessageIn.eq_of_mem {kind : Kind} {field : String} {id other : Value}
    (h : dir.AllowsMessageIn kinds owned user context message acting) (hkind : kind ∈ kinds)
    (hsort : kind.sort = .carried field) (hid : message field = some id)
    (hpair : (kind.name, other) ∈ context) : other = id :=
  h.1.eq_of_mem hkind hsort hid (mem_sentFor_of_mem hpair)

/-- **A message that is allowed holds the acting user's id in the user's
field, where the context names no user.** -/
theorem AllowsMessageIn.eq_user_of_lookup_eq_none {kind : Kind} {field : String} {id : Value}
    (h : dir.AllowsMessageIn kinds owned user context message acting) (hkind : kind ∈ kinds)
    (hname : kind.name = userKind) (hsort : kind.sort = .carried field)
    (hid : message field = some id) (hnone : context.lookup userKind = none) :
    id = user.id :=
  h.1.eq_user_of_lookup_eq_none hkind hname hsort hid hnone

/-- **The rule reads the directory for the actors in force alone.** Take
two directories in which the same actors are in force for a message of a
user in a context. With the same policy for each actor and the same facts
about the request, the rule answers every message of that user in that
context alike in both. -/
theorem allowsMessageIn_congr_inForceMessage {other : Directory}
    (hsame : ∀ actor, dir.InForceMessage user context actor ↔
      other.InForceMessage user context actor) :
    dir.AllowsMessageIn kinds owned user context message acting ↔
      other.AllowsMessageIn kinds owned user context message acting := by
  unfold AllowsMessageIn
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨actor, hforce, hallows⟩
    exact ⟨actor, (hsame actor).mp hforce, hallows⟩
  · rintro ⟨actor, hforce, hallows⟩
    exact ⟨actor, (hsame actor).mpr hforce, hallows⟩

/-- Whether a message is allowed in a context can be computed. -/
instance decidableAllowsMessageIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (user : Actor) (context : Scope) (message acting : Query) :
    Decidable (dir.AllowsMessageIn kinds owned user context message acting) :=
  decidable_of_iff _ allowsMessageIn_iff.symm

/-- **Naming a context never grants a message.** A message that is allowed
in a context is allowed by the policy that applies to the user. -/
theorem AllowsMessageIn.applies
    (h : dir.AllowsMessageIn kinds owned user context message acting) :
    (dir.applies owned user).AllowsMessage message acting :=
  let ⟨_, actor, hforce, hallows⟩ := h
  allowsMessage_applies.mpr ⟨actor, hforce.reaches, hallows⟩

/-- **An actor that is held only in scopes which contradict the completed
context is in force for no message in it.** -/
theorem not_inForceMessage_of_contradicts
    (hall : ∀ scope, HeldIn dir user actor scope →
      Contradicts scope (dir.completedFor user context)) :
    ¬ dir.InForceMessage user context actor := by
  rintro ⟨scope, hheld, hlies⟩
  obtain ⟨first, hfirst, second, hsecond, hkind, hid⟩ := hall scope hheld
  exact hid (oneEach_completedFor first (hlies first hfirst) second hsecond hkind)

/-! ## Memberships, and a kept copy of the reach

The context is completed from the records alone. So the memberships enter a
check in a context only through the reach.
-/

/-- A directory with the records of another is that other, with other
memberships. -/
theorem eq_withMemberships (hscope : other.scope = dir.scope) :
    other = dir.withMemberships other.memberships := by
  cases other
  cases dir
  simp only [withMemberships] at *
  rw [hscope]

/-- The completed context reads no membership. -/
theorem completed_withMemberships :
    (dir.withMemberships copy).completed context = dir.completed context :=
  rfl

/-- The context that "within" reads is found from no membership. -/
theorem withinContext_withMemberships :
    (dir.withMemberships copy).withinContext context = dir.withinContext context :=
  rfl

/-- The completed context for a message reads no membership. -/
theorem completedFor_withMemberships :
    (dir.withMemberships copy).completedFor user context = dir.completedFor user context :=
  rfl

/-- With the same records and more memberships, a policy that was in force
for an entity is still in force for it. -/
theorem InForce.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : dir.InForce kinds user context entityKind entity actor) :
    wider.InForce kinds user context entityKind entity actor := by
  obtain ⟨scope, hheld, hlies⟩ := h
  refine ⟨scope, hheld.mono hscope hmore, ?_⟩
  rw [eq_withMemberships hscope]
  exact hlies

/--
**A new membership never takes an entity away, in a context.** With the
same records and more memberships, a request on an entity that was allowed
in a context is still allowed in it.
-/
theorem AllowsEntityIn.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : dir.AllowsEntityIn kinds owned user context entityKind message acting entity) :
    wider.AllowsEntityIn kinds owned user context entityKind message acting entity := by
  obtain ⟨hwithin, actor, hforce, hallows⟩ := h
  refine ⟨?_, actor, hforce.mono hscope hmore, hallows⟩
  rw [eq_withMemberships hscope]
  exact hwithin

/-- A new membership never takes an operation away, in a context. -/
theorem AllowsOperationIn.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : dir.AllowsOperationIn kinds owned user context entityKind message acting operation) :
    wider.AllowsOperationIn kinds owned user context entityKind message acting operation := by
  cases operation with
  | load stored => exact AllowsEntityIn.mono hscope hmore h
  | remove stored => exact AllowsEntityIn.mono hscope hmore h
  | create created => exact AllowsEntityIn.mono hscope hmore h
  | update stored updated =>
    exact ⟨AllowsEntityIn.mono hscope hmore h.1, AllowsEntityIn.mono hscope hmore h.2⟩

/-- A new membership never takes an entity out of a list, in a context. -/
theorem mem_visibleIn_mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (hmem : entity ∈ dir.visibleIn kinds owned user context entityKind load acting entities) :
    entity ∈ wider.visibleIn kinds owned user context entityKind load acting entities := by
  obtain ⟨hentity, hallows⟩ := mem_visibleIn.mp hmem
  exact mem_visibleIn.mpr ⟨hentity, hallows.mono hscope hmore⟩

/-- With the same records and more memberships, a policy that was in force
for a message is still in force for it. -/
theorem InForceMessage.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : dir.InForceMessage user context actor) : wider.InForceMessage user context actor := by
  obtain ⟨scope, hheld, hlies⟩ := h
  refine ⟨scope, hheld.mono hscope hmore, ?_⟩
  rw [eq_withMemberships hscope]
  exact hlies

/-- **A new membership never takes a message away, in a context.** -/
theorem AllowsMessageIn.mono (hscope : wider.scope = dir.scope)
    (hmore : ∀ pair ∈ dir.memberships, pair ∈ wider.memberships)
    (h : dir.AllowsMessageIn kinds owned user context message acting) :
    wider.AllowsMessageIn kinds owned user context message acting := by
  obtain ⟨hrepeats, actor, hforce, hallows⟩ := h
  exact ⟨hrepeats, actor, hforce.mono hscope hmore, hallows⟩

/-- A copy that covers the reach leaves in force for an entity the policies
that were in force for it. -/
theorem inForce_withMemberships (hcovers : Covers dir user copy) :
    (dir.withMemberships copy).InForce kinds user context entityKind entity actor ↔
      dir.InForce kinds user context entityKind entity actor := by
  unfold InForce
  constructor
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨scope, (heldIn_withMemberships hcovers).mp hheld, hlies⟩
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨scope, (heldIn_withMemberships hcovers).mpr hheld, hlies⟩

/--
**A copy that covers the reach changes no answer for an entity, in a
context.** A request on an entity is allowed in a context by the
memberships of such a copy exactly when it is allowed by all the
memberships.
-/
theorem allowsEntityIn_withMemberships (hcovers : Covers dir user copy) :
    (dir.withMemberships copy).AllowsEntityIn kinds owned user context entityKind message
        acting entity ↔
      dir.AllowsEntityIn kinds owned user context entityKind message acting entity := by
  unfold AllowsEntityIn
  constructor
  · rintro ⟨hwithin, actor, hforce, hallows⟩
    exact ⟨hwithin, actor, (inForce_withMemberships hcovers).mp hforce, hallows⟩
  · rintro ⟨hwithin, actor, hforce, hallows⟩
    exact ⟨hwithin, actor, (inForce_withMemberships hcovers).mpr hforce, hallows⟩

/-- A copy that covers the reach changes no answer for an operation, in a
context. -/
theorem allowsOperationIn_withMemberships (hcovers : Covers dir user copy) :
    (dir.withMemberships copy).AllowsOperationIn kinds owned user context entityKind message
        acting operation ↔
      dir.AllowsOperationIn kinds owned user context entityKind message acting operation := by
  cases operation with
  | load stored => exact allowsEntityIn_withMemberships hcovers
  | remove stored => exact allowsEntityIn_withMemberships hcovers
  | create created => exact allowsEntityIn_withMemberships hcovers
  | update stored updated =>
    exact and_congr (allowsEntityIn_withMemberships hcovers)
      (allowsEntityIn_withMemberships hcovers)

/-- A copy that covers the reach changes no list, in a context. -/
theorem visibleIn_withMemberships (hcovers : Covers dir user copy) :
    (dir.withMemberships copy).visibleIn kinds owned user context entityKind load acting
        entities =
      dir.visibleIn kinds owned user context entityKind load acting entities := by
  unfold visibleIn
  apply List.filter_congr
  intro entity _
  exact decide_eq_decide.mpr (allowsEntityIn_withMemberships hcovers)

/-- A copy that covers the reach leaves in force for a message the policies
that were in force for it. -/
theorem inForceMessage_withMemberships (hcovers : Covers dir user copy) :
    (dir.withMemberships copy).InForceMessage user context actor ↔
      dir.InForceMessage user context actor := by
  unfold InForceMessage
  constructor
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨scope, (heldIn_withMemberships hcovers).mp hheld, hlies⟩
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨scope, (heldIn_withMemberships hcovers).mpr hheld, hlies⟩

/-- **A copy that covers the reach changes no answer for a message, in a
context.** -/
theorem allowsMessageIn_withMemberships (hcovers : Covers dir user copy) :
    (dir.withMemberships copy).AllowsMessageIn kinds owned user context message acting ↔
      dir.AllowsMessageIn kinds owned user context message acting := by
  unfold AllowsMessageIn
  constructor
  · rintro ⟨hrepeats, actor, hforce, hallows⟩
    exact ⟨hrepeats, actor, (inForceMessage_withMemberships hcovers).mp hforce, hallows⟩
  · rintro ⟨hrepeats, actor, hforce, hallows⟩
    exact ⟨hrepeats, actor, (inForceMessage_withMemberships hcovers).mpr hforce, hallows⟩

/-! ## A context that is not consistent -/

/-- **A context that is not consistent is completed as the kind `user`
alone**, with the id that the context names for it. -/
theorem completed_of_not_consistent (hnot : ¬ dir.Consistent context) :
    dir.completed context = userAlone context := by
  simp only [completed, hnot, ↓reduceIte]

/-- For such a context, "within" reads the context as it was sent. -/
theorem withinContext_of_not_consistent (hnot : ¬ dir.Consistent context) :
    dir.withinContext context = context := by
  simp only [withinContext, hnot, ↓reduceIte]

/-- For a message in a context that is not consistent, the completed
context gives the kind `user` alone. -/
theorem fst_of_mem_completedFor (hnot : ¬ dir.Consistent context) {pair : String × Value}
    (hmem : pair ∈ dir.completedFor user context) : pair.1 = userKind := by
  unfold completedFor at hmem
  split at hmem
  · exact fst_of_mem_completed hnot hmem
  · rcases List.mem_append.mp hmem with hmem | hmem
    · exact fst_of_mem_completed hnot hmem
    · rw [List.mem_singleton.mp hmem]

/--
**In a context that is not consistent, no policy that is held in an
organisation or a project is in force for a message.** An actor whose
policy is in force is held in a scope that names the kind `user` alone, or
in the empty scope.
-/
theorem InForceMessage.user_alone (hnot : ¬ dir.Consistent context)
    (h : dir.InForceMessage user context actor) :
    ∃ scope, HeldIn dir user actor scope ∧ ∀ pair ∈ scope, pair.1 = userKind :=
  let ⟨scope, hheld, hlies⟩ := h
  ⟨scope, hheld, fun pair hmem => fst_of_mem_completedFor hnot (hlies pair hmem)⟩

/-- The context that names nothing is consistent, and is completed as
nothing. -/
theorem completed_nil : dir.completed [] = [] := by
  have hconsistent : dir.Consistent [] :=
    ⟨fun _ hmem => absurd hmem List.not_mem_nil, fun _ hmem => absurd hmem List.not_mem_nil⟩
  simp only [completed, hconsistent, ↓reduceIte]
  rfl

/--
The context that names a user alone is completed as itself, where the
record of that user gives the user and nothing else, or where that user has
no record.
-/
theorem completed_userAlone
    (hown : ∀ id own, context.lookup userKind = some id →
      dir.scope ⟨userKind, id⟩ = some own → own = [(userKind, id)]) :
    dir.completed (userAlone context) = userAlone context := by
  cases hlookup : context.lookup userKind with
  | none =>
    have halone : userAlone context = [] := by simp only [userAlone, hlookup]
    rw [halone]
    exact completed_nil
  | some id =>
    have halone : userAlone context = [(userKind, id)] := by simp only [userAlone, hlookup]
    rw [halone]
    have hagain : userAlone [(userKind, id)] = [(userKind, id)] := by
      simp [userAlone, List.lookup]
    cases hscope : dir.scope ⟨userKind, id⟩ with
    | none =>
      have hnot : ¬ dir.Consistent [(userKind, id)] := by
        intro hconsistent
        have := hconsistent.isSome (pair := (userKind, id)) List.mem_cons_self
        rw [hscope] at this
        cases this
      rw [completed_of_not_consistent hnot, hagain]
    | some own =>
      have hself := hown id own hlookup hscope
      subst hself
      have htogether : dir.together [(userKind, id)] = [(userKind, id), (userKind, id)] := by
        simp [together, hscope]
      have hconsistent : dir.Consistent [(userKind, id)] := by
        refine ⟨?_, ?_⟩
        · intro pair hmem
          rw [List.mem_singleton.mp hmem]
          exact givesItself_iff.mpr ⟨[(userKind, id)], hscope, List.mem_cons_self⟩
        · rw [htogether]
          intro first hfirst second hsecond _
          have h1 : first = (userKind, id) := by simpa using hfirst
          have h2 : second = (userKind, id) := by simpa using hsecond
          rw [h1, h2]
      simp only [completed, hconsistent, ↓reduceIte, htogether]
      simp [addNew, insertNew]

/--
**A message in a context that is not consistent** is allowed exactly when
its own ids repeat the context as it was sent, and a policy that is in
force in the context which names its user alone allows it, where the
record of that user gives the user and nothing else.
-/
theorem allowsMessageIn_of_not_consistent (hnot : ¬ dir.Consistent context)
    (hown : ∀ id own, context.lookup userKind = some id →
      dir.scope ⟨userKind, id⟩ = some own → own = [(userKind, id)]) :
    dir.AllowsMessageIn kinds owned user context message acting ↔
      kinds.Repeats (sentFor user context) message ∧
        ∃ actor, dir.InForceMessage user (userAlone context) actor ∧
          (owned actor).AllowsMessage message acting := by
  have hsame : dir.completedFor user context = dir.completedFor user (userAlone context) := by
    unfold completedFor
    rw [completed_userAlone hown, completed_of_not_consistent hnot]
  unfold AllowsMessageIn InForceMessage
  rw [hsame]

/--
**A request on an entity in a context that is not consistent** is allowed
exactly when the entity is within the context as it was sent, and the
request is allowed in the context that names its user alone. The record of
that user gives the user and nothing else.
-/
theorem allowsEntityIn_of_not_consistent (hnot : ¬ dir.Consistent context)
    (hown : ∀ id own, context.lookup userKind = some id →
      dir.scope ⟨userKind, id⟩ = some own → own = [(userKind, id)]) :
    dir.AllowsEntityIn kinds owned user context entityKind message acting entity ↔
      kinds.Within context entityKind entity ∧
        dir.AllowsEntityIn kinds owned user (userAlone context) entityKind message acting
          entity := by
  have hsame : dir.completed (userAlone context) = dir.completed context := by
    rw [completed_userAlone hown, completed_of_not_consistent hnot]
  have hwithin : dir.withinContext (userAlone context) = userAlone context := by
    unfold withinContext
    split
    · exact completed_userAlone hown
    · rfl
  unfold AllowsEntityIn InForce
  rw [hsame, hwithin, withinContext_of_not_consistent hnot]
  constructor
  · rintro ⟨hin, hrest⟩
    exact ⟨hin, hin.of_subset fun pair hmem => mem_of_mem_userAlone hmem, hrest⟩
  · rintro ⟨hin, _, hrest⟩
    exact ⟨hin, hrest⟩

/-! ## A user with no record -/

/-- **A user with no record is allowed no entity, in any context.** -/
theorem not_allowsEntityIn_of_no_record (hnone : dir.scope user = none) :
    ¬ dir.AllowsEntityIn kinds owned user context entityKind message acting entity :=
  fun ⟨_, _, hforce, _⟩ => not_reaches_of_no_record hnone hforce.reaches

/-- **A user with no record is allowed no message, in any context.** -/
theorem not_allowsMessageIn_of_no_record (hnone : dir.scope user = none) :
    ¬ dir.AllowsMessageIn kinds owned user context message acting :=
  fun ⟨_, _, hforce, _⟩ => not_reaches_of_no_record hnone hforce.reaches

/-! ## A user whose id is the text `*` -/

/-- **A user whose id is the text `*` is allowed no entity, in any
context** (statement 56 of `sketch/access-resolution/plan.md`, section 1),
in a directory with no actor of that id. -/
theorem StarFree.not_allowsEntityIn_of_user_star (hfree : dir.StarFree)
    (hid : user.id = star) :
    ¬ dir.AllowsEntityIn kinds owned user context entityKind message acting entity :=
  not_allowsEntityIn_of_no_record (hfree.scope_eq_none hid)

/-- **Such a user is allowed no operation**, in such a directory. -/
theorem StarFree.not_allowsOperationIn_of_user_star (hfree : dir.StarFree)
    (hid : user.id = star) :
    ¬ dir.AllowsOperationIn kinds owned user context entityKind message acting operation := by
  cases operation with
  | load stored => exact hfree.not_allowsEntityIn_of_user_star hid
  | remove stored => exact hfree.not_allowsEntityIn_of_user_star hid
  | create created => exact hfree.not_allowsEntityIn_of_user_star hid
  | update stored updated => exact fun h => hfree.not_allowsEntityIn_of_user_star hid h.1

/-- **A list is empty for such a user**, in such a directory. -/
theorem StarFree.visibleIn_eq_nil_of_user_star (hfree : dir.StarFree) (hid : user.id = star) :
    dir.visibleIn kinds owned user context entityKind load acting entities = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hmem =>
    hfree.not_allowsEntityIn_of_user_star hid (mem_visibleIn.mp hmem).2

/-- **Such a user is allowed no message that names no entity**, in such a
directory. -/
theorem StarFree.not_allowsMessageIn_of_user_star (hfree : dir.StarFree)
    (hid : user.id = star) :
    ¬ dir.AllowsMessageIn kinds owned user context message acting :=
  not_allowsMessageIn_of_no_record (hfree.scope_eq_none hid)

/-! ## A context that names an actor whose id is the text `*` -/

/-- **A context that names an actor whose id is the text `*` is not
consistent** (statement 56), in a directory with no actor of that id: the
actor counts as having no record. -/
theorem StarFree.not_consistent_of_names_star (hfree : dir.StarFree) {pair : String × Value}
    (hmem : pair ∈ context) (hid : pair.2 = star) : ¬ dir.Consistent context := by
  intro hconsistent
  have hsome := hconsistent.isSome hmem
  rw [hfree.scope_eq_none (actor := ⟨pair.1, pair.2⟩) hid] at hsome
  cases hsome

/-- **No completed context gives a kind other than `user` the id `*`**, in
such a directory. A context that is not consistent is completed with the
kind `user` alone, with the id that the context names for it, which may be
that text. -/
theorem StarFree.ne_star_of_mem_completed (hfree : dir.StarFree) {pair : String × Value}
    (hmem : pair ∈ dir.completed context) (hkind : pair.1 ≠ userKind) : pair.2 ≠ star := by
  by_cases hconsistent : dir.Consistent context
  · rcases mem_together.mp ((mem_completed_of_consistent hconsistent).mp hmem) with
      hin | ⟨named, _, own, hown, hpair⟩
    · exact fun hid => hfree.not_consistent_of_names_star hin hid hconsistent
    · exact (hfree ⟨named.1, named.2⟩ own hown).2 pair hpair
  · exact absurd (fst_of_mem_completed hconsistent hmem) hkind

/-! ## A context that names a plain kind -/

section Records

variable {records : Actor → Option (List (String × Value))}
variable {memberships : List (Actor × Actor)}

/-- **Among the scopes that records give, an actor's own record gives it
exactly where its kind is not plain.** Take an actor with a scope. Its own
record gives it exactly where the configuration names a kind of the actor's
name that is carried or chosen. -/
theorem givesItself_ofRecords_iff {own : Scope}
    (hscope : (ofRecords kinds records memberships).scope actor = some own) :
    (ofRecords kinds records memberships).GivesItself actor ↔
      ∃ kind ∈ kinds, kind.name = actor.kind ∧ kind.sort ≠ .plain := by
  rw [givesItself_iff]
  cases hrecord : records actor with
  | none =>
    simp only [ofRecords, hrecord, Option.bind_none] at hscope
    cases hscope
  | some record =>
    have hgiven : kinds.scope actor record = some own := by
      simpa only [ofRecords, hrecord, Option.bind_some] using hscope
    rw [← Kinds.own_mem_scope_iff hgiven]
    constructor
    · rintro ⟨other, hother, hmem⟩
      rw [hscope] at hother
      cases hother
      exact hmem
    · exact fun hmem => ⟨own, hscope, hmem⟩

/--
**A context that names a plain kind is not consistent** (statement 58 of
`sketch/access-resolution/plan.md`, section 1), among the scopes that
records give. The context names an actor of a kind, and every kind of that
name in the configuration is plain.
-/
theorem not_consistent_ofRecords_of_plain {pair : String × Value} (hmem : pair ∈ context)
    (hplain : ∀ kind ∈ kinds, kind.name = pair.1 → kind.sort = .plain) :
    ¬ (ofRecords kinds records memberships).Consistent context := by
  intro hconsistent
  have hgives := hconsistent.1 pair hmem
  obtain ⟨own, hown, -⟩ := givesItself_iff.mp hgives
  obtain ⟨kind, hkind, hname, hsort⟩ := (givesItself_ofRecords_iff hown).mp hgives
  exact hsort (hplain kind hkind hname)

/--
**A context that names a plain kind is completed as its user alone**
(statement 58), among the scopes that records give: the completed context
gives the kind `user` alone, with the id that the context names for it.
The context names an actor of a kind, and every kind of that name in the
configuration is plain.
-/
theorem completed_ofRecords_of_plain {pair : String × Value} (hmem : pair ∈ context)
    (hplain : ∀ kind ∈ kinds, kind.name = pair.1 → kind.sort = .plain) :
    (ofRecords kinds records memberships).completed context = userAlone context :=
  completed_of_not_consistent (not_consistent_ofRecords_of_plain hmem hplain)

/--
**Nothing else is asked of a context.** Among the scopes that records give,
take a context that names only kinds which the configuration names as
carried or chosen. It is consistent exactly when every actor that it names
has a scope, and the context and those scopes together give each kind one
id at most.
-/
theorem consistent_ofRecords_iff
    (hkinds : ∀ pair ∈ context, ∃ kind ∈ kinds, kind.name = pair.1 ∧ kind.sort ≠ .plain) :
    (ofRecords kinds records memberships).Consistent context ↔
      (∀ pair ∈ context,
          ((ofRecords kinds records memberships).scope ⟨pair.1, pair.2⟩).isSome) ∧
        OneEach ((ofRecords kinds records memberships).together context) := by
  unfold Consistent
  refine and_congr_left' ⟨fun h pair hmem => (h pair hmem).isSome, fun h pair hmem => ?_⟩
  obtain ⟨own, hown⟩ := Option.isSome_iff_exists.mp (h pair hmem)
  exact (givesItself_ofRecords_iff hown).mpr (hkinds pair hmem)

end Records

end Directory

end SenecaAccess
