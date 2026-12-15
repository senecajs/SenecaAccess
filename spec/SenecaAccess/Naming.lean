import SenecaAccess.Context

/-!
# What a context names, and what that changes

`SenecaAccess/Context.lean` states the rule for a request in a context.
This module proves three statements about what a context names.

**Naming more never allows an entity that was refused.** Take a context
that is consistent, and a context that names no more. Where the first
gives a chosen kind only what the second gives it, a request on an entity
that is allowed in the first is allowed in the second
(`Directory.AllowsEntityIn.of_more`). Naming more narrows what is within
the context, and it brings no policy into force for an entity, since an
entity is placed by its own fields. Where the scopes come from records,
and the configuration names each kind once, naming one more actor of a
carried kind is such a change (`Directory.AllowsEntityIn.of_more_carried`).
The entity is the same in both contexts. A create that is filled from the
context is not covered: what is filled depends on the context. The context
that names more is the one that has to be consistent. Naming more can make
a consistent context one that is not, and the statement says nothing of
that.

**Where the context gives every kind of a scope, an entity that is within
the context and carries those kinds lies in the scope exactly when a
message would** (`Kinds.liesIn_iff_messageLiesIn`). So for such an entity
the policy of an actor is in force exactly when the context gives a scope
that the actor is held in (`Directory.inForce_iff_of_names`). That is what
a rule which read the context alone would answer. The two differ where the
context names less than the scope, and for an entity that is not within
the context: the entity is then placed by its own fields.

**A user who holds nothing in what a context names** has, for a message
that names no entity, the policies in force of the context that names its
user alone (`Directory.inForceMessage_iff_userAlone`). The context need not
be consistent, so such a user cannot tell by the policies in force whether
it is. The statement asks that the user's own scope is the user alone, and
that the records of the actors which the context names give no user where
the context names none.

The answer of the rule says no more than the policies in force do. A
message is also asked whether its own ids repeat the context, and that is
the context as it was sent (`sentFor`, `Kinds.Repeats`), which is read from
no record. So such a user is answered by what was sent and by the policies
in force of the context that names its user alone
(`Directory.allowsMessageIn_iff_userAlone`).
`SenecaAccess/ContextExamples.lean` has the case. It also has a case in
which the records of what the context names give a user, and the answers
then show which organisation a project lies in. This module is of the rule
alone. The bound of a place and the bound of a credential read the
completed context as well (`SenecaAccess/Bounds.lean`).
-/

namespace SenecaAccess

open Patrun

namespace Kinds

variable {kinds : Kinds} {entityKind : EntityKind} {entity : Query}
variable {completed other scope : Scope} {pair : String × Value}

/-- A kind that a kind of entity carries by a field is a carried kind. -/
theorem carried_of_fieldOf_isSome {name : String}
    (hsome : (kinds.fieldOf entityKind name).isSome) :
    ∃ field, (kinds.kind name).map Kind.sort = some (.carried field) := by
  unfold fieldOf at hsome
  split at hsome
  · rename_i field hsort
    exact ⟨field, hsort⟩
  · cases hsome

/-- An entity that carries a kind with an id carries it by a field. -/
theorem fieldOf_isSome_of_carriedId {name : String} {id : Value}
    (hid : kinds.carriedId entityKind entity name = some id) :
    (kinds.fieldOf entityKind name).isSome := by
  unfold carriedId at hid
  cases hfield : kinds.fieldOf entityKind name with
  | none => rw [hfield] at hid; cases hid
  | some _ => rfl

/-- What gives a pair of a scope: the entity, where the kind is carried,
and the completed context, where the kind is chosen. -/
theorem gives_iff :
    kinds.Gives completed entityKind entity pair ↔
      (∃ field, (kinds.kind pair.1).map Kind.sort = some (.carried field) ∧
          kinds.carriedId entityKind entity pair.1 = some pair.2) ∨
        ((kinds.kind pair.1).map Kind.sort = some .chosen ∧ pair ∈ completed) := by
  unfold Gives
  split
  · rename_i field hsort
    constructor
    · intro h
      exact .inl ⟨field, hsort, h⟩
    · rintro (⟨_, _, h⟩ | ⟨hchosen, _⟩)
      · exact h
      · rw [hsort] at hchosen
        cases hchosen
  · rename_i hsort
    constructor
    · intro h
      exact .inr ⟨hsort, h⟩
    · rintro (⟨field, hcarried, _⟩ | ⟨_, h⟩)
      · rw [hsort] at hcarried
        cases hcarried
      · exact h
  · rename_i hcarried hchosen
    constructor
    · intro h
      exact h.elim
    · rintro (⟨field, hsort, _⟩ | ⟨hsort, _⟩)
      · exact hcarried field hsort
      · exact hchosen hsort

/-- An entity that lies in a scope lies in it under any completed context
that gives the chosen kinds of the scope as much. -/
theorem LiesIn.of_chosen (h : kinds.LiesIn completed entityKind entity scope)
    (hchosen : ∀ pair ∈ scope, (kinds.kind pair.1).map Kind.sort = some .chosen →
      pair ∈ completed → pair ∈ other) :
    kinds.LiesIn other entityKind entity scope := by
  intro pair hmem
  rcases gives_iff.mp (h pair hmem) with hcarried | ⟨hsort, hin⟩
  · exact gives_iff.mpr (.inl hcarried)
  · exact gives_iff.mpr (.inr ⟨hsort, hchosen pair hmem hsort hin⟩)

/--
**Where the context gives every kind of a scope, an entity that is within
the context and carries those kinds lies in the scope exactly when a
message would.** The entity is within the completed context, the completed
context gives each kind of the scope an id, and each kind of the scope is
one that the kind of entity carries or is chosen.
-/
theorem liesIn_iff_messageLiesIn (hwithin : kinds.Within completed entityKind entity)
    (hnames : ∀ pair ∈ scope, ∃ id, (pair.1, id) ∈ completed)
    (hkinds : ∀ pair ∈ scope, (kinds.fieldOf entityKind pair.1).isSome ∨
      (kinds.kind pair.1).map Kind.sort = some .chosen) :
    kinds.LiesIn completed entityKind entity scope ↔ MessageLiesIn completed scope := by
  constructor
  · intro h pair hmem
    rcases gives_iff.mp (h pair hmem) with ⟨_, _, hid⟩ | ⟨_, hin⟩
    · obtain ⟨id, hgiven⟩ := hnames pair hmem
      have hcarried := hwithin (pair.1, id) hgiven (fieldOf_isSome_of_carriedId hid)
      have hsame : id = pair.2 := Option.some.inj (hcarried.symm.trans hid)
      rw [hsame] at hgiven
      exact hgiven
    · exact hin
  · intro h pair hmem
    rcases hkinds pair hmem with hsome | hsort
    · obtain ⟨field, hsort⟩ := carried_of_fieldOf_isSome hsome
      exact gives_iff.mpr (.inl ⟨field, hsort, hwithin pair (h pair hmem) hsome⟩)
    · exact gives_iff.mpr (.inr ⟨hsort, h pair hmem⟩)

/-- What the configuration says of a kind that it names, where it names
each kind once. -/
theorem kind_of_mem : ∀ {kinds : Kinds}, (kinds.map (·.name)).Nodup → ∀ {kind : Kind},
    kind ∈ kinds → kinds.kind kind.name = some kind
  | head :: rest, hnodup, kind, hmem => by
    obtain ⟨hout, hrest⟩ := List.nodup_cons.mp hnodup
    unfold Kinds.kind
    rw [List.find?_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp
    · have hne : head.name ≠ kind.name := fun heq =>
        hout (List.mem_map.mpr ⟨kind, htail, heq.symm⟩)
      simp only [hne, decide_false]
      exact kind_of_mem hrest htail

/-- **A scope from a record gives a chosen kind to the actor of that kind
alone.** The only pair of a chosen kind in the scope of an actor is the
actor's own, where the configuration names each kind once. -/
theorem eq_own_of_mem_scope_of_chosen (hnodup : (kinds.map (·.name)).Nodup) {actor : Actor}
    {record : List (String × Value)} {given : Scope}
    (hscope : kinds.scope actor record = some given) (hmem : pair ∈ given)
    (hchosen : (kinds.kind pair.1).map Kind.sort = some .chosen) :
    pair = (actor.kind, actor.id) := by
  have hscope := recordScope_of_scope hscope
  unfold Kinds.recordScope at hscope
  split at hscope
  · cases hscope
  · split at hscope
    · cases hscope
      obtain ⟨kind, hkind, hsome⟩ := List.mem_filterMap.mp hmem
      obtain ⟨id, hid, rfl⟩ := Option.map_eq_some_iff.mp hsome
      rw [kind_of_mem hnodup hkind] at hchosen
      have hsort : kind.sort = .chosen := Option.some.inj hchosen
      unfold idOf at hid
      rw [hsort] at hid
      split at hid
      · rename_i hname
        cases hid
        rw [hname]
      · cases hid
    · cases hscope

end Kinds

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy}
variable {user actor : Actor} {context more scope : Scope} {entityKind : EntityKind}
variable {message acting entity : Query}

/--
**A context that names a plain kind is not consistent** (statement 58 of
`sketch/access-resolution/plan.md`, section 1), among the scopes that
records give, where the configuration names each kind once. The context
names an actor of a kind that the configuration says is plain.
-/
theorem not_consistent_ofRecords_of_sort_plain
    {records : Actor → Option (List (String × Value))} {memberships : List (Actor × Actor)}
    (hnodup : (kinds.map (·.name)).Nodup) {pair : String × Value} (hmem : pair ∈ context)
    (hplain : (kinds.kind pair.1).map Kind.sort = some .plain) :
    ¬ (ofRecords kinds records memberships).Consistent context := by
  refine not_consistent_ofRecords_of_plain hmem fun kind hkind hname => ?_
  have hfound := Kinds.kind_of_mem hnodup hkind
  rw [hname] at hfound
  rw [hfound] at hplain
  exact Option.some.inj hplain

/-- What a context and the records give together, a context that names more
gives with them as well. -/
theorem mem_together_of_subset (hsub : ∀ pair ∈ context, pair ∈ more) {pair : String × Value}
    (hmem : pair ∈ dir.together context) : pair ∈ dir.together more := by
  rcases mem_together.mp hmem with hin | ⟨named, hnamed, own, hown, hpair⟩
  · exact mem_together.mpr (.inl (hsub pair hin))
  · exact mem_together.mpr (.inr ⟨named, hsub named hnamed, own, hown, hpair⟩)

/-- A context that names no more than a consistent context is consistent. -/
theorem Consistent.of_subset (h : dir.Consistent more)
    (hsub : ∀ pair ∈ context, pair ∈ more) : dir.Consistent context :=
  ⟨fun pair hmem => h.1 pair (hsub pair hmem),
    h.2.of_subset fun _ hmem => mem_together_of_subset hsub hmem⟩

/-- What the completed context gives, the completed context of a consistent
context that names more gives as well. -/
theorem mem_completed_of_subset (h : dir.Consistent more)
    (hsub : ∀ pair ∈ context, pair ∈ more) {pair : String × Value}
    (hmem : pair ∈ dir.completed context) : pair ∈ dir.completed more := by
  rw [mem_completed_of_consistent (h.of_subset hsub)] at hmem
  rw [mem_completed_of_consistent h]
  exact mem_together_of_subset hsub hmem

/--
**Naming more in a context never allows an entity that was refused.** Take
a consistent context, and a context that names no more. Where the completed
context of the first gives a chosen kind only what the completed context of
the second gives it, a request on an entity that is allowed in the first is
allowed in the second.
-/
theorem AllowsEntityIn.of_more (hconsistent : dir.Consistent more)
    (hsub : ∀ pair ∈ context, pair ∈ more)
    (hchosen : ∀ pair ∈ dir.completed more, (kinds.kind pair.1).map Kind.sort = some .chosen →
      pair ∈ dir.completed context)
    (h : dir.AllowsEntityIn kinds owned user more entityKind message acting entity) :
    dir.AllowsEntityIn kinds owned user context entityKind message acting entity := by
  obtain ⟨hwithin, actor, ⟨scope, hheld, hlies⟩, hallows⟩ := h
  have hcontext := hconsistent.of_subset hsub
  refine ⟨?_, actor,
    ⟨scope, hheld, hlies.of_chosen fun pair _ hsort hin => hchosen pair hin hsort⟩, hallows⟩
  unfold withinContext at hwithin ⊢
  simp only [hconsistent, hcontext, ↓reduceIte] at hwithin ⊢
  exact hwithin.of_subset fun _ hmem => mem_completed_of_subset hconsistent hsub hmem

/--
**Naming one more carried kind never allows an entity that was refused.**
The scopes come from the records, and the configuration names each kind
once. Take a consistent context, and a context that names no more, where
each actor that only the first names is of a carried kind. A request on an
entity that is allowed in the first is allowed in the second.
-/
theorem AllowsEntityIn.of_more_carried {records : Actor → Option (List (String × Value))}
    {memberships : List (Actor × Actor)} (hnodup : (kinds.map (·.name)).Nodup)
    (hconsistent : (ofRecords kinds records memberships).Consistent more)
    (hsub : ∀ pair ∈ context, pair ∈ more)
    (hcarried : ∀ pair ∈ more, pair ∉ context →
      ∃ field, (kinds.kind pair.1).map Kind.sort = some (.carried field))
    (h : (ofRecords kinds records memberships).AllowsEntityIn kinds owned user more entityKind
      message acting entity) :
    (ofRecords kinds records memberships).AllowsEntityIn kinds owned user context entityKind
      message acting entity := by
  refine h.of_more hconsistent hsub ?_
  intro pair hmem hsort
  rw [mem_completed_of_consistent hconsistent] at hmem
  rw [mem_completed_of_consistent (hconsistent.of_subset hsub)]
  have hnamed : ∀ named ∈ more, (kinds.kind named.1).map Kind.sort = some .chosen →
      named ∈ context := by
    intro named hin hchosen
    by_cases hcontext : named ∈ context
    · exact hcontext
    · obtain ⟨field, hfield⟩ := hcarried named hin hcontext
      rw [hchosen] at hfield
      cases hfield
  rcases mem_together.mp hmem with hin | ⟨named, hnamedIn, own, hown, hpair⟩
  · exact mem_together.mpr (.inl (hnamed pair hin hsort))
  · obtain ⟨record, _, hscope⟩ := Option.bind_eq_some_iff.mp hown
    have heq : pair = named := Kinds.eq_own_of_mem_scope_of_chosen hnodup hscope hpair hsort
    rw [heq] at hsort ⊢
    exact mem_together.mpr (.inl (hnamed named hnamedIn hsort))

/--
**Where the context gives every kind of the scopes that an actor is held
in, the policy of the actor is in force for an entity that is within the
context and carries those kinds exactly when the context gives one of
those scopes.** Each kind of those scopes is one that the kind of entity
carries or is chosen.
-/
theorem inForce_iff_of_names
    (hwithin : kinds.Within (dir.withinContext context) entityKind entity)
    (hnames : ∀ scope, HeldIn dir user actor scope →
      ∀ pair ∈ scope, ∃ id, (pair.1, id) ∈ dir.completed context)
    (hkinds : ∀ scope, HeldIn dir user actor scope →
      ∀ pair ∈ scope, (kinds.fieldOf entityKind pair.1).isSome ∨
        (kinds.kind pair.1).map Kind.sort = some .chosen) :
    dir.InForce kinds user context entityKind entity actor ↔
      ∃ scope, HeldIn dir user actor scope ∧ MessageLiesIn (dir.completed context) scope := by
  have hcompleted : kinds.Within (dir.completed context) entityKind entity :=
    hwithin.of_subset fun _ hmem => mem_withinContext_of_mem_completed hmem
  constructor
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨scope, hheld, (Kinds.liesIn_iff_messageLiesIn hcompleted (hnames scope hheld)
      (hkinds scope hheld)).mp hlies⟩
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨scope, hheld, (Kinds.liesIn_iff_messageLiesIn hcompleted (hnames scope hheld)
      (hkinds scope hheld)).mpr hlies⟩

/-- A lookup finds a value for a key that the list gives one. -/
theorem lookup_isSome_of_mem : ∀ {list : List (String × Value)} {key : String} {value : Value},
    (key, value) ∈ list → (list.lookup key).isSome
  | head :: tail, key, value, hmem => by
    rw [List.lookup_cons]
    split
    · rfl
    · rename_i hne
      rcases List.mem_cons.mp hmem with heq | htail
      · rw [← heq] at hne
        simp at hne
      · exact lookup_isSome_of_mem htail

/-- What the completed context gives, the context and the records give
together. -/
theorem mem_together_of_mem_completed {pair : String × Value}
    (hmem : pair ∈ dir.completed context) : pair ∈ dir.together context := by
  by_cases hconsistent : dir.Consistent context
  · exact (mem_completed_of_consistent hconsistent).mp hmem
  · rw [completed_of_not_consistent hconsistent] at hmem
    exact mem_together.mpr (.inl (mem_of_mem_userAlone hmem))

/-- The completed context gives the kind `user` the id that the context
names for it. -/
theorem mem_completed_of_lookup {id : Value} (hlookup : context.lookup userKind = some id) :
    (userKind, id) ∈ dir.completed context := by
  by_cases hconsistent : dir.Consistent context
  · exact mem_completed_of_mem hconsistent (mem_of_lookup_eq_some hlookup)
  · rw [completed_of_not_consistent hconsistent]
    unfold userAlone
    rw [hlookup]
    exact List.mem_singleton.mpr rfl

/-- Where the context names a user, the completed context gives the kind
`user` that id and no other. -/
theorem mem_completed_user_iff {id other : Value} (hlookup : context.lookup userKind = some id) :
    (userKind, other) ∈ dir.completed context ↔ other = id :=
  ⟨fun hmem => oneEach_completed _ hmem _ (mem_completed_of_lookup hlookup) rfl,
    fun heq => heq ▸ mem_completed_of_lookup hlookup⟩

/-- What the completed context gives for a message: what the completed
context gives, and the acting user where that gives no user. -/
theorem mem_completedFor {pair : String × Value} :
    pair ∈ dir.completedFor user context ↔
      pair ∈ dir.completed context ∨
        (((dir.completed context).lookup userKind).isSome = false ∧
          pair = (userKind, user.id)) := by
  unfold completedFor
  split
  · rename_i hsome
    simp [hsome]
  · rename_i hnone
    simp [hnone]

/-- The context that names a user alone names that user. -/
theorem lookup_userAlone {id : Value} (hlookup : context.lookup userKind = some id) :
    (userAlone context).lookup userKind = some id := by
  unfold userAlone
  rw [hlookup]
  simp

/-- A context that names no user names nothing, as the context that names
its user alone. -/
theorem userAlone_of_lookup_eq_none (hlookup : context.lookup userKind = none) :
    userAlone context = [] := by
  unfold userAlone
  rw [hlookup]

/--
For a message, the completed context of a context and of the context that
names its user alone give the same of the pairs that the context and the
records do not give together, and the same of the acting user. Where the
context names no user, the records of the actors that it names give none.
-/
theorem mem_completedFor_userAlone_iff
    (hgiven : context.lookup userKind = none →
      ∀ pair ∈ dir.together context, pair.1 ≠ userKind)
    {pair : String × Value}
    (hpair : pair ∉ dir.together context ∨ pair = (userKind, user.id)) :
    pair ∈ dir.completedFor user context ↔
      pair ∈ dir.completedFor user (userAlone context) := by
  have halone : ∀ {other : String × Value}, other ∈ dir.completed (userAlone context) →
      other ∈ dir.together context := fun hmem =>
    mem_together_of_subset (fun _ h => mem_of_mem_userAlone h) (mem_together_of_mem_completed hmem)
  cases hlookup : context.lookup userKind with
  | none =>
    have hnone : ((dir.completed context).lookup userKind).isSome = false := by
      cases hfound : (dir.completed context).lookup userKind with
      | none => rfl
      | some id =>
        exact absurd rfl
          (hgiven hlookup _ (mem_together_of_mem_completed (mem_of_lookup_eq_some hfound)))
    rw [mem_completedFor, mem_completedFor, userAlone_of_lookup_eq_none hlookup, completed_nil]
    constructor
    · rintro (hmem | ⟨_, heq⟩)
      · rcases hpair with hout | heq
        · exact absurd (mem_together_of_mem_completed hmem) hout
        · exact .inr ⟨rfl, heq⟩
      · exact .inr ⟨rfl, heq⟩
    · rintro (hmem | ⟨_, heq⟩)
      · exact absurd hmem List.not_mem_nil
      · exact .inr ⟨hnone, heq⟩
  | some id =>
    have hsome : ((dir.completed context).lookup userKind).isSome = true :=
      lookup_isSome_of_mem (mem_completed_of_lookup hlookup)
    have hsomeAlone : ((dir.completed (userAlone context)).lookup userKind).isSome = true :=
      lookup_isSome_of_mem (mem_completed_of_lookup (lookup_userAlone hlookup))
    rw [mem_completedFor, mem_completedFor]
    constructor
    · rintro (hmem | ⟨hnone, _⟩)
      · rcases hpair with hout | heq
        · exact absurd (mem_together_of_mem_completed hmem) hout
        · rw [heq] at hmem ⊢
          exact .inl ((mem_completed_user_iff (lookup_userAlone hlookup)).mpr
            ((mem_completed_user_iff hlookup).mp hmem))
      · rw [hsome] at hnone
        cases hnone
    · rintro (hmem | ⟨hnone, _⟩)
      · rcases hpair with hout | heq
        · exact absurd (halone hmem) hout
        · rw [heq] at hmem ⊢
          exact .inl ((mem_completed_user_iff hlookup).mpr
            ((mem_completed_user_iff (lookup_userAlone hlookup)).mp hmem))
      · rw [hsomeAlone] at hnone
        cases hnone

/--
**A user who holds nothing in what a context names has, for a message, the
policies in force of the context that names its user alone.** The user's
own scope is the user alone. No other actor of the reach is held in a scope
that gives an id which the context and the records of the actors that it
names give together. Where the context names no user, those records give
none. The context need not be consistent.
-/
theorem inForceMessage_iff_userAlone
    (hown : dir.scope user = some [(userKind, user.id)])
    (hgiven : context.lookup userKind = none →
      ∀ pair ∈ dir.together context, pair.1 ≠ userKind)
    (hapart : ∀ other scope, HeldIn dir user other scope → other ≠ user →
      ∀ pair ∈ scope, pair ∉ dir.together context) :
    dir.InForceMessage user context actor ↔
      dir.InForceMessage user (userAlone context) actor := by
  have hpairs : ∀ scope, HeldIn dir user actor scope → ∀ pair ∈ scope,
      pair ∉ dir.together context ∨ pair = (userKind, user.id) := by
    intro scope hheld pair hmem
    by_cases hactor : actor = user
    · subst hactor
      have hscope := (heldIn_user_iff.mp hheld).symm.trans hown
      cases hscope
      exact .inr (List.mem_singleton.mp hmem)
    · exact .inl (hapart actor scope hheld hactor pair hmem)
  have hsame : ∀ scope, HeldIn dir user actor scope → ∀ pair ∈ scope,
      (pair ∈ dir.completedFor user context ↔
        pair ∈ dir.completedFor user (userAlone context)) := fun scope hheld pair hmem =>
    mem_completedFor_userAlone_iff hgiven (hpairs scope hheld pair hmem)
  constructor
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨scope, hheld, fun pair hmem => (hsame scope hheld pair hmem).mp (hlies pair hmem)⟩
  · rintro ⟨scope, hheld, hlies⟩
    exact ⟨scope, hheld, fun pair hmem => (hsame scope hheld pair hmem).mpr (hlies pair hmem)⟩

/--
**Such a user is answered, for a message, by what was sent and by the
policies in force of the context that names its user alone.** Under the
three conditions of `inForceMessage_iff_userAlone`, the rule allows a
message in a context exactly when its own ids repeat the context as it was
sent, and a policy that is in force in the context which names its user
alone allows it. The context need not be consistent.
-/
theorem allowsMessageIn_iff_userAlone
    (hown : dir.scope user = some [(userKind, user.id)])
    (hgiven : context.lookup userKind = none →
      ∀ pair ∈ dir.together context, pair.1 ≠ userKind)
    (hapart : ∀ other scope, HeldIn dir user other scope → other ≠ user →
      ∀ pair ∈ scope, pair ∉ dir.together context) :
    dir.AllowsMessageIn kinds owned user context message acting ↔
      kinds.Repeats (sentFor user context) message ∧
        ∃ actor, dir.InForceMessage user (userAlone context) actor ∧
          (owned actor).AllowsMessage message acting := by
  unfold AllowsMessageIn
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨actor, hforce, hallows⟩
    exact ⟨actor, (inForceMessage_iff_userAlone hown hgiven hapart).mp hforce, hallows⟩
  · rintro ⟨actor, hforce, hallows⟩
    exact ⟨actor, (inForceMessage_iff_userAlone hown hgiven hapart).mpr hforce, hallows⟩

end Directory

end SenecaAccess
