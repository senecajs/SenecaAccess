import SenecaAccess.Pattern

/-!
# Permissions

A permission is a set of patterns. Each pattern is a grant: it permits the
messages that match it. A permission permits a message when any one of its
patterns does.

A permission only grants. Merging permissions, and excluding from them, is
done by a policy (`SenecaAccess.Policy`).
-/

namespace SenecaAccess

/--
A permission: a finite set of patterns.

It is written as a list, but only membership matters. Order and repetition
have no effect (`Permission.permits_congr`).
-/
abbrev Permission (Value : Type) := List (Pattern Value)

namespace Permission

variable {Value : Type}

/-- A permission permits a message when at least one of its patterns
matches the message. -/
def Permits (permission : Permission Value) (message : Message Value) : Prop :=
  ∃ pattern ∈ permission, pattern.Matches message

/-- Whether a permission permits a message can be computed: try each
pattern in turn. -/
instance [DecidableEq Value] (permission : Permission Value) (message : Message Value) :
    Decidable (permission.Permits message) :=
  inferInstanceAs (Decidable (∃ pattern ∈ permission, Pattern.Matches pattern message))

variable {permission larger first second : Permission Value}
variable {pattern general specific : Pattern Value}
variable {message wider : Message Value}

/--
**The core rule, unfolded.** A permission permits a message exactly when
one of its patterns has all of its properties in the message.
-/
theorem permits_iff :
    permission.Permits message ↔
      ∃ pattern ∈ permission,
        ∀ (key : String) (value : Value),
          pattern[key]? = some value → message[key]? = some value :=
  Iff.rfl

/-- **Default deny.** The empty permission permits nothing. -/
theorem not_permits_nil : ¬ Permits ([] : Permission Value) message :=
  fun ⟨_, hmem, _⟩ => nomatch hmem

/--
Adding a pattern to a permission adds exactly the messages that pattern
matches.
-/
theorem permits_cons :
    Permits (pattern :: permission) message ↔
      pattern.Matches message ∨ permission.Permits message := by
  constructor
  · intro ⟨candidate, hmem, hmatch⟩
    cases hmem with
    | head => exact .inl hmatch
    | tail _ hmem => exact .inr ⟨candidate, hmem, hmatch⟩
  · intro h
    cases h with
    | inl hmatch => exact ⟨pattern, List.mem_cons_self .., hmatch⟩
    | inr h =>
      let ⟨candidate, hmem, hmatch⟩ := h
      exact ⟨candidate, List.mem_cons_of_mem _ hmem, hmatch⟩

/-- A permission with one pattern permits exactly the messages that pattern matches. -/
theorem permits_singleton : Permits [pattern] message ↔ pattern.Matches message :=
  permits_cons.trans
    ⟨fun h => h.elim id fun hnone => absurd hnone not_permits_nil, .inl⟩

/--
Putting two permissions together permits exactly what either one permits.
-/
theorem permits_append :
    Permits (first ++ second) message ↔ first.Permits message ∨ second.Permits message := by
  constructor
  · intro ⟨candidate, hmem, hmatch⟩
    cases List.mem_append.mp hmem with
    | inl hmem => exact .inl ⟨candidate, hmem, hmatch⟩
    | inr hmem => exact .inr ⟨candidate, hmem, hmatch⟩
  · intro h
    cases h with
    | inl h =>
      let ⟨candidate, hmem, hmatch⟩ := h
      exact ⟨candidate, List.mem_append.mpr (.inl hmem), hmatch⟩
    | inr h =>
      let ⟨candidate, hmem, hmatch⟩ := h
      exact ⟨candidate, List.mem_append.mpr (.inr hmem), hmatch⟩

/--
**Grants only add.** A permission with more patterns permits at least as
much. No pattern can take away what another pattern grants.
-/
theorem Permits.mono (h : permission.Permits message) (hsub : permission ⊆ larger) :
    larger.Permits message :=
  let ⟨candidate, hmem, hmatch⟩ := h
  ⟨candidate, hsub hmem, hmatch⟩

/--
**A permission is a set.** Two permissions with the same patterns permit
the same messages, whatever the order or repetition of those patterns.
-/
theorem permits_congr (hsame : ∀ pattern, pattern ∈ permission ↔ pattern ∈ larger) :
    permission.Permits message ↔ larger.Permits message :=
  ⟨fun h => h.mono fun _ hmem => (hsame _).mp hmem,
   fun h => h.mono fun _ hmem => (hsame _).mpr hmem⟩

/--
A permission sees a message only through its patterns. Two messages that
every pattern of the permission matches alike are permitted alike.
-/
theorem permits_congr_matches {other : Message Value}
    (hsame : ∀ pattern ∈ permission, pattern.Matches message ↔ pattern.Matches other) :
    permission.Permits message ↔ permission.Permits other :=
  ⟨fun ⟨candidate, hmem, hmatch⟩ => ⟨candidate, hmem, (hsame candidate hmem).mp hmatch⟩,
   fun ⟨candidate, hmem, hmatch⟩ => ⟨candidate, hmem, (hsame candidate hmem).mpr hmatch⟩⟩

/-- A permission that contains the empty pattern permits every message. -/
theorem permits_of_empty_mem (hmem : (∅ : Pattern Value) ∈ permission) :
    permission.Permits message :=
  ⟨∅, hmem, Pattern.matches_empty message⟩

/--
Extra properties are ignored. A permitted message stays permitted when
properties are added to it.
-/
theorem Permits.extend (h : permission.Permits message) (hmore : message.Within wider) :
    permission.Permits wider :=
  let ⟨candidate, hmem, hmatch⟩ := h
  ⟨candidate, hmem, hmatch.extend hmore⟩

/--
**Specificity does not matter.** Adding a pattern that asks for everything
an existing pattern asks for, and possibly more, changes nothing: whatever
the new pattern matches, the existing one already matched.
-/
theorem permits_cons_of_within (hmem : general ∈ permission)
    (hless : Message.Within general specific) :
    Permits (specific :: permission) message ↔ permission.Permits message :=
  ⟨fun h =>
     (permits_cons.mp h).elim (fun hmatch => ⟨general, hmem, hmatch.weaken hless⟩) id,
   fun h => permits_cons.mpr (.inr h)⟩

end Permission

end SenecaAccess
