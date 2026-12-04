import SenecaAccess.Query

/-!
# Permissions

A permission is a set of patrun patterns. Each pattern is a grant: it
permits the queries that match it. A permission permits a query when any
one of its patterns matches it.

A permission only grants. Merging permissions, and excluding from them, is
done by a policy (`SenecaAccess.Policy`).
-/

namespace SenecaAccess

open Patrun

/--
A permission: a finite set of patrun patterns.

It is written as a list, but only membership matters. Order and repetition
have no effect (`Permission.permits_congr`). Each pattern is a list of
pairs; the module doc of `SenecaAccess.Query` says what a list that gives a
key twice means, and how a pattern relates to the canonical form a router
holds.
-/
abbrev Permission := List Pattern

namespace Permission

/-- A permission permits a query when at least one of its patterns matches
the query. -/
def Permits (permission : Permission) (query : Query) : Prop :=
  ∃ pattern ∈ permission, Matches pattern query

/-- Whether a permission permits a query can be computed: try each pattern
in turn, with patrun's `isMatch`. -/
instance decidablePermits (permission : Permission) (query : Query) :
    Decidable (permission.Permits query) :=
  inferInstanceAs (Decidable (∃ pattern ∈ permission, Matches pattern query))

variable {permission larger first second : Permission}
variable {pattern general specific : Pattern}
variable {query wider : Query}

/--
**The core rule, unfolded.** A permission permits a query exactly when one
of its patterns matches it in patrun's sense: for every pair of the
pattern, the query has a value for the pair's key, and that value is the
pair's, unless the pair's value is the star.
-/
theorem permits_iff :
    permission.Permits query ↔
      ∃ pattern ∈ permission,
        ∀ pair ∈ pattern,
          ∃ value, query pair.1 = some value ∧ (pair.2 = star ∨ pair.2 = value) :=
  Iff.rfl

/-- **Default deny.** The empty permission permits nothing. -/
theorem not_permits_nil : ¬ Permits ([] : Permission) query :=
  fun ⟨_, hmem, _⟩ => nomatch hmem

/--
Adding a pattern to a permission adds exactly the queries that pattern
matches.
-/
theorem permits_cons :
    Permits (pattern :: permission) query ↔
      Matches pattern query ∨ permission.Permits query := by
  constructor
  · intro ⟨candidate, hmem, hmatch⟩
    cases hmem with
    | head => exact .inl hmatch
    | tail _ hmem => exact .inr ⟨candidate, hmem, hmatch⟩
  · intro h
    cases h with
    | inl hmatch => exact ⟨pattern, List.mem_cons_self, hmatch⟩
    | inr h =>
      let ⟨candidate, hmem, hmatch⟩ := h
      exact ⟨candidate, List.mem_cons_of_mem _ hmem, hmatch⟩

/-- A permission with one pattern permits exactly the queries that pattern
matches. -/
theorem permits_singleton : Permits [pattern] query ↔ Matches pattern query :=
  permits_cons.trans
    ⟨fun h => h.elim id fun hnone => absurd hnone not_permits_nil, .inl⟩

/--
Putting two permissions together permits exactly what either one permits.
-/
theorem permits_append :
    Permits (first ++ second) query ↔ first.Permits query ∨ second.Permits query := by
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
theorem Permits.mono (h : permission.Permits query) (hsub : permission ⊆ larger) :
    larger.Permits query :=
  let ⟨candidate, hmem, hmatch⟩ := h
  ⟨candidate, hsub hmem, hmatch⟩

/--
**A permission is a set.** Two permissions with the same patterns permit
the same queries, whatever the order or repetition of those patterns.
-/
theorem permits_congr (hsame : ∀ pattern, pattern ∈ permission ↔ pattern ∈ larger) :
    permission.Permits query ↔ larger.Permits query :=
  ⟨fun h => h.mono fun _ hmem => (hsame _).mp hmem,
   fun h => h.mono fun _ hmem => (hsame _).mpr hmem⟩

/--
A permission sees a query only through its patterns. Two queries that
every pattern of the permission matches alike are permitted alike.
-/
theorem permits_congr_matches {other : Query}
    (hsame : ∀ pattern ∈ permission, Matches pattern query ↔ Matches pattern other) :
    permission.Permits query ↔ permission.Permits other :=
  ⟨fun ⟨candidate, hmem, hmatch⟩ => ⟨candidate, hmem, (hsame candidate hmem).mp hmatch⟩,
   fun ⟨candidate, hmem, hmatch⟩ => ⟨candidate, hmem, (hsame candidate hmem).mpr hmatch⟩⟩

/-- A permission that holds the empty pattern permits every query. -/
theorem permits_of_empty_mem (hmem : ([] : Pattern) ∈ permission) :
    permission.Permits query :=
  ⟨[], hmem, matches_nil query⟩

/--
Extra values are ignored. A permitted query stays permitted when values
are given to more keys.
-/
theorem Permits.extend (h : permission.Permits query) (hmore : Within query wider) :
    permission.Permits wider :=
  let ⟨candidate, hmem, hmatch⟩ := h
  ⟨candidate, hmem, matches_of_within hmatch hmore⟩

/--
**Specificity does not matter.** Adding a pattern that contains one already
there, in the sense of patrun's `Pattern.Contains`, changes nothing:
whatever the new pattern matches, the one already there matches too
(`Matches.of_contains`).
-/
theorem permits_cons_of_contains (hmem : general ∈ permission)
    (hcontains : specific.Contains general) :
    Permits (specific :: permission) query ↔ permission.Permits query :=
  ⟨fun h =>
     (permits_cons.mp h).elim
       (fun hmatch => ⟨general, hmem, Matches.of_contains hmatch hcontains⟩) id,
   fun h => permits_cons.mpr (.inr h)⟩

end Permission

end SenecaAccess
