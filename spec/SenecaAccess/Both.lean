import SenecaAccess.Message
import SenecaAccess.Join

/-!
# What two policies both allow

A policy has no constructor for "what both of these allow", and it needs
none. `Policy.both` builds that policy from the three constructors there
are, and it allows a query exactly when each of the two policies allows it
(`Policy.allows_both_iff`). It is the same for an entity and for a message
that names no entity (`Policy.allowsEntity_both_iff`,
`Policy.allowsMessage_both_iff`).

Each pattern that the one grants is put with each pattern that the other
grants, as one pattern (`joinPattern`), which gives each key once where the
first of the two does. Where the two ask one key for two different values,
neither of them the star, no query matches both, and the pair gives no
pattern. The exclusions of both are kept as they are. So what
`Policy.both` builds can be defined where the two policies can
(`Policy.Definable.both`).

With a grant that asks, with the star, that a system value has a value,
`Policy.both` holds a whole policy to messages for which the core filled
that value (`Policy.allowsMessage_both_filled_iff`).
-/

namespace SenecaAccess

open Patrun

namespace Permission

/--
The permission that permits what two permissions both permit: every pattern
of the first put with every pattern of the second, as one pattern
(`joinPattern`). Where a pattern of the second asks a key for one value and
the pattern that it is put with asks it for another, neither of them the
star, no query matches both, and the two give no pattern. A pattern of the
first that gives a key twice keeps it twice (`keys_joinPattern`).
-/
def both (first second : Permission) : Permission :=
  first.flatMap fun left => second.filterMap fun right => joinPattern left right

/-- `both` permits a query exactly when each of the two permissions does. -/
theorem permits_both_iff {first second : Permission} {query : Query} :
    (both first second).Permits query ↔ first.Permits query ∧ second.Permits query := by
  constructor
  · rintro ⟨pattern, hmem, hmatch⟩
    obtain ⟨left, hleft, hmem⟩ := List.mem_flatMap.mp hmem
    obtain ⟨right, hright, hsome⟩ := List.mem_filterMap.mp hmem
    obtain ⟨hmatchLeft, hmatchRight⟩ := matches_joinPattern_iff.mp ⟨pattern, hsome, hmatch⟩
    exact ⟨⟨left, hleft, hmatchLeft⟩, ⟨right, hright, hmatchRight⟩⟩
  · rintro ⟨⟨left, hleft, hmatchLeft⟩, ⟨right, hright, hmatchRight⟩⟩
    obtain ⟨joined, hsome, hmatch⟩ := matches_joinPattern_iff.mpr ⟨hmatchLeft, hmatchRight⟩
    exact ⟨joined, List.mem_flatMap.mpr ⟨left, hleft,
      List.mem_filterMap.mpr ⟨right, hright, hsome⟩⟩, hmatch⟩

/-- **`both` gives each key once where the first permission does**, whatever
the second repeats. -/
theorem nodup_keys_both {first second : Permission}
    (hfirst : ∀ pattern ∈ first, (Pattern.keys pattern).Nodup) :
    ∀ pattern ∈ both first second, (Pattern.keys pattern).Nodup := by
  intro pattern hmem
  obtain ⟨left, hleft, hmem⟩ := List.mem_flatMap.mp hmem
  obtain ⟨right, _, hsome⟩ := List.mem_filterMap.mp hmem
  exact nodup_keys_joinPattern (hfirst left hleft) hsome

/-- `both` names keys of the two permissions, and no other. -/
theorem keys_both_subset {first second : Permission} {key : Key}
    (hkey : key ∈ (both first second).flatMap Pattern.keys) :
    key ∈ first.flatMap Pattern.keys ∨ key ∈ second.flatMap Pattern.keys := by
  obtain ⟨pattern, hmem, hkey⟩ := List.mem_flatMap.mp hkey
  obtain ⟨left, hleft, hmem⟩ := List.mem_flatMap.mp hmem
  obtain ⟨right, hright, hsome⟩ := List.mem_filterMap.mp hmem
  rcases keys_joinPattern_subset hsome key hkey with hin | hin
  · exact .inl (List.mem_flatMap.mpr ⟨left, hleft, hin⟩)
  · exact .inr (List.mem_flatMap.mpr ⟨right, hright, hin⟩)

/-- A permission that permits a query holds a pattern. -/
theorem ne_nil_of_permits {permission : Permission} {query : Query}
    (hpermits : permission.Permits query) : permission ≠ [] :=
  fun hnil => not_permits_nil (hnil ▸ hpermits)

end Permission

namespace Policy

/--
One clause of each of two policies as one part of `both`: the grants by
`Permission.both`, and the exclusions of both together. There is no part
where `Permission.both` gives no pattern. Such a part would allow nothing,
whatever it excluded.
-/
def bothClause (left right : Permission × Permission) : Option Policy :=
  match Permission.both left.1 right.1 with
  | [] => none
  | granted => some ((grant granted).excluding (left.2 ++ right.2))

/-- A part is given exactly where `Permission.both` gives a pattern, and it
is then the grant of what `Permission.both` gives, apart from the
exclusions of both clauses. -/
theorem bothClause_eq_some_iff {left right : Permission × Permission} {part : Policy} :
    bothClause left right = some part ↔
      Permission.both left.1 right.1 ≠ [] ∧
        part = (grant (Permission.both left.1 right.1)).excluding (left.2 ++ right.2) := by
  unfold bothClause
  split
  · rename_i hnil
    simp [hnil]
  · rename_i hne
    constructor
    · intro hsome
      cases hsome
      exact ⟨hne, rfl⟩
    · rintro ⟨_, rfl⟩
      rfl

/--
The policy that allows what two policies both allow. Each clause of the
first is put with each clause of the second (`bothClause`): the grants by
`Permission.both`, and the exclusions of both together. A pair of clauses
that grants nothing is left out, with its exclusions.
-/
def both (first second : Policy) : Policy :=
  merge (first.clauses.flatMap fun left => second.clauses.filterMap fun right =>
    bothClause left right)

/--
**A policy can ask for both.** `both` allows a query exactly when each of
the two policies allows it. The rule has no constructor for this, and needs
none.
-/
theorem allows_both_iff {first second : Policy} {query : Query} :
    (both first second).Allows query ↔ first.Allows query ∧ second.Allows query := by
  unfold both
  rw [allows_merge, allows_iff_clauses, allows_iff_clauses]
  constructor
  · intro ⟨policy, hmem, hallows⟩
    obtain ⟨left, hleft, hmem⟩ := List.mem_flatMap.mp hmem
    obtain ⟨right, hright, hsome⟩ := List.mem_filterMap.mp hmem
    obtain ⟨_, rfl⟩ := bothClause_eq_some_iff.mp hsome
    obtain ⟨hgranted, hclear⟩ := hallows
    have hboth := Permission.permits_both_iff.mp hgranted
    exact ⟨⟨left, hleft, hboth.1, fun h => hclear (Permission.permits_append.mpr (.inl h))⟩,
      ⟨right, hright, hboth.2, fun h => hclear (Permission.permits_append.mpr (.inr h))⟩⟩
  · intro ⟨⟨left, hleft, hgrantedLeft, hclearLeft⟩,
      ⟨right, hright, hgrantedRight, hclearRight⟩⟩
    have hgranted : (Permission.both left.1 right.1).Permits query :=
      Permission.permits_both_iff.mpr ⟨hgrantedLeft, hgrantedRight⟩
    exact ⟨_, List.mem_flatMap.mpr ⟨left, hleft, List.mem_filterMap.mpr ⟨right, hright,
        bothClause_eq_some_iff.mpr ⟨Permission.ne_nil_of_permits hgranted, rfl⟩⟩⟩,
      hgranted, fun h => (Permission.permits_append.mp h).elim hclearLeft hclearRight⟩

/--
The same for an entity. The exclusions of both are asked of the gathered
query as each policy's own are, so a fact that was left out counts as met
in both.
-/
theorem allowsEntity_both_iff {first second : Policy} {message actor entity : Query} :
    (both first second).AllowsEntity message actor entity ↔
      first.AllowsEntity message actor entity ∧ second.AllowsEntity message actor entity := by
  rw [allowsEntity_iff_clauses (policy := first), allowsEntity_iff_clauses (policy := second)]
  unfold AllowsEntity both
  rw [asked_merge, allows_merge]
  constructor
  · intro ⟨policy, hmem, hallows⟩
    obtain ⟨written, hwritten, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨left, hleft, hwritten⟩ := List.mem_flatMap.mp hwritten
    obtain ⟨right, hright, hsome⟩ := List.mem_filterMap.mp hwritten
    obtain ⟨_, rfl⟩ := bothClause_eq_some_iff.mp hsome
    obtain ⟨hgranted, hclear⟩ := hallows
    have hboth := Permission.permits_both_iff.mp hgranted
    rw [List.map_append] at hclear
    exact ⟨⟨left, hleft, hboth.1, fun h => hclear (Permission.permits_append.mpr (.inl h))⟩,
      ⟨right, hright, hboth.2, fun h => hclear (Permission.permits_append.mpr (.inr h))⟩⟩
  · intro ⟨⟨left, hleft, hgrantedLeft, hclearLeft⟩,
      ⟨right, hright, hgrantedRight, hclearRight⟩⟩
    have hgranted : (Permission.both left.1 right.1).Permits (gather message actor entity) :=
      Permission.permits_both_iff.mpr ⟨hgrantedLeft, hgrantedRight⟩
    refine ⟨_, List.mem_map.mpr ⟨_, List.mem_flatMap.mpr
      ⟨left, hleft, List.mem_filterMap.mpr ⟨right, hright,
        bothClause_eq_some_iff.mpr ⟨Permission.ne_nil_of_permits hgranted, rfl⟩⟩⟩, rfl⟩, ?_, ?_⟩
    · exact hgranted
    · intro h
      rw [List.map_append] at h
      exact (Permission.permits_append.mp h).elim hclearLeft hclearRight

/--
The same for a message that names no entity. There the exclusions of both
are asked as they are written.
-/
theorem allowsMessage_both_iff {first second : Policy} {message actor : Query} :
    (both first second).AllowsMessage message actor ↔
      first.AllowsMessage message actor ∧ second.AllowsMessage message actor :=
  allows_both_iff

/--
**A rule that holds while a system value is missing.** `both` of a policy
and the grant that asks, with the star, that a system value has a value
allows a message exactly when the policy allows it and the core filled
that value. So no message passes an exclusion of the policy on that value
because the value was not filled.
-/
theorem allowsMessage_both_filled_iff {policy : Policy} {message actor : Query}
    {name : String} :
    (both policy (grant [[(markSystem name, star)]])).AllowsMessage message actor ↔
      policy.AllowsMessage message actor ∧ ∃ value, actor (markSystem name) = some value := by
  rw [allowsMessage_both_iff, allowsMessage_grant, Permission.permits_singleton,
    matches_pair_iff, gatherMessage_of_system (sourceOf_markSystem name)]
  exact and_congr Iff.rfl
    ⟨fun ⟨found, hfound, _⟩ => ⟨found, hfound⟩,
      fun ⟨found, hfound⟩ => ⟨found, hfound, .inl rfl⟩⟩

/-- A pattern of `both` is a pattern that `Permission.both` gives for the
grants of a clause of each policy, or a pattern that one of those two
clauses excludes. -/
theorem mem_patterns_both {first second : Policy} {pattern : Pattern}
    (hmem : pattern ∈ (both first second).patterns) :
    ∃ left ∈ first.clauses, ∃ right ∈ second.clauses,
      pattern ∈ Permission.both left.1 right.1 ∨ pattern ∈ left.2 ∨ pattern ∈ right.2 := by
  unfold both at hmem
  generalize hparts : (first.clauses.flatMap fun left => second.clauses.filterMap fun right =>
    bothClause left right) = parts at hmem
  have hpart : ∀ part ∈ parts, ∃ left ∈ first.clauses, ∃ right ∈ second.clauses,
      part = (grant (Permission.both left.1 right.1)).excluding (left.2 ++ right.2) := by
    intro part hin
    rw [← hparts] at hin
    obtain ⟨left, hleft, hin⟩ := List.mem_flatMap.mp hin
    obtain ⟨right, hright, hsome⟩ := List.mem_filterMap.mp hin
    exact ⟨left, hleft, right, hright, (bothClause_eq_some_iff.mp hsome).2⟩
  clear hparts
  induction parts with
  | nil => simp [merge, patterns] at hmem
  | cons head tail ih =>
    have hsplit : pattern ∈ head.patterns ++ (merge tail).patterns := hmem
    rcases List.mem_append.mp hsplit with hhead | htail
    · obtain ⟨left, hleft, right, hright, rfl⟩ := hpart head List.mem_cons_self
      refine ⟨left, hleft, right, hright, ?_⟩
      simp only [patterns, List.mem_append] at hhead
      rcases hhead with hgrant | hexcluded | hexcluded
      · exact .inl hgrant
      · exact .inr (.inl hexcluded)
      · exact .inr (.inr hexcluded)
    · exact ih htail fun part hin => hpart part (List.mem_cons_of_mem _ hin)

/-- **What both allow gives each key once where the two policies do.** -/
theorem KeyedOnce.both {first second : Policy} (hfirst : first.KeyedOnce)
    (hsecond : second.KeyedOnce) : (Policy.both first second).KeyedOnce := by
  intro pattern hmem
  obtain ⟨left, hleft, right, hright, hcases⟩ := mem_patterns_both hmem
  rcases hcases with hgrant | hexcluded | hexcluded
  · exact Permission.nodup_keys_both
      (fun inner hinner => hfirst inner (mem_patterns_of_mem_clauses hleft (.inl hinner)))
      pattern hgrant
  · exact hfirst pattern (mem_patterns_of_mem_clauses hleft (.inr hexcluded))
  · exact hsecond pattern (mem_patterns_of_mem_clauses hright (.inr hexcluded))

/-- **What both allow is well formed where the two policies are.** It names
no key that the two do not name. -/
theorem WellFormed.both {first second : Policy} (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) : (Policy.both first second).WellFormed := by
  intro key hkey
  obtain ⟨pattern, hmem, hin⟩ := List.mem_flatMap.mp hkey
  obtain ⟨left, hleft, right, hright, hcases⟩ := mem_patterns_both hmem
  rcases hcases with hgrant | hexcluded | hexcluded
  · rcases Permission.keys_both_subset (List.mem_flatMap.mpr ⟨pattern, hgrant, hin⟩) with
      hside | hside
    · obtain ⟨inner, hinner, hinnerKey⟩ := List.mem_flatMap.mp hside
      exact hfirst key (List.mem_flatMap.mpr
        ⟨inner, mem_patterns_of_mem_clauses hleft (.inl hinner), hinnerKey⟩)
    · obtain ⟨inner, hinner, hinnerKey⟩ := List.mem_flatMap.mp hside
      exact hsecond key (List.mem_flatMap.mpr
        ⟨inner, mem_patterns_of_mem_clauses hright (.inl hinner), hinnerKey⟩)
  · exact hfirst key (List.mem_flatMap.mpr
      ⟨pattern, mem_patterns_of_mem_clauses hleft (.inr hexcluded), hin⟩)
  · exact hsecond key (List.mem_flatMap.mpr
      ⟨pattern, mem_patterns_of_mem_clauses hright (.inr hexcluded), hin⟩)

/--
**What both allow can be defined where the two policies can.** `both` of
two policies that can be defined is well formed, and each of its patterns
gives each key once. So it is given back when it is defined
(`Policy.define_of_definable`).
-/
theorem Definable.both {first second : Policy} (hfirst : first.Definable)
    (hsecond : second.Definable) : (Policy.both first second).Definable :=
  ⟨WellFormed.both hfirst.1 hsecond.1, KeyedOnce.both hfirst.2 hsecond.2⟩

end Policy

end SenecaAccess
