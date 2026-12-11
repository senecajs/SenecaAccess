import SenecaAccess.Entity
import SenecaAccess.Message
import SenecaAccess.Expressiveness
import SenecaAccess.Join

/-!
# Coverage: what the analyses share

The modules under `SenecaAccess.Coverage` try the access rule on permission
models from outside: each one builds a model with the rule as it stands, and
says how much of the model the rule decides. `docs/coverage/README.md` has
the method.

This module holds what more than one of them uses. It adds nothing to the
rule. Each statement is about `Permission`, `Policy` and the entity check as
they are.

* **Both.** A policy has no constructor for "what both of these allow", and
  it needs none: `Policy.both` builds that policy from the three
  constructors there are (`Policy.allows_both_iff`). This is what a token
  needs, which may do only what its own grants and its owner's both allow.
  It is the same for an entity and for a message that names no entity
  (`Policy.allowsEntity_both_iff`, `Policy.allowsMessage_both_iff`). With a
  grant that asks, with the star, that a system value has a value, it holds
  a whole policy to messages for which the core filled that value
  (`Policy.allowsMessage_both_filled_iff`). Each pattern that the one
  grants is put with each pattern that the other grants, as one pattern
  (`joinPattern`), which gives each key once where the first of the two
  does. So what `Policy.both` builds can be defined where the two policies
  can (`Policy.Definable.both`).
* **An update is two separate checks.** The stored entity and the written
  entity are each checked on their own, so the rule cannot relate one to the
  other. Whatever change it allows, it allows the change back
  (`Policy.allowsOperation_update_comm`), and it allows any stored entity it
  lets an actor touch to be rewritten into any entity it lets them leave
  behind (`Policy.AllowsOperation.update_mix`). So "this field may not
  change" and "only from this state to that one" cannot be said of an
  update.
* **A value is tested for equality, and for nothing else.** A policy cannot
  tell apart two values that none of its patterns writes
  (`Policy.allows_congr_unwritten`). Three limits follow, beside the two of
  `SenecaAccess.Expressiveness`. No policy decides a property that some
  unwritten value has and another lacks (`Policy.no_policy_tests_property`),
  such as being a string that starts with given text
  (`Policy.no_policy_tests_prefix`). And no policy puts two numbers in
  order, whether they are number values
  (`Policy.no_policy_orders_two_numbers`) or are written another way in
  which no two are alike (`Policy.no_policy_orders_two_keys`), so none says
  that a time is past, or that an amount is within a limit.
* **The star is not a value.** The text `*` in a query is taken as any value
  a policy does not write is (`Policy.allows_star_value_iff`), so no policy
  asks for that text itself (`Policy.no_policy_asks_for_star`). A stored
  value of `*`, written into a pattern, is read as the star.
-/

namespace SenecaAccess

open Patrun

namespace Permission

/--
The permission that permits what two permissions both permit: every pattern
of the first put with every pattern of the second, as one pattern
(`joinPattern`). Where a pattern of the second asks a key for one value and
the pattern that it is put with asks it for another, no query matches both,
and the two give no pattern. A pattern of the first that gives a key twice
keeps it twice (`keys_joinPattern`).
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

variable {policy : Policy} {message actor : Query}

/--
**An update can be turned round.** The rule checks the stored entity and
the written entity each on its own, so it allows a change exactly when it
allows the change back. No policy allows `pending` to become `cancelled`
and refuses `cancelled` becoming `pending`, for the same message and actor.
-/
theorem allowsOperation_update_comm {stored updated : Query} :
    policy.AllowsOperation message actor (.update stored updated) ↔
      policy.AllowsOperation message actor (.update updated stored) :=
  And.comm

/--
**An update cannot relate what is stored to what is written.** If an actor
may change one entity, and may change another, then they may rewrite the
first as it stands into what the second becomes. So a policy that lets a
field hold either of two values lets an update change the one into the
other: no policy says that a field keeps the value it has.
-/
theorem AllowsOperation.update_mix {stored updated otherStored otherUpdated : Query}
    (h : policy.AllowsOperation message actor (.update stored updated))
    (hother : policy.AllowsOperation message actor (.update otherStored otherUpdated)) :
    policy.AllowsOperation message actor (.update stored otherUpdated) :=
  ⟨h.1, hother.2⟩

/-! ## What a policy cannot test -/

/--
**A value is tested for equality, and for nothing else.** A policy cannot
tell apart two values that none of its patterns writes
(`Policy.allows_congr_unwritten`). So no policy decides a property of a value
that holds of some value outside any finite list of values, and fails of
another.

A property that only finitely many values have, or only finitely many lack,
is not of this kind: those values can be written out, one pattern each. The
one value that cannot be written out is the text `*`
(`Policy.no_policy_asks_for_star`).
-/
theorem no_policy_tests_property (key : Key) (holds : Value → Prop)
    (hholds : ∀ values : List Value, ∃ value, value ∉ values ∧ holds value)
    (hfails : ∀ values : List Value, ∃ value, value ∉ values ∧ ¬ holds value) :
    ¬ ∃ policy : Policy, ∀ value : Value,
        policy.Allows (queryOf [(key, value)]) ↔ holds value := by
  intro ⟨policy, hexact⟩
  -- a value with the property, and a value without it, that the policy does not write
  obtain ⟨yes, hyes, hholdsYes⟩ :=
    hholds (policy.patterns.flatMap fun pattern => pattern.map (·.2))
  obtain ⟨no, hno, hfailsNo⟩ :=
    hfails (policy.patterns.flatMap fun pattern => pattern.map (·.2))
  have hlookup : ∀ value : Value, ∀ name,
      queryOf [(key, value)] name = if name = key then some value else none := by
    intro value name
    by_cases hname : name = key
    · subst hname
      simp [queryOf, List.lookup]
    · have hn : (name == key) = false := by simpa using hname
      simp [queryOf, List.lookup, hn, hname]
  -- the policy cannot tell the two apart
  have hsame : policy.Allows (queryOf [(key, yes)]) ↔ policy.Allows (queryOf [(key, no)]) := by
    refine allows_congr_unwritten ?_ ?_
    · intro name
      rw [hlookup, hlookup]
      split <;> rfl
    · intro name value hdiff hor hwrites
      have hmem := mem_values_of_writes hwrites
      rw [hlookup, hlookup] at hdiff hor
      by_cases hname : name = key
      · simp only [hname, ↓reduceIte, Option.some.injEq] at hor
        rcases hor with rfl | rfl
        · exact hyes hmem
        · exact hno hmem
      · simp [hname] at hdiff
  exact hfailsNo ((hexact no).mp (hsame.mp ((hexact yes).mpr hholdsYes)))

/-- A text longer than all the texts of a list of values put together is
not one of them. -/
theorem not_mem_of_longer {values : List Value} {value : Value}
    (hlonger : (values.map textLength).sum < textLength value) :
    value ∉ values := by
  intro hmem
  induction values with
  | nil => cases hmem
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons] at hlonger
    rcases List.mem_cons.mp hmem with rfl | hmem
    · omega
    · exact ih (by omega) hmem

/--
**No prefix.** No policy allows exactly the texts that start with given
text, unless that text is empty. So a wildcard on part of a name, such as
`release/*` for a branch, is not something a policy can ask for. The star
is no help: it takes any value whole.
-/
theorem no_policy_tests_prefix (key : Key) {start : List Char} (hstart : start ≠ []) :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.Allows (queryOf [(key, .text text)]) ↔ start <+: text.toList := by
  intro ⟨policy, hexact⟩
  -- the property that the policy would decide, of every value
  let holds : Value → Prop := fun value =>
    match value with
    | .text text => start <+: text.toList
    | other => policy.Allows (queryOf [(key, other)])
  refine no_policy_tests_property key holds ?_ ?_ ⟨policy, fun value => ?_⟩
  · intro values
    refine ⟨.text (String.ofList
      (start ++ List.replicate ((values.map textLength).sum + 1) 'a')),
      not_mem_of_longer ?_, ?_⟩
    · simp only [textLength, String.toList_ofList, List.length_append, List.length_replicate]
      omega
    · show start <+: (String.ofList _).toList
      simp only [String.toList_ofList]
      exact List.prefix_append _ _
  · intro values
    obtain ⟨head, rest, rfl⟩ := List.exists_cons_of_ne_nil hstart
    refine ⟨.text (String.ofList (List.replicate
      ((values.map textLength).sum + 1)
      (if head = 'a' then 'b' else 'a'))),
      not_mem_of_longer ?_, ?_⟩
    · simp only [textLength, String.toList_ofList, List.length_replicate]
      omega
    · show ¬ (head :: rest) <+: (String.ofList _).toList
      simp only [String.toList_ofList, List.replicate_succ, List.cons_prefix_cons]
      intro ⟨hhead, _⟩
      by_cases ha : head = 'a'
      · rw [ite_eq_left ha] at hhead
        rw [ha] at hhead
        exact absurd hhead (by decide)
      · rw [ite_eq_right ha] at hhead
        exact ha hhead
  · cases value with
    | text text => exact hexact text
    | number number => exact Iff.rfl
    | boolean boolean => exact Iff.rfl

/-- However numbers are written as values, the numbers written in a given
list of values have a bound, as long as two numbers are never written
alike. -/
theorem exists_bound_of_written (write : Nat → Value)
    (hwrite : ∀ first second, write first = write second → first = second)
    (values : List Value) : ∃ bound, ∀ number, write number ∈ values → number < bound := by
  induction values with
  | nil => exact ⟨0, fun _ hmem => nomatch hmem⟩
  | cons head tail ih =>
    obtain ⟨bound, hbound⟩ := ih
    by_cases hhead : ∃ number, write number = head
    · obtain ⟨written, hwritten⟩ := hhead
      refine ⟨bound + written + 1, fun number hmem => ?_⟩
      rcases List.mem_cons.mp hmem with heq | hmem
      · have := hwrite number written (heq.trans hwritten.symm)
        omega
      · have := hbound number hmem
        omega
    · refine ⟨bound, fun number hmem => ?_⟩
      rcases List.mem_cons.mp hmem with heq | hmem
      · exact absurd ⟨number, heq⟩ hhead
      · exact hbound number hmem

/--
**No order.** No policy allows exactly the queries in which the number at
one key is less than the number at another. This holds however the numbers
are written as values, as number values or as strings of any form, as long
as two numbers are never written alike.

So no policy says that a time is past, that an amount is within a limit, or
that one rank is above another, when both are facts. Where one of the two is
fixed and small, the values on one side of it can be written out.
-/
theorem no_policy_orders_two_keys {first second : Key} (hne : first ≠ second)
    (write : Nat → Value) (hwrite : ∀ low high, write low = write high → low = high) :
    ¬ ∃ policy : Policy, ∀ low high : Nat,
        policy.Allows (queryOf [(first, write low), (second, write high)]) ↔ low < high := by
  intro ⟨policy, hexact⟩
  -- two numbers that the policy does not write
  obtain ⟨bound, hbound⟩ := exists_bound_of_written write hwrite
    (policy.patterns.flatMap fun pattern => pattern.map (·.2))
  have hlow : write bound ∉ policy.patterns.flatMap fun pattern => pattern.map (·.2) :=
    fun hmem => Nat.lt_irrefl _ (hbound _ hmem)
  have hhigh : write (bound + 1) ∉ policy.patterns.flatMap fun pattern => pattern.map (·.2) :=
    fun hmem => by have := hbound _ hmem; omega
  have hsecond : (second == first) = false := by simpa using Ne.symm hne
  have hlookup : ∀ one two : Value, ∀ key,
      queryOf [(first, one), (second, two)] key =
        if key = first then some one else if key = second then some two else none := by
    intro one two key
    by_cases hfirst : key = first
    · subst hfirst
      simp [queryOf, List.lookup]
    · by_cases hsec : key = second
      · simp [queryOf, List.lookup, hsec, hsecond, Ne.symm hne]
      · have hf : (key == first) = false := by simpa using hfirst
        have hs : (key == second) = false := by simpa using hsec
        simp [queryOf, List.lookup, hf, hs, hfirst, hsec]
  -- the policy cannot tell the two numbers in one order from the same two in the other
  have hswap : policy.Allows (queryOf [(first, write bound), (second, write (bound + 1))]) ↔
      policy.Allows (queryOf [(first, write (bound + 1)), (second, write bound)]) := by
    refine allows_congr_unwritten ?_ ?_
    · intro key
      rw [hlookup, hlookup]
      split <;> (try split) <;> rfl
    · intro key value hdiff hor hwrites
      have hmem := mem_values_of_writes hwrites
      rw [hlookup, hlookup] at hdiff hor
      by_cases hfirst : key = first
      · rw [ite_eq_left hfirst, ite_eq_left hfirst] at hor
        simp only [Option.some.injEq] at hor
        rcases hor with rfl | rfl
        · exact hlow hmem
        · exact hhigh hmem
      · by_cases hsec : key = second
        · rw [ite_eq_right hfirst, ite_eq_left hsec, ite_eq_right hfirst, ite_eq_left hsec] at hor
          simp only [Option.some.injEq] at hor
          rcases hor with rfl | rfl
          · exact hhigh hmem
          · exact hlow hmem
        · simp [hfirst, hsec] at hdiff
  have hallowed := (hexact bound (bound + 1)).mpr (Nat.lt_succ_self bound)
  have := (hexact (bound + 1) bound).mp (hswap.mp hallowed)
  omega

/--
**No order, of number values.** A value can be a number, and a pattern can
ask for one. It is still tested for equality alone: no policy allows
exactly the queries in which the number at one key is less than the number
at another. This is `no_policy_orders_two_keys` with each number written as
the number value it is.
-/
theorem no_policy_orders_two_numbers {first second : Key} (hne : first ≠ second) :
    ¬ ∃ policy : Policy, ∀ low high : Nat,
        policy.Allows (queryOf [(first, .number low), (second, .number high)]) ↔ low < high :=
  no_policy_orders_two_keys hne (fun number => .number number)
    (fun _ _ heq => Rat.natCast_inj.mp (Value.number.inj heq))

/-- There is always a value outside a given list. -/
theorem exists_not_mem (values : List Value) : ∃ value : Value, value ∉ values :=
  ⟨.text (String.ofList (List.replicate ((values.map textLength).sum + 1) 'a')),
    not_mem_of_longer (by
      simp only [textLength, String.toList_ofList, List.length_replicate]
      omega)⟩

/--
**The star is not a value.** A query that holds the text `*` at a key is
allowed exactly when it would be with any value there that the policy does
not write: a pattern that takes the one takes the other. So `*` written
into a pattern does not ask for that text. It asks only that the key has a
value.
-/
theorem allows_star_value_iff {policy : Policy} {key : Key} {value : Value}
    {first second : Query}
    (hsame : ∀ name, name ≠ key → first name = second name)
    (hfirst : first key = some star) (hsecond : second key = some value)
    (hunwritten : ¬ policy.Writes key value) :
    policy.Allows first ↔ policy.Allows second := by
  refine allows_congr_unwritten ?_ ?_
  · intro name
    by_cases hname : name = key
    · simp [hname, hfirst, hsecond]
    · rw [hsame name hname]
  · intro name written hdiff hor hwrites
    by_cases hname : name = key
    · rw [hname] at hor hwrites
      rcases hor with hget | hget
      · rw [hfirst] at hget
        exact hwrites.1 (Option.some.inj hget).symm
      · rw [hsecond] at hget
        cases Option.some.inj hget
        exact hunwritten hwrites
    · exact hdiff (hsame name hname)

/--
**No pattern asks for the text `*`.** No policy allows exactly the queries
in which a key holds the text `*`. The other limits on values are about
values there is no end of. This one is about a single value: the one value
that cannot be written out.

So a stored value of `*`, such as the name of a file or a rule for every
branch, is read as the star when a pattern is built from it, and the
pattern takes any value. An application keeps `*` out of the values it
writes into patterns: it writes an id, or puts a fixed prefix before every
value, the same way in the query and in the pattern.
-/
theorem no_policy_asks_for_star (key : Key) :
    ¬ ∃ policy : Policy, ∀ value : Value,
        policy.Allows (queryOf [(key, value)]) ↔ value = star := by
  intro ⟨policy, hexact⟩
  -- a value that is not the star, and that the policy does not write
  obtain ⟨fresh, hfresh⟩ := exists_not_mem
    (star :: policy.patterns.flatMap fun pattern => pattern.map (·.2))
  have hlookup : ∀ value : Value, ∀ name,
      queryOf [(key, value)] name = if name = key then some value else none := by
    intro value name
    by_cases hname : name = key
    · subst hname
      simp [queryOf, List.lookup]
    · have hn : (name == key) = false := by simpa using hname
      simp [queryOf, List.lookup, hn, hname]
  -- the policy cannot tell the star, as a value, from it
  have hsame :
      policy.Allows (queryOf [(key, star)]) ↔ policy.Allows (queryOf [(key, fresh)]) := by
    refine allows_star_value_iff (key := key) (value := fresh) ?_ ?_ ?_ ?_
    · intro name hname
      simp [hlookup, hname]
    · simp [hlookup]
    · simp [hlookup]
    · exact fun hwrites => hfresh (List.mem_cons_of_mem _ (mem_values_of_writes hwrites))
  have hstar : fresh = star := (hexact fresh).mp (hsame.mp ((hexact star).mpr rfl))
  exact hfresh (by rw [hstar]; exact List.mem_cons_self)

end Policy

end SenecaAccess
