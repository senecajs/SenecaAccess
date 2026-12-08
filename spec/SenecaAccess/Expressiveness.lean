import SenecaAccess.Policy
import SenecaAccess.Entity

/-!
# What can be expressed, and where it stops

A permission is a list of alternatives, and each alternative is a patrun
pattern: it asks for some keys to have exact values, or with the star, to
have a value at all. A policy merges permissions and takes exclusions away.
This file shows familiar models as special cases, and states what a
permission cannot say, and what a policy still cannot say.

Expressible in a permission:

* **Access lists.** A grant on particular records is one pattern per record.
* **Roles.** A role is a permission, and an actor holds the union of the
  permissions of their roles.
* **Presence.** A grant can ask that a key has a value, whatever it is.

Expressible in a policy, and not in a permission:

* **Exceptions.** "All of these, apart from those."
* **Absence.** An exclusion with the star refuses every query in which the
  key has a value, so a policy can require that a key has none.
* **Allow and deny rules.** A list of rules in which the first rule that
  matches decides.

Not expressible in a permission:

* **Exceptions.** Whatever is permitted stays permitted when values are
  given to more keys.
* **Absence.** A permission cannot require that a key has no value.

Not expressible in a policy either, as there is no end of values:

* **Relating two facts.** A policy cannot require that two keys hold the
  same value, whatever that value is. It can only list the values one by one.
* **The star's own text.** A policy cannot ask for a key to hold the text
  `*`: a pattern value `*` is the star, which takes any value.

Both limits come from one fact: a policy cannot tell apart two values that
none of its patterns writes (`Policy.allows_congr_unwritten`).
-/

namespace SenecaAccess

open Patrun

/-- The length of the string that a text value holds, and `0` for a number or a
boolean. -/
def textLength : Value → Nat
  | .text text => text.toList.length
  | _ => 0

/--
There is no end of values: for every finite list of values there are two
different values that are not in it. These are texts of the letter `a`,
longer than every text of the list.
-/
theorem exists_two_not_mem (values : List Value) :
    ∃ first second : Value, first ≠ second ∧ first ∉ values ∧ second ∉ values := by
  let bound := (values.map textLength).sum
  have hle : ∀ value ∈ values, textLength value ≤ bound := by
    intro value hmem
    show textLength value ≤ (values.map textLength).sum
    induction values with
    | nil => cases hmem
    | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem
      · omega
      · have := ih hmem
        omega
  refine ⟨.text (String.ofList (List.replicate (bound + 1) 'a')),
    .text (String.ofList (List.replicate (bound + 2) 'a')), ?_, ?_, ?_⟩
  · intro heq
    have hlength := congrArg textLength heq
    simp only [textLength, String.toList_ofList, List.length_replicate] at hlength
    omega
  · intro hmem
    have := hle _ hmem
    simp only [textLength, String.toList_ofList, List.length_replicate] at this
    omega
  · intro hmem
    have := hle _ hmem
    simp only [textLength, String.toList_ofList, List.length_replicate] at this
    omega

namespace Permission

variable {query : Query}

/-! ## Roles -/

/--
The union of the permissions of several roles permits a query exactly when
the permission of one of those roles does.
-/
theorem permits_flatMap {Role : Type} {roles : List Role} {grants : Role → Permission} :
    Permits (roles.flatMap grants) query ↔ ∃ role ∈ roles, (grants role).Permits query := by
  constructor
  · intro ⟨pattern, hmem, hmatch⟩
    obtain ⟨role, hrole, hin⟩ := List.mem_flatMap.mp hmem
    exact ⟨role, hrole, pattern, hin, hmatch⟩
  · intro ⟨role, hrole, pattern, hin, hmatch⟩
    exact ⟨pattern, List.mem_flatMap.mpr ⟨role, hrole, hin⟩, hmatch⟩

/-! ## Access lists -/

/--
A grant on listed values of one key: the pattern of one pair for each
value. With the key `id`, this is a grant on particular records.
-/
def ofValues (key : Key) (values : List Value) : Permission :=
  values.map fun value => [(key, value)]

/--
A grant on listed values permits a query exactly when the query has a value
for the key, and that value is listed or the star is.
-/
theorem permits_ofValues_iff {key : Key} {values : List Value} :
    (ofValues key values).Permits query ↔
      ∃ found, query key = some found ∧ (star ∈ values ∨ found ∈ values) := by
  constructor
  · intro ⟨pattern, hmem, hmatch⟩
    obtain ⟨value, hvalue, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨found, hfound, hor⟩ := matches_pair_iff.mp hmatch
    rcases hor with hstar | hsame
    · exact ⟨found, hfound, .inl (hstar ▸ hvalue)⟩
    · exact ⟨found, hfound, .inr (hsame ▸ hvalue)⟩
  · intro ⟨found, hfound, hor⟩
    rcases hor with hstar | hlisted
    · exact ⟨[(key, star)], List.mem_map.mpr ⟨star, hstar, rfl⟩,
        matches_star_iff.mpr ⟨found, hfound⟩⟩
    · exact ⟨[(key, found)], List.mem_map.mpr ⟨found, hlisted, rfl⟩,
        matches_pair_iff.mpr ⟨found, hfound, .inr rfl⟩⟩

/--
**Access lists are a special case.** A grant on listed values, none of them
the star, permits a query exactly when the query has one of those values
for the key.
-/
theorem permits_ofValues_iff_of_star_not_mem {key : Key} {values : List Value}
    (hstar : star ∉ values) :
    (ofValues key values).Permits query ↔ ∃ value ∈ values, query key = some value := by
  rw [permits_ofValues_iff]
  constructor
  · intro ⟨found, hfound, hor⟩
    rcases hor with hlisted | hlisted
    · exact absurd hlisted hstar
    · exact ⟨found, hlisted, hfound⟩
  · intro ⟨value, hvalue, hget⟩
    exact ⟨value, hget, .inr hvalue⟩

/-! ## Presence -/

/--
**A grant can ask for presence.** The grant of the pattern `key: *`
permits a query exactly when the query has a value for the key, whatever
that value is.
-/
theorem permits_star_iff {key : Key} :
    Permits [[(key, star)]] query ↔ ∃ value, query key = some value :=
  permits_singleton.trans matches_star_iff

/-! ## Limits of a permission -/

/--
**No exceptions.** If a query is permitted, giving values to more keys
cannot make it refused. So a permission cannot say "all of these, except
the ones that are also that". A policy can: see `Policy.exception_exists`.
-/
theorem no_exception (permission : Permission) {query more : Query}
    (hmore : Within query more) : ¬ (permission.Permits query ∧ ¬ permission.Permits more) :=
  fun ⟨hpermits, hrefused⟩ => hrefused (hpermits.extend hmore)

/--
**A permission cannot require absence.** No permission permits exactly the
queries in which a given key has no value. A policy can: see
`Policy.absence_exists`.
-/
theorem no_permission_requires_absence (key : Key) :
    ¬ ∃ permission : Permission,
        ∀ query : Query, permission.Permits query ↔ query key = none := by
  intro ⟨permission, hexact⟩
  have hnil : permission.Permits (queryOf []) := (hexact _).mpr rfl
  have hone : permission.Permits (queryOf [(key, "")]) := hnil.extend (queryOf_nil_within _)
  have hnone := (hexact _).mp hone
  simp [queryOf, List.lookup] at hnone

end Permission

namespace Policy

variable {base : Policy} {query : Query}

/-! ## Roles -/

/--
The policy of an actor who holds several roles: the merge of the policies
of those roles. Which roles the actor holds is worked out beforehand.
-/
def ofRoles {Role : Type} (roles : List Role) (policyOf : Role → Policy) : Policy :=
  merge (roles.map policyOf)

/--
**Role-based access control is a special case.** An actor who holds several
roles may call a message exactly when one of those roles allows its query.
An exclusion inside one role takes nothing away from the other roles.
-/
theorem ofRoles_allows_iff {Role : Type} {roles : List Role} {policyOf : Role → Policy} :
    (ofRoles roles policyOf).Allows query ↔
      ∃ role ∈ roles, (policyOf role).Allows query := by
  constructor
  · intro h
    obtain ⟨found, hmem, hallows⟩ := allows_merge.mp h
    obtain ⟨role, hrole, rfl⟩ := List.mem_map.mp hmem
    exact ⟨role, hrole, hallows⟩
  · intro ⟨role, hrole, hallows⟩
    exact allows_merge.mpr ⟨policyOf role, List.mem_map.mpr ⟨role, hrole, rfl⟩, hallows⟩

/--
When every role only grants, the roles together are one permission: the
union of the permissions of the roles.
-/
theorem ofRoles_grant_allows_iff {Role : Type} {roles : List Role}
    {grants : Role → Permission} :
    (ofRoles roles fun role => grant (grants role)).Allows query ↔
      Permission.Permits (roles.flatMap grants) query :=
  ofRoles_allows_iff.trans Permission.permits_flatMap.symm

/-! ## Exceptions -/

/--
**Exceptions are a special case.** Excluding listed values of one key, none
of them the star, allows what the base allows, apart from the queries that
have one of those values for the key. With the key `id`, this is everything
the base allows except particular records.
-/
theorem allows_excluding_ofValues_iff {key : Key} {values : List Value}
    (hstar : star ∉ values) :
    (base.excluding (Permission.ofValues key values)).Allows query ↔
      base.Allows query ∧ ∀ value ∈ values, query key ≠ some value := by
  show base.Allows query ∧ ¬ (Permission.ofValues key values).Permits query ↔ _
  rw [Permission.permits_ofValues_iff_of_star_not_mem hstar]
  constructor
  · intro ⟨hbase, hnone⟩
    exact ⟨hbase, fun value hvalue hget => hnone ⟨value, hvalue, hget⟩⟩
  · intro ⟨hbase, hnone⟩
    exact ⟨hbase, fun ⟨value, hvalue, hget⟩ => hnone value hvalue hget⟩

/--
**A policy can make an exception.** There is a policy that allows a query
and refuses it once a value is given to one more key. No permission can do
this (`Permission.no_exception`).

Read the other way, this is a hazard: leaving a property out of a message
can escape an exclusion. A policy with exclusions has to be asked about
every fact its exclusions test.
-/
theorem exception_exists (key : Key) (value : Value) :
    ∃ (policy : Policy) (query more : Query),
      Within query more ∧ policy.Allows query ∧ ¬ policy.Allows more := by
  refine ⟨(grant [[]]).excluding [[(key, value)]], queryOf [], queryOf [(key, value)],
    queryOf_nil_within _, ⟨?_, ?_⟩, ?_⟩
  · exact Permission.permits_of_empty_mem (List.mem_singleton.mpr rfl)
  · intro hexcluded
    obtain ⟨_, hget, _⟩ := matches_pair_iff.mp (Permission.permits_singleton.mp hexcluded)
    cases hget
  · refine not_allows_excluding_of_permits (Permission.permits_singleton.mpr ?_)
    exact matches_pair_iff.mpr ⟨value, by simp [queryOf, List.lookup], .inr rfl⟩

/-! ## Absence -/

/--
**An exclusion with the star requires absence.** Excluding the pattern
`key: *` allows what the base allows in which the key has no value.
-/
theorem allows_excluding_star_iff {key : Key} :
    (base.excluding [[(key, star)]]).Allows query ↔ base.Allows query ∧ query key = none := by
  show base.Allows query ∧ ¬ Permission.Permits [[(key, star)]] query ↔ _
  rw [Permission.permits_star_iff]
  cases query key with
  | none => simp
  | some value => simp

/--
**A policy can require absence.** There is a policy that allows exactly the
queries in which a given key has no value: a grant of the empty pattern,
excluding `key: *`. No permission can do this
(`Permission.no_permission_requires_absence`).
-/
theorem absence_exists (key : Key) :
    ∃ policy : Policy, ∀ query : Query, policy.Allows query ↔ query key = none := by
  refine ⟨(grant [[]]).excluding [[(key, star)]], fun query => ?_⟩
  rw [allows_excluding_star_iff]
  exact ⟨fun h => h.2,
    fun h => ⟨Permission.permits_of_empty_mem (List.mem_singleton.mpr rfl), h⟩⟩

/-! ## Allow and deny rules -/

/-- What a rule does with the queries it matches. -/
inductive Effect where
  /-- Allow the query. -/
  | allow
  /-- Refuse the query. -/
  | deny

/-- A rule: a pattern, and what to do with the queries that match it. -/
structure Rule where
  /-- The queries the rule is about: those that match this pattern. -/
  pattern : Pattern
  /-- Whether those queries are allowed or refused. -/
  effect : Effect

/--
The policy of an ordered list of rules, in which the first rule that
matches decides. An allowing rule is merged in front of the rest. A denying
rule is excluded from the rest.
-/
def ofRules : List Rule → Policy
  | [] => grant []
  | ⟨pattern, .allow⟩ :: rest => (grant [pattern]).union (ofRules rest)
  | ⟨pattern, .deny⟩ :: rest => (ofRules rest).excluding [pattern]

/--
**First-match rule lists are a special case.** The policy of a rule list
allows a query exactly when the first rule that matches it is an allowing
rule. A query that no rule matches is refused.
-/
theorem ofRules_allows_iff {rules : List Rule} :
    (ofRules rules).Allows query ↔
      ∃ rule, rules.find? (fun rule => decide (Matches rule.pattern query)) = some rule ∧
        rule.effect = .allow := by
  induction rules with
  | nil =>
    exact ⟨fun h => absurd h Permission.not_permits_nil, fun ⟨_, hfind, _⟩ => nomatch hfind⟩
  | cons head rest ih =>
    obtain ⟨pattern, effect⟩ := head
    by_cases hmatch : Matches pattern query
    · -- the first rule matches, and decides
      have hfind : List.find? (fun rule : Rule => decide (Matches rule.pattern query))
          (⟨pattern, effect⟩ :: rest) = some ⟨pattern, effect⟩ := by
        simp only [List.find?_cons, hmatch, decide_true]
      rw [hfind]
      cases effect with
      | allow =>
        exact ⟨fun _ => ⟨_, rfl, rfl⟩,
          fun _ => .inl (Permission.permits_singleton.mpr hmatch)⟩
      | deny =>
        exact ⟨fun h => absurd (Permission.permits_singleton.mpr hmatch) h.2,
          fun ⟨rule, hfind, heffect⟩ => by cases hfind; cases heffect⟩
    · -- the first rule does not match, and the rest decide
      have hfind : List.find? (fun rule : Rule => decide (Matches rule.pattern query))
          (⟨pattern, effect⟩ :: rest) =
            List.find? (fun rule : Rule => decide (Matches rule.pattern query)) rest := by
        simp only [List.find?_cons, hmatch, decide_false]
      rw [hfind, ← ih]
      cases effect with
      | allow =>
        exact ⟨fun h => h.elim
            (fun hfirst => absurd (Permission.permits_singleton.mp hfirst) hmatch) id,
          .inr⟩
      | deny =>
        exact ⟨fun h => h.1,
          fun h => ⟨h, fun hfirst => hmatch (Permission.permits_singleton.mp hfirst)⟩⟩

/-! ## Limits that a policy keeps -/

/--
A policy writes a value at a key when one of its patterns, granted or
excluded, has the pair of that key and value, and the value is not the
star. The star is written in a pattern as the text `*`, but it is not a
value the pattern asks for: it takes any value.
-/
def Writes (policy : Policy) (key : Key) (value : Value) : Prop :=
  value ≠ star ∧ ∃ pattern ∈ policy.patterns, (key, value) ∈ pattern

/--
**A pattern cannot tell apart two values it does not write.** Say two
queries give values to the same keys, and wherever they differ at a key of
a pair of the pattern whose value is not the star, neither query has the
pair's value there. Then the pattern matches both or neither.
-/
theorem matches_congr_unwritten {pattern : Pattern} {first second : Query}
    (hkeys : ∀ key, (first key).isSome = (second key).isSome)
    (hunwritten : ∀ pair ∈ pattern, pair.2 ≠ star → first pair.1 ≠ second pair.1 →
      first pair.1 ≠ some pair.2 ∧ second pair.1 ≠ some pair.2) :
    Matches pattern first ↔ Matches pattern second := by
  have carry : ∀ {source target : Query},
      (∀ key, (source key).isSome = (target key).isSome) →
      (∀ pair ∈ pattern, pair.2 ≠ star → source pair.1 ≠ target pair.1 →
        source pair.1 ≠ some pair.2) →
      Matches pattern source → Matches pattern target := by
    intro source target hsame hsource hmatch pair hpair
    obtain ⟨value, hvalue, hor⟩ := hmatch pair hpair
    cases htarget : target pair.1 with
    | none =>
      have hsome := hsame pair.1
      rw [hvalue, htarget] at hsome
      cases hsome
    | some found =>
      refine ⟨found, rfl, ?_⟩
      by_cases hstar : pair.2 = star
      · exact .inl hstar
      · refine .inr ?_
        rcases hor with hor | hequal
        · exact absurd hor hstar
        · by_cases hsameValue : source pair.1 = target pair.1
          · rw [hvalue, htarget] at hsameValue
            rw [hequal]
            exact Option.some.inj hsameValue
          · exact absurd (by rw [hequal]; exact hvalue) (hsource pair hpair hstar hsameValue)
  exact ⟨carry hkeys fun pair hpair hstar hne => (hunwritten pair hpair hstar hne).1,
    carry (fun key => (hkeys key).symm)
      fun pair hpair hstar hne => (hunwritten pair hpair hstar fun h => hne h.symm).2⟩

/--
**A policy cannot tell apart two values that none of its patterns writes.**
Say two queries give values to the same keys, and wherever their values
differ, the policy writes neither value at that key. Then the policy allows
both or neither.
-/
theorem allows_congr_unwritten {policy : Policy} {first second : Query}
    (hkeys : ∀ key, (first key).isSome = (second key).isSome)
    (hunwritten : ∀ key value, first key ≠ second key →
      (first key = some value ∨ second key = some value) → ¬ policy.Writes key value) :
    policy.Allows first ↔ policy.Allows second :=
  allows_congr fun pattern hmem => matches_congr_unwritten hkeys fun pair hpair hstar hne =>
    ⟨fun hget => hunwritten pair.1 pair.2 hne (.inl hget) ⟨hstar, pattern, hmem, hpair⟩,
     fun hget => hunwritten pair.1 pair.2 hne (.inr hget) ⟨hstar, pattern, hmem, hpair⟩⟩

/-- Every value a policy writes is among the values of its patterns' pairs. -/
theorem mem_values_of_writes {policy : Policy} {key : Key} {value : Value}
    (hwrites : policy.Writes key value) :
    value ∈ policy.patterns.flatMap fun pattern => pattern.map (·.2) := by
  obtain ⟨_, pattern, hmem, hpair⟩ := hwrites
  exact List.mem_flatMap.mpr ⟨pattern, hmem, List.mem_map.mpr ⟨(key, value), hpair, rfl⟩⟩

/--
**Two facts cannot be related.** No policy allows exactly the queries in
which two different keys hold the same value. A pattern can ask for
`owner` to be `alice` and `actor` to be `alice`, but nothing can ask for
`owner` to equal `actor` whoever that is: it takes one pattern for each
value, and there is no end of values. Exclusions and the star do not change
this.

A permission is the policy `grant permission`, so the same holds for every
permission.
-/
theorem no_policy_relates_two_keys {first second : Key} (hne : first ≠ second) :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query first = some value ∧ query second = some value := by
  intro ⟨policy, hexact⟩
  -- two values that the policy does not write
  obtain ⟨one, two, hdiffer, hone, htwo⟩ :=
    exists_two_not_mem (policy.patterns.flatMap fun pattern => pattern.map (·.2))
  have hsecond : (second == first) = false := by simpa using Ne.symm hne
  have hlookup : ∀ value : Value, ∀ key,
      queryOf [(first, one), (second, value)] key =
        if key = first then some one else if key = second then some value else none := by
    intro value key
    by_cases hfirst : key = first
    · subst hfirst
      simp [queryOf, List.lookup]
    · by_cases hsec : key = second
      · simp [queryOf, List.lookup, hsec, hsecond, Ne.symm hne]
      · have hf : (key == first) = false := by simpa using hfirst
        have hs : (key == second) = false := by simpa using hsec
        simp [queryOf, List.lookup, hf, hs, hfirst, hsec]
  -- the query in which both keys hold `one` is allowed
  have hsame : policy.Allows (queryOf [(first, one), (second, one)]) :=
    (hexact _).mpr ⟨one, by rw [hlookup]; simp, by rw [hlookup]; simp [Ne.symm hne]⟩
  -- the policy cannot tell it from the query in which `second` holds `two`
  have hapart : policy.Allows (queryOf [(first, one), (second, two)]) := by
    refine (allows_congr_unwritten ?_ ?_).mp hsame
    · intro key
      rw [hlookup, hlookup]
      split <;> (try split) <;> rfl
    · intro key value hdiff hor hwrites
      have hmem := mem_values_of_writes hwrites
      rw [hlookup, hlookup] at hdiff hor
      by_cases hfirst : key = first
      · simp [hfirst] at hdiff
      · by_cases hsec : key = second
        · rw [ite_eq_right hfirst, ite_eq_left hsec, ite_eq_right hfirst, ite_eq_left hsec] at hor
          simp only [Option.some.injEq] at hor
          rcases hor with rfl | rfl
          · exact hone hmem
          · exact htwo hmem
        · simp [hfirst, hsec] at hdiff
  -- but there the two keys hold different values
  obtain ⟨value, hgetFirst, hgetSecond⟩ := (hexact _).mp hapart
  rw [hlookup] at hgetFirst hgetSecond
  simp only [↓reduceIte, Option.some.injEq, Ne.symm hne] at hgetFirst hgetSecond
  exact hdiffer (hgetFirst.trans hgetSecond.symm)

/--
**The star's own text cannot be asked for.** For every key, no policy allows
exactly the queries in which the key holds the text `*`. A pattern value
`*` is the star, which takes any value, so no policy writes the text `*`,
and the policy cannot tell it from another value it does not write.
-/
theorem no_policy_asks_for_star_text (key : Key) :
    ¬ ∃ policy : Policy, ∀ query : Query, policy.Allows query ↔ query key = some star := by
  intro ⟨policy, hexact⟩
  -- a value that is not `*` and that the policy does not write
  obtain ⟨other, _, _, hother, _⟩ :=
    exists_two_not_mem (star :: policy.patterns.flatMap fun pattern => pattern.map (·.2))
  have hotherStar : other ≠ star := fun h => hother (by rw [h]; exact List.mem_cons_self)
  have hotherFree : other ∉ policy.patterns.flatMap fun pattern => pattern.map (·.2) :=
    fun h => hother (List.mem_cons_of_mem _ h)
  have hlookup : ∀ value : Value, ∀ name,
      queryOf [(key, value)] name = if name = key then some value else none := by
    intro value name
    by_cases hname : name = key
    · subst hname
      simp [queryOf, List.lookup]
    · have hn : (name == key) = false := by simpa using hname
      simp [queryOf, List.lookup, hn, hname]
  -- the query in which the key holds `*` is allowed
  have htext : policy.Allows (queryOf [(key, star)]) := (hexact _).mpr (by rw [hlookup]; simp)
  -- the policy cannot tell it from the query in which the key holds the other value
  have hplain : policy.Allows (queryOf [(key, other)]) := by
    refine (allows_congr_unwritten ?_ ?_).mp htext
    · intro name
      rw [hlookup, hlookup]
      split <;> rfl
    · intro name value hdiff hor hwrites
      rw [hlookup, hlookup] at hdiff hor
      by_cases hname : name = key
      · simp only [hname, ↓reduceIte, Option.some.injEq] at hor
        rcases hor with rfl | rfl
        · exact hwrites.1 rfl
        · exact hotherFree (mem_values_of_writes hwrites)
      · simp [hname] at hdiff
  -- but there the key does not hold `*`
  have hget := (hexact _).mp hplain
  rw [hlookup] at hget
  simp only [↓reduceIte, Option.some.injEq] at hget
  exact hotherStar hget

end Policy

end SenecaAccess
