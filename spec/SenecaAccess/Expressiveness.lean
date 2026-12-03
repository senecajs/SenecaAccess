import SenecaAccess.Policy
import SenecaAccess.Entity

/-!
# What can be expressed, and where it stops

A permission is a list of alternatives, and each alternative asks for some
facts to have exact values. A policy merges permissions and takes
exclusions away. This file shows familiar models as special cases, and
states what a permission cannot say, and what a policy still cannot say.

Expressible in a permission:

* **Access lists.** A grant on particular records is one pattern per record.
* **Roles.** A role is a permission, and an actor holds the union of the
  permissions of their roles.

Expressible in a policy, and not in a permission:

* **Exceptions.** "All of these, apart from those."
* **Allow and deny rules.** A list of rules in which the first rule that
  matches decides.

Not expressible in a permission:

* **Exceptions.** Whatever is permitted stays permitted when facts are added.
* **Absence.** A permission cannot require that a key is missing.

Not expressible in a policy either, when there is no end of possible values:

* **Absence.** A policy rules out the values it lists, and no others.
* **Relating two facts.** A policy cannot require that two keys hold the
  same value, whatever that value is. It can only list the values one by one.
-/

namespace SenecaAccess

namespace Pattern

variable {Value : Type}

/-- The pattern that asks for exactly one property. -/
def single (key : String) (value : Value) : Pattern Value :=
  (∅ : Pattern Value).insert key value

/-- A single-property pattern has the property it asks for. -/
theorem getElem?_single_self {key : String} {value : Value} :
    (single key value)[key]? = some value :=
  Std.ExtTreeMap.getElem?_insert_self

/-- A single-property pattern has no other property. -/
theorem eq_of_getElem?_single {key other : String} {value found : Value}
    (hget : (single key value)[other]? = some found) : other = key ∧ found = value := by
  have hget' : (if compare key other = .eq then some value else (∅ : Pattern Value)[other]?)
      = some found := by
    rw [← Std.ExtTreeMap.getElem?_insert]
    exact hget
  by_cases hsame : compare key other = .eq
  · rw [ite_eq_left hsame] at hget'
    exact ⟨(Std.LawfulEqOrd.compare_eq_iff_eq.mp hsame).symm, (Option.some.inj hget').symm⟩
  · rw [ite_eq_right hsame, Std.ExtTreeMap.getElem?_empty] at hget'
    exact nomatch hget'

/-- A message matches a single-property pattern exactly when it has that property. -/
theorem single_matches_iff {key : String} {value : Value} {message : Message Value} :
    (single key value).Matches message ↔ message[key]? = some value := by
  constructor
  · intro h
    exact h key value getElem?_single_self
  · intro h other found hget
    obtain ⟨rfl, rfl⟩ := eq_of_getElem?_single hget
    exact h

/--
A pattern cannot tell unfamiliar values apart. When no property of a
message is one the pattern asks for, the pattern matches the message
exactly when it matches the empty message, that is, when it asks for
nothing.
-/
theorem matches_iff_matches_empty {pattern : Pattern Value} {message : Message Value}
    (hunknown : ∀ (key : String) (value : Value),
      message[key]? = some value → pattern[key]? ≠ some value) :
    pattern.Matches message ↔ pattern.Matches ∅ :=
  ⟨fun h key value hget => absurd hget (hunknown key value (h key value hget)),
   fun h => h.extend (Message.empty_within message)⟩

end Pattern

namespace Permission

variable {Value : Type}
variable {message : Message Value}

/-! ## Roles -/

/--
The union of the permissions of several roles permits a message exactly
when the permission of one of those roles does.
-/
theorem permits_flatMap {Role : Type} {roles : List Role} {grants : Role → Permission Value} :
    Permits (roles.flatMap grants) message ↔ ∃ role ∈ roles, (grants role).Permits message := by
  constructor
  · intro ⟨pattern, hmem, hmatch⟩
    obtain ⟨role, hrole, hin⟩ := List.mem_flatMap.mp hmem
    exact ⟨role, hrole, pattern, hin, hmatch⟩
  · intro ⟨role, hrole, pattern, hin, hmatch⟩
    exact ⟨pattern, List.mem_flatMap.mpr ⟨role, hrole, hin⟩, hmatch⟩

/-! ## Access lists -/

/--
A grant on listed values of one key: one single-property pattern for each
value. With the key `id`, this is a grant on particular records.
-/
def ofValues (key : String) (values : List Value) : Permission Value :=
  values.map (Pattern.single key)

/--
**Access lists are a special case.** A grant on listed values permits a
message exactly when the message has one of those values for the key.
-/
theorem permits_ofValues_iff {key : String} {values : List Value} :
    (ofValues key values).Permits message ↔ ∃ value ∈ values, message[key]? = some value := by
  constructor
  · intro ⟨pattern, hmem, hmatch⟩
    obtain ⟨value, hvalue, rfl⟩ := List.mem_map.mp hmem
    exact ⟨value, hvalue, Pattern.single_matches_iff.mp hmatch⟩
  · intro ⟨value, hvalue, hget⟩
    exact ⟨Pattern.single key value, List.mem_map.mpr ⟨value, hvalue, rfl⟩,
      Pattern.single_matches_iff.mpr hget⟩

/-! ## Limits of a permission -/

/--
**No exceptions.** If some facts are permitted, adding facts cannot make
them refused. So a permission cannot say "all of these, except the ones
that are also that". A policy can: see `Policy.exception_exists`.
-/
theorem no_exception (permission : Permission Value) {facts more : Message Value}
    (hmore : facts.Within more) : ¬ (permission.Permits facts ∧ ¬ permission.Permits more) :=
  fun ⟨hpermits, hrefused⟩ => hrefused (hpermits.extend hmore)

/--
**Absence cannot be required.** No permission permits exactly the facts in
which a given key is missing. For policies, see
`Policy.no_policy_requires_absence`.
-/
theorem no_permission_requires_absence (key : String) (value : Value) :
    ¬ ∃ permission : Permission Value,
        ∀ facts : Message Value, permission.Permits facts ↔ facts[key]? = none := by
  intro ⟨permission, hexact⟩
  have hempty : permission.Permits (∅ : Message Value) :=
    (hexact ∅).mpr Std.ExtTreeMap.getElem?_empty
  have hsingle : permission.Permits (Pattern.single key value) :=
    hempty.extend (Message.empty_within _)
  have hnone := (hexact (Pattern.single key value)).mp hsingle
  have hsome : (Pattern.single key value)[key]? = some value :=
    Std.ExtTreeMap.getElem?_insert_self
  rw [hsome] at hnone
  exact nomatch hnone

end Permission

namespace Policy

variable {Value : Type}
variable {base : Policy Value} {message : Message Value}

/-! ## Roles -/

/--
The policy of an actor who holds several roles: the merge of the policies
of those roles. Which roles the actor holds is worked out beforehand.
-/
def ofRoles {Role : Type} (roles : List Role) (policyOf : Role → Policy Value) : Policy Value :=
  merge (roles.map policyOf)

/--
**Role-based access control is a special case.** An actor who holds several
roles may call a message exactly when one of those roles allows it. An
exclusion inside one role takes nothing away from the other roles.
-/
theorem ofRoles_allows_iff {Role : Type} {roles : List Role} {policyOf : Role → Policy Value} :
    (ofRoles roles policyOf).Allows message ↔
      ∃ role ∈ roles, (policyOf role).Allows message := by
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
    {grants : Role → Permission Value} :
    (ofRoles roles fun role => grant (grants role)).Allows message ↔
      Permission.Permits (roles.flatMap grants) message :=
  ofRoles_allows_iff.trans Permission.permits_flatMap.symm

/-! ## Exceptions -/

/--
**Exceptions are a special case.** Excluding listed values of one key
allows what the base allows, apart from the messages that have one of those
values for the key. With the key `id`, this is everything the base allows
except particular records.
-/
theorem allows_excluding_ofValues_iff {key : String} {values : List Value} :
    (base.excluding (Permission.ofValues key values)).Allows message ↔
      base.Allows message ∧ ∀ value ∈ values, message[key]? ≠ some value := by
  show base.Allows message ∧ ¬ (Permission.ofValues key values).Permits message ↔ _
  rw [Permission.permits_ofValues_iff]
  constructor
  · intro ⟨hbase, hnone⟩
    exact ⟨hbase, fun value hvalue hget => hnone ⟨value, hvalue, hget⟩⟩
  · intro ⟨hbase, hnone⟩
    exact ⟨hbase, fun ⟨value, hvalue, hget⟩ => hnone value hvalue hget⟩

/--
**A policy can make an exception.** There is a policy that allows some
facts and refuses them once a fact is added. No permission can do this
(`Permission.no_exception`).

Read the other way, this is a hazard: leaving a property out of a message
can escape an exclusion. A policy with exclusions has to be asked about
every fact its exclusions test.
-/
theorem exception_exists (key : String) (value : Value) :
    ∃ (policy : Policy Value) (facts more : Message Value),
      facts.Within more ∧ policy.Allows facts ∧ ¬ policy.Allows more := by
  refine ⟨(grant [∅]).excluding [Pattern.single key value], ∅, Pattern.single key value,
    Message.empty_within _, ⟨?_, ?_⟩, ?_⟩
  · exact Permission.permits_of_empty_mem (List.mem_singleton.mpr rfl)
  · intro hexcluded
    have hget := Pattern.single_matches_iff.mp (Permission.permits_singleton.mp hexcluded)
    rw [Std.ExtTreeMap.getElem?_empty] at hget
    exact nomatch hget
  · exact not_allows_excluding_of_permits
      (Permission.permits_singleton.mpr (Message.Within.refl _))

/-! ## Allow and deny rules -/

/-- What a rule does with the messages it matches. -/
inductive Effect where
  /-- Allow the message. -/
  | allow
  /-- Refuse the message. -/
  | deny

/-- A rule: a pattern, and what to do with the messages that match it. -/
structure Rule (Value : Type) where
  /-- The messages the rule is about. -/
  pattern : Pattern Value
  /-- Whether those messages are allowed or refused. -/
  effect : Effect

/--
The policy of an ordered list of rules, in which the first rule that
matches decides. An allowing rule is merged in front of the rest. A denying
rule is excluded from the rest.
-/
def ofRules : List (Rule Value) → Policy Value
  | [] => grant []
  | ⟨pattern, .allow⟩ :: rest => (grant [pattern]).union (ofRules rest)
  | ⟨pattern, .deny⟩ :: rest => (ofRules rest).excluding [pattern]

/--
**First-match rule lists are a special case.** The policy of a rule list
allows a message exactly when the first rule that matches it is an allowing
rule. A message that no rule matches is refused.
-/
theorem ofRules_allows_iff [DecidableEq Value] {rules : List (Rule Value)} :
    (ofRules rules).Allows message ↔
      ∃ rule, rules.find? (fun rule => decide (rule.pattern.Matches message)) = some rule ∧
        rule.effect = .allow := by
  induction rules with
  | nil =>
    exact ⟨fun h => absurd h Permission.not_permits_nil, fun ⟨_, hfind, _⟩ => nomatch hfind⟩
  | cons head rest ih =>
    obtain ⟨pattern, effect⟩ := head
    by_cases hmatch : pattern.Matches message
    · -- the first rule matches, and decides
      have hfind : List.find? (fun rule : Rule Value => decide (rule.pattern.Matches message))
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
      have hfind : List.find? (fun rule : Rule Value => decide (rule.pattern.Matches message))
          (⟨pattern, effect⟩ :: rest) =
            List.find? (fun rule : Rule Value => decide (rule.pattern.Matches message)) rest := by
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
**A policy cannot tell unfamiliar values apart.** A message whose
properties are all ones that no pattern of the policy asks for gets the
same answer as the empty message.
-/
theorem allows_iff_allows_empty {policy : Policy Value}
    (hunknown : ∀ pattern ∈ policy.patterns, ∀ (key : String) (value : Value),
      message[key]? = some value → pattern[key]? ≠ some value) :
    policy.Allows message ↔ policy.Allows ∅ :=
  allows_congr fun pattern hmem => Pattern.matches_iff_matches_empty (hunknown pattern hmem)

/--
**Absence cannot be required**, when there is no end of possible values. No
policy allows exactly the facts in which a given key is missing. An
exclusion rules out the values it lists
(`Policy.allows_excluding_ofValues_iff`), and a value it does not list gets
through.
-/
theorem no_policy_requires_absence (key : String)
    (hfresh : ∀ values : List Value, ∃ value, value ∉ values) :
    ¬ ∃ policy : Policy Value,
        ∀ facts : Message Value, policy.Allows facts ↔ facts[key]? = none := by
  intro ⟨policy, hexact⟩
  -- a value that no pattern asks `key` to have
  obtain ⟨fresh, hfreshNot⟩ := hfresh (policy.patterns.filterMap fun pattern => pattern[key]?)
  -- the empty facts are allowed, because `key` is missing
  have hempty : policy.Allows (∅ : Message Value) :=
    (hexact ∅).mpr Std.ExtTreeMap.getElem?_empty
  -- the policy cannot tell them from the facts that give `key` that value
  have hsingle : policy.Allows (Pattern.single key fresh) := by
    refine (allows_iff_allows_empty ?_).mpr hempty
    intro pattern hmem other value hget hpattern
    obtain ⟨hother, hvalue⟩ := Pattern.eq_of_getElem?_single hget
    rw [hother, hvalue] at hpattern
    exact hfreshNot (List.mem_filterMap.mpr ⟨pattern, hmem, hpattern⟩)
  -- but those must be refused, because `key` is there
  have hnone := (hexact (Pattern.single key fresh)).mp hsingle
  rw [Pattern.getElem?_single_self] at hnone
  exact nomatch hnone

/--
**Two facts cannot be related**, when there is no end of possible values.
No policy allows exactly the facts in which two different keys hold the
same value. A pattern can ask for `owner` to be `alice` and `actor` to be
`alice`, but nothing can ask for `owner` to equal `actor` whoever that is:
it takes one pattern for each value. Exclusions do not change this.

A permission is the policy `grant permission`, so the same holds for every
permission.
-/
theorem no_policy_relates_two_keys {first second : String} (hne : first ≠ second)
    (hfresh : ∀ values : List Value, ∃ value, value ∉ values) :
    ¬ ∃ policy : Policy Value, ∀ facts : Message Value,
        policy.Allows facts ↔
          ∃ value, facts[first]? = some value ∧ facts[second]? = some value := by
  intro ⟨policy, hexact⟩
  -- a value that no pattern asks either key to have
  obtain ⟨fresh, hfreshNot⟩ := hfresh
    ((policy.patterns.filterMap fun pattern => pattern[first]?) ++
      policy.patterns.filterMap fun pattern => pattern[second]?)
  have hfirstNe : ¬ compare second first = .eq :=
    fun h => hne (Std.LawfulEqOrd.compare_eq_iff_eq.mp h).symm
  -- facts in which both keys hold that value must be allowed
  let both : Message Value := ((∅ : Message Value).insert first fresh).insert second fresh
  have hbothFirst : both[first]? = some fresh := by
    show (((∅ : Message Value).insert first fresh).insert second fresh)[first]? = some fresh
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right hfirstNe]
    exact Std.ExtTreeMap.getElem?_insert_self
  have hbothSecond : both[second]? = some fresh := Std.ExtTreeMap.getElem?_insert_self
  have hboth : policy.Allows both := (hexact both).mpr ⟨fresh, hbothFirst, hbothSecond⟩
  -- the policy cannot tell them from the empty facts
  have hempty : policy.Allows (∅ : Message Value) := by
    refine (allows_iff_allows_empty ?_).mp hboth
    intro pattern hmem key value hget hpattern
    have hget' : (if compare second key = .eq then some fresh
        else if compare first key = .eq then some fresh
        else (∅ : Message Value)[key]?) = some value := by
      rw [← Std.ExtTreeMap.getElem?_insert, ← Std.ExtTreeMap.getElem?_insert]
      exact hget
    by_cases hsecond : compare second key = .eq
    · rw [ite_eq_left hsecond] at hget'
      rw [← Std.LawfulEqOrd.compare_eq_iff_eq.mp hsecond, ← Option.some.inj hget'] at hpattern
      exact hfreshNot
        (List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨pattern, hmem, hpattern⟩)))
    · rw [ite_eq_right hsecond] at hget'
      by_cases hfirst : compare first key = .eq
      · rw [ite_eq_left hfirst] at hget'
        rw [← Std.LawfulEqOrd.compare_eq_iff_eq.mp hfirst, ← Option.some.inj hget'] at hpattern
        exact hfreshNot
          (List.mem_append.mpr (.inl (List.mem_filterMap.mpr ⟨pattern, hmem, hpattern⟩)))
      · rw [ite_eq_right hfirst, Std.ExtTreeMap.getElem?_empty] at hget'
        exact nomatch hget'
  -- but the empty facts must be refused, because `first` is missing
  obtain ⟨value, hget, _⟩ := (hexact ∅).mp hempty
  rw [Std.ExtTreeMap.getElem?_empty] at hget
  exact nomatch hget

end Policy

end SenecaAccess
