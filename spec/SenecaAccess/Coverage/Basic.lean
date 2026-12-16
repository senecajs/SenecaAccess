import SenecaAccess.Both
import SenecaAccess.Expressiveness

/-!
# Coverage: what the analyses share

The modules under `SenecaAccess.Coverage` try the access rule on permission
models from outside (`docs/coverage/README.md` has the method).

This module holds shared `Policy` results used across coverage analyses,
without adding anything to the rule:

* **Both** (`SenecaAccess.Both`): `Policy.both` intersects policies.
* **An update is two separate checks**: `allowsOperation_update_comm` and
  `AllowsOperation.update_mix`.
* **Entity-check composition and facts-only lemmas**: `allowsEntity_excluding_iff`,
  `allowsEntity_merge`, `asked_congr`, `allowsEntity_facts_iff`, `matches_of_values`.
* **Values are tested for equality alone**: `no_policy_tests_property`,
  `no_policy_tests_prefix`, `no_policy_tests_suffix`, `no_policy_orders_two_keys`,
  `no_policy_orders_two_numbers`, and their `AllowsEntity` corollaries.
* **The star is not a value**: `allows_star_value_iff`, `no_policy_asks_for_star`.
-/

namespace SenecaAccess

open Patrun

namespace Policy

variable {policy : Policy} {message actor : Query}

/-- A pattern matches a query that has each of its pairs. -/
theorem matches_of_values {pattern : Pattern} {query : Query}
    (h : ∀ pair ∈ pattern, query pair.1 = some pair.2) : Matches pattern query :=
  fun pair hmem => ⟨pair.2, h pair hmem, .inr rfl⟩

/-- An exclusion allows an entity iff its base does and the asked exclusions do not permit
the gathered query. -/
theorem allowsEntity_excluding_iff {base : Policy} {excluded : Permission}
    {message actor entity : Query} :
    (base.excluding excluded).AllowsEntity message actor entity ↔
      base.AllowsEntity message actor entity ∧
        ¬ Permission.Permits (excluded.map (answerable (gather message actor entity)))
          (gather message actor entity) :=
  Iff.rfl

/-- A merge allows an entity iff one of its policies does. -/
theorem allowsEntity_merge {policies : List Policy} {message actor entity : Query} :
    (Policy.merge policies).AllowsEntity message actor entity ↔
      ∃ policy ∈ policies, policy.AllowsEntity message actor entity := by
  unfold Policy.AllowsEntity
  rw [Policy.asked_merge, Policy.allows_merge]
  constructor
  · rintro ⟨_, hmem, h⟩
    obtain ⟨policy, hp, rfl⟩ := List.mem_map.mp hmem
    exact ⟨policy, hp, h⟩
  · rintro ⟨policy, hp, h⟩
    exact ⟨_, List.mem_map.mpr ⟨policy, hp, rfl⟩, h⟩

/-- The policy as asked of a query depends only on which keys have a value. -/
theorem asked_congr {query other : Query}
    (hsame : ∀ key, (query key).isSome = (other key).isSome)
    (policy : Policy) : policy.asked query = policy.asked other := by
  have hnone : ∀ key, (query key).isNone = (other key).isNone := fun key => by
    have hkey := hsame key
    cases hq : query key <;> cases ho : other key <;> simp_all
  have hleft : ∀ key, leftOut query key = leftOut other key := fun key => by
    simp only [leftOut, hnone]
  induction policy with
  | grant _ => rfl
  | union _ _ ih₁ ih₂ => simp only [Policy.asked, ih₁, ih₂]
  | excluding _ _ ih =>
    simp only [Policy.asked, ih]
    congr 1
    exact List.map_congr_left fun _ _ => List.filter_congr fun _ _ => by rw [hleft]

/-- Facts under stored and derived keys give `none` to message and system keys. -/
theorem queryOf_facts_eq_none {pairs : List (Key × Value)} {key : Key}
    (hfacts : ∀ pair ∈ pairs, sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived)
    (hkey : sourceOf key = .message ∨ sourceOf key = .system) : queryOf pairs key = none :=
  queryOf_eq_none_of_ne fun pair hmem heq => by
    rw [← heq] at hkey
    rcases hfacts pair hmem with hpair | hpair <;> rcases hkey with hkey | hkey <;>
      rw [hpair] at hkey <;> cases hkey

/-- With an empty message and actor, the entity check on stored/derived facts equals
`(policy.asked other).Allows (queryOf pairs)` for any `other` with the same present keys. -/
theorem allowsEntity_facts_iff {policy : Policy} {pairs : List (Key × Value)} {other : Query}
    (hfacts : ∀ pair ∈ pairs, sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived)
    (hsame : ∀ key, (queryOf pairs key).isSome = (other key).isSome) :
    policy.AllowsEntity (queryOf []) (queryOf []) (queryOf pairs) ↔
      (policy.asked other).Allows (queryOf pairs) := by
  have hgather : gather (queryOf []) (queryOf []) (queryOf pairs) = queryOf pairs := by
    funext key
    cases hsource : sourceOf key with
    | message => rw [gather_of_message hsource, queryOf_facts_eq_none hfacts (.inl hsource)]; rfl
    | stored => rw [gather_of_stored hsource]; rfl
    | derived => rw [gather_of_derived hsource]
    | system => rw [gather_of_system hsource, queryOf_facts_eq_none hfacts (.inr hsource)]; rfl
  unfold Policy.AllowsEntity
  rw [hgather, asked_congr hsame policy]

/-- Two two-pair queries with the same keys have values at the same keys. -/
theorem isSome_queryOf_two (first second key : Key) (one two three four : Value) :
    (queryOf [(first, one), (second, two)] key).isSome =
      (queryOf [(first, three), (second, four)] key).isSome := by
  simp only [queryOf, List.lookup]
  cases key == first <;> cases key == second <;> rfl

/-- Two single-pair queries with the same key have values at the same keys. -/
theorem isSome_queryOf_one (first key : Key) (one two : Value) :
    (queryOf [(first, one)] key).isSome = (queryOf [(first, two)] key).isSome := by
  simp only [queryOf, List.lookup]
  cases key == first <;> rfl

/-- **An update can be turned round.** The rule checks stored and updated entities
separately, so it allows a change iff it allows the reverse change. -/
theorem allowsOperation_update_comm {stored updated : Query} :
    policy.AllowsOperation message actor (.update stored updated) ↔
      policy.AllowsOperation message actor (.update updated stored) :=
  And.comm

/-- **An update cannot relate what is stored to what is written.** -/
theorem AllowsOperation.update_mix {stored updated otherStored otherUpdated : Query}
    (h : policy.AllowsOperation message actor (.update stored updated))
    (hother : policy.AllowsOperation message actor (.update otherStored otherUpdated)) :
    policy.AllowsOperation message actor (.update stored otherUpdated) :=
  ⟨h.1, hother.2⟩

/-! ## What a policy cannot test -/

/-- **A value is tested for equality, and for nothing else.** No policy decides a property
that holds of some value outside any finite list and fails of another. -/
theorem no_policy_tests_property (key : Key) (holds : Value → Prop)
    (hholds : ∀ values : List Value, ∃ value, value ∉ values ∧ holds value)
    (hfails : ∀ values : List Value, ∃ value, value ∉ values ∧ ¬ holds value) :
    ¬ ∃ policy : Policy, ∀ value : Value,
        policy.Allows (queryOf [(key, value)]) ↔ holds value := by
  intro ⟨policy, hexact⟩
  obtain ⟨yes, hyes, hholdsYes⟩ :=
    hholds (policy.patterns.flatMap fun pattern => pattern.map (·.2))
  obtain ⟨no, hno, hfailsNo⟩ :=
    hfails (policy.patterns.flatMap fun pattern => pattern.map (·.2))
  have hsame : policy.Allows (queryOf [(key, yes)]) ↔ policy.Allows (queryOf [(key, no)]) := by
    refine allows_congr_unwritten ?_ ?_
    · intro name; simp only [queryOf_singleton]; split <;> rfl
    · intro name value hdiff hor hwrites
      have hmem := mem_values_of_writes hwrites
      simp only [queryOf_singleton] at hdiff hor
      by_cases hname : name = key
      · simp only [hname, ↓reduceIte, Option.some.injEq] at hor
        rcases hor with rfl | rfl
        · exact hyes hmem
        · exact hno hmem
      · simp [hname] at hdiff
  exact hfailsNo ((hexact no).mp (hsame.mp ((hexact yes).mpr hholdsYes)))

/-- A text longer than all the texts of a list of values put together is not in the list. -/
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

/-- **No prefix.** No policy allows exactly the texts starting with a non-empty prefix. -/
theorem no_policy_tests_prefix (key : Key) {start : List Char} (hstart : start ≠ []) :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.Allows (queryOf [(key, .text text)]) ↔ start <+: text.toList := by
  intro ⟨policy, hexact⟩
  let holds : Value → Prop
    | .text text => start <+: text.toList
    | other => policy.Allows (queryOf [(key, other)])
  refine no_policy_tests_property key holds ?_ ?_ ⟨policy, fun value => ?_⟩
  · intro values
    refine ⟨.text (String.ofList
      (start ++ List.replicate ((values.map textLength).sum + 1) 'a')),
      not_mem_of_longer (by simp only [textLength, String.toList_ofList, List.length_append,
        List.length_replicate]; omega), ?_⟩
    show start <+: (String.ofList _).toList
    simp only [String.toList_ofList]
    exact List.prefix_append _ _
  · intro values
    obtain ⟨head, rest, rfl⟩ := List.exists_cons_of_ne_nil hstart
    refine ⟨.text (String.ofList (List.replicate
      ((values.map textLength).sum + 1) (if head = 'a' then 'b' else 'a'))),
      not_mem_of_longer ?_, ?_⟩
    · simp only [textLength, String.toList_ofList, List.length_replicate]; omega
    · show ¬ (head :: rest) <+: (String.ofList _).toList
      simp only [String.toList_ofList, List.replicate_succ, List.cons_prefix_cons]
      intro ⟨hhead, _⟩
      by_cases ha : head = 'a'
      · rw [ite_eq_left ha, ha] at hhead; exact absurd hhead (by decide)
      · rw [ite_eq_right ha] at hhead; exact ha hhead
  · cases value with
    | text text => exact hexact text
    | number _ | boolean _ => exact Iff.rfl

/-- **No suffix.** No policy allows exactly the texts ending with a non-empty suffix. -/
theorem no_policy_tests_suffix (key : Key) {ending : List Char} (hending : ending ≠ []) :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.Allows (queryOf [(key, .text text)]) ↔ ending <:+ text.toList := by
  intro ⟨policy, hexact⟩
  let holds : Value → Prop
    | .text text => ending <:+ text.toList
    | other => policy.Allows (queryOf [(key, other)])
  refine no_policy_tests_property key holds ?_ ?_ ⟨policy, fun value => ?_⟩
  · intro values
    refine ⟨.text (String.ofList
      (List.replicate ((values.map textLength).sum + 1) 'a' ++ ending)),
      not_mem_of_longer ?_, ?_⟩
    · simp only [textLength, String.toList_ofList, List.length_append, List.length_replicate]; omega
    · show ending <:+ (String.ofList _).toList
      simp only [String.toList_ofList]
      exact List.suffix_append _ _
  · intro values
    obtain ⟨last, rest, hlast⟩ :=
      List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hending)
    refine ⟨.text (String.ofList (List.replicate
      ((values.map textLength).sum + 1) (if last = 'a' then 'b' else 'a'))),
      not_mem_of_longer ?_, ?_⟩
    · simp only [textLength, String.toList_ofList, List.length_replicate]; omega
    · show ¬ ending <:+ (String.ofList _).toList
      simp only [String.toList_ofList]
      intro hsuffix
      have hprefix := List.reverse_prefix.mpr hsuffix
      rw [hlast, List.reverse_replicate, List.replicate_succ, List.cons_prefix_cons] at hprefix
      obtain ⟨hhead, _⟩ := hprefix
      by_cases ha : last = 'a'
      · rw [ite_eq_left ha, ha] at hhead; exact absurd hhead (by decide)
      · rw [ite_eq_right ha] at hhead; exact ha hhead
  · cases value with
    | text text => exact hexact text
    | number _ | boolean _ => exact Iff.rfl

/-- An injective encoding of `Nat` into `Value` has a strict upper bound on any finite list. -/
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
      · have := hwrite number written (heq.trans hwritten.symm); omega
      · have := hbound number hmem; omega
    · refine ⟨bound, fun number hmem => ?_⟩
      rcases List.mem_cons.mp hmem with heq | hmem
      · exact absurd ⟨number, heq⟩ hhead
      · exact hbound number hmem

/-- **No order.** No policy allows exactly the queries where `first < second` under any
injective encoding of natural numbers into `Value`. -/
theorem no_policy_orders_two_keys {first second : Key} (hne : first ≠ second)
    (write : Nat → Value) (hwrite : ∀ low high, write low = write high → low = high) :
    ¬ ∃ policy : Policy, ∀ low high : Nat,
        policy.Allows (queryOf [(first, write low), (second, write high)]) ↔ low < high := by
  intro ⟨policy, hexact⟩
  obtain ⟨bound, hbound⟩ := exists_bound_of_written write hwrite
    (policy.patterns.flatMap fun pattern => pattern.map (·.2))
  have hlow : write bound ∉ policy.patterns.flatMap fun pattern => pattern.map (·.2) :=
    fun hmem => Nat.lt_irrefl _ (hbound _ hmem)
  have hhigh : write (bound + 1) ∉ policy.patterns.flatMap fun pattern => pattern.map (·.2) :=
    fun hmem => by have := hbound _ hmem; omega
  have hswap : policy.Allows (queryOf [(first, write bound), (second, write (bound + 1))]) ↔
      policy.Allows (queryOf [(first, write (bound + 1)), (second, write bound)]) := by
    refine allows_congr_unwritten ?_ ?_
    · intro key
      simp only [queryOf_cons]
      split <;> (try split) <;> rfl
    · intro key value hdiff hor hwrites
      have hmem := mem_values_of_writes hwrites
      simp only [queryOf_cons] at hdiff hor
      by_cases hfirst : key = first
      · simp only [hfirst, ↓reduceIte, Option.some.injEq] at hor
        rcases hor with rfl | rfl
        · exact hlow hmem
        · exact hhigh hmem
      · by_cases hsec : key = second
        · simp only [hsec, Ne.symm hne, ↓reduceIte, Option.some.injEq] at hor
          rcases hor with rfl | rfl
          · exact hhigh hmem
          · exact hlow hmem
        · simp [hfirst, hsec] at hdiff
  have hallowed := (hexact bound (bound + 1)).mpr (Nat.lt_succ_self bound)
  have := (hexact (bound + 1) bound).mp (hswap.mp hallowed)
  omega

/-- **No order, of number values.** -/
theorem no_policy_orders_two_numbers {first second : Key} (hne : first ≠ second) :
    ¬ ∃ policy : Policy, ∀ low high : Nat,
        policy.Allows (queryOf [(first, .number low), (second, .number high)]) ↔ low < high :=
  no_policy_orders_two_keys hne (fun number => .number number)
    (fun _ _ heq => Rat.natCast_inj.mp (Value.number.inj heq))

/-- Entity-check corollary of `no_policy_orders_two_numbers` for stored/derived keys. -/
theorem no_policy_orders_two_numbers_entity {first second : Key} (hne : first ≠ second)
    (hfirst : sourceOf first = .stored ∨ sourceOf first = .derived)
    (hsecond : sourceOf second = .stored ∨ sourceOf second = .derived) :
    ¬ ∃ policy : Policy, ∀ low high : Nat,
        policy.AllowsEntity (queryOf []) (queryOf [])
          (queryOf [(first, .number low), (second, .number high)]) ↔ low < high := by
  intro ⟨policy, hexact⟩
  refine no_policy_orders_two_numbers hne
    ⟨policy.asked (queryOf [(first, .number 0), (second, .number 0)]), fun low high => ?_⟩
  have hfacts : ∀ pair ∈ [(first, Value.number low), (second, Value.number high)],
      sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro pair (rfl | rfl) <;> assumption
  rw [← allowsEntity_facts_iff hfacts (fun key => isSome_queryOf_two first second key _ _ _ _)]
  exact hexact low high

/-- Entity-check corollary of `no_policy_tests_prefix` for a stored/derived key. -/
theorem no_policy_tests_prefix_entity (key : Key)
    (hkey : sourceOf key = .stored ∨ sourceOf key = .derived)
    {start : List Char} (hstart : start ≠ []) :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.AllowsEntity (queryOf []) (queryOf []) (queryOf [(key, .text text)]) ↔
          start <+: text.toList := by
  intro ⟨policy, hexact⟩
  refine no_policy_tests_prefix key hstart
    ⟨policy.asked (queryOf [(key, .text "")]), fun text => ?_⟩
  have hfacts : ∀ pair ∈ [(key, Value.text text)],
      sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro pair rfl; exact hkey
  rw [← allowsEntity_facts_iff hfacts (fun other => isSome_queryOf_one key other _ _)]
  exact hexact text

/-- Entity-check corollary of `no_policy_tests_suffix` for a stored/derived key. -/
theorem no_policy_tests_suffix_entity (key : Key)
    (hkey : sourceOf key = .stored ∨ sourceOf key = .derived)
    {ending : List Char} (hending : ending ≠ []) :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.AllowsEntity (queryOf []) (queryOf []) (queryOf [(key, .text text)]) ↔
          ending <:+ text.toList := by
  intro ⟨policy, hexact⟩
  refine no_policy_tests_suffix key hending
    ⟨policy.asked (queryOf [(key, .text "")]), fun text => ?_⟩
  have hfacts : ∀ pair ∈ [(key, Value.text text)],
      sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro pair rfl; exact hkey
  rw [← allowsEntity_facts_iff hfacts (fun other => isSome_queryOf_one key other _ _)]
  exact hexact text

/-- There is always a value outside a given list. -/
theorem exists_not_mem (values : List Value) : ∃ value : Value, value ∉ values :=
  ⟨.text (String.ofList (List.replicate ((values.map textLength).sum + 1) 'a')),
    not_mem_of_longer (by
      simp only [textLength, String.toList_ofList, List.length_replicate]; omega)⟩

/-- **The star is not a value.** A query holding `*` at `key` is allowed iff it is allowed
with any unwritten value there. -/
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
      · rw [hfirst] at hget; exact hwrites.1 (Option.some.inj hget).symm
      · rw [hsecond] at hget; cases Option.some.inj hget; exact hunwritten hwrites
    · exact hdiff (hsame name hname)

/-- **No pattern asks for the text `*`.** -/
theorem no_policy_asks_for_star (key : Key) :
    ¬ ∃ policy : Policy, ∀ value : Value,
        policy.Allows (queryOf [(key, value)]) ↔ value = star := by
  intro ⟨policy, hexact⟩
  obtain ⟨fresh, hfresh⟩ := exists_not_mem
    (star :: policy.patterns.flatMap fun pattern => pattern.map (·.2))
  have hsame :
      policy.Allows (queryOf [(key, star)]) ↔ policy.Allows (queryOf [(key, fresh)]) :=
    allows_star_value_iff (key := key) (value := fresh)
      (fun name hname => by simp [hname])
      (by simp) (by simp)
      (fun hwrites => hfresh (List.mem_cons_of_mem _ (mem_values_of_writes hwrites)))
  have hstar : fresh = star := (hexact fresh).mp (hsame.mp ((hexact star).mpr rfl))
  exact hfresh (by rw [hstar]; exact List.mem_cons_self)

end Policy

end SenecaAccess
