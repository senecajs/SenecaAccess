import SenecaAccess.Known

/-!
# Declared conditions and helper fields

A pair of a pattern on a derived value gives no test: nothing says how the
application works a derived value out, so nothing is known of it before the
store is read (`SenecaAccess/Known.lean`). A grant on a derived value alone
then narrows no list. This module states two things that are declared. A
declared condition gives such a pair a test. A helper field is a field of
the stored entity. As it is read here, it is worked out from the entity's
own fields, so that an index of its own can serve a clause which fixes those
fields. Each is a hypothesis, with the theorem that follows from it. A
statement that is cited by its number alone is one of
`sketch/access-resolution/plan.md`, section 1.

**A declared condition.** Statement 54 lets the application declare a
condition that holds whenever a derived value has a given value, and say
"exactly when". Here a declaration names the derived value, the value, and a
condition of the entity (`Declaration`). It **holds** of an entity when the
entity satisfies the condition if its derived value meets what the pair
asks, and, where the declaration says "exactly when", when the converse
holds as well (`Declaration.Holds`). The statement has the theorem take the
declaration as a hypothesis, which the application's tests carry. So that
each declaration holds of an entity is a hypothesis of each theorem here
that compares a condition with the check of that entity, and nothing here
checks it.

Four things in what a declaration is here are this specification's own
reading, and not the statement's. A declaration is given as it stands for
one request, so its condition may name what the request knows, such as the
id of the acting user. Its value is compared as a pair of a pattern compares
it (`meets`), so a declaration for `*` is for every entity that has the
derived value. A declaration is for one pair: a pattern gains its condition
only where the pattern has that very pair, and it gains the condition of
each declaration that is for the pair. And the theorems for a list ask that
each declaration holds of each entity that the application's query matches,
whichever of them the patterns of the policy use, and whether or not the
policy allows the entity.

A granted pattern that is left gives, beside its tests of the entity's own
fields, the condition of each declaration that is for one of its pairs
(`Declaration.tests`, `Known.grantedWith`). The policy's condition with the
declarations is built from those as the policy's condition is
(`Policy.declaredCondition`). It is sound: each entity of the request that
the policy allows satisfies it, where each declaration holds of the entity
(`Policy.holds_declaredCondition_of_allowsEntity`). It asks at least what
the policy's condition asks (`Policy.weaker_condition_declaredCondition`).
It is of stored fields where the policy is well formed and the condition of
each declaration is of stored fields (`Policy.wellNamed_declaredCondition`).
So it changes no list, where the store keeps the contract as well, and each
entity that the application's query matches is an entity of the request of
which each declaration holds (`Policy.visible_read_declaredCondition`). With
no declaration it is the policy's condition (`Policy.declaredWith_nil`).

**Exactly when.** A declaration that holds one way does not make a pattern
covered: an entity may satisfy the declared condition while its derived
value is not the value. A pattern is covered with the declarations when each
of its pairs is known, tests a field of the entity itself, or is the pair of
a declaration that says "exactly when" (`Known.coversWith`). The sure
condition with the declarations counts any other granted pattern as dropped
(`Policy.declaredSufficient`), and the policy allows each entity of the
request that satisfies it, where each declaration holds of the entity
(`Policy.allowsEntity_of_holds_declaredSufficient`). A policy is covered
with the declarations when each granted pattern that is left is covered with
them, and no excluded pattern that bites has an unread pair
(`Policy.CoveredWith`). Its two forms are then one condition
(`Policy.declaredSufficient_eq_declaredCondition`), and it is exact for an
entity of the request of which each declaration holds
(`Policy.allowsEntity_iff_holds_declaredCondition`). What a store gives for
it is then already the list, where the store can test the condition and
makes the test as this specification does, and each entity that the
application's query matches is an entity of the request of which each
declaration holds (`Policy.read_declaredCondition_eq_visible`). The number
of entities that the store then gives is the count of the list
(`Store.length_read_eq_count`, in `SenecaAccess/Limited.lean`). It rests on
the declarations: it is right where each of them holds, and nothing else
checks it.

**A wrong declaration.** Statement 54 has the final check still run on every
entity that is read. So whatever condition a store is read with, the list
that is left is among the plain check's list, in its order
(`Store.filter_read_sublist`, `Policy.visible_read_sublist`). A declaration
that does not hold can lose an entity from a list, and can add none.

**An exclusion gives what it gave.** A declaration adds no test to an
excluded pattern, and an excluded pattern that bites and has a pair on a
derived value is not covered with any declarations. That is this
specification's own reading: statement 54 does not speak of exclusions. A
derived value that is missing is left out of what an exclusion asks, and its
pair then counts as met (`leftOut`, `Policy.asked`). So an excluded pattern
that asks for a derived value takes out an entity for which the application
works out none, where the rest of the pattern matches, whatever the declared
condition says of the entity. "Not the declared condition" would then not be
exact. `SenecaAccess/DeclaredExamples.lean` has such an entity.

**In a context**, the condition with the declarations is the context's
condition and that of the pinned policy of the user's reach with the
declarations (`Directory.declaredConditionIn`). Each theorem that compares
it with the rule asks what the theorems of `SenecaAccess/Known.lean` ask of
a request in a context: the system values say which chosen kinds the context
gives, the facts about the request state no ownership field, and no scope
that an actor is held in gives a kind the id `*`. Under those it is sound
for an entity of the request of which each declaration holds
(`Directory.holds_declaredConditionIn_of_allowsEntityIn`), and exact for
such an entity where the pinned policy is covered with the declarations
(`Directory.allowsEntityIn_iff_holds_declaredConditionIn`). It is of stored
fields where the policy of each actor can be defined, the configuration is
well named, and the condition of each declaration is of stored fields
(`Directory.wellNamed_declaredConditionIn`). Under all of those, where the
store keeps the contract and each entity that the application's query
matches is an entity of the request of which each declaration holds, it
changes no list in a context
(`Directory.visibleIn_read_declaredConditionIn`). Built for the policies
that are asked with the guard list, it changes none with the guard list and
the bounds (`Directory.visibleBounded_read_declaredConditionIn`).

**A helper field.** Statement 53 has helper fields written where the
configuration declares them, for a kind of entity. Here a helper is a field
of the stored entity whose value is worked out from the entity's own fields,
and from nothing else (`Helper`, `Helper.valueOf`). That is this
specification's own reading: the statement does not say what a helper is
worked out from. An entity **carries** a helper when it has, for the helper
field, the value that is worked out for it, where one is (`Helper.Carries`).
The statement has a helper serve no list until every stored entity has been
checked to carry it. So that every entity of the kind carries each helper is
a hypothesis of the theorems for a list.

A clause that fixes each field of a helper asks for one value of the helper,
where the working out gives one for the values that the clause fixes
(`Helper.tokenFor`). The clause then gains the pair of the helper: the test
that the helper field has that value (`Helper.add`). An entity that carries
the helper satisfies the clause with the pair exactly when it satisfies the
clause (`Helper.holds_add_iff`). The clause with the pair fixes the helper
field, so an index of the helper's own can serve it, where a key can hold
the value (`Helper.canServe_add`). So a list by key that a store answers for
the clauses, each with the pairs of the helpers, is the plain check's list,
where the store keeps the contract, the name of each helper is a field name,
each clause is of stored fields, every entity of the kind carries each
required attribute and each helper, and the clauses are sound together for
the check (`Helper.list_addAll_eq_some`). The same is stated of the parts of
the condition of a request in a context with the declarations, under the
conditions that are given above for a list in a context, and where the name
of each helper is a field name and every entity of the kind carries each
required attribute and each helper
(`Directory.list_declaredConditionIn_eq_some`). Two sets of values may give
one value of a helper. The read by the helper's key then gives more
entities, and the filter of the read or the final check removes them.

Statement 53 has helpers stand for the patterns of grants alone. Here the
pair is worked out from what a clause fixes: the equalities at its top
(`Condition.fixed`). A granted pattern gives those, and so do the context's
condition and a declared condition. A test under "not" fixes nothing, so an
excluded pattern gains no pair. That is this specification's own reading of
the statement. `SenecaAccess/DeclaredExamples.lean` shows why nothing under
"not" may gain a pair: with one value of a helper for two values of a field,
the test of the helper under "not" takes out an entity that the policy
allows, and no final check brings an entity back.

Nothing here says how a derived value is worked out, how the application
writes a declaration or makes it stand for a request, how a helper is
written when an entity is saved, or which names are kept for helpers.
-/

namespace SenecaAccess

open Patrun

/-! ## A declaration -/

/--
**A declaration**, as it stands for one request. The application declares
that an entity whose derived value has the value satisfies the condition.
With `exactly` it declares the converse as well: an entity that satisfies
the condition has that value for the derived value.
-/
structure Declaration where
  /-- The name of the derived value. -/
  name : String
  /-- The value, as a pair of a pattern asks for it. -/
  value : Value
  /-- The condition of the entity. -/
  condition : Condition
  /-- Whether the declaration says "exactly when". -/
  exactly : Bool := false
deriving DecidableEq, Repr

namespace Declaration

variable {declaration : Declaration} {declared : List Declaration} {entity : Query}
variable {pattern : Pattern}

/-- **The pair that a declaration is for**: the key of the derived value,
and the value. -/
def pair (declaration : Declaration) : Key × Value :=
  (markDerived declaration.name, declaration.value)

/--
**A declaration holds of an entity** when the entity satisfies the
condition if its derived value meets what the pair asks, and, where the
declaration says "exactly when", its derived value meets what the pair asks
if the entity satisfies the condition.
-/
def Holds (declaration : Declaration) (entity : Query) : Prop :=
  (meets (entity (markDerived declaration.name)) declaration.value = true →
      declaration.condition.Holds entity) ∧
    (declaration.exactly = true → declaration.condition.Holds entity →
      meets (entity (markDerived declaration.name)) declaration.value = true)

/-- Whether a declaration holds of an entity can be computed. -/
instance decidableHolds (declaration : Declaration) (entity : Query) :
    Decidable (declaration.Holds entity) := by
  unfold Holds
  infer_instance

/-- **The declared tests of a pattern**: the condition of each declaration
that is for one of its pairs. -/
def tests (declared : List Declaration) (pattern : Pattern) : List Condition :=
  (declared.filter fun declaration => decide (declaration.pair ∈ pattern)).map
    fun declaration => declaration.condition

/-- The declared tests of a pattern, one by one. -/
theorem mem_tests_iff {test : Condition} :
    test ∈ tests declared pattern ↔
      ∃ declaration ∈ declared, declaration.pair ∈ pattern ∧ test = declaration.condition := by
  unfold tests
  rw [List.mem_map]
  constructor
  · rintro ⟨declaration, hmem, rfl⟩
    obtain ⟨hin, hpair⟩ := List.mem_filter.mp hmem
    exact ⟨declaration, hin, of_decide_eq_true hpair, rfl⟩
  · rintro ⟨declaration, hin, hpair, rfl⟩
    exact ⟨declaration, List.mem_filter.mpr ⟨hin, decide_eq_true hpair⟩, rfl⟩

/-- With no declaration, a pattern has no declared test. -/
theorem tests_nil : tests [] pattern = [] := rfl

end Declaration

/-! ## The condition of a granted pattern -/

namespace Known

variable {known : Known} {entity : Query} {pattern : Pattern} {sure : Bool}
variable {declared : List Declaration}

/--
**A pattern is covered with the declarations** when each of its pairs is
known, tests a field of the entity itself, or is the pair of a declaration
that says "exactly when".
-/
def coversWith (known : Known) (declared : List Declaration) (pattern : Pattern) : Bool :=
  pattern.all fun pair =>
    decide (known.factOf pair.1 ≠ .unread) ||
      declared.any fun declaration => declaration.exactly && decide (declaration.pair = pair)

/-- When a pattern is covered with the declarations. -/
theorem coversWith_iff :
    known.coversWith declared pattern = true ↔
      ∀ pair ∈ pattern, known.factOf pair.1 ≠ .unread ∨
        ∃ declaration ∈ declared, declaration.exactly = true ∧ declaration.pair = pair := by
  unfold coversWith
  rw [List.all_eq_true]
  constructor
  · intro hall pair hpair
    rcases Bool.or_eq_true_iff.mp (hall pair hpair) with hread | hany
    · exact .inl (of_decide_eq_true hread)
    · obtain ⟨declaration, hin, hboth⟩ := List.any_eq_true.mp hany
      obtain ⟨hexactly, hsame⟩ := Bool.and_eq_true_iff.mp hboth
      exact .inr ⟨declaration, hin, hexactly, of_decide_eq_true hsame⟩
  · intro hall pair hpair
    rcases hall pair hpair with hread | ⟨declaration, hin, hexactly, hsame⟩
    · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true hread))
    · exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
        ⟨declaration, hin, Bool.and_eq_true_iff.mpr ⟨hexactly, decide_eq_true hsame⟩⟩))

/-- A pattern that is covered is covered with any declarations. -/
theorem coversWith_of_covers (hcovers : known.covers pattern = true) :
    known.coversWith declared pattern = true :=
  coversWith_iff.mpr fun pair hpair => .inl (covers_iff.mp hcovers pair hpair)

/-- With no declaration, a pattern is covered with the declarations exactly
when it is covered. -/
theorem coversWith_nil : known.coversWith [] pattern = known.covers pattern := by
  unfold coversWith covers
  simp

/--
**The condition of a granted pattern, with the declarations.** Where the
pattern is left, it is the tests that the pattern makes of the fields of the
entity itself and the declared tests of the pattern, and `never` otherwise.
With `sure`, it is `never` as well for a pattern that is not covered with
the declarations.
-/
def grantedWith (known : Known) (declared : List Declaration) (sure : Bool)
    (pattern : Pattern) : Condition :=
  if known.left pattern && (!sure || known.coversWith declared pattern) then
    Condition.all (known.tests pattern ++ Declaration.tests declared pattern)
  else Condition.never

/-- With no declaration, it is the condition of the granted pattern. -/
theorem grantedWith_nil : known.grantedWith [] sure pattern = known.granted sure pattern := by
  unfold grantedWith granted
  rw [coversWith_nil, Declaration.tests_nil, List.append_nil]

/--
An entity of the request for which a granted pattern matches satisfies the
condition of the pattern with the declarations, where each declaration
holds of the entity.
-/
theorem holds_grantedWith_of_matches (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity)
    (hmatch : Matches pattern (gather known.message known.actor entity)) :
    (known.grantedWith declared false pattern).Holds entity := by
  obtain ⟨hleft, htests⟩ := left_of_matches hof hmatch
  unfold grantedWith
  simp only [hleft, Bool.not_false, Bool.true_or, Bool.and_self, ↓reduceIte]
  rw [Condition.holds_all_iff] at htests ⊢
  intro test hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact htests test hmem
  · obtain ⟨declaration, hin, hpair, rfl⟩ := Declaration.mem_tests_iff.mp hmem
    have hmeets := matches_iff_meets.mp hmatch _ hpair
    have hderived : gather known.message known.actor entity (markDerived declaration.name) =
        entity (markDerived declaration.name) :=
      gather_of_derived (sourceOf_markDerived declaration.name)
    exact (hdeclared declaration hin).1 (hderived ▸ hmeets)

/--
A granted pattern matches for an entity of the request that satisfies the
sure condition of the pattern with the declarations, where each declaration
holds of the entity.
-/
theorem matches_of_holds_grantedWith (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity)
    (hholds : (known.grantedWith declared true pattern).Holds entity) :
    Matches pattern (gather known.message known.actor entity) := by
  unfold grantedWith at hholds
  split at hholds
  · rename_i hboth
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hboth
    rw [Condition.holds_all_iff] at hholds
    refine matches_of_left hof hboth.1
      (Condition.holds_all_iff.mpr fun test hmem =>
        hholds test (List.mem_append.mpr (.inl hmem))) ?_
    intro pair hpair hfact
    rcases coversWith_iff.mp hboth.2 pair hpair with hread | ⟨declaration, hin, hexactly, rfl⟩
    · exact absurd hfact hread
    · have hcondition := hholds declaration.condition (List.mem_append.mpr
        (.inr (Declaration.mem_tests_iff.mpr ⟨declaration, hin, hpair, rfl⟩)))
      have hderived : gather known.message known.actor entity (markDerived declaration.name) =
          entity (markDerived declaration.name) :=
        gather_of_derived (sourceOf_markDerived declaration.name)
      exact hderived ▸ (hdeclared declaration hin).2 hexactly hcondition
  · exact absurd hholds Condition.not_holds_never

/-- An entity that satisfies the condition of a granted pattern with the
declarations satisfies the condition of the pattern. -/
theorem holds_granted_of_holds_grantedWith
    (hholds : (known.grantedWith declared false pattern).Holds entity) :
    (known.granted false pattern).Holds entity := by
  unfold grantedWith at hholds
  unfold granted
  cases hleft : known.left pattern with
  | false =>
    simp only [hleft, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hholds
    exact absurd hholds Condition.not_holds_never
  | true =>
    simp only [hleft, Bool.not_false, Bool.true_or, Bool.and_self, ↓reduceIte] at hholds ⊢
    rw [Condition.holds_all_iff] at hholds ⊢
    exact fun test hmem => hholds test (List.mem_append.mpr (.inl hmem))

/-- The condition of a granted pattern with the declarations is of stored
fields, where a policy may name the keys of the pattern and the condition
of each declaration is of stored fields. -/
theorem wellNamed_grantedWith (hkeys : ∀ pair ∈ pattern, isPolicyKey pair.1 = true)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed) :
    (known.grantedWith declared sure pattern).WellNamed := by
  unfold grantedWith
  split
  · rw [Condition.wellNamed_all]
    intro test hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact Condition.wellNamed_all.mp (wellNamed_tests hkeys) test hmem
    · obtain ⟨declaration, hin, -, rfl⟩ := Declaration.mem_tests_iff.mp hmem
      exact hnamed declaration hin
  · intro field hfield
    cases hfield

end Known

/-! ## The condition of a policy, with the declarations -/

namespace Policy

variable {policy : Policy} {known : Known} {entity : Query} {sure : Bool}
variable {declared : List Declaration} {entities : List Query} {store : Store}

/--
The condition of a policy with the declarations, in its two forms. It is
built as the policy's condition is, with the condition of each granted
pattern taken with the declarations. An excluded pattern gives what it
gives with no declaration.
-/
def declaredWith (known : Known) (declared : List Declaration) (sure : Bool) :
    Policy → Condition
  | .grant permission => Condition.any (permission.map (known.grantedWith declared sure))
  | .union first second =>
    (first.declaredWith known declared sure).or (second.declaredWith known declared sure)
  | .excluding base excluded =>
    (base.declaredWith known declared sure).and
      (Condition.all (excluded.map (known.excluded sure)))

/--
**The policy's condition with the declarations**, from what is known before
the store is read. Each entity of the request that the policy allows
satisfies it, where each declaration holds of the entity
(`Policy.holds_declaredCondition_of_allowsEntity`).
-/
def declaredCondition (policy : Policy) (known : Known) (declared : List Declaration) :
    Condition :=
  policy.declaredWith known declared false

/--
**The sure condition of a policy with the declarations.** The policy allows
each entity of the request that satisfies it, where each declaration holds
of the entity (`Policy.allowsEntity_of_holds_declaredSufficient`).
-/
def declaredSufficient (policy : Policy) (known : Known) (declared : List Declaration) :
    Condition :=
  policy.declaredWith known declared true

/-- With no declaration, the condition of a policy with the declarations is
the condition of the policy, in both its forms. -/
theorem declaredWith_nil :
    policy.declaredWith known [] sure = policy.conditionWith known sure := by
  induction policy with
  | grant permission =>
    show Condition.any (permission.map (known.grantedWith [] sure)) =
      Condition.any (permission.map (known.granted sure))
    congr 1
    exact List.map_congr_left fun pattern _ => Known.grantedWith_nil
  | union first second ihFirst ihSecond =>
    show (first.declaredWith known [] sure).or (second.declaredWith known [] sure) = _
    rw [ihFirst, ihSecond]
    rfl
  | excluding base excluded ih =>
    show (base.declaredWith known [] sure).and _ = _
    rw [ih]
    rfl

/--
**The policy's condition with the declarations is sound.** Each entity of
the request that the policy allows satisfies it, where each declaration
holds of the entity.
-/
theorem holds_declaredCondition_of_allowsEntity (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity)
    (hallows : policy.AllowsEntity known.message known.actor entity) :
    (policy.declaredCondition known declared).Holds entity := by
  unfold declaredCondition
  induction policy with
  | grant permission =>
    obtain ⟨pattern, hmem, hmatch⟩ := hallows
    exact Condition.holds_any_iff.mpr
      ⟨_, List.mem_map.mpr ⟨pattern, hmem, rfl⟩,
        Known.holds_grantedWith_of_matches hof hdeclared hmatch⟩
  | union first second ihFirst ihSecond =>
    rcases hallows with hfirst | hsecond
    · exact Condition.holds_or_iff.mpr (.inl (ihFirst hfirst))
    · exact Condition.holds_or_iff.mpr (.inr (ihSecond hsecond))
  | excluding base excluded ih =>
    obtain ⟨hbase, hclear⟩ := hallows
    refine Condition.holds_and_iff.mpr ⟨ih hbase, Condition.holds_all_iff.mpr ?_⟩
    intro condition hmem
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact Known.holds_excluded_of_not_matches hof fun hmatch =>
      hclear ⟨_, List.mem_map.mpr ⟨pattern, hpattern, rfl⟩, hmatch⟩

/--
**The sure condition of a policy with the declarations is enough.** The
policy allows each entity of the request that satisfies it, where each
declaration holds of the entity.
-/
theorem allowsEntity_of_holds_declaredSufficient (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity)
    (hholds : (policy.declaredSufficient known declared).Holds entity) :
    policy.AllowsEntity known.message known.actor entity := by
  unfold declaredSufficient at hholds
  induction policy with
  | grant permission =>
    obtain ⟨condition, hmem, hcondition⟩ := Condition.holds_any_iff.mp hholds
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact ⟨pattern, hpattern, Known.matches_of_holds_grantedWith hof hdeclared hcondition⟩
  | union first second ihFirst ihSecond =>
    rcases Condition.holds_or_iff.mp hholds with hfirst | hsecond
    · exact .inl (ihFirst hfirst)
    · exact .inr (ihSecond hsecond)
  | excluding base excluded ih =>
    obtain ⟨hbase, hrest⟩ := Condition.holds_and_iff.mp hholds
    refine ⟨ih hbase, ?_⟩
    rintro ⟨asked, hmem, hmatch⟩
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact Known.not_matches_of_holds_excluded hof
      (Condition.holds_all_iff.mp hrest _ (List.mem_map.mpr ⟨pattern, hpattern, rfl⟩)) hmatch

/--
**The declarations only narrow.** Each entity that satisfies the policy's
condition with the declarations satisfies the policy's condition.
-/
theorem weaker_condition_declaredCondition :
    (policy.condition known).Weaker (policy.declaredCondition known declared) := by
  intro entity hholds
  unfold declaredCondition at hholds
  unfold condition
  induction policy with
  | grant permission =>
    obtain ⟨condition, hmem, hcondition⟩ := Condition.holds_any_iff.mp hholds
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact Condition.holds_any_iff.mpr ⟨_, List.mem_map.mpr ⟨pattern, hpattern, rfl⟩,
      Known.holds_granted_of_holds_grantedWith hcondition⟩
  | union first second ihFirst ihSecond =>
    rcases Condition.holds_or_iff.mp hholds with hfirst | hsecond
    · exact Condition.holds_or_iff.mpr (.inl (ihFirst hfirst))
    · exact Condition.holds_or_iff.mpr (.inr (ihSecond hsecond))
  | excluding base excluded ih =>
    obtain ⟨hbase, hrest⟩ := Condition.holds_and_iff.mp hholds
    exact Condition.holds_and_iff.mpr ⟨ih hbase, hrest⟩

/-! ### When the condition is exact -/

/--
**A policy is covered with the declarations** when each granted pattern
that is left is covered with them, and no excluded pattern that bites has
an unread pair.
-/
def CoveredWith (policy : Policy) (known : Known) (declared : List Declaration) : Prop :=
  (∀ pattern ∈ policy.grants, known.left pattern = true →
      known.coversWith declared pattern = true) ∧
    ∀ pattern ∈ policy.exclusions, known.bites pattern = true → known.covers pattern = true

/-- Whether a policy is covered with the declarations can be computed. -/
instance decidableCoveredWith (policy : Policy) (known : Known) (declared : List Declaration) :
    Decidable (policy.CoveredWith known declared) := by
  unfold CoveredWith
  infer_instance

/-- A policy that is covered by what is known is covered with any
declarations. -/
theorem CoveredWith.of_covered (hcovered : policy.Covered known) :
    policy.CoveredWith known declared :=
  ⟨fun pattern hmem hleft => Known.coversWith_of_covers (hcovered.1 pattern hmem hleft),
    hcovered.2⟩

/-- For a policy that is covered with the declarations, the sure condition
with the declarations is the policy's condition with them. -/
theorem declaredSufficient_eq_declaredCondition (hcovered : policy.CoveredWith known declared) :
    policy.declaredSufficient known declared = policy.declaredCondition known declared := by
  unfold declaredSufficient declaredCondition
  induction policy with
  | grant permission =>
    show Condition.any (permission.map (known.grantedWith declared true)) =
      Condition.any (permission.map (known.grantedWith declared false))
    congr 1
    apply List.map_congr_left
    intro pattern hmem
    unfold Known.grantedWith
    cases hleft : known.left pattern with
    | false => rfl
    | true =>
      rw [hcovered.1 pattern hmem hleft]
      rfl
  | union first second ihFirst ihSecond =>
    show (first.declaredWith known declared true).or
      (second.declaredWith known declared true) = _
    rw [ihFirst ⟨fun pattern hmem => hcovered.1 pattern (List.mem_append.mpr (.inl hmem)),
        fun pattern hmem => hcovered.2 pattern (List.mem_append.mpr (.inl hmem))⟩,
      ihSecond ⟨fun pattern hmem => hcovered.1 pattern (List.mem_append.mpr (.inr hmem)),
        fun pattern hmem => hcovered.2 pattern (List.mem_append.mpr (.inr hmem))⟩]
    rfl
  | excluding base excluded ih =>
    show (base.declaredWith known declared true).and
      (Condition.all (excluded.map (known.excluded true))) = _
    have hsame : excluded.map (known.excluded true) = excluded.map (known.excluded false) := by
      apply List.map_congr_left
      intro pattern hmem
      unfold Known.excluded
      cases hbites : known.bites pattern with
      | false => rfl
      | true =>
        rw [hcovered.2 pattern (List.mem_append.mpr (.inr hmem)) hbites]
        rfl
    rw [ih ⟨hcovered.1,
      fun pattern hmem => hcovered.2 pattern (List.mem_append.mpr (.inl hmem))⟩, hsame]
    rfl

/--
**The condition of a policy that is covered with the declarations is
exact.** The policy allows an entity of the request exactly when the entity
satisfies the policy's condition with the declarations, where each
declaration holds of the entity.
-/
theorem allowsEntity_iff_holds_declaredCondition
    (hcovered : policy.CoveredWith known declared) (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity) :
    policy.AllowsEntity known.message known.actor entity ↔
      (policy.declaredCondition known declared).Holds entity :=
  ⟨holds_declaredCondition_of_allowsEntity hof hdeclared, fun hholds =>
    allowsEntity_of_holds_declaredSufficient hof hdeclared
      (by rw [declaredSufficient_eq_declaredCondition hcovered]; exact hholds)⟩

/-! ### A condition of stored fields, and the lists -/

/-- The condition of a well formed policy with the declarations is of
stored fields, in both its forms, where the condition of each declaration
is of stored fields. -/
theorem wellNamed_declaredWith (hwell : policy.WellFormed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed) :
    (policy.declaredWith known declared sure).WellNamed := by
  have hkeys : ∀ pattern ∈ policy.patterns, ∀ pair ∈ pattern, isPolicyKey pair.1 = true :=
    fun pattern hmem pair hpair =>
      hwell pair.1 (List.mem_flatMap.mpr ⟨pattern, hmem, List.mem_map_of_mem hpair⟩)
  clear hwell
  induction policy with
  | grant permission =>
    show (Condition.any (permission.map (known.grantedWith declared sure))).WellNamed
    rw [Condition.wellNamed_any]
    intro condition hmem
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact Known.wellNamed_grantedWith (hkeys pattern hpattern) hnamed
  | union first second ihFirst ihSecond =>
    exact Condition.wellNamed_or.mpr
      ⟨ihFirst fun pattern hmem => hkeys pattern (List.mem_append.mpr (.inl hmem)),
        ihSecond fun pattern hmem => hkeys pattern (List.mem_append.mpr (.inr hmem))⟩
  | excluding base excluded ih =>
    refine Condition.wellNamed_and.mpr
      ⟨ih fun pattern hmem => hkeys pattern (List.mem_append.mpr (.inl hmem)), ?_⟩
    rw [Condition.wellNamed_all]
    intro condition hmem
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact Known.wellNamed_excluded (hkeys pattern (List.mem_append.mpr (.inr hpattern)))

/-- The policy's condition with the declarations is of stored fields, where
the policy is well formed and the condition of each declaration is of
stored fields. -/
theorem wellNamed_declaredCondition (hwell : policy.WellFormed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed) :
    (policy.declaredCondition known declared).WellNamed :=
  wellNamed_declaredWith hwell hnamed

/--
**The policy's condition with the declarations changes no list.** Where the
store keeps the contract, the policy is well formed, the condition of each
declaration is of stored fields, and each entity that the application's
query matches is an entity of the request of which each declaration holds,
the list of what the store gives for the condition is the list of the
entities that the query matches.
-/
theorem visible_read_declaredCondition (hkeeps : store.Keeps) (hwell : policy.WellFormed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity) :
    policy.visible known.message known.actor
        (store.read entities (policy.declaredCondition known declared)) =
      policy.visible known.message known.actor entities :=
  visible_read hkeeps (wellNamed_declaredCondition hwell hnamed) fun entity hmem hallowed =>
    holds_declaredCondition_of_allowsEntity (hof entity hmem) (hdeclared entity hmem) hallowed

/--
**For a policy that is covered with the declarations, what the store gives
is the list.** Where the policy is covered with the declarations, the store
can test the policy's condition with them and makes that test as this
specification does, and each entity that the application's query matches is
an entity of the request of which each declaration holds, what the store
gives for the condition is already the list.
-/
theorem read_declaredCondition_eq_visible (hcovered : policy.CoveredWith known declared)
    (hfits : (policy.declaredCondition known declared).fits store.abilities = true)
    (hstore : ∀ entity ∈ entities,
      store.test (policy.declaredCondition known declared) entity =
        (policy.declaredCondition known declared).holds entity)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity) :
    store.read entities (policy.declaredCondition known declared) =
      policy.visible known.message known.actor entities := by
  unfold visible
  refine Store.read_eq_filter_of_exact ?_ ?_
  · rw [Store.sent_of_fits hfits]
    exact hstore
  · rw [Store.sent_of_fits hfits]
    intro entity hmem
    show decide (policy.AllowsEntity known.message known.actor entity) = true ↔ _
    rw [decide_eq_true_iff]
    exact allowsEntity_iff_holds_declaredCondition hcovered (hof entity hmem)
      (hdeclared entity hmem)

end Policy

/-! ## A wrong declaration -/

namespace Store

/--
**No condition adds an entity to a list.** Whatever condition a store is
read with, and however the store reads it, the entities that it gives, each
checked, are among the entities that the application's query matches, each
checked, in their order.
-/
theorem filter_read_sublist (store : Store) (entities : List Query) (condition : Condition)
    (check : Query → Bool) :
    ((store.read entities condition).filter check).Sublist (entities.filter check) :=
  List.Sublist.filter check List.filter_sublist

end Store

namespace Policy

/--
The same of the list of one policy: whatever condition the store is read
with, the list of what it gives is among the list of the entities that the
application's query matches, in their order.
-/
theorem visible_read_sublist (policy : Policy) (load actor : Query) (store : Store)
    (entities : List Query) (condition : Condition) :
    (policy.visible load actor (store.read entities condition)).Sublist
      (policy.visible load actor entities) :=
  Store.filter_read_sublist store entities condition _

end Policy

/-! ## A request in a context -/

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy} {user : Actor}
variable {context : Scope} {entityKind : EntityKind} {known : Known} {entity : Query}
variable {limits : Limits} {who : Identification} {entities : List Query} {store : Store}
variable {declared : List Declaration}

/--
**The condition of a request in a context, with the declarations**: the
context's condition, and the condition with the declarations of the pinned
policy of the user's reach, given what the context's condition fixes, with
what is settled folded away.
-/
def declaredConditionIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (user : Actor) (context : Scope) (entityKind : EntityKind) (known : Known)
    (declared : List Declaration) : Condition :=
  ((kinds.withinCondition (dir.withinContext context) entityKind).and
    (((dir.pinnedEntity kinds owned user entityKind).declaredCondition known declared).given
      (kinds.withinCondition (dir.withinContext context) entityKind).fixed)).simplify

/-- With no declaration, it is the condition of the request in the
context. -/
theorem declaredConditionIn_nil :
    dir.declaredConditionIn kinds owned user context entityKind known [] =
      dir.conditionIn kinds owned user context entityKind known := by
  unfold declaredConditionIn conditionIn Policy.declaredCondition Policy.condition
  rw [Policy.declaredWith_nil]

/-- An entity satisfies the condition of a request in a context with the
declarations exactly when it is within the context and satisfies the
condition with the declarations of the pinned policy of the user's reach. -/
theorem holds_declaredConditionIn_iff :
    (dir.declaredConditionIn kinds owned user context entityKind known declared).Holds
        entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ((dir.pinnedEntity kinds owned user entityKind).declaredCondition known
          declared).Holds entity := by
  unfold declaredConditionIn
  rw [Condition.holds_simplify_iff, Condition.holds_and_iff]
  constructor
  · rintro ⟨hwithin, hpolicy⟩
    exact ⟨Kinds.holds_withinCondition_iff.mp hwithin,
      (Condition.holds_given_iff (Condition.holds_fixed hwithin)).mp hpolicy⟩
  · rintro ⟨hwithin, hpolicy⟩
    have hholds := Kinds.holds_withinCondition_iff.mpr hwithin
    exact ⟨hholds, (Condition.holds_given_iff (Condition.holds_fixed hholds)).mpr hpolicy⟩

/--
**The condition of a request in a context with the declarations is sound.**
Each entity of the request that is allowed in the context satisfies it,
where each declaration holds of the entity. The system values say which
chosen kinds the context gives, the facts about the request state no
ownership field, and no scope that an actor is held in gives a kind the id
`*`.
-/
theorem holds_declaredConditionIn_of_allowsEntityIn
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity)
    (hallows : dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor
      entity) :
    (dir.declaredConditionIn kinds owned user context entityKind known declared).Holds
      entity := by
  obtain ⟨hwithin, hpinned⟩ := (allowsEntityIn_iff_pinnedEntity hplaced hfields hstar).mp hallows
  exact holds_declaredConditionIn_iff.mpr
    ⟨hwithin, Policy.holds_declaredCondition_of_allowsEntity hof hdeclared hpinned⟩

/--
**The condition of a request in a context with the declarations is of
stored fields**, where the policy of each actor can be defined, the
configuration is well named, and the condition of each declaration is of
stored fields.
-/
theorem wellNamed_declaredConditionIn (hall : ∀ actor, (owned actor).Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed) :
    (dir.declaredConditionIn kinds owned user context entityKind known declared).WellNamed := by
  unfold declaredConditionIn
  apply Condition.WellNamed.simplify
  rw [Condition.wellNamed_and]
  exact ⟨Kinds.wellNamed_withinCondition hwell,
    (Policy.wellNamed_declaredCondition (definable_pinnedEntity hall hwell).1 hnamed).given _⟩

/--
**The condition of a request in a context with the declarations is exact
where the pinned policy is covered with them.** An entity of the request of
which each declaration holds is allowed in the context exactly when it
satisfies the condition. The pinned policy of the user's reach is covered
with the declarations, the system values say which chosen kinds the context
gives, the facts about the request state no ownership field, and no scope
that an actor is held in gives a kind the id `*`.
-/
theorem allowsEntityIn_iff_holds_declaredConditionIn
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcovered : (dir.pinnedEntity kinds owned user entityKind).CoveredWith known declared)
    (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity) :
    dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor entity ↔
      (dir.declaredConditionIn kinds owned user context entityKind known declared).Holds
        entity := by
  rw [allowsEntityIn_iff_pinnedEntity hplaced hfields hstar, holds_declaredConditionIn_iff,
    Policy.allowsEntity_iff_holds_declaredCondition hcovered hof hdeclared]

/--
**The condition of a request in a context with the declarations changes no
list.** Where the store keeps the contract, the policy of each actor can be
defined, the configuration is well named, the condition of each declaration
is of stored fields, and each entity that the application's query matches
is an entity of the request of which each declaration holds, the list of
what the store gives for the condition is the list of the entities that the
query matches. The system values say which chosen kinds the context gives,
the facts about the request state no ownership field, and no scope that an
actor is held in gives a kind the id `*`.
-/
theorem visibleIn_read_declaredConditionIn (hkeeps : store.Keeps)
    (hall : ∀ actor, (owned actor).Definable) (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity) :
    dir.visibleIn kinds owned user context entityKind known.message known.actor
        (store.read entities
          (dir.declaredConditionIn kinds owned user context entityKind known declared)) =
      dir.visibleIn kinds owned user context entityKind known.message known.actor entities :=
  visibleIn_read hkeeps (wellNamed_declaredConditionIn hall hwell hnamed)
    fun entity hmem hallowed =>
      holds_declaredConditionIn_of_allowsEntityIn hplaced hfields hstar (hof entity hmem)
        (hdeclared entity hmem) hallowed

/--
**The condition with the declarations changes no list with the guard list
and the bounds.** The condition is that of the request in the context with
the declarations, for the policies that are asked with the guard list.
Where the store keeps the contract, the policy of each actor can be
defined, the configuration is well named, the condition of each declaration
is of stored fields, and each entity that the application's query matches
is an entity of the request of which each declaration holds, the list of
what the store gives for the condition is the list of the entities that the
query matches. The system values say which chosen kinds the context gives,
the facts about the request state no ownership field, and no scope that an
actor is held in gives a kind the id `*`.
-/
theorem visibleBounded_read_declaredConditionIn (hkeeps : store.Keeps)
    (hall : ∀ actor, (owned actor).Definable) (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity) :
    dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        (store.read entities
          (dir.declaredConditionIn kinds (dir.guarded limits.guard owned who.user known.message)
            who.user context entityKind known declared)) =
      dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        entities :=
  visibleBounded_read hkeeps
    (wellNamed_declaredConditionIn (fun actor => definable_guarded hall actor) hwell hnamed)
    fun entity hmem hallowed =>
      holds_declaredConditionIn_of_allowsEntityIn hplaced hfields hstar (hof entity hmem)
        (hdeclared entity hmem) hallowed.1

end Directory

/-! ## A helper field -/

/--
**A helper field** that is declared for a kind of entity: its name, the
fields that it is worked out from, and how its value is worked out from the
values of those fields, in their order. Where an entity has no value for
one of the fields, or the working out gives none, no value is worked out
for the entity.
-/
structure Helper where
  /-- The name of the helper field. -/
  name : String
  /-- The fields that the helper is worked out from. -/
  fields : List String
  /-- The value of the helper, from the values of those fields. -/
  token : List Value → Option Value

namespace Helper

variable {helper : Helper} {helpers : List Helper} {clause : Condition} {entity : Query}
variable {token : Value}

/-- The values that an entity has for some fields, in their order, where it
has a value for each. -/
def valuesOf (entity : Query) : List String → Option (List Value)
  | [] => some []
  | field :: rest =>
    match entity (markField field), valuesOf entity rest with
    | some value, some values => some (value :: values)
    | _, _ => none

/-- **The value of a helper for an entity**, as it is worked out from the
entity's own fields. -/
def valueOf (helper : Helper) (entity : Query) : Option Value :=
  (valuesOf entity helper.fields).bind helper.token

/--
**An entity carries a helper** when, where a value is worked out for the
entity, the entity has that value for the helper field.
-/
def Carries (helper : Helper) (entity : Query) : Prop :=
  match helper.valueOf entity with
  | some value => entity (markField helper.name) = some value
  | none => True

/-- Whether an entity carries a helper can be computed. -/
instance decidableCarries (helper : Helper) (entity : Query) :
    Decidable (helper.Carries entity) := by
  unfold Carries
  split <;> infer_instance

/-- The value that a clause fixes for a field, where it fixes one. -/
def fixedFor (clause : Condition) (field : String) : Option Value :=
  (clause.fixed.find? fun pair => decide (pair.1 = field)).map fun pair => pair.2

/-- The values that a clause fixes for some fields, in their order, where
it fixes a value for each. -/
def asked (clause : Condition) : List String → Option (List Value)
  | [] => some []
  | field :: rest =>
    match fixedFor clause field, asked clause rest with
    | some value, some values => some (value :: values)
    | _, _ => none

/--
**The value of a helper that a clause asks for**: the value that is worked
out from the values that the clause fixes for the fields of the helper,
where the clause fixes a value for each and the working out gives one.
-/
def tokenFor (helper : Helper) (clause : Condition) : Option Value :=
  (asked clause helper.fields).bind helper.token

/-- The value that is taken for a field is one that the clause fixes for
it. -/
theorem mem_fixed_of_fixedFor {field : String} {value : Value}
    (hvalue : fixedFor clause field = some value) : (field, value) ∈ clause.fixed := by
  unfold fixedFor at hvalue
  obtain ⟨pair, hfind, rfl⟩ := Option.map_eq_some_iff.mp hvalue
  have hpass := List.find?_some hfind
  have hfield : pair.1 = field := of_decide_eq_true hpass
  subst hfield
  exact List.mem_of_find?_eq_some hfind

/-- An entity that satisfies a clause has, for some fields, the values that
the clause fixes for them. -/
theorem valuesOf_of_asked (hholds : clause.Holds entity) {fields : List String}
    {values : List Value} (hasked : asked clause fields = some values) :
    valuesOf entity fields = some values := by
  induction fields generalizing values with
  | nil => exact hasked
  | cons field rest ih =>
    unfold asked at hasked
    unfold valuesOf
    cases hfixed : fixedFor clause field with
    | none => simp only [hfixed] at hasked; cases hasked
    | some value =>
      cases hrest : asked clause rest with
      | none => simp only [hfixed, hrest] at hasked; cases hasked
      | some others =>
        simp only [hfixed, hrest] at hasked
        rw [Condition.holds_fixed hholds (field, value) (mem_fixed_of_fixedFor hfixed),
          ih hrest]
        exact hasked

/-- For an entity that satisfies a clause, the value that is worked out for
a helper is the value of the helper that the clause asks for, where the
clause asks for one. -/
theorem valueOf_of_tokenFor (hholds : clause.Holds entity)
    (htoken : helper.tokenFor clause = some token) : helper.valueOf entity = some token := by
  unfold tokenFor at htoken
  obtain ⟨values, hasked, hvalue⟩ := Option.bind_eq_some_iff.mp htoken
  unfold valueOf
  rw [valuesOf_of_asked hholds hasked]
  exact hvalue

/--
**An entity that satisfies a clause has the helper's value.** An entity
that carries a helper, and satisfies a clause that asks for a value of the
helper, has that value for the helper field.
-/
theorem holds_equals_of_holds (hcarries : helper.Carries entity) (hholds : clause.Holds entity)
    (htoken : helper.tokenFor clause = some token) :
    (Condition.equals helper.name token).Holds entity := by
  unfold Carries at hcarries
  rw [valueOf_of_tokenFor hholds htoken] at hcarries
  exact Condition.holds_equals_iff.mpr hcarries

/--
**A clause with the pair of a helper**: the clause, and the test that the
helper field has the value that the clause asks for. A clause that asks for
no value of the helper is as it was.
-/
def add (helper : Helper) (clause : Condition) : Condition :=
  match helper.tokenFor clause with
  | some token => clause.and (.equals helper.name token)
  | none => clause

/-- An entity that satisfies a clause with the pair of a helper satisfies
the clause. -/
theorem holds_of_holds_add (hholds : (helper.add clause).Holds entity) :
    clause.Holds entity := by
  unfold add at hholds
  split at hholds
  · exact (Condition.holds_and_iff.mp hholds).1
  · exact hholds

/--
**The pair of a helper changes nothing.** An entity that carries a helper
satisfies a clause with the pair of the helper exactly when it satisfies
the clause.
-/
theorem holds_add_iff (hcarries : helper.Carries entity) :
    (helper.add clause).Holds entity ↔ clause.Holds entity := by
  refine ⟨holds_of_holds_add, fun hholds => ?_⟩
  unfold add
  split
  · rename_i token htoken
    exact Condition.holds_and_iff.mpr ⟨hholds, holds_equals_of_holds hcarries hholds htoken⟩
  · exact hholds

/-- A clause with the pair of a helper fixes the helper field, where the
clause asks for a value of the helper. -/
theorem mem_fixed_add (htoken : helper.tokenFor clause = some token) :
    (helper.name, token) ∈ (helper.add clause).fixed := by
  unfold add
  rw [htoken]
  show (helper.name, token) ∈ clause.fixed ++ [(helper.name, token)]
  exact List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))

/--
**An index of the helper's own can serve the clause.** Where a clause asks
for a value of a helper that a key can hold, an index whose partition key
is the helper field, with no sort key, can serve the clause with the pair
of the helper.
-/
theorem canServe_add {keys : Keys} (htoken : helper.tokenFor clause = some token)
    (hkeyable : keys.keyable token = true) :
    keys.canServe { partition := [helper.name] } (helper.add clause) = true := by
  rw [Keys.canServe_iff]
  refine ⟨by simp, fun field hmem => ?_, fun field hmem => by cases hmem⟩
  rw [List.mem_singleton] at hmem
  subst hmem
  unfold Keys.fixedValue
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨(helper.name, token), mem_fixed_add htoken, by simp [hkeyable]⟩

/-- A clause of stored fields with the pair of a helper is of stored
fields, where the name of the helper is a field name. -/
theorem wellNamed_add (hname : isFieldName helper.name = true) (hnamed : clause.WellNamed) :
    (helper.add clause).WellNamed := by
  unfold add
  split
  · exact Condition.wellNamed_and.mpr ⟨hnamed, Condition.wellNamed_equals.mpr hname⟩
  · exact hnamed

/-- A clause with the pair of each helper of a list, in their order. -/
def addAll (helpers : List Helper) (clause : Condition) : Condition :=
  helpers.foldl (fun clause helper => helper.add clause) clause

/-- An entity that satisfies a clause with the pair of each helper
satisfies the clause. -/
theorem holds_of_holds_addAll (hholds : (addAll helpers clause).Holds entity) :
    clause.Holds entity := by
  induction helpers generalizing clause with
  | nil => exact hholds
  | cons helper rest ih => exact holds_of_holds_add (ih hholds)

/-- An entity that carries each helper satisfies a clause with the pair of
each helper exactly when it satisfies the clause. -/
theorem holds_addAll_iff (hcarries : ∀ helper ∈ helpers, helper.Carries entity) :
    (addAll helpers clause).Holds entity ↔ clause.Holds entity := by
  induction helpers generalizing clause with
  | nil => exact Iff.rfl
  | cons helper rest ih =>
    show (addAll rest (helper.add clause)).Holds entity ↔ _
    rw [ih fun other hmem => hcarries other (List.mem_cons_of_mem _ hmem),
      holds_add_iff (hcarries helper (List.mem_cons_self ..))]

/-- A clause of stored fields with the pair of each helper is of stored
fields, where the name of each helper is a field name. -/
theorem wellNamed_addAll (hnames : ∀ helper ∈ helpers, isFieldName helper.name = true)
    (hnamed : clause.WellNamed) : (addAll helpers clause).WellNamed := by
  induction helpers generalizing clause with
  | nil => exact hnamed
  | cons helper rest ih =>
    exact ih (fun other hmem => hnames other (List.mem_cons_of_mem _ hmem))
      (wellNamed_add (hnames helper (List.mem_cons_self ..)) hnamed)

/--
**A list by key, with the pairs of the helpers.** Where the store keeps the
contract, the name of each helper is a field name, each clause is of stored
fields, every entity of the kind carries each required attribute and each
helper, and the clauses are sound together for a check among the entities,
a list that the store answers for the clauses, each with the pair of each
helper, is the entities of the kind, each checked.
-/
theorem list_addAll_eq_some {keys : Keys} {store : Store} {entities : List Query}
    {clauses : List Condition} {check : Query → Bool} {answer : List Query}
    (hkeeps : store.Keeps)
    (hnames : ∀ helper ∈ helpers, isFieldName helper.name = true)
    (hnamed : ∀ clause ∈ clauses, clause.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hhelpers : ∀ entity ∈ entities, ∀ helper ∈ helpers, helper.Carries entity)
    (hsound : (Condition.any clauses).SoundOn (fun entity => check entity = true) entities)
    (hlist : keys.list store entities (clauses.map (addAll helpers)) check = some answer) :
    answer = entities.filter check := by
  refine Keys.list_eq_some hkeeps ?_ hcarries ?_ hlist
  · intro clause hmem
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hmem
    exact wellNamed_addAll hnames (hnamed original horiginal)
  · intro entity hmem hcheck
    obtain ⟨clause, hclause, hholds⟩ := Condition.holds_any_iff.mp (hsound entity hmem hcheck)
    exact Condition.holds_any_iff.mpr ⟨_, List.mem_map.mpr ⟨clause, hclause, rfl⟩,
      (holds_addAll_iff (hhelpers entity hmem)).mpr hholds⟩

end Helper

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy} {user : Actor}
variable {context : Scope} {entityKind : EntityKind} {known : Known}
variable {entities : List Query} {store : Store} {declared : List Declaration}

/--
**A list by key in a context, with the declarations and the helpers.**
Where the store keeps the contract, the policy of each actor can be
defined, the configuration is well named, the condition of each declaration
is of stored fields, the name of each helper is a field name, every entity
of the kind carries each required attribute and each helper, and each
entity of the kind is an entity of the request of which each declaration
holds, a list that the store answers for the parts of the condition with
the declarations, each with the pair of each helper, is the list of the
entities of the kind. The system values say which chosen kinds the context
gives, the facts about the request state no ownership field, and no scope
that an actor is held in gives a kind the id `*`.
-/
theorem list_declaredConditionIn_eq_some {keys : Keys} {helpers : List Helper}
    {answer : List Query} (hkeeps : store.Keeps)
    (hall : ∀ actor, (owned actor).Definable) (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed)
    (hnames : ∀ helper ∈ helpers, isFieldName helper.name = true)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hhelpers : ∀ entity ∈ entities, ∀ helper ∈ helpers, helper.Carries entity)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity)
    (hlist : keys.list store entities
      ((dir.declaredConditionIn kinds owned user context entityKind known declared).parts.map
        (Helper.addAll helpers))
      (fun entity => decide (dir.AllowsEntityIn kinds owned user context entityKind
        known.message known.actor entity)) = some answer) :
    answer =
      dir.visibleIn kinds owned user context entityKind known.message known.actor entities :=
  Helper.list_addAll_eq_some hkeeps hnames
    (fun _ hpart => (wellNamed_declaredConditionIn hall hwell hnamed).of_mem_parts hpart)
    hcarries hhelpers
    (Condition.SoundOn.parts fun entity hmem hcheck =>
      holds_declaredConditionIn_of_allowsEntityIn hplaced hfields hstar (hof entity hmem)
        (hdeclared entity hmem) (of_decide_eq_true hcheck))
    hlist

end Directory

end SenecaAccess
