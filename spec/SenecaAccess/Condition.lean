import SenecaAccess.Reads

/-!
# The store and conditions

The plain check of a list reads every entity that the application's query
matches, and checks each. A store can be sent a **condition** with the
query, so that it reads fewer. A condition is a test of one entity. It has
eight forms: every entity satisfies it, no entity does, a field equals a
value, a field is one of some values, a field has a value, and "and", "or"
and "not" of conditions (`Condition`, `Condition.Holds`). A condition names
a field by any text. It is a condition **of stored fields** when each field
that it names is a field name by the grammar of keys
(`Condition.WellNamed`). Such a condition tests the fields of the entity
that is checked, and no field of a record that is passed with it.

A condition is **sound** for a check when every entity that the check allows
satisfies it, and **exact** when the entities that satisfy it are those that
the check allows (`Condition.Sound`, `Condition.Exact`). Each is stated as
well among the entities that the application's query matches
(`Condition.SoundOn`, `Condition.ExactOn`).

A **store** declares what it can test: "one of", "or" and "not"
(`Abilities`). It has its own reading of a condition (`Store`). A condition
that the store cannot test is made weaker before it is sent
(`Condition.weaken`, `Store.sent`). The weaker condition is one that the
store can test (`Condition.fits_weaken`), and every entity that satisfies
the condition satisfies it (`Condition.weaken_weaker`), so it is still sound
(`Condition.Sound.weaken`). A condition that the store can test is sent as
it is (`Store.sent_of_fits`). What is sent is not always the strongest
condition that the store can test: `SenecaAccess/ConditionExamples.lean` has
two that are weaker than they need be.

A store **keeps the contract** when, for every condition of stored fields
that it can test, it gives every entity that satisfies the condition as this
specification reads it. It may give more (`Store.Keeps`). Nothing is asked
of it for a condition that names what is no field of the entity. The theorem
that every method for a list rests on: where the store keeps the contract,
and the condition is of stored fields and is sound, the entities that the
store gives, each checked, are the list that the plain check gives
(`Store.filter_read`). The final check is never skipped, so a condition that
is sound and not exact costs time and changes no list. It is stated for the
list of one policy, for a list in a context, and for a list with the guard
list and the bounds (`Policy.visible_read`, `Directory.visibleIn_read`,
`Directory.visibleBounded_read`).

The theorem does not turn on how a condition is made weaker: any condition
of stored fields that the store can test and that is sound changes no list
(`Store.filter_test`). Two other ways to send a condition are stated, each
with that theorem. A condition can be sent in parts, one read for each part
(`Condition.parts`, `Store.filter_readParts`). A store can be sent what
every part of the condition asks (`Condition.shared`,
`Condition.shared_weaker`, `Store.filter_read_shared`). Of a third way the
conditions alone are stated: those that differ in the value of one field
alone are one condition, with "one of" for the field
(`Condition.holds_any_and_equals_iff`).

What it takes to keep the contract is stated for a store that makes "and",
"or" and "not" as this specification does, and has its own three tests of a
field (`Tests`, `Store.ofTests`). Where none of the three is stricter than
the specification's for a field name, and the store declares no "not", it
keeps the contract (`Store.keeps_ofTests`): a looser test only gives more.
Under "not" a looser test takes out an entity that the specification leaves
in. A store of that shape that declares "not" and keeps the contract makes
its test of equality, and its test that a field has a value, exactly as the
specification does for a field name (`Store.equals_exact_of_keeps`,
`Store.present_exact_of_keeps`). Where it declares "one of" as well, it
keeps the contract exactly when each of its three tests is exactly the
specification's for a field name (`Store.keeps_ofTests_iff_exact`). A store
in which a field with no value fails every test, "not" of one included, is
outside that shape, and no reading of it is stated. What is proved for it is
of conditions alone: "has no value, or is not" is "not", as this
specification reads the two (`Condition.holds_not_equals_iff`,
`Condition.holds_not_oneOf_iff`).

A store's reading is taken here as a test of the entity as this
specification reads it. A stored item can hold more, and a store's own test
can turn on that. One theorem is stated for such a store, of one read with
one condition: where the store gives each item whose entity satisfies a
sound condition, the entities of the items that it gives, each checked, are
the list (`filter_map_filter_of_gives`).

The first condition is the context's. For each kind that the context names
and the kind of entity carries, the ownership field equals the context's id
(`Kinds.withinCondition`). An entity satisfies it exactly when it is within
the context (`Kinds.holds_withinCondition_iff`), so it is sound for a
request in that context (`Directory.sound_withinCondition`). In a
configuration that is well named it is a condition of stored fields
(`Kinds.wellNamed_withinCondition`).

The theorems are of entities as the rule reads them, and the rule tests no
name. An entity that a store does not give is never checked, so a name that
would make the check of it an error is never found. Parity with a check that
tests names is for a store in which every entity is well named.
-/

namespace SenecaAccess

open Patrun

/--
**A condition**: a test on the stored fields of one entity.
-/
inductive Condition where
  /-- Every entity satisfies it. -/
  | always
  /-- No entity satisfies it. -/
  | never
  /-- The field has this value. -/
  | equals (field : String) (value : Value)
  /-- The field has one of these values. -/
  | oneOf (field : String) (values : List Value)
  /-- The field has a value. -/
  | present (field : String)
  /-- Both hold. -/
  | and (first second : Condition)
  /-- One of the two holds. -/
  | or (first second : Condition)
  /-- The condition does not hold. -/
  | not (inner : Condition)
deriving DecidableEq, Repr

namespace Condition

variable {condition first second weak strong : Condition} {entity other : Query}
variable {field : String} {value : Value} {values : List Value}

/--
Whether an entity satisfies a condition, computed. A test on a field that
has no value fails, and "not" of that test passes. A value of one type is
never equal to a value of another.
-/
def holds (entity : Query) : Condition → Bool
  | always => true
  | never => false
  | equals field value => decide (entity (markField field) = some value)
  | oneOf field values =>
    match entity (markField field) with
    | some value => decide (value ∈ values)
    | none => false
  | present field => (entity (markField field)).isSome
  | and first second => first.holds entity && second.holds entity
  | or first second => first.holds entity || second.holds entity
  | not inner => !inner.holds entity

/-- **An entity satisfies a condition.** -/
def Holds (condition : Condition) (entity : Query) : Prop :=
  condition.holds entity = true

/-- Whether an entity satisfies a condition can be computed. -/
instance decidableHolds (condition : Condition) (entity : Query) :
    Decidable (condition.Holds entity) :=
  inferInstanceAs (Decidable (condition.holds entity = true))

/-- Every entity satisfies `always`. -/
theorem holds_always : always.Holds entity := rfl

/-- No entity satisfies `never`. -/
theorem not_holds_never : ¬ never.Holds entity := by
  intro h
  cases h

/-- An entity satisfies "the field has this value" exactly when it has. -/
theorem holds_equals_iff :
    (equals field value).Holds entity ↔ entity (markField field) = some value := by
  unfold Holds holds
  exact decide_eq_true_iff

/-- An entity satisfies "the field has one of these values" exactly when
the field has a value, and the value is one of them. -/
theorem holds_oneOf_iff :
    (oneOf field values).Holds entity ↔
      ∃ value ∈ values, entity (markField field) = some value := by
  unfold Holds holds
  cases hfield : entity (markField field) with
  | none => simp
  | some found => simp

/-- An entity satisfies "the field has a value" exactly when it has one. -/
theorem holds_present_iff :
    (present field).Holds entity ↔ ∃ value, entity (markField field) = some value := by
  unfold Holds holds
  exact Option.isSome_iff_exists

/-- An entity satisfies "and" exactly when it satisfies both. -/
theorem holds_and_iff :
    (first.and second).Holds entity ↔ first.Holds entity ∧ second.Holds entity := by
  unfold Holds
  show (first.holds entity && second.holds entity) = true ↔ _
  rw [Bool.and_eq_true]

/-- An entity satisfies "or" exactly when it satisfies one of the two. -/
theorem holds_or_iff :
    (first.or second).Holds entity ↔ first.Holds entity ∨ second.Holds entity := by
  unfold Holds
  show (first.holds entity || second.holds entity) = true ↔ _
  rw [Bool.or_eq_true]

/-- An entity satisfies "not" exactly when it does not satisfy what is
negated. -/
theorem holds_not_iff : (not condition).Holds entity ↔ ¬ condition.Holds entity := by
  unfold Holds
  show (!condition.holds entity) = true ↔ _
  cases condition.holds entity <;> simp

/-- The fields that a condition tests. -/
def fields : Condition → List String
  | always => []
  | never => []
  | equals field _ => [field]
  | oneOf field _ => [field]
  | present field => [field]
  | and first second => first.fields ++ second.fields
  | or first second => first.fields ++ second.fields
  | not inner => inner.fields

/-- **A condition reads an entity at the fields that it tests, and at
nothing else.** Two entities that agree on those fields satisfy it alike. -/
theorem holds_congr
    (hsame : ∀ field ∈ condition.fields, entity (markField field) = other (markField field)) :
    condition.holds entity = condition.holds other := by
  induction condition with
  | always => rfl
  | never => rfl
  | equals field value =>
    show decide _ = decide _
    rw [hsame field (by simp [fields])]
  | oneOf field values =>
    show (match entity (markField field) with
      | some value => decide (value ∈ values)
      | none => false) = _
    rw [hsame field (by simp [fields])]
    rfl
  | present field =>
    show (entity (markField field)).isSome = _
    rw [hsame field (by simp [fields])]
    rfl
  | and first second ihFirst ihSecond =>
    show (first.holds entity && second.holds entity) = _
    rw [ihFirst fun field hmem => hsame field (List.mem_append.mpr (.inl hmem)),
      ihSecond fun field hmem => hsame field (List.mem_append.mpr (.inr hmem))]
    rfl
  | or first second ihFirst ihSecond =>
    show (first.holds entity || second.holds entity) = _
    rw [ihFirst fun field hmem => hsame field (List.mem_append.mpr (.inl hmem)),
      ihSecond fun field hmem => hsame field (List.mem_append.mpr (.inr hmem))]
    rfl
  | not inner ih =>
    show (!inner.holds entity) = _
    rw [ih hsame]
    rfl

/-- Every condition of a list holds. The empty list is `always`. -/
def all : List Condition → Condition
  | [] => always
  | head :: rest => and head (all rest)

/-- Some condition of a list holds. The empty list is `never`. -/
def any : List Condition → Condition
  | [] => never
  | head :: rest => or head (any rest)

/--
**A condition of stored fields.** Each field that the condition tests is a
field name by the grammar of keys. So it is a field of the entity that is
checked, and no field of a record that is passed with the entity.
-/
def WellNamed (condition : Condition) : Prop :=
  ∀ field ∈ condition.fields, isFieldName field = true

/-- Whether a condition is of stored fields can be computed. -/
instance decidableWellNamed (condition : Condition) : Decidable condition.WellNamed := by
  unfold WellNamed
  infer_instance

/-- A test of one field is of stored fields exactly when the field is a
field name. -/
theorem wellNamed_equals : (equals field value).WellNamed ↔ isFieldName field = true := by
  simp [WellNamed, fields]

/-- The same of "one of". -/
theorem wellNamed_oneOf : (oneOf field values).WellNamed ↔ isFieldName field = true := by
  simp [WellNamed, fields]

/-- The same of "has a value". -/
theorem wellNamed_present : (present field).WellNamed ↔ isFieldName field = true := by
  simp [WellNamed, fields]

/-- An "and" is of stored fields exactly when its two sides are. -/
theorem wellNamed_and :
    (first.and second).WellNamed ↔ first.WellNamed ∧ second.WellNamed := by
  unfold WellNamed
  show (∀ field ∈ first.fields ++ second.fields, _) ↔ _
  constructor
  · intro hall
    exact ⟨fun field hmem => hall field (List.mem_append.mpr (.inl hmem)),
      fun field hmem => hall field (List.mem_append.mpr (.inr hmem))⟩
  · rintro ⟨hfirst, hsecond⟩ field hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hfirst field hmem
    · exact hsecond field hmem

/-- An "or" is of stored fields exactly when its two sides are. -/
theorem wellNamed_or :
    (first.or second).WellNamed ↔ first.WellNamed ∧ second.WellNamed :=
  wellNamed_and (first := first) (second := second)

/-- An "and" of a list is of stored fields exactly when each condition of
the list is. -/
theorem wellNamed_all {conditions : List Condition} :
    (all conditions).WellNamed ↔ ∀ condition ∈ conditions, condition.WellNamed := by
  induction conditions with
  | nil => simp [all, WellNamed, fields]
  | cons head rest ih =>
    show (head.and (all rest)).WellNamed ↔ _
    rw [wellNamed_and, ih]
    constructor
    · rintro ⟨hhead, hrest⟩ condition hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hhead
      · exact hrest condition hmem
    · intro hall
      exact ⟨hall head (List.mem_cons_self ..),
        fun condition hmem => hall condition (List.mem_cons_of_mem _ hmem)⟩

/-- An "or" of a list is of stored fields exactly when each condition of
the list is. -/
theorem wellNamed_any {conditions : List Condition} :
    (any conditions).WellNamed ↔ ∀ condition ∈ conditions, condition.WellNamed := by
  induction conditions with
  | nil => simp [any, WellNamed, fields]
  | cons head rest ih =>
    show (head.or (any rest)).WellNamed ↔ _
    rw [wellNamed_or, ih]
    constructor
    · rintro ⟨hhead, hrest⟩ condition hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hhead
      · exact hrest condition hmem
    · intro hall
      exact ⟨hall head (List.mem_cons_self ..),
        fun condition hmem => hall condition (List.mem_cons_of_mem _ hmem)⟩

/-- An entity satisfies `all` of a list exactly when it satisfies each
condition of the list. -/
theorem holds_all_iff {conditions : List Condition} :
    (all conditions).Holds entity ↔ ∀ condition ∈ conditions, condition.Holds entity := by
  induction conditions with
  | nil => simp [all, holds_always]
  | cons head rest ih =>
    show (head.and (all rest)).Holds entity ↔ _
    rw [holds_and_iff, ih]
    simp

/-- An entity satisfies `any` of a list exactly when it satisfies some
condition of the list. -/
theorem holds_any_iff {conditions : List Condition} :
    (any conditions).Holds entity ↔ ∃ condition ∈ conditions, condition.Holds entity := by
  induction conditions with
  | nil => simp [any, not_holds_never]
  | cons head rest ih =>
    show (head.or (any rest)).Holds entity ↔ _
    rw [holds_or_iff, ih]
    simp

/-- An "or" of equalities on one field is "one of". -/
theorem holds_any_equals_iff :
    (any (values.map (equals field))).Holds entity ↔ (oneOf field values).Holds entity := by
  rw [holds_any_iff, holds_oneOf_iff]
  constructor
  · rintro ⟨condition, hmem, hholds⟩
    obtain ⟨value, hvalue, rfl⟩ := List.mem_map.mp hmem
    exact ⟨value, hvalue, holds_equals_iff.mp hholds⟩
  · rintro ⟨value, hvalue, hfield⟩
    exact ⟨equals field value, List.mem_map.mpr ⟨value, hvalue, rfl⟩,
      holds_equals_iff.mpr hfield⟩

/-- **Conditions that differ in the value of one field alone are one
condition**: what they share, and "one of" for the field. -/
theorem holds_any_and_equals_iff {common : Condition} :
    (any (values.map fun value => and common (equals field value))).Holds entity ↔
      (and common (oneOf field values)).Holds entity := by
  rw [holds_any_iff, holds_and_iff, holds_oneOf_iff]
  constructor
  · rintro ⟨condition, hmem, hholds⟩
    obtain ⟨value, hvalue, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hcommon, hequals⟩ := holds_and_iff.mp hholds
    exact ⟨hcommon, value, hvalue, holds_equals_iff.mp hequals⟩
  · rintro ⟨hcommon, value, hvalue, hfield⟩
    exact ⟨and common (equals field value), List.mem_map.mpr ⟨value, hvalue, rfl⟩,
      holds_and_iff.mpr ⟨hcommon, holds_equals_iff.mpr hfield⟩⟩

/-- "Not equal" is "has no value, or is not equal": an entity satisfies the
one exactly when it satisfies the other. -/
theorem holds_not_equals_iff :
    (not (equals field value)).Holds entity ↔
      (or (not (present field)) (not (equals field value))).Holds entity := by
  rw [holds_or_iff]
  constructor
  · exact .inr
  · rintro (hmissing | hnot)
    · rw [holds_not_iff, holds_present_iff] at hmissing
      rw [holds_not_iff, holds_equals_iff]
      exact fun hvalue => hmissing ⟨value, hvalue⟩
    · exact hnot

/-- "Not one of" is "has no value, or is not one of", in the same way. -/
theorem holds_not_oneOf_iff :
    (not (oneOf field values)).Holds entity ↔
      (or (not (present field)) (not (oneOf field values))).Holds entity := by
  rw [holds_or_iff]
  constructor
  · exact .inr
  · rintro (hmissing | hnot)
    · rw [holds_not_iff, holds_present_iff] at hmissing
      rw [holds_not_iff, holds_oneOf_iff]
      rintro ⟨value, _, hvalue⟩
      exact hmissing ⟨value, hvalue⟩
    · exact hnot

/-! ## Sound and exact -/

variable {allowed more : Query → Prop} {entities : List Query}

/-- **A sound condition.** Every entity that the check allows satisfies
it. -/
def Sound (condition : Condition) (allowed : Query → Prop) : Prop :=
  ∀ entity, allowed entity → condition.Holds entity

/-- A condition that is sound among some entities: each of them that the
check allows satisfies it. -/
def SoundOn (condition : Condition) (allowed : Query → Prop) (entities : List Query) : Prop :=
  ∀ entity ∈ entities, allowed entity → condition.Holds entity

/--
**An exact condition.** The entities that satisfy it are those that the
check allows.
-/
def Exact (condition : Condition) (allowed : Query → Prop) : Prop :=
  ∀ entity, allowed entity ↔ condition.Holds entity

/-- A condition that is exact among some entities: each of them satisfies
it exactly when the check allows it. -/
def ExactOn (condition : Condition) (allowed : Query → Prop) (entities : List Query) : Prop :=
  ∀ entity ∈ entities, allowed entity ↔ condition.Holds entity

/-- Whether a condition is sound among some entities can be computed, where
the check can. -/
instance decidableSoundOn (condition : Condition) (allowed : Query → Prop)
    [DecidablePred allowed] (entities : List Query) :
    Decidable (condition.SoundOn allowed entities) :=
  inferInstanceAs (Decidable (∀ entity ∈ entities, allowed entity → condition.Holds entity))

/-- Whether a condition is exact among some entities can be computed, where
the check can. -/
instance decidableExactOn (condition : Condition) (allowed : Query → Prop)
    [DecidablePred allowed] (entities : List Query) :
    Decidable (condition.ExactOn allowed entities) :=
  inferInstanceAs (Decidable (∀ entity ∈ entities, allowed entity ↔ condition.Holds entity))

/-- A sound condition is sound among any entities. -/
theorem Sound.soundOn (hsound : condition.Sound allowed) (entities : List Query) :
    condition.SoundOn allowed entities :=
  fun entity _ => hsound entity

/-- An exact condition is sound. -/
theorem Exact.sound (hexact : condition.Exact allowed) : condition.Sound allowed :=
  fun entity => (hexact entity).mp

/-- An exact condition is exact among any entities. -/
theorem Exact.exactOn (hexact : condition.Exact allowed) (entities : List Query) :
    condition.ExactOn allowed entities :=
  fun entity _ => hexact entity

/-- A condition that is exact among some entities is sound among them. -/
theorem ExactOn.soundOn (hexact : condition.ExactOn allowed entities) :
    condition.SoundOn allowed entities :=
  fun entity hmem => (hexact entity hmem).mp

/-- `always` is sound for every check. -/
theorem sound_always : always.Sound allowed :=
  fun _ _ => holds_always

/-- A condition that is sound for a check is sound for a check that allows
no more. -/
theorem Sound.of_less (hsound : condition.Sound more)
    (hless : ∀ entity, allowed entity → more entity) : condition.Sound allowed :=
  fun entity hallowed => hsound entity (hless entity hallowed)

/-- Two conditions that are each sound for a check are sound together. -/
theorem Sound.and (hfirst : first.Sound allowed) (hsecond : second.Sound allowed) :
    (first.and second).Sound allowed :=
  fun entity hallowed => holds_and_iff.mpr ⟨hfirst entity hallowed, hsecond entity hallowed⟩

/-! ## Weaker conditions -/

/-- One condition is **weaker** than another when every entity that
satisfies the other satisfies it. -/
def Weaker (weak strong : Condition) : Prop :=
  ∀ entity, strong.Holds entity → weak.Holds entity

/-- **A condition that is weaker than a sound one is sound.** -/
theorem Sound.weaker (hsound : strong.Sound allowed) (hweaker : weak.Weaker strong) :
    weak.Sound allowed :=
  fun entity hallowed => hweaker entity (hsound entity hallowed)

/-- A condition that is weaker than one that is sound among some entities
is sound among them. -/
theorem SoundOn.weaker (hsound : strong.SoundOn allowed entities)
    (hweaker : weak.Weaker strong) : weak.SoundOn allowed entities :=
  fun entity hmem hallowed => hweaker entity (hsound entity hmem hallowed)

/-- A condition is weaker than an "or" of a list exactly when it is weaker
than each condition of the list. -/
theorem weaker_any_iff {conditions : List Condition} :
    weak.Weaker (any conditions) ↔ ∀ condition ∈ conditions, weak.Weaker condition := by
  constructor
  · intro hweaker condition hmem entity hholds
    exact hweaker entity (holds_any_iff.mpr ⟨condition, hmem, hholds⟩)
  · intro hall entity hholds
    obtain ⟨condition, hmem, hcondition⟩ := holds_any_iff.mp hholds
    exact hall condition hmem entity hcondition

end Condition

/--
**What a store declares that it can test**: "one of", "or" and "not". Every
store tests that a field has a value, that it has a given value, and "and".
-/
structure Abilities where
  /-- The store tests that a field has one of some values. -/
  oneOf : Bool := true
  /-- The store tests "or". -/
  or : Bool := true
  /-- The store tests "not". -/
  not : Bool := true
deriving DecidableEq, Repr

namespace Condition

variable {condition : Condition} {entity : Query} {abilities : Abilities}
variable {allowed : Query → Prop} {field : String} {values : List Value}

/-- Whether a store with some abilities can test a condition. -/
def fits (abilities : Abilities) : Condition → Bool
  | always => true
  | never => true
  | equals _ _ => true
  | oneOf _ _ => abilities.oneOf
  | present _ => true
  | and first second => first.fits abilities && second.fits abilities
  | or first second => abilities.or && first.fits abilities && second.fits abilities
  | not inner => abilities.not && inner.fits abilities

/--
A condition made into one that a store can test. With `up` it is made
weaker, and without it stronger: under "not" the two change places. A part
that the store cannot test becomes `always` where the condition is made
weaker, and `never` where it is made stronger. "One of" becomes an "or" of
equalities where the store tests "or" and not "one of", and "the field has
a value" where it tests neither and the condition is made weaker.
-/
def adapt (abilities : Abilities) : Bool → Condition → Condition
  | _, always => always
  | _, never => never
  | _, equals field value => equals field value
  | up, oneOf field values =>
    if abilities.oneOf then oneOf field values
    else if abilities.or then any (values.map (equals field))
    else if up then present field else never
  | _, present field => present field
  | up, and first second => and (adapt abilities up first) (adapt abilities up second)
  | up, or first second =>
    if abilities.or then or (adapt abilities up first) (adapt abilities up second)
    else if up then always else never
  | up, not inner =>
    if abilities.not then not (adapt abilities (!up) inner)
    else if up then always else never

/--
**The weaker condition that is sent to a store.** It leaves out what the
store cannot test.
-/
def weaken (abilities : Abilities) (condition : Condition) : Condition :=
  adapt abilities true condition

/-- A store that tests "or" can test an "or" of equalities. -/
theorem fits_any_equals (hor : abilities.or = true) :
    (any (values.map (equals field))).fits abilities = true := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
    show (abilities.or && true && (any (rest.map (equals field))).fits abilities) = true
    rw [hor, ih]
    rfl

/-- What `adapt` gives with `up` is weaker than the condition, and what it
gives without `up` is stronger. -/
theorem adapt_spec (abilities : Abilities) (condition : Condition) :
    (∀ entity, condition.Holds entity → (adapt abilities true condition).Holds entity) ∧
      ∀ entity, (adapt abilities false condition).Holds entity → condition.Holds entity := by
  induction condition with
  | always => exact ⟨fun _ h => h, fun _ h => h⟩
  | never => exact ⟨fun _ h => h, fun _ h => h⟩
  | equals field value => exact ⟨fun _ h => h, fun _ h => h⟩
  | oneOf field values =>
    unfold adapt
    by_cases hone : abilities.oneOf = true
    · simp only [hone, ↓reduceIte]
      exact ⟨fun _ h => h, fun _ h => h⟩
    · by_cases hor : abilities.or = true
      · simp only [hone, hor, ↓reduceIte]
        exact ⟨fun _ h => holds_any_equals_iff.mpr h, fun _ h => holds_any_equals_iff.mp h⟩
      · simp only [hone, hor, ↓reduceIte]
        refine ⟨fun entity h => ?_, fun _ h => absurd h not_holds_never⟩
        obtain ⟨value, _, hfield⟩ := holds_oneOf_iff.mp h
        exact holds_present_iff.mpr ⟨value, hfield⟩
  | present field => exact ⟨fun _ h => h, fun _ h => h⟩
  | and first second ihFirst ihSecond =>
    constructor
    · intro entity h
      obtain ⟨hfirst, hsecond⟩ := holds_and_iff.mp h
      exact holds_and_iff.mpr ⟨ihFirst.1 entity hfirst, ihSecond.1 entity hsecond⟩
    · intro entity h
      obtain ⟨hfirst, hsecond⟩ := holds_and_iff.mp h
      exact holds_and_iff.mpr ⟨ihFirst.2 entity hfirst, ihSecond.2 entity hsecond⟩
  | or first second ihFirst ihSecond =>
    unfold adapt
    by_cases hor : abilities.or = true
    · simp only [hor, ↓reduceIte]
      constructor
      · intro entity h
        rcases holds_or_iff.mp h with h | h
        · exact holds_or_iff.mpr (.inl (ihFirst.1 entity h))
        · exact holds_or_iff.mpr (.inr (ihSecond.1 entity h))
      · intro entity h
        rcases holds_or_iff.mp h with h | h
        · exact holds_or_iff.mpr (.inl (ihFirst.2 entity h))
        · exact holds_or_iff.mpr (.inr (ihSecond.2 entity h))
    · simp only [hor, ↓reduceIte]
      exact ⟨fun _ _ => holds_always, fun _ h => absurd h not_holds_never⟩
  | not inner ih =>
    unfold adapt
    by_cases hnot : abilities.not = true
    · simp only [hnot, ↓reduceIte]
      constructor
      · intro entity h
        exact holds_not_iff.mpr fun hadapted => holds_not_iff.mp h (ih.2 entity hadapted)
      · intro entity h
        exact holds_not_iff.mpr fun hinner => holds_not_iff.mp h (ih.1 entity hinner)
    · simp only [hnot, ↓reduceIte]
      exact ⟨fun _ _ => holds_always, fun _ h => absurd h not_holds_never⟩

/-- **The condition that is sent is weaker**: every entity that satisfies
the condition satisfies it. -/
theorem weaken_weaker (abilities : Abilities) (condition : Condition) :
    (condition.weaken abilities).Weaker condition :=
  (adapt_spec abilities condition).1

/-- **A sound condition is still sound when it is made weaker for a
store.** -/
theorem Sound.weaken (hsound : condition.Sound allowed) (abilities : Abilities) :
    (condition.weaken abilities).Sound allowed :=
  hsound.weaker (weaken_weaker abilities condition)

/-- What `adapt` gives is a condition that the store can test. -/
theorem fits_adapt (abilities : Abilities) (up : Bool) (condition : Condition) :
    (adapt abilities up condition).fits abilities = true := by
  induction condition generalizing up with
  | always => rfl
  | never => rfl
  | equals field value => rfl
  | oneOf field values =>
    unfold adapt
    by_cases hone : abilities.oneOf = true
    · simp only [hone, ↓reduceIte]
      exact hone
    · by_cases hor : abilities.or = true
      · simp only [hone, hor, ↓reduceIte]
        exact fits_any_equals hor
      · simp only [hone, hor]
        cases up <;> rfl
  | present field => rfl
  | and first second ihFirst ihSecond =>
    show ((adapt abilities up first).fits abilities &&
      (adapt abilities up second).fits abilities) = true
    rw [ihFirst up, ihSecond up]
    rfl
  | or first second ihFirst ihSecond =>
    unfold adapt
    by_cases hor : abilities.or = true
    · simp only [hor, ↓reduceIte]
      show (abilities.or && (adapt abilities up first).fits abilities &&
        (adapt abilities up second).fits abilities) = true
      rw [hor, ihFirst up, ihSecond up]
      rfl
    · simp only [hor]
      cases up <;> rfl
  | not inner ih =>
    unfold adapt
    by_cases hnot : abilities.not = true
    · simp only [hnot, ↓reduceIte]
      show (abilities.not && (adapt abilities (!up) inner).fits abilities) = true
      rw [hnot, ih (!up)]
      rfl
    · simp only [hnot]
      cases up <;> rfl

/-- **The condition that is sent is one that the store can test.** -/
theorem fits_weaken (abilities : Abilities) (condition : Condition) :
    (condition.weaken abilities).fits abilities = true :=
  fits_adapt abilities true condition

/-- **A condition that the store can test is sent as it is.** -/
theorem adapt_of_fits (up : Bool) (hfits : condition.fits abilities = true) :
    adapt abilities up condition = condition := by
  induction condition generalizing up with
  | always => rfl
  | never => rfl
  | equals field value => rfl
  | oneOf field values =>
    have hone : abilities.oneOf = true := hfits
    unfold adapt
    simp only [hone, ↓reduceIte]
  | present field => rfl
  | and first second ihFirst ihSecond =>
    have hboth : (first.fits abilities && second.fits abilities) = true := hfits
    obtain ⟨hfirst, hsecond⟩ := Bool.and_eq_true_iff.mp hboth
    show and (adapt abilities up first) (adapt abilities up second) = _
    rw [ihFirst up hfirst, ihSecond up hsecond]
  | or first second ihFirst ihSecond =>
    have hboth : (abilities.or && first.fits abilities && second.fits abilities) = true := hfits
    obtain ⟨hleft, hsecond⟩ := Bool.and_eq_true_iff.mp hboth
    obtain ⟨hor, hfirst⟩ := Bool.and_eq_true_iff.mp hleft
    unfold adapt
    simp only [hor, ↓reduceIte]
    rw [ihFirst up hfirst, ihSecond up hsecond]
  | not inner ih =>
    have hboth : (abilities.not && inner.fits abilities) = true := hfits
    obtain ⟨hnot, hinner⟩ := Bool.and_eq_true_iff.mp hboth
    unfold adapt
    simp only [hnot, ↓reduceIte]
    rw [ih (!up) hinner]

/-- The weaker condition of one that the store can test is the condition. -/
theorem weaken_of_fits (hfits : condition.fits abilities = true) :
    condition.weaken abilities = condition :=
  adapt_of_fits true hfits

/-- An "or" of equalities on one field names that field alone. -/
theorem fields_any_equals {name : String}
    (hmem : name ∈ (any (values.map (equals field))).fields) : name = field := by
  induction values with
  | nil => cases hmem
  | cons head rest ih =>
    have hsplit : name ∈ [field] ++ (any (rest.map (equals field))).fields := hmem
    rcases List.mem_append.mp hsplit with hhead | hrest
    · exact List.mem_singleton.mp hhead
    · exact ih hrest

/-- A condition that is made into one that a store can test names no field
that the condition does not. -/
theorem fields_adapt_subset (abilities : Abilities) (up : Bool) (condition : Condition)
    {name : String} (hmem : name ∈ (adapt abilities up condition).fields) :
    name ∈ condition.fields := by
  induction condition generalizing up with
  | always => exact hmem
  | never => exact hmem
  | equals field value => exact hmem
  | oneOf field values =>
    show name ∈ [field]
    unfold adapt at hmem
    split at hmem
    · exact hmem
    · split at hmem
      · exact List.mem_singleton.mpr (fields_any_equals hmem)
      · split at hmem
        · exact hmem
        · cases hmem
  | present field => exact hmem
  | and first second ihFirst ihSecond =>
    have hsplit : name ∈ (adapt abilities up first).fields ++ (adapt abilities up second).fields :=
      hmem
    rcases List.mem_append.mp hsplit with hfirst | hsecond
    · exact List.mem_append.mpr (.inl (ihFirst up hfirst))
    · exact List.mem_append.mpr (.inr (ihSecond up hsecond))
  | or first second ihFirst ihSecond =>
    unfold adapt at hmem
    split at hmem
    · have hsplit : name ∈ (adapt abilities up first).fields ++
          (adapt abilities up second).fields := hmem
      rcases List.mem_append.mp hsplit with hfirst | hsecond
      · exact List.mem_append.mpr (.inl (ihFirst up hfirst))
      · exact List.mem_append.mpr (.inr (ihSecond up hsecond))
    · split at hmem <;> cases hmem
  | not inner ih =>
    unfold adapt at hmem
    split at hmem
    · exact ih (!up) hmem
    · split at hmem <;> cases hmem

/-- **The condition that is sent is of stored fields where the condition
is.** -/
theorem WellNamed.weaken (hnamed : condition.WellNamed) (abilities : Abilities) :
    (condition.weaken abilities).WellNamed :=
  fun field hmem => hnamed field (fields_adapt_subset abilities true condition hmem)

/--
**The parts of a condition**, each to be read on its own. An "or" at the
top of a condition gives the parts of its two sides. An "and" at the top
gives each part of its first side with each part of its second. The
condition that no entity satisfies has no part: nothing is read for it.
-/
def parts : Condition → List Condition
  | or first second => parts first ++ parts second
  | and first second =>
    (parts first).flatMap fun left => (parts second).map fun right => and left right
  | never => []
  | condition => [condition]

/-- An entity satisfies a condition exactly when it satisfies one of its
parts. -/
theorem holds_iff_parts :
    condition.Holds entity ↔ ∃ part ∈ condition.parts, part.Holds entity := by
  induction condition with
  | or first second ihFirst ihSecond =>
    show _ ↔ ∃ part ∈ parts first ++ parts second, part.Holds entity
    rw [holds_or_iff, ihFirst, ihSecond]
    constructor
    · rintro (⟨part, hmem, hholds⟩ | ⟨part, hmem, hholds⟩)
      · exact ⟨part, List.mem_append.mpr (.inl hmem), hholds⟩
      · exact ⟨part, List.mem_append.mpr (.inr hmem), hholds⟩
    · rintro ⟨part, hmem, hholds⟩
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact .inl ⟨part, hmem, hholds⟩
      · exact .inr ⟨part, hmem, hholds⟩
  | and first second ihFirst ihSecond =>
    show _ ↔ ∃ part ∈ (parts first).flatMap fun left =>
      (parts second).map fun right => and left right, part.Holds entity
    rw [holds_and_iff, ihFirst, ihSecond]
    constructor
    · rintro ⟨⟨left, hleft, hholdsLeft⟩, right, hright, hholdsRight⟩
      exact ⟨and left right,
        List.mem_flatMap.mpr ⟨left, hleft, List.mem_map.mpr ⟨right, hright, rfl⟩⟩,
        holds_and_iff.mpr ⟨hholdsLeft, hholdsRight⟩⟩
    · rintro ⟨part, hmem, hholds⟩
      obtain ⟨left, hleft, hmap⟩ := List.mem_flatMap.mp hmem
      obtain ⟨right, hright, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hholdsLeft, hholdsRight⟩ := holds_and_iff.mp hholds
      exact ⟨⟨left, hleft, hholdsLeft⟩, right, hright, hholdsRight⟩
  | always => simp [parts]
  | never => simp [parts, not_holds_never]
  | equals field value => simp [parts]
  | oneOf field values => simp [parts]
  | present field => simp [parts]
  | not inner => simp [parts]

/-- An entity satisfies some part of a condition exactly when it satisfies
the condition: the parts, joined with "or", are the condition. -/
theorem holds_any_parts_iff : (any condition.parts).Holds entity ↔ condition.Holds entity := by
  rw [holds_any_iff]
  exact holds_iff_parts.symm

/-- The parts of a condition that is sound among some entities are sound
together among them. -/
theorem SoundOn.parts {entities : List Query} (hsound : condition.SoundOn allowed entities) :
    (any condition.parts).SoundOn allowed entities :=
  fun entity hmem hallowed => holds_any_parts_iff.mpr (hsound entity hmem hallowed)

/-- A part of a condition names no field that the condition does not. -/
theorem fields_of_mem_parts {part : Condition} {name : String}
    (hpart : part ∈ condition.parts) (hmem : name ∈ part.fields) : name ∈ condition.fields := by
  induction condition generalizing part with
  | or first second ihFirst ihSecond =>
    have hsplit : part ∈ parts first ++ parts second := hpart
    rcases List.mem_append.mp hsplit with hfirst | hsecond
    · exact List.mem_append.mpr (.inl (ihFirst hfirst hmem))
    · exact List.mem_append.mpr (.inr (ihSecond hsecond hmem))
  | and first second ihFirst ihSecond =>
    have hsplit : part ∈ (parts first).flatMap fun left =>
        (parts second).map fun right => and left right := hpart
    obtain ⟨left, hleft, hmap⟩ := List.mem_flatMap.mp hsplit
    obtain ⟨right, hright, rfl⟩ := List.mem_map.mp hmap
    have hboth : name ∈ left.fields ++ right.fields := hmem
    rcases List.mem_append.mp hboth with hname | hname
    · exact List.mem_append.mpr (.inl (ihFirst hleft hname))
    · exact List.mem_append.mpr (.inr (ihSecond hright hname))
  | never => cases hpart
  | always => rw [List.mem_singleton.mp hpart] at hmem; exact hmem
  | equals field value => rw [List.mem_singleton.mp hpart] at hmem; exact hmem
  | oneOf field values => rw [List.mem_singleton.mp hpart] at hmem; exact hmem
  | present field => rw [List.mem_singleton.mp hpart] at hmem; exact hmem
  | not inner => rw [List.mem_singleton.mp hpart] at hmem; exact hmem

/-- **Each part of a condition of stored fields is of stored fields.** -/
theorem WellNamed.of_mem_parts (hnamed : condition.WellNamed) {part : Condition}
    (hpart : part ∈ condition.parts) : part.WellNamed :=
  fun field hmem => hnamed field (fields_of_mem_parts hpart hmem)

/-- The tests that a condition joins with "and", from its top. -/
def conjuncts : Condition → List Condition
  | and first second => conjuncts first ++ conjuncts second
  | always => []
  | condition => [condition]

/-- An entity satisfies a condition exactly when it satisfies each of the
tests that the condition joins with "and". -/
theorem holds_iff_conjuncts :
    condition.Holds entity ↔ ∀ test ∈ condition.conjuncts, test.Holds entity := by
  induction condition with
  | and first second ihFirst ihSecond =>
    show _ ↔ ∀ test ∈ conjuncts first ++ conjuncts second, test.Holds entity
    rw [holds_and_iff, ihFirst, ihSecond]
    constructor
    · rintro ⟨hfirst, hsecond⟩ test hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hfirst test hmem
      · exact hsecond test hmem
    · intro hall
      exact ⟨fun test hmem => hall test (List.mem_append.mpr (.inl hmem)),
        fun test hmem => hall test (List.mem_append.mpr (.inr hmem))⟩
  | always => simp [conjuncts, holds_always]
  | never => simp [conjuncts]
  | equals field value => simp [conjuncts]
  | oneOf field values => simp [conjuncts]
  | present field => simp [conjuncts]
  | or first second => simp [conjuncts]
  | not inner => simp [conjuncts]

/-- A test that a condition joins with "and" names no field that the
condition does not. -/
theorem fields_of_mem_conjuncts {test : Condition} {name : String}
    (htest : test ∈ condition.conjuncts) (hmem : name ∈ test.fields) :
    name ∈ condition.fields := by
  induction condition generalizing test with
  | and first second ihFirst ihSecond =>
    have hsplit : test ∈ conjuncts first ++ conjuncts second := htest
    rcases List.mem_append.mp hsplit with hfirst | hsecond
    · exact List.mem_append.mpr (.inl (ihFirst hfirst hmem))
    · exact List.mem_append.mpr (.inr (ihSecond hsecond hmem))
  | always => cases htest
  | never => rw [List.mem_singleton.mp htest] at hmem; exact hmem
  | equals field value => rw [List.mem_singleton.mp htest] at hmem; exact hmem
  | oneOf field values => rw [List.mem_singleton.mp htest] at hmem; exact hmem
  | present field => rw [List.mem_singleton.mp htest] at hmem; exact hmem
  | or first second => rw [List.mem_singleton.mp htest] at hmem; exact hmem
  | not inner => rw [List.mem_singleton.mp htest] at hmem; exact hmem

/-- The tests that every condition of a list joins with "and": those of the
first that each other condition joins as well. -/
def sharedOf : List Condition → List Condition
  | [] => []
  | head :: rest =>
    head.conjuncts.filter fun test => rest.all fun other => decide (test ∈ other.conjuncts)

/-- A test that every condition of a list joins is a test that each
condition of the list joins. -/
theorem mem_conjuncts_of_mem_sharedOf {conditions : List Condition} {test part : Condition}
    (htest : test ∈ sharedOf conditions) (hpart : part ∈ conditions) :
    test ∈ part.conjuncts := by
  cases conditions with
  | nil => cases hpart
  | cons head rest =>
    obtain ⟨hhead, hall⟩ := List.mem_filter.mp htest
    rcases List.mem_cons.mp hpart with rfl | hrest
    · exact hhead
    · exact of_decide_eq_true (List.all_eq_true.mp hall part hrest)

/--
**What every part of a condition asks**: the tests that each of its parts
joins with "and". It has no "or" at its top, and may have one further
down.
-/
def shared (condition : Condition) : Condition :=
  all (sharedOf condition.parts)

/-- **What every part of a condition asks is weaker than the condition.** -/
theorem shared_weaker (condition : Condition) : condition.shared.Weaker condition := by
  intro entity hholds
  obtain ⟨part, hpart, hpartHolds⟩ := holds_iff_parts.mp hholds
  exact holds_all_iff.mpr fun test htest =>
    holds_iff_conjuncts.mp hpartHolds test (mem_conjuncts_of_mem_sharedOf htest hpart)

/-- What every part of a sound condition asks is sound. -/
theorem Sound.shared (hsound : condition.Sound allowed) : condition.shared.Sound allowed :=
  hsound.weaker (shared_weaker condition)

/-- **What every part of a condition of stored fields asks is of stored
fields.** -/
theorem WellNamed.shared (hnamed : condition.WellNamed) : condition.shared.WellNamed := by
  unfold Condition.shared
  rw [wellNamed_all]
  intro test htest field hfield
  cases hparts : condition.parts with
  | nil =>
    rw [hparts] at htest
    cases htest
  | cons head rest =>
    rw [hparts] at htest
    have hhead : head ∈ condition.parts := by
      rw [hparts]
      exact List.mem_cons_self ..
    exact hnamed field (fields_of_mem_parts hhead
      (fields_of_mem_conjuncts (mem_conjuncts_of_mem_sharedOf htest (List.mem_cons_self ..))
        hfield))

end Condition

/-! ## The store -/

/--
**A store**, as far as a list needs it: what it declares that it can test,
and its own reading of a condition, as a test of one entity. A store may
read a condition more loosely than this specification does.
-/
structure Store where
  /-- What the store declares that it can test. -/
  abilities : Abilities := {}
  /-- Whether the store gives an entity for a condition that it is sent. -/
  test : Condition → Query → Bool

namespace Store

variable {store : Store} {condition : Condition} {entities : List Query}
variable {check : Query → Bool} {entity : Query}

/--
**The contract of a store.** For every condition of stored fields that it
can test, it gives every entity that satisfies the condition, as this
specification reads it. It may give more. Nothing is asked of it for a
condition that names what is no field of the entity.
-/
def Keeps (store : Store) : Prop :=
  ∀ condition, condition.WellNamed → condition.fits store.abilities = true →
    ∀ entity, condition.Holds entity → store.test condition entity = true

/-- **The condition that a store is sent**: the condition, made weaker
where the store cannot test it. -/
def sent (store : Store) (condition : Condition) : Condition :=
  condition.weaken store.abilities

/-- **What a store gives**, of the entities that the application's query
matches, for a condition. -/
def read (store : Store) (entities : List Query) (condition : Condition) : List Query :=
  entities.filter (store.test (store.sent condition))

/-- **A condition that the store can test is sent as it is.** -/
theorem sent_of_fits (hfits : condition.fits store.abilities = true) :
    store.sent condition = condition :=
  Condition.weaken_of_fits hfits

/-- A store that keeps the contract gives an entity for a condition of
stored fields where the entity satisfies the condition. -/
theorem test_sent_of_holds (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hholds : condition.Holds entity) : store.test (store.sent condition) entity = true :=
  hkeeps _ (hnamed.weaken store.abilities) (Condition.fits_weaken store.abilities condition)
    entity (Condition.weaken_weaker store.abilities condition entity hholds)

/--
**A sound condition that the store can test changes no list**, however it
was come by. Where the store keeps the contract, the condition is of stored
fields, the store can test it, and it is sound for a check among the
entities that the application's query matches, the entities that the store
gives for it, each checked, are those entities, each checked.
-/
theorem filter_test (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hfits : condition.fits store.abilities = true)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    (entities.filter (store.test condition)).filter check = entities.filter check := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro entity hmem
  cases hcheck : check entity with
  | false => rfl
  | true =>
    show (true && store.test condition entity) = true
    rw [hkeeps condition hnamed hfits entity (hsound entity hmem hcheck)]
    rfl

/--
**A sound condition changes no list.** Where the store keeps the contract,
and the condition is of stored fields and is sound for a check among the
entities that the application's query matches, the entities that the store
gives, each checked, are those entities, each checked.
-/
theorem filter_read (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    (store.read entities condition).filter check = entities.filter check :=
  filter_test hkeeps (hnamed.weaken store.abilities)
    (Condition.fits_weaken store.abilities condition)
    (hsound.weaker (Condition.weaken_weaker store.abilities condition))

/-- **A store may be sent what every part of a sound condition asks.** Where
the store keeps the contract, and the condition is of stored fields and is
sound for a check among the entities that the application's query matches,
the entities that the store gives for what every part of the condition
asks, each checked, are those entities, each checked. -/
theorem filter_read_shared (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    (store.read entities condition.shared).filter check = entities.filter check :=
  filter_read hkeeps hnamed.shared (hsound.weaker (Condition.shared_weaker condition))

/--
**An exact condition leaves the final check nothing to refuse.** Where the
store makes the test of the condition that it is sent as this specification
does, and that condition is exact for the check, each among the entities
that the application's query matches, what the store gives is already the
list.
-/
theorem read_eq_filter_of_exact
    (hstore : ∀ entity ∈ entities,
      store.test (store.sent condition) entity = (store.sent condition).holds entity)
    (hexact : (store.sent condition).ExactOn (fun entity => check entity = true) entities) :
    store.read entities condition = entities.filter check := by
  unfold read
  apply List.filter_congr
  intro entity hmem
  rw [hstore entity hmem]
  cases hcheck : check entity with
  | true => exact (hexact entity hmem).mp hcheck
  | false =>
    cases hholds : (store.sent condition).holds entity with
    | false => rfl
    | true => exact absurd ((hexact entity hmem).mpr hholds) (by simp [hcheck])

/--
**What a store gives for a condition that is sent in parts**: each entity
that it gives for some part, once, in the order of the entities that the
application's query matches.
-/
def readParts (store : Store) (entities : List Query) (condition : Condition) : List Query :=
  entities.filter fun entity => condition.parts.any fun part =>
    store.test (store.sent part) entity

/-- **A sound condition that is sent in parts changes no list.** Where the
store keeps the contract, and the condition is of stored fields and is sound
for a check among the entities that the application's query matches, the
entities that the store gives for the parts, each checked, are those
entities, each checked. -/
theorem filter_readParts (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    (store.readParts entities condition).filter check = entities.filter check := by
  unfold readParts
  rw [List.filter_filter]
  apply List.filter_congr
  intro entity hmem
  cases hcheck : check entity with
  | false => rfl
  | true =>
    obtain ⟨part, hpart, hholds⟩ := Condition.holds_iff_parts.mp (hsound entity hmem hcheck)
    have hany : (condition.parts.any fun part => store.test (store.sent part) entity) = true :=
      List.any_eq_true.mpr
        ⟨part, hpart, test_sent_of_holds hkeeps (hnamed.of_mem_parts hpart) hholds⟩
    show (true && condition.parts.any fun part => store.test (store.sent part) entity) = true
    rw [hany]
    rfl

end Store

/--
**A store that holds more than this specification reads.** A stored item
can hold what the specification does not count as a value, and a store's
own test can turn on that. Whatever the store's test reads: where the store
gives each item whose entity, as the specification reads the item,
satisfies a condition, and the condition is sound for a check among the
entities of the items, the entities of the items that the store gives, each
checked, are the entities of all the items, each checked.
-/
theorem filter_map_filter_of_gives {Item : Type} {items : List Item} {reading : Item → Query}
    {gives : Item → Bool} {condition : Condition} {check : Query → Bool}
    (hgives : ∀ item ∈ items, condition.Holds (reading item) → gives item = true)
    (hsound : condition.SoundOn (fun entity => check entity = true) (items.map reading)) :
    ((items.filter gives).map reading).filter check = (items.map reading).filter check := by
  rw [List.filter_map, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro item hmem
  cases hcheck : check (reading item) with
  | false => simp [hcheck]
  | true =>
    have hholds := hsound (reading item) (List.mem_map.mpr ⟨item, hmem, rfl⟩) hcheck
    simp [hcheck, hgives item hmem hholds]

/-! ## What it takes to keep the contract -/

/--
**A store's own three tests of a field**: that it has a given value, that it
has one of some values, and that it has a value.
-/
structure Tests where
  /-- The store's test that a field of an entity has a given value. -/
  equals : Query → String → Value → Bool
  /-- The store's test that a field of an entity has one of some values. -/
  oneOf : Query → String → List Value → Bool
  /-- The store's test that a field of an entity has a value. -/
  present : Query → String → Bool

namespace Tests

variable {tests : Tests} {condition : Condition} {entity : Query} {abilities : Abilities}

/-- A condition as a store reads it that has its own three tests of a
field, and makes "and", "or" and "not" as this specification does. -/
def test (tests : Tests) : Condition → Query → Bool
  | .always, _ => true
  | .never, _ => false
  | .equals field value, entity => tests.equals entity field value
  | .oneOf field values, entity => tests.oneOf entity field values
  | .present field, entity => tests.present entity field
  | .and first second, entity => tests.test first entity && tests.test second entity
  | .or first second, entity => tests.test first entity || tests.test second entity
  | .not inner, entity => !tests.test inner entity

/-- The three tests as this specification makes them. -/
def exact : Tests where
  equals entity field value := (Condition.equals field value).holds entity
  oneOf entity field values := (Condition.oneOf field values).holds entity
  present entity field := (Condition.present field).holds entity

/-- **No test is stricter than the specification's**: for a field name,
each of the three passes wherever the specification's does. -/
def NoStricter (tests : Tests) : Prop :=
  (∀ entity field value, isFieldName field = true →
      (Condition.equals field value).Holds entity → tests.equals entity field value = true) ∧
    (∀ entity field values, isFieldName field = true →
      (Condition.oneOf field values).Holds entity → tests.oneOf entity field values = true) ∧
    ∀ entity field, isFieldName field = true →
      (Condition.present field).Holds entity → tests.present entity field = true

/-- **Each test is exactly the specification's**, for a field name. -/
def Exact (tests : Tests) : Prop :=
  (∀ entity field value, isFieldName field = true →
      tests.equals entity field value = (Condition.equals field value).holds entity) ∧
    (∀ entity field values, isFieldName field = true →
      tests.oneOf entity field values = (Condition.oneOf field values).holds entity) ∧
    ∀ entity field, isFieldName field = true →
      tests.present entity field = (Condition.present field).holds entity

/-- The specification's three tests are exactly the specification's. -/
theorem exact_exact : exact.Exact :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Where each of the three tests is exactly the specification's, the store
reads every condition of stored fields as the specification does. -/
theorem test_eq_holds (hexact : tests.Exact) (hnamed : condition.WellNamed) (entity : Query) :
    tests.test condition entity = condition.holds entity := by
  induction condition with
  | always => rfl
  | never => rfl
  | equals field value => exact hexact.1 entity field value (Condition.wellNamed_equals.mp hnamed)
  | oneOf field values =>
    exact hexact.2.1 entity field values (Condition.wellNamed_oneOf.mp hnamed)
  | present field => exact hexact.2.2 entity field (Condition.wellNamed_present.mp hnamed)
  | and first second ihFirst ihSecond =>
    obtain ⟨hfirst, hsecond⟩ := Condition.wellNamed_and.mp hnamed
    show (tests.test first entity && tests.test second entity) = _
    rw [ihFirst hfirst, ihSecond hsecond]
    rfl
  | or first second ihFirst ihSecond =>
    obtain ⟨hfirst, hsecond⟩ := Condition.wellNamed_or.mp hnamed
    show (tests.test first entity || tests.test second entity) = _
    rw [ihFirst hfirst, ihSecond hsecond]
    rfl
  | not inner ih =>
    show (!tests.test inner entity) = _
    rw [ih hnamed]
    rfl

/-- **A looser test only gives more.** Where no test of the store is
stricter than the specification's, the store gives every entity that
satisfies a condition of stored fields that fits abilities with no "not". -/
theorem test_of_holds (hloose : tests.NoStricter) (hnot : abilities.not = false)
    (hnamed : condition.WellNamed) (hfits : condition.fits abilities = true)
    (hholds : condition.Holds entity) : tests.test condition entity = true := by
  induction condition with
  | always => rfl
  | never => exact absurd hholds Condition.not_holds_never
  | equals field value =>
    exact hloose.1 entity field value (Condition.wellNamed_equals.mp hnamed) hholds
  | oneOf field values =>
    exact hloose.2.1 entity field values (Condition.wellNamed_oneOf.mp hnamed) hholds
  | present field => exact hloose.2.2 entity field (Condition.wellNamed_present.mp hnamed) hholds
  | and first second ihFirst ihSecond =>
    have hboth : (first.fits abilities && second.fits abilities) = true := hfits
    obtain ⟨hfirst, hsecond⟩ := Bool.and_eq_true_iff.mp hboth
    obtain ⟨hnamedFirst, hnamedSecond⟩ := Condition.wellNamed_and.mp hnamed
    obtain ⟨hholdsFirst, hholdsSecond⟩ := Condition.holds_and_iff.mp hholds
    show (tests.test first entity && tests.test second entity) = true
    rw [ihFirst hnamedFirst hfirst hholdsFirst, ihSecond hnamedSecond hsecond hholdsSecond]
    rfl
  | or first second ihFirst ihSecond =>
    have hboth : (abilities.or && first.fits abilities && second.fits abilities) = true := hfits
    obtain ⟨hleft, hsecond⟩ := Bool.and_eq_true_iff.mp hboth
    obtain ⟨_, hfirst⟩ := Bool.and_eq_true_iff.mp hleft
    obtain ⟨hnamedFirst, hnamedSecond⟩ := Condition.wellNamed_or.mp hnamed
    show (tests.test first entity || tests.test second entity) = true
    rcases Condition.holds_or_iff.mp hholds with hholds | hholds
    · rw [ihFirst hnamedFirst hfirst hholds]
      rfl
    · rw [ihSecond hnamedSecond hsecond hholds]
      exact Bool.or_true _
  | not inner _ =>
    have hboth : (abilities.not && inner.fits abilities) = true := hfits
    rw [hnot] at hboth
    cases hboth

end Tests

namespace Store

variable {tests : Tests} {abilities : Abilities}

/-- The store that has its own three tests of a field, and makes "and",
"or" and "not" as this specification does. -/
def ofTests (abilities : Abilities) (tests : Tests) : Store :=
  ⟨abilities, tests.test⟩

/-- **A store that compares more loosely keeps the contract where it
declares no "not".** Where no test of the store is stricter than the
specification's, and the store declares no "not", it gives every entity
that satisfies a condition of stored fields that it can test. -/
theorem keeps_ofTests (hloose : tests.NoStricter) (hnot : abilities.not = false) :
    (ofTests abilities tests).Keeps :=
  fun _ hnamed hfits _ hholds => Tests.test_of_holds hloose hnot hnamed hfits hholds

/-- **A store that makes each test exactly keeps the contract, whatever it
declares.** -/
theorem keeps_ofTests_of_exact (hexact : tests.Exact) : (ofTests abilities tests).Keeps := by
  intro condition hnamed _ entity hholds
  show tests.test condition entity = true
  rw [Tests.test_eq_holds hexact hnamed]
  exact hholds

/-- A store that declares "not" and keeps the contract reads a condition of
stored fields that it can test exactly as this specification does, where it
reads "not" of the condition as the opposite of its reading of the
condition. For "not" of the condition must give every entity that does not
satisfy it. -/
theorem test_eq_holds_of_keeps {store : Store} {condition : Condition}
    (hkeeps : store.Keeps) (hnot : store.abilities.not = true)
    (hnamed : condition.WellNamed) (hfits : condition.fits store.abilities = true)
    (hnegation : ∀ entity, store.test condition.not entity = !store.test condition entity)
    (entity : Query) : store.test condition entity = condition.holds entity := by
  cases hholds : condition.holds entity with
  | true => exact hkeeps condition hnamed hfits entity hholds
  | false =>
    have hfitsNot : condition.not.fits store.abilities = true := by
      show (store.abilities.not && condition.fits store.abilities) = true
      rw [hnot, hfits]
      rfl
    have hholdsNot : condition.not.Holds entity := by
      show (!condition.holds entity) = true
      rw [hholds]
      rfl
    have hgiven := hkeeps condition.not hnamed hfitsNot entity hholdsNot
    rw [hnegation entity] at hgiven
    cases htest : store.test condition entity with
    | false => rfl
    | true =>
      rw [htest] at hgiven
      cases hgiven

/--
**Under "not", only an exact test of equality keeps the contract.** A store
that makes "and", "or" and "not" as this specification does, declares "not"
and keeps the contract, makes its test of equality exactly as the
specification does for a field name.
-/
theorem equals_exact_of_keeps (hkeeps : (ofTests abilities tests).Keeps)
    (hnot : abilities.not = true) {field : String} (hfield : isFieldName field = true)
    (entity : Query) (value : Value) :
    tests.equals entity field value = (Condition.equals field value).holds entity :=
  test_eq_holds_of_keeps hkeeps hnot (Condition.wellNamed_equals.mpr hfield) rfl
    (fun _ => rfl) entity

/-- The same of its test that a field has a value. -/
theorem present_exact_of_keeps (hkeeps : (ofTests abilities tests).Keeps)
    (hnot : abilities.not = true) {field : String} (hfield : isFieldName field = true)
    (entity : Query) :
    tests.present entity field = (Condition.present field).holds entity :=
  test_eq_holds_of_keeps hkeeps hnot (Condition.wellNamed_present.mpr hfield) rfl
    (fun _ => rfl) entity

/-- The same of its test that a field has one of some values, where the
store declares "one of" as well. -/
theorem oneOf_exact_of_keeps (hkeeps : (ofTests abilities tests).Keeps)
    (hnot : abilities.not = true) (hone : abilities.oneOf = true) {field : String}
    (hfield : isFieldName field = true) (entity : Query) (values : List Value) :
    tests.oneOf entity field values = (Condition.oneOf field values).holds entity :=
  test_eq_holds_of_keeps hkeeps hnot (Condition.wellNamed_oneOf.mpr hfield) hone
    (fun _ => rfl) entity

/-- **A store that declares "not" and "one of" keeps the contract exactly
when each of its three tests is exactly the specification's**, for a field
name. The store is one that makes "and", "or" and "not" as this
specification does. -/
theorem keeps_ofTests_iff_exact (hnot : abilities.not = true) (hone : abilities.oneOf = true) :
    (ofTests abilities tests).Keeps ↔ tests.Exact :=
  ⟨fun hkeeps =>
      ⟨fun entity _ value hfield => equals_exact_of_keeps hkeeps hnot hfield entity value,
        fun entity _ values hfield => oneOf_exact_of_keeps hkeeps hnot hone hfield entity values,
        fun entity _ hfield => present_exact_of_keeps hkeeps hnot hfield entity⟩,
    keeps_ofTests_of_exact⟩

/-- The store that makes every test as this specification does, and
declares every ability. -/
def exact : Store := ofTests {} Tests.exact

/-- The store that makes every test as this specification does keeps the
contract. -/
theorem keeps_exact : exact.Keeps :=
  keeps_ofTests_of_exact Tests.exact_exact

end Store

/-! ## The three lists -/

namespace Policy

variable {policy : Policy} {load actor : Query} {entities : List Query}
variable {store : Store} {condition : Condition}

/--
**A sound condition changes no list of one policy.** Where the store keeps
the contract, the condition is of stored fields, and each entity that the
application's query matches and the policy allows satisfies it, the list of
what the store gives is the list of the entities that the application's
query matches.
-/
theorem visible_read (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => policy.AllowsEntity load actor entity) entities) :
    policy.visible load actor (store.read entities condition) =
      policy.visible load actor entities :=
  Store.filter_read hkeeps hnamed fun entity hmem hcheck =>
    hsound entity hmem (of_decide_eq_true hcheck)

end Policy

namespace Kinds

variable {kinds : Kinds} {context : Scope} {entityKind : EntityKind} {entity : Query}

/--
**The context's condition.** For each kind that the context names and the
kind of entity carries, the ownership field equals the context's id.
-/
def withinCondition (kinds : Kinds) (context : Scope) (entityKind : EntityKind) : Condition :=
  Condition.all (context.filterMap fun pair =>
    (kinds.fieldOf entityKind pair.1).map fun field => Condition.equals field pair.2)

/-- **An entity satisfies the context's condition exactly when it is within
the context.** -/
theorem holds_withinCondition_iff :
    (kinds.withinCondition context entityKind).Holds entity ↔
      kinds.Within context entityKind entity := by
  unfold withinCondition Within
  rw [Condition.holds_all_iff]
  constructor
  · intro hall pair hpair hsome
    obtain ⟨field, hfield⟩ := Option.isSome_iff_exists.mp hsome
    have hholds := hall (Condition.equals field pair.2)
      (List.mem_filterMap.mpr ⟨pair, hpair, by rw [hfield]; rfl⟩)
    unfold carriedId
    rw [hfield]
    exact Condition.holds_equals_iff.mp hholds
  · intro hwithin condition hmem
    obtain ⟨pair, hpair, hsome⟩ := List.mem_filterMap.mp hmem
    obtain ⟨field, hfield, rfl⟩ := Option.map_eq_some_iff.mp hsome
    have hid := hwithin pair hpair (by rw [hfield]; rfl)
    unfold carriedId at hid
    rw [hfield] at hid
    exact Condition.holds_equals_iff.mpr hid

/-- **The context's condition is of stored fields** where the configuration
is well named. -/
theorem wellNamed_withinCondition (hwell : kinds.WellNamed) :
    (kinds.withinCondition context entityKind).WellNamed := by
  unfold withinCondition
  rw [Condition.wellNamed_all]
  intro condition hmem
  obtain ⟨pair, _, hsome⟩ := List.mem_filterMap.mp hmem
  obtain ⟨field, hfield, rfl⟩ := Option.map_eq_some_iff.mp hsome
  exact Condition.wellNamed_equals.mpr (hwell.isFieldName hfield)

end Kinds

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy} {user : Actor}
variable {context : Scope} {entityKind : EntityKind} {load acting : Query}
variable {limits : Limits} {who : Identification} {entities : List Query}
variable {store : Store} {condition : Condition}

/-- **The context's condition is sound for a request in the context**:
every entity that is allowed in the context satisfies it. -/
theorem sound_withinCondition :
    (kinds.withinCondition (dir.withinContext context) entityKind).Sound fun entity =>
      dir.AllowsEntityIn kinds owned user context entityKind load acting entity :=
  fun _ hallowed => Kinds.holds_withinCondition_iff.mpr hallowed.1

/-- The context's condition is sound for a request in the context with the
guard list and the bounds. -/
theorem sound_withinCondition_bounded :
    (kinds.withinCondition (dir.withinContext context) entityKind).Sound fun entity =>
      dir.AllowsEntityBounded kinds owned limits who context entityKind load acting entity :=
  fun _ hallowed => Kinds.holds_withinCondition_iff.mpr hallowed.1.1

/--
**A sound condition changes no list in a context.** Where the store keeps
the contract, the condition is of stored fields, and each entity that the
application's query matches and that is allowed in the context satisfies
it, the list of what the store gives is the list of the entities that the
application's query matches.
-/
theorem visibleIn_read (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn
      (fun entity => dir.AllowsEntityIn kinds owned user context entityKind load acting entity)
      entities) :
    dir.visibleIn kinds owned user context entityKind load acting
        (store.read entities condition) =
      dir.visibleIn kinds owned user context entityKind load acting entities :=
  Store.filter_read hkeeps hnamed fun entity hmem hcheck =>
    hsound entity hmem (of_decide_eq_true hcheck)

/--
**A sound condition changes no list with the guard list and the bounds.**
Where the store keeps the contract, the condition is of stored fields, and
each entity that the application's query matches and that is allowed with
the guard list and the bounds satisfies it, the list of what the store
gives is the list of the entities that the application's query matches.
-/
theorem visibleBounded_read (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn
      (fun entity =>
        dir.AllowsEntityBounded kinds owned limits who context entityKind load acting entity)
      entities) :
    dir.visibleBounded kinds owned limits who context entityKind load acting
        (store.read entities condition) =
      dir.visibleBounded kinds owned limits who context entityKind load acting entities :=
  Store.filter_read hkeeps hnamed fun entity hmem hcheck =>
    hsound entity hmem (of_decide_eq_true hcheck)

/-- The context's condition, sent to a store that keeps the contract,
changes no list in the context, where the configuration is well named. -/
theorem visibleIn_read_withinCondition (hkeeps : store.Keeps) (hwell : kinds.WellNamed) :
    dir.visibleIn kinds owned user context entityKind load acting
        (store.read entities (kinds.withinCondition (dir.withinContext context) entityKind)) =
      dir.visibleIn kinds owned user context entityKind load acting entities :=
  visibleIn_read hkeeps (Kinds.wellNamed_withinCondition hwell)
    (sound_withinCondition.soundOn entities)

/-- The context's condition, sent to a store that keeps the contract,
changes no list with the guard list and the bounds, where the configuration
is well named. -/
theorem visibleBounded_read_withinCondition (hkeeps : store.Keeps) (hwell : kinds.WellNamed) :
    dir.visibleBounded kinds owned limits who context entityKind load acting
        (store.read entities (kinds.withinCondition (dir.withinContext context) entityKind)) =
      dir.visibleBounded kinds owned limits who context entityKind load acting entities :=
  visibleBounded_read hkeeps (Kinds.wellNamed_withinCondition hwell)
    (sound_withinCondition_bounded.soundOn entities)

end Directory

end SenecaAccess
