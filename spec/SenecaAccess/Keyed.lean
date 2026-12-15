import SenecaAccess.Condition

/-!
# A store that reads by key

Some stores read by key alone. A read names an index and gives each
attribute of its partition key by equality, and the store charges for every
entity that the read passes over. On such a store a weaker condition is not
free, and at the far end it is a scan of a table. So the keys are declared
(`Index`, `Keys`), and a list is **planned** before anything is read: one
read by key for each clause of the condition (`KeyedRead`, `Keys.plan`).
The clauses are the parts of a condition (`Condition.parts`). Where some
clause has no index that can serve it, the list is **refused**, and nothing
is read (`Keys.plan_eq_none_iff`).

An index holds an entity exactly where every key attribute of the index has
a value that a key can hold (`Keys.holds`). So an index can serve a clause
where it has a partition key, the clause fixes every attribute of that key,
and every attribute of its sort key is fixed by the clause or is required of
every entity (`Keys.canServe`). Where the store keeps the contract, a read
that serves a clause and has a filter of stored fields gives every entity
that satisfies the clause and carries each required attribute
(`Keys.Carries`, `Keys.gives_of_serves`).

The theorem: where the store keeps the contract, the filter of each read is
of stored fields, every entity carries each required attribute, each clause
is served by a read, and the clauses are sound together for a check, the
entities that the reads give, each once and each checked, are the list that
the plain check gives (`Keys.filter_readPlan`). So a list that is not
refused is the plain check's list, where each clause is of stored fields
(`Keys.list_eq_some`), and so is the list of a sound condition of stored
fields that is planned by its parts (`Keys.list_parts_eq_some`). The theorem
is stated for the list of one policy, for a list in a context, and for a
list with the guard list and the bounds, each with the application's query
as a test of what the reads give (`Policy.visible_readPlan`,
`Directory.visibleIn_readPlan`, `Directory.visibleBounded_readPlan`).

A plan exists exactly when each clause has a declared index that can serve
it (`Keys.plan_isSome_iff`). That is worked out from the declared keys and
from the pairs that each clause fixes, so a policy can be tried against the
keys of a store before it is used. Each read of a plan is keyed: it gives
every attribute of the partition key of its index (`Keys.keyed_of_plan`).

The contract is asked of the store's reading of a filter alone. What an
index holds, and which entities have the values of a key condition, are as
this specification reads them.
-/

namespace SenecaAccess

open Patrun

namespace Condition

variable {condition : Condition} {entity : Query}

/--
**The pairs that a condition fixes**: a field, and the value that it must
have. They are the equalities at the top of the condition and under an
"and" at its top.
-/
def fixed : Condition → List (String × Value)
  | equals field value => [(field, value)]
  | and first second => first.fixed ++ second.fixed
  | _ => []

/-- An entity that satisfies a condition has each value that the condition
fixes. -/
theorem holds_fixed (hholds : condition.Holds entity) :
    ∀ pair ∈ condition.fixed, entity (markField pair.1) = some pair.2 := by
  induction condition with
  | equals field value =>
    intro pair hmem
    have hpair : pair = (field, value) := by simpa [fixed] using hmem
    subst hpair
    exact holds_equals_iff.mp hholds
  | and first second ihFirst ihSecond =>
    intro pair hmem
    obtain ⟨hfirst, hsecond⟩ := holds_and_iff.mp hholds
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact ihFirst hfirst pair hmem
    · exact ihSecond hsecond pair hmem
  | always => intro pair hmem; simp [fixed] at hmem
  | never => intro pair hmem; simp [fixed] at hmem
  | oneOf field values => intro pair hmem; simp [fixed] at hmem
  | present field => intro pair hmem; simp [fixed] at hmem
  | or first second => intro pair hmem; simp [fixed] at hmem
  | not inner => intro pair hmem; simp [fixed] at hmem

end Condition

/--
**An index** that is declared for a kind of entity: the attributes of its
partition key, and those of its sort key in their order. The key of the
table itself is declared as an index.
-/
structure Index where
  /-- The attributes of the partition key. A read gives each by equality. -/
  partition : List String
  /-- The attributes of the sort key, in their order. -/
  sort : List String := []
deriving DecidableEq, Repr

namespace Index

/-- The key attributes of an index. -/
def attributes (index : Index) : List String :=
  index.partition ++ index.sort

end Index

/--
**What is declared to a store that reads by key**, for a kind of entity:
its indexes, the attributes that every entity of the kind is required to
carry, and the values that a key attribute can hold.
-/
structure Keys where
  /-- The indexes in the order declared, the table's key among them. -/
  indexes : List Index
  /-- The attributes that every entity of the kind is required to carry. -/
  required : List String := []
  /-- The values that a key attribute can hold. -/
  keyable : Value → Bool := fun _ => true

namespace Keys

/-- An entity has, for a field, a value that a key can hold. -/
def canKey (keys : Keys) (entity : Query) (field : String) : Bool :=
  match entity (markField field) with
  | some value => keys.keyable value
  | none => false

/-- **What an index holds.** An index holds an entity exactly where every
key attribute of the index has a value that a key can hold. -/
def holds (keys : Keys) (index : Index) (entity : Query) : Bool :=
  index.attributes.all (keys.canKey entity)

/-- **An entity carries each required attribute**, with a value that a key
can hold. -/
def Carries (keys : Keys) (entity : Query) : Prop :=
  ∀ field ∈ keys.required, keys.canKey entity field = true

/-- Whether an entity carries each required attribute can be computed. -/
instance decidableCarries (keys : Keys) (entity : Query) : Decidable (keys.Carries entity) := by
  unfold Carries
  infer_instance

end Keys

/--
**A read by key**: an index, a key condition of equalities on key
attributes of the index, and a filter, which is a condition that is tested
on what the key condition reads.
-/
structure KeyedRead where
  /-- The index that is read. -/
  index : Index
  /-- The key condition: each attribute with the value that it must have. -/
  key : List (String × Value)
  /-- The filter. -/
  filter : Condition
deriving DecidableEq, Repr

namespace KeyedRead

/-- **A read is keyed** when its index has a partition key, and its key
condition gives every attribute of that key. -/
def Keyed (read : KeyedRead) : Prop :=
  read.index.partition ≠ [] ∧
    ∀ field ∈ read.index.partition, ∃ value, (field, value) ∈ read.key

/--
**What a read by key gives**: an entity that its index holds, that has each
value of its key condition, and that the store gives for its filter.
-/
def gives (keys : Keys) (store : Store) (read : KeyedRead) (entity : Query) : Bool :=
  keys.holds read.index entity &&
    (read.key.all fun pair => decide (entity (markField pair.1) = some pair.2)) &&
    store.test (store.sent read.filter) entity

end KeyedRead

namespace Keys

variable {keys : Keys} {index : Index} {clause : Condition} {entity : Query}
variable {field : String} {value : Value} {read : KeyedRead} {store : Store}

/-- The value that a clause fixes for a field, where it fixes one that can
be a key. -/
def fixedValue (keys : Keys) (clause : Condition) (field : String) : Option Value :=
  (clause.fixed.find? fun pair => decide (pair.1 = field) && keys.keyable pair.2).map
    fun pair => pair.2

/-- The value that is taken for a field is one that the clause fixes for
it. -/
theorem mem_fixed_of_fixedValue (hvalue : keys.fixedValue clause field = some value) :
    (field, value) ∈ clause.fixed := by
  unfold fixedValue at hvalue
  obtain ⟨pair, hfind, rfl⟩ := Option.map_eq_some_iff.mp hvalue
  have hpass := List.find?_some hfind
  have hfield : pair.1 = field := of_decide_eq_true (Bool.and_eq_true_iff.mp hpass).1
  subst hfield
  exact List.mem_of_find?_eq_some hfind

/-- An entity that satisfies a clause has the value that is taken for a
field. -/
theorem value_of_fixedValue (hholds : clause.Holds entity)
    (hvalue : keys.fixedValue clause field = some value) :
    entity (markField field) = some value :=
  Condition.holds_fixed hholds (field, value) (mem_fixed_of_fixedValue hvalue)

/-- The value that is taken for a field is one that a key can hold. -/
theorem keyable_of_fixedValue (hvalue : keys.fixedValue clause field = some value) :
    keys.keyable value = true := by
  unfold fixedValue at hvalue
  obtain ⟨pair, hfind, rfl⟩ := Option.map_eq_some_iff.mp hvalue
  have hpass := List.find?_some hfind
  exact (Bool.and_eq_true_iff.mp hpass).2

/-- An entity that satisfies a clause has, for a field that the clause
fixes so, a value that a key can hold. -/
theorem canKey_of_fixedValue (hholds : clause.Holds entity)
    (hsome : (keys.fixedValue clause field).isSome = true) :
    keys.canKey entity field = true := by
  obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp hsome
  unfold canKey
  rw [value_of_fixedValue hholds hvalue]
  exact keyable_of_fixedValue hvalue

/--
**An index can serve a clause** where it has a partition key, the clause
fixes every attribute of that key, and every attribute of its sort key is
fixed by the clause or is required of every entity.
-/
def canServe (keys : Keys) (index : Index) (clause : Condition) : Bool :=
  !index.partition.isEmpty &&
    (index.partition.all fun field => (keys.fixedValue clause field).isSome) &&
    index.sort.all fun field =>
      (keys.fixedValue clause field).isSome || decide (field ∈ keys.required)

/-- What it is for an index to be able to serve a clause, as three
statements. -/
theorem canServe_iff :
    keys.canServe index clause = true ↔
      index.partition ≠ [] ∧
        (∀ field ∈ index.partition, (keys.fixedValue clause field).isSome = true) ∧
        ∀ field ∈ index.sort,
          (keys.fixedValue clause field).isSome = true ∨ field ∈ keys.required := by
  unfold canServe
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨hpartition, hfixed⟩, hsort⟩
    refine ⟨fun hnil => ?_, hfixed, fun field hmem => ?_⟩
    · rw [hnil] at hpartition
      cases hpartition
    · rcases Bool.or_eq_true_iff.mp (hsort field hmem) with hsome | hrequired
      · exact .inl hsome
      · exact .inr (of_decide_eq_true hrequired)
  · rintro ⟨hpartition, hfixed, hsort⟩
    refine ⟨⟨?_, hfixed⟩, fun field hmem => ?_⟩
    · cases hlist : index.partition with
      | nil => exact absurd hlist hpartition
      | cons head rest => rfl
    · rcases hsort field hmem with hsome | hrequired
      · exact Bool.or_eq_true_iff.mpr (.inl hsome)
      · exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true hrequired))

/-- The pairs of the sort key that a read gives: its attributes from the
left, for as long as the clause fixes each. -/
def sortKey (keys : Keys) (clause : Condition) : List String → List (String × Value)
  | [] => []
  | field :: rest =>
    match keys.fixedValue clause field with
    | some value => (field, value) :: keys.sortKey clause rest
    | none => []

/--
**The key condition** of the read of a clause on an index: every attribute
of the partition key that the clause fixes, then the attributes of the sort
key from the left for as long as the clause fixes each.
-/
def keyOf (keys : Keys) (index : Index) (clause : Condition) : List (String × Value) :=
  (index.partition.filterMap fun field =>
    (keys.fixedValue clause field).map fun value => (field, value)) ++
    keys.sortKey clause index.sort

/-- Each pair of the sort key that a read gives is one that the clause
fixes. -/
theorem mem_fixed_of_mem_sortKey {pair : String × Value} {fields : List String}
    (hmem : pair ∈ keys.sortKey clause fields) : pair ∈ clause.fixed := by
  induction fields with
  | nil => cases hmem
  | cons field rest ih =>
    unfold sortKey at hmem
    cases hvalue : keys.fixedValue clause field with
    | none =>
      rw [hvalue] at hmem
      cases hmem
    | some value =>
      rw [hvalue] at hmem
      rcases List.mem_cons.mp hmem with hpair | hrest
      · rw [hpair]
        exact mem_fixed_of_fixedValue hvalue
      · exact ih hrest

/-- Each pair of the key condition is one that the clause fixes. -/
theorem mem_fixed_of_mem_keyOf {pair : String × Value}
    (hmem : pair ∈ keys.keyOf index clause) : pair ∈ clause.fixed := by
  unfold keyOf at hmem
  rcases List.mem_append.mp hmem with hpartition | hsort
  · obtain ⟨field, _, hsome⟩ := List.mem_filterMap.mp hpartition
    obtain ⟨value, hvalue, rfl⟩ := Option.map_eq_some_iff.mp hsome
    exact mem_fixed_of_fixedValue hvalue
  · exact mem_fixed_of_mem_sortKey hsort

/--
**A read serves a clause** where its index is declared and can serve the
clause, its key condition is that of the clause on the index, and its
filter is weaker than the clause or is the clause.
-/
def Serves (keys : Keys) (read : KeyedRead) (clause : Condition) : Prop :=
  read.index ∈ keys.indexes ∧ keys.canServe read.index clause = true ∧
    read.key = keys.keyOf read.index clause ∧ read.filter.Weaker clause

/-- The read of a clause on an index, with the clause as its filter. -/
def readOn (keys : Keys) (index : Index) (clause : Condition) : KeyedRead :=
  ⟨index, keys.keyOf index clause, clause⟩

/-- The read of a clause on a declared index that can serve it serves the
clause. -/
theorem serves_readOn (hmem : index ∈ keys.indexes)
    (hserve : keys.canServe index clause = true) :
    keys.Serves (keys.readOn index clause) clause :=
  ⟨hmem, hserve, rfl, fun _ hholds => hholds⟩

/-- **A read that serves a clause is keyed.** -/
theorem Serves.keyed (hserves : keys.Serves read clause) : read.Keyed := by
  obtain ⟨_, hserve, hkey, _⟩ := hserves
  obtain ⟨hpartition, hfixed, _⟩ := canServe_iff.mp hserve
  refine ⟨hpartition, fun field hmem => ?_⟩
  obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp (hfixed field hmem)
  refine ⟨value, ?_⟩
  rw [hkey]
  exact List.mem_append.mpr (.inl (List.mem_filterMap.mpr ⟨field, hmem, by rw [hvalue]; rfl⟩))

/--
**A read that serves a clause gives every entity that satisfies the
clause**, where the store keeps the contract, the filter of the read is of
stored fields, and the entity carries each required attribute.
-/
theorem gives_of_serves (hkeeps : store.Keeps) (hserves : keys.Serves read clause)
    (hnamed : read.filter.WellNamed) (hcarries : keys.Carries entity)
    (hholds : clause.Holds entity) : read.gives keys store entity = true := by
  obtain ⟨_, hserve, hkey, hweaker⟩ := hserves
  obtain ⟨_, hfixed, hsort⟩ := canServe_iff.mp hserve
  have hindex : keys.holds read.index entity = true := by
    unfold holds Index.attributes
    rw [List.all_eq_true]
    intro field hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact canKey_of_fixedValue hholds (hfixed field hmem)
    · rcases hsort field hmem with hsome | hmember
      · exact canKey_of_fixedValue hholds hsome
      · exact hcarries field hmember
  have hvalues : (read.key.all fun pair =>
      decide (entity (markField pair.1) = some pair.2)) = true := by
    rw [List.all_eq_true]
    intro pair hmem
    rw [hkey] at hmem
    exact decide_eq_true (Condition.holds_fixed hholds pair (mem_fixed_of_mem_keyOf hmem))
  unfold KeyedRead.gives
  rw [hindex, hvalues, Store.test_sent_of_holds hkeeps hnamed (hweaker entity hholds)]
  rfl

/-- The read of a clause on the first declared index that can serve it,
where there is one. -/
def readOf (keys : Keys) (clause : Condition) : Option KeyedRead :=
  (keys.indexes.find? fun index => keys.canServe index clause).map fun index =>
    keys.readOn index clause

/-- The read of a clause on the first declared index that can serve it
serves the clause. -/
theorem serves_of_readOf (hread : keys.readOf clause = some read) :
    keys.Serves read clause := by
  unfold readOf at hread
  obtain ⟨index, hfind, rfl⟩ := Option.map_eq_some_iff.mp hread
  have hserve := List.find?_some hfind
  exact serves_readOn (List.mem_of_find?_eq_some hfind) hserve

/-- The filter of the read of a clause is the clause. -/
theorem filter_of_readOf (hread : keys.readOf clause = some read) : read.filter = clause := by
  unfold readOf at hread
  obtain ⟨index, _, rfl⟩ := Option.map_eq_some_iff.mp hread
  rfl

/-- A clause has a read exactly when some declared index can serve it. -/
theorem readOf_isSome_iff :
    (keys.readOf clause).isSome = true ↔
      ∃ index ∈ keys.indexes, keys.canServe index clause = true := by
  unfold readOf
  rw [Option.isSome_map, List.find?_isSome]

/--
**The plan of a list**: one read by key for each clause, on the first
declared index that can serve the clause. It is `none` where some clause has
no declared index that can serve it, and the list is then refused. The plan
is worked out from what is declared and from the clauses alone, so a list is
refused before anything is read.
-/
def plan (keys : Keys) : List Condition → Option (List KeyedRead)
  | [] => some []
  | clause :: rest =>
    match keys.readOf clause, keys.plan rest with
    | some read, some reads => some (read :: reads)
    | _, _ => none

variable {clauses : List Condition} {reads : List KeyedRead}

/-- What the plan of a clause and of more clauses is, where both have
one. -/
theorem plan_cons_eq_some {rest : List Condition}
    (hplan : keys.plan (clause :: rest) = some reads) :
    ∃ read others, keys.readOf clause = some read ∧ keys.plan rest = some others ∧
      reads = read :: others := by
  unfold plan at hplan
  cases hread : keys.readOf clause with
  | none =>
    rw [hread] at hplan
    cases hplan
  | some read =>
    cases hrest : keys.plan rest with
    | none =>
      rw [hread, hrest] at hplan
      cases hplan
    | some others =>
      rw [hread, hrest] at hplan
      exact ⟨read, others, rfl, rfl, (Option.some.inj hplan).symm⟩

/-- **Each clause is served by a read of the plan.** -/
theorem plan_serves (hplan : keys.plan clauses = some reads) :
    ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause := by
  induction clauses generalizing reads with
  | nil => intro clause hmem; cases hmem
  | cons head rest ih =>
    obtain ⟨read, others, hread, hrest, rfl⟩ := plan_cons_eq_some hplan
    intro clause hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨read, List.mem_cons_self, serves_of_readOf hread⟩
    · obtain ⟨found, hfound, hserves⟩ := ih hrest clause hmem
      exact ⟨found, List.mem_cons_of_mem _ hfound, hserves⟩

/-- Each read of the plan serves a clause. -/
theorem plan_served (hplan : keys.plan clauses = some reads) :
    ∀ read ∈ reads, ∃ clause ∈ clauses, keys.Serves read clause := by
  induction clauses generalizing reads with
  | nil =>
    intro read hmem
    have hreads : reads = [] := (Option.some.inj hplan).symm
    rw [hreads] at hmem
    cases hmem
  | cons head rest ih =>
    obtain ⟨first, others, hread, hrest, rfl⟩ := plan_cons_eq_some hplan
    intro read hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨head, List.mem_cons_self, serves_of_readOf hread⟩
    · obtain ⟨clause, hclause, hserves⟩ := ih hrest read hmem
      exact ⟨clause, List.mem_cons_of_mem _ hclause, hserves⟩

/-- The filter of each read of a plan is one of the clauses. -/
theorem filter_mem_of_plan (hplan : keys.plan clauses = some reads) :
    ∀ read ∈ reads, read.filter ∈ clauses := by
  induction clauses generalizing reads with
  | nil =>
    intro read hmem
    have hreads : reads = [] := (Option.some.inj hplan).symm
    rw [hreads] at hmem
    cases hmem
  | cons head rest ih =>
    obtain ⟨first, others, hread, hrest, rfl⟩ := plan_cons_eq_some hplan
    intro read hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [filter_of_readOf hread]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hrest read hmem)

/-- **Each read of a plan is keyed**: it gives every attribute of the
partition key of its index. -/
theorem keyed_of_plan (hplan : keys.plan clauses = some reads) :
    ∀ read ∈ reads, read.Keyed := by
  intro read hmem
  obtain ⟨_, _, hserves⟩ := plan_served hplan read hmem
  exact hserves.keyed

/-- **A plan exists exactly when each clause has a declared index that can
serve it.** -/
theorem plan_isSome_iff :
    (keys.plan clauses).isSome = true ↔
      ∀ clause ∈ clauses, ∃ index ∈ keys.indexes, keys.canServe index clause = true := by
  induction clauses with
  | nil => simp [plan]
  | cons head rest ih =>
    unfold plan
    cases hread : keys.readOf head with
    | none =>
      have hnone : ¬ ∃ index ∈ keys.indexes, keys.canServe index head = true := by
        intro hsome
        have := readOf_isSome_iff.mpr hsome
        rw [hread] at this
        cases this
      constructor
      · intro h
        cases h
      · intro hall
        exact absurd (hall head List.mem_cons_self) hnone
    | some read =>
      have hhead : ∃ index ∈ keys.indexes, keys.canServe index head = true :=
        readOf_isSome_iff.mp (by rw [hread]; rfl)
      cases hrest : keys.plan rest with
      | none =>
        constructor
        · intro h
          cases h
        · intro hall
          have hsome := ih.mpr fun clause hmem => hall clause (List.mem_cons_of_mem _ hmem)
          rw [hrest] at hsome
          cases hsome
      | some others =>
        constructor
        · intro _ clause hmem
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact hhead
          · exact ih.mp (by rw [hrest]; rfl) clause hmem
        · intro _
          rfl

/-- **A list is refused exactly when some clause has no declared index that
can serve it.** -/
theorem plan_eq_none_iff :
    keys.plan clauses = none ↔
      ∃ clause ∈ clauses, ∀ index ∈ keys.indexes, keys.canServe index clause = false := by
  constructor
  · intro hnone
    apply Classical.byContradiction
    intro hno
    have hall : ∀ clause ∈ clauses, ∃ index ∈ keys.indexes,
        keys.canServe index clause = true := by
      intro clause hmem
      apply Classical.byContradiction
      intro hnot
      refine hno ⟨clause, hmem, fun index hindex => ?_⟩
      cases hserve : keys.canServe index clause with
      | false => rfl
      | true => exact absurd ⟨index, hindex, hserve⟩ hnot
    have hsome := plan_isSome_iff.mpr hall
    rw [hnone] at hsome
    cases hsome
  · rintro ⟨clause, hmem, hnone⟩
    cases hplan : keys.plan clauses with
    | none => rfl
    | some reads =>
      obtain ⟨index, hindex, hserve⟩ :=
        plan_isSome_iff.mp (by rw [hplan]; rfl) clause hmem
      rw [hnone index hindex] at hserve
      cases hserve

end Keys

namespace Store

/--
**What the reads of a plan give**: each entity of the kind that some read
gives, once, in the order of the entities.
-/
def readPlan (store : Store) (keys : Keys) (entities : List Query) (reads : List KeyedRead) :
    List Query :=
  entities.filter fun entity => reads.any fun read => read.gives keys store entity

end Store

namespace Keys

variable {keys : Keys} {store : Store} {entities : List Query}
variable {clauses : List Condition} {reads : List KeyedRead} {check asked : Query → Bool}

/--
**The reads of a plan, each checked, are the plain check's list.** Where
the store keeps the contract, the filter of each read is of stored fields,
every entity of the kind carries each required attribute, each clause is
served by one of the reads, and the clauses are sound together for a check
among the entities, the entities that the reads give, each checked, are the
entities of the kind, each checked.
-/
theorem filter_readPlan (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn (fun entity => check entity = true) entities) :
    (store.readPlan keys entities reads).filter check = entities.filter check := by
  unfold Store.readPlan
  rw [List.filter_filter]
  apply List.filter_congr
  intro entity hmem
  cases hcheck : check entity with
  | false => rfl
  | true =>
    obtain ⟨clause, hclause, hholds⟩ :=
      Condition.holds_any_iff.mp (hsound entity hmem hcheck)
    obtain ⟨read, hread, hserves⟩ := hserved clause hclause
    have hany : (reads.any fun read => read.gives keys store entity) = true :=
      List.any_eq_true.mpr
        ⟨read, hread,
          gives_of_serves hkeeps hserves (hnamed read hread) (hcarries entity hmem) hholds⟩
    show (true && reads.any fun read => read.gives keys store entity) = true
    rw [hany]
    rfl

/--
The same with the application's query as a test of its own, which is made
on what the reads give. Where the clauses are sound together for "the
query matches the entity and the check allows it", the entities that the
reads give, those of them that the query matches, each checked, are the
entities of the kind that the query matches, each checked.
-/
theorem filter_readPlan_asked (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn
      (fun entity => asked entity = true ∧ check entity = true) entities) :
    ((store.readPlan keys entities reads).filter asked).filter check =
      (entities.filter asked).filter check := by
  rw [List.filter_filter, List.filter_filter]
  refine filter_readPlan hkeeps hnamed hcarries hserved fun entity hmem hboth => ?_
  obtain ⟨hcheck, hasked⟩ := Bool.and_eq_true_iff.mp hboth
  exact hsound entity hmem ⟨hasked, hcheck⟩

/--
**The list of a store that reads by key**: `none` where the list is
refused, and otherwise the entities that the reads of the plan give, each
checked.
-/
def list (keys : Keys) (store : Store) (entities : List Query) (clauses : List Condition)
    (check : Query → Bool) : Option (List Query) :=
  (keys.plan clauses).map fun reads => (store.readPlan keys entities reads).filter check

/--
**A list that is not refused is the plain check's list.** Where the store
keeps the contract, each clause is of stored fields, every entity of the
kind carries each required attribute, and the clauses are sound together
for a check among the entities, a list that the store answers is the
entities of the kind, each checked.
-/
theorem list_eq_some {answer : List Query} (hkeeps : store.Keeps)
    (hnamed : ∀ clause ∈ clauses, clause.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hsound : (Condition.any clauses).SoundOn (fun entity => check entity = true) entities)
    (hlist : keys.list store entities clauses check = some answer) :
    answer = entities.filter check := by
  unfold list at hlist
  obtain ⟨reads, hplan, rfl⟩ := Option.map_eq_some_iff.mp hlist
  exact filter_readPlan hkeeps
    (fun read hread => hnamed read.filter (filter_mem_of_plan hplan read hread))
    hcarries (plan_serves hplan) hsound

/--
**The list of a condition that is planned by its parts.** Where the store
keeps the contract, every entity of the kind carries each required
attribute, and the condition is of stored fields and is sound for a check
among the entities, a list that the store answers for the parts of the
condition is the entities of the kind, each checked.
-/
theorem list_parts_eq_some {condition : Condition} {answer : List Query}
    (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities)
    (hlist : keys.list store entities condition.parts check = some answer) :
    answer = entities.filter check :=
  list_eq_some hkeeps (fun _ hpart => hnamed.of_mem_parts hpart) hcarries hsound.parts hlist

/-- A list is refused exactly when some clause has no declared index that
can serve it, whatever the store holds. -/
theorem list_eq_none_iff :
    keys.list store entities clauses check = none ↔
      ∃ clause ∈ clauses, ∀ index ∈ keys.indexes, keys.canServe index clause = false := by
  unfold list
  rw [Option.map_eq_none_iff]
  exact plan_eq_none_iff

end Keys

/-! ## The three lists -/

namespace Policy

variable {policy : Policy} {load actor : Query} {entities : List Query}
variable {keys : Keys} {store : Store} {clauses : List Condition} {reads : List KeyedRead}
variable {asked : Query → Bool}

/--
**The reads of a plan give the list of one policy.** Where the store keeps
the contract, the filter of each read is of stored fields, every entity of
the kind carries each required attribute, each clause is served by one of
the reads, and each entity of the kind that the application's query matches
and the policy allows satisfies one of the clauses, the list of what the
reads give and the query matches is the list of the entities of the kind
that the query matches.
-/
theorem visible_readPlan (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn
      (fun entity => asked entity = true ∧ policy.AllowsEntity load actor entity) entities) :
    policy.visible load actor ((store.readPlan keys entities reads).filter asked) =
      policy.visible load actor (entities.filter asked) :=
  Keys.filter_readPlan_asked hkeeps hnamed hcarries hserved fun entity hmem hboth =>
    hsound entity hmem ⟨hboth.1, of_decide_eq_true hboth.2⟩

end Policy

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy} {user : Actor}
variable {context : Scope} {entityKind : EntityKind} {load acting : Query}
variable {limits : Limits} {who : Identification} {entities : List Query}
variable {keys : Keys} {store : Store} {clauses : List Condition} {reads : List KeyedRead}
variable {asked : Query → Bool}

/--
**The reads of a plan give the list in a context.** Where the store keeps
the contract, the filter of each read is of stored fields, every entity of
the kind carries each required attribute, each clause is served by one of
the reads, and each entity of the kind that the application's query matches
and that is allowed in the context satisfies one of the clauses, the list
of what the reads give and the query matches is the list of the entities of
the kind that the query matches.
-/
theorem visibleIn_readPlan (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn
      (fun entity => asked entity = true ∧
        dir.AllowsEntityIn kinds owned user context entityKind load acting entity)
      entities) :
    dir.visibleIn kinds owned user context entityKind load acting
        ((store.readPlan keys entities reads).filter asked) =
      dir.visibleIn kinds owned user context entityKind load acting (entities.filter asked) :=
  Keys.filter_readPlan_asked hkeeps hnamed hcarries hserved fun entity hmem hboth =>
    hsound entity hmem ⟨hboth.1, of_decide_eq_true hboth.2⟩

/--
**The reads of a plan give the list with the guard list and the bounds.**
Where the store keeps the contract, the filter of each read is of stored
fields, every entity of the kind carries each required attribute, each
clause is served by one of the reads, and each entity of the kind that the
application's query matches and that is allowed with the guard list and the
bounds satisfies one of the clauses, the list of what the reads give and
the query matches is the list of the entities of the kind that the query
matches.
-/
theorem visibleBounded_readPlan (hkeeps : store.Keeps)
    (hnamed : ∀ read ∈ reads, read.filter.WellNamed)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hserved : ∀ clause ∈ clauses, ∃ read ∈ reads, keys.Serves read clause)
    (hsound : (Condition.any clauses).SoundOn
      (fun entity => asked entity = true ∧
        dir.AllowsEntityBounded kinds owned limits who context entityKind load acting entity)
      entities) :
    dir.visibleBounded kinds owned limits who context entityKind load acting
        ((store.readPlan keys entities reads).filter asked) =
      dir.visibleBounded kinds owned limits who context entityKind load acting
        (entities.filter asked) :=
  Keys.filter_readPlan_asked hkeeps hnamed hcarries hserved fun entity hmem hboth =>
    hsound entity hmem ⟨hboth.1, of_decide_eq_true hboth.2⟩

end Directory

end SenecaAccess
