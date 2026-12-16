import SenecaAccess.Keyed

/-!
# The policy's condition

Before a store is read, part of what the entity check tests is already
known: the message, the system values, and the fields of the actor's
record. A record that the calling code passes once for the whole request is
known as well, where the same record is passed with every entity (`Known`).
An **entity of the request** holds each such record as the request holds
it, and nothing under the record of the actor (`Known.Of`). Each key that a
policy may name then reads one of three things (`Known.factOf`): a value
that is known, a field of the entity itself, which a store can test, or a
value that is unread. A derived value is unread, and so is a field of a
record that is passed with one entity.

**The condition of a pattern.** A granted pattern whose known pairs fail
can match for no entity of the request, and is dropped. A pattern that is
left gives one test for each of its pairs on a field of the entity itself:
a value gives "the field equals the value", and `*` gives "the field has a
value" (`Known.left`, `Known.tests`, `Known.granted`). Its unread pairs give
no test. An excluded pattern takes out the entities that pass its tests,
where its known pairs are met and it has no unread pair. A known pair of an
exclusion whose fact was left out counts as met, as `Policy.asked` has it
(`Known.bites`, `Known.covers`, `Known.excluded`). An excluded pattern that
has an unread pair is counted as taking out nothing, and is left to the
final check.

**The condition of a policy** is the "or" over the patterns of a grant and
over the two sides of a union, and for an exclusion the condition of the
base and of each excluded pattern (`Policy.condition`). It is sound: each
entity of the request that the policy allows satisfies it
(`Policy.holds_condition_of_allowsEntity`). For a well formed policy it is a
condition of stored fields (`Policy.wellNamed_condition`). So, for such a
policy and a store that keeps the contract, it changes no list of entities
of the request (`Policy.visible_read_condition`).

A second form is the **sure** condition, which counts a pattern with an
unread pair the other way: a granted pattern as dropped, and an excluded
pattern that bites as taking out every entity that passes its tests
(`Policy.sufficient`). The policy allows each entity of the request that
satisfies it (`Policy.allowsEntity_of_holds_sufficient`). A policy is
**covered** by what is known when no granted pattern that is left, and no
excluded pattern that bites, has an unread pair (`Policy.Covered`). For a
covered policy the two forms are one condition
(`Policy.sufficient_eq_condition`), and it is exact
(`Policy.allowsEntity_iff_holds_condition`). What a store gives for it is
then already the list, where the store can test the condition and makes the
test as this specification does (`Policy.read_condition_eq_visible`). The
final check is still made.

**The three outcomes.** A condition is folded before it is sent: a side
that is settled is folded away (`Condition.simplify`), and the same
entities satisfy it (`Condition.holds_simplify_iff`). What is left is
`always`, `never`, or a condition with neither in it
(`Condition.settled_simplify`). Where the policy's condition folds to
`never`, the policy allows no entity of the request: the list is empty, and
the store is not read (`Policy.not_allowsEntity_of_never`,
`Policy.visible_eq_nil_of_never`). Where the sure condition folds to
`always`, the policy allows every entity of the request
(`Policy.allowsEntity_of_always`, `Policy.visible_eq_self_of_always`). Both
are answers before an entity is read, and both are stated of an operation
(`Policy.not_allowsOperation_of_never`, `Policy.allowsOperation_of_always`).

**In a context**, the condition is the context's condition and the condition
of the pinned policy of the user's reach, which is one policy for every
entity of a kind (`Directory.pinnedEntity`). A test of a field that the
context's condition fixes is settled first: it is `always` where the
context's id passes it, and `never` where it does not (`Condition.given`,
`Condition.holds_and_given_iff`). So a pattern that contradicts the context
is dropped (`Directory.conditionIn`). The condition is sound
(`Directory.holds_conditionIn_of_allowsEntityIn`), and of stored fields
(`Directory.wellNamed_conditionIn`). It is exact where the pinned policy is
covered (`Directory.allowsEntityIn_iff_holds_conditionIn`). It changes no
list in a context (`Directory.visibleIn_read_conditionIn`). With the guard
list and the bounds, the condition for the policies that are asked with the
guard list changes no list (`Directory.visibleBounded_read_conditionIn`).
The bounds add no test to it. Where the condition is `never`, no entity of
the request is allowed in the context
(`Directory.not_allowsEntityIn_of_never`). Where the sure condition of the
policy's part is `always`, an entity of the request is allowed exactly when
it is within the context (`Directory.sufficientIn`,
`Directory.allowsEntityIn_iff_within_of_always`). Both are stated of an
operation as well (`Directory.not_allowsOperationIn_of_never`,
`Directory.allowsOperationIn_iff_within_of_always`). With the guard list and
the bounds, `never` refuses still, and `always` leaves an entity that is
within the context to its bounds
(`Directory.not_allowsEntityBounded_of_never`,
`Directory.allowsEntityBounded_iff_within_of_always`). A store that reads by
key plans the parts of the condition (`Policy.list_condition_eq_some`,
`Directory.list_conditionIn_eq_some`).

**Exact in a context, by the sure condition.** An entity of the request that
is within the context and satisfies the sure condition of the policy's part
is allowed (`Directory.allowsEntityIn_of_holds_sufficientIn`). So the
condition of a request in a context is exact where that sure condition is
weaker than it (`Directory.allowsEntityIn_iff_holds_conditionIn_of_weaker`).
It is weaker where it is the same condition as the condition of the pinned
policy, given what the context's condition fixes, with what is settled
folded away (`Directory.sufficientIn_weaker_of_eq`). So it is weaker where
the pinned policy is covered (`Directory.sufficientIn_weaker_of_covered`).
Where the sure condition is weaker, what a store gives for the condition of
the request is already the list, where the store can test the condition and
makes the test as this specification does on each entity that the
application's query matches, and each of those is an entity of the request
(`Directory.read_conditionIn_eq_visibleIn_of_weaker`). With the guard list
and the bounds, where the sure condition for the policies that are asked
with the guard list is weaker than the condition for those policies, an
entity of the request is allowed exactly when it satisfies that condition
and every bound that applies allows it
(`Directory.allowsEntityBounded_iff_holds_conditionIn_of_weaker`). Of the
six, the two that say when the sure condition is weaker ask nothing else.
Each of the other four asks that the system values say which chosen kinds
the context gives, that the facts about the request state no ownership
field, and that no scope that an actor is held in gives a kind the id `*`.
The pinned policy need not be covered for the sure condition to be weaker:
`SenecaAccess/TrackerExamples.lean` has two lists whose condition is exact
so, though the pinned policy of the user's reach is not covered for a load
in the context of either.

**The smallest condition.** Take a policy whose granted patterns each give
each key once, and whose excluded patterns that bite are covered. Every
condition of stored fields that is sound for the entities of the request is
weaker than the policy's condition (`Policy.weaker_condition_of_sound`). So
no such condition takes out an entity that the policy's condition leaves
in. Where the policy is well formed as well, its condition is itself of
stored fields, and is then the smallest condition of stored fields that is
sound whatever the unread facts turn out to be. A policy that can be
defined is well formed and gives each key once
(`Policy.Definable.weaker_condition_of_sound`). The same is stated of the
condition of a request in a context
(`Directory.weaker_conditionIn_of_sound`). Neither condition of the theorem
can be dropped, and `SenecaAccess/KnownExamples.lean` has a policy for
each. A pattern that asks one derived value to be both `a` and `b` matches
for no entity, and the policy's condition does not see that: an unread pair
gives no test. An excluded pattern with an unread pair may take out an
entity whatever the unread fact is, and the policy's condition counts it as
taking out nothing.

**As the check is passed names.** What is known is built from what the
calling code passes (`Known.ofPassed`). Where the names are as the grammar
says, and each record that is passed once for the whole request is passed
with the entity, the facts that the core writes are those of an entity of
the request (`Known.of_checkedFacts`). A condition of stored fields reads
the entity's own fields alone (`Condition.holds_checkedFacts`). So an
entity whose check answers yes satisfies the policy's condition, tested on
its own fields (`Policy.holds_condition_of_check`), and the two answers
before a read are answers of that check (`Policy.check_eq_false_of_never`,
`Policy.check_eq_true_of_always`).

Nothing here says how a derived value is worked out. A condition that the
application declares for a derived value, and a helper field, are stated
apart.
-/

namespace SenecaAccess

open Patrun

/-! ## The fields of the entity itself -/

/--
**The field of the entity that a key reads.** For an `@` key with no `.`,
it is what stands after the `@`. Any other key reads none.
-/
def ownField (key : Key) : Option String :=
  match key.toList with
  | '@' :: rest =>
    match rest.span (· != '.') with
    | (_, []) => some (String.ofList rest)
    | (_, _ :: _) => none
  | _ => none

/-- The key of a field of the entity reads that field. -/
theorem ownField_markField {field : String} (h : isFieldName field = true) :
    ownField (markField field) = some field := by
  unfold ownField
  rw [toList_markField]
  simp only [span_of_not_dot_mem (not_dot_mem_of_isFieldChars h), String.ofList_toList]

/-- A key that reads a field of the entity is the key of that field. -/
theorem markField_of_ownField {key : Key} {name : String} (h : ownField key = some name) :
    markField name = key := by
  unfold ownField at h
  split at h
  · rename_i rest hlist
    split at h
    · cases h
      apply String.toList_inj.mp
      rw [toList_markField, hlist, String.toList_ofList]
    · cases h
  · cases h

/-- A key that reads a field of the entity is read as a stored fact. -/
theorem sourceOf_of_ownField {key : Key} {name : String} (h : ownField key = some name) :
    sourceOf key = .stored := by
  rw [← markField_of_ownField h]
  exact sourceOf_markField name

/-- A key that reads a field of the entity reads no named record. -/
theorem recordOf_of_ownField {key : Key} {name : String} (h : ownField key = some name) :
    recordOf key = none := by
  unfold ownField at h
  unfold recordOf
  split at h
  · rename_i rest hlist
    split at h
    · rename_i hspan
      simp only [hlist, hspan]
    · cases h
  · cases h

/-- A key that reads a field of a named record reads no field of the entity
itself. -/
theorem ownField_of_recordOf {key : Key} {record : String} (h : recordOf key = some record) :
    ownField key = none := by
  cases hown : ownField key with
  | none => rfl
  | some name =>
    rw [recordOf_of_ownField hown] at h
    cases h

/-- What a cut of a list gives: the elements that pass the test, as far as
the first that fails it, and what follows from that one on. -/
theorem span_loop_spec {α : Type} {test : α → Bool} :
    ∀ (items done first rest : List α), List.span.loop test items done = (first, rest) →
      ∃ passed, first = done.reverse ++ passed ∧ items = passed ++ rest ∧
        (∀ item ∈ passed, test item = true) ∧
        ∀ stop tail, rest = stop :: tail → test stop = false
  | [], done, first, rest, h => by
    simp only [List.span.loop] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨[], by simp, rfl, by simp, by simp⟩
  | item :: more, done, first, rest, h => by
    by_cases hitem : test item = true
    · simp only [List.span.loop, hitem] at h
      obtain ⟨passed, hfirst, hitems, hall, hstop⟩ :=
        span_loop_spec more (item :: done) first rest h
      refine ⟨item :: passed, ?_, ?_, ?_, hstop⟩
      · rw [hfirst]
        simp
      · rw [hitems]
        rfl
      · intro other hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hitem
        · exact hall other hmem
    · simp only [List.span.loop, hitem] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨[], by simp, rfl, by simp, ?_⟩
      intro stop tail hrest
      cases hrest
      simpa using hitem

/-- A list that is cut at its first `.` is what stands before that `.`,
which has no `.`, and then what the cut leaves. What the cut leaves is
empty or begins with the `.`. -/
theorem span_dot_spec {chars first rest : List Char}
    (h : chars.span (· != '.') = (first, rest)) :
    chars = first ++ rest ∧ '.' ∉ first ∧ ∀ stop tail, rest = stop :: tail → stop = '.' := by
  unfold List.span at h
  obtain ⟨passed, hfirst, hitems, hall, hstop⟩ := span_loop_spec chars [] first rest h
  have hpassed : first = passed := by simpa using hfirst
  subst hpassed
  refine ⟨hitems, fun hmem => absurd (hall '.' hmem) (by decide), ?_⟩
  intro stop tail hrest
  simpa using hstop stop tail hrest

/-- What stands before the first `.` of a list of characters has no `.`. -/
theorem not_dot_mem_of_span {chars first rest : List Char}
    (h : chars.span (· != '.') = (first, rest)) : '.' ∉ first :=
  (span_dot_spec h).2.1

/-- The key that says a record was passed reads the record of any key that
reads a field of that record. -/
theorem recordOf_markRecord_of_recordOf {key : Key} {record : String}
    (h : recordOf key = some record) : recordOf (markRecord record) = some record := by
  unfold recordOf at h
  split at h
  · rename_i rest hlist
    split at h
    · cases h
    · rename_i chars c tail hspan
      cases h
      unfold recordOf
      rw [toList_markRecord, String.toList_ofList]
      simp only [span_append_dot (not_dot_mem_of_span hspan)]
  · cases h

/-- A key that reads a field of a named record is the key of a field of
that record. The field's name is empty for the key that says the record was
passed. -/
theorem exists_markRecordField_of_recordOf {key : Key} {record : String}
    (h : recordOf key = some record) : ∃ field, key = markRecordField record field := by
  unfold recordOf at h
  split at h
  · rename_i rest hlist
    split at h
    · cases h
    · rename_i chars stop tail hspan
      cases h
      obtain ⟨hsplit, _, hstop⟩ := span_dot_spec hspan
      have hdot : stop = '.' := hstop stop tail rfl
      subst hdot
      refine ⟨String.ofList tail, ?_⟩
      apply String.toList_inj.mp
      rw [toList_markRecordField, hlist, hsplit, String.toList_ofList, String.toList_ofList]
  · cases h

/-- A key that reads a field of a named record is read as a stored fact. -/
theorem sourceOf_of_recordOf {key : Key} {record : String} (h : recordOf key = some record) :
    sourceOf key = .stored := by
  cases hsource : sourceOf key with
  | stored => rfl
  | message => rw [recordOf_of_sourceOf_ne (by rw [hsource]; decide)] at h; cases h
  | derived => rw [recordOf_of_sourceOf_ne (by rw [hsource]; decide)] at h; cases h
  | system => rw [recordOf_of_sourceOf_ne (by rw [hsource]; decide)] at h; cases h

/-! ## What is known before the store is read -/

/--
**What is known of a request before the store is read**: the message, the
facts about the request, and the records that the application passes once
for the whole request.
-/
structure Known where
  /-- The message. For a list it is the load of each entity. -/
  message : Query
  /-- The facts about the request: the system values, and the fields of the
  actor's record. -/
  actor : Query
  /-- The facts of the records that are passed once for the whole request,
  as an entity is passed them. -/
  records : Query
  /-- The names of the records that are passed once for the whole
  request. -/
  passed : List String

namespace Known

variable {known : Known} {entity other : Query} {key : Key} {name record : String}

/-- **A record that is settled before the store is read**: the record of
the actor, and each record that is passed once for the whole request. -/
def settles (known : Known) (record : String) : Bool :=
  record == "actor" || known.passed.contains record

/--
**The entity that stands for every entity of the request**: it holds each
record that is passed once for the whole request, and nothing else. It has
no field of its own, no derived value, and nothing under the record of the
actor.
-/
def stand (known : Known) : Query := fun key =>
  match recordOf key with
  | some record =>
    if record ≠ "actor" ∧ record ∈ known.passed then known.records key else none
  | none => none

/-- **What is known, as a query**: the query that is gathered for the entity
that stands for every entity of the request. -/
def query (known : Known) : Query :=
  gather known.message known.actor known.stand

/--
**An entity of the request.** It holds each record that is passed once for
the whole request as the request holds it, and nothing under the record of
the actor.
-/
def Of (known : Known) (entity : Query) : Prop :=
  ∀ key record, recordOf key = some record → known.settles record = true →
    entity key = known.stand key

/-- The entity that stands for every entity of the request is one of
them. -/
theorem of_stand (known : Known) : known.Of known.stand :=
  fun _ _ _ _ => rfl

/--
**An entity that holds no field of a record is an entity of a request for
which no record is passed once.** The entity is written as a list of pairs,
none of them under a key of a named record.
-/
theorem of_queryOf {pairs : List (Key × Value)} (hpassed : known.passed = [])
    (hnone : ∀ pair ∈ pairs, recordOf pair.1 = none) : known.Of (queryOf pairs) := by
  intro key record hrecord _
  have hstand : known.stand key = none := by
    unfold stand
    simp [hrecord, hpassed]
  rw [hstand]
  exact queryOf_eq_none_of_ne fun pair hmem hsame => by
    have hpair := hnone pair hmem
    rw [hsame, hrecord] at hpair
    cases hpair

/-- **What a key reads, before the store is read.** -/
inductive Fact where
  /-- A value that is known: it is the same for every entity of the
  request. -/
  | known
  /-- A field of the entity itself, which a store can test. -/
  | field (name : String)
  /-- A value that is not known and that no store can test: a derived value,
  or a field of a record that is passed with one entity. -/
  | unread
deriving DecidableEq, Repr

/--
**What each key reads.**

* A key of the message, and a system value, are known.
* A stored key for which the facts about the request have a value is known:
  that value is read before the entity's.
* Any other key of a field of the entity itself is a field.
* Any other key of a field of a record is known where the record is settled
  before the store is read, and is unread otherwise.
* A derived value is unread.
-/
def factOf (known : Known) (key : Key) : Fact :=
  match sourceOf key with
  | .message => .known
  | .system => .known
  | .derived => .unread
  | .stored =>
    if (known.actor key).isSome then .known
    else
      match ownField key with
      | some name => .field name
      | none =>
        match recordOf key with
        | some record => if known.settles record then .known else .unread
        | none => .unread

/-- When a key is known. -/
theorem factOf_known_iff :
    known.factOf key = .known ↔
      sourceOf key = .message ∨ sourceOf key = .system ∨
        (sourceOf key = .stored ∧
          ((known.actor key).isSome = true ∨
            ∃ record, recordOf key = some record ∧ known.settles record = true)) := by
  unfold factOf
  cases hsource : sourceOf key with
  | message => simp
  | system => simp
  | derived => simp
  | stored =>
    simp only [reduceCtorEq, false_or, true_and]
    cases hactor : (known.actor key).isSome with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_or]
      cases hown : ownField key with
      | some name =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro record hrecord
        rw [recordOf_of_ownField hown] at hrecord
        cases hrecord
      | none =>
        cases hrecord : recordOf key with
        | none => simp
        | some record =>
          cases hsettles : known.settles record with
          | true => simp [hsettles]
          | false => simp [hsettles]

/-- When a key reads a field of the entity itself. -/
theorem factOf_field_iff :
    known.factOf key = .field name ↔
      sourceOf key = .stored ∧ known.actor key = none ∧ ownField key = some name := by
  unfold factOf
  cases hsource : sourceOf key with
  | message => simp
  | system => simp
  | derived => simp
  | stored =>
    simp only [true_and]
    cases hactor : known.actor key with
    | some value => simp
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, true_and]
      cases hown : ownField key with
      | some found => simp
      | none =>
        simp only [reduceCtorEq, iff_false]
        cases hrecord : recordOf key with
        | none => simp
        | some record =>
          cases hsettles : known.settles record with
          | true => simp [hsettles]
          | false => simp [hsettles]

/-- An unread key is a derived value, or a stored key for which the facts
about the request have no value. -/
theorem of_factOf_unread (hfact : known.factOf key = .unread) :
    sourceOf key = .derived ∨ (sourceOf key = .stored ∧ known.actor key = none) := by
  unfold factOf at hfact
  cases hsource : sourceOf key with
  | message => rw [hsource] at hfact; cases hfact
  | system => rw [hsource] at hfact; cases hfact
  | derived => exact .inl rfl
  | stored =>
    refine .inr ⟨rfl, ?_⟩
    rw [hsource] at hfact
    cases hactor : known.actor key with
    | none => rfl
    | some value =>
      rw [hactor] at hfact
      simp only [Option.isSome_some, ↓reduceIte] at hfact
      cases hfact

/-- **A known key has the same value for every entity of the request**: the
value that the query of what is known has for it. -/
theorem gather_of_known (hof : known.Of entity) (hfact : known.factOf key = .known) :
    gather known.message known.actor entity key = known.query key := by
  unfold query
  rcases factOf_known_iff.mp hfact with hsource | hsource | ⟨hsource, hsome | hrecord⟩
  · rw [gather_of_message hsource, gather_of_message hsource]
  · rw [gather_of_system hsource, gather_of_system hsource]
  · obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp hsome
    rw [gather_of_stored hsource, gather_of_stored hsource, hvalue]
    rfl
  · obtain ⟨record, hrecord, hsettles⟩ := hrecord
    rw [gather_of_stored hsource, gather_of_stored hsource, hof key record hrecord hsettles]

/-- **A known key is left out alike for every entity of the request.** -/
theorem leftOut_of_known (hof : known.Of entity) (hfact : known.factOf key = .known) :
    leftOut (gather known.message known.actor entity) key = leftOut known.query key := by
  have hkey := gather_of_known hof hfact
  rcases factOf_known_iff.mp hfact with hsource | hsource | ⟨hsource, hsome | hrecord⟩
  · rw [leftOut_of_message hsource, leftOut_of_message hsource]
  · exact leftOut_congr_passed hkey fun record hrecord =>
      absurd hrecord (by rw [recordOf_of_sourceOf_ne (by rw [hsource]; decide)]; simp)
  · obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp hsome
    have hquery : known.query key = some value := by
      unfold query
      rw [gather_of_stored hsource, hvalue]
      rfl
    rw [leftOut_of_some hquery, leftOut_of_some (hkey.trans hquery)]
  · obtain ⟨record, hrecord, hsettles⟩ := hrecord
    refine leftOut_congr_passed hkey fun other hother _ => ?_
    have hsame : other = record := Option.some.inj (hother.symm.trans hrecord)
    subst hsame
    have hmark := hof (markRecord other) other (recordOf_markRecord_of_recordOf hrecord) hsettles
    unfold query
    rw [gather_of_stored (sourceOf_markRecord other), gather_of_stored (sourceOf_markRecord other),
      hmark]

/-- A key that reads a field of the entity is the key of that field, and has
the value that the entity has for the field. -/
theorem gather_of_field (hfact : known.factOf key = .field name) :
    gather known.message known.actor entity key = entity (markField name) := by
  obtain ⟨hsource, hactor, hown⟩ := factOf_field_iff.mp hfact
  rw [gather_of_stored hsource, hactor, Option.none_or, markField_of_ownField hown]

/-- **A field of the entity itself is never left out.** -/
theorem leftOut_of_field {query : Query} (hfact : known.factOf key = .field name) :
    leftOut query key = false := by
  obtain ⟨hsource, -, hown⟩ := factOf_field_iff.mp hfact
  simp [leftOut, hsource, recordOf_of_ownField hown]

/-- An unread key has the value that the entity has for it. -/
theorem gather_of_unread (hfact : known.factOf key = .unread) :
    gather known.message known.actor entity key = entity key := by
  rcases of_factOf_unread hfact with hsource | ⟨hsource, hactor⟩
  · rw [gather_of_derived hsource]
  · rw [gather_of_stored hsource, hactor, Option.none_or]

end Known

/-! ## The test that a pair makes -/

/-- **A value meets what a pair asks** when there is a value, and the pair
asks for that value or for any. -/
def meets (found : Option Value) (asked : Value) : Bool :=
  match found with
  | some held => decide (asked = star ∨ asked = held)
  | none => false

/-- A pattern matches a query exactly when the value that the query has for
each of its keys meets what the pair asks. -/
theorem matches_iff_meets {pattern : Pattern} {query : Query} :
    Matches pattern query ↔ ∀ pair ∈ pattern, meets (query pair.1) pair.2 = true := by
  constructor
  · intro hmatch pair hpair
    obtain ⟨found, hfound, hvalue⟩ := hmatch pair hpair
    rw [hfound]
    exact decide_eq_true hvalue
  · intro hall pair hpair
    have hmeets := hall pair hpair
    cases hfound : query pair.1 with
    | none =>
      rw [hfound] at hmeets
      cases hmeets
    | some found =>
      rw [hfound] at hmeets
      exact ⟨found, rfl, of_decide_eq_true hmeets⟩

namespace Condition

variable {field : String} {asked : Value} {entity : Query}

/-- **The test that a pair of a pattern makes of a field of the entity**:
the field has a value where the pair has the star, and has the pair's value
otherwise. -/
def ofPair (field : String) (asked : Value) : Condition :=
  if asked = star then present field else equals field asked

/-- An entity satisfies the test of a pair exactly when its value for the
field meets what the pair asks. -/
theorem holds_ofPair_iff :
    (ofPair field asked).Holds entity ↔ meets (entity (markField field)) asked = true := by
  unfold ofPair
  by_cases hstar : asked = star
  · simp only [hstar, ↓reduceIte, holds_present_iff]
    cases hfound : entity (markField field) with
    | none => simp [meets]
    | some found => simp [meets]
  · simp only [hstar, ↓reduceIte, holds_equals_iff]
    cases hfound : entity (markField field) with
    | none => simp [meets]
    | some found =>
      simp only [meets, hstar, false_or, decide_eq_true_eq, Option.some.injEq]
      exact eq_comm

/-- The test of a pair tests the one field. -/
theorem fields_ofPair : (ofPair field asked).fields = [field] := by
  unfold ofPair
  by_cases hstar : asked = star
  · simp only [hstar, ↓reduceIte]
    rfl
  · simp only [hstar, ↓reduceIte]
    rfl

end Condition

/-! ## The condition of a pattern -/

namespace Known

variable {known : Known} {entity : Query} {pattern : Pattern} {sure : Bool}

/--
**A granted pattern is left** when the value that is known for each of its
known keys meets what its pair asks. A pattern that is not left can match
for no entity of the request.
-/
def left (known : Known) (pattern : Pattern) : Bool :=
  pattern.all fun pair =>
    match known.factOf pair.1 with
    | .known => meets (known.query pair.1) pair.2
    | _ => true

/-- When a granted pattern is left. -/
theorem left_iff :
    known.left pattern = true ↔
      ∀ pair ∈ pattern, known.factOf pair.1 = .known →
        meets (known.query pair.1) pair.2 = true := by
  unfold left
  rw [List.all_eq_true]
  constructor
  · intro hall pair hpair hfact
    have hpass := hall pair hpair
    rw [hfact] at hpass
    exact hpass
  · intro hall pair hpair
    cases hfact : known.factOf pair.1 with
    | known => exact hall pair hpair hfact
    | field name => rfl
    | unread => rfl

/--
**An excluded pattern bites** when each of its known pairs is met by the
value that is known for its key, or has a key that was left out. A pair
whose key was left out counts as met (`Policy.asked`). A pattern that does
not bite takes out no entity of the request.
-/
def bites (known : Known) (pattern : Pattern) : Bool :=
  pattern.all fun pair =>
    match known.factOf pair.1 with
    | .known => leftOut known.query pair.1 || meets (known.query pair.1) pair.2
    | _ => true

/-- When an excluded pattern bites. -/
theorem bites_iff :
    known.bites pattern = true ↔
      ∀ pair ∈ pattern, known.factOf pair.1 = .known →
        leftOut known.query pair.1 = true ∨ meets (known.query pair.1) pair.2 = true := by
  unfold bites
  rw [List.all_eq_true]
  constructor
  · intro hall pair hpair hfact
    have hpass := hall pair hpair
    rw [hfact] at hpass
    exact Bool.or_eq_true_iff.mp hpass
  · intro hall pair hpair
    cases hfact : known.factOf pair.1 with
    | known => exact Bool.or_eq_true_iff.mpr (hall pair hpair hfact)
    | field name => rfl
    | unread => rfl

/-- **A pattern is covered** when none of its pairs is unread: each is
known, or tests a field of the entity itself. -/
def covers (known : Known) (pattern : Pattern) : Bool :=
  pattern.all fun pair => decide (known.factOf pair.1 ≠ .unread)

/-- When a pattern is covered. -/
theorem covers_iff :
    known.covers pattern = true ↔ ∀ pair ∈ pattern, known.factOf pair.1 ≠ .unread := by
  unfold covers
  rw [List.all_eq_true]
  exact ⟨fun hall pair hpair => of_decide_eq_true (hall pair hpair),
    fun hall pair hpair => decide_eq_true (hall pair hpair)⟩

/-- **The tests that a pattern makes of the fields of the entity itself**,
one for each of its pairs on such a field. -/
def tests (known : Known) (pattern : Pattern) : List Condition :=
  pattern.filterMap fun pair =>
    match known.factOf pair.1 with
    | .field name => some (Condition.ofPair name pair.2)
    | _ => none

/-- The tests of a pattern, one by one. -/
theorem mem_tests_iff {test : Condition} :
    test ∈ known.tests pattern ↔
      ∃ pair ∈ pattern, ∃ name,
        known.factOf pair.1 = .field name ∧ test = Condition.ofPair name pair.2 := by
  unfold tests
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨pair, hpair, hsome⟩
    cases hfact : known.factOf pair.1 with
    | known => rw [hfact] at hsome; cases hsome
    | unread => rw [hfact] at hsome; cases hsome
    | field name =>
      rw [hfact] at hsome
      exact ⟨pair, hpair, name, hfact, (Option.some.inj hsome).symm⟩
  · rintro ⟨pair, hpair, name, hfact, rfl⟩
    exact ⟨pair, hpair, by rw [hfact]⟩

/-- An entity passes the tests of a pattern exactly when its value for each
field that the pattern tests meets what the pair asks. -/
theorem holds_tests_iff :
    (Condition.all (known.tests pattern)).Holds entity ↔
      ∀ pair ∈ pattern, ∀ name, known.factOf pair.1 = .field name →
        meets (entity (markField name)) pair.2 = true := by
  rw [Condition.holds_all_iff]
  constructor
  · intro hall pair hpair name hfact
    exact Condition.holds_ofPair_iff.mp
      (hall _ (mem_tests_iff.mpr ⟨pair, hpair, name, hfact, rfl⟩))
  · intro hall test hmem
    obtain ⟨pair, hpair, name, hfact, rfl⟩ := mem_tests_iff.mp hmem
    exact Condition.holds_ofPair_iff.mpr (hall pair hpair name hfact)

/-- A granted pattern that matches for an entity of the request is left,
and the entity passes its tests. -/
theorem left_of_matches (hof : known.Of entity)
    (hmatch : Matches pattern (gather known.message known.actor entity)) :
    known.left pattern = true ∧ (Condition.all (known.tests pattern)).Holds entity := by
  rw [matches_iff_meets] at hmatch
  constructor
  · rw [left_iff]
    intro pair hpair hfact
    rw [← gather_of_known hof hfact]
    exact hmatch pair hpair
  · rw [holds_tests_iff]
    intro pair hpair name hfact
    rw [← gather_of_field (entity := entity) hfact]
    exact hmatch pair hpair

/-- A pattern that is left matches for an entity of the request that passes
its tests, where what is gathered for the entity meets each unread pair. -/
theorem matches_of_left (hof : known.Of entity) (hleft : known.left pattern = true)
    (htests : (Condition.all (known.tests pattern)).Holds entity)
    (hunread : ∀ pair ∈ pattern, known.factOf pair.1 = .unread →
      meets (gather known.message known.actor entity pair.1) pair.2 = true) :
    Matches pattern (gather known.message known.actor entity) := by
  rw [matches_iff_meets]
  intro pair hpair
  cases hfact : known.factOf pair.1 with
  | known =>
    rw [gather_of_known hof hfact]
    exact left_iff.mp hleft pair hpair hfact
  | field name =>
    rw [gather_of_field hfact]
    exact holds_tests_iff.mp htests pair hpair name hfact
  | unread => exact hunread pair hpair hfact

/-- An excluded pattern that takes out an entity of the request bites, and
the entity passes its tests. -/
theorem bites_of_matches (hof : known.Of entity)
    (hmatch : Matches (answerable (gather known.message known.actor entity) pattern)
      (gather known.message known.actor entity)) :
    known.bites pattern = true ∧ (Condition.all (known.tests pattern)).Holds entity := by
  rw [matches_iff_meets] at hmatch
  constructor
  · rw [bites_iff]
    intro pair hpair hfact
    cases hleft : leftOut known.query pair.1 with
    | true => exact .inl rfl
    | false =>
      right
      rw [← gather_of_known hof hfact]
      exact hmatch pair
        (mem_answerable_iff.mpr ⟨hpair, by rw [leftOut_of_known hof hfact]; exact hleft⟩)
  · rw [holds_tests_iff]
    intro pair hpair name hfact
    rw [← gather_of_field (entity := entity) hfact]
    exact hmatch pair (mem_answerable_iff.mpr ⟨hpair, leftOut_of_field hfact⟩)

/-- An excluded pattern that bites and is covered takes out each entity of
the request that passes its tests. -/
theorem matches_of_bites (hof : known.Of entity) (hbites : known.bites pattern = true)
    (hcovers : known.covers pattern = true)
    (htests : (Condition.all (known.tests pattern)).Holds entity) :
    Matches (answerable (gather known.message known.actor entity) pattern)
      (gather known.message known.actor entity) := by
  rw [matches_iff_meets]
  intro pair hpair
  obtain ⟨hmem, hleft⟩ := mem_answerable_iff.mp hpair
  cases hfact : known.factOf pair.1 with
  | known =>
    rw [leftOut_of_known hof hfact] at hleft
    rw [gather_of_known hof hfact]
    rcases bites_iff.mp hbites pair hmem hfact with hout | hmeets
    · rw [hleft] at hout
      cases hout
    · exact hmeets
  | field name =>
    rw [gather_of_field hfact]
    exact holds_tests_iff.mp htests pair hmem name hfact
  | unread => exact absurd hfact (covers_iff.mp hcovers pair hmem)

/--
**The condition of a granted pattern.** Where the pattern is left, it is
the tests that the pattern makes of the fields of the entity itself, and
`never` otherwise. With `sure`, it is `never` as well for a pattern that
has an unread pair, of which nothing is known.
-/
def granted (known : Known) (sure : Bool) (pattern : Pattern) : Condition :=
  if known.left pattern && (!sure || known.covers pattern) then
    Condition.all (known.tests pattern)
  else Condition.never

/--
**The condition of an excluded pattern**: what an entity satisfies where
the pattern leaves it in. Where the pattern bites and is covered, the
entity fails one of its tests. A pattern that does not bite takes out
nothing. A pattern that bites and has an unread pair may or may not take an
entity out: without `sure` it is counted as taking out nothing, and with
`sure` as taking out every entity that passes its tests.
-/
def excluded (known : Known) (sure : Bool) (pattern : Pattern) : Condition :=
  if known.bites pattern && (sure || known.covers pattern) then
    Condition.not (Condition.all (known.tests pattern))
  else Condition.always

/-- An entity of the request for which a granted pattern matches satisfies
the condition of the pattern. -/
theorem holds_granted_of_matches (hof : known.Of entity)
    (hmatch : Matches pattern (gather known.message known.actor entity)) :
    (known.granted false pattern).Holds entity := by
  obtain ⟨hleft, htests⟩ := left_of_matches hof hmatch
  unfold granted
  simp only [hleft, Bool.not_false, Bool.true_or, Bool.and_self, ↓reduceIte]
  exact htests

/-- A granted pattern matches for an entity of the request that satisfies
the sure condition of the pattern. -/
theorem matches_of_holds_granted (hof : known.Of entity)
    (hholds : (known.granted true pattern).Holds entity) :
    Matches pattern (gather known.message known.actor entity) := by
  unfold granted at hholds
  split at hholds
  · rename_i hboth
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hboth
    exact matches_of_left hof hboth.1 hholds
      fun pair hpair hfact => absurd hfact (covers_iff.mp hboth.2 pair hpair)
  · exact absurd hholds Condition.not_holds_never

/-- An entity of the request that an excluded pattern leaves in satisfies
the condition of the pattern. -/
theorem holds_excluded_of_not_matches (hof : known.Of entity)
    (hclear : ¬ Matches (answerable (gather known.message known.actor entity) pattern)
      (gather known.message known.actor entity)) :
    (known.excluded false pattern).Holds entity := by
  unfold excluded
  split
  · rename_i hboth
    simp only [Bool.false_or, Bool.and_eq_true] at hboth
    exact Condition.holds_not_iff.mpr fun htests =>
      hclear (matches_of_bites hof hboth.1 hboth.2 htests)
  · exact Condition.holds_always

/-- An excluded pattern leaves in each entity of the request that satisfies
the sure condition of the pattern. -/
theorem not_matches_of_holds_excluded (hof : known.Of entity)
    (hholds : (known.excluded true pattern).Holds entity) :
    ¬ Matches (answerable (gather known.message known.actor entity) pattern)
      (gather known.message known.actor entity) := by
  intro hmatch
  obtain ⟨hbites, htests⟩ := bites_of_matches hof hmatch
  unfold excluded at hholds
  simp only [hbites, Bool.true_or, Bool.and_self, ↓reduceIte] at hholds
  exact Condition.holds_not_iff.mp hholds htests

end Known

/-! ## The condition of a policy -/

namespace Policy

variable {policy : Policy} {known : Known} {entity : Query} {sure : Bool}

/--
The condition of a policy, from what is known before the store is read, in
its two forms. A grant gives the "or" of the conditions of its patterns, a
union the "or" of its two parts, and an exclusion the condition of its base
and the condition of each pattern that it excludes.
-/
def conditionWith (known : Known) (sure : Bool) : Policy → Condition
  | .grant permission => Condition.any (permission.map (known.granted sure))
  | .union first second => (first.conditionWith known sure).or (second.conditionWith known sure)
  | .excluding base excluded =>
    (base.conditionWith known sure).and (Condition.all (excluded.map (known.excluded sure)))

/--
**The policy's condition**, from what is known before the store is read.
Each entity of the request that the policy allows satisfies it
(`Policy.holds_condition_of_allowsEntity`).
-/
def condition (policy : Policy) (known : Known) : Condition :=
  policy.conditionWith known false

/--
**The sure condition of a policy**, from what is known before the store is
read. The policy allows each entity of the request that satisfies it,
whatever the entity's unread facts are
(`Policy.allowsEntity_of_holds_sufficient`).
-/
def sufficient (policy : Policy) (known : Known) : Condition :=
  policy.conditionWith known true

/--
**The policy's condition is sound.** Each entity of the request that the
policy allows satisfies it.
-/
theorem holds_condition_of_allowsEntity (hof : known.Of entity)
    (hallows : policy.AllowsEntity known.message known.actor entity) :
    (policy.condition known).Holds entity := by
  unfold condition
  induction policy with
  | grant permission =>
    obtain ⟨pattern, hmem, hmatch⟩ := hallows
    exact Condition.holds_any_iff.mpr
      ⟨_, List.mem_map.mpr ⟨pattern, hmem, rfl⟩, Known.holds_granted_of_matches hof hmatch⟩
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
**The sure condition of a policy is enough.** The policy allows each entity
of the request that satisfies it.
-/
theorem allowsEntity_of_holds_sufficient (hof : known.Of entity)
    (hholds : (policy.sufficient known).Holds entity) :
    policy.AllowsEntity known.message known.actor entity := by
  unfold sufficient at hholds
  induction policy with
  | grant permission =>
    obtain ⟨condition, hmem, hcondition⟩ := Condition.holds_any_iff.mp hholds
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact ⟨pattern, hpattern, Known.matches_of_holds_granted hof hcondition⟩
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

/-- The policy's condition is sound for the entities of the request. -/
theorem sound_condition :
    (policy.condition known).Sound fun entity =>
      known.Of entity ∧ policy.AllowsEntity known.message known.actor entity :=
  fun _ hallowed => holds_condition_of_allowsEntity hallowed.1 hallowed.2

/-- The policy's condition is sound among entities of the request. -/
theorem soundOn_condition {entities : List Query} (hof : ∀ entity ∈ entities, known.Of entity) :
    (policy.condition known).SoundOn
      (fun entity => policy.AllowsEntity known.message known.actor entity) entities :=
  fun entity hmem hallowed => holds_condition_of_allowsEntity (hof entity hmem) hallowed

/-! ## When the condition is exact -/

/--
**A policy is covered by what is known** when no granted pattern that is
left, and no excluded pattern that bites, has an unread pair: none reads a
derived value, or a field of a record that is passed with one entity.
-/
def Covered (policy : Policy) (known : Known) : Prop :=
  (∀ pattern ∈ policy.grants, known.left pattern = true → known.covers pattern = true) ∧
    ∀ pattern ∈ policy.exclusions, known.bites pattern = true → known.covers pattern = true

/-- Whether a policy is covered by what is known can be computed. -/
instance decidableCovered (policy : Policy) (known : Known) :
    Decidable (policy.Covered known) := by
  unfold Covered
  infer_instance

/-- For a policy that is covered, the sure condition is the policy's
condition. -/
theorem sufficient_eq_condition (hcovered : policy.Covered known) :
    policy.sufficient known = policy.condition known := by
  unfold sufficient condition
  induction policy with
  | grant permission =>
    show Condition.any (permission.map (known.granted true)) =
      Condition.any (permission.map (known.granted false))
    congr 1
    apply List.map_congr_left
    intro pattern hmem
    unfold Known.granted
    cases hleft : known.left pattern with
    | false => rfl
    | true =>
      rw [hcovered.1 pattern hmem hleft]
      rfl
  | union first second ihFirst ihSecond =>
    show (first.conditionWith known true).or (second.conditionWith known true) = _
    rw [ihFirst ⟨fun pattern hmem => hcovered.1 pattern (List.mem_append.mpr (.inl hmem)),
        fun pattern hmem => hcovered.2 pattern (List.mem_append.mpr (.inl hmem))⟩,
      ihSecond ⟨fun pattern hmem => hcovered.1 pattern (List.mem_append.mpr (.inr hmem)),
        fun pattern hmem => hcovered.2 pattern (List.mem_append.mpr (.inr hmem))⟩]
    rfl
  | excluding base excluded ih =>
    show (base.conditionWith known true).and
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
**The condition of a covered policy is exact for the entities of the
request.** The policy allows an entity of the request exactly when the
entity satisfies the policy's condition.
-/
theorem allowsEntity_iff_holds_condition (hcovered : policy.Covered known)
    (hof : known.Of entity) :
    policy.AllowsEntity known.message known.actor entity ↔
      (policy.condition known).Holds entity :=
  ⟨holds_condition_of_allowsEntity hof, fun hholds =>
    allowsEntity_of_holds_sufficient hof (by rw [sufficient_eq_condition hcovered]; exact hholds)⟩

/-- The condition of a covered policy is exact among entities of the
request. -/
theorem exactOn_condition {entities : List Query} (hcovered : policy.Covered known)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    (policy.condition known).ExactOn
      (fun entity => policy.AllowsEntity known.message known.actor entity) entities :=
  fun entity hmem => allowsEntity_iff_holds_condition hcovered (hof entity hmem)

end Policy

/-! ## A condition of stored fields -/

/-- A key that a policy may name, and that reads a field of the entity
itself, reads a field whose name is a field name. -/
theorem isFieldName_of_ownField {key : Key} {name : String} (hown : ownField key = some name)
    (hkey : isPolicyKey key = true) : isFieldName name = true := by
  have hsource := sourceOf_of_ownField hown
  unfold isPolicyKey at hkey
  rw [hsource] at hkey
  have hstored : isStoredKey key = true := (Bool.and_eq_true_iff.mp hkey).2
  unfold isStoredKey at hstored
  unfold ownField at hown
  split at hown
  · rename_i rest hlist
    split at hown
    · rename_i first hspan
      cases hown
      rw [hlist] at hstored
      simp only [hspan] at hstored
      have hrest : rest = first := by simpa using (span_dot_spec hspan).1
      unfold isFieldName
      rw [String.toList_ofList, hrest]
      exact hstored
    · cases hown
  · cases hown

namespace Known

variable {known : Known} {pattern : Pattern} {sure : Bool}

/-- Each test of a pattern whose keys a policy may name is of stored
fields. -/
theorem wellNamed_tests (hkeys : ∀ pair ∈ pattern, isPolicyKey pair.1 = true) :
    (Condition.all (known.tests pattern)).WellNamed := by
  rw [Condition.wellNamed_all]
  intro test hmem
  obtain ⟨pair, hpair, name, hfact, rfl⟩ := mem_tests_iff.mp hmem
  intro field hfield
  rw [Condition.fields_ofPair, List.mem_singleton] at hfield
  subst hfield
  exact isFieldName_of_ownField (factOf_field_iff.mp hfact).2.2 (hkeys pair hpair)

/-- The condition of a granted pattern whose keys a policy may name is of
stored fields. -/
theorem wellNamed_granted (hkeys : ∀ pair ∈ pattern, isPolicyKey pair.1 = true) :
    (known.granted sure pattern).WellNamed := by
  unfold granted
  split
  · exact wellNamed_tests hkeys
  · intro field hfield
    cases hfield

/-- The condition of an excluded pattern whose keys a policy may name is of
stored fields. -/
theorem wellNamed_excluded (hkeys : ∀ pair ∈ pattern, isPolicyKey pair.1 = true) :
    (known.excluded sure pattern).WellNamed := by
  unfold excluded
  split
  · exact wellNamed_tests hkeys
  · intro field hfield
    cases hfield

end Known

namespace Policy

variable {policy : Policy} {known : Known} {entity : Query} {sure : Bool}

/-- **The condition of a well formed policy is of stored fields**, in both
its forms. -/
theorem wellNamed_conditionWith (hwell : policy.WellFormed) :
    (policy.conditionWith known sure).WellNamed := by
  have hkeys : ∀ pattern ∈ policy.patterns, ∀ pair ∈ pattern, isPolicyKey pair.1 = true :=
    fun pattern hmem pair hpair =>
      hwell pair.1 (List.mem_flatMap.mpr ⟨pattern, hmem, List.mem_map_of_mem hpair⟩)
  clear hwell
  induction policy with
  | grant permission =>
    show (Condition.any (permission.map (known.granted sure))).WellNamed
    rw [Condition.wellNamed_any]
    intro condition hmem
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact Known.wellNamed_granted (hkeys pattern hpattern)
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

/-- The policy's condition is of stored fields where the policy is well
formed. -/
theorem wellNamed_condition (hwell : policy.WellFormed) : (policy.condition known).WellNamed :=
  wellNamed_conditionWith hwell

/-- The sure condition of a policy is of stored fields where the policy is
well formed. -/
theorem wellNamed_sufficient (hwell : policy.WellFormed) :
    (policy.sufficient known).WellNamed :=
  wellNamed_conditionWith hwell

end Policy

/-! ## The three outcomes -/

namespace Condition

variable {condition first second inner : Condition} {entity : Query}

/-- "And", with a side that is settled folded away. -/
def conj (first second : Condition) : Condition :=
  if first = never ∨ second = never then never
  else if first = always then second
  else if second = always then first
  else and first second

/-- "Or", with a side that is settled folded away. -/
def disj (first second : Condition) : Condition :=
  if first = always ∨ second = always then always
  else if first = never then second
  else if second = never then first
  else or first second

/-- "Not", with what is settled folded away. -/
def neg (inner : Condition) : Condition :=
  if inner = always then never
  else if inner = never then always
  else not inner

/--
**A condition with what is settled folded away.** An "and" with a side
that no entity satisfies is `never`, and a side that every entity satisfies
is dropped from it. An "or" with a side that every entity satisfies is
`always`, and a side that no entity satisfies is dropped from it. "Not" of
`always` is `never`, and "not" of `never` is `always`.
-/
def simplify : Condition → Condition
  | and first second => conj first.simplify second.simplify
  | or first second => disj first.simplify second.simplify
  | not inner => neg inner.simplify
  | always => always
  | never => never
  | equals field value => equals field value
  | oneOf field values => oneOf field values
  | present field => present field

/-- The folded "and" holds exactly when both sides hold. -/
theorem holds_conj_iff :
    (conj first second).Holds entity ↔ first.Holds entity ∧ second.Holds entity := by
  unfold conj
  split
  · rename_i hnever
    rcases hnever with rfl | rfl
    · simp [not_holds_never]
    · simp [not_holds_never]
  · split
    · rename_i halways
      subst halways
      simp [holds_always]
    · split
      · rename_i halways
        subst halways
        simp [holds_always]
      · exact holds_and_iff

/-- The folded "or" holds exactly when one of the two sides holds. -/
theorem holds_disj_iff :
    (disj first second).Holds entity ↔ first.Holds entity ∨ second.Holds entity := by
  unfold disj
  split
  · rename_i halways
    rcases halways with rfl | rfl
    · simp [holds_always]
    · simp [holds_always]
  · split
    · rename_i hnever
      subst hnever
      simp [not_holds_never]
    · split
      · rename_i hnever
        subst hnever
        simp [not_holds_never]
      · exact holds_or_iff

/-- The folded "not" holds exactly when what is negated does not. -/
theorem holds_neg_iff : (neg inner).Holds entity ↔ ¬ inner.Holds entity := by
  unfold neg
  split
  · rename_i halways
    subst halways
    simp [holds_always, not_holds_never]
  · split
    · rename_i hnever
      subst hnever
      simp [holds_always, not_holds_never]
    · exact holds_not_iff

/-- **Folding changes no answer.** An entity satisfies the folded condition
exactly when it satisfies the condition. -/
theorem holds_simplify_iff : condition.simplify.Holds entity ↔ condition.Holds entity := by
  induction condition with
  | always => exact Iff.rfl
  | never => exact Iff.rfl
  | equals field value => exact Iff.rfl
  | oneOf field values => exact Iff.rfl
  | present field => exact Iff.rfl
  | and first second ihFirst ihSecond =>
    show (conj first.simplify second.simplify).Holds entity ↔ _
    rw [holds_conj_iff, ihFirst, ihSecond, holds_and_iff]
  | or first second ihFirst ihSecond =>
    show (disj first.simplify second.simplify).Holds entity ↔ _
    rw [holds_disj_iff, ihFirst, ihSecond, holds_or_iff]
  | not inner ih =>
    show (neg inner.simplify).Holds entity ↔ _
    rw [holds_neg_iff, ih, holds_not_iff]

/-- Whether a condition has neither `always` nor `never` in it, computed. -/
def plain : Condition → Bool
  | always => false
  | never => false
  | equals _ _ => true
  | oneOf _ _ => true
  | present _ => true
  | and first second => first.plain && second.plain
  | or first second => first.plain && second.plain
  | not inner => inner.plain

/-- **A plain condition** has neither `always` nor `never` in it: it is made
of tests of fields alone. -/
def Plain (condition : Condition) : Prop :=
  condition.plain = true

/-- Whether a condition is plain can be computed. -/
instance decidablePlain (condition : Condition) : Decidable condition.Plain :=
  inferInstanceAs (Decidable (condition.plain = true))

/-- The three outcomes of a condition: every entity satisfies it, none
does, or it is plain. -/
def Settled (condition : Condition) : Prop :=
  condition = always ∨ condition = never ∨ condition.Plain

/-- The folded "and" of two conditions that each have one of the three
outcomes has one of them. -/
theorem Settled.conj (hfirst : first.Settled) (hsecond : second.Settled) :
    (conj first second).Settled := by
  unfold Condition.conj
  split
  · exact .inr (.inl rfl)
  · rename_i hnever
    split
    · exact hsecond
    · rename_i hfirstAlways
      split
      · exact hfirst
      · rename_i hsecondAlways
        rcases hfirst with rfl | rfl | hfirst
        · exact absurd rfl hfirstAlways
        · exact absurd (.inl rfl) hnever
        · rcases hsecond with rfl | rfl | hsecond
          · exact absurd rfl hsecondAlways
          · exact absurd (.inr rfl) hnever
          · exact .inr (.inr (Bool.and_eq_true_iff.mpr ⟨hfirst, hsecond⟩))

/-- The folded "or" of two conditions that each have one of the three
outcomes has one of them. -/
theorem Settled.disj (hfirst : first.Settled) (hsecond : second.Settled) :
    (disj first second).Settled := by
  unfold Condition.disj
  split
  · exact .inl rfl
  · rename_i halways
    split
    · exact hsecond
    · rename_i hfirstNever
      split
      · exact hfirst
      · rename_i hsecondNever
        rcases hfirst with rfl | rfl | hfirst
        · exact absurd (.inl rfl) halways
        · exact absurd rfl hfirstNever
        · rcases hsecond with rfl | rfl | hsecond
          · exact absurd (.inr rfl) halways
          · exact absurd rfl hsecondNever
          · exact .inr (.inr (Bool.and_eq_true_iff.mpr ⟨hfirst, hsecond⟩))

/-- The folded "not" of a condition that has one of the three outcomes has
one of them. -/
theorem Settled.neg (hinner : inner.Settled) : (neg inner).Settled := by
  unfold Condition.neg
  split
  · exact .inr (.inl rfl)
  · rename_i halways
    split
    · exact .inl rfl
    · rename_i hnever
      rcases hinner with rfl | rfl | hinner
      · exact absurd rfl halways
      · exact absurd rfl hnever
      · exact .inr (.inr hinner)

/--
**The three outcomes.** A folded condition is `always`, or `never`, or is
plain.
-/
theorem settled_simplify (condition : Condition) : condition.simplify.Settled := by
  induction condition with
  | always => exact .inl rfl
  | never => exact .inr (.inl rfl)
  | equals field value => exact .inr (.inr rfl)
  | oneOf field values => exact .inr (.inr rfl)
  | present field => exact .inr (.inr rfl)
  | and first second ihFirst ihSecond => exact ihFirst.conj ihSecond
  | or first second ihFirst ihSecond => exact ihFirst.disj ihSecond
  | not inner ih => exact ih.neg

/-- The folded "and" tests no field that neither side tests. -/
theorem fields_conj {field : String} (hmem : field ∈ (conj first second).fields) :
    field ∈ first.fields ∨ field ∈ second.fields := by
  unfold conj at hmem
  split at hmem
  · cases hmem
  · split at hmem
    · exact .inr hmem
    · split at hmem
      · exact .inl hmem
      · exact List.mem_append.mp hmem

/-- The folded "or" tests no field that neither side tests. -/
theorem fields_disj {field : String} (hmem : field ∈ (disj first second).fields) :
    field ∈ first.fields ∨ field ∈ second.fields := by
  unfold disj at hmem
  split at hmem
  · cases hmem
  · split at hmem
    · exact .inr hmem
    · split at hmem
      · exact .inl hmem
      · exact List.mem_append.mp hmem

/-- The folded "not" tests no field that what is negated does not test. -/
theorem fields_neg {field : String} (hmem : field ∈ (neg inner).fields) :
    field ∈ inner.fields := by
  unfold neg at hmem
  split at hmem
  · cases hmem
  · split at hmem
    · cases hmem
    · exact hmem

/-- A folded condition tests no field that the condition does not test. -/
theorem fields_simplify {field : String} (hmem : field ∈ condition.simplify.fields) :
    field ∈ condition.fields := by
  induction condition with
  | always => exact hmem
  | never => exact hmem
  | equals name value => exact hmem
  | oneOf name values => exact hmem
  | present name => exact hmem
  | and first second ihFirst ihSecond =>
    rcases fields_conj hmem with hfirst | hsecond
    · exact List.mem_append.mpr (.inl (ihFirst hfirst))
    · exact List.mem_append.mpr (.inr (ihSecond hsecond))
  | or first second ihFirst ihSecond =>
    rcases fields_disj hmem with hfirst | hsecond
    · exact List.mem_append.mpr (.inl (ihFirst hfirst))
    · exact List.mem_append.mpr (.inr (ihSecond hsecond))
  | not inner ih => exact ih (fields_neg hmem)

/-- A folded condition of stored fields is of stored fields. -/
theorem WellNamed.simplify (hnamed : condition.WellNamed) : condition.simplify.WellNamed :=
  fun field hmem => hnamed field (fields_simplify hmem)

/-! ## A condition, given what another fixes -/

/--
**A condition, given the values that some fields have.** A test of a field
whose value is given is settled: it becomes `always` where the given value
passes it, and `never` where it does not.
-/
def given (fixed : List (String × Value)) : Condition → Condition
  | equals field value =>
    match fixed.lookup field with
    | some held => if value = held then always else never
    | none => equals field value
  | oneOf field values =>
    match fixed.lookup field with
    | some held => if held ∈ values then always else never
    | none => oneOf field values
  | present field =>
    match fixed.lookup field with
    | some _ => always
    | none => present field
  | and first second => and (first.given fixed) (second.given fixed)
  | or first second => or (first.given fixed) (second.given fixed)
  | not inner => not (inner.given fixed)
  | always => always
  | never => never

/-- **Giving values changes no answer for an entity that has them.** -/
theorem holds_given_iff {fixed : List (String × Value)}
    (hfixed : ∀ pair ∈ fixed, entity (markField pair.1) = some pair.2) :
    (condition.given fixed).Holds entity ↔ condition.Holds entity := by
  induction condition with
  | always => exact Iff.rfl
  | never => exact Iff.rfl
  | equals field value =>
    cases hlookup : fixed.lookup field with
    | none => simp only [given, hlookup]
    | some held =>
      have hheld := hfixed (field, held) (mem_of_lookup_eq_some hlookup)
      simp only [given, hlookup]
      by_cases hsame : value = held
      · simp [hsame, holds_always, holds_equals_iff, hheld]
      · simp only [hsame, ↓reduceIte, holds_equals_iff, hheld, Option.some.injEq]
        exact ⟨fun h => absurd h not_holds_never, fun h => absurd h.symm hsame⟩
  | oneOf field values =>
    cases hlookup : fixed.lookup field with
    | none => simp only [given, hlookup]
    | some held =>
      have hheld := hfixed (field, held) (mem_of_lookup_eq_some hlookup)
      simp only [given, hlookup]
      by_cases hmem : held ∈ values
      · simp only [hmem, ↓reduceIte, holds_oneOf_iff, hheld, Option.some.injEq]
        exact ⟨fun _ => ⟨held, hmem, rfl⟩, fun _ => holds_always⟩
      · simp only [hmem, ↓reduceIte, holds_oneOf_iff, hheld, Option.some.injEq]
        exact ⟨fun h => absurd h not_holds_never,
          fun ⟨value, hvalue, hsame⟩ => absurd (hsame ▸ hvalue) hmem⟩
  | present field =>
    cases hlookup : fixed.lookup field with
    | none => simp only [given, hlookup]
    | some held =>
      have hheld := hfixed (field, held) (mem_of_lookup_eq_some hlookup)
      simp only [given, hlookup, holds_present_iff, hheld]
      exact ⟨fun _ => ⟨held, rfl⟩, fun _ => holds_always⟩
  | and first second ihFirst ihSecond =>
    show ((first.given fixed).and (second.given fixed)).Holds entity ↔ _
    rw [holds_and_iff, ihFirst, ihSecond, holds_and_iff]
  | or first second ihFirst ihSecond =>
    show ((first.given fixed).or (second.given fixed)).Holds entity ↔ _
    rw [holds_or_iff, ihFirst, ihSecond, holds_or_iff]
  | not inner ih =>
    show ((inner.given fixed).not).Holds entity ↔ _
    rw [holds_not_iff, ih, holds_not_iff]

/-- A condition, given values, tests no field that the condition does not
test. -/
theorem fields_given {fixed : List (String × Value)} {field : String}
    (hmem : field ∈ (condition.given fixed).fields) : field ∈ condition.fields := by
  induction condition with
  | always => exact hmem
  | never => exact hmem
  | equals name value =>
    cases hlookup : fixed.lookup name with
    | none =>
      simp only [given, hlookup] at hmem
      exact hmem
    | some held =>
      simp only [given, hlookup] at hmem
      split at hmem <;> cases hmem
  | oneOf name values =>
    cases hlookup : fixed.lookup name with
    | none =>
      simp only [given, hlookup] at hmem
      exact hmem
    | some held =>
      simp only [given, hlookup] at hmem
      split at hmem <;> cases hmem
  | present name =>
    cases hlookup : fixed.lookup name with
    | none =>
      simp only [given, hlookup] at hmem
      exact hmem
    | some held =>
      simp only [given, hlookup] at hmem
      cases hmem
  | and first second ihFirst ihSecond =>
    rcases List.mem_append.mp hmem with hfirst | hsecond
    · exact List.mem_append.mpr (.inl (ihFirst hfirst))
    · exact List.mem_append.mpr (.inr (ihSecond hsecond))
  | or first second ihFirst ihSecond =>
    rcases List.mem_append.mp hmem with hfirst | hsecond
    · exact List.mem_append.mpr (.inl (ihFirst hfirst))
    · exact List.mem_append.mpr (.inr (ihSecond hsecond))
  | not inner ih => exact ih hmem

/-- A condition of stored fields, given values, is of stored fields. -/
theorem WellNamed.given (hnamed : condition.WellNamed) (fixed : List (String × Value)) :
    (condition.given fixed).WellNamed :=
  fun field hmem => hnamed field (fields_given hmem)

/--
**The second of two conditions may be folded with what the first fixes.**
An entity satisfies the first condition and the second, folded with what the
first fixes, exactly when it satisfies both as they are.
-/
theorem holds_and_given_iff :
    (first.and (second.given first.fixed).simplify).Holds entity ↔
      (first.and second).Holds entity := by
  rw [holds_and_iff, holds_and_iff]
  constructor
  · rintro ⟨hfirst, hsecond⟩
    exact ⟨hfirst, (holds_given_iff (holds_fixed hfirst)).mp (holds_simplify_iff.mp hsecond)⟩
  · rintro ⟨hfirst, hsecond⟩
    exact ⟨hfirst, holds_simplify_iff.mpr ((holds_given_iff (holds_fixed hfirst)).mpr hsecond)⟩

end Condition

/-! ## The smallest condition -/

/-- A pattern that gives each key once gives each of its keys the value of
the pair. -/
theorem queryOf_of_mem {pattern : Pattern} (honce : (Pattern.keys pattern).Nodup)
    {pair : Key × Value} (hpair : pair ∈ pattern) : queryOf pattern pair.1 = some pair.2 := by
  induction pattern with
  | nil => cases hpair
  | cons head rest ih =>
    obtain ⟨key, value⟩ := head
    have hnodup : key ∉ Pattern.keys rest ∧ (Pattern.keys rest).Nodup := List.nodup_cons.mp honce
    show ((key, value) :: rest).lookup pair.1 = some pair.2
    rw [List.lookup_cons]
    rcases List.mem_cons.mp hpair with rfl | hrest
    · simp
    · have hne : (pair.1 == key) = false :=
        beq_eq_false_iff_ne.mpr fun hsame => hnodup.1 (hsame ▸ List.mem_map_of_mem hrest)
      rw [hne]
      exact ih hnodup.2 hrest

namespace Known

variable {known : Known} {entity other : Query} {pattern : Pattern} {key : Key} {name : String}

/-- A key that reads a field of the entity itself is not unread. -/
theorem factOf_ne_unread_of_ownField (hown : ownField key = some name) :
    known.factOf key ≠ .unread := by
  intro hfact
  rcases of_factOf_unread hfact with hsource | ⟨hsource, hactor⟩
  · rw [sourceOf_of_ownField hown] at hsource
    cases hsource
  · have hfield : known.factOf key = .field name := factOf_field_iff.mpr ⟨hsource, hactor, hown⟩
    rw [hfield] at hfact
    cases hfact

/-- A key of a record that is settled before the store is read is known. -/
theorem factOf_of_settles {record : String} (hrecord : recordOf key = some record)
    (hsettles : known.settles record = true) : known.factOf key = .known :=
  factOf_known_iff.mpr
    (.inr (.inr ⟨sourceOf_of_recordOf hrecord, .inr ⟨record, hrecord, hsettles⟩⟩))

/--
**An entity with the unread facts that a pattern asks for.** It has the
fields of the entity itself, each record that is settled for the request,
and for each unread key the value that the pattern gives the key.
-/
def supply (known : Known) (pattern : Pattern) (entity : Query) : Query := fun key =>
  if known.factOf key = .unread then queryOf pattern key
  else if (ownField key).isSome then entity key
  else known.stand key

/-- The entity that is supplied is an entity of the request. -/
theorem of_supply : known.Of (known.supply pattern entity) := by
  intro key record hrecord hsettles
  unfold supply
  rw [factOf_of_settles hrecord hsettles, ownField_of_recordOf hrecord]
  rfl

/-- The entity that is supplied has the fields of the entity itself. -/
theorem supply_of_ownField (hown : ownField key = some name) :
    known.supply pattern entity key = entity key := by
  unfold supply
  split
  · rename_i hfact
    exact absurd hfact (factOf_ne_unread_of_ownField hown)
  · rw [hown]
    rfl

/-- What is gathered for the entity that is supplied meets each unread pair
of the pattern, where the pattern gives each key once. -/
theorem meets_supply (honce : (Pattern.keys pattern).Nodup) {pair : Key × Value}
    (hpair : pair ∈ pattern) (hfact : known.factOf pair.1 = .unread) :
    meets (gather known.message known.actor (known.supply pattern entity) pair.1) pair.2 =
      true := by
  rw [gather_of_unread hfact]
  unfold supply
  split
  · rw [queryOf_of_mem honce hpair]
    exact decide_eq_true (.inr rfl)
  · rename_i hnot
    exact absurd hfact hnot

/-- Two entities with the same fields of their own pass the tests of a
pattern alike. -/
theorem holds_tests_congr (hsame : ∀ key name, ownField key = some name → other key = entity key) :
    (Condition.all (known.tests pattern)).Holds other ↔
      (Condition.all (known.tests pattern)).Holds entity := by
  rw [holds_tests_iff, holds_tests_iff]
  have hfield : ∀ (pair : Key × Value) (name : String), known.factOf pair.1 = .field name →
      other (markField name) = entity (markField name) := by
    intro pair name hfact
    have hown := (factOf_field_iff.mp hfact).2.2
    have hkey := markField_of_ownField hown
    rw [hkey]
    exact hsame pair.1 name hown
  constructor
  · intro hall pair hpair name hfact
    rw [← hfield pair name hfact]
    exact hall pair hpair name hfact
  · intro hall pair hpair name hfact
    rw [hfield pair name hfact]
    exact hall pair hpair name hfact

end Known

namespace Policy

variable {policy : Policy} {known : Known} {entity : Query}

/--
An entity that satisfies the policy's condition does so by a granted
pattern. Where each excluded pattern that bites is covered, the policy
allows every entity of the request that has the same fields of its own, and
for which what is gathered meets each unread pair of that pattern.
-/
theorem exists_granted_of_holds_condition
    (hexclusions : ∀ pattern ∈ policy.exclusions, known.bites pattern = true →
      known.covers pattern = true)
    (hholds : (policy.condition known).Holds entity) :
    ∃ pattern ∈ policy.grants, ∀ other, known.Of other →
      (∀ key name, ownField key = some name → other key = entity key) →
      (∀ pair ∈ pattern, known.factOf pair.1 = .unread →
        meets (gather known.message known.actor other pair.1) pair.2 = true) →
      policy.AllowsEntity known.message known.actor other := by
  unfold condition at hholds
  induction policy with
  | grant permission =>
    obtain ⟨condition, hmem, hcondition⟩ := Condition.holds_any_iff.mp hholds
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    refine ⟨pattern, hpattern, fun other hof hsame hunread => ⟨pattern, hpattern, ?_⟩⟩
    unfold Known.granted at hcondition
    split at hcondition
    · rename_i hboth
      exact Known.matches_of_left hof (Bool.and_eq_true_iff.mp hboth).1
        ((Known.holds_tests_congr hsame).mpr hcondition) hunread
    · exact absurd hcondition Condition.not_holds_never
  | union first second ihFirst ihSecond =>
    rcases Condition.holds_or_iff.mp hholds with hfirst | hsecond
    · obtain ⟨pattern, hpattern, hallows⟩ := ihFirst
        (fun pattern hmem => hexclusions pattern (List.mem_append.mpr (.inl hmem))) hfirst
      exact ⟨pattern, List.mem_append.mpr (.inl hpattern),
        fun other hof hsame hunread => .inl (hallows other hof hsame hunread)⟩
    · obtain ⟨pattern, hpattern, hallows⟩ := ihSecond
        (fun pattern hmem => hexclusions pattern (List.mem_append.mpr (.inr hmem))) hsecond
      exact ⟨pattern, List.mem_append.mpr (.inr hpattern),
        fun other hof hsame hunread => .inr (hallows other hof hsame hunread)⟩
  | excluding base excluded ih =>
    obtain ⟨hbase, hrest⟩ := Condition.holds_and_iff.mp hholds
    obtain ⟨pattern, hpattern, hallows⟩ := ih
      (fun pattern hmem => hexclusions pattern (List.mem_append.mpr (.inl hmem))) hbase
    refine ⟨pattern, hpattern, fun other hof hsame hunread =>
      ⟨hallows other hof hsame hunread, ?_⟩⟩
    rintro ⟨asked, hmem, hmatch⟩
    obtain ⟨taken, htaken, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hbites, htests⟩ := Known.bites_of_matches hof hmatch
    have hcovers := hexclusions taken (List.mem_append.mpr (.inr htaken)) hbites
    have hleaves := Condition.holds_all_iff.mp hrest _ (List.mem_map.mpr ⟨taken, htaken, rfl⟩)
    unfold Known.excluded at hleaves
    simp only [hbites, hcovers, Bool.or_true, Bool.and_self, ↓reduceIte] at hleaves
    exact Condition.holds_not_iff.mp hleaves ((Known.holds_tests_congr hsame).mp htests)

/--
**The policy's condition is the smallest.** Take a policy whose granted
patterns each give each key once, and whose excluded patterns that bite are
covered. A condition of stored fields that is sound for the entities of the
request is weaker than the policy's condition: every entity that satisfies
the policy's condition satisfies it. So no sound condition of stored fields
takes out an entity that the policy's condition leaves in.
-/
theorem weaker_condition_of_sound {other : Condition}
    (honce : ∀ pattern ∈ policy.grants, (Pattern.keys pattern).Nodup)
    (hexclusions : ∀ pattern ∈ policy.exclusions, known.bites pattern = true →
      known.covers pattern = true)
    (hnamed : other.WellNamed)
    (hsound : other.Sound fun entity =>
      known.Of entity ∧ policy.AllowsEntity known.message known.actor entity) :
    other.Weaker (policy.condition known) := by
  intro entity hholds
  obtain ⟨pattern, hpattern, hallows⟩ := exists_granted_of_holds_condition hexclusions hholds
  have hsupplied : other.Holds (known.supply pattern entity) :=
    hsound _ ⟨Known.of_supply, hallows _ Known.of_supply
      (fun _ _ hown => Known.supply_of_ownField hown)
      (fun _ hpair hfact => Known.meets_supply (honce pattern hpattern) hpair hfact)⟩
  have hsame : other.holds (known.supply pattern entity) = other.holds entity :=
    Condition.holds_congr fun field hfield =>
      Known.supply_of_ownField (ownField_markField (hnamed field hfield))
  unfold Condition.Holds at hsupplied ⊢
  rw [← hsame]
  exact hsupplied

/-- A granted pattern of a policy is a pattern of it. -/
theorem mem_patterns_of_mem_grants {pattern : Pattern} (hmem : pattern ∈ policy.grants) :
    pattern ∈ policy.patterns := by
  induction policy with
  | grant permission => exact hmem
  | union first second ihFirst ihSecond =>
    rcases List.mem_append.mp hmem with hfirst | hsecond
    · exact List.mem_append.mpr (.inl (ihFirst hfirst))
    · exact List.mem_append.mpr (.inr (ihSecond hsecond))
  | excluding base excluded ih => exact List.mem_append.mpr (.inl (ih hmem))

/--
**For a policy that can be defined, the policy's condition is the
smallest**, where its excluded patterns that bite are covered: a condition
of stored fields that is sound for the entities of the request is weaker
than the policy's condition.
-/
theorem Definable.weaker_condition_of_sound {other : Condition} (hdefinable : policy.Definable)
    (hexclusions : ∀ pattern ∈ policy.exclusions, known.bites pattern = true →
      known.covers pattern = true)
    (hnamed : other.WellNamed)
    (hsound : other.Sound fun entity =>
      known.Of entity ∧ policy.AllowsEntity known.message known.actor entity) :
    other.Weaker (policy.condition known) :=
  Policy.weaker_condition_of_sound
    (fun pattern hmem => hdefinable.2 pattern (mem_patterns_of_mem_grants hmem))
    hexclusions hnamed hsound

end Policy

/-! ## The answer before a read -/

namespace Policy

variable {policy : Policy} {known : Known} {entity : Query} {entities : List Query}
variable {operation : EntityOperation} {store : Store}

/--
**Refused before a read.** Where the policy's condition folds to `never`,
the policy allows no entity of the request.
-/
theorem not_allowsEntity_of_never (hnever : (policy.condition known).simplify = .never)
    (hof : known.Of entity) : ¬ policy.AllowsEntity known.message known.actor entity := by
  intro hallows
  have hholds := Condition.holds_simplify_iff.mpr (holds_condition_of_allowsEntity hof hallows)
  rw [hnever] at hholds
  exact Condition.not_holds_never hholds

/--
**Allowed before a read.** Where the sure condition of the policy folds to
`always`, the policy allows every entity of the request.
-/
theorem allowsEntity_of_always (halways : (policy.sufficient known).simplify = .always)
    (hof : known.Of entity) : policy.AllowsEntity known.message known.actor entity := by
  apply allowsEntity_of_holds_sufficient hof
  rw [← Condition.holds_simplify_iff, halways]
  exact Condition.holds_always

/-- Where the policy's condition folds to `never`, the policy allows no
operation whose entities are entities of the request. -/
theorem not_allowsOperation_of_never (hnever : (policy.condition known).simplify = .never)
    (hof : ∀ entity ∈ operation.entities, known.Of entity) :
    ¬ policy.AllowsOperation known.message known.actor operation := by
  cases operation with
  | load stored => exact not_allowsEntity_of_never hnever (hof stored List.mem_cons_self)
  | remove stored => exact not_allowsEntity_of_never hnever (hof stored List.mem_cons_self)
  | create created => exact not_allowsEntity_of_never hnever (hof created List.mem_cons_self)
  | update stored updated =>
    exact fun hboth => not_allowsEntity_of_never hnever (hof stored List.mem_cons_self) hboth.1

/-- Where the sure condition of the policy folds to `always`, the policy
allows every operation whose entities are entities of the request. -/
theorem allowsOperation_of_always (halways : (policy.sufficient known).simplify = .always)
    (hof : ∀ entity ∈ operation.entities, known.Of entity) :
    policy.AllowsOperation known.message known.actor operation := by
  cases operation with
  | load stored => exact allowsEntity_of_always halways (hof stored List.mem_cons_self)
  | remove stored => exact allowsEntity_of_always halways (hof stored List.mem_cons_self)
  | create created => exact allowsEntity_of_always halways (hof created List.mem_cons_self)
  | update stored updated =>
    exact ⟨allowsEntity_of_always halways (hof stored List.mem_cons_self),
      allowsEntity_of_always halways (hof updated (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/--
**A list that is empty before the store is read.** Where the policy's
condition folds to `never`, and each entity that the application's query
matches is an entity of the request, the list is empty.
-/
theorem visible_eq_nil_of_never (hnever : (policy.condition known).simplify = .never)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    policy.visible known.message known.actor entities = [] := by
  unfold visible
  rw [List.filter_eq_nil_iff]
  intro entity hmem hcheck
  exact not_allowsEntity_of_never hnever (hof entity hmem) (of_decide_eq_true hcheck)

/-- Where the sure condition of the policy folds to `always`, and each
entity that the application's query matches is an entity of the request,
the list is every entity that the query matches. -/
theorem visible_eq_self_of_always (halways : (policy.sufficient known).simplify = .always)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    policy.visible known.message known.actor entities = entities := by
  unfold visible
  rw [List.filter_eq_self]
  intro entity hmem
  exact decide_eq_true (allowsEntity_of_always halways (hof entity hmem))

/-! ## The lists of one policy -/

/--
**The policy's condition changes no list.** Where the store keeps the
contract, the policy is well formed, and each entity that the application's
query matches is an entity of the request, the list of what the store gives
for the policy's condition is the list of the entities that the query
matches.
-/
theorem visible_read_condition (hkeeps : store.Keeps) (hwell : policy.WellFormed)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    policy.visible known.message known.actor (store.read entities (policy.condition known)) =
      policy.visible known.message known.actor entities :=
  visible_read hkeeps (wellNamed_condition hwell) (soundOn_condition hof)

/-- The policy's condition, with what is settled folded away, changes no
list, where the store keeps the contract, the policy is well formed, and
each entity that the application's query matches is an entity of the
request. -/
theorem visible_read_simplify (hkeeps : store.Keeps) (hwell : policy.WellFormed)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    policy.visible known.message known.actor
        (store.read entities (policy.condition known).simplify) =
      policy.visible known.message known.actor entities :=
  visible_read hkeeps (wellNamed_condition hwell).simplify
    ((soundOn_condition hof).weaker fun _ hholds => Condition.holds_simplify_iff.mpr hholds)

/--
**For a covered policy, what the store gives is the list.** Where the
policy is covered by what is known, the store can test the policy's
condition and makes that test as this specification does, and each entity
that the application's query matches is an entity of the request, what the
store gives for the policy's condition is already the list.
-/
theorem read_condition_eq_visible (hcovered : policy.Covered known)
    (hfits : (policy.condition known).fits store.abilities = true)
    (hstore : ∀ entity ∈ entities,
      store.test (policy.condition known) entity = (policy.condition known).holds entity)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    store.read entities (policy.condition known) =
      policy.visible known.message known.actor entities := by
  unfold visible
  refine Store.read_eq_filter_of_exact ?_ ?_
  · rw [Store.sent_of_fits hfits]
    exact hstore
  · rw [Store.sent_of_fits hfits]
    intro entity hmem
    show decide (policy.AllowsEntity known.message known.actor entity) = true ↔ _
    rw [decide_eq_true_iff]
    exact allowsEntity_iff_holds_condition hcovered (hof entity hmem)

/--
**A list by key, of the policy's condition.** Where the store keeps the
contract, the policy is well formed, every entity of the kind carries each
required attribute, and each entity of the kind is an entity of the
request, a list that the store answers for the parts of the policy's
condition, folded, is the list of the entities of the kind.
-/
theorem list_condition_eq_some {keys : Keys} {answer : List Query} (hkeeps : store.Keeps)
    (hwell : policy.WellFormed) (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hlist : keys.list store entities (policy.condition known).simplify.parts
      (fun entity => decide (policy.AllowsOperation known.message known.actor (.load entity))) =
        some answer) :
    answer = policy.visible known.message known.actor entities :=
  Keys.list_parts_eq_some hkeeps (wellNamed_condition hwell).simplify hcarries
    (fun entity hmem hcheck => Condition.holds_simplify_iff.mpr
      (holds_condition_of_allowsEntity (hof entity hmem) (of_decide_eq_true hcheck)))
    hlist

end Policy

/-! ## A request in a context -/

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy} {user : Actor}
variable {context : Scope} {entityKind : EntityKind} {known : Known} {entity : Query}
variable {limits : Limits} {who : Identification} {entities : List Query} {store : Store}
variable {operation : EntityOperation}

/--
**The condition of a request in a context**: the context's condition, and
the condition of the pinned policy of the user's reach, given what the
context's condition fixes, with what is settled folded away.
-/
def conditionIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (user : Actor)
    (context : Scope) (entityKind : EntityKind) (known : Known) : Condition :=
  ((kinds.withinCondition (dir.withinContext context) entityKind).and
    (((dir.pinnedEntity kinds owned user entityKind).condition known).given
      (kinds.withinCondition (dir.withinContext context) entityKind).fixed)).simplify

/--
**The sure condition of the policy's part, in a context**: the sure
condition of the pinned policy of the user's reach, given what the
context's condition fixes, with what is settled folded away.
-/
def sufficientIn (dir : Directory) (kinds : Kinds) (owned : Actor → Policy) (user : Actor)
    (context : Scope) (entityKind : EntityKind) (known : Known) : Condition :=
  (((dir.pinnedEntity kinds owned user entityKind).sufficient known).given
    (kinds.withinCondition (dir.withinContext context) entityKind).fixed).simplify

/-- An entity satisfies the condition of a request in a context exactly
when it is within the context and satisfies the condition of the pinned
policy of the user's reach. -/
theorem holds_conditionIn_iff :
    (dir.conditionIn kinds owned user context entityKind known).Holds entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ((dir.pinnedEntity kinds owned user entityKind).condition known).Holds entity := by
  unfold conditionIn
  rw [Condition.holds_simplify_iff, Condition.holds_and_iff]
  constructor
  · rintro ⟨hwithin, hpolicy⟩
    exact ⟨Kinds.holds_withinCondition_iff.mp hwithin,
      (Condition.holds_given_iff (Condition.holds_fixed hwithin)).mp hpolicy⟩
  · rintro ⟨hwithin, hpolicy⟩
    have hholds := Kinds.holds_withinCondition_iff.mpr hwithin
    exact ⟨hholds, (Condition.holds_given_iff (Condition.holds_fixed hholds)).mpr hpolicy⟩

/--
**The condition of a request in a context is sound.** Each entity of the
request that is allowed in the context satisfies it. The system values say
which chosen kinds the context gives, the facts about the request state no
ownership field, and no scope that an actor is held in gives a kind the id
`*`.
-/
theorem holds_conditionIn_of_allowsEntityIn
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hof : known.Of entity)
    (hallows : dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor
      entity) :
    (dir.conditionIn kinds owned user context entityKind known).Holds entity := by
  obtain ⟨hwithin, hpinned⟩ := (allowsEntityIn_iff_pinnedEntity hplaced hfields hstar).mp hallows
  exact holds_conditionIn_iff.mpr ⟨hwithin, Policy.holds_condition_of_allowsEntity hof hpinned⟩

/--
**The condition of a request in a context is of stored fields**, where the
policy of each actor can be defined and the configuration is well named.
-/
theorem wellNamed_conditionIn (hall : ∀ actor, (owned actor).Definable)
    (hwell : kinds.WellNamed) :
    (dir.conditionIn kinds owned user context entityKind known).WellNamed := by
  unfold conditionIn
  apply Condition.WellNamed.simplify
  rw [Condition.wellNamed_and]
  exact ⟨Kinds.wellNamed_withinCondition hwell,
    (Policy.wellNamed_condition (definable_pinnedEntity hall hwell).1).given _⟩

/--
**The condition of a request in a context is exact where the pinned policy
is covered.** An entity of the request is allowed in the context exactly
when it satisfies the condition. The pinned policy of the user's reach is
covered by what is known, the system values say which chosen kinds the
context gives, the facts about the request state no ownership field, and no
scope that an actor is held in gives a kind the id `*`.
-/
theorem allowsEntityIn_iff_holds_conditionIn
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcovered : (dir.pinnedEntity kinds owned user entityKind).Covered known)
    (hof : known.Of entity) :
    dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor entity ↔
      (dir.conditionIn kinds owned user context entityKind known).Holds entity := by
  rw [allowsEntityIn_iff_pinnedEntity hplaced hfields hstar, holds_conditionIn_iff,
    Policy.allowsEntity_iff_holds_condition hcovered hof]

/--
**Allowed by the sure condition, in a context.** An entity of the request
that is within the context and satisfies the sure condition of the policy's
part is allowed in the context. The system values say which chosen kinds
the context gives, the facts about the request state no ownership field,
and no scope that an actor is held in gives a kind the id `*`.
-/
theorem allowsEntityIn_of_holds_sufficientIn
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hof : known.Of entity)
    (hwithin : kinds.Within (dir.withinContext context) entityKind entity)
    (hholds : (dir.sufficientIn kinds owned user context entityKind known).Holds entity) :
    dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor entity := by
  rw [allowsEntityIn_iff_pinnedEntity hplaced hfields hstar]
  refine ⟨hwithin, Policy.allowsEntity_of_holds_sufficient hof ?_⟩
  have hcontext := Kinds.holds_withinCondition_iff.mpr hwithin
  rw [← Condition.holds_given_iff (Condition.holds_fixed hcontext), ← Condition.holds_simplify_iff]
  exact hholds

/--
**The sure condition is weaker where it is the policy's part of the
condition.** Where the sure condition of the policy's part is the same
condition as the condition of the pinned policy of the user's reach, given
what the context's condition fixes, with what is settled folded away, it is
weaker than the condition of the request.
-/
theorem sufficientIn_weaker_of_eq
    (hsame : dir.sufficientIn kinds owned user context entityKind known =
      (((dir.pinnedEntity kinds owned user entityKind).condition known).given
        (kinds.withinCondition (dir.withinContext context) entityKind).fixed).simplify) :
    (dir.sufficientIn kinds owned user context entityKind known).Weaker
      (dir.conditionIn kinds owned user context entityKind known) := by
  intro entity hholds
  obtain ⟨hwithin, hpolicy⟩ := holds_conditionIn_iff.mp hholds
  rw [hsame, Condition.holds_simplify_iff]
  exact (Condition.holds_given_iff
    (Condition.holds_fixed (Kinds.holds_withinCondition_iff.mpr hwithin))).mpr hpolicy

/--
**The sure condition of a covered policy is weaker.** Where the pinned
policy of the user's reach is covered by what is known, the sure condition
of the policy's part is weaker than the condition of the request.
-/
theorem sufficientIn_weaker_of_covered
    (hcovered : (dir.pinnedEntity kinds owned user entityKind).Covered known) :
    (dir.sufficientIn kinds owned user context entityKind known).Weaker
      (dir.conditionIn kinds owned user context entityKind known) :=
  sufficientIn_weaker_of_eq (by
    unfold sufficientIn
    rw [Policy.sufficient_eq_condition hcovered])

/--
**The condition of a request in a context is exact where the sure condition
is weaker than it.** Where the sure condition of the policy's part is weaker
than the condition of the request, an entity of the request is allowed in
the context exactly when it satisfies the condition. The system values say
which chosen kinds the context gives, the facts about the request state no
ownership field, and no scope that an actor is held in gives a kind the id
`*`.
-/
theorem allowsEntityIn_iff_holds_conditionIn_of_weaker
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hweaker : (dir.sufficientIn kinds owned user context entityKind known).Weaker
      (dir.conditionIn kinds owned user context entityKind known))
    (hof : known.Of entity) :
    dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor entity ↔
      (dir.conditionIn kinds owned user context entityKind known).Holds entity :=
  ⟨holds_conditionIn_of_allowsEntityIn hplaced hfields hstar hof, fun hholds =>
    allowsEntityIn_of_holds_sufficientIn hplaced hfields hstar hof
      (holds_conditionIn_iff.mp hholds).1 (hweaker entity hholds)⟩

/--
**Where the sure condition is weaker than the condition of a request in a
context, what the store gives is the list.** The store can test the
condition of the request and makes that test as this specification does,
and each entity that the application's query matches is an entity of the
request. What the store gives for the condition is then already the list.
The system values say which chosen kinds the context gives, the facts about
the request state no ownership field, and no scope that an actor is held in
gives a kind the id `*`.
-/
theorem read_conditionIn_eq_visibleIn_of_weaker
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hweaker : (dir.sufficientIn kinds owned user context entityKind known).Weaker
      (dir.conditionIn kinds owned user context entityKind known))
    (hfits : (dir.conditionIn kinds owned user context entityKind known).fits store.abilities =
      true)
    (hstore : ∀ entity ∈ entities,
      store.test (dir.conditionIn kinds owned user context entityKind known) entity =
        (dir.conditionIn kinds owned user context entityKind known).holds entity)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    store.read entities (dir.conditionIn kinds owned user context entityKind known) =
      dir.visibleIn kinds owned user context entityKind known.message known.actor entities := by
  unfold visibleIn
  refine Store.read_eq_filter_of_exact ?_ ?_
  · rw [Store.sent_of_fits hfits]
    exact hstore
  · rw [Store.sent_of_fits hfits]
    intro entity hmem
    show decide (dir.AllowsEntityIn kinds owned user context entityKind known.message
      known.actor entity) = true ↔ _
    rw [decide_eq_true_iff]
    exact allowsEntityIn_iff_holds_conditionIn_of_weaker hplaced hfields hstar hweaker
      (hof entity hmem)

/--
**The condition of a request in a context changes no list.** Where the
store keeps the contract, the policy of each actor can be defined, the
configuration is well named, and each entity that the application's query
matches is an entity of the request, the list of what the store gives for
the condition is the list of the entities that the query matches. The
system values say which chosen kinds the context gives, the facts about the
request state no ownership field, and no scope that an actor is held in
gives a kind the id `*`.
-/
theorem visibleIn_read_conditionIn (hkeeps : store.Keeps)
    (hall : ∀ actor, (owned actor).Definable) (hwell : kinds.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    dir.visibleIn kinds owned user context entityKind known.message known.actor
        (store.read entities (dir.conditionIn kinds owned user context entityKind known)) =
      dir.visibleIn kinds owned user context entityKind known.message known.actor entities :=
  visibleIn_read hkeeps (wellNamed_conditionIn hall hwell) fun entity hmem hallowed =>
    holds_conditionIn_of_allowsEntityIn hplaced hfields hstar (hof entity hmem) hallowed

/--
**The condition changes no list with the guard list and the bounds.** The
condition is that of the request in the context, for the policies that are
asked with the guard list. Where the store keeps the contract, the policy
of each actor can be defined, the configuration is well named, and each
entity that the application's query matches is an entity of the request,
the list of what the store gives for the condition is the list of the
entities that the query matches. The system values say which chosen kinds
the context gives, the facts about the request state no ownership field,
and no scope that an actor is held in gives a kind the id `*`.
-/
theorem visibleBounded_read_conditionIn (hkeeps : store.Keeps)
    (hall : ∀ actor, (owned actor).Definable) (hwell : kinds.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        (store.read entities
          (dir.conditionIn kinds (dir.guarded limits.guard owned who.user known.message)
            who.user context entityKind known)) =
      dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        entities :=
  visibleBounded_read hkeeps
    (wellNamed_conditionIn (fun actor => definable_guarded hall actor) hwell)
    fun entity hmem hallowed =>
      holds_conditionIn_of_allowsEntityIn hplaced hfields hstar (hof entity hmem) hallowed.1

/--
**Refused before a read, in a context.** Where the condition of a request
in a context is `never`, no entity of the request is allowed in the
context. The system values say which chosen kinds the context gives, the
facts about the request state no ownership field, and no scope that an
actor is held in gives a kind the id `*`.
-/
theorem not_allowsEntityIn_of_never
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hnever : dir.conditionIn kinds owned user context entityKind known = .never)
    (hof : known.Of entity) :
    ¬ dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor
      entity := by
  intro hallows
  have hholds := holds_conditionIn_of_allowsEntityIn hplaced hfields hstar hof hallows
  rw [hnever] at hholds
  exact Condition.not_holds_never hholds

/--
**A list in a context that is empty before the store is read.** Where the
condition of a request in a context is `never`, and each entity that the
application's query matches is an entity of the request, the list is empty.
The system values say which chosen kinds the context gives, the facts about
the request state no ownership field, and no scope that an actor is held in
gives a kind the id `*`.
-/
theorem visibleIn_eq_nil_of_never
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hnever : dir.conditionIn kinds owned user context entityKind known = .never)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    dir.visibleIn kinds owned user context entityKind known.message known.actor entities =
      [] := by
  unfold visibleIn
  rw [List.filter_eq_nil_iff]
  intro entity hmem hcheck
  exact not_allowsEntityIn_of_never hplaced hfields hstar hnever (hof entity hmem)
    (of_decide_eq_true hcheck)

/--
**Allowed before a read, in a context.** Where the sure condition of the
policy's part is `always`, an entity of the request is allowed in the
context exactly when it is within the context. The system values say which
chosen kinds the context gives, the facts about the request state no
ownership field, and no scope that an actor is held in gives a kind the id
`*`.
-/
theorem allowsEntityIn_iff_within_of_always
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (halways : dir.sufficientIn kinds owned user context entityKind known = .always)
    (hof : known.Of entity) :
    dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor entity ↔
      kinds.Within (dir.withinContext context) entityKind entity := by
  refine ⟨fun hallows => ((allowsEntityIn_iff_pinnedEntity hplaced hfields hstar).mp hallows).1,
    fun hwithin => allowsEntityIn_of_holds_sufficientIn hplaced hfields hstar hof hwithin ?_⟩
  rw [halways]
  exact Condition.holds_always

/--
**A list in a context that the context's condition gives.** Where the sure
condition of the policy's part is `always`, and each entity that the
application's query matches is an entity of the request, the list is the
entities that the query matches and that are within the context. The system
values say which chosen kinds the context gives, the facts about the
request state no ownership field, and no scope that an actor is held in
gives a kind the id `*`.
-/
theorem visibleIn_eq_filter_within_of_always
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (halways : dir.sufficientIn kinds owned user context entityKind known = .always)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    dir.visibleIn kinds owned user context entityKind known.message known.actor entities =
      entities.filter fun entity =>
        decide (kinds.Within (dir.withinContext context) entityKind entity) := by
  unfold visibleIn
  apply List.filter_congr
  intro entity hmem
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact allowsEntityIn_iff_within_of_always hplaced hfields hstar halways (hof entity hmem)

/--
**Refused before a read, for an operation in a context.** Where the
condition of a request in a context is `never`, no operation whose entities
are entities of the request is allowed in the context. The system values
say which chosen kinds the context gives, the facts about the request state
no ownership field, and no scope that an actor is held in gives a kind the
id `*`.
-/
theorem not_allowsOperationIn_of_never
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hnever : dir.conditionIn kinds owned user context entityKind known = .never)
    (hof : ∀ entity ∈ operation.entities, known.Of entity) :
    ¬ dir.AllowsOperationIn kinds owned user context entityKind known.message known.actor
      operation := by
  have hrefused := fun entity (hmem : entity ∈ operation.entities) =>
    not_allowsEntityIn_of_never hplaced hfields hstar hnever (hof entity hmem)
  cases operation with
  | load stored => exact hrefused stored List.mem_cons_self
  | remove stored => exact hrefused stored List.mem_cons_self
  | create created => exact hrefused created List.mem_cons_self
  | update stored updated => exact fun hboth => hrefused stored List.mem_cons_self hboth.1

/--
**Allowed before a read, for an operation in a context.** Where the sure
condition of the policy's part is `always`, an operation whose entities are
entities of the request is allowed in the context exactly when each of its
entities is within the context. The system values say which chosen kinds
the context gives, the facts about the request state no ownership field,
and no scope that an actor is held in gives a kind the id `*`.
-/
theorem allowsOperationIn_iff_within_of_always
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (halways : dir.sufficientIn kinds owned user context entityKind known = .always)
    (hof : ∀ entity ∈ operation.entities, known.Of entity) :
    dir.AllowsOperationIn kinds owned user context entityKind known.message known.actor
        operation ↔
      ∀ entity ∈ operation.entities,
        kinds.Within (dir.withinContext context) entityKind entity := by
  have hiff := fun entity (hmem : entity ∈ operation.entities) =>
    allowsEntityIn_iff_within_of_always hplaced hfields hstar halways (hof entity hmem)
  cases operation with
  | load stored =>
    exact ⟨fun hallows entity hmem => by
        rw [List.mem_singleton.mp hmem]
        exact (hiff stored List.mem_cons_self).mp hallows,
      fun hwithin => (hiff stored List.mem_cons_self).mpr (hwithin stored List.mem_cons_self)⟩
  | remove stored =>
    exact ⟨fun hallows entity hmem => by
        rw [List.mem_singleton.mp hmem]
        exact (hiff stored List.mem_cons_self).mp hallows,
      fun hwithin => (hiff stored List.mem_cons_self).mpr (hwithin stored List.mem_cons_self)⟩
  | create created =>
    exact ⟨fun hallows entity hmem => by
        rw [List.mem_singleton.mp hmem]
        exact (hiff created List.mem_cons_self).mp hallows,
      fun hwithin =>
        (hiff created List.mem_cons_self).mpr (hwithin created List.mem_cons_self)⟩
  | update stored updated =>
    have hsecond : updated ∈ (EntityOperation.update stored updated).entities :=
      List.mem_cons_of_mem _ List.mem_cons_self
    constructor
    · rintro ⟨hstored, hupdated⟩ entity hmem
      simp only [EntityOperation.entities, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact (hiff _ List.mem_cons_self).mp hstored
      · exact (hiff _ hsecond).mp hupdated
    · intro hwithin
      exact ⟨(hiff stored List.mem_cons_self).mpr (hwithin stored List.mem_cons_self),
        (hiff updated hsecond).mpr (hwithin updated hsecond)⟩

/--
**Refused before a read, with the guard list and the bounds.** The
condition is that of the request in the context, for the policies that are
asked with the guard list. Where it is `never`, no entity of the request is
allowed with the guard list and the bounds. The system values say which
chosen kinds the context gives, the facts about the request state no
ownership field, and no scope that an actor is held in gives a kind the id
`*`.
-/
theorem not_allowsEntityBounded_of_never
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hnever : dir.conditionIn kinds (dir.guarded limits.guard owned who.user known.message)
      who.user context entityKind known = .never)
    (hof : known.Of entity) :
    ¬ dir.AllowsEntityBounded kinds owned limits who context entityKind known.message
      known.actor entity :=
  fun hallows => not_allowsEntityIn_of_never hplaced hfields hstar hnever hof hallows.1

/--
**Refused before a read, for an operation with the guard list and the
bounds.** Where the condition of the request in the context, for the
policies that are asked with the guard list, is `never`, no operation whose
entities are entities of the request is allowed with the guard list and the
bounds. The system values say which chosen kinds the context gives, the
facts about the request state no ownership field, and no scope that an
actor is held in gives a kind the id `*`.
-/
theorem not_allowsOperationBounded_of_never
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hnever : dir.conditionIn kinds (dir.guarded limits.guard owned who.user known.message)
      who.user context entityKind known = .never)
    (hof : ∀ entity ∈ operation.entities, known.Of entity) :
    ¬ dir.AllowsOperationBounded kinds owned limits who context entityKind known.message
      known.actor operation := by
  have hrefused := fun entity (hmem : entity ∈ operation.entities) =>
    not_allowsEntityBounded_of_never (owned := owned) (limits := limits) hplaced hfields hstar
      hnever (hof entity hmem)
  cases operation with
  | load stored => exact hrefused stored List.mem_cons_self
  | remove stored => exact fun hboth => hrefused stored List.mem_cons_self hboth.2
  | create created => exact fun hboth => hrefused created List.mem_cons_self hboth.2
  | update stored updated => exact fun hall => hrefused stored List.mem_cons_self hall.2.1

/--
**A list with the guard list and the bounds that is empty before the store
is read.** Where the condition of the request in the context, for the
policies that are asked with the guard list, is `never`, and each entity
that the application's query matches is an entity of the request, the list
is empty. The system values say which chosen kinds the context gives, the
facts about the request state no ownership field, and no scope that an
actor is held in gives a kind the id `*`.
-/
theorem visibleBounded_eq_nil_of_never
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hnever : dir.conditionIn kinds (dir.guarded limits.guard owned who.user known.message)
      who.user context entityKind known = .never)
    (hof : ∀ entity ∈ entities, known.Of entity) :
    dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
      entities = [] := by
  unfold visibleBounded
  rw [List.filter_eq_nil_iff]
  intro entity hmem hcheck
  exact not_allowsEntityBounded_of_never hplaced hfields hstar hnever (hof entity hmem)
    (of_decide_eq_true hcheck)

/--
**With the guard list and the bounds, what is left to read is the bounds.**
Where the sure condition of the policy's part, for the policies that are
asked with the guard list, is `always`, an entity of the request is allowed
with the guard list and the bounds exactly when it is within the context
and every bound that applies allows it. The system values say which chosen
kinds the context gives, the facts about the request state no ownership
field, and no scope that an actor is held in gives a kind the id `*`.
-/
theorem allowsEntityBounded_iff_within_of_always
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (halways : dir.sufficientIn kinds (dir.guarded limits.guard owned who.user known.message)
      who.user context entityKind known = .always)
    (hof : known.Of entity) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind known.message
        known.actor entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
          bound.AllowsEntity known.message known.actor entity := by
  unfold AllowsEntityBounded
  rw [allowsEntityIn_iff_within_of_always hplaced hfields hstar halways hof]

/--
**With the guard list and the bounds, an exact condition leaves the
bounds.** Where the sure condition of the policy's part, for the policies
that are asked with the guard list, is weaker than the condition of the
request for those policies, an entity of the request is allowed with the
guard list and the bounds exactly when it satisfies that condition and
every bound that applies allows it. The system values say which chosen
kinds the context gives, the facts about the request state no ownership
field, and no scope that an actor is held in gives a kind the id `*`.
-/
theorem allowsEntityBounded_iff_holds_conditionIn_of_weaker
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hweaker : (dir.sufficientIn kinds (dir.guarded limits.guard owned who.user known.message)
        who.user context entityKind known).Weaker
      (dir.conditionIn kinds (dir.guarded limits.guard owned who.user known.message) who.user
        context entityKind known))
    (hof : known.Of entity) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind known.message
        known.actor entity ↔
      (dir.conditionIn kinds (dir.guarded limits.guard owned who.user known.message) who.user
          context entityKind known).Holds entity ∧
        ∀ bound ∈ dir.entityBounds kinds limits who context entityKind entity,
          bound.AllowsEntity known.message known.actor entity := by
  unfold AllowsEntityBounded
  rw [allowsEntityIn_iff_holds_conditionIn_of_weaker hplaced hfields hstar hweaker hof]

/--
**The condition of a request in a context is the smallest.** Take a reach
whose pinned policy has each excluded pattern that bites covered. A
condition of stored fields that is sound for the entities of the request
that are allowed in the context is weaker than the condition of the request
in the context. The policy of each actor can be defined, the configuration
is well named, the system values say which chosen kinds the context gives,
the facts about the request state no ownership field, and no scope that an
actor is held in gives a kind the id `*`.
-/
theorem weaker_conditionIn_of_sound {other : Condition}
    (hall : ∀ actor, (owned actor).Definable) (hwell : kinds.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hexclusions : ∀ pattern ∈ (dir.pinnedEntity kinds owned user entityKind).exclusions,
      known.bites pattern = true → known.covers pattern = true)
    (hnamed : other.WellNamed)
    (hsound : other.Sound fun entity => known.Of entity ∧
      dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor entity) :
    other.Weaker (dir.conditionIn kinds owned user context entityKind known) := by
  intro entity hholds
  obtain ⟨hwithin, hpolicy⟩ := holds_conditionIn_iff.mp hholds
  obtain ⟨pattern, hpattern, hallows⟩ :=
    Policy.exists_granted_of_holds_condition hexclusions hpolicy
  have honce : (Pattern.keys pattern).Nodup :=
    (definable_pinnedEntity (dir := dir) (user := user) (entityKind := entityKind) hall hwell).2
      pattern (Policy.mem_patterns_of_mem_grants hpattern)
  have hsuppliedWithin :
      kinds.Within (dir.withinContext context) entityKind (known.supply pattern entity) := by
    rw [← Kinds.holds_withinCondition_iff] at hwithin ⊢
    unfold Condition.Holds at hwithin ⊢
    rw [Condition.holds_congr fun field hfield => Known.supply_of_ownField
      (ownField_markField (Kinds.wellNamed_withinCondition hwell field hfield))]
    exact hwithin
  have hsupplied : other.Holds (known.supply pattern entity) :=
    hsound _ ⟨Known.of_supply, (allowsEntityIn_iff_pinnedEntity hplaced hfields hstar).mpr
      ⟨hsuppliedWithin, hallows _ Known.of_supply
        (fun _ _ hown => Known.supply_of_ownField hown)
        (fun _ hpair hfact => Known.meets_supply honce hpair hfact)⟩⟩
  have hsame : other.holds (known.supply pattern entity) = other.holds entity :=
    Condition.holds_congr fun field hfield =>
      Known.supply_of_ownField (ownField_markField (hnamed field hfield))
  unfold Condition.Holds at hsupplied ⊢
  rw [← hsame]
  exact hsupplied

/--
**A list by key, of the condition of a request in a context.** Where the
store keeps the contract, the policy of each actor can be defined, the
configuration is well named, every entity of the kind carries each required
attribute, and each entity of the kind is an entity of the request, a list
that the store answers for the parts of the condition is the list of the
entities of the kind. The system values say which chosen kinds the context
gives, the facts about the request state no ownership field, and no scope
that an actor is held in gives a kind the id `*`.
-/
theorem list_conditionIn_eq_some {keys : Keys} {answer : List Query} (hkeeps : store.Keeps)
    (hall : ∀ actor, (owned actor).Definable) (hwell : kinds.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hlist : keys.list store entities
      (dir.conditionIn kinds owned user context entityKind known).parts
      (fun entity => decide (dir.AllowsEntityIn kinds owned user context entityKind
        known.message known.actor entity)) = some answer) :
    answer =
      dir.visibleIn kinds owned user context entityKind known.message known.actor entities :=
  Keys.list_parts_eq_some hkeeps (wellNamed_conditionIn hall hwell) hcarries
    (fun entity hmem hcheck =>
      holds_conditionIn_of_allowsEntityIn hplaced hfields hstar (hof entity hmem)
        (of_decide_eq_true hcheck))
    hlist

end Directory

/-! ## What is known, from what is passed -/

section Passed

variable {policy : Policy} {message : Query}
variable {system actorFields fields derived : List (String × Value)}
variable {records once : List (String × List (String × Value))}

/--
**What is known of a request, from what the calling code passes**: the
message, the system values, the fields of the actor's record, and the
records that are passed once for the whole request, each under its name.
-/
def Known.ofPassed (message : Query) (system actorFields : List (String × Value))
    (once : List (String × List (String × Value))) : Known where
  message := message
  actor := queryOf (requestFacts system actorFields)
  records := queryOf (namedFacts once)
  passed := once.map (·.1)

/--
**An entity that is passed the records of the request is an entity of the
request.** Where the names are as the grammar says, each record that is
passed once for the whole request is passed with the entity, and no two of
those records have one name, the facts about the entity, as the core writes
them, are those of an entity of the request.
-/
theorem Known.of_checkedFacts (hwell : WellNamed actorFields fields records derived)
    (honce : ∀ entry ∈ once, entry ∈ records) (hdistinct : (once.map (·.1)).Nodup) :
    (Known.ofPassed message system actorFields once).Of
      (queryOf (checkedFacts fields records derived)) := by
  obtain ⟨hfields, hnames, hnodup, hactor, _, _, _⟩ := hwell
  intro key record hrecord hsettles
  obtain ⟨field, rfl⟩ := exists_markRecordField_of_recordOf hrecord
  unfold Known.stand
  simp only [hrecord]
  split
  · rename_i hpassed
    obtain ⟨entry, hentry, hname⟩ := List.mem_map.mp hpassed.2
    obtain ⟨name, recordFields⟩ := entry
    have hsame : name = record := hname
    subst hsame
    have hmem := honce _ hentry
    have honceNames : ∀ entry ∈ once, isFieldName entry.1 = true :=
      fun entry hin => hnames entry (honce entry hin)
    show _ = queryOf (namedFacts once) _
    by_cases hfield : field = ""
    · subst hfield
      show queryOf (checkedFacts fields records derived) (markRecord name) =
        queryOf (namedFacts once) (markRecord name)
      rw [queryOf_checkedFacts_markRecord hfields hnames hmem,
        queryOf_namedFacts_markRecord honceNames hentry]
    · rw [queryOf_checkedFacts_markRecordField hfield hfields hnames hnodup hmem,
        queryOf_namedFacts hfield honceNames hdistinct hentry]
  · rename_i hnot
    have hactorName : record = "actor" := by
      by_cases hsame : record = "actor"
      · exact hsame
      · exfalso
        apply hnot
        refine ⟨hsame, ?_⟩
        unfold Known.settles at hsettles
        simpa [hsame] using hsettles
    subst hactorName
    exact queryOf_checkedFacts_of_not_passed field hfields hnames (by decide) hactor

/--
**A condition of stored fields reads the entity's own fields alone.** The
records that are passed with the entity, and the derived values, change
nothing for it.
-/
theorem Condition.holds_checkedFacts {condition : Condition} (hnamed : condition.WellNamed) :
    condition.holds (queryOf (checkedFacts fields records derived)) =
      condition.holds (queryOf (entityFacts fields)) :=
  Condition.holds_congr fun field hfield => by
    rw [queryOf_checkedFacts_markField fields records derived (hnamed field hfield),
      queryOf_entityFacts]

namespace Policy

/--
**An entity whose check answers yes satisfies the policy's condition.** The
check is passed names, and the condition is tested on the entity's own
fields alone. The policy is well formed, each record that is passed once
for the whole request is passed with the entity, and no two of those
records have one name.
-/
theorem holds_condition_of_check (hform : policy.WellFormed)
    (honce : ∀ entry ∈ once, entry ∈ records) (hdistinct : (once.map (·.1)).Nodup)
    (hcheck : policy.check message system actorFields fields records derived = .ok true) :
    (policy.condition (Known.ofPassed message system actorFields once)).Holds
      (queryOf (entityFacts fields)) := by
  obtain ⟨hwell, hanswer⟩ := check_eq_ok_iff.mp hcheck
  have hholds := holds_condition_of_allowsEntity
    (known := Known.ofPassed message system actorFields once)
    (Known.of_checkedFacts hwell honce hdistinct) (hanswer.mp rfl)
  unfold Condition.Holds at hholds ⊢
  rw [← Condition.holds_checkedFacts (wellNamed_condition hform)]
  exact hholds

/--
**Refused before a read, as the check is passed names.** Where the policy's
condition folds to `never`, the check of an entity answers no. The names
are as the grammar says, each record that is passed once for the whole
request is passed with the entity, and no two of those records have one
name.
-/
theorem check_eq_false_of_never
    (hnever : (policy.condition (Known.ofPassed message system actorFields once)).simplify =
      .never)
    (hwell : WellNamed actorFields fields records derived)
    (honce : ∀ entry ∈ once, entry ∈ records) (hdistinct : (once.map (·.1)).Nodup) :
    policy.check message system actorFields fields records derived = .ok false := by
  rw [check_of_wellNamed hwell]
  have hnot := not_allowsEntity_of_never hnever (Known.of_checkedFacts hwell honce hdistinct)
  exact congrArg Except.ok (decide_eq_false hnot)

/--
**Allowed before a read, as the check is passed names.** Where the sure
condition of the policy folds to `always`, the check of an entity answers
yes. The names are as the grammar says, each record that is passed once for
the whole request is passed with the entity, and no two of those records
have one name.
-/
theorem check_eq_true_of_always
    (halways : (policy.sufficient (Known.ofPassed message system actorFields once)).simplify =
      .always)
    (hwell : WellNamed actorFields fields records derived)
    (honce : ∀ entry ∈ once, entry ∈ records) (hdistinct : (once.map (·.1)).Nodup) :
    policy.check message system actorFields fields records derived = .ok true := by
  rw [check_of_wellNamed hwell]
  have hallows := allowsEntity_of_always halways (Known.of_checkedFacts hwell honce hdistinct)
  exact congrArg Except.ok (decide_eq_true hallows)

end Policy

end Passed

end SenecaAccess
