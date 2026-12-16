import SenecaAccess.Found
import SenecaAccess.Key

/-!
# Entities

An entity is a record of named fields. Entities are reached through
messages, so access to entities is the message rule again, applied to more
facts.

The fields of an entity are not in the message that asks for it. They are
known only once the entity has been loaded from the store, so the check
happens after loading. The message, the facts about the actor and the facts
about the loaded entity are each put as a patrun query (see the module
`SenecaAccess.Query`), gathered into one query, and put to the policy.

Each source has its own keys (see the module `SenecaAccess.Key`). A key
with no mark is read from the message and from nowhere else. A key marked
`@`, `%` or `$` is read from the facts and never from the message. So what
the sender of a message writes in it is never taken as a fact about a
stored entity, and no stored field is taken for a key of the message.

The core fills each system value, under `$`, and the calling code passes
none. The calling code works out each derived value before the check, and
passes it with the facts about the entity. It passes each other record the
check needs under a name, and the core notes which records were passed.

A value can be left out: a derived value, a system value, or a whole
record. A grant that tests one gives nothing. An exclusion that tests one
still applies: the pair counts as met (`leftOut`). So leaving a value or a
record out can never help a request on an entity
(`Policy.AllowsEntity.supply`, `Policy.AllowsEntity.supply_system`). A
message that names no entity is checked otherwise, and there a system value
that was not filled can help (see the module `SenecaAccess.Message`).

A field that is missing from a record that was passed is not left out. It
is a fact the record does not have: an exclusion that tests it does not
apply, as it does not for an entity that lacks the field. The entity that
is checked and the actor's record are always passed. A record that does
not exist, as a repository of a person has no organisation, is passed with
no fields, and an exclusion that tests a field of it does not apply.
-/

namespace SenecaAccess

open Patrun

/--
**The query for one check**, gathered from three queries: the message, the
facts about the actor, and the facts about the entity.

* A key with no mark has the value the message gives it.
* A key marked `@` has the value the stored facts give it. The facts about
  the actor are the fields of the actor's record, each under `@actor.`.
  The facts about the entity are its own fields under `@`, and the fields
  of each record it is passed with under `@` and that record's name. The
  two share no key when the names they were written from are as the
  grammar says (`WellNamed`). Where they do share one, the actor's value
  is read, and where the actor has no value for a key, the entity's is. So
  a record named `actor` that is passed with the entity, or a field of the
  entity with a name such as `actor.role`, states a fact about the actor
  wherever the actor's own record has none.
* A key marked `%` has the value derived for this check, which is passed
  with the facts about the entity. It is not read from the facts about the
  actor, which are the same for every entity.
* A key marked `$` has the value the core filled for the request. The
  system values come with the facts about the actor, as they too are the
  same for every entity (`requestFacts`). One is not read from the message
  nor from the facts about the entity, so nothing the calling code passes
  for an entity states one.
-/
def gather (message actor entity : Query) : Query :=
  fun key =>
    match sourceOf key with
    | .message => message key
    | .stored => (actor key).or (entity key)
    | .derived => entity key
    | .system => actor key

variable {message actor entity : Query}

/-- A key with no mark is read from the message. -/
@[simp] theorem gather_of_message {key : Key} (hsource : sourceOf key = .message) :
    gather message actor entity key = message key := by
  simp only [gather, hsource]

/-- A key marked `@` is read from the stored facts: the actor's, or else
the entity's. -/
@[simp] theorem gather_of_stored {key : Key} (hsource : sourceOf key = .stored) :
    gather message actor entity key = (actor key).or (entity key) := by
  simp only [gather, hsource]

/-- A key marked `%` is read from the facts about the entity, where the
values derived for the check are. -/
@[simp] theorem gather_of_derived {key : Key} (hsource : sourceOf key = .derived) :
    gather message actor entity key = entity key := by
  simp only [gather, hsource]

/-- A key marked `$` is read from the system values, which come with the
facts about the actor. The message and the facts about the entity give it
no value. -/
@[simp] theorem gather_of_system {key : Key} (hsource : sourceOf key = .system) :
    gather message actor entity key = actor key := by
  simp only [gather, hsource]

/--
**A message cannot state a fact.** The value of a marked key is the same
whatever the message holds, under that key or any other.
-/
theorem gather_congr_message {key : Key} (other : Query) (hmarked : sourceOf key ≠ .message) :
    gather message actor entity key = gather other actor entity key := by
  unfold gather
  cases hsource : sourceOf key with
  | message => exact absurd hsource hmarked
  | stored => rfl
  | derived => rfl
  | system => rfl

/--
**A fact cannot change what the message says.** The value of a key with no
mark is the same whatever the facts hold.
-/
theorem gather_congr_facts {key : Key} (otherActor otherEntity : Query)
    (hmessage : sourceOf key = .message) :
    gather message actor entity key = gather message otherActor otherEntity key := by
  rw [gather_of_message hmessage, gather_of_message hmessage]

/--
Two messages that agree on every key with no mark gather to the same
query. What a message holds under a marked key is never read.
-/
theorem gather_eq_of_message_agree {other : Query}
    (hagree : ∀ key, sourceOf key = .message → message key = other key) :
    gather message actor entity = gather other actor entity := by
  funext key
  by_cases hsource : sourceOf key = .message
  · rw [gather_of_message hsource, gather_of_message hsource, hagree key hsource]
  · exact gather_congr_message other hsource

/-! ## What a check reads of what it is passed

The value each marked key has in the gathered query, when the facts are as
the core writes them (`requestFacts` and `checkedFacts`, in the module
`SenecaAccess.Key`). The names are taken to be as the grammar says
(`WellNamed`). Each theorem states the conditions it needs, of these: each
field of the entity has a field name, each record is passed under a field
name, no two records are passed under one name, and no record passed with
the entity is named `actor`. The key that is asked about must be written
from names of the same kind, which the theorem states as well.
-/

section Passed

variable {system actorFields fields derived : List (String × Value)}
variable {records : List (String × List (String × Value))}

/--
**A system value is read as the core filled it**, whatever names the
calling code passes, and whatever the message, the actor's record and the
facts about the entity hold.
-/
theorem gather_markSystem (name : String) :
    gather message (queryOf (requestFacts system actorFields)) entity (markSystem name) =
      queryOf system name := by
  rw [gather_of_system (sourceOf_markSystem name), queryOf_requestFacts_markSystem]

/--
**The calling code states no system value.** With no system value filled,
a `$` key has no value, whatever the calling code passes for the actor and
for the entity, and whatever the message holds.
-/
theorem gather_of_system_eq_none {key : Key} (hsource : sourceOf key = .system) :
    gather message (queryOf (requestFacts [] actorFields)) entity key = none := by
  rw [gather_of_system hsource]
  exact queryOf_actorFacts_of_system actorFields hsource

/--
**A field of the entity is read as the entity has it.** The key of a field
has the value the entity has for that field, and no value when the entity
has none.
-/
theorem gather_markField {field : String} (hfield : isFieldName field = true) :
    gather message (queryOf (requestFacts system actorFields))
        (queryOf (checkedFacts fields records derived)) (markField field) =
      queryOf fields field := by
  rw [gather_of_stored (sourceOf_markField field),
    queryOf_requestFacts_of_stored system actorFields (sourceOf_markField field),
    queryOf_actorFacts_markField actorFields hfield, Option.none_or,
    queryOf_checkedFacts_markField fields records derived hfield]

/--
**A derived value is read as the calling code derived it**, whatever the
names are, and whatever the message and the facts about the actor hold.
-/
theorem gather_markDerived (name : String) :
    gather message actor (queryOf (checkedFacts fields records derived)) (markDerived name) =
      queryOf derived name := by
  rw [gather_of_derived (sourceOf_markDerived name),
    queryOf_checkedFacts_markDerived fields records derived name]

/--
**A field of the actor is read as the actor's record has it**, when no
record passed with the entity is named `actor`.
-/
theorem gather_markRecordField_actor (field : String)
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hnot : ∀ entry ∈ records, entry.1 ≠ "actor") :
    gather message (queryOf (requestFacts system actorFields))
        (queryOf (checkedFacts fields records derived)) (markRecordField "actor" field) =
      queryOf actorFields field := by
  rw [gather_of_stored (sourceOf_markRecordField "actor" field),
    queryOf_requestFacts_of_stored system actorFields (sourceOf_markRecordField "actor" field),
    queryOf_actorFacts,
    queryOf_checkedFacts_of_not_passed field hfields hnames (by decide) hnot, Option.or_none]

/--
**A field of a named record is read as that record has it**, when no two
records are passed under one name. The field's name is not empty.
-/
theorem gather_markRecordField {record : String} {recordFields : List (String × Value)}
    {field : String} (hfield : field ≠ "")
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hdistinct : (records.map (·.1)).Nodup)
    (hmem : (record, recordFields) ∈ records) (hother : record ≠ "actor") :
    gather message (queryOf (requestFacts system actorFields))
        (queryOf (checkedFacts fields records derived)) (markRecordField record field) =
      queryOf recordFields field := by
  rw [gather_of_stored (sourceOf_markRecordField record field),
    queryOf_requestFacts_of_stored system actorFields (sourceOf_markRecordField record field),
    queryOf_actorFacts_markRecordField actorFields field (hnames _ hmem) hother, Option.none_or,
    queryOf_checkedFacts_markRecordField hfield hfields hnames hdistinct hmem]

/--
**A record that is not passed has no value for any field**, and none for
the key that says a record was passed. So a pattern that tests one of its
fields does not match. In a grant that pattern gives nothing. In an
exclusion the pair counts as met (`leftOut_of_not_passed`).
-/
theorem gather_markRecordField_of_not_passed {record : String} (field : String)
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hrecord : isFieldName record = true) (hother : record ≠ "actor")
    (hnot : ∀ entry ∈ records, entry.1 ≠ record) :
    gather message (queryOf (requestFacts system actorFields))
        (queryOf (checkedFacts fields records derived)) (markRecordField record field) =
      none := by
  rw [gather_of_stored (sourceOf_markRecordField record field),
    queryOf_requestFacts_of_stored system actorFields (sourceOf_markRecordField record field),
    queryOf_actorFacts_markRecordField actorFields field hrecord hother, Option.none_or,
    queryOf_checkedFacts_of_not_passed field hfields hnames hrecord hnot]

/--
**A record that is passed is said to be passed**, whatever fields it has,
and when it has none.
-/
theorem gather_markRecord {record : String} {recordFields : List (String × Value)}
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hmem : (record, recordFields) ∈ records) (hother : record ≠ "actor") :
    gather message (queryOf (requestFacts system actorFields))
        (queryOf (checkedFacts fields records derived)) (markRecord record) =
      some (.boolean true) := by
  have hactor : queryOf (actorFacts actorFields) (markRecord record) = none :=
    queryOf_actorFacts_markRecordField actorFields "" (hnames _ hmem) hother
  rw [gather_of_stored (sourceOf_markRecord record),
    queryOf_requestFacts_of_stored system actorFields (sourceOf_markRecord record), hactor,
    Option.none_or, queryOf_checkedFacts_markRecord hfields hnames hmem]

end Passed

/-! ## What was left out

A key with no value in the gathered query is one of two things. It may be a
fact that is not so: the entity has no such field. Or it may be a value
that nobody supplied: a derived value the calling code did not work out, a
system value the core did not fill, or a field of a record the calling code
did not pass. An exclusion must not be escaped by leaving a value out, so a
pair of an exclusion whose key was left out counts as met.
-/

/-- Which named records were passed alongside an entity check. The actor's
own record is always passed. -/
abbrev PassedRecords := String → Bool

/-- Read passed-record presence from a query's `markRecord` sentinel keys. -/
def passedIn (query : Query) : PassedRecords :=
  fun record => (query (markRecord record)).isSome

/-- Read passed-record presence directly from a passed list of named records. -/
def passedOf (records : List (String × List (String × Value))) : PassedRecords :=
  fun record => records.any fun entry => entry.1 == record

/--
**Whether a key was left out**, given explicit passed-record presence
(`PassedRecords`) rather than sentinel keys inside the query.
-/
def leftOutWith (passed : PassedRecords) (query : Query) (key : Key) : Bool :=
  (query key).isNone &&
    match sourceOf key with
    | .message => false
    | .stored =>
      match recordOf key with
      | none => false
      | some record => record != "actor" && !passed record
    | .derived => true
    | .system => true

/--
**A key that was left out.** The query has no value for it, and cannot say
that there is none:

* a key marked `%`, a derived value that was not supplied;
* a key marked `$`, a system value that was not filled;
* a key of a field of a named record, as `@org.plan` is, when the query
  does not say that the record was passed (`markRecord`).

No other key is left out. A key of the message is not, as the message is
there whole. A field of the entity that is checked is not, nor is a field
of the actor's record, as both are always passed. And a field of a record
that was passed is not: the record has no such field.
-/
def leftOut (query : Query) (key : Key) : Bool :=
  (query key).isNone &&
    match sourceOf key with
    | .message => false
    | .stored =>
      match recordOf key with
      | none => false
      | some record => record != "actor" && (query (markRecord record)).isNone
    | .derived => true
    | .system => true

/-- `leftOut` agrees with `leftOutWith` using `passedIn`. -/
theorem leftOut_eq_leftOutWith (query : Query) (key : Key) :
    leftOut query key = leftOutWith (passedIn query) query key := by
  unfold leftOut leftOutWith passedIn
  cases hnone : (query key).isNone <;> simp only [Bool.false_and, Bool.true_and]
  cases sourceOf key <;> try rfl
  cases recordOf key with
  | none => rfl
  | some record =>
    cases query (markRecord record) <;> simp

/-- For well-named records, the sentinel-based `passedIn` of a gathered check
query equals direct membership in `records` (`passedOf`). -/
theorem passedIn_gather_eq_passedOf {system actorFields fields derived : List (String × Value)}
    {records : List (String × List (String × Value))} {record : String}
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hrecord : isFieldName record = true) (hother : record ≠ "actor") :
    passedIn (gather message (queryOf (requestFacts system actorFields))
        (queryOf (checkedFacts fields records derived))) record =
      passedOf records record := by
  unfold passedIn passedOf
  by_cases hmem : ∃ recordFields, (record, recordFields) ∈ records
  · obtain ⟨recordFields, hin⟩ := hmem
    rw [gather_markRecord hfields hnames hin hother]
    symm
    exact List.any_eq_true.mpr ⟨(record, recordFields), hin, beq_self_eq_true _⟩
  · have hnot : ∀ entry ∈ records, entry.1 ≠ record := fun entry hentry heq =>
      hmem ⟨entry.2, by rw [← heq]; exact hentry⟩
    rw [markRecord, gather_markRecordField_of_not_passed "" hfields hnames hrecord hother hnot]
    simp only [Option.isSome_none]
    symm
    exact List.any_eq_false.mpr fun entry hentry h => hnot entry hentry (beq_iff_eq.mp h)

/-- A key that has a value was not left out. -/
theorem leftOut_of_some {query : Query} {key : Key} {value : Value}
    (hvalue : query key = some value) : leftOut query key = false := by
  simp [leftOut, hvalue]

/-- A key that was left out has no value. -/
theorem eq_none_of_leftOut {query : Query} {key : Key} (h : leftOut query key = true) :
    query key = none := by
  simp only [leftOut, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1

/-- **A derived value with no value was left out.** -/
theorem leftOut_of_derived {query : Query} {key : Key} (hsource : sourceOf key = .derived)
    (hnone : query key = none) : leftOut query key = true := by
  simp [leftOut, hsource, hnone]

/-- **A system value with no value was left out.** -/
theorem leftOut_of_system {query : Query} {key : Key} (hsource : sourceOf key = .system)
    (hnone : query key = none) : leftOut query key = true := by
  simp [leftOut, hsource, hnone]

/-- A key of the message is never left out. -/
theorem leftOut_of_message {query : Query} {key : Key} (hsource : sourceOf key = .message) :
    leftOut query key = false := by
  simp [leftOut, hsource]

/-- **A field of the entity that is checked is never left out.** One that
the entity lacks is a fact the entity does not have. -/
theorem leftOut_markField {query : Query} {field : String} (hfield : isFieldName field = true) :
    leftOut query (markField field) = false := by
  simp [leftOut, sourceOf_markField, recordOf_markField hfield]

/-- **A field of the actor's record is never left out.** The actor's record
is always passed. -/
theorem leftOut_markRecordField_actor {query : Query} (field : String) :
    leftOut query (markRecordField "actor" field) = false := by
  simp [leftOut, sourceOf_markRecordField,
    recordOf_markRecordField (record := "actor") field (by decide)]

/--
**A field of a record that was not passed is left out.** The query does
not say that the record was passed, and has no value for the field.
-/
theorem leftOut_markRecordField {query : Query} {record : String} (field : String)
    (hrecord : isFieldName record = true) (hother : record ≠ "actor")
    (hmarker : query (markRecord record) = none)
    (hnone : query (markRecordField record field) = none) :
    leftOut query (markRecordField record field) = true := by
  simp [leftOut, sourceOf_markRecordField, recordOf_markRecordField field hrecord, hother,
    hmarker, hnone]

/--
**A field of a record that was passed is not left out**, whether the
record has the field or not.
-/
theorem leftOut_markRecordField_of_passed {query : Query} {record : String} (field : String)
    {mark : Value} (hrecord : isFieldName record = true)
    (hmarker : query (markRecord record) = some mark) :
    leftOut query (markRecordField record field) = false := by
  simp [leftOut, sourceOf_markRecordField, recordOf_markRecordField field hrecord, hmarker]

/--
A key that was left out of a query was left out of every query within it:
a wider query can only supply more.
-/
theorem leftOut_of_within {query wider : Query} {key : Key} (hsame : Within query wider)
    (h : leftOut wider key = true) : leftOut query key = true := by
  have hnone : ∀ other, wider other = none → query other = none := by
    intro other hwider
    cases hquery : query other with
    | none => rfl
    | some value =>
      rw [hsame other value hquery] at hwider
      cases hwider
  simp only [leftOut, Bool.and_eq_true, Option.isNone_iff_eq_none] at h ⊢
  refine ⟨hnone key h.1, ?_⟩
  have hrest := h.2
  cases hsource : sourceOf key with
  | message => rw [hsource] at hrest; cases hrest
  | derived => rfl
  | system => rfl
  | stored =>
    rw [hsource] at hrest
    cases hrecord : recordOf key with
    | none => rw [hrecord] at hrest; cases hrest
    | some record =>
      rw [hrecord] at hrest
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hrest ⊢
      exact ⟨hrest.1, hnone _ hrest.2⟩

section LeftOutPassed

variable {system actorFields fields derived : List (String × Value)}
variable {records : List (String × List (String × Value))}

/--
**A field of a record that the calling code did not pass is left out**,
whatever the field is, when the names are as the grammar says.
-/
theorem leftOut_of_not_passed {record : String} (field : String)
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hrecord : isFieldName record = true) (hother : record ≠ "actor")
    (hnot : ∀ entry ∈ records, entry.1 ≠ record) :
    leftOut (gather message (queryOf (requestFacts system actorFields))
        (queryOf (checkedFacts fields records derived))) (markRecordField record field) =
      true :=
  leftOut_markRecordField field hrecord hother
    (gather_markRecordField_of_not_passed "" hfields hnames hrecord hother hnot)
    (gather_markRecordField_of_not_passed field hfields hnames hrecord hother hnot)

/--
**A field of a record that the calling code passed is not left out**,
whether the record has the field or not, and when the record is passed
with no fields at all.
-/
theorem leftOut_of_passed {record : String} {recordFields : List (String × Value)}
    (field : String)
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hmem : (record, recordFields) ∈ records) (hother : record ≠ "actor") :
    leftOut (gather message (queryOf (requestFacts system actorFields))
        (queryOf (checkedFacts fields records derived))) (markRecordField record field) =
      false :=
  leftOut_markRecordField_of_passed field (hnames _ hmem)
    (gather_markRecord hfields hnames hmem hother)

end LeftOutPassed

/-- The pairs of a pattern that a query can answer, given explicit
passed-record presence. -/
def answerableWith (passed : PassedRecords) (query : Query) (pattern : Pattern) : Pattern :=
  pattern.filter fun pair => !leftOutWith passed query pair.1

/--
The pairs of a pattern that a query can answer: every pair but those whose
key was left out (`leftOut`).
-/
def answerable (query : Query) (pattern : Pattern) : Pattern :=
  pattern.filter fun pair => !leftOut query pair.1

/-- `answerable` agrees with `answerableWith` using `passedIn`. -/
theorem answerable_eq_answerableWith (query : Query) (pattern : Pattern) :
    answerable query pattern = answerableWith (passedIn query) query pattern :=
  List.filter_congr fun pair _ => by rw [leftOut_eq_leftOutWith]

/-- Which pairs of a pattern a query can answer. -/
@[simp] theorem mem_answerable_iff {query : Query} {pattern : Pattern} {pair : Key × Value} :
    pair ∈ answerable query pattern ↔ pair ∈ pattern ∧ leftOut query pair.1 = false := by
  simp only [answerable, List.mem_filter, Bool.not_eq_true']

/-- A query that a pattern matches is matched by the pairs it can answer. -/
theorem matches_answerable_of_matches {query : Query} {pattern : Pattern}
    (h : Matches pattern query) : Matches (answerable query pattern) query :=
  fun pair hmem => h pair (mem_answerable_iff.mp hmem).1

/--
A query that no key of a pattern was left out of can answer all of its
pairs.
-/
theorem answerable_eq_self {query : Query} {pattern : Pattern}
    (hpresent : ∀ pair ∈ pattern, leftOut query pair.1 = false) :
    answerable query pattern = pattern := by
  apply List.filter_eq_self.mpr
  intro pair hmem
  simp [hpresent pair hmem]

/--
Take a query and a wider one that only gives values to keys that were left
out of the first. If the wider query matches the pairs of a pattern that it
can answer, then the first query matches the pairs that it can answer.
-/
theorem matches_answerable_of_wider {query wider : Query} {pattern : Pattern}
    (hsame : Within query wider)
    (honly : ∀ key, query key = none → wider key ≠ none → leftOut query key = true)
    (h : Matches (answerable wider pattern) wider) :
    Matches (answerable query pattern) query := by
  intro pair hmem
  obtain ⟨hpattern, hkeep⟩ := mem_answerable_iff.mp hmem
  have hwiderKeep : leftOut wider pair.1 = false := by
    cases hleft : leftOut wider pair.1 with
    | false => rfl
    | true =>
      rw [leftOut_of_within hsame hleft] at hkeep
      cases hkeep
  obtain ⟨found, hfound, hmatch⟩ := h pair (mem_answerable_iff.mpr ⟨hpattern, hwiderKeep⟩)
  cases hquery : query pair.1 with
  | none =>
    have hleft := honly pair.1 hquery (by rw [hfound]; exact Option.some_ne_none found)
    rw [hleft] at hkeep
    cases hkeep
  | some value =>
    have hwiderValue : wider pair.1 = some value := hsame pair.1 value hquery
    rw [hwiderValue] at hfound
    have hvalue : value = found := Option.some.inj hfound
    rw [← hvalue] at hmatch
    exact ⟨value, rfl, hmatch⟩

/--
An operation on one entity, with the facts about the entities it involves,
each put as a query.

A save is a `create` when the entity is not yet in the store and an
`update` when it is. The derived values are worked out for each entity, so
an update has them twice: for the entity as stored and for the entity as it
would be written.
-/
inductive EntityOperation where
  /-- Read an entity. `stored` is the entity as loaded from the store. -/
  | load (stored : Query)
  /-- Delete an entity. `stored` is the entity as loaded from the store. -/
  | remove (stored : Query)
  /-- Save an entity that is not yet stored. `created` is the entity to be written. -/
  | create (created : Query)
  /-- Save an entity that is already stored. `stored` is the entity as loaded from the
  store, and `updated` is the entity as it would be written. -/
  | update (stored updated : Query)

namespace EntityOperation

/-- A property holds on every entity checked by an operation. -/
def Forall (P : Query → Prop) : EntityOperation → Prop
  | .load stored | .remove stored | .create stored => P stored
  | .update stored updated => P stored ∧ P updated

instance decidableForall {P : Query → Prop} [DecidablePred P] (operation : EntityOperation) :
    Decidable (operation.Forall P) := by
  cases operation <;> unfold Forall <;> infer_instance

theorem Forall.mono {P Q : Query → Prop} {operation : EntityOperation}
    (himp : ∀ e, P e → Q e) (h : operation.Forall P) : operation.Forall Q := by
  cases operation with
  | load _ | remove _ | create _ => exact himp _ h
  | update _ _ => exact ⟨himp _ h.1, himp _ h.2⟩

theorem Forall.iff {P Q : Query → Prop} {operation : EntityOperation}
    (hiff : ∀ e, P e ↔ Q e) : operation.Forall P ↔ operation.Forall Q :=
  ⟨Forall.mono fun e => (hiff e).mp, Forall.mono fun e => (hiff e).mpr⟩

theorem Forall.and {P Q : Query → Prop} {operation : EntityOperation} :
    operation.Forall (fun e => P e ∧ Q e) ↔ operation.Forall P ∧ operation.Forall Q := by
  cases operation with
  | load _ | remove _ | create _ => exact Iff.rfl
  | update _ _ =>
    exact ⟨fun ⟨⟨p1, q1⟩, p2, q2⟩ => ⟨⟨p1, p2⟩, q1, q2⟩,
      fun ⟨⟨p1, p2⟩, q1, q2⟩ => ⟨⟨p1, q1⟩, p2, q2⟩⟩

theorem Forall.not_of_not {P : Query → Prop} {operation : EntityOperation}
    (hnot : ∀ e, ¬ P e) : ¬ operation.Forall P := by
  cases operation with
  | load _ | remove _ | create _ => exact hnot _
  | update _ _ => exact fun h => hnot _ h.1

end EntityOperation

namespace Policy

variable {policy other base first second : Policy} {permission excluded : Permission}
variable {query wider : Query}

/-- The policy as asked of a query, given explicit passed-record presence. -/
def askedWith (passed : PassedRecords) (query : Query) : Policy → Policy
  | .grant permission => .grant permission
  | .union first second => .union (first.askedWith passed query) (second.askedWith passed query)
  | .excluding base excluded =>
    .excluding (base.askedWith passed query) (excluded.map (answerableWith passed query))

/--
**The policy as it is asked of a query.** In every exclusion, a pair whose
key was left out of the query (`leftOut`) is taken out of its pattern, so
that it counts as met. The grants are asked as they are written, and a
grant that tests a missing value gives nothing.
-/
def asked (query : Query) : Policy → Policy
  | .grant permission => .grant permission
  | .union first second => .union (first.asked query) (second.asked query)
  | .excluding base excluded => .excluding (base.asked query) (excluded.map (answerable query))

/-- `asked` agrees with `askedWith` using `passedIn`. -/
theorem asked_eq_askedWith :
    policy.asked query = policy.askedWith (passedIn query) query := by
  induction policy with
  | grant _ => rfl
  | union _ _ ih1 ih2 => simp only [asked, askedWith, ih1, ih2]
  | excluding _ _ ih =>
    simp only [asked, askedWith, ih]
    rw [List.map_congr_left fun p _ => answerable_eq_answerableWith query p]

/-- Asking leaves the grants as they are written. -/
theorem grants_asked : (policy.asked query).grants = policy.grants := by
  induction policy with
  | grant permission => rfl
  | union first second ihFirst ihSecond => simp only [asked, grants, ihFirst, ihSecond]
  | excluding base excluded ih => simpa only [asked, grants] using ih

/-- An exclusion that permits a query permits it as asked. -/
theorem permits_answerable_of_permits (h : excluded.Permits query) :
    Permission.Permits (excluded.map (answerable query)) query := by
  obtain ⟨pattern, hmem, hmatch⟩ := Permission.permits_iff.mp h
  exact Permission.permits_iff.mpr
    ⟨answerable query pattern, List.mem_map.mpr ⟨pattern, hmem, rfl⟩,
      matches_answerable_of_matches hmatch⟩

/--
**Asking never allows more.** A query that the policy allows as asked is
one that it allows as written.
-/
theorem allows_of_asked (h : (policy.asked query).Allows query) : policy.Allows query := by
  induction policy with
  | grant permission => exact h
  | union first second ihFirst ihSecond => exact h.imp ihFirst ihSecond
  | excluding base excluded ih =>
    exact ⟨ih h.1, fun hexcluded => h.2 (permits_answerable_of_permits hexcluded)⟩

/--
**With nothing left out, asking changes nothing.** When no key that an
exclusion tests was left out of the query, the policy as asked allows the
query exactly when the policy as written does.
-/
theorem asked_allows_iff
    (hpresent : ∀ pattern ∈ policy.exclusions, ∀ pair ∈ pattern,
      leftOut query pair.1 = false) :
    (policy.asked query).Allows query ↔ policy.Allows query := by
  induction policy with
  | grant permission => exact Iff.rfl
  | union first second ihFirst ihSecond =>
    exact or_congr
      (ihFirst fun pattern hmem => hpresent pattern (List.mem_append.mpr (.inl hmem)))
      (ihSecond fun pattern hmem => hpresent pattern (List.mem_append.mpr (.inr hmem)))
  | excluding base excluded ih =>
    have hsame : excluded.map (answerable query) = excluded := by
      have hmap : excluded.map (answerable query) = excluded.map id :=
        List.map_congr_left fun pattern hmem =>
          answerable_eq_self (hpresent pattern (List.mem_append.mpr (.inr hmem)))
      rw [hmap, List.map_id]
    show (base.asked query).Allows query ∧
      ¬ Permission.Permits (excluded.map (answerable query)) query ↔ _
    rw [hsame]
    exact and_congr (ih fun pattern hmem => hpresent pattern (List.mem_append.mpr (.inl hmem)))
      Iff.rfl

/-- Every key of a policy as asked is a key of the policy as written. -/
theorem mem_keys_asked {key : Key} (h : key ∈ (policy.asked query).keys) :
    key ∈ policy.keys := by
  induction policy with
  | grant permission => exact h
  | union first second ihFirst ihSecond =>
    rw [asked, keys_union, List.mem_append] at h
    rw [keys_union, List.mem_append]
    exact h.imp ihFirst ihSecond
  | excluding base excluded ih =>
    rw [asked, keys_excluding, List.mem_append] at h
    rw [keys_excluding, List.mem_append]
    rcases h with h | h
    · exact .inl (ih h)
    · obtain ⟨answered, hmem, hkey⟩ := List.mem_flatMap.mp h
      obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
      refine .inr (List.mem_flatMap.mpr ⟨pattern, hpattern, ?_⟩)
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hkey
      exact List.mem_map.mpr ⟨pair, (mem_answerable_iff.mp hpair).1, rfl⟩

/--
**Asking keeps a policy well formed.** Asking takes pairs out of the
exclusions and names no key that the policy does not.
-/
theorem WellFormed.asked (hwell : policy.WellFormed) : (policy.asked query).WellFormed :=
  fun key hkey => hwell key (mem_keys_asked hkey)

/--
**Asking keeps each key given once.** Asking takes pairs out of the
exclusions and adds none, so a pattern that gave each key once still does.
-/
theorem KeyedOnce.asked (honce : policy.KeyedOnce) : (policy.asked query).KeyedOnce := by
  induction policy with
  | grant permission => exact honce
  | union first second ihFirst ihSecond =>
    have hparts := keyedOnce_union.mp honce
    exact keyedOnce_union.mpr ⟨ihFirst hparts.1, ihSecond hparts.2⟩
  | excluding base excluded ih =>
    have hparts := keyedOnce_excluding.mp honce
    refine keyedOnce_excluding.mpr ⟨ih hparts.1, fun pattern hmem => ?_⟩
    obtain ⟨written, hwritten, rfl⟩ := List.mem_map.mp hmem
    exact (hparts.2 written hwritten).sublist (List.filter_sublist.map _)

/-- **A policy that can be defined can still be defined as it is asked.** So
the policy as asked of a query needs no second check. -/
theorem Definable.asked (hdefinable : policy.Definable) : (policy.asked query).Definable :=
  ⟨hdefinable.1.asked, hdefinable.2.asked⟩

/--
**Leaving a value out never helps.** Take a query that the policy allows
as asked, and a wider query that only gives values to keys that were left
out of it. The policy allows the wider query as asked. So if a request is
refused with a value supplied, it is refused with that value left out.
-/
theorem Allows.asked_wider (h : (policy.asked query).Allows query)
    (hsame : Within query wider)
    (honly : ∀ key, query key = none → wider key ≠ none → leftOut query key = true) :
    (policy.asked wider).Allows wider := by
  induction policy with
  | grant permission => exact Permission.Permits.extend h hsame
  | union first second ihFirst ihSecond => exact h.imp ihFirst ihSecond
  | excluding base excluded ih =>
    refine ⟨ih h.1, fun hexcluded => h.2 ?_⟩
    obtain ⟨answered, hmem, hmatch⟩ := Permission.permits_iff.mp hexcluded
    obtain ⟨pattern, hpattern, rfl⟩ := List.mem_map.mp hmem
    exact Permission.permits_iff.mpr
      ⟨answerable query pattern, List.mem_map.mpr ⟨pattern, hpattern, rfl⟩,
        matches_answerable_of_wider hsame honly hmatch⟩

/--
The clauses of the policy as it is asked of a query are the clauses of the
policy as written, with the pairs the query cannot answer left out of each
exclusion.
-/
theorem clauses_asked :
    (policy.asked query).clauses =
      policy.clauses.map fun clause => (clause.1, clause.2.map (answerable query)) := by
  induction policy with
  | grant permission => rfl
  | union first second ihFirst ihSecond =>
    simp only [asked, clauses, ihFirst, ihSecond, List.map_append]
  | excluding base excluded ih =>
    simp only [asked, clauses, ih, List.map_map]
    apply List.map_congr_left
    intro clause _
    simp only [Function.comp, List.map_append]

/-- Asking a merge is merging what each policy is when asked. -/
theorem asked_merge {policies : List Policy} :
    (merge policies).asked query = merge (policies.map (asked query)) := by
  induction policies with
  | nil => rfl
  | cons head tail ih =>
    show (head.asked query).union ((merge tail).asked query) = _
    rw [ih]
    rfl

/-! ## The entity check -/

/-- The entity check with explicit passed-record presence (`PassedRecords`),
decoupled from sentinel keys in the gathered query. -/
def AllowsEntityWith (policy : Policy) (passed : PassedRecords)
    (message actor entity : Query) : Prop :=
  (policy.askedWith passed (gather message actor entity)).Allows (gather message actor entity)

/--
**The entity check.** A policy allows an entity, for a given message and
actor, when it allows, as asked, the query gathered from all three.
-/
def AllowsEntity (policy : Policy) (message actor entity : Query) : Prop :=
  (policy.asked (gather message actor entity)).Allows (gather message actor entity)

/-- The sentinel-key entity check is equivalent to `AllowsEntityWith` using `passedIn`. -/
theorem allowsEntity_iff_allowsEntityWith :
    policy.AllowsEntity message actor entity ↔
      policy.AllowsEntityWith (passedIn (gather message actor entity)) message actor entity := by
  unfold AllowsEntity AllowsEntityWith
  rw [asked_eq_askedWith]

/-- Whether a policy allows an entity can be computed. -/
instance decidableAllowsEntity (policy : Policy) (message actor entity : Query) :
    Decidable (policy.AllowsEntity message actor entity) :=
  inferInstanceAs
    (Decidable ((policy.asked (gather message actor entity)).Allows (gather message actor entity)))

/--
**What each operation checks.**

* `load` and `remove` check the stored entity.
* `create` checks the entity to be written.
* `update` checks both the stored entity and the entity to be written. The
  actor must be allowed to touch what is there, and allowed to leave behind
  what they write.
-/
def AllowsOperation (policy : Policy) (message actor : Query)
    (operation : EntityOperation) : Prop :=
  operation.Forall (policy.AllowsEntity message actor)

/-- Whether a policy allows an operation can be computed. -/
instance decidableAllowsOperation (policy : Policy) (message actor : Query)
    (operation : EntityOperation) :
    Decidable (policy.AllowsOperation message actor operation) := by
  unfold AllowsOperation; infer_instance

/--
**List.** A list shows the actor the entities that the actor may load, and
no others. Each entity the store returns is checked as though the actor had
asked to load it. So `load` is the message that asks to load one entity of
that kind, and not the message that asked for the list. One grant then
serves a load and a list, and no access pattern tests the listing itself.
-/
def visible (policy : Policy) (load actor : Query) (entities : List Query) : List Query :=
  entities.filter fun entity => decide (policy.AllowsOperation load actor (.load entity))

variable {stored updated : Query} {entities : List Query}
variable {operation : EntityOperation}

/--
**A single grant is the core rule.** With one grant and nothing else, an
entity is allowed exactly when the permission permits the gathered query.
-/
theorem allowsEntity_grant :
    (grant permission).AllowsEntity message actor entity ↔
      permission.Permits (gather message actor entity) :=
  Iff.rfl

/-- A union allows an entity when either side does. -/
theorem allowsEntity_union :
    (first.union second).AllowsEntity message actor entity ↔
      first.AllowsEntity message actor entity ∨ second.AllowsEntity message actor entity :=
  Iff.rfl

/-- An exclusion only takes entities away. -/
theorem AllowsEntity.of_excluding
    (h : (base.excluding excluded).AllowsEntity message actor entity) :
    base.AllowsEntity message actor entity :=
  h.1

/--
**An entity that the policy allows, it allows as written.** The entity
check asks the policy of the gathered query, and asking never allows more.
-/
theorem AllowsEntity.allows (h : policy.AllowsEntity message actor entity) :
    policy.Allows (gather message actor entity) :=
  allows_of_asked h

/--
**With nothing left out, the entity check is the policy as written.** When
no key that an exclusion tests was left out of the facts, an entity is
allowed exactly when the policy allows the gathered query.
-/
theorem allowsEntity_iff_allows
    (hpresent : ∀ pattern ∈ policy.exclusions, ∀ pair ∈ pattern,
      leftOut (gather message actor entity) pair.1 = false) :
    policy.AllowsEntity message actor entity ↔ policy.Allows (gather message actor entity) :=
  asked_allows_iff hpresent

/--
The records that the exclusions of a policy test: the record of each key
`@record.field` that a pattern of an exclusion names, apart from `actor`.
A record is listed once for each key that names it.

These are the records a check has to be passed. One that is not passed
counts as met wherever an exclusion tests it, so the exclusion applies on
what else it tests. The calling code passes each of them with the entity,
with no fields where the entity has no such record.
-/
def excludedRecords (policy : Policy) : List String :=
  (policy.exclusions.flatMap fun pattern =>
    pattern.filterMap fun pair => recordOf pair.1).filter (· != "actor")

/-- The record of a key that an exclusion tests is one of `excludedRecords`,
unless it is the actor's. -/
theorem mem_excludedRecords {pattern : Pattern} {pair : Key × Value} {record : String}
    (hpattern : pattern ∈ policy.exclusions) (hpair : pair ∈ pattern)
    (hrecord : recordOf pair.1 = some record) (hother : record ≠ "actor") :
    record ∈ policy.excludedRecords := by
  simp only [excludedRecords, List.mem_filter, List.mem_flatMap, List.mem_filterMap,
    bne_iff_ne, ne_eq]
  exact ⟨⟨pattern, hpattern, pair, hpair, hrecord⟩, hother⟩

/--
**With every record passed and every value given, the entity check is the
policy as written.** Suppose the query says that each record of
`excludedRecords` was passed, and has a value for each derived value and
each system value that an exclusion names. Then nothing an exclusion tests
was left out, and an entity is allowed exactly when the policy allows the
gathered query.
-/
theorem allowsEntity_iff_allows_of_passed
    (hrecords : ∀ record ∈ policy.excludedRecords,
      gather message actor entity (markRecord record) ≠ none)
    (hvalues : ∀ pattern ∈ policy.exclusions, ∀ pair ∈ pattern,
      sourceOf pair.1 = .derived ∨ sourceOf pair.1 = .system →
        gather message actor entity pair.1 ≠ none) :
    policy.AllowsEntity message actor entity ↔ policy.Allows (gather message actor entity) := by
  refine allowsEntity_iff_allows fun pattern hpattern pair hpair => ?_
  cases hvalue : gather message actor entity pair.1 with
  | some value => exact leftOut_of_some hvalue
  | none =>
    simp only [leftOut, hvalue, Option.isNone_none, Bool.true_and]
    cases hsource : sourceOf pair.1 with
    | message => rfl
    | stored =>
      cases hrecord : recordOf pair.1 with
      | none => rfl
      | some record =>
        by_cases hother : record = "actor"
        · simp [hother]
        · cases hmark : gather message actor entity (markRecord record) with
          | none =>
            exact absurd hmark
              (hrecords record (mem_excludedRecords hpattern hpair hrecord hother))
          | some _ => simp [hmark]
    | derived => exact absurd hvalue (hvalues pattern hpattern pair hpair (.inl hsource))
    | system => exact absurd hvalue (hvalues pattern hpattern pair hpair (.inr hsource))

/--
**The entity check as a flat list of clauses.** An entity is allowed
exactly when some clause of the policy grants the gathered query and, with
the pairs whose key was left out taken as met, does not exclude it.
-/
theorem allowsEntity_iff_clauses :
    policy.AllowsEntity message actor entity ↔
      ∃ clause ∈ policy.clauses, clause.1.Permits (gather message actor entity) ∧
        ¬ Permission.Permits (clause.2.map (answerable (gather message actor entity)))
          (gather message actor entity) := by
  unfold AllowsEntity
  rw [allows_iff_clauses, clauses_asked]
  constructor
  · intro ⟨clause, hmem, hgranted, hclear⟩
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hmem
    exact ⟨original, horiginal, hgranted, hclear⟩
  · intro ⟨clause, hmem, hgranted, hclear⟩
    exact ⟨_, List.mem_map.mpr ⟨clause, hmem, rfl⟩, hgranted, hclear⟩

/--
**A message cannot state a fact.** Two messages that agree on every key
with no mark get the same answer. Whatever a message holds under a key
marked `@`, `%` or `$` changes nothing.
-/
theorem allowsEntity_congr_message {other : Query}
    (hagree : ∀ key, sourceOf key = .message → message key = other key) :
    policy.AllowsEntity message actor entity ↔ policy.AllowsEntity other actor entity := by
  unfold AllowsEntity
  rw [gather_eq_of_message_agree hagree]

/--
**Leaving a derived value or a record out never helps.** Take an entity
that the policy allows, and facts about it that only give values to keys
that were left out: derived values, and the fields of records that were
not passed. The policy allows the entity with those facts too. So if a
request is refused with a value or a record supplied, it is refused with
it left out.
-/
theorem AllowsEntity.supply {wider : Query}
    (h : policy.AllowsEntity message actor entity)
    (hsame : Within entity wider)
    (honly : ∀ key, entity key = none → wider key ≠ none →
      leftOut (gather message actor entity) key = true) :
    policy.AllowsEntity message actor wider := by
  refine Allows.asked_wider h ?_ ?_
  · intro key value hvalue
    cases hsource : sourceOf key with
    | message => rw [gather_of_message hsource] at hvalue ⊢; exact hvalue
    | system => rw [gather_of_system hsource] at hvalue ⊢; exact hvalue
    | stored =>
      rw [gather_of_stored hsource] at hvalue ⊢
      cases hactor : actor key with
      | some found => rw [hactor] at hvalue; exact hvalue
      | none =>
        rw [hactor] at hvalue
        exact hsame key value hvalue
    | derived =>
      rw [gather_of_derived hsource] at hvalue ⊢
      exact hsame key value hvalue
  · intro key hnone hwider
    cases hsource : sourceOf key with
    | message =>
      rw [gather_of_message hsource] at hnone hwider
      exact absurd hnone hwider
    | system =>
      rw [gather_of_system hsource] at hnone hwider
      exact absurd hnone hwider
    | derived =>
      rw [gather_of_derived hsource] at hnone hwider
      exact honly key hnone hwider
    | stored =>
      rw [gather_of_stored hsource] at hnone hwider
      cases hactor : actor key with
      | some found => rw [hactor] at hnone; cases hnone
      | none =>
        rw [hactor] at hnone hwider
        exact honly key hnone hwider

/--
**Leaving a record out never helps.** Take an entity that the policy
allows, checked with facts that do not say that the record `record` was
passed, and facts that add only keys of that record: its fields, and the
key that says it was passed. The policy allows the entity with those facts
too. The facts about the actor hold nothing under a key of that record, as
they do not when the names are as the grammar says.
-/
theorem AllowsEntity.supply_record {wider : Query} {record : String}
    (h : policy.AllowsEntity message actor entity)
    (hrecord : isFieldName record = true) (hother : record ≠ "actor")
    (hactor : ∀ key, recordOf key = some record → actor key = none)
    (hnot : entity (markRecord record) = none)
    (hsame : Within entity wider)
    (honly : ∀ key, entity key = none → wider key ≠ none → recordOf key = some record) :
    policy.AllowsEntity message actor wider := by
  refine h.supply hsame fun key hnone hwider => ?_
  have hkey := honly key hnone hwider
  have hsource := sourceOf_of_recordOf hkey
  simp [leftOut, hsource, hkey, hother, hactor key hkey, hnone,
    sourceOf_markRecord record, hactor _ (recordOf_markRecord hrecord), hnot]

/--
**Leaving a derived value out never helps.** Take an entity that the
policy allows, and facts about it that only add derived values. The policy
allows the entity with those facts too.
-/
theorem AllowsEntity.supply_derived {wider : Query}
    (h : policy.AllowsEntity message actor entity)
    (hsame : Within entity wider)
    (honly : ∀ key, entity key = none → wider key ≠ none → sourceOf key = .derived) :
    policy.AllowsEntity message actor wider :=
  h.supply hsame fun key hnone hwider =>
    have hsource := honly key hnone hwider
    leftOut_of_derived hsource (by rw [gather_of_derived hsource]; exact hnone)

/--
**Leaving a system value out never helps.** Take an entity that the policy
allows, and facts about the request that only add system values. The
policy allows the entity with those facts too.
-/
theorem AllowsEntity.supply_system {wider : Query}
    (h : policy.AllowsEntity message actor entity)
    (hsame : Within actor wider)
    (honly : ∀ key, actor key = none → wider key ≠ none → sourceOf key = .system) :
    policy.AllowsEntity message wider entity := by
  have hstored : ∀ key, sourceOf key = .stored → wider key = actor key := by
    intro key hsource
    cases hactor : actor key with
    | some value => exact hsame key value hactor
    | none =>
      cases hwider : wider key with
      | none => rfl
      | some value =>
        have hsystem := honly key hactor (by rw [hwider]; exact Option.some_ne_none value)
        rw [hsource] at hsystem
        cases hsystem
  refine Allows.asked_wider h ?_ ?_
  · intro key value hvalue
    cases hsource : sourceOf key with
    | message => rw [gather_of_message hsource] at hvalue ⊢; exact hvalue
    | system =>
      rw [gather_of_system hsource] at hvalue ⊢
      exact hsame key value hvalue
    | stored =>
      rw [gather_of_stored hsource] at hvalue ⊢
      rw [hstored key hsource]
      exact hvalue
    | derived => rw [gather_of_derived hsource] at hvalue ⊢; exact hvalue
  · intro key hnone hwider
    cases hsource : sourceOf key with
    | message =>
      rw [gather_of_message hsource] at hnone hwider
      exact absurd hnone hwider
    | derived =>
      rw [gather_of_derived hsource] at hnone hwider
      exact absurd hnone hwider
    | stored =>
      rw [gather_of_stored hsource] at hnone hwider
      rw [hstored key hsource] at hwider
      exact absurd hnone hwider
    | system =>
      exact leftOut_of_system hsource hnone

/-- **Default deny.** A policy that grants no pattern allows no entity. -/
theorem not_allowsEntity_of_grants_eq_nil (hnone : policy.grants = []) :
    ¬ policy.AllowsEntity message actor entity :=
  not_allows_of_grants_eq_nil (grants_asked.trans hnone)

/-- **Default deny**, for operations. -/
theorem not_allowsOperation_of_grants_eq_nil (hnone : policy.grants = []) :
    ¬ policy.AllowsOperation message actor operation :=
  EntityOperation.Forall.not_of_not fun _ => not_allowsEntity_of_grants_eq_nil hnone

/--
**Allowing more entities allows more operations.** A policy that allows
every entity another one allows also allows every operation the other one
allows. So merging a policy in only adds operations
(`Policy.allowsEntity_union`), and an exclusion only takes operations away
(`Policy.AllowsEntity.of_excluding`).
-/
theorem AllowsOperation.mono (h : policy.AllowsOperation message actor operation)
    (hmore : ∀ entity, policy.AllowsEntity message actor entity →
      other.AllowsEntity message actor entity) :
    other.AllowsOperation message actor operation :=
  EntityOperation.Forall.mono hmore h

/--
An update cannot touch an entity the policy does not allow. Writing allowed
values over someone else's entity is refused.
-/
theorem allowsEntity_stored_of_update
    (h : policy.AllowsOperation message actor (.update stored updated)) :
    policy.AllowsEntity message actor stored :=
  h.1

/--
An update cannot leave behind an entity the policy does not allow. Moving
an entity out of the actor's own reach is refused.
-/
theorem allowsEntity_updated_of_update
    (h : policy.AllowsOperation message actor (.update stored updated)) :
    policy.AllowsEntity message actor updated :=
  h.2

/--
**An exclusion applies when it permits the gathered query once the pairs
whose key was left out are taken as met.** The entity is then refused.
-/
theorem not_allowsEntity_of_excluded_asked
    (hexcluded : Permission.Permits
      (excluded.map (answerable (gather message actor entity))) (gather message actor entity)) :
    ¬ (base.excluding excluded).AllowsEntity message actor entity :=
  fun h => h.2 hexcluded

/-- **An excluded entity is refused.** -/
theorem not_allowsEntity_of_excluded
    (hexcluded : excluded.Permits (gather message actor entity)) :
    ¬ (base.excluding excluded).AllowsEntity message actor entity :=
  not_allowsEntity_of_excluded_asked (permits_answerable_of_permits hexcluded)

/--
**An exclusion holds on both sides of an update.** An update is refused
when the exclusion permits the stored entity, and when it permits the
entity to be written. So an actor can neither change an excluded entity
into one they may keep, nor turn an entity into an excluded one.
-/
theorem not_allowsOperation_update_of_excluded
    (hexcluded : excluded.Permits (gather message actor stored) ∨
      excluded.Permits (gather message actor updated)) :
    ¬ (base.excluding excluded).AllowsOperation message actor (.update stored updated) :=
  fun h => hexcluded.elim (fun hstored => not_allowsEntity_of_excluded hstored h.1)
    (fun hupdated => not_allowsEntity_of_excluded hupdated h.2)

/--
**A list shows exactly what the actor may load.** An entity is shown when
the store returned it and the policy allows the actor to load it, under
the message that asks to load it, and never otherwise.
-/
theorem mem_visible_iff_load :
    entity ∈ policy.visible message actor entities ↔
      entity ∈ entities ∧ policy.AllowsOperation message actor (.load entity) := by
  simp only [visible, List.mem_filter, decide_eq_true_eq]

/--
**A list shows exactly the entities the policy allows.** The load of an
entity checks that entity as stored, so an entity is shown when the store
returned it and the policy allows it, under the message that asks to load
it.
-/
theorem mem_visible_iff :
    entity ∈ policy.visible message actor entities ↔
      entity ∈ entities ∧ policy.AllowsEntity message actor entity :=
  mem_visible_iff_load

/-- **Default deny.** A policy that grants no pattern shows nothing in a list. -/
theorem visible_of_grants_eq_nil (hnone : policy.grants = []) :
    policy.visible message actor entities = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro entity hmem
  exact not_allowsEntity_of_grants_eq_nil hnone (mem_visible_iff.mp hmem).2

/-- A policy that allows more entities shows at least the same entities in a list. -/
theorem mem_visible_mono (hmem : entity ∈ policy.visible message actor entities)
    (hmore : ∀ entity, policy.AllowsEntity message actor entity →
      other.AllowsEntity message actor entity) :
    entity ∈ other.visible message actor entities :=
  let ⟨hin, hallows⟩ := mem_visible_iff.mp hmem
  mem_visible_iff.mpr ⟨hin, hmore _ hallows⟩

/-- **An excluded entity is never listed.** -/
theorem not_mem_visible_of_excluded
    (hexcluded : excluded.Permits (gather message actor entity)) :
    entity ∉ (base.excluding excluded).visible message actor entities :=
  fun hmem => not_allowsEntity_of_excluded hexcluded (mem_visible_iff.mp hmem).2

/-! ## The check, from what is passed

The entity check as an implementation makes it. The core fills the system
values. The calling code passes the fields of the actor's record, and for
the entity its fields, each other record under a name with its fields, and
the derived values. Every name the calling code passes is checked first,
on the seven conditions of `WellNamed`. Where one is broken the check
gives no answer: it fails with an error that names the name. A wrong name
is a mistake in the calling code, and a refusal would look like a rule at
work. The names of the system values are not checked, as the core fills
them.

`check` is the check of one entity. An update is passed two entities and
a list returns many, and an implementation makes the check for each. So
an operation that is passed a wrong name gives no answer either.

`check` is defined for every policy, whether it can be defined or not. An
implementation refuses a policy that is not well formed, or that gives a
key twice in one pattern, when the policy is defined (`Policy.define`),
and so makes no check with it.
-/

/--
**The entity check, from what is passed.** An error when the names break
one of the seven conditions (`WellNamed`, `checkNames`), and otherwise the
answer of the entity check on the facts as the core writes them.
-/
def check (policy : Policy) (message : Query) (system actorFields fields : List (String × Value))
    (records : List (String × List (String × Value))) (derived : List (String × Value)) :
    Except NameError Bool :=
  match checkNames actorFields fields records derived with
  | .error error => .error error
  | .ok _ =>
    .ok (decide (policy.AllowsEntity message (queryOf (requestFacts system actorFields))
      (queryOf (checkedFacts fields records derived))))

section Check

variable {system actorFields fields derived : List (String × Value)}
variable {records : List (String × List (String × Value))}

/--
**The check answers exactly when the names are as the grammar says**, and
its answer is then the entity check on the facts as the core writes them.
-/
theorem check_eq_ok_iff {answer : Bool} :
    policy.check message system actorFields fields records derived = .ok answer ↔
      WellNamed actorFields fields records derived ∧
        (answer = true ↔
          policy.AllowsEntity message (queryOf (requestFacts system actorFields))
            (queryOf (checkedFacts fields records derived))) := by
  unfold check
  cases hnames : checkNames actorFields fields records derived with
  | error error =>
    have hnot : ¬ WellNamed actorFields fields records derived := fun hwell => by
      rw [checkNames_eq_ok_iff.mpr hwell] at hnames
      cases hnames
    simp only [reduceCtorEq, false_iff]
    exact fun hboth => hnot hboth.1
  | ok _ =>
    have hwell : WellNamed actorFields fields records derived := checkNames_eq_ok_iff.mp hnames
    cases answer <;> simp [hwell]

/-- **With names as the grammar says, the check answers.** -/
theorem check_of_wellNamed (hwell : WellNamed actorFields fields records derived) :
    policy.check message system actorFields fields records derived =
      .ok (decide (policy.AllowsEntity message (queryOf (requestFacts system actorFields))
        (queryOf (checkedFacts fields records derived)))) := by
  unfold check
  rw [checkNames_eq_ok_iff.mpr hwell]

/--
**An error of the check is true of what was passed.** The name it names
was passed, and is wrong in the way the error says. So the check gives an
error only when a name is wrong, and the error says which.
-/
theorem holds_of_check {error : NameError}
    (h : policy.check message system actorFields fields records derived = .error error) :
    error.Holds actorFields fields records derived := by
  unfold check at h
  cases hnames : checkNames actorFields fields records derived with
  | error found =>
    rw [hnames] at h
    cases h
    exact holds_of_checkNames hnames
  | ok _ =>
    rw [hnames] at h
    cases h

/-- **With a wrong name, the check gives an error and no answer.** -/
theorem check_error_of_not_wellNamed (hnot : ¬ WellNamed actorFields fields records derived) :
    ∃ error : NameError,
      policy.check message system actorFields fields records derived = .error error ∧
        error.Holds actorFields fields records derived := by
  cases hcheck : policy.check message system actorFields fields records derived with
  | error error => exact ⟨error, rfl, holds_of_check hcheck⟩
  | ok answer => exact absurd (check_eq_ok_iff.mp hcheck).1 hnot

end Check

end Policy

/--
**The found value for an entity.** The value found for an entity, for a
given message and actor, is what a router's `find` answers for the
gathered query. For a valid router, something is found exactly when a
grant of the router's patterns allows the entity.
-/
theorem find_gather_isSome_iff {α : Type} {router : Router α} (hvalid : router.Valid) :
    (router.find (gather message actor entity)).isSome ↔
      (Policy.grant (Permission.ofRouter router)).AllowsEntity message actor entity :=
  find_isSome_iff hvalid

end SenecaAccess
