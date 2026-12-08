import SenecaAccess.Policy

/-!
# Keys

Where a key of an access pattern reads its value.

A check reads facts from several sources: the message, the stored records
and the values the calling code derives. Each source has its own keys, so
that no source can state a fact that belongs to another. A key says which
source it reads by its mark, the character it begins with:

* no mark: a key of the Seneca message, as it is written in the message;
* `@`: a field of a stored record. `@status` is the field `status` of the
  entity that is checked. `@actor.role` is the field `role` of the record
  named `actor`, and any other record the calling code passes is named the
  same way, as `@org.plan` is;
* `%`: a value that the calling code derived for this check, such as
  `%member`;
* `$`: reserved for Seneca's own values. No key with this mark is defined.

After its mark a key is a lower-case letter and then lower-case letters,
digits, `_` and `.`, where `.` separates a namespace. As a regular
expression a key is `/^[$@%]?[a-z][a-z_0-9.]*$/`. A field name of a Seneca
entity is `/^[a-z][a-z_0-9]*$/`, with no `.`, so a field can never be taken
for a field of a named record.

These marks are for access patterns only. The patterns that route Seneca
messages are as they were.

Neither patrun nor this specification derives a value. The calling code
supplies each derived value, and a pattern tests it as it tests any other.
-/

namespace SenecaAccess

open Patrun

/-- Where a key of an access pattern reads its value. -/
inductive Source where
  /-- No mark: a key of the Seneca message. -/
  | message
  /-- `@`: a field of a stored record. -/
  | stored
  /-- `%`: a value that the calling code derived. -/
  | derived
  /-- `$`: reserved for Seneca's own values. -/
  | system
  deriving DecidableEq, Repr

/-- The first byte of a key, or `0` for the empty key. -/
def markByte (key : Key) : UInt8 :=
  key.toUTF8[0]?.getD 0

/--
**The source of a key** is given by its mark, which is its first byte: `@`
is 64, `%` is 37 and `$` is 36. A key that begins with anything else is a
message key, and so is the empty key.
-/
def sourceOf (key : Key) : Source :=
  if markByte key == 64 then .stored
  else if markByte key == 37 then .derived
  else if markByte key == 36 then .system
  else .message

/-! ## The grammar -/

/-- A lower-case letter, `a` to `z`. -/
def isLetter (c : Char) : Bool :=
  decide ('a' ≤ c) && decide (c ≤ 'z')

/-- A character of a field name: a lower-case letter, a digit or `_`. -/
def isFieldChar (c : Char) : Bool :=
  isLetter c || (decide ('0' ≤ c) && decide (c ≤ '9')) || c == '_'

/-- The characters of a field name: a letter, then field characters. -/
def isFieldChars : List Char → Bool
  | [] => false
  | first :: rest => isLetter first && rest.all isFieldChar

/-- The characters of a name: a letter, then field characters and `.`. -/
def isNameChars : List Char → Bool
  | [] => false
  | first :: rest => isLetter first && rest.all fun c => isFieldChar c || c == '.'

/--
**A field name** of a Seneca entity: `/^[a-z][a-z_0-9]*$/`. It has no
capital letter and no `.`.
-/
def isFieldName (name : String) : Bool :=
  isFieldChars name.toList

/--
**A key of an access pattern**: `/^[$@%]?[a-z][a-z_0-9.]*$/`. A mark or
none, then a name.
-/
def isAccessKey (key : Key) : Bool :=
  match key.toList with
  | '@' :: name => isNameChars name
  | '%' :: name => isNameChars name
  | '$' :: name => isNameChars name
  | name => isNameChars name

/--
A stored key in one of its two forms: `@field`, for a field of the entity
that is checked, or `@record.field`, for a field of a named record. The
record's name and the field's are each a field name.
-/
def isStoredKey (key : Key) : Bool :=
  match key.toList with
  | '@' :: rest =>
    match rest.span (· != '.') with
    | (field, []) => isFieldChars field
    | (record, _ :: field) => isFieldChars record && isFieldChars field
  | _ => false

/--
**A key that a policy may name.** It is a key by the grammar. It is not a
`$` key, since none is defined. And if it is an `@` key it is in one of
the two forms of a stored key.
-/
def isPolicyKey (key : Key) : Bool :=
  isAccessKey key &&
    match sourceOf key with
    | .system => false
    | .stored => isStoredKey key
    | _ => true

/-! ## The marks the core writes

The calling code passes the fields of the entity under their own names,
each other record under a name with its fields, and each derived value
under its name. The core adds the mark. So the calling code never writes a
mark, and what it passes for one source cannot land under a key of another.
-/

/-- The key of a field of the entity that is checked: `@` and the field's name. -/
def markField (field : String) : Key := "@" ++ field

/-- The key of a field of a named record: `@`, the record's name, `.` and the
field's name. -/
def markRecordField (record field : String) : Key := "@" ++ record ++ "." ++ field

/-- The key of a derived value: `%` and its name. -/
def markDerived (name : String) : Key := "%" ++ name

/-- A string that begins with a mark has the mark's first byte. -/
theorem markByte_append_of_pos {mark rest : String} (hpos : 0 < mark.toUTF8.size) :
    markByte (mark ++ rest) = markByte mark := by
  unfold markByte
  have hsize : 0 < (mark ++ rest).toUTF8.size := by
    simp only [String.toUTF8, String.toByteArray_append, ByteArray.size_append]
    simp only [String.toUTF8] at hpos
    omega
  rw [getElem?_pos _ 0 hsize, getElem?_pos _ 0 hpos]
  simp only [String.toUTF8, String.toByteArray_append]
  simp only [Option.getD_some]
  exact ByteArray.getElem_append_left hpos

/--
**A field is read as a stored fact**, whatever its name is. No name the
calling code passes for a field gives a key of another source.
-/
theorem sourceOf_markField (field : String) : sourceOf (markField field) = .stored := by
  unfold sourceOf markField
  rw [markByte_append_of_pos (by decide)]
  decide

/-- **A field of a named record is read as a stored fact**, whatever the names are. -/
theorem sourceOf_markRecordField (record field : String) :
    sourceOf (markRecordField record field) = .stored := by
  unfold sourceOf markRecordField
  rw [String.append_assoc, String.append_assoc, markByte_append_of_pos (by decide)]
  decide

/-- **A derived value is read as a derived value**, whatever its name is. -/
theorem sourceOf_markDerived (name : String) : sourceOf (markDerived name) = .derived := by
  unfold sourceOf markDerived
  rw [markByte_append_of_pos (by decide)]
  decide

/-- The characters of a field's key. -/
theorem toList_markField (field : String) : (markField field).toList = '@' :: field.toList := by
  simp [markField, String.toList_append]

/-- The characters of the key of a field of a named record. -/
theorem toList_markRecordField (record field : String) :
    (markRecordField record field).toList = '@' :: (record.toList ++ '.' :: field.toList) := by
  simp [markRecordField, String.toList_append]

/-- The characters of a derived value's key. -/
theorem toList_markDerived (name : String) : (markDerived name).toList = '%' :: name.toList := by
  simp [markDerived, String.toList_append]

/-- Two fields of the entity never share a key. -/
theorem markField_inj {field other : String} (h : markField field = markField other) :
    field = other := by
  have hlist := congrArg String.toList h
  rw [toList_markField, toList_markField] at hlist
  exact String.toList_inj.mp (List.cons.inj hlist).2

/-- Two derived values never share a key. -/
theorem markDerived_inj {name other : String} (h : markDerived name = markDerived other) :
    name = other := by
  have hlist := congrArg String.toList h
  rw [toList_markDerived, toList_markDerived] at hlist
  exact String.toList_inj.mp (List.cons.inj hlist).2

/-- A character of a field name is not `.`. -/
theorem isFieldChar_ne_dot {c : Char} (h : isFieldChar c = true) : c ≠ '.' := by
  intro hdot
  subst hdot
  exact absurd h (by decide)

/-- A field name has no `.` in it. -/
theorem not_dot_mem_of_isFieldChars {chars : List Char} (h : isFieldChars chars = true) :
    '.' ∉ chars := by
  cases chars with
  | nil => simp
  | cons first rest =>
    simp only [isFieldChars, Bool.and_eq_true, List.all_eq_true] at h
    intro hmem
    cases List.mem_cons.mp hmem with
    | inl hfirst =>
      subst hfirst
      exact absurd h.1 (by decide)
    | inr hrest => exact isFieldChar_ne_dot (h.2 _ hrest) rfl

/-- Two lists that are cut at their first `.` are equal part by part. -/
theorem append_dot_inj {first rest other otherRest : List Char}
    (hfirst : '.' ∉ first) (hother : '.' ∉ other)
    (h : first ++ '.' :: rest = other ++ '.' :: otherRest) :
    first = other ∧ rest = otherRest := by
  induction first generalizing other with
  | nil =>
    cases other with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons head tail =>
      have hhead : '.' = head := (List.cons.inj h).1
      exact absurd (hhead ▸ List.mem_cons_self) hother
  | cons head tail ih =>
    cases other with
    | nil =>
      have hhead : head = '.' := (List.cons.inj h).1
      exact absurd (hhead ▸ List.mem_cons_self) hfirst
    | cons otherHead otherTail =>
      have hcons := List.cons.inj h
      have htail := ih (fun hmem => hfirst (List.mem_cons_of_mem _ hmem))
        (fun hmem => hother (List.mem_cons_of_mem _ hmem)) hcons.2
      exact ⟨by rw [hcons.1, htail.1], htail.2⟩

/--
**A field of the entity is never read as a field of a named record.** A
field name has no `.`, and the key of a named record's field has one.
-/
theorem markField_ne_markRecordField {field record other : String}
    (hfield : isFieldName field = true) : markField field ≠ markRecordField record other := by
  intro h
  have hlist := congrArg String.toList h
  rw [toList_markField, toList_markRecordField] at hlist
  have hdot : '.' ∈ field.toList := by
    rw [(List.cons.inj hlist).2]
    exact List.mem_append_right _ List.mem_cons_self
  exact not_dot_mem_of_isFieldChars hfield hdot

/--
**Two named records never share a key**, and nor do two fields of one
record, when each record's name is a field name.
-/
theorem markRecordField_inj {record field other otherField : String}
    (hrecord : isFieldName record = true) (hother : isFieldName other = true)
    (h : markRecordField record field = markRecordField other otherField) :
    record = other ∧ field = otherField := by
  have hlist := congrArg String.toList h
  rw [toList_markRecordField, toList_markRecordField] at hlist
  have hparts := append_dot_inj (not_dot_mem_of_isFieldChars hrecord)
    (not_dot_mem_of_isFieldChars hother) (List.cons.inj hlist).2
  exact ⟨String.toList_inj.mp hparts.1, String.toList_inj.mp hparts.2⟩

/-- A stored fact and a derived value never share a key. -/
theorem markField_ne_markDerived (field name : String) : markField field ≠ markDerived name := by
  intro h
  have hsource := congrArg sourceOf h
  rw [sourceOf_markField, sourceOf_markDerived] at hsource
  cases hsource

/-- A field of a named record and a derived value never share a key. -/
theorem markRecordField_ne_markDerived (record field name : String) :
    markRecordField record field ≠ markDerived name := by
  intro h
  have hsource := congrArg sourceOf h
  rw [sourceOf_markRecordField, sourceOf_markDerived] at hsource
  cases hsource

/-! ## The marks and the grammar

The key the core writes for a field name, or for a derived value whose
name is a name, is a key that a policy may name. So a policy can test
every fact that the calling code can pass.
-/

/-- Cutting a list where every element passes the test leaves it whole. -/
theorem span_loop_of_all {α : Type} {test : α → Bool} :
    ∀ (items done : List α), (∀ item ∈ items, test item = true) →
      List.span.loop test items done = (done.reverse ++ items, [])
  | [], done, _ => by simp [List.span.loop]
  | item :: rest, done, hall => by
    have hitem : test item = true := hall item List.mem_cons_self
    have hrest := span_loop_of_all rest (item :: done)
      (fun other hmem => hall other (List.mem_cons_of_mem _ hmem))
    simp only [List.span.loop, hitem, hrest, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- Cutting at the first element that fails the test. -/
theorem span_loop_append {α : Type} {test : α → Bool} {stop : α} {after : List α}
    (hstop : test stop = false) :
    ∀ (items done : List α), (∀ item ∈ items, test item = true) →
      List.span.loop test (items ++ stop :: after) done = (done.reverse ++ items, stop :: after)
  | [], done, _ => by simp [List.span.loop, hstop]
  | item :: rest, done, hall => by
    have hitem : test item = true := hall item List.mem_cons_self
    have hrest := span_loop_append (after := after) hstop rest (item :: done)
      (fun other hmem => hall other (List.mem_cons_of_mem _ hmem))
    simp only [List.cons_append, List.span.loop, hitem, hrest, List.reverse_cons,
      List.append_assoc, List.nil_append]

/-- Every character of a list with no `.` passes the test for not being one. -/
theorem all_ne_dot {chars : List Char} (h : '.' ∉ chars) :
    ∀ c ∈ chars, (c != '.') = true := by
  intro c hmem
  simp only [bne_iff_ne, ne_eq]
  intro hdot
  exact h (hdot ▸ hmem)

/-- Cutting a list with no `.` at its first `.` leaves it whole. -/
theorem span_of_not_dot_mem {chars : List Char} (h : '.' ∉ chars) :
    chars.span (· != '.') = (chars, []) := by
  unfold List.span
  rw [span_loop_of_all chars [] (all_ne_dot h)]
  rfl

/-- Cutting at the first `.` gives what comes before it and what follows. -/
theorem span_append_dot {first rest : List Char} (h : '.' ∉ first) :
    (first ++ '.' :: rest).span (· != '.') = (first, '.' :: rest) := by
  unfold List.span
  rw [span_loop_append (by decide) first [] (all_ne_dot h)]
  rfl

/-- A field name is a name. -/
theorem isNameChars_of_isFieldChars {chars : List Char} (h : isFieldChars chars = true) :
    isNameChars chars = true := by
  cases chars with
  | nil => exact absurd h (by decide)
  | cons first rest =>
    simp only [isFieldChars, Bool.and_eq_true, List.all_eq_true] at h
    simp only [isNameChars, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    exact ⟨h.1, fun c hmem => .inl (h.2 c hmem)⟩

theorem isStoredKey_markField {field : String} (h : isFieldName field = true) :
    isStoredKey (markField field) = true := by
  unfold isStoredKey
  rw [toList_markField]
  simp only [span_of_not_dot_mem (not_dot_mem_of_isFieldChars h)]
  exact h

theorem isStoredKey_markRecordField {record field : String}
    (hrecord : isFieldName record = true) (hfield : isFieldName field = true) :
    isStoredKey (markRecordField record field) = true := by
  unfold isStoredKey
  rw [toList_markRecordField]
  simp only [span_append_dot (not_dot_mem_of_isFieldChars hrecord)]
  simp only [Bool.and_eq_true]
  exact ⟨hrecord, hfield⟩


/-- A record's name, `.` and a field's name make a name. -/
theorem isNameChars_append_dot {record field : List Char}
    (hrecord : isFieldChars record = true) (hfield : isFieldChars field = true) :
    isNameChars (record ++ '.' :: field) = true := by
  cases record with
  | nil => exact absurd hrecord (by decide)
  | cons first rest =>
    cases field with
    | nil => exact absurd hfield (by decide)
    | cons fieldFirst fieldRest =>
      simp only [isFieldChars, Bool.and_eq_true, List.all_eq_true] at hrecord hfield
      simp only [List.cons_append, isNameChars, Bool.and_eq_true, List.all_eq_true,
        Bool.or_eq_true, List.mem_append, List.mem_cons]
      refine ⟨hrecord.1, fun c hmem => ?_⟩
      rcases hmem with hrest | hdot | hfirst | hfieldRest
      · exact .inl (hrecord.2 c hrest)
      · exact .inr (by simp [hdot])
      · subst hfirst
        exact .inl (by simp [isFieldChar, hfield.1])
      · exact .inl (hfield.2 c hfieldRest)

/-- The key of a field is a key by the grammar. -/
theorem isAccessKey_markField {field : String} (h : isFieldName field = true) :
    isAccessKey (markField field) = true := by
  unfold isAccessKey
  rw [toList_markField]
  exact isNameChars_of_isFieldChars h

/-- The key of a field of a named record is a key by the grammar. -/
theorem isAccessKey_markRecordField {record field : String}
    (hrecord : isFieldName record = true) (hfield : isFieldName field = true) :
    isAccessKey (markRecordField record field) = true := by
  unfold isAccessKey
  rw [toList_markRecordField]
  exact isNameChars_append_dot hrecord hfield

/-- The key of a derived value is a key by the grammar, when its name is a name. -/
theorem isAccessKey_markDerived {name : String} (h : isNameChars name.toList = true) :
    isAccessKey (markDerived name) = true := by
  unfold isAccessKey
  rw [toList_markDerived]
  exact h

/--
**A policy may name every field of the entity.** The key the core writes
for a field name is one a policy may name.
-/
theorem isPolicyKey_markField {field : String} (h : isFieldName field = true) :
    isPolicyKey (markField field) = true := by
  simp only [isPolicyKey, isAccessKey_markField h, sourceOf_markField, isStoredKey_markField h,
    Bool.and_self]

/-- **A policy may name every field of a named record.** -/
theorem isPolicyKey_markRecordField {record field : String}
    (hrecord : isFieldName record = true) (hfield : isFieldName field = true) :
    isPolicyKey (markRecordField record field) = true := by
  simp only [isPolicyKey, isAccessKey_markRecordField hrecord hfield, sourceOf_markRecordField,
    isStoredKey_markRecordField hrecord hfield, Bool.and_self]

/-- **A policy may name every derived value** whose name is a name. -/
theorem isPolicyKey_markDerived {name : String} (h : isNameChars name.toList = true) :
    isPolicyKey (markDerived name) = true := by
  simp only [isPolicyKey, isAccessKey_markDerived h, sourceOf_markDerived, Bool.and_self]

/-! ## The facts the core writes

What the core makes of the fields and the values it is passed: a list of
pairs under marked keys, which is put as a query with patrun's `queryOf`.
-/

/-- The facts of the entity that is checked, as the core writes them: each
field under its marked key. -/
def entityFacts (fields : List (String × Value)) : List (Key × Value) :=
  fields.map fun field => (markField field.1, field.2)

/-- The facts of a named record, as the core writes them: each field under
the record's name and its own. -/
def recordFacts (record : String) (fields : List (String × Value)) : List (Key × Value) :=
  fields.map fun field => (markRecordField record field.1, field.2)

/-- The derived values, as the core writes them: each under its marked name. -/
def derivedFacts (values : List (String × Value)) : List (Key × Value) :=
  values.map fun value => (markDerived value.1, value.2)

/-- Marking the names of a list of pairs keeps the value of each name, when
no two names are marked alike. -/
theorem lookup_map_mark {mark : String → Key}
    (hinj : ∀ name other, mark name = mark other → name = other)
    (pairs : List (String × Value)) (name : String) :
    (pairs.map fun pair => (mark pair.1, pair.2)).lookup (mark name) = pairs.lookup name := by
  induction pairs with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨key, value⟩ := head
    simp only [List.map_cons, List.lookup_cons]
    by_cases hname : name = key
    · subst hname
      simp only [beq_self_eq_true]
    · have hmark : (mark name == mark key) = false :=
        beq_eq_false_iff_ne.mpr fun h => hname (hinj _ _ h)
      have hkey : (name == key) = false := beq_eq_false_iff_ne.mpr hname
      simp only [hmark, hkey, ih]

/-- Two fields of one named record never share a key. -/
theorem markRecordField_inj_field {record field other : String}
    (h : markRecordField record field = markRecordField record other) : field = other := by
  have hlist := congrArg String.toList h
  rw [toList_markRecordField, toList_markRecordField] at hlist
  have hrest := List.append_cancel_left (List.cons.inj hlist).2
  exact String.toList_inj.mp (List.cons.inj hrest).2

/-- **A field keeps its value.** The facts of the entity give the key of a
field the value the entity has for that field. -/
theorem queryOf_entityFacts (fields : List (String × Value)) (field : String) :
    queryOf (entityFacts fields) (markField field) = queryOf fields field :=
  lookup_map_mark (fun _ _ => markField_inj) fields field

/-- **A field of a named record keeps its value.** -/
theorem queryOf_recordFacts (record : String) (fields : List (String × Value)) (field : String) :
    queryOf (recordFacts record fields) (markRecordField record field) = queryOf fields field :=
  lookup_map_mark (fun _ _ => markRecordField_inj_field) fields field

/-- **A derived value keeps its value.** -/
theorem queryOf_derivedFacts (values : List (String × Value)) (name : String) :
    queryOf (derivedFacts values) (markDerived name) = queryOf values name :=
  lookup_map_mark (fun _ _ => markDerived_inj) values name

/-- Every fact of the entity is under a key that is read as a stored fact. -/
theorem sourceOf_of_mem_entityFacts {fields : List (String × Value)} {pair : Key × Value}
    (hmem : pair ∈ entityFacts fields) : sourceOf pair.1 = .stored := by
  obtain ⟨field, _, rfl⟩ := List.mem_map.mp hmem
  exact sourceOf_markField field.1

/-- Every fact of a named record is under a key that is read as a stored fact. -/
theorem sourceOf_of_mem_recordFacts {record : String} {fields : List (String × Value)}
    {pair : Key × Value} (hmem : pair ∈ recordFacts record fields) :
    sourceOf pair.1 = .stored := by
  obtain ⟨field, _, rfl⟩ := List.mem_map.mp hmem
  exact sourceOf_markRecordField record field.1

/-- Every derived value is under a key that is read as a derived value. -/
theorem sourceOf_of_mem_derivedFacts {values : List (String × Value)} {pair : Key × Value}
    (hmem : pair ∈ derivedFacts values) : sourceOf pair.1 = .derived := by
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp hmem
  exact sourceOf_markDerived value.1

/-! ## What one check is passed

For the actor, the calling code passes the fields of the actor's record.
For the entity that is checked, it passes the entity's own fields, each
other record under a name with its fields, and the values it derived for
this check. The core writes each under its marked key and puts them
together.

What follows says which value each key then has. It holds when the names
are as the grammar says (`WellNamed`): each field of the entity has a field
name, each record is passed under a field name, no two records are passed
under one name, and no record passed with the entity is named `actor`.

Where a name breaks one of these, a fact can be read as another. A field
of the entity named `org.plan` is written under the key of the field `plan`
of the record `org`, and is read before it. A record named `actor` that is
passed with the entity gives a value to every key of the actor that the
actor's own record leaves without one. So the conditions are to be checked
before the facts are gathered, and they can be: `WellNamed` is computed
from what is passed.
-/

/-- The facts about the actor, as the core writes them: the fields of the
actor's record, under the name `actor`. -/
def actorFacts (fields : List (String × Value)) : List (Key × Value) :=
  recordFacts "actor" fields

/-- The facts of the named records an entity is passed with, as the core
writes them: the fields of each record under that record's name. -/
def namedFacts (records : List (String × List (String × Value))) : List (Key × Value) :=
  records.flatMap fun record => recordFacts record.1 record.2

/-- The facts about the entity that is checked, as the core writes them:
its own fields, the fields of each named record it is passed with, and the
values derived for this check. -/
def checkedFacts (fields : List (String × Value))
    (records : List (String × List (String × Value))) (derived : List (String × Value)) :
    List (Key × Value) :=
  entityFacts fields ++ namedFacts records ++ derivedFacts derived

/--
**The names one check is passed are as the grammar says** when each field
of the entity has a field name, each record is passed under a name that is
a field name, no two records are passed under one name, and no record
passed with the entity is named `actor`.
-/
def WellNamed (fields : List (String × Value))
    (records : List (String × List (String × Value))) : Prop :=
  (∀ pair ∈ fields, isFieldName pair.1 = true) ∧
    (∀ entry ∈ records, isFieldName entry.1 = true) ∧
    (records.map (·.1)).Nodup ∧ (∀ entry ∈ records, entry.1 ≠ "actor")

/-- Whether the names one check is passed are as the grammar says can be
computed, before the facts are gathered. -/
instance decidableWellNamed (fields : List (String × Value))
    (records : List (String × List (String × Value))) : Decidable (WellNamed fields records) := by
  unfold WellNamed
  infer_instance

/-- A list of pairs gives no value to a key that none of its pairs is under. -/
theorem queryOf_eq_none_of_ne {pairs : List (Key × Value)} {key : Key}
    (h : ∀ pair ∈ pairs, pair.1 ≠ key) : queryOf pairs key = none :=
  List.lookup_eq_none_iff.mpr fun pair hmem => bne_iff_ne.mpr fun heq => h pair hmem heq.symm

/-- A list of pairs gives no value to a key of another source than its own keys. -/
theorem queryOf_eq_none_of_sourceOf_ne {pairs : List (Key × Value)} {key : Key} {source : Source}
    (hpairs : ∀ pair ∈ pairs, sourceOf pair.1 = source) (hkey : sourceOf key ≠ source) :
    queryOf pairs key = none :=
  queryOf_eq_none_of_ne fun pair hmem heq => hkey (heq ▸ hpairs pair hmem)

/-- The value a key has in a list of pairs that is in two parts: the value
the first part gives it, or else the value the second gives it. -/
theorem queryOf_append (first second : List (Key × Value)) (key : Key) :
    queryOf (first ++ second) key = (queryOf first key).or (queryOf second key) :=
  List.lookup_append

/-- Every fact of a named record is under a key that is read as a stored fact. -/
theorem sourceOf_of_mem_namedFacts {records : List (String × List (String × Value))}
    {pair : Key × Value} (hmem : pair ∈ namedFacts records) : sourceOf pair.1 = .stored := by
  obtain ⟨record, _, hpair⟩ := List.mem_flatMap.mp hmem
  exact sourceOf_of_mem_recordFacts hpair

/-- **A field of the actor keeps its value.** -/
theorem queryOf_actorFacts (fields : List (String × Value)) (field : String) :
    queryOf (actorFacts fields) (markRecordField "actor" field) = queryOf fields field :=
  queryOf_recordFacts "actor" fields field

/-- No fact about the actor is under the key of a field of the entity. -/
theorem queryOf_actorFacts_markField (fields : List (String × Value)) {field : String}
    (hfield : isFieldName field = true) : queryOf (actorFacts fields) (markField field) = none :=
  queryOf_eq_none_of_ne fun pair hmem => by
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hmem
    exact (markField_ne_markRecordField hfield).symm

/-- No fact about the actor is under a key of a record with another name. -/
theorem queryOf_actorFacts_markRecordField (fields : List (String × Value)) {record : String}
    (field : String) (hrecord : isFieldName record = true) (hother : record ≠ "actor") :
    queryOf (actorFacts fields) (markRecordField record field) = none :=
  queryOf_eq_none_of_ne fun pair hmem => by
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hmem
    intro h
    exact hother (markRecordField_inj (by decide) hrecord h).1.symm

/-- No field of the entity is under a key of a named record, when each of
its fields has a field name. -/
theorem queryOf_entityFacts_markRecordField {fields : List (String × Value)}
    (record field : String) (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true) :
    queryOf (entityFacts fields) (markRecordField record field) = none :=
  queryOf_eq_none_of_ne fun pair hmem => by
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hmem
    exact markField_ne_markRecordField (hfields entry hentry)

/-- No fact of a named record is under the key of a field of the entity. -/
theorem queryOf_namedFacts_markField (records : List (String × List (String × Value)))
    {field : String} (hfield : isFieldName field = true) :
    queryOf (namedFacts records) (markField field) = none :=
  queryOf_eq_none_of_ne fun pair hmem => by
    obtain ⟨record, _, hpair⟩ := List.mem_flatMap.mp hmem
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hpair
    exact (markField_ne_markRecordField hfield).symm

/-- **A record that is not passed has no facts.** No field of it has a
value, when each record that is passed has a field name for its name. -/
theorem queryOf_namedFacts_of_not_passed {records : List (String × List (String × Value))}
    {record : String} (field : String)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hrecord : isFieldName record = true) (hnot : ∀ entry ∈ records, entry.1 ≠ record) :
    queryOf (namedFacts records) (markRecordField record field) = none :=
  queryOf_eq_none_of_ne fun pair hmem => by
    obtain ⟨entry, hentry, hpair⟩ := List.mem_flatMap.mp hmem
    obtain ⟨other, _, rfl⟩ := List.mem_map.mp hpair
    intro h
    exact hnot entry hentry (markRecordField_inj (hnames entry hentry) hrecord h).1

/-- **A field of a named record keeps its value**, when each record has a
field name for its name and no two records have the same name. -/
theorem queryOf_namedFacts {records : List (String × List (String × Value))} {record : String}
    {recordFields : List (String × Value)} (field : String)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hdistinct : (records.map (·.1)).Nodup) (hmem : (record, recordFields) ∈ records) :
    queryOf (namedFacts records) (markRecordField record field) = queryOf recordFields field := by
  induction records with
  | nil => cases hmem
  | cons head tail ih =>
    have hheadName : isFieldName head.1 = true := hnames head List.mem_cons_self
    have htailNames : ∀ entry ∈ tail, isFieldName entry.1 = true :=
      fun entry hentry => hnames entry (List.mem_cons_of_mem _ hentry)
    rw [List.map_cons, List.nodup_cons] at hdistinct
    show queryOf (recordFacts head.1 head.2 ++ namedFacts tail) _ = _
    rw [queryOf_append]
    cases List.mem_cons.mp hmem with
    | inl hhead =>
      subst hhead
      have htailNone : queryOf (namedFacts tail) (markRecordField record field) = none :=
        queryOf_namedFacts_of_not_passed field htailNames hheadName fun entry hentry heq =>
          hdistinct.1 (List.mem_map.mpr ⟨entry, hentry, heq⟩)
      rw [queryOf_recordFacts, htailNone, Option.or_none]
    | inr htail =>
      have hne : head.1 ≠ record := fun heq =>
        hdistinct.1 (List.mem_map.mpr ⟨(record, recordFields), htail, heq.symm⟩)
      have hheadNone :
          queryOf (recordFacts head.1 head.2) (markRecordField record field) = none :=
        queryOf_eq_none_of_ne fun pair hpair => by
          obtain ⟨other, _, rfl⟩ := List.mem_map.mp hpair
          intro h
          exact hne (markRecordField_inj hheadName (hnames _ hmem) h).1
      rw [hheadNone, Option.none_or]
      exact ih htailNames hdistinct.2 htail

/-- **A field of the entity keeps its value** among all the facts about the
entity, when its name is a field name. -/
theorem queryOf_checkedFacts_markField (fields : List (String × Value))
    (records : List (String × List (String × Value))) (derived : List (String × Value))
    {field : String} (hfield : isFieldName field = true) :
    queryOf (checkedFacts fields records derived) (markField field) = queryOf fields field := by
  have hderived : queryOf (derivedFacts derived) (markField field) = none :=
    queryOf_eq_none_of_sourceOf_ne (fun _ hmem => sourceOf_of_mem_derivedFacts hmem)
      (by rw [sourceOf_markField]; decide)
  unfold checkedFacts
  rw [queryOf_append, queryOf_append, queryOf_entityFacts,
    queryOf_namedFacts_markField records hfield, hderived, Option.or_none, Option.or_none]

/-- **A derived value keeps its value** among all the facts about the
entity, whatever the names are. -/
theorem queryOf_checkedFacts_markDerived (fields : List (String × Value))
    (records : List (String × List (String × Value))) (derived : List (String × Value))
    (name : String) :
    queryOf (checkedFacts fields records derived) (markDerived name) = queryOf derived name := by
  have hentity : queryOf (entityFacts fields) (markDerived name) = none :=
    queryOf_eq_none_of_sourceOf_ne (fun _ hmem => sourceOf_of_mem_entityFacts hmem)
      (by rw [sourceOf_markDerived]; decide)
  have hnamed : queryOf (namedFacts records) (markDerived name) = none :=
    queryOf_eq_none_of_sourceOf_ne (fun _ hmem => sourceOf_of_mem_namedFacts hmem)
      (by rw [sourceOf_markDerived]; decide)
  unfold checkedFacts
  rw [queryOf_append, queryOf_append, hentity, hnamed, Option.none_or, Option.none_or,
    queryOf_derivedFacts]

/-- **A field of a named record keeps its value** among all the facts about
the entity, when the names are as the grammar says and no two records have
the same name. -/
theorem queryOf_checkedFacts_markRecordField {fields : List (String × Value)}
    {records : List (String × List (String × Value))} {derived : List (String × Value)}
    {record : String} {recordFields : List (String × Value)} (field : String)
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hdistinct : (records.map (·.1)).Nodup) (hmem : (record, recordFields) ∈ records) :
    queryOf (checkedFacts fields records derived) (markRecordField record field) =
      queryOf recordFields field := by
  have hderived : queryOf (derivedFacts derived) (markRecordField record field) = none :=
    queryOf_eq_none_of_sourceOf_ne (fun _ hpair => sourceOf_of_mem_derivedFacts hpair)
      (by rw [sourceOf_markRecordField]; decide)
  unfold checkedFacts
  rw [queryOf_append, queryOf_append, queryOf_entityFacts_markRecordField record field hfields,
    queryOf_namedFacts field hnames hdistinct hmem, hderived, Option.none_or, Option.or_none]

/-- **A record that is not passed has no value for any field** among all
the facts about the entity, when the names are as the grammar says. -/
theorem queryOf_checkedFacts_of_not_passed {fields : List (String × Value)}
    {records : List (String × List (String × Value))} {derived : List (String × Value)}
    {record : String} (field : String)
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hrecord : isFieldName record = true) (hnot : ∀ entry ∈ records, entry.1 ≠ record) :
    queryOf (checkedFacts fields records derived) (markRecordField record field) = none := by
  have hderived : queryOf (derivedFacts derived) (markRecordField record field) = none :=
    queryOf_eq_none_of_sourceOf_ne (fun _ hpair => sourceOf_of_mem_derivedFacts hpair)
      (by rw [sourceOf_markRecordField]; decide)
  unfold checkedFacts
  rw [queryOf_append, queryOf_append, queryOf_entityFacts_markRecordField record field hfields,
    queryOf_namedFacts_of_not_passed field hnames hrecord hnot, hderived, Option.none_or,
    Option.or_none]

namespace Policy

/-- Every key that a policy names, in its grants and in its exclusions. -/
def keys (policy : Policy) : List Key :=
  policy.patterns.flatMap Pattern.keys

/--
**A policy is well formed** when every key it names is one a policy may
name. It can be checked for any policy.
-/
def WellFormed (policy : Policy) : Prop :=
  ∀ key ∈ policy.keys, isPolicyKey key = true

/-- Whether a policy is well formed can be computed. -/
instance decidableWellFormed (policy : Policy) : Decidable policy.WellFormed :=
  inferInstanceAs (Decidable (∀ key ∈ policy.keys, isPolicyKey key = true))

end Policy

end SenecaAccess
