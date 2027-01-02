import SenecaAccess.Policy
import SenecaAccess.Found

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
* `$`: a value of Seneca's own, which the core fills for the request, such
  as `$sign_in`. No calling code passes one.

After its mark a key is a lower-case letter and then lower-case letters,
digits, `_` and `.`, where `.` separates a namespace. As a regular
expression a key is `/^[$@%]?[a-z][a-z_0-9.]*$/`. A field name of a Seneca
entity is `/^[a-z][a-z_0-9]*$/`, with no `.`, so a field can never be taken
for a field of a named record.

These marks are for access patterns only. The patterns that route Seneca
messages are as they were.

Neither patrun nor this specification derives a value. The calling code
supplies each derived value, and a pattern tests it as it tests any other.

The calling code passes names, and the core writes the keys. Every name
the calling code passes is checked, on seven conditions (`WellNamed`): the
names of the fields of the actor's record, of the entity's fields, of the
records passed with the entity and of their fields, and of the derived
values. Where one is broken, the check gives no answer: it fails with an
error that names the name (`checkNames`). The names of the system values
are not checked, as the core fills them and no caller passes them. A
system value under a name that is not as the grammar says is written under
a key that no well formed policy names, and is as one left out.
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
  /-- `$`: a value of Seneca's own, which the core fills. -/
  | system
  deriving DecidableEq, Repr

/-- The first byte of a key, or `0` for the empty key. -/
def markByte (key : Key) : UInt8 :=
  key.toUTF8[0]?.getD 0

/--
**The source of a key** is given by its mark, its leading character: `@` for
stored facts, `%` for derived values, and `$` for system values. A key that
begins with anything else is a message key, and so is the empty key.
-/
def sourceOf (key : Key) : Source :=
  match key.toList with
  | '@' :: _ => .stored
  | '%' :: _ => .derived
  | '$' :: _ => .system
  | _ => .message

/-! ## The grammar -/

/-- A lower-case letter, `a` to `z`. -/
def isLetter (c : Char) : Bool :=
  decide ('a' ≤ c) && decide (c ≤ 'z')

/-- A character of a field name: a lower-case letter, a digit or `_`. -/
def isFieldChar (c : Char) : Bool :=
  isLetter c || (decide ('0' ≤ c) && decide (c ≤ '9')) || c == '_'

/-- The characters of a field name after any optional leading `_`: a letter, then field characters. -/
def isFieldBody : List Char → Bool
  | [] => false
  | first :: rest => isLetter first && rest.all isFieldChar

/-- The characters of a name after any optional leading `_`: a letter, then field characters and `.`. -/
def isNameBody : List Char → Bool
  | [] => false
  | first :: rest => isLetter first && rest.all fun c => isFieldChar c || c == '.'

/-- The characters of a field name: an optional leading `_`, a letter, then field characters. -/
def isFieldChars : List Char → Bool
  | [] => false
  | first :: rest =>
    (isLetter first && rest.all isFieldChar) || (first == '_' && isFieldBody rest)

/-- The characters of a name: an optional leading `_`, a letter, then field characters and `.`. -/
def isNameChars : List Char → Bool
  | [] => false
  | first :: rest =>
    (isLetter first && rest.all fun c => isFieldChar c || c == '.') ||
      (first == '_' && isNameBody rest)

/--
**A field name** of a Seneca entity: `/^_?[a-z][a-z_0-9]*$/`. It allows a
single optional leading `_` (for reserved plugin helper/special fields such as
`_sa_*`), has no capital letter and no `.`.
-/
def isFieldName (name : String) : Bool :=
  isFieldChars name.toList

/-- Whether a character list ends with `_id` with at least one preceding character. -/
def hasIdSuffixChars : List Char → Bool
  | ['_', 'i', 'd'] => false
  | _ :: ['_', 'i', 'd'] => true
  | _ :: rest => hasIdSuffixChars rest
  | [] => false

/--
**An entity-reference field name**: a valid field name ending with the `_id`
suffix (e.g. `org_id`, `project_id`, `user_id`), required for all carried
ownership fields and entity-reference fields.
-/
def isEntityRefFieldName (name : String) : Bool :=
  isFieldName name && hasIdSuffixChars name.toList

/-- Every entity-reference field name is a valid field name. -/
theorem isFieldName_of_isEntityRefFieldName {name : String}
    (h : isEntityRefFieldName name = true) : isFieldName name = true :=
  (Bool.and_eq_true_iff.mp h).1

/--
**A name**, as a key is after its mark: `/^_?[a-z][a-z_0-9.]*$/`. A derived
value is passed under a name.
-/
def isName (name : String) : Bool :=
  isNameChars name.toList

/--
**A key of an access pattern**: `/^[$@%]?_?[a-z][a-z_0-9.]*$/`. A mark or
none, then a name.
-/
def isAccessKey (key : Key) : Bool :=
  match key.toList with
  | '@' :: name | '%' :: name | '$' :: name | name => isNameChars name

/--
**The structured form of a key of an access pattern.** Every key parses into
one of five forms (`parseKey`) and renders back to itself (`renderKey_parseKey`).
-/
inductive ParsedKey where
  /-- A key of the Seneca message (no leading mark). -/
  | message (name : String)
  /-- `@field`: a field of the entity that is checked. -/
  | field (field : String)
  /-- `@record.field`: a field of a named record (or `@record.` when `field = ""`). -/
  | recordField (record field : String)
  /-- `%name`: a value derived by the calling code. -/
  | derived (name : String)
  /-- `$name`: a system value filled by the core. -/
  | system (name : String)
  deriving DecidableEq, Repr

/-- The source that a parsed key reads from. -/
def ParsedKey.source : ParsedKey → Source
  | .message _ => .message
  | .field _ | .recordField _ _ => .stored
  | .derived _ => .derived
  | .system _ => .system

/-- Parse any key into its structured `ParsedKey` form. -/
def parseKey (key : Key) : ParsedKey :=
  match key.toList with
  | '@' :: rest =>
    match rest.span (· != '.') with
    | (field, []) => .field (String.ofList field)
    | (record, _ :: field) => .recordField (String.ofList record) (String.ofList field)
  | '%' :: rest => .derived (String.ofList rest)
  | '$' :: rest => .system (String.ofList rest)
  | _ => .message key

/-- Parsing a key preserves its source. -/
theorem source_parseKey (key : Key) : (parseKey key).source = sourceOf key := by
  unfold parseKey sourceOf
  split
  · split <;> rfl
  · rfl
  · rfl
  · rfl

/--
A stored key in one of its two forms: `@field`, for a field of the entity
that is checked, or `@record.field`, for a field of a named record. The
record's name and the field's are each a field name.
-/
def isStoredKey (key : Key) : Bool :=
  match parseKey key with
  | .field field => isFieldName field
  | .recordField record field => isFieldName record && isFieldName field
  | _ => false

/--
**A key that a policy may name.** It is a key by the grammar. And if it is
an `@` key it is in one of the two forms of a stored key.
-/
def isPolicyKey (key : Key) : Bool :=
  isAccessKey key &&
    match sourceOf key with
    | .stored => isStoredKey key
    | _ => true

/-! ## The marks the core writes

The calling code passes the fields of the entity under their own names,
each other record under a name with its fields, and each derived value
under its name. The core adds the mark. So the calling code never writes a
mark, and what it passes for one source cannot land under a key of another.

The core fills the system values itself, each under `$` and its name. No
name the calling code passes gives a `$` key.
-/

/-- The key of a field of the entity that is checked: `@` and the field's name. -/
def markField (field : String) : Key := "@" ++ field

/-- The key of a field of a named record: `@`, the record's name, `.` and the
field's name. -/
def markRecordField (record field : String) : Key := "@" ++ record ++ "." ++ field

/-- The key of a derived value: `%` and its name. -/
def markDerived (name : String) : Key := "%" ++ name

/-- The key of a system value: `$` and its name. -/
def markSystem (name : String) : Key := "$" ++ name

/-- Render a `ParsedKey` back into a `Key`. -/
def renderKey : ParsedKey → Key
  | .message name => name
  | .field field => markField field
  | .recordField record field => markRecordField record field
  | .derived name => markDerived name
  | .system name => markSystem name

/--
**The key that says a record was passed**: `@`, the record's name and `.`,
with no field after it. The core writes it for each record that is passed
with the entity, and for one with no fields too. It is not a key that a
policy may name (`isPolicyKey_markRecord`), so no well formed policy tests
it.
-/
def markRecord (record : String) : Key := markRecordField record ""

/-- A string that begins with a mark has the mark's first byte. -/
theorem markByte_append_of_pos {mark rest : String} (hpos : 0 < mark.toUTF8.size) :
    markByte (mark ++ rest) = markByte mark := by
  unfold markByte
  have hsize : 0 < (mark ++ rest).toUTF8.size := by
    simp only [String.toUTF8, String.toByteArray_append, ByteArray.size_append]
    simp only [String.toUTF8] at hpos
    omega
  rw [getElem?_pos _ 0 hsize, getElem?_pos _ 0 hpos]
  simp only [String.toUTF8, String.toByteArray_append, Option.getD_some]
  exact ByteArray.getElem_append_left hpos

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

/-- The characters of a system value's key. -/
theorem toList_markSystem (name : String) : (markSystem name).toList = '$' :: name.toList := by
  simp [markSystem, String.toList_append]

/-- The characters of the key that says a record was passed. -/
theorem toList_markRecord (record : String) :
    (markRecord record).toList = '@' :: (record.toList ++ ['.']) := by
  rw [markRecord, toList_markRecordField, String.toList_empty]

/--
**A field is read as a stored fact**, whatever its name is. No name the
calling code passes for a field gives a key of another source.
-/
theorem sourceOf_markField (field : String) : sourceOf (markField field) = .stored := by
  simp [sourceOf, toList_markField]

/-- **A field of a named record is read as a stored fact**, whatever the names are. -/
theorem sourceOf_markRecordField (record field : String) :
    sourceOf (markRecordField record field) = .stored := by
  simp [sourceOf, toList_markRecordField]

/-- **A derived value is read as a derived value**, whatever its name is. -/
theorem sourceOf_markDerived (name : String) : sourceOf (markDerived name) = .derived := by
  simp [sourceOf, toList_markDerived]

/-- **A system value is read as a system value**, whatever its name is. -/
theorem sourceOf_markSystem (name : String) : sourceOf (markSystem name) = .system := by
  simp [sourceOf, toList_markSystem]

/-- The key that says a record was passed is read as a stored fact. -/
theorem sourceOf_markRecord (record : String) : sourceOf (markRecord record) = .stored :=
  sourceOf_markRecordField record ""

/-- Two system values never share a key. -/
theorem markSystem_inj {name other : String} (h : markSystem name = markSystem other) :
    name = other := by
  have hlist := congrArg String.toList h
  rw [toList_markSystem, toList_markSystem] at hlist
  exact String.toList_inj.mp (List.cons.inj hlist).2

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

private theorem isFieldBody_all_isFieldChar {chars : List Char} (h : isFieldBody chars = true) :
    ∀ c ∈ chars, isFieldChar c = true := by
  cases chars with
  | nil => exact absurd h (by decide)
  | cons first rest =>
    simp only [isFieldBody, Bool.and_eq_true, List.all_eq_true] at h
    intro c hmem
    cases List.mem_cons.mp hmem with
    | inl hfirst =>
      subst hfirst
      simp [isFieldChar, h.1]
    | inr hrest => exact h.2 c hrest

private theorem isFieldChars_all_isFieldChar {chars : List Char} (h : isFieldChars chars = true) :
    ∀ c ∈ chars, isFieldChar c = true := by
  cases chars with
  | nil => exact absurd h (by decide)
  | cons first rest =>
    simp only [isFieldChars, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    intro c hmem
    rcases h with ⟨hfirst, hrest⟩ | ⟨rfl, hbody⟩
    · cases List.mem_cons.mp hmem with
      | inl hc =>
        subst hc
        simp [isFieldChar, hfirst]
      | inr htail => exact hrest c htail
    · cases List.mem_cons.mp hmem with
      | inl hc =>
        subst hc
        decide
      | inr htail => exact isFieldBody_all_isFieldChar hbody c htail

/-- A field name has no `.` in it. -/
theorem not_dot_mem_of_isFieldChars {chars : List Char} (h : isFieldChars chars = true) :
    '.' ∉ chars :=
  fun hmem => isFieldChar_ne_dot (isFieldChars_all_isFieldChar h '.' hmem) rfl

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

/-- A stored fact and a system value never share a key. -/
theorem markField_ne_markSystem (field name : String) : markField field ≠ markSystem name := by
  intro h
  have hsource := congrArg sourceOf h
  rw [sourceOf_markField, sourceOf_markSystem] at hsource
  cases hsource

/-- A field of a named record and a system value never share a key. -/
theorem markRecordField_ne_markSystem (record field name : String) :
    markRecordField record field ≠ markSystem name := by
  intro h
  have hsource := congrArg sourceOf h
  rw [sourceOf_markRecordField, sourceOf_markSystem] at hsource
  cases hsource

/-- A derived value and a system value never share a key. -/
theorem markDerived_ne_markSystem (derived name : String) :
    markDerived derived ≠ markSystem name := by
  intro h
  have hsource := congrArg sourceOf h
  rw [sourceOf_markDerived, sourceOf_markSystem] at hsource
  cases hsource

/-! ## The marks and the grammar

The key the core writes for a field name, or for a derived value or a
system value whose name is a name, is a key that a policy may name. So a
well formed policy can test every fact that is passed under a name as the
grammar says, and every value the core fills. The key that says a record
was passed is not a key that a policy may name, so no well formed policy
tests it.
-/

private theorem span_loop_eq {α : Type} (p : α → Bool) :
    ∀ (l acc : List α), List.span.loop p l acc = (acc.reverse ++ l.takeWhile p, l.dropWhile p)
  | [], _ => by simp [List.span.loop]
  | a :: l, acc => by
    unfold List.span.loop
    cases hp : p a <;> simp [hp, span_loop_eq]

/-- A list that is cut at its first `.` is what stands before that `.`,
which has no `.`, and then what the cut leaves. What the cut leaves is
empty or begins with the `.`. -/
theorem span_dot_spec {chars first rest : List Char}
    (h : chars.span (· != '.') = (first, rest)) :
    chars = first ++ rest ∧ '.' ∉ first ∧ ∀ stop tail, rest = stop :: tail → stop = '.' := by
  have hspan : chars.span (· != '.') = (chars.takeWhile (· != '.'), chars.dropWhile (· != '.')) := by
    simpa [List.span] using span_loop_eq (· != '.') chars []
  rw [hspan] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  refine ⟨(List.takeWhile_append_dropWhile ..).symm, ?_, ?_⟩
  · intro hmem
    have hpass := List.all_eq_true.mp (List.all_takeWhile (p := (· != '.')) (l := chars)) '.' hmem
    exact absurd hpass (by decide)
  · intro stop tail hrest
    have hnot := List.head_dropWhile_not (· != '.') (l := chars) (by simp [hrest])
    simpa [hrest] using hnot

/-- What stands before the first `.` of a list of characters has no `.`. -/
theorem not_dot_mem_of_span {chars first rest : List Char}
    (h : chars.span (· != '.') = (first, rest)) : '.' ∉ first :=
  (span_dot_spec h).2.1

/-- Every character of a list with no `.` passes the test for not being one. -/
theorem all_ne_dot {chars : List Char} (h : '.' ∉ chars) :
    ∀ c ∈ chars, (c != '.') = true := fun _ hmem =>
  bne_iff_ne.mpr fun hdot => h (hdot ▸ hmem)

/-- Cutting a list with no `.` at its first `.` leaves it whole. -/
theorem span_of_not_dot_mem {chars : List Char} (h : '.' ∉ chars) :
    chars.span (· != '.') = (chars, []) := by
  have hall := all_ne_dot h
  have h1 : chars.takeWhile (· != '.') = chars := by
    simpa using List.takeWhile_append_of_pos (l₁ := chars) (l₂ := []) hall
  have h2 : chars.dropWhile (· != '.') = [] := by
    simpa using List.dropWhile_append_of_pos (l₁ := chars) (l₂ := []) hall
  simpa [List.span, h1, h2] using span_loop_eq (· != '.') chars []

/-- Cutting at the first `.` gives what comes before it and what follows. -/
theorem span_append_dot {first rest : List Char} (h : '.' ∉ first) :
    (first ++ '.' :: rest).span (· != '.') = (first, '.' :: rest) := by
  have hall := all_ne_dot h
  simpa [List.span, List.takeWhile_append_of_pos hall, List.dropWhile_append_of_pos hall] using
    span_loop_eq (· != '.') (first ++ '.' :: rest) []

/-- Rendering a parsed key always recovers the original key. -/
theorem renderKey_parseKey (key : Key) : renderKey (parseKey key) = key := by
  unfold parseKey
  split
  · rename_i rest hlist
    split
    · rename_i field hspan
      obtain ⟨hsplit, _, _⟩ := span_dot_spec hspan
      apply String.toList_inj.mp
      simp [renderKey, toList_markField, hlist, hsplit]
    · rename_i record stop field hspan
      obtain ⟨hsplit, _, hstop⟩ := span_dot_spec hspan
      have hdot : stop = '.' := hstop stop field rfl
      subst hdot
      apply String.toList_inj.mp
      simp [renderKey, toList_markRecordField, hlist, hsplit]
  · rename_i rest hlist
    apply String.toList_inj.mp; simp [renderKey, toList_markDerived, hlist]
  · rename_i rest hlist
    apply String.toList_inj.mp; simp [renderKey, toList_markSystem, hlist]
  · rfl

/-- Parsing the key of an entity field recovers `.field`. -/
theorem parseKey_markField {field : String} (h : isFieldName field = true) :
    parseKey (markField field) = .field field := by
  simp [parseKey, toList_markField, span_of_not_dot_mem (not_dot_mem_of_isFieldChars h)]

/-- Parsing the key of a named record's field recovers `.recordField`. -/
theorem parseKey_markRecordField {record : String} (field : String)
    (h : isFieldName record = true) :
    parseKey (markRecordField record field) = .recordField record field := by
  simp [parseKey, toList_markRecordField, span_append_dot (not_dot_mem_of_isFieldChars h)]

/-- Parsing a derived key recovers `.derived`. -/
theorem parseKey_markDerived (name : String) : parseKey (markDerived name) = .derived name := by
  simp [parseKey, toList_markDerived]

/-- Parsing a system key recovers `.system`. -/
theorem parseKey_markSystem (name : String) : parseKey (markSystem name) = .system name := by
  simp [parseKey, toList_markSystem]

private theorem isNameBody_of_isFieldBody {chars : List Char} (h : isFieldBody chars = true) :
    isNameBody chars = true := by
  cases chars with
  | nil => exact absurd h (by decide)
  | cons first rest =>
    simp only [isFieldBody, Bool.and_eq_true, List.all_eq_true] at h
    simp only [isNameBody, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    exact ⟨h.1, fun c hmem => .inl (h.2 c hmem)⟩

/-- A field name is a name. -/
theorem isNameChars_of_isFieldChars {chars : List Char} (h : isFieldChars chars = true) :
    isNameChars chars = true := by
  cases chars with
  | nil => exact absurd h (by decide)
  | cons first rest =>
    simp only [isFieldChars, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    simp only [isNameChars, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    rcases h with ⟨hfirst, hrest⟩ | ⟨rfl, hbody⟩
    · exact .inl ⟨hfirst, fun c hc => .inl (hrest c hc)⟩
    · exact .inr ⟨rfl, isNameBody_of_isFieldBody hbody⟩

theorem isStoredKey_markField {field : String} (h : isFieldName field = true) :
    isStoredKey (markField field) = true := by
  simp [isStoredKey, parseKey_markField h, h]

theorem isStoredKey_markRecordField {record field : String}
    (hrecord : isFieldName record = true) (hfield : isFieldName field = true) :
    isStoredKey (markRecordField record field) = true := by
  simp [isStoredKey, parseKey_markRecordField field hrecord, hrecord, hfield]

private theorem isNameBody_append_dot {record field : List Char}
    (hrecord : isFieldBody record = true)
    (hfield : ∀ c ∈ field, isFieldChar c = true) :
    isNameBody (record ++ '.' :: field) = true := by
  cases record with
  | nil => exact absurd hrecord (by decide)
  | cons first rest =>
    simp only [isFieldBody, Bool.and_eq_true, List.all_eq_true] at hrecord
    simp only [List.cons_append, isNameBody, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, List.mem_append, List.mem_cons]
    refine ⟨hrecord.1, fun c hmem => ?_⟩
    rcases hmem with hrest | hdot | hfieldMem
    · exact .inl (hrecord.2 c hrest)
    · exact .inr (by simp [hdot])
    · exact .inl (hfield c hfieldMem)

/-- A record's name, `.` and a field's name make a name. -/
theorem isNameChars_append_dot {record field : List Char}
    (hrecord : isFieldChars record = true) (hfield : isFieldChars field = true) :
    isNameChars (record ++ '.' :: field) = true := by
  have hfieldAll := isFieldChars_all_isFieldChar hfield
  cases record with
  | nil => exact absurd hrecord (by decide)
  | cons first rest =>
    simp only [isFieldChars, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hrecord
    simp only [List.cons_append, isNameChars, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq, List.mem_append, List.mem_cons]
    rcases hrecord with ⟨hfirst, hrest⟩ | ⟨rfl, hbody⟩
    · refine .inl ⟨hfirst, fun c hmem => ?_⟩
      rcases hmem with htail | hdot | hfieldMem
      · exact .inl (hrest c htail)
      · exact .inr hdot
      · exact .inl (hfieldAll c hfieldMem)
    · exact .inr ⟨rfl, isNameBody_append_dot hbody hfieldAll⟩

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

/-- The key of a system value is a key by the grammar, when its name is a name. -/
theorem isAccessKey_markSystem {name : String} (h : isNameChars name.toList = true) :
    isAccessKey (markSystem name) = true := by
  unfold isAccessKey
  rw [toList_markSystem]
  exact h

/-- **A policy may name every system value** whose name is a name. -/
theorem isPolicyKey_markSystem {name : String} (h : isNameChars name.toList = true) :
    isPolicyKey (markSystem name) = true := by
  simp only [isPolicyKey, isAccessKey_markSystem h, sourceOf_markSystem, Bool.and_self]

/--
**The key that says a record was passed is not a key that a policy may
name.** After its `.` there is no field name. So a well formed policy
cannot test whether a record was passed, and nothing it names can be taken
for that key.
-/
theorem isPolicyKey_markRecord {record : String} (h : isFieldName record = true) :
    isPolicyKey (markRecord record) = false := by
  have hstored : isStoredKey (markRecord record) = false := by
    simp [isStoredKey, markRecord, parseKey_markRecordField "" h, isFieldName, isFieldChars]
  simp only [isPolicyKey, sourceOf_markRecord, hstored, Bool.and_false]

/-! ## The record and field of a stored key

A stored key with a `.` reads a field of a named record, and the name of
that record is what stands before the `.`. A stored key with no `.` reads
a field of the entity that is checked.
-/

/--
**The record that a key reads a field of.** For an `@` key with a `.`, it
is what stands between the `@` and the first `.`. Any other key has none.
-/
def recordOf (key : Key) : Option String :=
  match parseKey key with
  | .recordField record _ => some record
  | _ => none

/--
**The field of the entity that a key reads.** For an `@` key with no `.`,
it is what stands after the `@`. Any other key reads none.
-/
def ownField (key : Key) : Option String :=
  match parseKey key with
  | .field field => some field
  | _ => none

/-- The key of a field of the entity reads no named record. -/
theorem recordOf_markField {field : String} (h : isFieldName field = true) :
    recordOf (markField field) = none := by
  simp [recordOf, parseKey_markField h]

/-- The key of a field of a named record reads that record, whatever the
field is named. -/
theorem recordOf_markRecordField {record : String} (field : String)
    (h : isFieldName record = true) :
    recordOf (markRecordField record field) = some record := by
  simp [recordOf, parseKey_markRecordField field h]

/-- The key that says a record was passed reads that record. -/
theorem recordOf_markRecord {record : String} (h : isFieldName record = true) :
    recordOf (markRecord record) = some record :=
  recordOf_markRecordField "" h

/-- A key that is not marked `@` reads no named record. -/
theorem recordOf_of_sourceOf_ne {key : Key} (h : sourceOf key ≠ .stored) :
    recordOf key = none := by
  rw [← source_parseKey] at h
  unfold recordOf
  cases hp : parseKey key with
  | recordField _ _ => simp [hp, ParsedKey.source] at h
  | _ => rfl

/-- The key of a field of the entity reads that field. -/
theorem ownField_markField {field : String} (h : isFieldName field = true) :
    ownField (markField field) = some field := by
  simp [ownField, parseKey_markField h]

/-- A key that reads a field of the entity is the key of that field. -/
theorem markField_of_ownField {key : Key} {name : String} (h : ownField key = some name) :
    markField name = key := by
  unfold ownField at h
  cases hp : parseKey key <;> simp [hp] at h
  subst h
  simpa [hp, renderKey] using renderKey_parseKey key

/-- A key that reads a field of the entity is read as a stored fact. -/
theorem sourceOf_of_ownField {key : Key} {name : String} (h : ownField key = some name) :
    sourceOf key = .stored := by
  rw [← markField_of_ownField h]
  exact sourceOf_markField name

/-- A key that reads a field of the entity reads no named record. -/
theorem recordOf_of_ownField {key : Key} {name : String} (h : ownField key = some name) :
    recordOf key = none := by
  unfold ownField at h; unfold recordOf
  cases hp : parseKey key <;> simp [hp] at h ⊢

/-- A key that reads a field of a named record reads no field of the entity
itself. -/
theorem ownField_of_recordOf {key : Key} {record : String} (h : recordOf key = some record) :
    ownField key = none := by
  unfold recordOf at h; unfold ownField
  cases hp : parseKey key <;> simp [hp] at h ⊢

/-- The key that says a record was passed reads the record of any key that
reads a field of that record. -/
theorem recordOf_markRecord_of_recordOf {key : Key} {record : String}
    (h : recordOf key = some record) : recordOf (markRecord record) = some record := by
  unfold recordOf at h
  cases hp : parseKey key <;> simp [hp] at h
  subst h
  unfold parseKey at hp
  split at hp <;> try cases hp
  split at hp <;> cases hp
  simp [recordOf, parseKey, toList_markRecord, span_append_dot (not_dot_mem_of_span ‹_›)]

/-- A key that reads a field of a named record is the key of a field of
that record. The field's name is empty for the key that says the record was
passed. -/
theorem exists_markRecordField_of_recordOf {key : Key} {record : String}
    (h : recordOf key = some record) : ∃ field, key = markRecordField record field := by
  unfold recordOf at h
  cases hp : parseKey key <;> simp [hp] at h
  subst h
  have hrender := renderKey_parseKey key
  rw [hp] at hrender
  exact ⟨_, hrender.symm⟩

/-- A key that reads a field of a named record is read as a stored fact. -/
theorem sourceOf_of_recordOf {key : Key} {record : String} (h : recordOf key = some record) :
    sourceOf key = .stored := by
  obtain ⟨field, rfl⟩ := exists_markRecordField_of_recordOf h
  exact sourceOf_markRecordField record field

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

/-- The system values, as the core writes them: each under its marked name. -/
def systemFacts (values : List (String × Value)) : List (Key × Value) :=
  values.map fun value => (markSystem value.1, value.2)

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

/-- **A system value keeps its value.** -/
theorem queryOf_systemFacts (values : List (String × Value)) (name : String) :
    queryOf (systemFacts values) (markSystem name) = queryOf values name :=
  lookup_map_mark (fun _ _ => markSystem_inj) values name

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

/-- Every system value is under a key that is read as a system value. -/
theorem sourceOf_of_mem_systemFacts {values : List (String × Value)} {pair : Key × Value}
    (hmem : pair ∈ systemFacts values) : sourceOf pair.1 = .system := by
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp hmem
  exact sourceOf_markSystem value.1

/-! ## What one check is passed

For the request, the core fills the system values, and the calling code
passes the fields of the actor's record. For the entity that is checked,
the calling code passes the entity's own fields, each other record under a
name with its fields, and the values it derived for this check. The core
writes each under its marked key and puts them together. For each record
passed with the entity it also writes the key that says the record was
passed (`markRecord`), so that a record passed with no fields is told
apart from a record that was not passed.

What follows says which value each key then has. It holds when the names
are as the grammar says (`WellNamed`), and each theorem states the
conditions it needs: each field of the entity has a field name, each record
is passed under a field name, no two records are passed under one name, and
no record passed with the entity is named `actor`.

Where a name breaks one of these, a fact can be read as another. A field
of the entity named `org.plan` is written under the key of the field `plan`
of the record `org`, and is read before it. A record named `actor` that is
passed with the entity gives a value to every key of the actor that the
actor's own record leaves without one.

`WellNamed` asks three conditions more, of the other names the calling code
passes: each field of the actor's record and each field of each record has
a field name, and each derived value's name is a name. A fact under a name
that breaks one of them is read as no other fact, but it is written under a
key that no well formed policy names. A policy that tests the fact would
find it missing, and the check would answer as though the calling code had
not passed it. With every name as the seven conditions say, each fact that
is passed is under a key that a policy may name, apart from the key that
says a record was passed (`isPolicyKey_of_wellNamed`).

So all seven conditions are checked before the facts are gathered, and
they can be: `WellNamed` is computed from what is passed. Where one is
broken the check gives no answer. It fails with an error that names a name
that breaks it (`checkNames`).
-/

/-- The facts about the actor, as the core writes them: the fields of the
actor's record, under the name `actor`. -/
def actorFacts (fields : List (String × Value)) : List (Key × Value) :=
  recordFacts "actor" fields

/-- The facts about the request, as the core writes them: the system
values, which the core fills, and then the fields of the actor's record.
They are the same for every entity that the request checks. -/
def requestFacts (system actorFields : List (String × Value)) : List (Key × Value) :=
  systemFacts system ++ actorFacts actorFields

/-- The facts of one record that is passed with the entity, as the core
writes them: the key that says the record was passed, and then each field
of the record under the record's name and its own. -/
def passedFacts (record : String) (fields : List (String × Value)) : List (Key × Value) :=
  (markRecord record, Value.boolean true) :: recordFacts record fields

/-- The facts of the named records an entity is passed with, as the core
writes them: for each record, the key that says it was passed, and its
fields under that record's name. -/
def namedFacts (records : List (String × List (String × Value))) : List (Key × Value) :=
  records.flatMap fun record => passedFacts record.1 record.2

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
a field name, no two records are passed under one name, no record passed
with the entity is named `actor`, each field of the actor's record has a
field name, each field of each record has a field name, and each derived
value's name is a name.

These are all the names the calling code passes. The system values are
not among them, as the core fills them.
-/
def WellNamed (actorFields fields : List (String × Value))
    (records : List (String × List (String × Value))) (derived : List (String × Value)) :
    Prop :=
  (∀ pair ∈ fields, isFieldName pair.1 = true) ∧
    (∀ entry ∈ records, isFieldName entry.1 = true) ∧
    (records.map (·.1)).Nodup ∧ (∀ entry ∈ records, entry.1 ≠ "actor") ∧
    (∀ pair ∈ actorFields, isFieldName pair.1 = true) ∧
    (∀ entry ∈ records, ∀ pair ∈ entry.2, isFieldName pair.1 = true) ∧
    (∀ pair ∈ derived, isName pair.1 = true)

/-- Whether the names one check is passed are as the grammar says can be
computed, before the facts are gathered. -/
instance decidableWellNamed (actorFields fields : List (String × Value))
    (records : List (String × List (String × Value))) (derived : List (String × Value)) :
    Decidable (WellNamed actorFields fields records derived) := by
  unfold WellNamed
  infer_instance

/--
**With names as the grammar says, a policy may name every fact that is
passed.** Each fact the core writes from what the calling code passes (the
fields of the actor's record, the entity's fields, the fields of each
record and the derived values) is under a key that a policy may name. The
one exception is the key that says a record was passed (`markRecord`),
which no policy may name.
-/
theorem isPolicyKey_of_wellNamed {actorFields fields derived : List (String × Value)}
    {records : List (String × List (String × Value))}
    (hwell : WellNamed actorFields fields records derived) {pair : Key × Value}
    (hmem : pair ∈ actorFacts actorFields ++ checkedFacts fields records derived) :
    isPolicyKey pair.1 = true ∨ ∃ entry ∈ records, pair.1 = markRecord entry.1 := by
  obtain ⟨hfields, hnames, _, _, hactor, hrecordFields, hderived⟩ := hwell
  simp only [checkedFacts, List.mem_append] at hmem
  rcases hmem with hmem | (hmem | hmem) | hmem
  · obtain ⟨field, hfield, rfl⟩ := List.mem_map.mp hmem
    exact .inl (isPolicyKey_markRecordField (by decide) (hactor field hfield))
  · obtain ⟨field, hfield, rfl⟩ := List.mem_map.mp hmem
    exact .inl (isPolicyKey_markField (hfields field hfield))
  · obtain ⟨entry, hentry, hpair⟩ := List.mem_flatMap.mp hmem
    cases List.mem_cons.mp hpair with
    | inl hmarker => exact .inr ⟨entry, hentry, by rw [hmarker]⟩
    | inr hfield =>
      obtain ⟨field, hfieldMem, rfl⟩ := List.mem_map.mp hfield
      exact .inl (isPolicyKey_markRecordField (hnames entry hentry)
        (hrecordFields entry hentry field hfieldMem))
  · obtain ⟨value, hvalue, rfl⟩ := List.mem_map.mp hmem
    exact .inl (isPolicyKey_markDerived (hderived value hvalue))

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

/-- Every fact of a record that is passed is under a key of that record: the
key of one of its fields, or the key that says it was passed. -/
theorem key_of_mem_passedFacts {record : String} {fields : List (String × Value)}
    {pair : Key × Value} (hmem : pair ∈ passedFacts record fields) :
    ∃ field, pair.1 = markRecordField record field := by
  cases List.mem_cons.mp hmem with
  | inl hmarker => exact ⟨"", by rw [hmarker]; rfl⟩
  | inr hfield =>
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hfield
    exact ⟨entry.1, rfl⟩

/-- Every fact of a named record is under a key that is read as a stored fact. -/
theorem sourceOf_of_mem_namedFacts {records : List (String × List (String × Value))}
    {pair : Key × Value} (hmem : pair ∈ namedFacts records) : sourceOf pair.1 = .stored := by
  obtain ⟨record, _, hpair⟩ := List.mem_flatMap.mp hmem
  obtain ⟨field, hkey⟩ := key_of_mem_passedFacts hpair
  rw [hkey]
  exact sourceOf_markRecordField record.1 field

/-- **A system value keeps its value** among the facts about the request,
whatever the actor's record holds. -/
theorem queryOf_requestFacts_markSystem (system actorFields : List (String × Value))
    (name : String) :
    queryOf (requestFacts system actorFields) (markSystem name) = queryOf system name := by
  have hactor : queryOf (actorFacts actorFields) (markSystem name) = none :=
    queryOf_eq_none_of_sourceOf_ne (fun _ hmem => sourceOf_of_mem_recordFacts hmem)
      (by rw [sourceOf_markSystem]; decide)
  unfold requestFacts
  rw [queryOf_append, queryOf_systemFacts, hactor, Option.or_none]

/-- **No name the calling code passes gives a `$` key.** A `$` key has no
value among the fields of the actor's record, whatever they are named. -/
theorem queryOf_actorFacts_of_system (actorFields : List (String × Value)) {key : Key}
    (hkey : sourceOf key = .system) : queryOf (actorFacts actorFields) key = none :=
  queryOf_eq_none_of_sourceOf_ne (fun _ hmem => sourceOf_of_mem_recordFacts hmem)
    (by rw [hkey]; decide)

/-- A stored key has, among the facts about the request, the value the
actor's record gives it. No system value is under a stored key. -/
theorem queryOf_requestFacts_of_stored (system actorFields : List (String × Value)) {key : Key}
    (hkey : sourceOf key = .stored) :
    queryOf (requestFacts system actorFields) key = queryOf (actorFacts actorFields) key := by
  have hsystem : queryOf (systemFacts system) key = none :=
    queryOf_eq_none_of_sourceOf_ne (fun _ hmem => sourceOf_of_mem_systemFacts hmem)
      (by rw [hkey]; decide)
  unfold requestFacts
  rw [queryOf_append, hsystem, Option.none_or]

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
    obtain ⟨other, hkey⟩ := key_of_mem_passedFacts hpair
    rw [hkey]
    exact (markField_ne_markRecordField hfield).symm

/-- **A record that is not passed has no facts.** No field of it has a
value, and nor has the key that says it was passed, when each record that
is passed has a field name for its name. -/
theorem queryOf_namedFacts_of_not_passed {records : List (String × List (String × Value))}
    {record : String} (field : String)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hrecord : isFieldName record = true) (hnot : ∀ entry ∈ records, entry.1 ≠ record) :
    queryOf (namedFacts records) (markRecordField record field) = none :=
  queryOf_eq_none_of_ne fun pair hmem => by
    obtain ⟨entry, hentry, hpair⟩ := List.mem_flatMap.mp hmem
    obtain ⟨other, hkey⟩ := key_of_mem_passedFacts hpair
    rw [hkey]
    intro h
    exact hnot entry hentry (markRecordField_inj (hnames entry hentry) hrecord h).1

/-- The facts of a record that is passed say that it was passed. -/
theorem queryOf_passedFacts_markRecord (record : String) (fields : List (String × Value)) :
    queryOf (passedFacts record fields) (markRecord record) = some (.boolean true) := by
  simp [queryOf, passedFacts]

/-- A field of a record that is passed keeps its value among that record's
facts. The field's name is not empty: the key with nothing after the `.`
is the one that says the record was passed. -/
theorem queryOf_passedFacts (record : String) (fields : List (String × Value)) {field : String}
    (hfield : field ≠ "") :
    queryOf (passedFacts record fields) (markRecordField record field) = queryOf fields field := by
  have hne : (markRecordField record field == markRecord record) = false :=
    beq_eq_false_iff_ne.mpr fun h => hfield (markRecordField_inj_field h)
  show ((markRecord record, Value.boolean true) :: recordFacts record fields).lookup
    (markRecordField record field) = _
  rw [List.lookup_cons, hne]
  exact queryOf_recordFacts record fields field

/-- The facts of a record that is passed give no value to a key of a record
with another name. -/
theorem queryOf_passedFacts_of_ne {record other : String} (fields : List (String × Value))
    (field : String) (hother : isFieldName other = true) (hrecord : isFieldName record = true)
    (hne : other ≠ record) :
    queryOf (passedFacts other fields) (markRecordField record field) = none :=
  queryOf_eq_none_of_ne fun pair hpair => by
    obtain ⟨otherField, hkey⟩ := key_of_mem_passedFacts hpair
    rw [hkey]
    intro h
    exact hne (markRecordField_inj hother hrecord h).1

/-- **A record that is passed is said to be passed**, whatever fields it
has, when each record has a field name for its name. -/
theorem queryOf_namedFacts_markRecord {records : List (String × List (String × Value))}
    {record : String} {recordFields : List (String × Value)}
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hmem : (record, recordFields) ∈ records) :
    queryOf (namedFacts records) (markRecord record) = some (.boolean true) := by
  induction records with
  | nil => cases hmem
  | cons head tail ih =>
    have hheadName : isFieldName head.1 = true := hnames head List.mem_cons_self
    have htailNames : ∀ entry ∈ tail, isFieldName entry.1 = true :=
      fun entry hentry => hnames entry (List.mem_cons_of_mem _ hentry)
    show queryOf (passedFacts head.1 head.2 ++ namedFacts tail) _ = _
    rw [queryOf_append]
    by_cases hhead : head.1 = record
    · rw [← hhead, queryOf_passedFacts_markRecord]
      rfl
    · have htail : (record, recordFields) ∈ tail := by
        cases List.mem_cons.mp hmem with
        | inl hfirst => exact absurd (congrArg Prod.fst hfirst).symm hhead
        | inr hrest => exact hrest
      have hheadNone : queryOf (passedFacts head.1 head.2) (markRecord record) = none :=
        queryOf_passedFacts_of_ne head.2 "" hheadName (hnames _ hmem) hhead
      rw [hheadNone, Option.none_or]
      exact ih htailNames htail

/-- **A field of a named record keeps its value**, when each record has a
field name for its name and no two records have the same name. -/
theorem queryOf_namedFacts {records : List (String × List (String × Value))} {record : String}
    {recordFields : List (String × Value)} {field : String} (hfield : field ≠ "")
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
    show queryOf (passedFacts head.1 head.2 ++ namedFacts tail) _ = _
    rw [queryOf_append]
    cases List.mem_cons.mp hmem with
    | inl hhead =>
      subst hhead
      have htailNone : queryOf (namedFacts tail) (markRecordField record field) = none :=
        queryOf_namedFacts_of_not_passed field htailNames hheadName fun entry hentry heq =>
          hdistinct.1 (List.mem_map.mpr ⟨entry, hentry, heq⟩)
      rw [queryOf_passedFacts record recordFields hfield, htailNone, Option.or_none]
    | inr htail =>
      have hne : head.1 ≠ record := fun heq =>
        hdistinct.1 (List.mem_map.mpr ⟨(record, recordFields), htail, heq.symm⟩)
      rw [queryOf_passedFacts_of_ne head.2 field hheadName (hnames _ hmem) hne, Option.none_or]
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
    {record : String} {recordFields : List (String × Value)} {field : String}
    (hfield : field ≠ "")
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
    queryOf_namedFacts hfield hnames hdistinct hmem, hderived, Option.none_or, Option.or_none]

/-- **A record that is passed is said to be passed** among all the facts
about the entity, whatever fields it has, when the names are as the grammar
says. -/
theorem queryOf_checkedFacts_markRecord {fields : List (String × Value)}
    {records : List (String × List (String × Value))} {derived : List (String × Value)}
    {record : String} {recordFields : List (String × Value)}
    (hfields : ∀ pair ∈ fields, isFieldName pair.1 = true)
    (hnames : ∀ entry ∈ records, isFieldName entry.1 = true)
    (hmem : (record, recordFields) ∈ records) :
    queryOf (checkedFacts fields records derived) (markRecord record) =
      some (.boolean true) := by
  have hentity : queryOf (entityFacts fields) (markRecord record) = none :=
    queryOf_entityFacts_markRecordField record "" hfields
  have hderived : queryOf (derivedFacts derived) (markRecord record) = none :=
    queryOf_eq_none_of_sourceOf_ne (fun _ hpair => sourceOf_of_mem_derivedFacts hpair)
      (by rw [sourceOf_markRecord]; decide)
  unfold checkedFacts
  rw [queryOf_append, queryOf_append, hentity, queryOf_namedFacts_markRecord hnames hmem,
    hderived, Option.none_or, Option.or_none]

/-- **A record that is not passed has no value for any field** among all
the facts about the entity, and none for the key that says it was passed,
when the names are as the grammar says. -/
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

/-! ## A name that is not as the grammar says

The calling code passes names, and a name can be wrong: a field named
`org.plan`, two records under one name, a record named `actor`, a field
`Plan` of a record, a derived value whose name has a capital letter. A
wrong name is a mistake in the calling code. The check then gives no
answer, since any answer would rest on a fact read as another or on a fact
that no well formed policy reads. It fails with an error that names one
name that is wrong, and says what is wrong with it.

The check tests the seven conditions of `WellNamed`, which cover every name
the calling code passes. It does not test the names of the system values,
which the core fills. A system value under a name that is not as the
grammar says is written under a key that no well formed policy names, so
it is as one left out.
-/

/-- What is wrong with a name the calling code passed. -/
inductive NameError where
  /-- A field of the entity is passed under a name that is not a field name. -/
  | field (name : String)
  /-- A record is passed under a name that is not a field name. -/
  | record (name : String)
  /-- Two records are passed under this one name. -/
  | twice (name : String)
  /-- A record passed with the entity is named `actor`. -/
  | actor
  /-- A field of the actor's record is passed under a name that is not a field name. -/
  | actorField (name : String)
  /-- A field of the record named `record` is passed under a name that is not a field
  name. -/
  | recordField (record name : String)
  /-- A derived value is passed under a name that is not a name. -/
  | derived (name : String)
  deriving DecidableEq, Repr

-- Whether two outcomes of a check are the same can be computed: two
-- answers, two errors, or an answer and an error.
deriving instance DecidableEq for Except

namespace NameError

/-- The name that an error names. For a field of a named record, it is the
field's name; the error carries the record's name as well. -/
def name : NameError → String
  | .field name => name
  | .record name => name
  | .twice name => name
  | .actor => "actor"
  | .actorField name => name
  | .recordField _ name => name
  | .derived name => name

/--
**An error is true of what was passed** when the name it names was passed,
and is wrong in the way the error says.
-/
def Holds (actorFields fields : List (String × Value))
    (records : List (String × List (String × Value))) (derived : List (String × Value)) :
    NameError → Prop
  | .field name => name ∈ fields.map (·.1) ∧ isFieldName name = false
  | .record name => name ∈ records.map (·.1) ∧ isFieldName name = false
  | .twice name => 1 < (records.map (·.1)).count name
  | .actor => "actor" ∈ records.map (·.1)
  | .actorField name => name ∈ actorFields.map (·.1) ∧ isFieldName name = false
  | .recordField recordName name =>
    ∃ recordFields, (recordName, recordFields) ∈ records ∧
      name ∈ recordFields.map (·.1) ∧ isFieldName name = false
  | .derived name => name ∈ derived.map (·.1) ∧ isName name = false

end NameError

/-- The first name of a list that comes again later in it. -/
def firstRepeated : List String → Option String
  | [] => none
  | name :: rest => if name ∈ rest then some name else firstRepeated rest

/-- A list has no name that comes again exactly when no two of its names
are the same. -/
theorem firstRepeated_eq_none_iff {names : List String} :
    firstRepeated names = none ↔ names.Nodup := by
  induction names with
  | nil => simp [firstRepeated]
  | cons name rest ih =>
    simp only [firstRepeated, List.nodup_cons]
    by_cases hmem : name ∈ rest
    · simp [hmem]
    · simp [hmem, ih]

/-- A name that comes again is in the list more than once. -/
theorem count_of_firstRepeated {names : List String} {name : String}
    (h : firstRepeated names = some name) : 1 < names.count name := by
  induction names with
  | nil => simp [firstRepeated] at h
  | cons head rest ih =>
    simp only [firstRepeated] at h
    by_cases hmem : head ∈ rest
    · simp only [hmem, ite_true] at h
      have hname : head = name := Option.some.inj h
      subst hname
      have hpos : 0 < rest.count head := List.count_pos_iff.mpr hmem
      rw [List.count_cons_self]
      omega
    · simp only [hmem, ite_false] at h
      have hrest := ih h
      have hle : rest.count name ≤ (head :: rest).count name := List.count_le_count_cons
      omega

/-- The first name of a list of pairs that fails a test. -/
def firstFailing {α : Type} (test : String → Bool) (pairs : List (String × α)) :
    Option String :=
  (pairs.find? fun pair => !test pair.1).map (·.1)

/-- No name of a list of pairs fails a test exactly when each passes it. -/
theorem firstFailing_eq_none_iff {α : Type} {test : String → Bool}
    {pairs : List (String × α)} :
    firstFailing test pairs = none ↔ ∀ pair ∈ pairs, test pair.1 = true := by
  simp [firstFailing, List.find?_eq_none]

/-- A name that fails the test is the name of a pair of the list. -/
theorem of_firstFailing_eq_some {α : Type} {test : String → Bool}
    {pairs : List (String × α)} {name : String} (h : firstFailing test pairs = some name) :
    name ∈ pairs.map (·.1) ∧ test name = false := by
  obtain ⟨pair, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨List.mem_map.mpr ⟨pair, List.mem_of_find?_eq_some hfind, rfl⟩,
    by simpa using List.find?_some hfind⟩

/-- The first field of a record of a list whose name is not a field name,
with the name of its record. -/
def firstFailingRecordField (records : List (String × List (String × Value))) :
    Option (String × String) :=
  records.findSome? fun entry => (firstFailing isFieldName entry.2).map (entry.1, ·)

/-- No field of a record fails exactly when each field of each record has a
field name. -/
theorem firstFailingRecordField_eq_none_iff {records : List (String × List (String × Value))} :
    firstFailingRecordField records = none ↔
      ∀ entry ∈ records, ∀ pair ∈ entry.2, isFieldName pair.1 = true := by
  simp [firstFailingRecordField, List.findSome?_eq_none_iff, firstFailing_eq_none_iff]

/-- A field that fails is a field of a record of the list, under a name
that is not a field name. -/
theorem of_firstFailingRecordField_eq_some {records : List (String × List (String × Value))}
    {record name : String} (h : firstFailingRecordField records = some (record, name)) :
    ∃ recordFields, (record, recordFields) ∈ records ∧ name ∈ recordFields.map (·.1) ∧
      isFieldName name = false := by
  obtain ⟨entry, hmem, hsome⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨found, hfirst, heq⟩ := Option.map_eq_some_iff.mp hsome
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨entry.2, hmem, of_firstFailing_eq_some hfirst⟩

/-- The first error of the names one check is passed, in the order of the
seven conditions of `WellNamed`, or none. -/
def firstNameError (actorFields fields : List (String × Value))
    (records : List (String × List (String × Value))) (derived : List (String × Value)) :
    Option NameError :=
  ((firstFailing isFieldName fields).map .field).or <|
  ((firstFailing isFieldName records).map .record).or <|
  ((firstRepeated (records.map (·.1))).map .twice).or <|
  (if "actor" ∈ records.map (·.1) then some .actor else none).or <|
  ((firstFailing isFieldName actorFields).map .actorField).or <|
  ((firstFailingRecordField records).map fun found => .recordField found.1 found.2).or <|
  (firstFailing isName derived).map .derived

/--
**The check of the names.** It gives no error when the names are as the
grammar says. Otherwise it gives an error that names one name that is
wrong: a field of the entity whose name is not a field name, or else a
record whose name is not one, or else a name that two records are passed
under, or else the name `actor`, or else a field of the actor's record
whose name is not a field name, or else such a field of a named record, or
else a derived value whose name is not a name.

Which wrong name an implementation reports, when several are wrong, is not
fixed. Any error that is true of what was passed (`NameError.Holds`) is a
right one.
-/
def checkNames (actorFields fields : List (String × Value))
    (records : List (String × List (String × Value))) (derived : List (String × Value)) :
    Except NameError Unit :=
  match firstNameError actorFields fields records derived with
  | some error => .error error
  | none => .ok ()

section Names

variable {actorFields fields derived : List (String × Value)}
variable {records : List (String × List (String × Value))}

/-- There is no first error exactly when the names are as the grammar says. -/
theorem firstNameError_eq_none_iff :
    firstNameError actorFields fields records derived = none ↔
      WellNamed actorFields fields records derived := by
  simp only [firstNameError, Option.or_eq_none_iff, Option.map_eq_none_iff,
    firstFailing_eq_none_iff, firstRepeated_eq_none_iff, firstFailingRecordField_eq_none_iff,
    WellNamed]
  have hactor : (if "actor" ∈ records.map (·.1) then some NameError.actor else none) = none ↔
      ∀ entry ∈ records, entry.1 ≠ "actor" := by
    by_cases hmem : "actor" ∈ records.map (·.1)
    · simp only [hmem, ite_true, reduceCtorEq, false_iff]
      intro hall
      obtain ⟨entry, hentry, hname⟩ := List.mem_map.mp hmem
      exact hall entry hentry hname
    · simp only [hmem, ite_false, true_iff]
      exact fun entry hentry hname => hmem (List.mem_map.mpr ⟨entry, hentry, hname⟩)
  rw [hactor]

/-- The first error is true of what was passed. -/
theorem holds_of_firstNameError {error : NameError}
    (h : firstNameError actorFields fields records derived = some error) :
    error.Holds actorFields fields records derived := by
  simp only [firstNameError, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨name, hname, rfl⟩ | ⟨_, h⟩
  · exact of_firstFailing_eq_some hname
  rcases h with ⟨name, hname, rfl⟩ | ⟨_, h⟩
  · exact of_firstFailing_eq_some hname
  rcases h with ⟨name, hname, rfl⟩ | ⟨_, h⟩
  · exact count_of_firstRepeated hname
  rcases h with hactor | ⟨_, h⟩
  · by_cases hmem : "actor" ∈ records.map (·.1)
    · simp only [hmem, ite_true, Option.some.injEq] at hactor
      subst hactor
      exact hmem
    · simp only [hmem, ite_false, reduceCtorEq] at hactor
  rcases h with ⟨name, hname, rfl⟩ | ⟨_, h⟩
  · exact of_firstFailing_eq_some hname
  rcases h with ⟨found, hfound, rfl⟩ | ⟨_, name, hname, rfl⟩
  · exact of_firstFailingRecordField_eq_some hfound
  · exact of_firstFailing_eq_some hname

/--
**The names are checked exactly.** The check gives no error exactly when
the names are as the grammar says.
-/
theorem checkNames_eq_ok_iff :
    checkNames actorFields fields records derived = .ok () ↔
      WellNamed actorFields fields records derived := by
  rw [← firstNameError_eq_none_iff]
  unfold checkNames
  cases firstNameError actorFields fields records derived <;> simp

/--
**An error the check gives is true of what was passed.** The name it names
was passed, and is wrong in the way the error says.
-/
theorem holds_of_checkNames {error : NameError}
    (h : checkNames actorFields fields records derived = .error error) :
    error.Holds actorFields fields records derived := by
  unfold checkNames at h
  cases hfirst : firstNameError actorFields fields records derived with
  | none =>
    rw [hfirst] at h
    cases h
  | some found =>
    rw [hfirst] at h
    cases h
    exact holds_of_firstNameError hfirst

/-- No error is true of names that are as the grammar says. -/
theorem not_holds_of_wellNamed {error : NameError}
    (hwell : WellNamed actorFields fields records derived) :
    ¬ error.Holds actorFields fields records derived := by
  obtain ⟨hfields, hnames, hdistinct, hnotActor, hactor, hrecordFields, hderived⟩ := hwell
  intro hholds
  cases error with
  | field name =>
    obtain ⟨pair, hmem, hname⟩ := List.mem_map.mp hholds.1
    have hgood := hfields pair hmem
    rw [hname, hholds.2] at hgood
    cases hgood
  | record name =>
    obtain ⟨entry, hmem, hname⟩ := List.mem_map.mp hholds.1
    have hgood := hnames entry hmem
    rw [hname, hholds.2] at hgood
    cases hgood
  | twice name =>
    have hle := List.nodup_iff_count.mp hdistinct name
    have hmore : 1 < (records.map (·.1)).count name := hholds
    omega
  | actor =>
    obtain ⟨entry, hmem, hname⟩ := List.mem_map.mp hholds
    exact hnotActor entry hmem hname
  | actorField name =>
    obtain ⟨pair, hmem, hname⟩ := List.mem_map.mp hholds.1
    have hgood := hactor pair hmem
    rw [hname, hholds.2] at hgood
    cases hgood
  | recordField record name =>
    obtain ⟨recordFields, hentry, hfield, hbad⟩ := hholds
    obtain ⟨pair, hmem, hname⟩ := List.mem_map.mp hfield
    have hgood := hrecordFields _ hentry pair hmem
    rw [hname, hbad] at hgood
    cases hgood
  | derived name =>
    obtain ⟨pair, hmem, hname⟩ := List.mem_map.mp hholds.1
    have hgood := hderived pair hmem
    rw [hname, hholds.2] at hgood
    cases hgood

/--
**There is an error to raise exactly when a name is wrong.** Some error is
true of what was passed exactly when the names are not as the grammar says.
-/
theorem exists_holds_iff :
    (∃ error : NameError, error.Holds actorFields fields records derived) ↔
      ¬ WellNamed actorFields fields records derived := by
  constructor
  · intro ⟨error, hholds⟩ hwell
    exact not_holds_of_wellNamed hwell hholds
  · intro hnot
    cases hcheck : checkNames actorFields fields records derived with
    | ok _ => exact absurd (checkNames_eq_ok_iff.mp hcheck) hnot
    | error error => exact ⟨error, holds_of_checkNames hcheck⟩

end Names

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

variable {policy first second : Policy}

/-- The keys of a union are those of its two parts. -/
theorem keys_union : (first.union second).keys = first.keys ++ second.keys := by
  simp only [keys, patterns, List.flatMap_append]

/-- The keys of an exclusion are those of its base and those of the
permission it excludes. -/
theorem keys_excluding {base : Policy} {excluded : Permission} :
    (base.excluding excluded).keys = base.keys ++ excluded.flatMap Pattern.keys := by
  simp only [keys, patterns, List.flatMap_append]

/-- **A union is well formed exactly when both its parts are.** -/
theorem wellFormed_union :
    (first.union second).WellFormed ↔ first.WellFormed ∧ second.WellFormed := by
  simp only [WellFormed, keys_union, List.mem_append]
  constructor
  · intro hall
    exact ⟨fun key hkey => hall key (.inl hkey), fun key hkey => hall key (.inr hkey)⟩
  · rintro ⟨hfirst, hsecond⟩ key (hkey | hkey)
    · exact hfirst key hkey
    · exact hsecond key hkey

/-- **The merge of well formed policies is well formed.** It names no key
that its policies do not name. -/
theorem WellFormed.merge {policies : List Policy}
    (hall : ∀ policy ∈ policies, policy.WellFormed) : (Policy.merge policies).WellFormed := by
  induction policies with
  | nil =>
    intro key hkey
    simp [Policy.merge, keys, patterns] at hkey
  | cons head tail ih =>
    show (head.union (Policy.merge tail)).WellFormed
    exact wellFormed_union.mpr ⟨hall head List.mem_cons_self,
      ih fun policy hmem => hall policy (List.mem_cons_of_mem _ hmem)⟩

end Policy

/-! ## Each key once

A pattern is a list of pairs, and a list can give one key twice. The rule
reads every pair of such a pattern. A router does not: patrun keeps one
value for a key, the one given last (`Patrun.canon`). So a policy is to
give each key once in each of its patterns (`Policy.KeyedOnce`), and one
that does not is refused when it is defined (`Policy.define`). The patterns
of a policy that is defined are then well keyed
(`Policy.Definable.wellKeyed_patterns`): the stored form of each matches
the queries that the pattern matches (`matches_canon_iff`), and a router
that holds them finds something exactly when they permit
(`Permission.find_toRouter_isSome_iff`).
-/

/-- A key that a policy may name is not the empty key, which patrun
refuses. -/
theorem ne_empty_of_isPolicyKey {key : Key} (h : isPolicyKey key = true) : key ≠ "" := by
  rintro rfl
  exact absurd h (by decide)

namespace Policy

variable {policy first second base : Policy} {excluded : Permission}

/--
**A policy gives each key once** when no pattern of it, granted or
excluded, gives one key twice. It can be checked for any policy.
-/
def KeyedOnce (policy : Policy) : Prop :=
  ∀ pattern ∈ policy.patterns, (Pattern.keys pattern).Nodup

/-- Whether a policy gives each key once can be computed. -/
instance decidableKeyedOnce (policy : Policy) : Decidable policy.KeyedOnce :=
  inferInstanceAs (Decidable (∀ pattern ∈ policy.patterns, (Pattern.keys pattern).Nodup))

/-- **A union gives each key once exactly when both its parts do.** -/
theorem keyedOnce_union :
    (first.union second).KeyedOnce ↔ first.KeyedOnce ∧ second.KeyedOnce := by
  simp only [KeyedOnce, patterns, List.mem_append]
  constructor
  · intro hall
    exact ⟨fun pattern hmem => hall pattern (.inl hmem),
      fun pattern hmem => hall pattern (.inr hmem)⟩
  · rintro ⟨hfirst, hsecond⟩ pattern (hmem | hmem)
    · exact hfirst pattern hmem
    · exact hsecond pattern hmem

/-- **An exclusion gives each key once exactly when its base does, and each
pattern that it excludes does.** -/
theorem keyedOnce_excluding :
    (base.excluding excluded).KeyedOnce ↔
      base.KeyedOnce ∧ ∀ pattern ∈ excluded, (Pattern.keys pattern).Nodup := by
  simp only [KeyedOnce, patterns, List.mem_append]
  constructor
  · intro hall
    exact ⟨fun pattern hmem => hall pattern (.inl hmem),
      fun pattern hmem => hall pattern (.inr hmem)⟩
  · rintro ⟨hbase, hexcluded⟩ pattern (hmem | hmem)
    · exact hbase pattern hmem
    · exact hexcluded pattern hmem

/-- **The merge of policies that give each key once gives each key once.** -/
theorem KeyedOnce.merge {policies : List Policy}
    (hall : ∀ policy ∈ policies, policy.KeyedOnce) : (Policy.merge policies).KeyedOnce := by
  induction policies with
  | nil =>
    intro pattern hmem
    simp [Policy.merge, patterns] at hmem
  | cons head tail ih =>
    show (head.union (Policy.merge tail)).KeyedOnce
    exact keyedOnce_union.mpr ⟨hall head List.mem_cons_self,
      ih fun policy hmem => hall policy (List.mem_cons_of_mem _ hmem)⟩

/-- A pattern of a clause of a policy, granted or excluded, is a pattern of
the policy. -/
theorem mem_patterns_of_mem_clauses {clause : Permission × Permission} {pattern : Pattern}
    (hclause : clause ∈ policy.clauses) (hmem : pattern ∈ clause.1 ∨ pattern ∈ clause.2) :
    pattern ∈ policy.patterns := by
  induction policy generalizing clause with
  | grant permission =>
    rw [List.mem_singleton.mp hclause] at hmem
    rcases hmem with hmem | hmem
    · exact hmem
    · cases hmem
  | union first second ihFirst ihSecond =>
    rcases List.mem_append.mp hclause with hclause | hclause
    · exact List.mem_append.mpr (.inl (ihFirst hclause hmem))
    · exact List.mem_append.mpr (.inr (ihSecond hclause hmem))
  | excluding base excluded ih =>
    obtain ⟨inner, hinner, rfl⟩ := List.mem_map.mp hclause
    rcases hmem with hmem | hmem
    · exact List.mem_append.mpr (.inl (ih hinner (.inl hmem)))
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact List.mem_append.mpr (.inl (ih hinner (.inr hmem)))
      · exact List.mem_append.mpr (.inr hmem)

end Policy

/-! ## Defining a policy

A policy is written by people, and it can be wrong in two ways. A key in it
can be one that a policy may not name: `userId`, with a capital letter,
`@org.owner.name`, with two namespaces, or `@org.`, the key that says a
record was passed. And a pattern in it can give one key twice. A policy can
be defined (`Policy.Definable`) when it is wrong in neither way. An
implementation refuses every other policy when the policy is defined, with
an error that names a key: one that a policy may not name, or one that a
pattern gives twice (`Policy.define`). It can, as whether a policy can be
defined can be computed. So an implementation makes no check with a policy
that cannot be defined. The entity check is defined for every policy all
the same, and says what such a policy would answer.
-/

namespace Policy

variable {policy : Policy}

/--
**A policy can be defined** when it is well formed and gives each key once.
It can be checked for any policy, and `Policy.define` gives back exactly
the policies that can be defined.
-/
def Definable (policy : Policy) : Prop :=
  policy.WellFormed ∧ policy.KeyedOnce

/-- Whether a policy can be defined can be computed. -/
instance decidableDefinable (policy : Policy) : Decidable policy.Definable :=
  inferInstanceAs (Decidable (policy.WellFormed ∧ policy.KeyedOnce))

/-- **The merge of policies that can be defined can be defined.** So a merge
of policies that were each given back when they were defined needs no
second check. -/
theorem Definable.merge {policies : List Policy}
    (hall : ∀ policy ∈ policies, policy.Definable) : (Policy.merge policies).Definable :=
  ⟨WellFormed.merge fun policy hmem => (hall policy hmem).1,
    KeyedOnce.merge fun policy hmem => (hall policy hmem).2⟩

/--
**The patterns of a policy that can be defined are well keyed**
(`Permission.WellKeyed`): none has the empty key, which patrun refuses, and
none gives a key twice. So the router that holds them finds something
exactly when they permit (`Permission.find_toRouter_isSome_iff`).
-/
theorem Definable.wellKeyed_patterns (hdefinable : policy.Definable) :
    Permission.WellKeyed policy.patterns := by
  intro pattern hmem
  refine ⟨keyed_iff.mpr fun pair hpair => ?_, hdefinable.2 pattern hmem⟩
  exact ne_empty_of_isPolicyKey
    (hdefinable.1 pair.1 (List.mem_flatMap.mpr ⟨pattern, hmem, List.mem_map_of_mem hpair⟩))

end Policy

/-- What is wrong with a policy that cannot be defined. -/
inductive PolicyError where
  /-- The policy names this key, and a policy may not name it. -/
  | key (key : Key)
  /-- A pattern of the policy gives this key twice. -/
  | twice (key : Key)
  deriving DecidableEq, Repr

-- Whether two outcomes of a definition are the same can be computed: two
-- policies, two errors, or a policy and an error.
deriving instance DecidableEq for Policy

namespace PolicyError

/--
**An error is true of a policy.** `key` is true when the policy names the
key that the error names, and a policy may not name it. `twice` is true
when some pattern of the policy gives the key that the error names more
than once.
-/
def Holds (policy : Policy) : PolicyError → Prop
  | .key named => named ∈ policy.keys ∧ isPolicyKey named = false
  | .twice named => ∃ pattern ∈ policy.patterns, 1 < (Pattern.keys pattern).count named

end PolicyError

/-- The first key that a pattern of a list gives twice, where one does. -/
def firstTwice (patterns : List Pattern) : Option Key :=
  patterns.findSome? fun pattern => firstRepeated (Pattern.keys pattern)

/-- No pattern of a list gives a key twice exactly when there is no first
such key. -/
theorem firstTwice_eq_none_iff {patterns : List Pattern} :
    firstTwice patterns = none ↔ ∀ pattern ∈ patterns, (Pattern.keys pattern).Nodup := by
  simp [firstTwice, List.findSome?_eq_none_iff, firstRepeated_eq_none_iff]

/-- The first key that a pattern gives twice is given more than once by
some pattern of the list. -/
theorem count_of_firstTwice {patterns : List Pattern} {key : Key}
    (h : firstTwice patterns = some key) :
    ∃ pattern ∈ patterns, 1 < (Pattern.keys pattern).count key := by
  obtain ⟨pattern, hmem, hfirst⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨pattern, hmem, count_of_firstRepeated hfirst⟩

namespace Policy

variable {policy : Policy}

/--
**A policy as it is defined.** The policy itself when it can be defined:
when it is well formed and gives each key once. Otherwise an error: one
that names a key the policy names and that a policy may not name, or one
that names a key that a pattern of the policy gives twice.

Which error an implementation reports, when several are true, is not
fixed. Any error that is true of the policy (`PolicyError.Holds`) is a
right one.
-/
def define (policy : Policy) : Except PolicyError Policy :=
  match policy.keys.find? (fun key => !isPolicyKey key) with
  | some key => .error (.key key)
  | none =>
    match firstTwice policy.patterns with
    | some key => .error (.twice key)
    | none => .ok policy

/--
**A policy is given back exactly when it can be defined**, and what is
given back is the policy as it was written.
-/
theorem define_eq_ok_iff {other : Policy} :
    policy.define = .ok other ↔ policy.Definable ∧ other = policy := by
  unfold define
  cases hfind : policy.keys.find? (fun key => !isPolicyKey key) with
  | some key =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hboth
    have hbad : isPolicyKey key = false := by simpa using List.find?_some hfind
    rw [hboth.1 key (List.mem_of_find?_eq_some hfind)] at hbad
    cases hbad
  | none =>
    have hwell : policy.WellFormed := fun key hkey => by
      simpa using List.find?_eq_none.mp hfind key hkey
    cases htwice : firstTwice policy.patterns with
    | some key =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hboth
      rw [firstTwice_eq_none_iff.mpr hboth.2] at htwice
      cases htwice
    | none =>
      have honce : policy.KeyedOnce := firstTwice_eq_none_iff.mp htwice
      constructor
      · intro hok
        cases hok
        exact ⟨⟨hwell, honce⟩, rfl⟩
      · rintro ⟨_, rfl⟩
        rfl

/-- **A policy that can be defined is given back as it was written.** -/
theorem define_of_definable (hdefinable : policy.Definable) : policy.define = .ok policy :=
  define_eq_ok_iff.mpr ⟨hdefinable, rfl⟩

/--
**An error of the definition is true of the policy.** The key it names is
one the policy names and a policy may not name, or one that a pattern of
the policy gives twice.
-/
theorem holds_of_define {error : PolicyError} (h : policy.define = .error error) :
    error.Holds policy := by
  unfold define at h
  cases hfind : policy.keys.find? (fun key => !isPolicyKey key) with
  | some key =>
    rw [hfind] at h
    cases h
    exact ⟨List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩
  | none =>
    rw [hfind] at h
    cases htwice : firstTwice policy.patterns with
    | some key =>
      rw [htwice] at h
      cases h
      exact count_of_firstTwice htwice
    | none =>
      rw [htwice] at h
      cases h

/--
**There is an error to raise exactly when a policy cannot be defined.**
Some error is true of a policy exactly when the policy is not well formed,
or does not give each key once.
-/
theorem exists_holds_iff_not_definable :
    (∃ error : PolicyError, error.Holds policy) ↔ ¬ policy.Definable := by
  constructor
  · rintro ⟨error, hholds⟩ ⟨hwell, honce⟩
    cases error with
    | key key =>
      have hbad := hholds.2
      rw [hwell key hholds.1] at hbad
      cases hbad
    | twice key =>
      obtain ⟨pattern, hmem, hcount⟩ := hholds
      have hle := List.nodup_iff_count.mp (honce pattern hmem) key
      omega
  · intro hnot
    cases hdefine : policy.define with
    | ok _ => exact absurd (define_eq_ok_iff.mp hdefine).1 hnot
    | error error => exact ⟨error, holds_of_define hdefine⟩

end Policy

end SenecaAccess
