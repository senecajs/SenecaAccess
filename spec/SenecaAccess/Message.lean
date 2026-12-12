import SenecaAccess.Entity

/-!
# Messages that name no entity

Many messages are about no entity: one that asks a service to do
something, with nothing loaded from a store. Such a message is checked by
the rule itself. Its facts are the message, the system values that the core
filled and the actor's record. They are gathered into one query as they
are for an entity (`gather`), with no fact about an entity among them
(`gatherMessage`). The policy is then asked about that query as the policy
is written (`Policy.Allows`). That is the message check
(`Policy.AllowsMessage`).

The query that the policy is asked about is the gathered one, and not the
message as it was sent. A key with a mark is read from the facts about the
request, whatever the sender wrote under it. Only for a policy that names
no marked key is the message check the rule on the message itself
(`Policy.allowsMessage_iff_allows_of_message_keys`).

The message decides which check it gets: whether it asks for an operation
on an entity. What was passed with it, and what the store found, do not. A
message that asks for an operation on an entity is checked with each
entity, as the module `SenecaAccess.Entity` says, and never in this way.
Checked in this way it would escape every exclusion on a fact about the
entity, on a named record and on a derived value.

The entity check asks the policy differently in one respect. There, a pair
of an exclusion whose fact was left out counts as met (`Policy.asked`).
Here it does not. A pair of an exclusion is met only where the fact is
there and is what the pair asks for. So an exclusion that tests a system
value which the core did not fill does not apply, and the message passes
where the policy that the exclusion is around allows it
(`Policy.allowsMessage_excluding_of_unfilled`).

So a fact that is left out can help a message, where it can never help a
request on an entity (`Policy.AllowsEntity.supply`). An exclusion on a
system value keeps a message out only where the core fills that value.

Three things are stated here.

* The message check allows everything that the entity check allows with
  no entity (`Policy.AllowsEntity.allowsMessage`). The two agree where
  nothing that an exclusion tests was left out
  (`Policy.allowsMessage_iff_allowsEntity`), and so for every policy that
  has no exclusion.
* No fact about an entity is read. A field of an entity, a field of a
  named record other than the actor's, and a derived value have no value
  for a message (`gatherMessage_markField`, `gatherMessage_markRecordField`,
  `gatherMessage_of_derived`). A pattern that tests one matches no
  message: in a grant it gives nothing, and in an exclusion it takes
  nothing away.
* The check as an implementation makes it tests the names of the fields of
  the actor's record first, as the entity check does, and gives the same
  error for a wrong one (`Policy.checkMessage`).
-/

namespace SenecaAccess

open Patrun

/--
**The query for the check of a message that names no entity**, gathered
from the message and the facts about the request: the system values and
the actor's record. It is the query that is gathered for an entity
(`gather`), with no fact about an entity.
-/
def gatherMessage (message actor : Query) : Query :=
  gather message actor (queryOf [])

variable {message actor : Query}

/-- A key with no mark is read from the message. -/
theorem gatherMessage_of_message {key : Key} (hsource : sourceOf key = .message) :
    gatherMessage message actor key = message key :=
  gather_of_message hsource

/-- A key marked `@` is read from the facts about the request, where the
actor's record is. No entity gives it a value. -/
theorem gatherMessage_of_stored {key : Key} (hsource : sourceOf key = .stored) :
    gatherMessage message actor key = actor key := by
  rw [gatherMessage, gather_of_stored hsource]
  exact Option.or_none

/-- **A derived value has no value for a message.** A derived value is
worked out for an entity, and a message names none. -/
theorem gatherMessage_of_derived {key : Key} (hsource : sourceOf key = .derived) :
    gatherMessage message actor key = none := by
  rw [gatherMessage, gather_of_derived hsource]
  rfl

/-- A key marked `$` is read from the system values, which come with the
facts about the request. -/
theorem gatherMessage_of_system {key : Key} (hsource : sourceOf key = .system) :
    gatherMessage message actor key = actor key :=
  gather_of_system hsource

/--
**A message cannot state a fact.** The value of a marked key is the same
whatever the message holds, under that key or any other.
-/
theorem gatherMessage_congr_message {key : Key} (other : Query)
    (hmarked : sourceOf key ≠ .message) :
    gatherMessage message actor key = gatherMessage other actor key :=
  gather_congr_message other hmarked

/-! ## What the check reads of what it is passed

The core fills the system values, and the calling code passes the fields of
the actor's record. Nothing else is passed for a message that names no
entity.
-/

section Passed

variable {system actorFields : List (String × Value)}

/-- With no entity there are no facts about one. -/
theorem checkedFacts_nil : checkedFacts [] [] [] = [] := rfl

/-- **A system value is read as the core filled it**, whatever the message
and the actor's record hold. -/
theorem gatherMessage_markSystem (name : String) :
    gatherMessage message (queryOf (requestFacts system actorFields)) (markSystem name) =
      queryOf system name :=
  gather_markSystem name

/-- **A field of the actor is read as the actor's record has it.** -/
theorem gatherMessage_markRecordField_actor (field : String) :
    gatherMessage message (queryOf (requestFacts system actorFields))
        (markRecordField "actor" field) =
      queryOf actorFields field := by
  have h := gather_markRecordField_actor (message := message) (system := system)
    (actorFields := actorFields) (fields := []) (records := []) (derived := []) field
    (fun _ hmem => nomatch hmem) (fun _ hmem => nomatch hmem) (fun _ hmem => nomatch hmem)
  rwa [checkedFacts_nil] at h

/-- **A field of an entity has no value for a message.** A pattern that
tests one matches no message. -/
theorem gatherMessage_markField {field : String} (hfield : isFieldName field = true) :
    gatherMessage message (queryOf (requestFacts system actorFields)) (markField field) =
      none := by
  have h := gather_markField (message := message) (system := system)
    (actorFields := actorFields) (fields := []) (records := []) (derived := []) hfield
  rwa [checkedFacts_nil] at h

/-- **A field of a named record other than the actor's has no value for a
message**, and nor has the key that says the record was passed, which is
the key of the field with the empty name. A record is passed with an
entity, and a message names none. -/
theorem gatherMessage_markRecordField {record : String} (field : String)
    (hrecord : isFieldName record = true) (hother : record ≠ "actor") :
    gatherMessage message (queryOf (requestFacts system actorFields))
        (markRecordField record field) =
      none := by
  have h := gather_markRecordField_of_not_passed (message := message) (system := system)
    (actorFields := actorFields) (fields := []) (records := []) (derived := []) field
    (fun _ hmem => nomatch hmem) (fun _ hmem => nomatch hmem) hrecord hother
    (fun _ hmem => nomatch hmem)
  rwa [checkedFacts_nil] at h

/-- With no entity, the names are as the grammar says exactly when each
field of the actor's record has a field name. -/
theorem wellNamed_nil_iff :
    WellNamed actorFields [] [] [] ↔ ∀ pair ∈ actorFields, isFieldName pair.1 = true := by
  simp [WellNamed]

end Passed

/-- A pattern that tests a key with no value in a query does not match the
query. Every pair of a pattern asks that its key has a value, the star
too. -/
theorem not_matches_of_eq_none {pattern : Pattern} {query : Query} {pair : Key × Value}
    (hpair : pair ∈ pattern) (hnone : query pair.1 = none) : ¬ Matches pattern query := by
  intro hmatch
  obtain ⟨found, hfound, _⟩ := hmatch pair hpair
  rw [hnone] at hfound
  cases hfound

namespace Policy

variable {policy first second base : Policy} {permission excluded : Permission}

/--
**The message check.** A policy allows a message that names no entity, for
a given actor, when it allows, as it is written, the query gathered from
the message and the facts about the request.
-/
def AllowsMessage (policy : Policy) (message actor : Query) : Prop :=
  policy.Allows (gatherMessage message actor)

/-- Whether a policy allows a message can be computed. -/
instance decidableAllowsMessage (policy : Policy) (message actor : Query) :
    Decidable (policy.AllowsMessage message actor) :=
  inferInstanceAs (Decidable (policy.Allows (gatherMessage message actor)))

/-- **A single grant is the core rule.** With one grant and nothing else,
a message is allowed exactly when the permission permits the gathered
query. -/
theorem allowsMessage_grant :
    (grant permission).AllowsMessage message actor ↔
      permission.Permits (gatherMessage message actor) :=
  Iff.rfl

/-- A union allows a message when either side does. -/
theorem allowsMessage_union :
    (first.union second).AllowsMessage message actor ↔
      first.AllowsMessage message actor ∨ second.AllowsMessage message actor :=
  Iff.rfl

/--
**An exclusion is asked as it is written.** A message is allowed when the
base allows it and the excluded permission does not permit the gathered
query. No pair of the exclusion is taken as met for a fact that is not
there.
-/
theorem allowsMessage_excluding :
    (base.excluding excluded).AllowsMessage message actor ↔
      base.AllowsMessage message actor ∧ ¬ excluded.Permits (gatherMessage message actor) :=
  Iff.rfl

/-- **A merge allows a message that any one part allows.** -/
theorem allowsMessage_merge {policies : List Policy} :
    (merge policies).AllowsMessage message actor ↔
      ∃ policy ∈ policies, policy.AllowsMessage message actor :=
  allows_merge

/--
**The message check as a flat list of clauses.** A message is allowed
exactly when some clause of the policy grants the gathered query and does
not exclude it.
-/
theorem allowsMessage_iff_clauses :
    policy.AllowsMessage message actor ↔
      ∃ clause ∈ policy.clauses,
        clause.1.Permits (gatherMessage message actor) ∧
          ¬ clause.2.Permits (gatherMessage message actor) :=
  allows_iff_clauses

/-- **Default deny.** A policy that grants no pattern allows no message. -/
theorem not_allowsMessage_of_grants_eq_nil (hnone : policy.grants = []) :
    ¬ policy.AllowsMessage message actor :=
  not_allows_of_grants_eq_nil hnone

/--
**A message cannot state a fact.** Two messages that agree on every key
with no mark get the same answer. Whatever a message holds under a key
marked `@`, `%` or `$` changes nothing.
-/
theorem allowsMessage_congr_message {other : Query}
    (hagree : ∀ key, sourceOf key = .message → message key = other key) :
    policy.AllowsMessage message actor ↔ policy.AllowsMessage other actor := by
  unfold AllowsMessage gatherMessage
  rw [gather_eq_of_message_agree hagree]

/--
**For a policy that names only keys of the message, the message check is
the rule on the message itself.** Where no key that the policy names has a
mark, no fact about the request is read. The message is then allowed
exactly when the policy allows it as a query. For any other policy the two
can differ, and the message check is the one that is made: a sender can
write a marked key in a message, and the rule on the message itself would
read it.
-/
theorem allowsMessage_iff_allows_of_message_keys
    (hkeys : ∀ key ∈ policy.keys, sourceOf key = .message) :
    policy.AllowsMessage message actor ↔ policy.Allows message :=
  allows_congr fun pattern hpattern =>
    matches_congr fun key hkey =>
      gatherMessage_of_message (hkeys key (List.mem_flatMap.mpr ⟨pattern, hpattern, hkey⟩))

/-! ## The message check and the entity check -/

/--
**The message check allows whatever the entity check allows with no
entity.** The entity check counts a fact that was left out as met in an
exclusion, and the message check does not. So the entity check can only
refuse more.
-/
theorem AllowsEntity.allowsMessage (h : policy.AllowsEntity message actor (queryOf [])) :
    policy.AllowsMessage message actor :=
  h.allows

/--
**Where nothing that an exclusion tests was left out, the two checks
agree.** A message is then allowed exactly when the entity check allows it
with no entity.
-/
theorem allowsMessage_iff_allowsEntity
    (hpresent : ∀ pattern ∈ policy.exclusions, ∀ pair ∈ pattern,
      leftOut (gatherMessage message actor) pair.1 = false) :
    policy.AllowsMessage message actor ↔ policy.AllowsEntity message actor (queryOf []) :=
  (allowsEntity_iff_allows hpresent).symm

/-- **For a policy with no exclusion, the two checks agree.** -/
theorem allowsMessage_iff_allowsEntity_of_exclusions_eq_nil (hnone : policy.exclusions = []) :
    policy.AllowsMessage message actor ↔ policy.AllowsEntity message actor (queryOf []) :=
  allowsMessage_iff_allowsEntity fun pattern hmem => by
    rw [hnone] at hmem
    nomatch hmem

/-! ## An exclusion that tests a fact which is not there -/

/--
**An exclusion that tests a missing fact does not apply to a message.**
Suppose each pattern of an exclusion tests some key that has no value in
the gathered query. Then the exclusion takes nothing away: the message is
allowed exactly when the base allows it.
-/
theorem allowsMessage_excluding_of_missing
    (hmissing : ∀ pattern ∈ excluded, ∃ pair ∈ pattern,
      gatherMessage message actor pair.1 = none) :
    (base.excluding excluded).AllowsMessage message actor ↔
      base.AllowsMessage message actor := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun hexcluded => ?_⟩⟩
  obtain ⟨pattern, hmem, hmatch⟩ := Permission.permits_iff.mp hexcluded
  obtain ⟨pair, hpair, hnone⟩ := hmissing pattern hmem
  exact not_matches_of_eq_none hpair hnone hmatch

/--
**A system value that the core did not fill excludes no message.** An
exclusion each of whose patterns tests a `$` key that was not filled does
not apply. Here the message check and the entity check part. For an
entity that pair counts as met (`leftOut_of_system`), and the exclusion
applies wherever the rest of its pattern matches.
-/
theorem allowsMessage_excluding_of_unfilled
    (hunfilled : ∀ pattern ∈ excluded, ∃ pair ∈ pattern,
      sourceOf pair.1 = .system ∧ actor pair.1 = none) :
    (base.excluding excluded).AllowsMessage message actor ↔
      base.AllowsMessage message actor :=
  allowsMessage_excluding_of_missing fun pattern hmem =>
    let ⟨pair, hpair, hsource, hnone⟩ := hunfilled pattern hmem
    ⟨pair, hpair, (gatherMessage_of_system hsource).trans hnone⟩

/--
**An exclusion that tests a derived value excludes no message.** No
derived value is passed for a message, so no pattern that tests one
matches.
-/
theorem allowsMessage_excluding_of_derived
    (hderived : ∀ pattern ∈ excluded, ∃ pair ∈ pattern, sourceOf pair.1 = .derived) :
    (base.excluding excluded).AllowsMessage message actor ↔
      base.AllowsMessage message actor :=
  allowsMessage_excluding_of_missing fun pattern hmem =>
    let ⟨pair, hpair, hsource⟩ := hderived pattern hmem
    ⟨pair, hpair, gatherMessage_of_derived hsource⟩

/-! ## The check, from what is passed

The message check as an implementation makes it. The core fills the system
values, and the calling code passes the fields of the actor's record. The
names of those fields are checked first, as they are for an entity. Where
one is not a field name the check gives no answer: it fails with the error
that names it. The names of the system values are not checked, as the core
fills them.
-/

/--
**The message check, from what is passed.** An error when a field of the
actor's record has a name that is not a field name (`checkNames`), and
otherwise the answer of the message check on the facts as the core writes
them.
-/
def checkMessage (policy : Policy) (message : Query) (system actorFields : List (String × Value)) :
    Except NameError Bool :=
  match checkNames actorFields [] [] [] with
  | .error error => .error error
  | .ok _ => .ok (decide (policy.AllowsMessage message (queryOf (requestFacts system actorFields))))

section CheckMessage

variable {system actorFields : List (String × Value)}

/--
**The message check answers exactly when each field of the actor's record
has a field name**, and its answer is then the message check on the facts
as the core writes them.
-/
theorem checkMessage_eq_ok_iff {answer : Bool} :
    policy.checkMessage message system actorFields = .ok answer ↔
      (∀ pair ∈ actorFields, isFieldName pair.1 = true) ∧
        (answer = true ↔
          policy.AllowsMessage message (queryOf (requestFacts system actorFields))) := by
  rw [← wellNamed_nil_iff]
  unfold checkMessage
  cases hnames : checkNames actorFields [] [] [] with
  | error error =>
    have hnot : ¬ WellNamed actorFields [] [] [] := fun hwell => by
      rw [checkNames_eq_ok_iff.mpr hwell] at hnames
      cases hnames
    simp only [reduceCtorEq, false_iff]
    exact fun hboth => hnot hboth.1
  | ok _ =>
    have hwell : WellNamed actorFields [] [] [] := checkNames_eq_ok_iff.mp hnames
    cases answer <;> simp [hwell]

/-- **With names as the grammar says, the message check answers.** -/
theorem checkMessage_of_wellNamed (hwell : ∀ pair ∈ actorFields, isFieldName pair.1 = true) :
    policy.checkMessage message system actorFields =
      .ok (decide (policy.AllowsMessage message (queryOf (requestFacts system actorFields)))) := by
  unfold checkMessage
  rw [checkNames_eq_ok_iff.mpr (wellNamed_nil_iff.mpr hwell)]

/--
**An error of the message check names a field of the actor's record**
whose name is not a field name. No other name is passed for a message.
-/
theorem holds_of_checkMessage {error : NameError}
    (h : policy.checkMessage message system actorFields = .error error) :
    ∃ name, error = .actorField name ∧
      name ∈ actorFields.map (·.1) ∧ isFieldName name = false := by
  unfold checkMessage at h
  cases hnames : checkNames actorFields [] [] [] with
  | ok _ =>
    rw [hnames] at h
    cases h
  | error found =>
    rw [hnames] at h
    cases h
    have hholds := holds_of_checkNames hnames
    cases error with
    | actorField name => exact ⟨name, rfl, hholds⟩
    | field name => exact absurd hholds.1 (by simp)
    | record name => exact absurd hholds.1 (by simp)
    | twice name => exact absurd hholds (by simp [NameError.Holds])
    | actor => exact absurd hholds (by simp [NameError.Holds])
    | recordField record name =>
      obtain ⟨_, hmem, _⟩ := hholds
      nomatch hmem
    | derived name => exact absurd hholds.1 (by simp)

/--
**The names are checked as for an entity.** The message check gives an
error exactly when the entity check gives it with no entity, and the error
is the same.
-/
theorem checkMessage_eq_error_iff {error : NameError} :
    policy.checkMessage message system actorFields = .error error ↔
      policy.check message system actorFields [] [] [] = .error error := by
  unfold checkMessage check
  cases checkNames actorFields [] [] [] <;> simp

/--
**Where the entity check with no entity answers yes, so does the message
check.**
-/
theorem checkMessage_of_check
    (h : policy.check message system actorFields [] [] [] = .ok true) :
    policy.checkMessage message system actorFields = .ok true := by
  obtain ⟨hwell, hallows⟩ := check_eq_ok_iff.mp h
  have hentity : policy.AllowsEntity message (queryOf (requestFacts system actorFields))
      (queryOf []) := hallows.mp rfl
  exact checkMessage_eq_ok_iff.mpr
    ⟨wellNamed_nil_iff.mp hwell, fun _ => hentity.allowsMessage, fun _ => rfl⟩

/--
**Where nothing that an exclusion tests was left out, the message check is
the entity check with no entity**: the same answer, and the same error.
-/
theorem checkMessage_eq_check
    (hpresent : ∀ pattern ∈ policy.exclusions, ∀ pair ∈ pattern,
      leftOut (gatherMessage message (queryOf (requestFacts system actorFields))) pair.1 =
        false) :
    policy.checkMessage message system actorFields =
      policy.check message system actorFields [] [] [] := by
  unfold checkMessage check
  cases checkNames actorFields [] [] [] with
  | error error => rfl
  | ok _ =>
    simp only [checkedFacts_nil]
    exact congrArg Except.ok (decide_eq_decide.mpr (allowsMessage_iff_allowsEntity hpresent))

/--
**A system value that is not filled can let a message pass.** For every
system value there is a policy that can be defined, and a message that the
message check allows while the value is not filled, and refuses once it
is. No such case exists for an entity: there, leaving a system value out
never helps (`AllowsEntity.supply_system`).
-/
theorem checkMessage_unfilled_exists {name : String} (hname : isName name = true)
    (value : Value) :
    ∃ (policy : Policy) (message : Query),
      policy.Definable ∧
        policy.checkMessage message [] [] = .ok true ∧
          policy.checkMessage message [(name, value)] [] = .ok false := by
  have hnames : ∀ pair ∈ ([] : List (String × Value)), isFieldName pair.1 = true :=
    fun _ hmem => nomatch hmem
  refine ⟨(grant [[]]).excluding [[(markSystem name, value)]], queryOf [], ⟨?_, ?_⟩, ?_, ?_⟩
  · intro key hkey
    have hkey : key = markSystem name := by
      simpa [keys, patterns, Pattern.keys] using hkey
    rw [hkey]
    exact isPolicyKey_markSystem hname
  · intro pattern hmem
    have hcases : pattern = [] ∨ pattern = [(markSystem name, value)] := by
      simpa [patterns] using hmem
    rcases hcases with rfl | rfl
    · exact List.nodup_nil
    · exact List.pairwise_singleton _ _
  · refine checkMessage_eq_ok_iff.mpr ⟨hnames, fun _ => ⟨?_, ?_⟩, fun _ => rfl⟩
    · exact Permission.permits_of_empty_mem (List.mem_singleton.mpr rfl)
    · intro hexcluded
      obtain ⟨_, hget, _⟩ := matches_pair_iff.mp (Permission.permits_singleton.mp hexcluded)
      rw [gatherMessage_markSystem] at hget
      cases hget
  · refine checkMessage_eq_ok_iff.mpr ⟨hnames, fun h => (nomatch h), fun h => ?_⟩
    refine absurd (Permission.permits_singleton.mpr (matches_pair_iff.mpr ?_)) h.2
    refine ⟨value, ?_, .inr rfl⟩
    rw [gatherMessage_markSystem]
    simp [queryOf, List.lookup]

end CheckMessage

end Policy

end SenecaAccess
