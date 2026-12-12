import SenecaAccess.Entity
import SenecaAccess.Message
import SenecaAccess.Expressiveness
import SenecaAccess.Join

/-!
# Worked examples: entities, and a message that names none

Notes are entities with an `id`, an `owner` and an `org`. The message, the
facts about the actor and the facts about each entity are written as
queries with patrun's `queryOf`. A fact is written under its marked key, as
the core writes it (see the module `SenecaAccess.Key`): `@owner` is the
field `owner` of the note, `@actor.user` is the field `user` of the record
named `actor`, and `$sign_in` is a system value. A record passed with a
note has the key that says it was passed, as `@org.` is for the record
`org`, and then its fields. A value keeps its type, so a field that is yes
or no is the boolean `true` or `false`. Each example is a proof by
`decide`, so the build fails if any of them is false.
-/

namespace SenecaAccess.EntityExamples

open Patrun

/-! ## Messages, actor and entities -/

/-- The message that reads a note. -/
def reading := queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note")]

/-- The message that saves a note. -/
def saving := queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")]

/-- The message that removes a note. -/
def removing := queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]

/-- What is known about the actor: the record named `actor`. -/
def alice := queryOf [("@actor.user", "alice")]

/-- A note alice owns. -/
def own := queryOf [("@id", "n1"), ("@owner", "alice"), ("@org", "acme")]

/-- A note in alice's organisation that bob owns. -/
def colleague := queryOf [("@id", "n2"), ("@owner", "bob"), ("@org", "acme")]

/-- A note in another organisation. -/
def outside := queryOf [("@id", "n3"), ("@owner", "carol"), ("@org", "zeta")]

/-- The ids of a list of entities. A query is a function, so a list of
entities is compared by the ids of its entities. -/
def ids (entities : List Query) : List (Option Value) :=
  entities.map (· "@id")

/--
Alice's permission.

* She may read any note in the organisation `acme`.
* She may save a note she owns.
-/
def permission : Permission :=
  [ [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")],
    [("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@owner", "alice")] ]

/-- Alice's policy: a grant of that permission, and nothing more. -/
def policy : Policy := .grant permission

/-! ## The keys -/

-- The mark of a key says which source it is read from.
example : sourceOf "cmd" = .message := by decide
example : sourceOf "@owner" = .stored := by decide
example : sourceOf "@actor.user" = .stored := by decide
example : sourceOf "%member" = .derived := by decide
example : sourceOf "$sign_in" = .system := by decide

-- The core writes each key from the names the calling code passes.
example : entityFacts [("owner", "alice"), ("version", 3)] =
    ([("@owner", "alice"), ("@version", 3)] : List (Key × Value)) := by decide
example : recordFacts "actor" [("two_factor", true)] =
    ([("@actor.two_factor", true)] : List (Key × Value)) := by decide
example : derivedFacts [("member", true)] = ([("%member", true)] : List (Key × Value)) := by
  decide

example : systemFacts [("sign_in", "sso")] = ([("$sign_in", "sso")] : List (Key × Value)) := by
  decide

-- All that is passed for one check. For the request: the system values, which the core
-- fills, and the fields of the actor's record. For the entity: its own fields, each
-- other record under its name, and the values derived for this check. For each record
-- the core writes the key that says the record was passed, and then its fields.
example : actorFacts [("user", "alice")] = ([("@actor.user", "alice")] : List (Key × Value)) := by
  decide
example : requestFacts [("sign_in", "sso")] [("user", "alice")] =
    ([("$sign_in", "sso"), ("@actor.user", "alice")] : List (Key × Value)) := by decide
example : checkedFacts [("owner", "bob"), ("org", "acme")] [("org", [("plan", "team")])]
      [("member", true)] =
    ([("@owner", "bob"), ("@org", "acme"), ("@org.", true), ("@org.plan", "team"),
        ("%member", true)] :
      List (Key × Value)) := by decide

-- A record with no fields is still said to be passed.
example : checkedFacts [("owner", "bob")] [("org", [])] [] =
    ([("@owner", "bob"), ("@org.", true)] : List (Key × Value)) := by decide
example : markRecord "org" = "@org." := by decide

-- Every key alice's policy names is one a policy may name.
example : policy.WellFormed := by decide

-- A key with a capital letter is not a key of an access pattern, so no policy may name
-- it. Nor may a policy name a stored key with two namespaces, nor the key that says a
-- record was passed.
example : ¬ (Policy.grant [[("userId", "u1")]]).WellFormed := by decide
example : ¬ (Policy.grant [[("@org.owner.name", "x")]]).WellFormed := by decide
example : ¬ (Policy.grant [[("@org.", true)]]).WellFormed := by decide

-- A policy may name a system value.
example : (Policy.grant [[("$sign_in", "sso")]]).WellFormed := by decide

-- So a policy is checked when it is defined. One that can be defined is given back as
-- it was written: it is well formed, and each of its patterns gives each key once.
example : policy.define = .ok policy := by decide
example : (Policy.grant [[("$sign_in", "sso")]]).define =
    .ok (Policy.grant [[("$sign_in", "sso")]]) := by decide

-- A policy that is not well formed is refused, with an error that names a key a policy
-- may not name. One that names `@org.` would test whether the record `org` was passed.
example : (Policy.grant [[("@org.", true)]]).define = .error (.key "@org.") := by decide
example : (Policy.grant [[("@org", "acme")], [("userId", "u1")]]).define =
    .error (.key "userId") := by decide
example : ((Policy.grant [[("@owner", "alice")]]).excluding
    [[("@org.owner.name", "x")]]).define = .error (.key "@org.owner.name") := by decide

-- A pattern gives each key once. A policy with a pattern that gives one key twice is
-- refused, with an error that names the key: whether the two values differ, are the
-- same, or one is the star, and in a grant or in an exclusion.
example : policy.Definable := by decide
example : (Policy.grant [[("@org", "acme"), ("@org", "zeta")]]).define =
    .error (.twice "@org") := by decide
example : (Policy.grant [[("cmd", "load"), ("name", "note"), ("cmd", "load")]]).define =
    .error (.twice "cmd") := by decide
example : ((Policy.grant [[("@owner", "alice")]]).excluding
    [[("@state", "*"), ("@state", "closed")]]).define = .error (.twice "@state") := by decide

-- The entity check would ask such an exclusion in a way of its own. No query matches a
-- pattern that asks one key for two values, so by the rule the exclusion below takes
-- nothing away. But a pair whose key was left out counts as met. Where `%checked` was
-- not worked out, both pairs count as met, and the exclusion applies. Where it was
-- worked out, whatever its value, the exclusion does not apply. The policy is refused
-- when it is defined. A policy that must refuse where a value was left out asks in a
-- grant, with the star, that the value is there, as `secureStar` does below.
example : (policy.excluding [[("%checked", true), ("%checked", false)]]).define =
    .error (.twice "%checked") := by decide
example : (policy.excluding [[("%checked", true), ("%checked", false)]]).Allows
    (gather reading alice own) := by decide
example : ¬ (policy.excluding [[("%checked", true), ("%checked", false)]]).AllowsEntity
    reading alice own := by decide
example : (policy.excluding [[("%checked", true), ("%checked", false)]]).AllowsEntity
    reading alice (queryOf [("@org", "acme"), ("%checked", false)]) := by decide

-- Two patterns are put together as one, which gives each key once where the first
-- pattern does. A value takes the place of the star, and a pair that both give is kept
-- once. The keys of the first pattern come first, in their order. Two values for one key
-- give nothing, as no query matches both.
example : joinPattern [("cmd", "load"), ("@org", "*")] [("@org", "acme"), ("cmd", "load")] =
    some ([("cmd", "load"), ("@org", "acme")] : Pattern) := by decide
example : joinPattern [("cmd", "load")] [("@org", "acme"), ("$sign_in", "*")] =
    some ([("cmd", "load"), ("@org", "acme"), ("$sign_in", "*")] : Pattern) := by decide
example : joinPattern [("cmd", "load"), ("@org", "acme")] [("@org", "zeta")] = none := by
  decide

-- A second pattern that gives a key twice is put in so that the key is given once. A
-- first pattern that gives a key twice keeps it twice. So the first is to give each key
-- once, as a pattern of a policy that can be defined does.
example : joinPattern [("cmd", "load")] [("@org", "*"), ("@org", "acme")] =
    some ([("cmd", "load"), ("@org", "acme")] : Pattern) := by decide
example : joinPattern [("@org", "*"), ("@org", "*")] [("@org", "acme")] =
    some ([("@org", "acme"), ("@org", "acme")] : Pattern) := by decide
example : joinPattern [("@org", "acme"), ("@org", "zeta")] [("cmd", "load")] =
    some ([("@org", "acme"), ("@org", "zeta"), ("cmd", "load")] : Pattern) := by decide

-- The grammar of a key allows more than a policy may name. A stored key is `@field` or
-- `@record.field` and nothing else: not two namespaces, and not a name that ends at
-- its `.`.
example : isAccessKey "@a.b.c" = true ∧ isPolicyKey "@a.b.c" = false := by decide
example : isAccessKey "@a." = true ∧ isPolicyKey "@a." = false := by decide

-- The record that a key reads a field of is what stands before the `.`.
example : recordOf "@org.plan" = some "org" := by decide
example : recordOf "@org." = some "org" := by decide
example : recordOf "@status" = none := by decide

-- A field name of an entity has no `.` and no capital letter.
example : isFieldName "two_factor" = true := by decide
example : isFieldName "org.plan" = false := by decide
example : isFieldName "ownerId" = false := by decide

-- This is why a field name has no `.`. A field of the entity named `org.plan` would be
-- written under the key of the field `plan` of the record named `org`, and a policy
-- could not tell the two apart.
example : markField "org.plan" = markRecordField "org" "plan" := by decide

-- The names one check is passed are as the grammar says when each field of the entity
-- has a field name, each record is passed under a field name, no two under one name,
-- and none is named `actor`; and when each field of the actor's record and of each
-- record has a field name, and each derived value's name is a name. That can be
-- computed from what is passed.
example : WellNamed [("user", "alice")] [("owner", "bob"), ("org", "acme")]
    [("org", [("plan", "team")])] [("member", true), ("team.lead", true)] := by
  decide
example : ¬ WellNamed [] [("org.plan", "team")] [] [] := by decide
example : ¬ WellNamed [] [] [("org", [("plan", "team")]), ("org", [("plan", "free")])] [] := by
  decide
example : ¬ WellNamed [] [] [("actor", [("two_factor", true)])] [] := by decide
example : ¬ WellNamed [("Suspended", true)] [] [] [] := by decide
example : ¬ WellNamed [] [] [("org", [("Plan", "team")])] [] := by decide
example : ¬ WellNamed [] [] [] [("Hold", true)] := by decide

-- What would go wrong where a name is not so. A field of the entity named
-- `org.two_factor` is read where the field `two_factor` of the record `org` is asked
-- for, and before it.
example : gather (queryOf []) (queryOf (actorFacts [("user", "alice")]))
    (queryOf (checkedFacts [("org.two_factor", false)] [("org", [("two_factor", true)])] []))
    "@org.two_factor" = some false := by decide

-- And a record named `actor` that is passed with the entity gives the actor a field
-- that the actor's own record does not have.
example : gather (queryOf []) (queryOf (actorFacts [("user", "alice")]))
    (queryOf (checkedFacts [("org", "acme")] [("actor", [("two_factor", true)])] []))
    "@actor.two_factor" = some true := by decide

-- So the names are checked before the facts are gathered. With names as the grammar
-- says there is no error.
example : checkNames [("user", "alice")] [("owner", "bob"), ("org", "acme")]
    [("org", [("plan", "team")])] [("member", true)] = .ok () := by decide

-- A wrong name gives an error that names it, and says what is wrong with it.
example : checkNames [] [("org.plan", "team")] [] [] = .error (.field "org.plan") := by decide
example : checkNames [] [] [("Org", [("plan", "team")])] [] = .error (.record "Org") := by
  decide
example : checkNames [] [] [("org", [("plan", "team")]), ("org", [("plan", "free")])] [] =
    .error (.twice "org") := by decide
example : checkNames [] [] [("actor", [("two_factor", true)])] [] = .error .actor := by decide
example : checkNames [("Suspended", true)] [] [] [] = .error (.actorField "Suspended") := by
  decide
example : checkNames [] [] [("org", [("plan", "team")]), ("team", [("Lead", "bob")])] [] =
    .error (.recordField "team" "Lead") := by decide
example : checkNames [] [] [] [("member", true), ("Hold", true)] = .error (.derived "Hold") := by
  decide
example : (NameError.twice "org").name = "org" ∧ NameError.actor.name = "actor" := by decide
example : (NameError.recordField "team" "Lead").name = "Lead" := by decide

-- The check then gives no answer. Alice's own note is allowed when it is passed with
-- names as the grammar says.
example : (Policy.grant [[("@org", "acme")]]).check (queryOf []) [] [("user", "alice")]
    [("owner", "alice"), ("org", "acme")] [] [] = .ok true := by decide
example : (Policy.grant [[("@org", "acme")]]).check (queryOf []) [] [("user", "alice")]
    [("owner", "alice"), ("org", "zeta")] [] [] = .ok false := by decide

-- With a wrong name it is neither allowed nor refused: the check fails with the error.
example : (Policy.grant [[("@org", "acme")]]).check (queryOf []) [] [("user", "alice")]
    [("owner", "alice"), ("org", "acme"), ("org.plan", "team")] [] [] =
    .error (.field "org.plan") := by decide
example : (Policy.grant [[("@org", "acme")]]).check (queryOf []) [] [("user", "alice")]
    [("owner", "alice"), ("org", "acme")] [("actor", [("two_factor", true)])] [] =
    .error .actor := by decide

-- The check tests the name of a field of a named record too. The field `plan` of the
-- record `org` is read under `@org.plan`. Passed as `Plan` it would be written under a
-- key that no well formed policy names, so the check gives an error that names it.
example : isPolicyKey (markRecordField "org" "Plan") = false := by decide
example : (Policy.grant [[("@org.plan", "team")]]).check (queryOf []) [] [("user", "alice")]
    [("owner", "alice")] [("org", [("plan", "team")])] [] = .ok true := by decide
example : (Policy.grant [[("@org.plan", "team")]]).check (queryOf []) [] [("user", "alice")]
    [("owner", "alice")] [("org", [("Plan", "team")])] [] =
    .error (.recordField "org" "Plan") := by decide

-- So does the name of a field of the actor's record.
example : ((Policy.grant [[("@owner", "alice")]]).excluding
    [[("@actor.suspended", true)]]).check (queryOf []) []
    [("user", "alice"), ("suspended", true)] [("owner", "alice")] [] [] = .ok false := by
  decide
example : ((Policy.grant [[("@owner", "alice")]]).excluding
    [[("@actor.suspended", true)]]).check (queryOf []) []
    [("user", "alice"), ("Suspended", true)] [("owner", "alice")] [] [] =
    .error (.actorField "Suspended") := by decide

-- And the name of a derived value.
example : ((Policy.grant [[("@owner", "alice")]]).excluding [[("%hold", true)]]).check
    (queryOf []) [] [("user", "alice")] [("owner", "alice")] [] [("hold", false)] =
    .ok true := by decide
example : ((Policy.grant [[("@owner", "alice")]]).excluding [[("%hold", true)]]).check
    (queryOf []) [] [("user", "alice")] [("owner", "alice")] [] [("Hold", false)] =
    .error (.derived "Hold") := by decide

-- The check does not test the names of the system values, which the core fills. One
-- under a name that is not as the grammar says is as one left out: an exclusion that
-- tests the value applies.
example : ((Policy.grant [[("@owner", "alice")]]).excluding [[("$sign_in", "password")]]).check
    (queryOf []) [("sign_in", "sso")] [("user", "alice")] [("owner", "alice")] [] [] =
    .ok true := by decide
example : ((Policy.grant [[("@owner", "alice")]]).excluding [[("$sign_in", "password")]]).check
    (queryOf []) [("Sign_in", "sso")] [("user", "alice")] [("owner", "alice")] [] [] =
    .ok false := by decide

-- The check is defined for every policy, whether it can be defined or not. A policy
-- that is not well formed can name the key that says a record was passed, and so test
-- whether it was. An implementation refuses such a policy when it is defined, and makes
-- no check with it.
example : (Policy.grant [[("@org.", true)]]).check (queryOf []) [] [] [] [("org", [])] [] =
    .ok true := by decide
example : (Policy.grant [[("@org.", true)]]).check (queryOf []) [] [] [] [] [] =
    .ok false := by decide

/-! ## Load: checked on the stored entity -/

example : policy.AllowsOperation reading alice (.load own) := by decide
example : policy.AllowsOperation reading alice (.load colleague) := by decide
example : ¬ policy.AllowsOperation reading alice (.load outside) := by decide

-- No pattern alice holds is for removing.
example : ¬ policy.AllowsOperation removing alice (.remove own) := by decide

/-! ## List: the entities the actor may load, and no others

Each note is checked under `reading`, the message that asks to load a note.
The message that asked for the list is not what is checked.
-/

example : ids (policy.visible reading alice [own, colleague, outside]) = ids [own, colleague] := by
  decide
example : policy.visible reading alice [outside] = [] := by decide

/-! ## Save: the stored entity and the new one must both be allowed -/

/-- Alice's own note with its organisation changed. -/
def ownMoved := queryOf [("@id", "n1"), ("@owner", "alice"), ("@org", "zeta")]

/-- Alice's own note handed to bob. -/
def ownGivenAway := queryOf [("@id", "n1"), ("@owner", "bob"), ("@org", "acme")]

/-- Bob's note rewritten to name alice as its owner. -/
def colleagueTaken := queryOf [("@id", "n2"), ("@owner", "alice"), ("@org", "acme")]

-- She may change a note she owns, while she still owns the result.
example : policy.AllowsOperation saving alice (.update own ownMoved) := by decide

-- Taking over: the new values name her as owner, but the stored note is bob's.
example : ¬ policy.AllowsOperation saving alice (.update colleague colleagueTaken) := by
  decide

-- Giving away: the stored note is hers, but the result would not be.
example : ¬ policy.AllowsOperation saving alice (.update own ownGivenAway) := by decide

-- Creating: only the new entity is checked.
example : policy.AllowsOperation saving alice (.create own) := by decide
example : ¬ policy.AllowsOperation saving alice (.create colleague) := by decide

/-! ## Exclusions: what a policy keeps out of reach -/

/-- A private note of bob's in alice's organisation. -/
def colleaguePrivate :=
  queryOf [("@id", "n4"), ("@owner", "bob"), ("@org", "acme"), ("@private", true)]

/-- A private note of alice's own. -/
def ownPrivate :=
  queryOf [("@id", "n5"), ("@owner", "alice"), ("@org", "acme"), ("@private", true)]

/--
Alice's policy once notes can be private.

* She may read any note in the organisation `acme`, apart from private notes.
* She may read and save a note she owns, private or not.
-/
def careful : Policy :=
  ((Policy.grant
        [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]]).excluding
      [[("@private", true)]]).union
    (.grant
      [ [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@owner", "alice")],
        [("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@owner", "alice")] ])

-- Bob's private note is out of reach. His other note is not.
example : careful.AllowsOperation reading alice (.load colleague) := by decide
example : ¬ careful.AllowsOperation reading alice (.load colleaguePrivate) := by decide

-- The exclusion is on the organisation grant alone. Her own private note is hers to read.
example : careful.AllowsOperation reading alice (.load ownPrivate) := by decide

-- A list leaves out what is excluded.
example : ids (careful.visible reading alice
      [own, colleague, colleaguePrivate, ownPrivate, outside]) =
    ids [own, colleague, ownPrivate] := by decide

/-- Alice's own note, locked. -/
def ownLocked :=
  queryOf [("@id", "n1"), ("@owner", "alice"), ("@org", "acme"), ("@locked", true)]

/-- The same policy under a rule for every part of it: a locked note is not saved. -/
def locking : Policy := careful.excluding [[("cmd", "save"), ("@locked", true)]]

-- The exclusion is for saving. She may still read a locked note.
example : locking.AllowsOperation reading alice (.load ownLocked) := by decide

-- She may not change a locked note, even to unlock it: the stored note is excluded.
example : ¬ locking.AllowsOperation saving alice (.update ownLocked own) := by decide

-- Nor may she lock a note by saving it: the note she would leave behind is excluded.
example : ¬ locking.AllowsOperation saving alice (.update own ownLocked) := by decide

example : careful.Definable := by decide
example : locking.Definable := by decide

/-! ## Exclusions with the star -/

/--
Alice's policy when a note that has the field `private` at all, whatever
its value, is out of a colleague's reach: the exclusion `@private: *`
refuses a note that has the field.
-/
def strict : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]]).excluding
    [[("@private", "*")]]

/-- A note of bob's whose field `private` is `false`. -/
def colleagueOpen :=
  queryOf [("@id", "n6"), ("@owner", "bob"), ("@org", "acme"), ("@private", false)]

-- Only a note with no `private` field is shown: the exclusion asks for its absence.
example : ids (strict.visible reading alice [colleague, colleaguePrivate, colleagueOpen]) =
    ids [colleague] := by decide

/-! ## Each source has its own keys -/

/-- A message with a key of its own that has the name of a field of the note. -/
def naming :=
  queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("private", false)]

-- The message's key `private` and the note's field `@private` are two keys. The
-- exclusion tests the field, so bob's private note stays out of reach.
example : ¬ careful.AllowsEntity naming alice colleaguePrivate := by decide
example : gather naming alice colleaguePrivate "@private" = some true := by decide
example : gather naming alice colleaguePrivate "private" = some false := by decide

/-- A message that writes facts under marked keys, as if it could state them. -/
def forging :=
  queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
    ("@private", false)]

-- A message cannot state a fact. What it holds under a marked key is never read: the
-- note of another organisation stays out of reach, and so does bob's private note.
example : ¬ policy.AllowsOperation forging alice (.load outside) := by decide
example : ¬ careful.AllowsEntity forging alice colleaguePrivate := by decide
example : gather forging alice outside "@org" = some "zeta" := by decide

/-- Alice's own note, passed with its fields under their bare names. -/
def unmarked := queryOf [("id", "n1"), ("owner", "alice"), ("org", "acme")]

-- A fact is read only under its mark. Fields passed with no mark are not facts, and
-- they are not read as keys of the message either.
example : ¬ policy.AllowsOperation reading alice (.load unmarked) := by decide
example : gather reading alice unmarked "org" = none := by decide

-- A key marked `$` is read from the system values, which the core fills and passes
-- with the facts about the actor. One written in the message, or among the facts about
-- the entity, is never read.
example : gather (queryOf [("$sign_in", "sso")]) alice (queryOf [("$sign_in", "sso")])
    "$sign_in" = none := by decide
example : gather reading (queryOf (requestFacts [("sign_in", "sso")] [("user", "alice")])) own
    "$sign_in" = some "sso" := by decide

-- No name the calling code passes gives a `$` key. A field of the actor's record that
-- is named like one is written under the record's name, and is not read as one.
example : actorFacts [("$sign_in", "sso")] =
    ([("@actor.$sign_in", "sso")] : List (Key × Value)) := by decide
example : gather reading (queryOf (requestFacts [] [("$sign_in", "sso")])) own "$sign_in" =
    none := by decide

/-! ## Named records -/

/-- What is known about alice once she has set up a second factor. -/
def aliceSecure := queryOf [("@actor.user", "alice"), ("@actor.two_factor", true)]

/--
A note of the organisation `acme`, passed with the record of that
organisation under the name `org`. The organisation asks for a second
factor. The note's own field `org` is the key `@org`, and the field
`two_factor` of the record is the key `@org.two_factor`: a field name has
no `.`, so the two never meet. The key `@org.` says that the record was
passed.
-/
def guarded :=
  queryOf [("@id", "n8"), ("@owner", "bob"), ("@org", "acme"), ("@org.", true),
    ("@org.two_factor", true)]

/-- A note passed with the record of an organisation that asks for no second factor. -/
def unguarded :=
  queryOf [("@id", "n7"), ("@owner", "bob"), ("@org", "acme"), ("@org.", true),
    ("@org.two_factor", false)]

/-- A note passed with the record of its organisation, where that record
has no `two_factor` field. -/
def unset := queryOf [("@id", "n12"), ("@owner", "bob"), ("@org", "acme"), ("@org.", true)]

/--
Alice's policy when an organisation can require a second factor. She may
read a note of `acme` when its organisation does not require one, or when
she has one.
-/
def secure : Policy :=
  ((Policy.grant
        [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]]).excluding
      [[("@org.two_factor", true)]]).union
    (.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
        ("@actor.two_factor", true)]])

-- Without a second factor alice reads the notes of an organisation that asks for none.
example : secure.AllowsEntity reading alice unguarded := by decide
example : ¬ secure.AllowsEntity reading alice guarded := by decide

-- With one she reads both.
example : secure.AllowsEntity reading aliceSecure guarded := by decide
example : secure.AllowsEntity reading aliceSecure unguarded := by decide

example : secure.Definable := by decide

-- The exclusions of the policy test one record, `org`. So a check is passed that record
-- with every note, with no fields where the note has no organisation.
example : secure.excludedRecords = ["org"] := by decide

-- A named record that is left out counts as met in an exclusion. `colleague` is a note
-- of `acme` passed with no record of its organisation. The exclusion has no
-- `@org.two_factor` to test, and nothing says that the record was passed, so the pair
-- counts as met and the exclusion applies: alice does not read the note without a
-- second factor. Leaving the record out does not help her.
example : gather reading alice colleague "@org.two_factor" = none := by decide
example : gather reading alice colleague "@org." = none := by decide
example : leftOut (gather reading alice colleague) "@org.two_factor" = true := by decide
example : ¬ secure.AllowsEntity reading alice colleague := by decide

-- With a second factor she reads it. That grant does not test the record.
example : secure.AllowsEntity reading aliceSecure colleague := by decide

-- A field that is missing from a record that was passed is not left out. The record
-- has no such field, and the exclusion does not apply.
example : leftOut (gather reading alice unset) "@org.two_factor" = false := by decide
example : secure.AllowsEntity reading alice unset := by decide

-- A record that does not exist is passed with no fields. A note that belongs to no
-- organisation is passed so, and the exclusion does not apply to it.
example : (Policy.grant [[("sys", "entity"), ("cmd", "load"), ("name", "note")]]).excluding
      [[("@org.two_factor", true)]] |>.AllowsEntity reading alice
    (queryOf (checkedFacts [("id", "n13"), ("owner", "bob")] [("org", [])] [])) := by decide

-- The same note with nothing passed for the organisation is refused.
example : ¬ ((Policy.grant [[("sys", "entity"), ("cmd", "load"), ("name", "note")]]).excluding
      [[("@org.two_factor", true)]] |>.AllowsEntity reading alice
    (queryOf (checkedFacts [("id", "n13"), ("owner", "bob")] [] []))) := by decide

-- A field of the note itself is never left out, and nor is a field of the actor's
-- record: both are always passed.
example : leftOut (gather reading alice colleague) "@private" = false := by decide
example : leftOut (gather reading alice colleague) "@actor.two_factor" = false := by decide

/--
The same rule with the test written as a grant on the safe value, where the
exclusion was. A grant that tests a field gives nothing when the field is
missing, so this policy refuses when the organisation's record is left out,
and also when the record is passed without the field.
-/
def secureGrant : Policy :=
  .grant
    [ [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
        ("@org.two_factor", false)],
      [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
        ("@actor.two_factor", true)] ]

-- It answers as `secure` does when the record is passed with `two_factor` as `true` or
-- `false`.
example : secureGrant.AllowsEntity reading alice unguarded := by decide
example : ¬ secureGrant.AllowsEntity reading alice guarded := by decide
example : secureGrant.AllowsEntity reading aliceSecure guarded := by decide

-- With the record left out it refuses, as `secure` does.
example : ¬ secureGrant.AllowsEntity reading alice colleague := by decide

-- With the record passed without the field it refuses, where `secure` allows.
example : ¬ secureGrant.AllowsEntity reading alice unset := by decide

example : secureGrant.Definable := by decide

/--
The same rule with the exclusion kept, and the grant asking with the star
that the organisation's `two_factor` has a value. This policy too refuses
when the record is passed without the field. It serves where the safe
values cannot be written out one by one.
-/
def secureStar : Policy :=
  ((Policy.grant
        [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
          ("@org.two_factor", "*")]]).excluding
      [[("@org.two_factor", true)]]).union
    (.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
        ("@actor.two_factor", true)]])

-- It answers as `secure` does when the record is passed.
example : secureStar.AllowsEntity reading alice unguarded := by decide
example : ¬ secureStar.AllowsEntity reading alice guarded := by decide
example : secureStar.AllowsEntity reading aliceSecure guarded := by decide

-- With the record left out it refuses, as `secure` does.
example : ¬ secureStar.AllowsEntity reading alice colleague := by decide

-- With the record passed without the field it refuses, where `secure` allows.
example : ¬ secureStar.AllowsEntity reading alice unset := by decide

example : secureStar.Definable := by decide

/-! ## System values -/

/--
Alice's policy when a note of `acme` is not read on a request that was
signed in with a password alone. `$sign_in` is a system value: the core
fills it for the request, and no calling code passes it.
-/
def signedIn : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]]).excluding
    [[("$sign_in", "password")]]

/-- What is known about alice on a request signed in by single sign-on. -/
def aliceSso := queryOf [("$sign_in", "sso"), ("@actor.user", "alice")]

/-- What is known about alice on a request signed in with a password. -/
def alicePassword := queryOf [("$sign_in", "password"), ("@actor.user", "alice")]

example : signedIn.AllowsEntity reading aliceSso colleague := by decide
example : ¬ signedIn.AllowsEntity reading alicePassword colleague := by decide

-- A system value that the core did not fill counts as met in an exclusion, as a
-- missing derived value does.
example : leftOut (gather reading alice colleague) "$sign_in" = true := by decide
example : ¬ signedIn.AllowsEntity reading alice colleague := by decide

-- A grant that tests a system value gives nothing when the value is missing.
example : ¬ (Policy.grant [[("cmd", "load"), ("$sign_in", "sso")]]).AllowsEntity reading alice
    colleague := by decide
example : (Policy.grant [[("cmd", "load"), ("$sign_in", "sso")]]).AllowsEntity reading aliceSso
    colleague := by decide

-- A message cannot state a system value, and nor can the facts about the entity.
example : ¬ signedIn.AllowsEntity
    (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("$sign_in", "sso")]) alice
    (queryOf [("@org", "acme"), ("$sign_in", "sso")]) := by decide

example : signedIn.Definable := by decide

/-! ## Derived values -/

/--
Alice's policy when the calling code derives two values for each check:
`%member`, whether she is a member of the team the note belongs to, and
`%hold`, whether the note is under a legal hold. She may read a note of a
team she is a member of, unless it is under a hold.
-/
def derived : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("%member", true)]]).excluding
    [[("%hold", true)]]

/-- A note of a team alice is in, not under a hold. Both values are derived. -/
def teamNote := queryOf [("@id", "n9"), ("@team", "t1"), ("%member", true), ("%hold", false)]

/-- A note of a team alice is not in. -/
def otherTeamNote :=
  queryOf [("@id", "n10"), ("@team", "t2"), ("%member", false), ("%hold", false)]

/-- A note of alice's team under a hold. -/
def heldNote := queryOf [("@id", "n11"), ("@team", "t1"), ("%member", true), ("%hold", true)]

/-- The first note with `%hold` left out. -/
def holdMissing := queryOf [("@id", "n9"), ("@team", "t1"), ("%member", true)]

/-- The first note with `%member` left out. -/
def memberMissing := queryOf [("@id", "n9"), ("@team", "t1"), ("%hold", false)]

example : derived.AllowsEntity reading alice teamNote := by decide
example : ¬ derived.AllowsEntity reading alice otherTeamNote := by decide
example : ¬ derived.AllowsEntity reading alice heldNote := by decide

-- A grant that tests a derived value gives nothing when the value is left out.
example : ¬ derived.AllowsEntity reading alice memberMissing := by decide

-- An exclusion that tests a derived value applies when the value is left out: a
-- missing value counts as met. So leaving a value out never helps a request on an
-- entity.
example : ¬ derived.AllowsEntity reading alice holdMissing := by decide

-- The policy as written, where a missing `%hold` does not meet the exclusion, would
-- allow it. The entity check asks the policy with that pair left out of the exclusion.
example : derived.Allows (gather reading alice holdMissing) := by decide

example : derived.Definable := by decide

-- A derived value is read from the facts about the entity, where the values derived
-- for the check are passed. One passed with the facts about the actor is not read.
example : gather reading (queryOf [("@actor.user", "alice"), ("%hold", false)]) holdMissing
    "%hold" = none := by decide
example : ¬ derived.AllowsEntity reading (queryOf [("@actor.user", "alice"), ("%hold", false)])
    holdMissing := by decide

/--
An exclusion that tests a derived value and a stored field together: a
note under a hold is out of reach while it is private.
-/
def heldPrivate : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("%member", true)]]).excluding
    [[("@private", true), ("%hold", true)]]

-- With `%hold` left out, that pair counts as met and the stored field decides.
example : ¬ heldPrivate.AllowsEntity reading alice
    (queryOf [("@private", true), ("%member", true)]) := by decide
example : heldPrivate.AllowsEntity reading alice
    (queryOf [("@private", false), ("%member", true)]) := by decide

-- A field that the note lacks does not count as met. The note is under a hold, and
-- with no `private` field the exclusion does not apply.
example : heldPrivate.AllowsEntity reading alice
    (queryOf [("%member", true), ("%hold", true)]) := by decide

/--
An exclusion that tests a derived value with the star. It applies when the
value is present, whatever it is, and when it is missing. So it refuses
every entity.
-/
def anyHold : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("%member", true)]]).excluding
    [[("%hold", "*")]]

example : ¬ anyHold.AllowsEntity reading alice teamNote := by decide
example : ¬ anyHold.AllowsEntity reading alice heldNote := by decide
example : ¬ anyHold.AllowsEntity reading alice holdMissing := by decide

/--
Exclusions at two depths: the policy `derived`, with its exclusion on
`%hold`, merged with alice's first policy, and all of it under an exclusion
on `%frozen`.
-/
def nested : Policy := (derived.union policy).excluding [[("%frozen", true)]]

/-- A note of alice's team, with every derived value that `nested` tests. -/
def clearNote :=
  queryOf [("@id", "n9"), ("@team", "t1"), ("%member", true), ("%hold", false),
    ("%frozen", false)]

example : nested.AllowsEntity reading alice clearNote := by decide

-- A missing derived value counts as met in an exclusion at any depth. With `%frozen`
-- left out the outer exclusion applies, and with `%hold` left out the inner one does.
example : ¬ nested.AllowsEntity reading alice teamNote := by decide
example : ¬ nested.AllowsEntity reading alice
    (queryOf [("@id", "n9"), ("@team", "t1"), ("%member", true), ("%frozen", false)]) := by
  decide

example : heldPrivate.Definable ∧ anyHold.Definable ∧ nested.Definable := by decide

/-! ## A message that names no entity

A message that asks for a report loads nothing from a store. It is checked
by the rule itself, on the message, the system values and the actor's
record (`Policy.AllowsMessage`, `Policy.checkMessage`). A pair of an
exclusion is met only by a fact that is there.

The message decides which check it gets. One that asks for an operation on
an entity, as `reading` does, is checked with the entity and never in this
way.
-/

/-- The message that asks for the monthly report. It names no entity. -/
def reporting := queryOf [("role", "report"), ("cmd", "monthly")]

/-- The staff may ask for a report, but not when they signed in with a
password. -/
def staffReports : Policy :=
  (Policy.grant [[("role", "report"), ("@actor.staff", true)]]).excluding
    [[("$sign_in", "password")]]

-- A member of staff who signed in by single sign-on may ask for the report.
example : staffReports.checkMessage reporting [("sign_in", "sso")] [("staff", true)] =
    .ok true := by decide

-- One who signed in with a password may not: the exclusion applies.
example : staffReports.checkMessage reporting [("sign_in", "password")] [("staff", true)] =
    .ok false := by decide

-- Someone who is not staff is granted nothing.
example : staffReports.checkMessage reporting [("sign_in", "sso")] [("staff", false)] =
    .ok false := by decide

-- Where the core filled no `$sign_in`, the exclusion does not apply, and the message
-- passes. Nothing is taken as met for a fact that is not there.
example : staffReports.checkMessage reporting [] [("staff", true)] = .ok true := by decide

-- The entity check counts that pair as met. The same request, asked as an entity check
-- with no entity, is refused.
example : staffReports.check reporting [] [("staff", true)] [] [] [] = .ok false := by decide

-- With the value filled, the two checks agree.
example : staffReports.check reporting [("sign_in", "sso")] [("staff", true)] [] [] [] =
    .ok true := by decide
example : staffReports.check reporting [("sign_in", "password")] [("staff", true)] [] [] [] =
    .ok false := by decide

/-- The rule written as a grant on the safe value, in place of the
exclusion. It allows single sign-on alone, where `staffReports` allows every
way of signing in but a password. A grant that tests a fact that is not
there gives nothing, so a request with no `$sign_in` is refused. -/
def staffReportsBySso : Policy :=
  .grant [[("role", "report"), ("@actor.staff", true), ("$sign_in", "sso")]]

example : staffReportsBySso.checkMessage reporting [("sign_in", "sso")] [("staff", true)] =
    .ok true := by decide
example : staffReportsBySso.checkMessage reporting [("sign_in", "password")] [("staff", true)] =
    .ok false := by decide
example : staffReportsBySso.checkMessage reporting [] [("staff", true)] = .ok false := by decide

-- The two are not the same rule. A third way of signing in tells them apart.
example : staffReports.checkMessage reporting [("sign_in", "passkey")] [("staff", true)] =
    .ok true := by decide
example : staffReportsBySso.checkMessage reporting [("sign_in", "passkey")] [("staff", true)] =
    .ok false := by decide

/-- The exclusion kept, with a grant that asks with the star that the value
was filled. This serves where the safe values cannot be written out. -/
def staffReportsFilled : Policy :=
  (Policy.grant [[("role", "report"), ("@actor.staff", true), ("$sign_in", "*")]]).excluding
    [[("$sign_in", "password")]]

example : staffReportsFilled.checkMessage reporting [("sign_in", "sso")] [("staff", true)] =
    .ok true := by decide
example : staffReportsFilled.checkMessage reporting [("sign_in", "password")] [("staff", true)] =
    .ok false := by decide
example : staffReportsFilled.checkMessage reporting [] [("staff", true)] = .ok false := by decide
example : staffReportsFilled.checkMessage reporting [("sign_in", "passkey")] [("staff", true)] =
    .ok true := by decide

/-- Auditors may ask for a report as well. -/
def auditors : Policy := .grant [[("role", "report"), ("@actor.auditor", true)]]

/-- The staff by single sign-on, and the auditors, with one exclusion around
both. -/
def reportsMerged : Policy :=
  (staffReportsBySso.union auditors).excluding [[("$sign_in", "password")]]

-- A grant on the safe value holds for the pattern it is written in, and for no other.
-- An auditor's request with no `$sign_in` passes the exclusion around the merge, so the
-- pair has to be written in every pattern of every grant that the exclusion is around.
example : reportsMerged.checkMessage reporting [("sign_in", "password")] [("auditor", true)] =
    .ok false := by decide
example : reportsMerged.checkMessage reporting [] [("auditor", true)] = .ok true := by decide

-- The entity check counts the pair as met, and refuses the same request.
example : reportsMerged.check reporting [] [("auditor", true)] [] [] [] = .ok false := by decide

-- A message cannot state a fact. A `$sign_in` that the sender writes in the message is
-- not read, so the request is refused as one with no value filled.
example : staffReportsBySso.checkMessage
    (queryOf [("role", "report"), ("cmd", "monthly"), ("$sign_in", "sso")]) []
    [("staff", true)] = .ok false := by decide

-- No fact about an entity is read. Only the system values and the fields of the actor's
-- record are passed for a message, so a grant that tests a field of an entity, a field
-- of a named record or a derived value gives nothing.
example : (Policy.grant [[("role", "report"), ("@owner", "*")]]).checkMessage reporting []
    [("user", "alice")] = .ok false := by decide
example : (Policy.grant [[("role", "report"), ("@org.plan", "*")]]).checkMessage reporting []
    [("user", "alice")] = .ok false := by decide
example : (Policy.grant [[("role", "report"), ("%member", "*")]]).checkMessage reporting []
    [("user", "alice")] = .ok false := by decide

-- And an exclusion that tests one takes nothing away from a message.
example : ((Policy.grant [[("role", "report")]]).excluding
    [[("@org.suspended", true)]]).checkMessage reporting [] [("user", "alice")] = .ok true := by
  decide
example : ((Policy.grant [[("role", "report")]]).excluding
    [[("%hold", true)]]).checkMessage reporting [] [("user", "alice")] = .ok true := by decide

-- The entity check with no entity refuses both: the record and the derived value were
-- left out, so each pair counts as met.
example : ((Policy.grant [[("role", "report")]]).excluding
    [[("@org.suspended", true)]]).check reporting [] [("user", "alice")] [] [] [] =
    .ok false := by decide
example : ((Policy.grant [[("role", "report")]]).excluding
    [[("%hold", true)]]).check reporting [] [("user", "alice")] [] [] [] = .ok false := by
  decide

-- `Policy.AllowsMessage` takes the facts about the request as a query, and reads a key
-- marked `@` from that query whatever the key is. `Policy.checkMessage` writes the query
-- from the system values and the fields of the actor's record, so it holds no key of an
-- entity. A query that is written by hand can hold one, and it is then read.
example : (Policy.grant [[("role", "report"), ("@owner", "*")]]).AllowsMessage reporting
    (queryOf [("@owner", "x")]) := by decide

/-- Notes may be loaded, but not one that is on hold. -/
def readerNotHeld : Policy :=
  (Policy.grant [[("sys", "entity"), ("cmd", "load"), ("name", "note")]]).excluding
    [[("%hold", true)]]

-- The message decides which check it gets. `reading` asks for an operation on an entity,
-- so it is checked with the entity, and a note that is on hold is refused.
example : ¬ readerNotHeld.AllowsEntity reading alice heldNote := by decide

-- Checked as a message that names no entity, the same load would pass: no derived value
-- is read, so the exclusion that keeps the note out takes nothing away.
example : readerNotHeld.checkMessage reading [] [("user", "alice")] = .ok true := by decide

-- A message that the sender writes with a marked key is not the query. The rule on the
-- message as it was sent would read `@actor.staff` from the sender. The message check
-- reads it from the actor's record, which has none here.
example : (Policy.grant [[("role", "report"), ("@actor.staff", true)]]).Allows
    (queryOf [("role", "report"), ("@actor.staff", true)]) := by decide
example : (Policy.grant [[("role", "report"), ("@actor.staff", true)]]).checkMessage
    (queryOf [("role", "report"), ("@actor.staff", true)]) [("sign_in", "sso")] [] =
    .ok false := by decide

-- A field of the actor's record whose name is not a field name gives an error and no
-- answer, as it does for an entity.
example : staffReports.checkMessage reporting [("sign_in", "sso")] [("Staff", true)] =
    .error (.actorField "Staff") := by decide

/-! ## The found value: where a permission came from -/

/-- Grants for reading notes, each holding its source, in a router with no key order. -/
def sources : Router String :=
  (((Router.empty [] : Router String)
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note")] (some "role reader"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]
      (some "org acme"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@id", "n1")]
      (some "share n1")

/-- The source found for reading an entity. -/
def source (entity : Query) : Option String :=
  sources.find (gather reading alice entity)

-- These three answers are what the published patrun 7.3.0, 8.0.0, 8.1.0, 9.0.0, 10.0.0
-- and 11.0.0 answer for the same router. The one for a router told that `@org` comes first
-- is what each release from 8.0.0 answers: the `order` option exists from 8.0.0, and
-- 7.3.0 takes no notice of it and answers `share n1`.

-- Only the three-pair pattern matches.
example : source outside = some "role reader" := by decide

-- Two patterns match. The one with more pairs is found.
example : source colleague = some "org acme" := by decide

-- All three match, and two have four pairs. With no key order, keys come in the order
-- of their text: their keys are `@id, cmd, name, sys` and `@org, cmd, name, sys`, and
-- `@id` comes before `@org`.
example : source own = some "share n1" := by decide

-- A router told that `@org` comes first finds the organisation's grant instead.
example : (((Router.empty ["@org"] : Router String)
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]
      (some "org acme"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@id", "n1")]
      (some "share n1")).find (gather reading alice own) = some "org acme" := by decide

-- Something is found exactly when a grant of the router's patterns allows the entity.
example : (Policy.grant (Permission.ofRouter sources)).AllowsEntity reading alice own := by
  decide
example : source own ≠ none := by decide

/-! ## The found value across patrun's releases

These are the answers patrun's definition gives. The comments give what the
released patrun answers for the same patterns and query. The values are
numbers, as in `{a:1}`, except the star, and except in the last three
cases, which are about a value's type.
-/

/-- The data found among patterns added with their data, in the order given. -/
def found (stored : List (Pattern × String)) (pairs : List (Key × Value)) : Option String :=
  (stored.foldl (fun router entry => router.add entry.1 (some entry.2))
    (Router.empty [] : Router String)).find (queryOf pairs)

-- patrun 7.3.0 answers `A`. patrun 8.0.0, 8.1.0, 9.0.0, 10.0.0 and 11.0.0 answer `BC`,
-- as the definition does.
example : found [([("a", 1)], "A"), ([("b", 1), ("c", 1)], "BC")]
    [("a", 1), ("b", 1), ("c", 1)] = some "BC" := by decide

-- patrun 7.3.0 answers `ROOT`. patrun 8.0.0, 8.1.0, 9.0.0, 10.0.0 and 11.0.0 answer `C`,
-- as the definition does.
example : found [([], "ROOT"), ([("c", 1)], "C"), ([("a", 1), ("b", 1)], "AB")]
    [("a", 1), ("c", 1)] = some "C" := by decide

-- Patterns with as many pairs: with no key order, the key that comes first in the order
-- of their text decides. patrun 7.3.0, 8.0.0, 8.1.0, 9.0.0, 10.0.0 and 11.0.0 all answer
-- `A`.
example : found [([("c", 1)], "C"), ([("a", 1)], "A")]
    [("a", 1), ("c", 1)] = some "A" := by decide

-- A mark is part of a key's text. So with no key order a `%` key comes before an `@`
-- key, and both come before a key of the message: of three matching patterns with one
-- pair each, the one on the derived value is found, and without it the one on the
-- stored field. patrun 7.3.0, 8.0.0, 8.1.0, 9.0.0, 10.0.0 and 11.0.0 all answer the
-- same.
example : found [([("cmd", "load")], "message"), ([("@id", "n1")], "stored"),
      ([("%member", true)], "derived")]
    [("cmd", "load"), ("@id", "n1"), ("%member", true)] = some "derived" := by decide
example : found [([("cmd", "load")], "message"), ([("@id", "n1")], "stored")]
    [("cmd", "load"), ("@id", "n1"), ("%member", true)] = some "stored" := by decide

-- At the same key, an exact value is found before the star, in whatever order they
-- were added. patrun 8.0.0, 8.1.0, 9.0.0, 10.0.0 and 11.0.0 answer `ONE`, `ONE` and
-- `STAR`, as the definition does. patrun 7.3.0 reads the star as an exact value, and
-- answers nothing for the third.
example : found [([("a", "*")], "STAR"), ([("a", 1)], "ONE")] [("a", 1)] = some "ONE" := by
  decide
example : found [([("a", 1)], "ONE"), ([("a", "*")], "STAR")] [("a", 1)] = some "ONE" := by
  decide
example : found [([("a", 1)], "ONE"), ([("a", "*")], "STAR")] [("a", 2)] = some "STAR" := by
  decide

-- A value keeps its type: the number `1` is not the string `"1"`, and `true` is not the
-- string `"true"`. So the definition answers nothing for the first two of these, and
-- `A` for the third, where the router holds two patterns. patrun 11.0.0 answers the
-- same. patrun 7.3.0, 8.0.0, 8.1.0, 9.0.0 and 10.0.0 read a number or a boolean as its
-- text: they answer `A`, `T` and `B`, and hold one pattern in the third.
example : found [([("a", 1)], "A")] [("a", "1")] = none := by decide
example : found [([("a", true)], "T")] [("a", "true")] = none := by decide
example : found [([("a", 1)], "A"), ([("a", "1")], "B")] [("a", 1)] = some "A" := by decide

/-! ## Roles -/

/-- The policy of each role. -/
def roleOf : String → Policy
  | "reader" => .grant [[("sys", "entity"), ("cmd", "load"), ("name", "note")]]
  | "author" => .grant [[("sys", "entity"), ("cmd", "save"), ("name", "note")]]
  | _ => .grant []

-- Which roles an actor holds is worked out beforehand. Alice holds two, and may save.
example : (Policy.ofRoles ["reader", "author"] roleOf).Allows saving := by decide

-- Bob holds one, and may read but not save.
example : (Policy.ofRoles ["reader"] roleOf).Allows reading := by decide
example : ¬ (Policy.ofRoles ["reader"] roleOf).Allows saving := by decide

-- An actor with no roles may do nothing.
example : ¬ (Policy.ofRoles [] roleOf).Allows reading := by decide

/-! ## Allow and deny rules -/

/-- Rules for notes, in order. The first rule that matches decides. -/
def rules : List Policy.Rule :=
  [ ⟨[("name", "note"), ("cmd", "remove")], .deny⟩,
    ⟨[("name", "note")], .allow⟩ ]

example : (Policy.ofRules rules).Allows reading := by decide
example : ¬ (Policy.ofRules rules).Allows removing := by decide

-- In a rule list the order matters. With the allowing rule first, the denying rule is
-- never reached.
example : (Policy.ofRules rules.reverse).Allows removing := by decide

end SenecaAccess.EntityExamples
