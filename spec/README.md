# SenecaAccess specification

A [Lean 4](https://lean-lang.org) specification of the core of the
SenecaAccess permission model: a query checked against sets of patterns.

Its patterns, the queries they are matched against, what it is for a
pattern to match, and the found value are patrun's. They are taken from
[patrun's own Lean definition](https://github.com/rjrodger/patrun/tree/master/spec),
which this package requires. A name under `Patrun`, such as
`Patrun.Matches`, comes from that definition. Every other name is this
specification's own.

It covers whether an actor may call a message, how the permissions an actor
holds are merged and excluded from, and how the same check applies to
entities, where each key says which source its value is read from. For
what this can and cannot express, and how it compares with
role-based, attribute-based and relationship-based systems, see
[docs/models.md](docs/models.md). For how much of a permission model from
outside it decides, see [docs/coverage](docs/coverage/README.md).

## The rule

An actor may call a Seneca message only with permission, and the answer is
always yes or no.

The rule is asked about a query: a value, or none, for each key. A
permission is a set of patterns of the kind patrun uses. It permits a query
that matches at least one of its patterns. A permission only grants.

The query of a message is gathered. It holds the message, and facts that
the sender of the message cannot state: the system values, the actor's
record and, for an entity, the facts about the entity. [Keys](#keys) says
which source each key is read from. [Entities](#entities) gives the check
of a message that asks for an operation on an entity, and
[Messages that name no entity](#messages-that-name-no-entity) the check of
every other message. A message is its own query only for a policy that
names no marked key (`Policy.allowsMessage_iff_allows_of_message_keys`).

A policy answers the call. It merges the permissions the actor holds, and
takes exclusions away. Which permissions an actor holds is worked out
before the policy is asked: a policy has no actor in it, and looks nothing
up. [Actors and reach](#actors-and-reach) says whose policies a user
holds, and the one policy that they make.

| Concept    | Lean                 | Whose     | Meaning                                                  |
| ---------- | -------------------- | --------- | -------------------------------------------------------- |
| Value      | `Patrun.Value`       | patrun    | A string, a number or a boolean, which keeps its type.   |
| Query      | `Patrun.Query`       | patrun    | A value, or none, for each key.                          |
| Pattern    | `Patrun.Pattern`     | patrun    | A list of key/value pairs.                               |
| Star       | `Patrun.star`        | patrun    | The pattern value `*`, which takes any value.            |
| Within     | `Within`             | this spec | Every value of one query is a value of the other, at the same key. |
| Match      | `Patrun.Matches`     | patrun    | The query has every pair's value, or any value for a star. |
| Permission | `Permission`         | this spec | A set of patterns. It only grants.                       |
| Permit     | `Permission.Permits` | this spec | At least one pattern in the set matches the query.       |
| Policy     | `Policy`             | this spec | Permissions merged, with exclusions taken away.          |
| The rule   | `Policy.Allows`      | this spec | The policy allows the query.                             |

With every definition unfolded, what a permission permits reads
(`Permission.permits_iff`):

```lean
permission.Permits query ↔
  ∃ pattern ∈ permission,
    ∀ pair ∈ pattern, ∃ value, query pair.1 = some value ∧ (pair.2 = star ∨ pair.2 = value)
```

A query gives each key a value or none. A key is a string. A value is a
string, a number or a boolean, and it keeps its type: a value is the same
as another only when both have the same type and are equal in it. So the
number `7` is not the string `"7"`, and `true` is not the string `"true"`.
The Lean calls a string value a text (`Value.text`), so the text `*` is the
string `*`.

A Seneca message gives a query as patrun reads one (patrun's reference page
[What patterns and queries hold](https://rjrodger.github.io/patrun/reference/values.html)):
a key has a value when it is the message's own top-level property and
holds a string, a number or a boolean. So `{ id: 7 }` gives `id` the number
`7`, and a pattern written with the string `"7"` does not match it
(`SenecaAccess/Examples.lean` has the case). Anything else, `null`, `NaN`,
an infinity, an object or an array among them, is no value. The message
itself has to be a plain object, such as a literal or what `JSON.parse`
returns: for anything else, an instance of a class among them, patrun finds
nothing. The Lean does not model this reading: it starts from the query.
Below, a fact is a key and its value in a query.

This is patrun's definition as this package requires it. patrun answers
this way from 11.0.0 on npm and from 0.6.0 of the Go module. patrun 10.0.0
reads a number or a boolean as its text, as the earlier npm releases named
under [Scope](#scope) do, so there `7` and `"7"` are one value.

A pattern pair whose value is the star, `*`, asks only that the query has a
value for the key, of any type (`matches_star_iff`). So a grant can ask
that a fact is present. An exclusion with the star refuses every query that
has a value for its key, so a policy can require that a fact is absent
(`Policy.allows_excluding_star_iff`). The cost is that the text `*` cannot
be asked for as an exact value, and that a value taken from data must not
reach a pattern as that text: see
[Escaping the star](#escaping-the-star).

## Policies

A policy is built in three ways, and `Policy.Allows` says what each allows.

| Policy       | Lean                      | Allows                                           |
| ------------ | ------------------------- | ------------------------------------------------ |
| A grant      | `Policy.grant permission` | What the permission permits.                     |
| A merge      | `first.union second`      | What either part allows.                         |
| An exclusion | `base.excluding excluded` | What `base` allows and `excluded` does not permit. |

```lean
def Allows : Policy → Query → Prop
  | .grant permission, query => permission.Permits query
  | .union first second, query => first.Allows query ∨ second.Allows query
  | .excluding base excluded, query => base.Allows query ∧ ¬ excluded.Permits query
```

- **A single grant is the permission.** A policy with no exclusions is one
  permission, the union of its grants (`Policy.allows_iff_permits_grants`).
- **A merge allows what any part allows** (`Policy.allows_merge`), in any
  order and grouping (`Policy.allows_union_comm`,
  `Policy.allows_union_assoc`). This is how permissions from several
  sources become what one actor may do.
- **An exclusion is a permission too**: a set of patterns. It only takes
  away, and it wins over everything granted inside it
  (`Policy.not_allows_excluding_of_permits`).
- **Where an exclusion sits is how far it reaches.** Around one part of a
  merge, it spares the other parts. Around the merge, it applies to every
  part (`Policy.allows_excluding_union`).
- **Nesting adds nothing.** Every policy comes to a flat list of clauses,
  each a grant with what is excluded from it (`Policy.allows_iff_clauses`).

An exclusion needs the facts it tests. A permission ignores extra
properties, so leaving a property out can only lose access. With an
exclusion, leaving a property out can gain access: the exclusion is not met
when the fact it tests is missing (`Policy.exception_exists`). Only an
exclusion can turn a yes into a no (`Policy.Allows.extend_of_not_excluded`).

## Entities

An entity is a record of fields. Its fields are not in the message that
asks for it, so they are known only after it has been loaded. The check is
the same rule applied to more facts: the message, the facts about the
actor and the facts about the loaded entity, each a query, gathered into
one query and put to the policy.

| Concept                | Lean                     | Meaning                                           |
| ---------------------- | ------------------------ | ------------------------------------------------- |
| Message, actor, entity | `Patrun.Query`           | Each is a query. The actor's and the entity's hold facts under marked keys. |
| Source                 | `Source`, `sourceOf`     | Where a key reads its value, which its mark says. |
| Gathered query         | `gather`                 | The three put together for one decision, each key read from its source. |
| Policy as asked        | `Policy.asked`           | The policy, with a fact that was left out counted as met in an exclusion. |
| Entity check           | `Policy.AllowsEntity`    | The policy as asked allows the gathered query.    |
| The check, with its names | `Policy.check`        | The names are checked, then the entity: an answer, or an error that names a name. |
| Operation              | `EntityOperation`        | `load`, `remove`, `create` or `update`.           |
| Operation check        | `Policy.AllowsOperation` | What each operation must have allowed, lifted over the entities of an operation by `EntityOperation.Forall`. |
| List                   | `Policy.visible`         | The entities of a result that the actor may load. |

What each operation checks:

| Operation | Checked                                              |
| --------- | ---------------------------------------------------- |
| load      | the stored entity                                    |
| remove    | the stored entity                                    |
| create    | the entity to be written                             |
| update    | the stored entity and the entity to be written, both |
| list      | each entity returned, as the load of that entity     |

A list is checked one entity at a time. Each entity it returns is checked
as though the actor had asked to load it: with the message that asks to
load one entity, and not with the message that asked for the list
(`Policy.visible`, `Policy.mem_visible_iff_load`). So a list shows exactly
the entities the actor may load, and one grant serves both.

### Keys

A check reads facts from four sources: the message, the stored records,
the values the calling code derives, and the values Seneca itself
establishes about the request. Each source has its own keys, so that no
source can state a fact that belongs to another. A key of an access
pattern says which source it reads by its mark, the character it begins
with (`sourceOf`). Any key also parses into its structured form `ParsedKey`
(`parseKey`) — message key, entity field, named-record field, derived value,
or system value — and renders back to itself (`renderKey`,
`renderKey_parseKey`), unifying `sourceOf`, `recordOf`, and `ownField`.

| Mark | Source          | Examples                              | Read from |
| ---- | --------------- | ------------------------------------- | --------- |
| none | The message     | `cmd`, `name`                         | The Seneca message, under the key as it is written there. |
| `@`  | A stored record | `@status`, `@actor.role`, `@org.plan` | A field of the entity that is checked, or a field of a record that is passed under a name. |
| `%`  | A derived value | `%member`                             | A value that the calling code worked out for this check. |
| `$`  | A system value  | `$sign_in`                            | A value that Seneca establishes about the request. The core fills it, and the calling code passes none. |

After its mark, a key is a lower-case letter and then lower-case letters,
digits, `_` and `.`. As a regular expression a key is
`/^[$@%]?[a-z][a-z_0-9.]*$/` (`isAccessKey`). The `.` separates a
namespace. `@status` is the field `status` of the entity that is checked,
and `@actor.role` is the field `role` of the record named `actor`. The
actor's record is passed under that name. Any other record a check needs
is passed under a name of its own, as the organisation of an entity is
under `org`. `@org` is then the field `org` of the entity that is checked,
and `@org.plan` is the field `plan` of the record named `org`. They are
two keys, and one is never read for the other.

The name of a field of a Seneca entity is `/^[a-z][a-z_0-9]*$/`
(`isFieldName`): it has no capital letter and no `.`. So a field of the
entity is never taken for a field of a named record
(`markField_ne_markRecordField`).

The name of a record is a field name too. So a stored key that a policy
may name has at most one `.`. A record that is reached through another,
as the organisation of a note's project is, is passed under a name of its
own: its plan is `@org.plan`, and never `@project.org.plan`.

The marks are for access patterns alone. The patterns that route Seneca
messages are as they were.

The calling code writes no mark. For the actor it passes the fields of
the actor's record. For the entity that is checked it passes the entity's
fields under their own names, each other record under a name with its
fields, and each derived value under its name. The core fills the system
values, and the calling code passes none. The core adds the marks
(`markField`, `markRecordField`, `markDerived`, `markSystem`) and puts
the facts together (`requestFacts`, `checkedFacts`). Whatever names it is
passed, a field is read as a stored fact, a derived value as a derived
value and a system value as a system value (`sourceOf_markField`,
`sourceOf_markRecordField`, `sourceOf_markDerived`, `sourceOf_markSystem`).

For each record that is passed with the entity, the core also writes that
it was passed. It writes one more key, the record's name between `@` and
`.`, as `@org.` is for the record `org` (`markRecord`, `passedFacts`). The
key is written for a record with no fields too. It is not a key that a
policy may name (`isPolicyKey_markRecord`), so no well formed policy tests
it. The check reads it to tell a record that was not passed from a record
that lacks a field. See [What is left out](#what-is-left-out).

The names are the calling code's to choose, under seven conditions:

- each field of the entity has a field name;
- each record is passed under a name that is a field name;
- no two records are passed under one name;
- no record passed with the entity is named `actor`;
- each field of the actor's record has a field name;
- each field of each record passed with the entity has a field name;
- each derived value's name is a name by the grammar of a key after its
  mark, `/^[a-z][a-z_0-9.]*$/` (`isName`).

These are all the names the calling code passes. Under the first four the
check reads each fact as it was passed.

- The key of a field of the entity has the value the entity has for that
  field (`gather_markField`).
- The key of a field of the actor has the value the actor's record has
  (`gather_markRecordField_actor`).
- The key of a field of a named record has the value that record has
  (`gather_markRecordField`).
- The key of a derived value has the value that was derived. This holds
  whatever the names are (`gather_markDerived`).
- The key of a system value has the value the core filled. This holds
  whatever the names are too (`gather_markSystem`).
- A record that is passed is said to be passed, whatever fields it has,
  and when it has none (`gather_markRecord`).
- A field of a record that is not passed has no value
  (`gather_markRecordField_of_not_passed`), and counts as left out
  (`leftOut_of_not_passed`).

Where a name breaks one of the first four, a fact can be read as another.

- A field of the entity named `org.plan` is written under `@org.plan`, the
  key of the field `plan` of the record `org`, and is read before that
  record's field.
- A record named `actor` that is passed with the entity gives a value to
  every key of the actor that the actor's own record leaves without one.
  So does a field of the entity with a name such as `actor.role`. The
  entity then states a fact about the actor.

Where a name breaks one of the last three, the fact is read as no other,
but it is written under a key that no well formed policy names: the field
`Plan` of the record `org` is written under `@org.Plan`. A policy that
tests the fact would find it missing, and the check would answer as though
the calling code had not passed it. With every name as the conditions say,
each fact the core writes from what the calling code passes is under a key
that a policy may name, apart from the key that says a record was passed
(`isPolicyKey_of_wellNamed`).

So an implementation checks the seven conditions before it gathers the
facts. They can be checked: whether what is passed meets them is computed
from the names alone (`WellNamed`, `checkNames`).

Where a name breaks a condition, the check gives no answer. It fails with
an error that names the offending name (`NameError`). A broken name is a
mistake in the calling code. An error shows it at once, where a refusal
would look like a rule at work.

| Error         | The condition broken                                                | The name it gives                   |
| ------------- | ------------------------------------------------------------------- | ----------------------------------- |
| `field`       | A field of the entity has a name that is not a field name.          | That field's.                       |
| `record`      | A record is passed under a name that is not a field name.           | That record's.                      |
| `twice`       | Two records are passed under one name.                              | The name.                           |
| `actor`       | A record passed with the entity is named `actor`.                   | `actor`.                            |
| `actorField`  | A field of the actor's record has a name that is not a field name.  | That field's.                       |
| `recordField` | A field of a record has a name that is not a field name.            | That field's, with the record's.    |
| `derived`     | A derived value has a name that is not a name.                      | That value's.                       |

The check does not test the names of the system values. The core fills
them, and no caller passes them. A system value under a name that is not
as the grammar says is written under a key that no well formed policy
names, so it is as one left out: a grant that tests it gives nothing, and
an exclusion that tests it applies.

`Policy.check` is the check as an implementation makes it. It takes the
message, the system values, the actor's fields, the entity's fields, the
records and the derived values. It checks the names, and then gives the
answer of the entity check, or an error.

- It gives an answer exactly when the names meet the seven conditions, and
  the answer is that of the entity check on the facts the core writes
  (`Policy.check_eq_ok_iff`, `Policy.check_of_wellNamed`).
- An error it gives is true of what it was passed: the name was passed,
  and it breaks the condition the error says (`Policy.holds_of_check`,
  `NameError.Holds`).
- With a name that breaks a condition it gives an error and no answer
  (`Policy.check_error_of_not_wellNamed`).

Where more than one name breaks a condition, the specification does not
fix which one is reported. `checkNames` reports one of them, and an
implementation may report another, as long as the error is true of what
was passed.

`Policy.check` is the check of one entity. An implementation makes it for
each entity that an operation is passed: twice for an update, for the
entity as stored and for the entity as it would be written, and once for
each entity that a list returns. So a broken name in any of them gives an
error. `SenecaAccess/EntityExamples.lean` has a case of each error, and of
a system value whose name the check does not test.

In the Lean, `gather` takes the facts as queries, under their marked keys.
The theorems above are about the queries the core makes of what it is
passed.

So each source answers for its own keys, and for no others.

- **A message cannot state a fact.** A key with a mark is never read from
  the message. Two messages that differ only under marked keys get the
  same answer (`Policy.allowsEntity_congr_message`).
- **A fact cannot change what the message says.** A key with no mark is
  read from the message alone (`gather_congr_facts`). What the facts hold
  under a key with no mark is never read.
- **The calling code states no system value.** A `$` key is read from the
  values the core filled, and from nowhere else: the message, the actor's
  record, the facts about the entity and the derived values give it no
  value (`gather_of_system`, `gather_markSystem`,
  `gather_of_system_eq_none`).

A key is fixed when a policy is written, and it holds no data. An id is a
value: a grant on one organisation is `@org: acme`, and no key has `acme`
in it. A key has one value, a string, a number or a boolean, and never a
list. Where a rule asks whether a value is one of a list, the answer is a
derived value.

A policy is well formed (`Policy.WellFormed`) when every key it names is a
key by the grammar, and every `@` key is `@field` or `@record.field`,
where the field's name and the record's are each a field name. Whether a
policy is well formed can be computed. A well formed policy may name the
key the core writes for every field, every field of a named record, every
derived value and every system value, when the names follow the grammar
(`isPolicyKey_markField`, `isPolicyKey_markRecordField`,
`isPolicyKey_markDerived`, `isPolicyKey_markSystem`). It may not name the
key that says a record was passed.

A policy gives each key once (`Policy.KeyedOnce`) when no pattern of it,
granted or excluded, gives one key twice. The rule reads every pair of a
pattern, and a router keeps one value for a key, the one given last. So
the two can answer differently for a pattern that gives a key twice. A
pattern that asks `a` for the value `1`, and then asks `a` with the star,
matches only a query in which `a` is `1`. A router keeps the star for
`a`, and finds the pattern whatever value `a` has. The two do not differ
for every such pattern: a pair written twice changes nothing. The entity
check would ask an excluded one in a way of its own: no query matches a
pattern that asks one key for two different exact values, but where the
key was left out both pairs count as met, and the exclusion applies.
Whether a policy gives each key once can be computed.

A policy can be defined (`Policy.Definable`) when it is well formed and
gives each key once. A policy that is not well formed can name a key that
a well formed one cannot: one that names `@org.` tests whether the record
`org` was passed. An implementation refuses a policy that cannot be
defined when the policy is defined, with an error that names a key: one
that a policy may not name, or one that a pattern gives twice
(`Policy.define`, `PolicyError`). It can, as whether a policy can be
defined can be computed.

- It gives the policy back exactly when the policy can be defined
  (`Policy.define_eq_ok_iff`, `Policy.define_of_definable`).
- An error it gives is true of the policy: the key is one the policy
  names and a policy may not name, or one that a pattern of the policy
  gives twice (`Policy.holds_of_define`, `PolicyError.Holds`).
- Some error is true of a policy exactly when it cannot be defined
  (`Policy.exists_holds_iff_not_definable`).

Where more than one error is true of a policy, the specification does not
fix which one is reported. The merge of policies that can be defined can
be defined (`Policy.Definable.merge`), and so can such a policy as it is
asked of a query (`Policy.Definable.asked`). So a merge of policies that
were given back needs no second check. A policy built in another way,
such as by excluding a permission from one, is defined as a whole.

Two patterns are put together as one (`joinPattern`). Put end to end they
would say what both match, and give twice each key that both name. The
pairs of the second are instead put with the first one at a time, and no
key is added that is named already. The one pattern matches exactly the
queries that both match (`matches_joinPattern_iff`), and it gives each key
once where the first pattern does, whatever the second repeats
(`nodup_keys_joinPattern`). For a first pattern that gives each key once:

- where one asks a key for a value and the other asks it with the star,
  the value is kept;
- where both ask a key for the same value, or both with the star, the pair
  is kept once;
- where the two ask one key for two values, no query matches both, and no
  pattern is given.

The keys of the one pattern begin with the keys of the first, in their
order (`keys_joinPattern`), so a first pattern that gives a key twice keeps
it twice. The one pattern names no key that the two do not name
(`keys_joinPattern_subset`). `Policy.both` is built on it, in
`SenecaAccess/Both.lean`: see [Coverage](#coverage).

The entity check, and `Policy.check`, are defined for every policy,
whether it can be defined or not, and say what one that cannot would
answer. An implementation makes no check with a policy it refused.

### Derived values

Some rules turn on a value that no record stores: whether a time is past,
whether the actor is one of the people an entity lists, how two fields
compare. The rule tests a value for equality and for nothing else, so it
cannot work such a value out. The calling code derives the value before
the check and passes it under a name, and a pattern tests it under its `%`
key as it tests any other value. Neither patrun nor this specification
derives a value, or says how one is derived.

A derived value is worked out for one check, and is passed with the facts
about the entity. It is read from those alone: a `%` key among the facts
about the actor is not read (`gather_of_derived`). An update is two
checks, so it has its derived values twice: for the entity as stored, and
for the entity as it would be written.

The calling code may leave a derived value out. See
[What is left out](#what-is-left-out).

### System values

Some rules turn on a fact about the request that Seneca itself
establishes, such as how the actor signed in. No record stores such a
fact, and the calling code must not be able to state it. It is a system
value. The core fills it for the check, and a pattern tests it under its
`$` key, as in `$sign_in: sso`.

A system value is read from what the core filled, and from nowhere else
(`gather_markSystem`). With none filled, a `$` key has no value, whatever
the calling code passes and whatever the message holds
(`gather_of_system_eq_none`).

This specification names one system value for each kind of actor that
the configuration names, and no other: see [The system values of a
context](#the-system-values-of-a-context). Which others there are, and
which values each takes, is for Seneca to define. In the Lean the system
values are an argument of the check, which stands for what the core fills
(`Policy.check`, `systemFacts`, `requestFacts`). The facts about the
actor that `gather` takes are the system values and the actor's record
together.

### What is left out

A check can be made without a fact that a pattern tests. Three kinds of
fact count as left out (`leftOut`):

- a derived value that the calling code did not pass;
- a system value that the core did not fill;
- a field of a named record that was not passed with the entity.

Whether each named record was passed can be supplied explicitly as a
predicate (`PassedRecords`, built from a query by `passedIn` or from a list
of passed records by `passedOf`), giving `leftOutWith`, `answerableWith`,
`Policy.askedWith`, and `Policy.AllowsEntityWith` without relying on
sentinel keys inside the query. The sentinel-key check and the explicit form
are proved equivalent (`leftOut_eq_leftOutWith`,
`Policy.allowsEntity_iff_allowsEntityWith`).

A grant that tests a fact that was left out gives nothing, as the key has
no value. An exclusion that tests one still applies: in an exclusion, a
pair that tests a fact that was left out counts as met (`answerable`,
`Policy.asked`). The exclusion then applies wherever the rest of its
pattern matches.

This is the check of an entity. A message that names no entity is asked by
the rule itself, where a pair of an exclusion is met only by a fact that
is there. See [Messages that name no
entity](#messages-that-name-no-entity).

Nothing else counts as left out. The message, the entity that is checked
and the actor's record are always passed whole, so a key of the message,
a field of the entity or a field of the actor's record that has no value
is absent. A record that was passed is whole too: a field it does not
have is absent. A pair of an exclusion that tests an absent fact is not
met.

A record that does not exist is passed with no fields. A repository in a
personal account has no organisation, so its check is passed the record
`org` empty. The core writes that the record was passed, and an exclusion
that tests a field of it is not met.

- **Leaving a fact out never helps.** An entity that is allowed with a
  fact left out is allowed with it supplied, whatever its value is. For
  the facts passed with the entity that is `Policy.AllowsEntity.supply`,
  which covers a derived value and a record with every field it has
  (`Policy.AllowsEntity.supply_derived`,
  `Policy.AllowsEntity.supply_record`). For a system value, which is
  among the facts about the actor, it is
  `Policy.AllowsEntity.supply_system`. So a request that is refused with
  everything supplied is refused with any of it left out.
- **With nothing left out, the check is the rule.** Suppose every record
  that an exclusion tests was passed, and the facts give a value to every
  `%` key and every `$` key that an exclusion tests. Then an entity is
  allowed exactly when the policy allows the gathered query
  (`Policy.allowsEntity_iff_allows`,
  `Policy.allowsEntity_iff_allows_of_passed`).
- **The check allows nothing the rule does not**
  (`Policy.AllowsEntity.allows`).

So **a named record that is left out fails closed in an exclusion.** Take
a policy that grants reading and excludes `@org.suspended: true`. When
the organisation's record is not passed, the pair counts as met and the
exclusion applies: reading is refused, whatever the organisation's record
holds.

This asks one thing of the calling code. With each entity it passes every
record that an exclusion of the policy tests, empty where the entity has
none. `Policy.excludedRecords` lists them. A record of that list that is
left out refuses every request that the rest of an exclusion's pattern
matches.

**A field that a passed record lacks still fails open.** With the record
`org` passed and no field `suspended` in it, the exclusion above does not
apply. There are three ways to keep such a rule safe.

- The calling code passes each record with a value for each field that an
  exclusion tests.
- The rule is written as a grant on the safe value, `@org.suspended:
  false`, in place of the exclusion. A grant that tests a field gives
  nothing when the field has no value, so a record without the field
  refuses.
- The exclusion stays, and the grant asks with the star that the field
  has a value, `@org.suspended: *`. A record without the field refuses in
  the same way. This serves where the safe values cannot be written out,
  as when an exclusion tests the id of the actor.

`SenecaAccess/EntityExamples.lean` works each through, under "Named
records".

## Messages that name no entity

Many messages are about no entity. A message that asks a service for a
report loads nothing from a store. Such a message is checked by the rule
itself, on the facts that are there. A message that asks for an operation
on an entity is checked with each entity that the operation is passed, as
[Entities](#entities) says, and not in this way.

The message decides which check it gets: whether it asks for an operation
on an entity. What was passed with it, and what the store found, do not
decide it. A message that asks for an operation on an entity is never
checked in this way. Checked in this way it would escape every exclusion
on a fact about the entity, on a named record and on a derived value, as
the third point below says.

| Concept                   | Lean                   | Meaning                                    |
| ------------------------- | ---------------------- | ------------------------------------------ |
| Gathered query            | `gatherMessage`        | The message and the facts about the request put together, with no fact about an entity. |
| Message check             | `Policy.AllowsMessage` | The policy, as it is written, allows the gathered query. |
| The check, with its names | `Policy.checkMessage`  | The names of the actor's fields are checked, then the message: an answer, or an error that names a name. |

The facts are the message, the system values that the core filled and the
actor's record. They are gathered as they are for an entity, with no fact
about an entity among them, and each key is read from the source that its
mark names (`gatherMessage_of_message`, `gatherMessage_markSystem`,
`gatherMessage_markRecordField_actor`). A message cannot state a fact here
either: two messages that differ only under marked keys get the same
answer (`Policy.allowsMessage_congr_message`). So the query is not the
message as it was sent. The rule asked about that would read a marked key
from the sender. The two are the same only for a policy that names no
marked key (`Policy.allowsMessage_iff_allows_of_message_keys`).

The policy is asked as it is written (`Policy.Allows`). The entity check
asks it with a fact that was left out counted as met in an exclusion
(`Policy.asked`). The message check does not, and that is the one way in
which the two differ.

- **A pair of an exclusion is met only by a fact that is there.** So an
  exclusion that tests a system value which the core did not fill does not
  apply, and the message passes where the policy that the exclusion is
  around allows it (`Policy.allowsMessage_excluding_of_unfilled`).
- **A system value that is not filled can let a message pass.** For an
  entity, leaving a fact out never helps. For a message it can. For every
  name that a system value can have, some policy that can be defined
  allows a message while the value is not filled, and refuses it once the
  value is filled (`Policy.checkMessage_unfilled_exists`). An exclusion on
  a system value keeps a message out only where the core fills that value.
- **No fact about an entity is read.** A field of an entity, a field of a
  named record other than the actor's, and a derived value have no value
  for a message (`gatherMessage_markField`,
  `gatherMessage_markRecordField`, `gatherMessage_of_derived`). No record
  is said to be passed. A pattern that tests one of these matches no
  message (`not_matches_of_eq_none`). In a grant it gives nothing, and in
  an exclusion it takes nothing away
  (`Policy.allowsMessage_excluding_of_missing`,
  `Policy.allowsMessage_excluding_of_derived`). So an exclusion that keeps
  an entity out by a fact about the entity does not keep a message out.
- **The message check allows whatever the entity check allows with no
  entity** (`Policy.AllowsEntity.allowsMessage`). The two agree where
  nothing that an exclusion tests was left out
  (`Policy.allowsMessage_iff_allowsEntity`,
  `Policy.checkMessage_eq_check`), and so for every policy that has no
  exclusion (`Policy.allowsMessage_iff_allowsEntity_of_exclusions_eq_nil`).

A rule that has to hold while a system value is missing is written in one
of three ways.

- As a pair on the safe value in a grant: `$sign_in: sso`, in place of an
  exclusion of `$sign_in: password`. A pattern that tests a value which was
  not filled matches nothing. The pair has to be written in every pattern
  of every grant that the rule is to hold for: a pattern without it is not
  held back, as an exclusion around a merge shows in the examples. This is
  also a narrower rule than the exclusion, since it allows the one value.
- With the exclusion kept, and a pair that asks with the star that the
  value was filled, `$sign_in: *`, again in every pattern of every grant
  that the exclusion is around. This serves where the safe values cannot
  be written out.
- For a whole policy at once, as the policy that allows what the policy and
  a grant of the one pattern `$sign_in: *` both allow (`Policy.both`). It
  allows a message exactly when the policy allows it and the core filled
  the value (`Policy.allowsMessage_both_filled_iff`).

`Policy.checkMessage` is the message check as an implementation makes it.
It takes the message, the system values and the actor's fields. It checks
the names of the actor's fields, which is the fifth of the conditions
under [Keys](#keys), and then gives the answer of the message check, or an
error.

- It gives an answer exactly when each field of the actor's record has a
  field name, and the answer is that of the message check on the facts the
  core writes (`Policy.checkMessage_eq_ok_iff`,
  `Policy.checkMessage_of_wellNamed`).
- An error it gives is `actorField`, with a name that was passed and is
  not a field name (`Policy.holds_of_checkMessage`). The entity check
  gives the same error with no entity
  (`Policy.checkMessage_eq_error_iff`). Where more than one field has such
  a name, the specification does not fix which one is reported.
- It does not test the names of the system values, which the core fills.
  A system value under a name that is not as the grammar says is written
  under a key that no well formed policy names. To a policy it is a value
  that was not filled.

The message check is defined for every policy, whether it can be defined
or not, as the entity check is. `SenecaAccess/EntityExamples.lean` works
the cases through, under "A message that names no entity".

## The found value

A pattern can hold data, as it does in patrun. Patterns that hold data are
a patrun router (`Patrun.Router`), and the found value is what the router's
`find` answers (`Patrun.Router.find`). It never changes the yes or no
answer: something is found exactly when the router's patterns, taken as a
permission (`Permission.ofRouter`), permit the query (`find_isSome_iff`).
The theorem asks for a valid router (`Patrun.Router.Valid`), and every
router made by adding patterns to an empty one is valid
(`Patrun.Router.empty_valid`, `Patrun.Router.add_valid`).

Which pattern is found is patrun's to say, and patrun proves it. `find`
gives the data of the matching pattern that comes before every other match
(`Patrun.Router.find_spec`). The order (`Patrun.Before`) puts more pairs
first, and a pair with the star counts as a pair. Two matching patterns
with as many pairs are compared pair by pair, each with its keys in the
router's key order. At the first pair where they differ, the pattern whose
key comes first comes first (`Patrun.Before.of_key_lt`). When the key is
the same, the pattern with an exact value there comes first, and not the
one with the star (`Patrun.Before.of_exact_star`). Two different patterns
that match one query are never level (`Patrun.Before.total`). So two
routers with the same key order, whose patterns hold the same data, find
the same value, in whatever order the patterns were added
(`Patrun.Router.find_eq_of_table_eq`). A pattern holds the data added to
it last, whatever is added to other patterns
(`Patrun.Router.get_add_same`, `Patrun.Router.get_add_other`), and
nothing once it is removed (`Patrun.Router.get_remove_same`).

The found value is one pattern's data. Every pattern that matches is
patrun's to give as well. `matches` answers each of them once, with its
data, in the order `Patrun.Before` (`Patrun.Router.matches`,
`Patrun.Router.matches_spec`), and its first entry holds the found value
(`Patrun.Router.find_eq_matches_head`). Both theorems ask for a valid
router.

A permission can be held in a router. The rule gives every list of pairs a
meaning, but a router stores a pattern in canonical form (`Patrun.canon`):
each key once, the value given last winning, in the router's key order. It
refuses a pattern with an empty key. So a list that gives one key two
different exact values asks for both and matches nothing, while stored it
is the pattern with the value given last. For a pattern that gives each key
once, as an object does, the stored form matches the same queries
(`matches_canon_iff`). If the pattern also has no empty key, adding it to a
router adds exactly the queries it matches (`permits_ofRouter_add_iff`).

The router that holds a permission (`Permission.toRouter`) is valid with
any key order (`Permission.toRouter_valid`). A permission is well keyed
(`Permission.WellKeyed`) when each of its patterns gives each key once and
has no empty key. The router that holds a well keyed permission finds
something exactly when the permission permits
(`Permission.find_toRouter_isSome_iff`). The patterns of a policy that can
be defined are well keyed (`Policy.Definable.wellKeyed_patterns`). That is
why a policy with a pattern that gives one key twice is refused when it is
defined: the stored form of every pattern of a policy then matches what
the pattern matches.

## Escaping the star

A pattern value of `*` is the star, and nothing written in a pattern
stands for the text `*` itself: no policy asks for it
(`Policy.no_policy_asks_for_star_text`, `Policy.no_policy_asks_for_star`).
In a query, `*` is a value like any other. Only a pattern reads it as the
star. The star is the string `*` alone: a number or a boolean is never the
star.

This matters wherever a pattern value comes from data. The calling code is
the code that builds the permissions an actor holds and puts the queries:
what the coverage analyses call the application. It writes values from
records into patterns: the id of an organisation or a user, the name of a
file, an address. If such a value is the text `*`, the pattern is not the
one that was meant.

- **In a grant, it takes every value of the key.** `org: acme` reaches one
  organisation. `org: *` reaches them all.
- **In an exclusion, it refuses every value of the key.** An exclusion of
  that one pair refuses every query that has the key
  (`Policy.allows_excluding_star_iff`).

It need not happen by accident. Whoever names a thing that a pattern is
later built from, such as a file or a branch rule, can name it `*`.

The rule is left as it is, and this specification defines no escape. The
calling code makes sure that the values it writes into permissions are
escaped, so that none is read as the star, by a mechanism of its own
choice. Three ways serve:

- Keep `*` out where the values are made, as with ids the code generates
  itself.
- Name the thing by another value that is never `*`, such as its id in
  place of its name.
- Write every value of the key another way: put a fixed prefix before it,
  or encode it.

Whatever the mechanism, it has to keep four things.

- **No value from data reaches a pattern as the text `*`.**
- **The star the author writes is left as it is.** An escape that changed
  it would end what it asks for: an exclusion written with the star would
  stop refusing.
- **A key's values are written one way.** A pattern value is compared
  with the query's value for exact equality. So where the values of a key are
  prefixed or encoded, every exact value of that key is: in every pattern,
  those the author writes by hand among them, and in the fact wherever it
  is given, in the message, the actor's facts or the entity's. A number
  or a boolean is never read as the star, so it can be left as it is, on
  both sides. Where it is escaped, it is escaped on both sides, and it is
  then the string the escape makes of it. Where one side is escaped and the
  other is not, the pattern does not match. A grant then refuses. An
  exclusion fails open: it lets the query through.
- **Two values stay two.** If an escape writes two values as the same
  value, a pattern written for one matches the other. An escape that writes
  the number `7` as the string `"7"`, and leaves the string `"7"` as it is,
  makes one value of those two.

With these kept, a pattern of one pair asks for exactly the value written
(`matches_single_iff`), and a grant on a list of values permits exactly
those values (`Permission.permits_ofValues_iff_of_star_not_mem`).

No theorem is about an escape, since the specification defines none. A
theorem that depends on one says so in a hypothesis: the boundary theorems
of the [B2B SaaS analysis](docs/coverage/saas.md) ask that no organisation
written into a pattern is `*`.

Two of the [coverage analyses](docs/coverage/README.md) meet a stored
value of `*`, and each takes a way round it.

- **GitHub.** A protection rule for every branch has the pattern `*`. An
  allowance on a rule named by that pattern would pass every rule of the
  repository, so a rule is named by its stored id
  (`no_policy_asks_for_rule_star`).
- **Cloudflare.** An R2 object key may be `*`. Every object key is written
  with the prefix `key:` before it, in the credential's record and in the
  entity. A credential that names the object `*` then reaches that object,
  and is refused another.

All of this is about the star alone. The globs and intervals a patrun
router can be given are outside this specification, and code that turns
them on has more to escape. A prefix is not enough there: where globs work,
`key:*` is itself a glob. patrun's page
[How a match is chosen](https://rjrodger.github.io/patrun/reference/matching.html)
says what its matchers read.

## Stored policies

This specification writes a stored policy as a flat list of clauses
(`StoredPolicy`). A clause is two permissions: one to grant, and one to
exclude from that grant. Every policy is such a list
(`Policy.allows_iff_clauses`), and the policy built from a list of clauses
allows a query exactly when some clause grants the query and does not
exclude it (`Policy.ofClauses`, `Policy.allows_ofClauses`). So writing a
policy as its clauses loses nothing: the policy built from the clauses of
a policy answers as the policy does, for the rule, an entity, a message
that names no entity, an operation and a list
(`Policy.allows_ofClauses_clauses`,
`Policy.allowsEntity_ofClauses_clauses`,
`Policy.allowsMessage_ofClauses_clauses`,
`Policy.allowsOperation_ofClauses_clauses`,
`Policy.visible_ofClauses_clauses`). It can be defined exactly when the
policy can (`Policy.definable_ofClauses_clauses`). The form is the
specification's own. It does not say how a store lays a policy out.

A stored pattern may leave a value open, for one thing alone: the id of
the acting user (`StoredValue.actingUser`). One stored policy then serves
every user. "A note that the acting user owns" is stored once, with the
value of `@owner` left open, and not once for each user. A pattern may
leave the value of more than one key open, and each is that same id.
Nothing else can be left open, and an id is still a value: no key has one
in it.

A policy that is asked has no open value. Building fills each open value
with the id of the acting user (`StoredPolicy.policy`), and the policy
that is asked holds a plain value, as every policy does. A filled pattern
matches exactly where the pairs that hold a value match and each key that
was left open has the user's id (`StoredPattern.matches_fill_iff`).

That holds for every id but one. A pattern reads the text `*` as the
star, which takes any value. Filled for a user whose id is that text, a
pattern asks only that each open key has a value
(`StoredPattern.matches_fill_star_iff`): "a note that the acting user
owns" would be every note that anyone owns. So a stored policy that has an
open value is not built for that user. A stored policy with no open value
has one policy for every user
(`StoredPolicy.policy_eq_of_hasOpen_eq_false`), and is built for that user
as for any other.

A later ruling says more of that id: an actor whose id is the text `*` is
no actor ([Actors and reach](#actors-and-reach)). It takes the place of
the ruling that the last paragraph states. In a directory that is read
from records, such a user has no record and an empty reach. The rule then
asks no policy for that user, and the policy that applies to it grants
nothing (`Directory.StarFree.applies_eq_nothing_of_user_star`). That is
how this specification states the ruling. `StoredPolicy.build` itself is
as the last paragraph has it: for that id it still refuses a stored policy
that has an open value, and still builds one that has none as for any
other user. Keeping both is this specification's own choice. The refusal
is not idle. The policy of each actor, and each bound, is an argument of
the rule, and the id that a stored policy is built for is an argument of
the build. So the refusal keeps a value that was filled with that text out
of every policy that is built, whatever directory and whatever id it is
built for.

A value may be left open in an exclusion, as in a grant: "any note but
the acting user's own". The filled exclusion is read as every exclusion
is (`StoredPolicy.allowsEntity_policy_iff`). So in the check of an entity,
a pair of it that tests a fact which was left out counts as met, whoever
the user is: see [What is left out](#what-is-left-out). And an id is
compared as a value is, so a number is not a text. Take a user whose id is
the number `7`, and a note that holds its owner as the text `7`. A grant
with the owner left open gives that user nothing. An exclusion with the
owner left open does not apply, so "any note but my own" lets that user
save their own note. This asks one thing of the calling code: it builds a
policy with the user's id in the form in which the entities hold it.

A stored policy is built for an acting user by `StoredPolicy.build`. It
gives the filled policy exactly when that policy can be defined, and the
user's id is not the text `*` where the stored policy has an open value
(`StoredPolicy.build_eq_ok_iff`). Otherwise it gives an error that is
true (`StoredPolicy.holds_of_build`, `BuildError.Holds`), and some error
is true exactly when nothing is built
(`StoredPolicy.exists_holds_iff_not_built`). Where more than one error is
true, the specification does not fix which is reported. The id is an
argument of `StoredPolicy.build`. The policy that applies to a user builds
each stored policy with the id of that user ([Actors and
reach](#actors-and-reach)). That this user is the one whose record a check
is given is not stated here.

Filling changes no key (`StoredPolicy.keys_patterns_policy`). So whether
a stored policy can be defined does not depend on the user, and nor does
the error with which `Policy.define` refuses it
(`StoredPolicy.definable_policy_congr`,
`StoredPolicy.define_policy_error_congr`). The errors of
`StoredPolicy.build` can differ from one user to the next: for the user
whose id is the text `*`, the error `star` is true as well.
`StoredPolicy.build` makes the check each time it builds, and when an
implementation makes it is not fixed here.

`SenecaAccess/StoredExamples.lean` builds one stored policy for two users,
leaves a value open in an exclusion, and shows the stored policies that
are not built.

## Actors and reach

The rest of this page calls whoever sends a message the actor, and a check
is passed that actor's record under the name `actor`. This section uses
the word more widely, and so does the page wherever it speaks of a reach.
An actor is anything that can own a policy: a user, an organisation, a
project, a role, a group. It is a kind and an id (`Actor`, in
`SenecaAccess/Reach.lean`). The one who sends a message is the acting
user, an actor of the kind `user`. Nothing in the Lean asks that of the
user: a reach is defined for any actor.

A directory holds what the application's records say of the actors
(`Directory`): the scope of each actor that has a record, and the
memberships. A membership is a pair, a member and the actor that it is a
member of. A role is an actor, so "alice holds the role" is a membership,
and alice is the member. That a role is one of an organisation's is not a
membership. The `org_id` of the role's record says it, and gives the role
its scope. A role can be a member as well. Where a role is a member of
its organisation, whoever holds the role reaches the organisation, and so
holds the policy that the organisation owns.

The reach of a user is the user and every actor that a chain of
memberships leads to from the user, in any number of steps
(`Directory.Reaches`). Every actor of a reach has a record
(`Directory.Reaches.isSome`), and so has every actor on the chain that
leads to it (`Directory.HandsOn.isSome`). So a user with no record has an
empty reach (`Directory.not_reaches_of_no_record`,
`Directory.reach_eq_nil_of_no_record`), and a membership of an actor with
no record leads nowhere.

Membership says whose policies a user holds. Scope says where each one
holds. A scope gives some kinds an id (`Scope`), and the reach lists each
actor with a scope that it is held in (`Directory.HeldIn`):

- The user is held in its own scope, and in no other
  (`Directory.heldIn_user_iff`).
- An actor with a scope of its own is held in that scope, however it was
  reached.
- An actor with the empty scope is held where the actor that led to it is
  held.
- The user hands on the empty scope, and not its own
  (`Directory.HandsOn.eq_nil_of_user`). So a group that the user is a
  member of directly is held in the empty scope.
- No step of a chain leads to the user. Where some actor is a member of
  the user, that membership is not followed in the user's own reach. It is
  followed in the reach of any other user.
- An actor that two chains lead to can be held in two scopes.

`Directory.reach` gives the reach as a list, and ends whatever cycles the
memberships hold. A pair is in the list exactly when the actor is held in
the scope (`Directory.mem_reach`), and each pair is in it once
(`Directory.nodup_reach`). With the same records and more memberships, an
actor that was held in a scope is still held in it
(`Directory.HeldIn.mono`, `Directory.HeldIn.addMembership`).

The scope of an actor comes from its own record (`Kinds.scope`,
`Directory.ofRecords`). The configuration gives each kind of actor a sort
(`KindSort`): carried, where entities carry an ownership field for the
kind, chosen, or plain. A scope gives the actor's own kind the actor's id,
where that kind is carried or chosen, and gives each other carried kind
the value of its ownership field on the record. It gives each kind one id
at most, where the configuration names each kind once
(`Kinds.nodup_kinds_scope`).

Five actors have no scope, and so are in no reach, and nothing is reached
through them.

- An actor with no record.
- An actor of a kind that the configuration does not name.
- An actor whose record lacks an ownership field that the configuration
  says its kind must carry (`Kind.requires`). A role that has lost its
  `org_id` is then held nowhere, and not everywhere.
- An actor of a kind for which the configuration requires what no record
  can give. A record gives an id to a carried kind alone. So no actor has
  a scope where its kind requires a plain kind, a chosen kind that is not
  its own, or a kind that the configuration does not name.
- An actor that is no actor (`Kinds.NoActor`): one whose id is the text
  `*`, or whose record gives a kind that text as its id.

**An actor whose id is the text `*` is no actor.** A pattern reads that
text as the star, which takes any value, so a policy that is filled or
pinned with such an id would match every id. A ruling counts such an
actor as having no record, whatever its record holds
(`Kinds.scope_eq_none_of_id_star`). It counts an actor in the same way
where the record of the actor gives a kind that text as its id
(`Kinds.scope_eq_none_of_gives_star`). A record gives a kind an id by the
ownership field of that kind, for each carried kind other than the
actor's own. So the record of a project with `org_id: *` gives the
project no scope. The ownership field of the actor's own kind is not
read: that kind is given the actor's own id where it is carried or
chosen, and no id where it is plain. So the record of an organisation
that holds the text as its own `org_id` is the record of an actor. That
is this specification's reading of "gives a kind that text as its id".
The text is compared as a value, so an organisation whose id is `a*` is
an actor as any other.

An actor has a scope exactly when it is an actor, and its record gives
it that scope (`Kinds.recordScope`, `Kinds.scope_eq_some_iff`). So no
actor whose id is that text has a scope, and no scope from a record gives
a kind that id (`Kinds.id_ne_star_of_scope`,
`Kinds.ne_star_of_mem_scope`). A directory of which both hold has no
actor of that id (`Directory.StarFree`), and a directory that is read
from records is one (`Directory.starFree_ofRecords`). In such a
directory:

- an actor of that id is in no reach, and nothing is reached through it
  (`Directory.StarFree.not_reaches_of_star`,
  `Directory.StarFree.not_handsOn_of_star`);
- a user of that id reaches nothing, not even itself, and its reach is
  the empty list (`Directory.StarFree.not_reaches_of_user_star`,
  `Directory.StarFree.reach_eq_nil_of_user_star`);
- no scope that an actor is held in gives a kind that id
  (`Directory.StarFree.ne_star_of_heldIn`).

A directory that is written by hand may hold such an actor. A
`Directory` is any scopes and any memberships, and nothing refuses one. A
theorem that needs a directory with no actor of that id says so.

The configuration is not checked here. Nothing refuses one that names a
kind twice, or one that requires what no record can give, and
`SenecaAccess/ReachExamples.lean` shows one of each. A theorem that needs
each kind named once says so.

This says who is reached, and in which scope. What a scope means for a
request is said under [The operation context](#the-operation-context):
where an entity or a message lies, and which policies are in force for
it.

### The policy that applies

Each actor owns one policy (`SenecaAccess/Applies.lean`). It is the
actor's stored policy, as it is built for the acting user
(`Policy.ownedBy`). An actor with no stored policy owns the policy that
grants nothing (`Policy.nothing`), and so does an actor whose stored
policy is not built. So a stored policy that cannot be built takes away
only what it would have granted, and what an actor owns can always be
defined (`Policy.definable_ownedBy`).

The policy that applies to a user is the merge of the policies that the
actors of the user's reach own (`Directory.applies`). It allows what the
policy of some actor of the reach allows: by the rule, for an entity, and
for a message that names no entity (`Directory.allows_applies`,
`Directory.allowsEntity_applies`, `Directory.allowsMessage_applies`). From
what is stored, each actor's policy is built for the id of the user whose
reach it is, so that id is what fills an open value
(`Directory.appliesStored`, `Directory.allows_appliesStored`).

No scope is read here. The policy that applies counts the policy of every
actor of the reach, wherever that actor is held. So it is not by itself
the answer to a request. Each policy holds only in a scope that its actor
is held in, and [The operation context](#the-operation-context) states
that rule.

- The order in which the actors are found, and an actor found twice,
  change no answer (`Policy.allows_ofActors_congr`,
  `Policy.allowsEntity_ofActors_congr`,
  `Policy.allowsMessage_ofActors_congr`,
  `Policy.allowsOperation_ofActors_congr`,
  `Policy.visible_ofActors_congr`).
- A new membership never takes access away
  (`Directory.allows_applies_mono`, `Directory.allowsEntity_applies_mono`,
  `Directory.allowsMessage_applies_mono`,
  `Directory.allowsOperation_applies_mono`,
  `Directory.mem_visible_applies_mono`).
- The policy that applies can be defined where each owned policy can
  (`Directory.definable_applies`), and so whatever is stored
  (`Directory.definable_appliesStored`).
- No policy is asked for a user whose id is the text `*`, in a directory
  with no actor of that id. The reach of such a user holds no actor, so
  the policy that applies to it is the policy that grants nothing,
  whatever each actor owns
  (`Directory.StarFree.applies_eq_nothing_of_user_star`).

`SenecaAccess/ReachExamples.lean` gives two organisations their roles and
groups. It shows the reach of two users, a role whose record has lost a
field, memberships that lead back to a user, two kept copies of a reach,
and what the policy that applies allows each user. It also shows a group
and a user whose id is the text `*`, and a project whose record holds
that text as its `org_id`.

## The operation context

The policy that applies counts every policy that a user holds. Which of
them are asked for one request depends on where the request is
(`SenecaAccess/Context.lean`). A policy holds only inside a scope that its
actor is held in.

A request is made in an operation context. The context names some actors,
one of a kind at most: the organisation, the project or the user that the
work is in. It is a scope. Here it is an argument of each definition, and
how it reaches a check is not stated.

### Consistent, and completed

The context is taken together with the records of the actors that it
names (`Directory.together`). They are consistent when every actor that
the context names has a record which gives the actor itself, and together
they give each kind one id at most (`Directory.Consistent`,
`Directory.GivesItself`). What they give together is the completed
context (`Directory.completed`). So a context that names a project alone
is completed with the organisation that the project lies in, and a context
that names a project and another organisation is not consistent.

A record gives its actor where the scope of the record gives the actor's
kind the actor's id. A scope from a record does that exactly where the
configuration names the actor's kind as carried or chosen
(`Kinds.own_mem_scope_iff`, `Directory.givesItself_ofRecords_iff`). So a
context that names a plain kind, such as a role or a group, is not
consistent, as a ruling has it. That is proved of a context that names a
kind where every kind of that name in the configuration is plain
(`Directory.not_consistent_ofRecords_of_plain`), which is what the
configuration says of the kind where it names each kind once
(`Directory.not_consistent_ofRecords_of_sort_plain`). Such a context is
completed as its user alone (`Directory.completed_ofRecords_of_plain`):
the record of a role of `acme` gives the organisation, and a context that
names the role is still not completed with it. Nothing else is asked. A
context that names only kinds which the configuration names as carried or
chosen is consistent exactly when every actor that it names has a scope,
and together they give each kind one id at most
(`Directory.consistent_ofRecords_iff`). These theorems are of the scopes
that records give. So, in a directory that is read from records, the
ruling can change the answer only for a context that names a plain kind.

A context that is not consistent is not refused. Its completed context
gives the kind `user` alone, with the id that the context names for it
(`Directory.completed_of_not_consistent`). For a message that names no
entity, a completed context that gives no user also gives the acting user
(`Directory.completedFor`). Whatever was sent, the completed context gives
each kind one id at most (`Directory.oneEach_completed`,
`Directory.oneEach_completedFor`).

### Where a request lies

The configuration says, for each kind of entity, which kinds of actor it
carries (`EntityKind`). An entity carries a kind by the value of one
field: the ownership field of the kind, or its own `id` where the entity
is the record of an actor of that kind (`Kinds.fieldOf`,
`Kinds.carriedId`). Only a carried kind has such a field.

- An entity lies in a scope when it carries every carried kind of the
  scope, with the scope's id, and the completed context gives every chosen
  kind of the scope, with the scope's id (`Kinds.LiesIn`).
- A message that names no entity lies in a scope when the completed
  context gives every kind of the scope, with the scope's id
  (`MessageLiesIn`).
- Everything lies in the empty scope (`Kinds.liesIn_nil`,
  `messageLiesIn_nil`).
- No entity lies in a scope that names a plain kind, or a kind that the
  configuration does not name (`Kinds.gives_iff`).

So an entity says where it is by its own fields, and a message is placed
by the context. An entity that does not carry a carried kind of a scope
does not lie in it. The settings of an organisation carry no project, so
they lie in the scope of no role of a project.

An entity is within a context when, for each kind that the context gives
and the kind of entity carries, the entity carries the kind with that id
(`Kinds.Within`). A field with no value is not a match. A kind that the
context does not give puts no condition, and neither does a kind that the
kind of entity does not carry. "Within" reads the completed context where
the context is consistent, and the context as it was sent where it is not
(`Directory.withinContext`). Either way it reads every pair that the
context names (`Directory.mem_withinContext_of_mem`). Everything is within
the context that names nothing (`Kinds.within_nil`).

### In force, and allowed

- The policy of an actor of the user's reach is in force for a request
  when the request lies in a scope that the actor is held in
  (`Directory.InForce`, `Directory.InForceMessage`).
- A request on an entity is allowed when the entity is within the context
  and a policy in force allows the entity (`Directory.AllowsEntityIn`).
  That is the entity check of the merge of the policies in force
  (`Directory.policyInForce`, `Directory.allowsEntityIn_iff`).
- A load, a remove and a create check one entity. An update is checked
  twice: the stored entity with the policies in force for it, and the
  updated entity with the policies in force for it. Both are within the
  context (`Directory.AllowsOperationIn`). So moving an entity from one
  project to another needs the update to be granted at both ends.
- A list is checked one entity at a time, each with the policies in force
  for that entity (`Directory.visibleIn`, `Directory.mem_visibleIn`).
- A message that names no entity is allowed when its own ids repeat the
  context as it was sent, and a policy in force allows it by the message
  check (`Directory.AllowsMessageIn`, `Directory.allowsMessageIn_iff`). The
  context as it was sent is the context, with the acting user's id for the
  kind `user` where the context names no user (`sentFor`). No record is read
  for it. A message's own ids repeat it when each key of the message that
  the configuration names as an ownership field holds the id that it names
  for the kind of that field (`Kinds.Repeats`, `Kinds.repeats_iff`). So a
  message that is allowed holds, in each ownership field, the id that the
  context names for the kind, and the acting user's id in the user's field
  where the context names no user (`Directory.AllowsMessageIn.eq_of_mem`,
  `Directory.AllowsMessageIn.eq_user_of_lookup_eq_none`). A key for a kind
  that the context does not name is refused
  (`Directory.not_allowsMessageIn_of_not_named`). A ruling has it so. A key
  for a kind that the context names with two ids is refused as well,
  whichever of the two it holds. That is this specification's own reading:
  the ruling does not word that case. The ids are compared with what was
  sent whether or not the context is consistent. That is this
  specification's reading as well, of how the ruling meets the one that
  answers a context which is not consistent as the context that names its
  user alone. Were the ids compared with that smaller context, a key for
  an organisation would be refused wherever the context is not consistent,
  and the answer could show that it is not. A message that holds no
  ownership field repeats every context (`Kinds.repeats_of_no_field`).

Each of these can be computed. What follows from the definitions:

- **Ownership never grants.** Whatever is allowed in a context is allowed
  by the policy that applies to the user
  (`Directory.AllowsEntityIn.applies`,
  `Directory.AllowsOperationIn.applies`,
  `Directory.AllowsMessageIn.applies`,
  `Directory.mem_visible_of_mem_visibleIn`). Where an entity lies, and
  what the context names, only choose which of the policies that the user
  holds are asked.
- The policy of an actor that is held in the empty scope is in force for
  every request (`Directory.inForce_of_heldIn_nil`,
  `Directory.inForceMessage_of_heldIn_nil`).
- An actor that is held only in scopes which contradict the completed
  context is in force for no entity that is within the context, and for no
  message in it (`Directory.not_inForce_of_contradicts`,
  `Directory.not_inForceMessage_of_contradicts`). A scope and a completed
  context contradict each other when they give one kind different ids
  (`Contradicts`).
- A new membership never takes access away, in a context as without one
  (`Directory.AllowsEntityIn.mono`, `Directory.AllowsOperationIn.mono`,
  `Directory.mem_visibleIn_mono`, `Directory.AllowsMessageIn.mono`).
- A user with no record is allowed nothing, in any context
  (`Directory.not_allowsEntityIn_of_no_record`,
  `Directory.not_allowsMessageIn_of_no_record`).
- A user whose id is the text `*` is allowed nothing, in any context, in
  a directory with no actor of that id
  ([Actors and reach](#actors-and-reach)): no entity, no operation and no
  message, and a list is empty
  (`Directory.StarFree.not_allowsEntityIn_of_user_star`,
  `Directory.StarFree.not_allowsOperationIn_of_user_star`,
  `Directory.StarFree.visibleIn_eq_nil_of_user_star`,
  `Directory.StarFree.not_allowsMessageIn_of_user_star`).

In a context that is not consistent, no policy that is held in an
organisation or a project is in force for a message. An actor whose policy
is in force is held in a scope that names the kind `user` alone, or in the
empty scope (`Directory.InForceMessage.user_alone`). Such a message is
allowed exactly when its own ids repeat the context as it was sent, and a
policy that is in force in the context which names its user alone allows
it (`Directory.allowsMessageIn_of_not_consistent`). A request on an entity
is allowed exactly when the entity is within the context as it was sent,
and the request is allowed in the context that names its user alone
(`Directory.allowsEntityIn_of_not_consistent`). Both theorems ask that
the record of the user which the context names gives that user and
nothing else.

### What a context names

`SenecaAccess/Naming.lean` proves three statements about what a context
names.

- **Naming more never allows an entity that was refused.** Take a
  context that is consistent, and a context that names no more. Where the
  first gives a chosen kind only what the second gives it, a request on an
  entity that is allowed in the first is allowed in the second
  (`Directory.AllowsEntityIn.of_more`). Naming more narrows what is within
  the context. It brings no policy into force for an entity, since an
  entity is placed by its own fields. Where the scopes come from records
  and the configuration names each kind once, naming one more actor of a
  carried kind is such a change
  (`Directory.AllowsEntityIn.of_more_carried`). The entity is the same in
  both contexts, so an entity that is filled from the context before it is
  checked is not covered. Naming a chosen kind is another matter: it can
  bring a policy into force. And the context that names more is the one
  that has to be consistent. Naming more can make a consistent context one
  that is not. "Within" then reads what was sent, and no longer what the
  records give, and an entity can be within that and outside the completed
  context of the smaller one. The theorem says nothing of that case.
- **Where the context gives every kind of a scope, an entity that is
  within the context and carries those kinds lies in the scope exactly
  when a message would** (`Kinds.liesIn_iff_messageLiesIn`). So for such
  an entity the policy of an actor is in force exactly when the completed
  context gives a scope that the actor is held in
  (`Directory.inForce_iff_of_names`). Where the context names less than
  the scope, the two differ: the entity is still placed by its own fields,
  and a message lies only where the context says. They differ as well for
  an entity that is not within the context, which is refused.
- **A user who holds nothing in what a context names** has, for a message
  that names no entity, the policies in force of the context that names
  its user alone (`Directory.inForceMessage_iff_userAlone`). The context
  need not be consistent, so such a user cannot tell by the policies in
  force whether it is. The theorem asks three things. The user's own scope
  is the user alone. No other actor of the reach is held in a scope that
  gives an id which the context and the records of the actors that it
  names give together. And where the context names no user, those records
  give none. The first two say that the user holds nothing in what the
  context names. A user holds something there with, for example, a record
  of the user's own that carries an organisation, or a role there. The
  policy that is held there is in force where the completed context lies
  there, so the answers to such a user follow the records. That is the
  rule itself.

The answer of the rule says no more than the actors in force do. A message
is also asked whether its own ids repeat the context, and that is the
context as it was sent, which is read from no record. Two directories in
which the same actors are in force for a message answer it alike, with the
same policy for each actor and the same facts about the request
(`Directory.allowsMessageIn_congr_inForceMessage`). The core writes where
the request is among those facts, from the completed context, and the
policies that are built from stored policies answer alike whatever is
written there (`Directory.allowsMessageIn_ownedByIn_congr_placed`). So,
under the same three conditions, the rule answers such a user by what was
sent and by the policies in force of the context that names its user alone
(`Directory.allowsMessageIn_iff_userAlone`).

- In the context of a project alone, a message that holds the id of an
  organisation is refused, whichever organisation it is.
- A message that holds the id of the one organisation which the context
  names, and no other ownership field, repeats the context, whether or not
  the context is consistent.

So, by the rule and under those conditions, such a user does not learn
from the answers where a project lies. A ruling has the comparison so, for
that reason. The same ruling says that no answer then shows what a record
holds. That is proved of the comparison, and of the rule's answer under
those conditions. It does not hold of every answer. The Lean shows three
cases in which an answer still shows what a record holds, and they need
not be the only ones. None of the three has been put to the maintainer.

- **Where the record of a project carries a user**, the third condition
  fails. A context that names the project is completed with that user, and
  the acting user is not added. The acting user's own policy is then out
  of force for a message, as it is in a context that names another user. A
  ruling has both. That is so where the context is consistent. A context
  that is not consistent is answered as the context that names its user
  alone, by another ruling. In that context the acting user's own policy
  is in force, where the context names no user and the user's own scope
  is the user alone. So a message that the user's own policy alone grants
  is then refused in the context that names the project beside its own
  organisation, and allowed in the context that names it beside another.
  The answers show which organisation such a project lies in, to a user
  who holds nothing there.
- **The bound of a place** applies to a message by the completed context.
  So the answer of the bounded check to a message in the context of a
  project alone depends on what the record of the project holds. The same
  message in the same context can be refused where the record gives an
  organisation whose bound refuses it, and allowed where the record gives
  an organisation with no bound.
- **The bound of a credential** applies to a message by the completed
  context as well. So, with a credential that is limited to an
  organisation, the answer shows whether the project lies in that
  organisation.

`SenecaAccess/ContextExamples.lean` has the first case, and
`SenecaAccess/BoundsExamples.lean` the other two ([Bounds](#bounds)).

`SenecaAccess/ContextExamples.lean` works these through for two
organisations, their projects and roles, a duty that the context switches
on, and two users. No stored policy there names an organisation or a
project: each holds where its actor is held.

### The system values of a context

The core writes where a request is as system values. For each kind of
actor that the configuration names, it writes the system value with the
kind's name, such as `$org` or `$project`: the id that the completed
context gives the kind. Where the completed context gives the kind no id,
that system value has no value. The system values then say where the
request is (`Kinds.Placed`). `Kinds.placeValues` is what the core writes,
and what it writes says where the request is, whatever other system
values the core fills (`Kinds.placed_requestFacts`). A name of a context
that is not the name of a kind writes nothing, so a context sets no other
system value.

For a message that names no entity, the completed context gains the
acting user where it gives no user, and `$user` is then the acting user.
It gives a user where the context names one, or where the record of an
actor that the context names carries one. A request on an entity is
placed by the system values of the chosen kinds alone
(`Kinds.PlacedChosen`), since a carried kind is read from the entity. So
the values that are written for a message serve a request on an entity as
well, where the kind `user` is not a chosen kind (`Kinds.UserNotChosen`,
`Directory.placedChosen_of_placed_completedFor`).

**No stored pattern tests the context.** A stored policy names no system
value of a kind, and neither does a policy that is written by hand and
defined (`Policy.NamesNoKind`). The reason is in the last examples of
`SenecaAccess/PinnedExamples.lean`. A grant on `$project` would hold only
where the context names the project, so naming one more kind would allow
what was refused. An exclusion on `$project` would be escaped, for a
message, by a context that names no project.

- A policy that names such a value is refused when it is defined.
  `Policy.defineIn` is `Policy.define` where the configuration names
  kinds. It gives the policy exactly when the policy can be defined and
  names no system value of a kind (`Policy.defineIn_eq_ok_iff`).
  Otherwise it gives an error that is true (`Policy.holds_of_defineIn`,
  `Policy.KindError.Holds`), and some error is true exactly when the
  policy is not defined (`Policy.exists_holds_iff_not_defined`). The
  error `kind` gives the name of the kind.
- A stored policy that names such a value leaves its actor with no
  policy, as a stored policy that is not built does
  (`Policy.ownedByIn`). So the policy that an actor owns names none, and
  can be defined (`Policy.namesNoKind_ownedByIn`,
  `Policy.definable_ownedByIn`).
- Whether a stored policy names such a value does not depend on the user
  that it is built for (`StoredPolicy.namesNoKind_policy_congr`).

A policy that names no system value of a kind answers alike wherever the
request is. Two sets of facts about a request that differ only in the
system values of the kinds (`Kinds.SameApart`) get the same answer: from
the entity check and the message check of one policy
(`Policy.allowsEntity_congr_placed`, `Policy.allowsMessage_congr_placed`),
and from a request in a context (`Directory.allowsEntityIn_congr_placed`,
`Directory.allowsMessageIn_congr_placed`). The policies that are built
from stored policies are such policies, whatever is stored
(`Directory.allowsEntityIn_ownedByIn_congr_placed`,
`Directory.allowsMessageIn_ownedByIn_congr_placed`). A context then
changes an answer in three ways only: through "within", through the
condition on a message's own ids, and through which policies are in
force. And where the context that names more is consistent, and gives a
chosen kind no more, naming more never allows an entity that was refused,
whatever the core writes for either context
(`Directory.AllowsEntityIn.of_more_placed`).

These rest on what an answer reads of a query
(`SenecaAccess/Depends.lean`). The rule reads a query only at the keys
that the policy names (`Policy.allows_congr_keys`). The entity check reads
it there, and at whether each of those keys was left out
(`Policy.allows_asked_congr`, `leftOut_congr`).
[Reading only the fields that a check asks](#reading-only-the-fields-that-a-check-asks)
says what that is of an entity.

### The pinned policy

The rule asks two things of each actor of the reach: whether the request
lies in a scope that the actor is held in, and whether the actor's policy
allows the request. A **pinned policy** puts the first question into the
policy. It is a policy with the ids of a scope: each granted pattern
gains a pin for each kind of the scope, and an exclusion gains none. It
allows a request exactly when the request lies in the scope and the
policy allows it (`Policy.allowsEntity_pinnedEntity`,
`Policy.allowsMessage_pinnedMessage`).

A request is placed in two ways, so a pinned policy has two forms.

- **For a request on an entity of a kind** (`Kinds.pinsEntity`,
  `Policy.pinnedEntity`). A carried kind is pinned on the field by which
  the kind of entity carries it: the ownership field, or `id` where the
  entity is the record of an actor of that kind. A chosen kind is pinned
  on the system value with its name. Where the kind of entity does not
  carry a kind of the scope, or the scope names a plain kind or what is
  no kind of the configuration, the scope has no pins and the pinned
  policy grants nothing. No entity of the kind lies in such a scope
  (`Kinds.not_liesIn_of_pinsEntity_eq_none`).
- **For a message that names no entity** (`pinsMessage`,
  `Policy.pinnedMessage`). Each kind of the scope is pinned on the system
  value with its name.

Take a role that is held in the organisation `acme` and the project
`website`, and whose policy grants `cmd: save`. Its pinned policy grants:

- for an issue, `cmd: save`, `@org_id: acme`, `@project_id: website`;
- for the record of a project, `cmd: save`, `@org_id: acme`,
  `@id: website`;
- for the settings of an organisation, which carry no project, nothing;
- for a message that names no entity, `cmd: save`, `$org: acme`,
  `$project: website`.

**A pinned field.** A granted pattern may name a key that is also pinned.
The two are put together as `Policy.both` puts two patterns together.
Where the pattern's value agrees with the pin, or is the star, the key is
kept once with the pin's value. Where the two differ, the pattern is left
out of that form: it can match nothing that lies in the scope. So no
pattern of a pinned policy gives a key twice, and a pinned policy can be
defined where the policy can (`Policy.Definable.pinnedEntity`,
`Policy.Definable.pinnedMessage`). That asks that the configuration is
well named: the name of each kind is a name by the grammar of keys, and
the ownership field of each carried kind is a field name
(`Kinds.WellNamed`). For a message it also asks that the scope names only
kinds of the configuration. The pins are then under keys that a policy
may name.

"Can be defined" is `Policy.Definable` here. A pinned policy names system
values of kinds by construction: the form for a message always, and the
form for an entity where the scope gives a chosen kind. So
`Policy.defineIn` would refuse it, and it is never put to it. That
refusal is of a policy as it is stored, or as it is written by hand, and
the pins are added after it.

**The rule as one policy.** The pinned policy of a reach is the merge,
over the reach, of the policy of each actor with the ids of a scope that
the actor is held in (`Directory.pinnedEntity`, `Directory.pinnedMessage`).
An actor that is held in two scopes gives two. It depends on the user
and, for an entity, on the kind of entity. It does not depend on the
context, on the entity or on the message. The rule for a request in a
context is what the check of one policy answers for it:

- for an entity, the entity is within the context and the entity check
  allows it (`Directory.allowsEntityIn_iff_pinnedEntity`);
- for an operation, each entity of the operation is within the context
  and the check of the operation allows it
  (`Directory.allowsOperationIn_iff_pinnedEntity`,
  `Kinds.WithinOperation`);
- for a list, it shows what the pinned policy shows, of the entities that
  are within the context (`Directory.visibleIn_eq_pinnedEntity`);
- for a message that names no entity, the message's own ids repeat the
  context as it was sent and the message check allows it
  (`Directory.allowsMessageIn_iff_pinnedMessage`).

So the plain check of one policy, and every faster method that is stated
for one policy, answers a request in a context. The pinned policy of a
reach can be defined where the policy of each actor can, in a
configuration that is well named, and for a message where each scope of
the reach names only kinds of the configuration
(`Directory.definable_pinnedEntity`, `Directory.definable_pinnedMessage`).
So it can be prepared ([The prepared policy](#the-prepared-policy)). The
policies that are built from stored policies can each be defined,
whatever is stored, so for them nothing is asked of the policies
(`Directory.definable_pinnedEntity_ownedByIn`,
`Directory.definable_pinnedMessage_ownedByIn`). "Within", and the
condition on a message's own ids, stay outside the policy: they read the
context, and the pinned policy does not.

The theorems ask three things, and for a message a fourth.

- **The system values say where the request is** (`Kinds.Placed`). For an
  entity it is enough that they say which chosen kinds the context gives
  (`Kinds.PlacedChosen`).
- **For an entity, the facts about the request state no ownership field**
  (`Kinds.StatesNoField`). The entity check reads a field of the entity
  from the facts about the request first, so a fact under the key of an
  ownership field would be read in place of the entity's own. What the
  core writes states none, where the configuration is well named
  (`Kinds.statesNoField_requestFacts`): it writes the record of the
  acting user under `@actor.`, and never under the key of a field of the
  entity.
- **No scope that an actor of the reach is held in gives a kind the id
  `*`** (`Directory.NoStarId`). A pin with that id would be read as the
  star, and would match every id. The rule compares the id as a value.
  The id may be one that a record carries, the acting user's own, or the
  own id of an actor of a chosen kind. An actor of that id is no actor
  ([Actors and reach](#actors-and-reach)). So the condition holds in a
  directory with no actor of that id, and for the scopes that records
  give (`Directory.StarFree.noStarId`, `Directory.noStarId_ofRecords`). It
  can fail only in a directory that is written by hand. There a policy
  with no open value is built for a user whose id is that text as for any
  user, and the pin on that user's own scope then matches every user.
- **For a message, each scope that an actor of the reach is held in names
  only kinds of the configuration** (`Directory.NamesKinds`). That holds
  for the scopes that records give (`Directory.namesKinds_ofRecords`).

Each is needed. `SenecaAccess/PinnedExamples.lean` has a case for each, in
which the pinned policy answers otherwise than the rule. The case for the
third is a directory that is written by hand. Read from records, the same
user has no scope, and the rule and the pinned policy both refuse.

**With its guard.** The last two conditions are read from the reach, and
can be computed. With its guard, the pinned policy is used where they
hold, and the rule itself answers where they do not
(`Directory.AllowsEntityPinned`, `Directory.AllowsMessagePinned`). It
then answers as the rule does, whatever the scopes of the reach hold
(`Directory.allowsEntityPinned_iff`, `Directory.allowsMessagePinned_iff`).
The first two conditions are on what the core writes, and they stay.

Among the scopes that records give, both of the last two conditions hold.
The guard is never used there, and the answer is the pinned policy's: for
an entity in any directory with no actor whose id is the text `*`
(`Directory.StarFree.allowsEntityPinned_iff`), and for a message among the
scopes that records give (`Directory.allowsMessagePinned_ofRecords_iff`).
So the guard is for a directory that is written by hand. The pinned
policy of the reach of a user whose id is that text grants nothing, in a
directory with no actor of that id
(`Directory.StarFree.pinnedEntity_eq_nothing_of_user_star`,
`Directory.StarFree.pinnedMessage_eq_nothing_of_user_star`).

`SenecaAccess/PinnedExamples.lean` pins the policies of
`SenecaAccess/ContextExamples.lean`. It shows the pinned policy of
alice's reach for an issue, for a profile and for a message, that of
bob's reach for an issue, and that of a reach in which one actor is held
in two scopes.

This section states the rule for a request in a context. The next
section states what limits a request beside it. Both read an entity as it
is given. [Saves](#saves) states what keeps an entity true to where it
lies: a save completes the ownership fields of an entity, and fills those
of a new one from the context.

## Bounds, the guard list and the system's own messages

The rule in a context says which policies are asked. Three things limit a
request beside them (`SenecaAccess/Bounds.lean`): a list of messages that
are guarded, the bounds, and where the request comes from. For a request
that carries an identification, none of them grants anything: one that is
allowed with them is allowed by the rule in the context
(`Directory.AllowsEntityBounded.allowsEntityIn`,
`Directory.AllowsOperationBounded.allowsOperationIn`,
`Directory.AllowsMessageBounded.allowsMessageIn`,
`Directory.mem_visibleIn_of_mem_visibleBounded`). The system's own request
is not checked by the rule. The policy that the configuration gives the
system allows it, whatever the rule would answer. That is the check of an
operation as it is given: the system's own save is filled first, and more is
asked of what it would store ([Saves](#saves)).

### The identification

A request carries an identification (`Identification`): the acting user,
the member of staff who acts as that user where one does, and the bound
that the credential carries where it carries one. A request with no
identification is the system's own where it began in this process, and is
one from outside otherwise (`Origin`). Here the identification is an
argument of each definition, and how it reaches a check is not stated.

### The guard list

A policy that is held in a scope can grant any message, and the scope
does not confine what the action of the message does. So the
configuration lists the messages for which only a policy that is held
everywhere is in force (`Limits.guard`). The list is a list of patterns,
and a message is on it when one of them matches the message.

For a message on the list, an actor that the user's reach does not hold
in the empty scope is asked as an actor with no policy
(`Directory.guarded`). So such a message is allowed exactly when its own
ids repeat the context as it was sent, and the policy of an actor that is
held in the empty scope allows it
(`Directory.allowsMessageIn_guarded_of_permits`). What a policy that is
held only in a scope says of the message changes nothing
(`Directory.allowsMessageIn_guarded_congr`). The list changes nothing for
a message that is not on it (`Directory.guarded_of_not_permits`).

The list is read for a request on an entity in the same way
(`Directory.allowsEntityIn_guarded_of_permits`). It fails open: a message
that is left off the list is granted by a policy that is held in a scope,
as before.

### Bounds

A bound is a policy that a request must also be allowed by. It grants
nothing. There are three sorts, and a request must be allowed by each
bound that applies to it.

- **The bound of a place.** An actor of a carried kind other than `user`
  may own one: an organisation or a project. An entity names places by
  its ownership fields (`Kinds.places`). The bound of each place that it
  names applies to it, and so does the bound of each place that the
  records of those places give (`Directory.entityPlaces`,
  `Directory.placesAbove`), wherever the entity lies. A ruling has it so.
  The places of a message that names no entity are those that the
  completed context gives (`Kinds.placesOf`), and the bound of one applies
  where the message lies in the scope of the place. Each place whose bound
  would apply must have a record, or the request is refused: the record
  that would name the bound cannot be read. The bound that the place's
  record names must allow the request (`Directory.placeBound`). It binds
  whoever acts, support staff among them. A user owns no bound of a place.
- **The bound of a user.** The record of the acting user may name one. It
  must allow every request that the user makes, whatever the context
  names and whatever the request is on. Where a member of staff acts as
  the user, the member must have a record, and the bound that it names
  must allow the request as well (`Directory.staffBounds`).
- **The bound of a credential.** An API token, or a session in which a
  member of staff acts as a user, may carry one. It has parts, each a
  scope and a policy. A request made with the credential must lie in the
  scope of a part whose policy allows it (`Directory.credentialBound`). A
  bound with no part refuses every request
  (`Directory.not_allowsEntityBounded_of_no_part`).

A stored bound is built as a stored policy is (`Policy.boundByIn`). One
that cannot be built, or that names a system value of a kind, is the
policy that grants nothing (`Policy.boundByIn_of_error`,
`Policy.boundByIn_of_not_namesNoKind`). As the bound of a user, that
policy refuses every request of the user
(`Directory.not_allowsEntityBounded_of_user_nothing`). As the bound of a
place, it refuses every request on an entity to which the bound of the
place applies (`Directory.not_allowsEntityBounded_of_place_nothing`). A
stored policy that cannot be built leaves its actor with no policy, and
the request goes on with the others. A bound takes away, so leaving it out
would allow more. A bound that a record names, and that does not lie above
the record, is the policy that grants nothing as well ([Saves](#saves)).

**Where the bound of a place applies.** For an entity, it is the bound of
each place that the entity names, and of each place that the records of
those places give. A ruling has both. The entity need not lie in the scope
of the place: it lies there only where it carries every kind that the
scope gives. Three sorts of entity name a place and lie outside its scope.
The bound of the place applies to each, and so does the bound of each
place that the record of the place gives.

- An entity of a kind that carries the project and not the organisation,
  where the scope of the project gives the organisation. The bound of the
  project applies, and so does the bound of the organisation, which the
  record of the project gives.
- An entity of a project whose record names a user, where the entity
  carries no user. The bound of the project applies.
- An entity that names a project and an organisation other than the
  project's own. The bound of the project applies, and so do the bound of
  its own organisation and the bound of the organisation that the entity
  names.

Each is untrue to where it lies. The rule with bounds keeps no such
entity out of the store. A save does: an entity is saved only where it
carries every kind of where it lies ([Saves](#saves)).

The ruling says that no more records are read than a true entity needs. The
Lean counts no reads. It states which places' bounds apply, and the record
of each such place is read. Each is a place that the entity names, or a
place that the record of such a place gives (`Directory.mem_entityPlaces`):
an entity that lies in the scope of the named place would name it too. Where
an entity names every place that the records of its places give, the places
whose bounds apply are those that it names, and no other record is read
(`Directory.entityPlaces_eq_places`). An entity that lies in the scope of
each place that it names is such an entity
(`Directory.entityPlaces_eq_places_of_liesIn`). So the sentence holds of an
entity that lies in the scope of each place that it names, and place by
place of any other. As a count over the whole entity it does not hold of
every other. An issue of the examples names the project `website` and the
organisation `initech`, which is not the project's own. The records of three
places are read for it, where a true issue of the project has two
(`SenecaAccess/BoundsExamples.lean`).

The ruling says that an entity which is untrue to where it lies is then
bound at least as much as a true one. The Lean states two parts of that,
both of the bounds of places. An entity that lies in the scope of a place
names every place which the scope gives (`Directory.mem_places_of_liesIn`).
And the bound of each of those applies to an entity that names the place and
lies outside its scope (`Directory.AllowsEntityBounded.aboveAllows`). No
theorem sets the two entities side by side. Each bound is put to the entity
as it is, so a bound that tests a field tests the value that the entity
states. And the bound of a credential asks where the entity lies, so it
answers such an entity by the fields that the entity states.

Three points are this specification's own reading. A place that the record
of a named place gives must have a record, or the request is refused, as a
place that the entity names must. The records are followed one step: the
places that the record of a named place gives, and not the places that the
records of those give in turn. The ruling's first sentence speaks of every
place above, and its second says which those are. This specification takes
the second as the definition. One step reaches a place further up only where
the record of the named place carries it. A record carries every kind of
where it lies when it is saved (statement 37). It can cease to where a
record above it is moved afterwards: a move changes one record, and
statement 68 leaves what lies in a moved project to the application. No
theorem here says what one step reaches. And the ruling is read of entities
alone: the bound of a place applies to a message that names no entity where
the message lies in the scope of the place.

**What a bound shows of a record.** The bound of a place and the bound of
a credential place a message by the completed context, which is read from
the records. Take a message in the context of a project alone. The bounded
check refuses it where the bound of the project's organisation refuses it.
With a credential that is limited to an organisation, the bounded check
allows it only where the project lies in that organisation. So the answer
depends on what the record of the project holds, for a sender who holds
nothing in the organisation that the record gives.
`SenecaAccess/BoundsExamples.lean` has both, each for one context and two
sets of records. A ruling compares a message's
own ids with the context as it was sent, and says that no answer then
shows what a record holds
([What a context names](#what-a-context-names)). That does not hold of
the bounded check. This has not been put to the maintainer.

**The record of a new organisation or project.** Such a record names its
own place, by its `id`. A new one has no record yet, so the rule with
bounds refuses its create as the create of any entity, whoever asks with
an identification. A save places such a create by the record's other
ownership fields alone ([Saves](#saves)).

**The kinds of entity that a bounded credential may not write.** The
bound of a credential holds only while no request that it allows can
cause a request that is free of it. So the configuration lists the kinds
of entity that no request made with a bounded credential may write,
whatever its bound says (`EntityKind.closed`): credentials and what leads
to one, stored policies, and whatever starts a message later. A request
made with a bounded credential is barred from those kinds
(`Identification.Barred`). Its remove, its create and its update of such
a kind are refused, and its load is checked as any other load is
(`Directory.not_allowsOperationBounded_of_barred`). A kind that is left
off the list is a way out of every such bound.

### Allowed, with the guard list and the bounds

- A request on an entity that carries an identification is allowed when
  the rule in the context allows it, with the guard list, and every bound
  that applies allows the entity (`Directory.AllowsEntityBounded`,
  `Directory.entityBounds`). `Directory.allowsEntityBounded_iff` states
  the whole of it.
- A load checks one entity. A remove, a create and an update are refused
  where the request is barred from writing the kind. Otherwise a remove
  and a create check one entity, and an update checks the stored entity
  and the updated entity, each with the policies in force for it and the
  bounds that apply to it (`Directory.AllowsOperationBounded`,
  `Directory.allowsOperationBounded_iff_of_not_barred`).
- A list is checked one entity at a time (`Directory.visibleBounded`,
  `Directory.mem_visibleBounded`). So a list over many projects reads the
  bound of each project that its entities name.
- A message that names no entity is allowed when the rule in the context
  allows it, with the guard list, and every bound that applies allows the
  message (`Directory.AllowsMessageBounded`, `Directory.messageBounds`,
  `Directory.allowsMessageBounded_iff`).
- The system's own request is checked against the policy that the
  configuration gives the system (`Limits.system`), and against no bound.
  Its answer reads no record, no membership, no context and no list of
  the configuration (`Directory.AllowsOperationFrom`,
  `Directory.AllowsMessageFrom`, `Directory.allowsOperationFrom_system`,
  `Directory.allowsMessageFrom_system`). A request with no identification
  that arrived from outside is refused
  (`Directory.not_allowsOperationFrom_outside`,
  `Directory.not_allowsMessageFrom_outside`). That is the check of an
  operation as it is given. The system's own save is more: it is filled
  first, from the records and from its context ([Saves](#saves)).

Each of these can be computed. What follows from the definitions:

- **Each bound binds.** A request on an entity that is allowed is allowed
  by the bound of each place that the entity names, and of each place that
  the records of those places give. A message that is allowed is allowed
  by the bound of each place whose scope it lies in. Both are allowed by
  the bound of the acting user, by the bound of the member of staff, and
  by a part of the credential's bound
  (`Directory.AllowsEntityBounded.placeAllows`,
  `Directory.AllowsEntityBounded.aboveAllows`,
  `Directory.AllowsEntityBounded.userAllows`,
  `Directory.AllowsEntityBounded.staffAllows`,
  `Directory.AllowsEntityBounded.credentialAllows`,
  `Directory.AllowsMessageBounded.placeAllows`,
  `Directory.AllowsMessageBounded.userAllows`,
  `Directory.AllowsMessageBounded.staffAllows`,
  `Directory.AllowsMessageBounded.credentialAllows`).
- **A place with no record refuses**, whoever acts
  (`Directory.not_allowsEntityBounded_of_no_record`,
  `Directory.not_allowsMessageBounded_of_no_record`). Take a message
  that is not on the guard list, where no record names a bound, no member
  of staff acts and the credential carries no bound. The answer is then
  the rule's exactly where each place whose bound would apply has a
  record: each place that the entity names, and each place that the
  records of those places give
  (`Directory.allowsEntityBounded_iff_of_no_bound`).
- **An actor whose id is the text `*` is no actor**
  ([Actors and reach](#actors-and-reach)). In a directory with no actor of
  that id, a user of that id is allowed nothing, with the guard list and
  the bounds as without them
  (`Directory.StarFree.not_allowsEntityBounded_of_user_star`,
  `Directory.StarFree.not_allowsOperationBounded_of_user_star`,
  `Directory.StarFree.visibleBounded_eq_nil_of_user_star`,
  `Directory.StarFree.not_allowsMessageBounded_of_user_star`). A member of
  staff of that id acts as no user
  (`Directory.StarFree.not_allowsEntityBounded_of_staff_star`,
  `Directory.StarFree.not_allowsMessageBounded_of_staff_star`). An entity
  that names a place of that id is refused, whoever acts
  (`Directory.StarFree.not_allowsEntityBounded_of_place_star`). No
  completed context gives a place of that id: a context that names an
  actor of that id is not consistent
  (`Directory.StarFree.ne_star_of_mem_placesOf`,
  `Directory.StarFree.not_consistent_of_names_star`).
- **A message on the guard list is granted only by a policy that is held
  everywhere** (`Directory.AllowsMessageBounded.heldIn_nil_of_permits`,
  `Directory.AllowsEntityBounded.heldIn_nil_of_permits`).
- **A credential whose every part is scoped to one place reads nothing
  outside that place.** Where each part gives a carried kind one id, every
  entity that is allowed carries the kind with that id
  (`Directory.AllowsEntityBounded.carries_of_credential`). So a token that
  is scoped to an organisation reads nothing that no organisation owns. A
  second part with no scope would grant that.
- **In a context that is not consistent, no bound of a place applies to a
  message.** Its completed context gives the kind `user` alone, and so no
  place (`Directory.placesOf_completedFor_of_not_consistent`,
  `Directory.allowsMessageBounded_iff_of_not_consistent`).
- **Naming more in a context never allows an entity that was refused**,
  with the guard list and the bounds, where the context that names more
  is consistent and gives a chosen kind no more
  (`Directory.AllowsEntityBounded.of_more`,
  `Directory.AllowsOperationBounded.of_more`).
- A new membership never takes access away
  (`Directory.AllowsEntityBounded.mono`,
  `Directory.AllowsOperationBounded.mono`,
  `Directory.mem_visibleBounded_mono`,
  `Directory.AllowsMessageBounded.mono`), and a kept copy that covers the
  reach gives the same answers
  (`Directory.allowsEntityBounded_withMemberships`,
  `Directory.allowsOperationBounded_withMemberships`,
  `Directory.visibleBounded_withMemberships`,
  `Directory.allowsMessageBounded_withMemberships`). The bounds that apply
  read no membership.
- Among the scopes that records give, an actor of a carried kind other
  than `user` whose scope a request lies in is a place that the request
  names (`Directory.mem_places_of_liesIn_ofRecords`,
  `Directory.mem_placesOf_of_messageLiesIn_ofRecords`). So the rule leaves
  out no bound of a place that the request lies in.

**With bounds, a request is still the check of one policy.** A policy
with bounds allows what the policy and every one of the bounds allow
(`Policy.bounded`, `Policy.allowsEntity_bounded_iff`,
`Policy.allowsMessage_bounded_iff`). It is built with `Policy.both`, and
can be defined where the policy and each bound can
(`Policy.Definable.bounded`). A request on an entity is allowed exactly
when the entity is within the context and the policy in force, with the
bounds that apply, allows it (`Directory.allowsEntityBounded_iff_bounded`,
`Directory.definable_bounded_policyInForce`). A message is allowed
exactly when its own ids repeat the context as it was sent and the policy
in force, with the bounds that apply, allows it
(`Directory.allowsMessageBounded_iff_bounded`,
`Directory.definable_bounded_policyInForceMessage`). The pinned policy of
the reach answers in the place of the policy in force, under the
conditions of [The pinned policy](#the-pinned-policy)
(`Directory.allowsEntityBounded_iff_pinnedEntity`,
`Directory.allowsMessageBounded_iff_pinnedMessage`). The bound of a
credential can be pinned and merged once, as a user's policies are
(`Directory.credentialPinnedEntity`, `Directory.credentialPinnedMessage`,
`Directory.allowsEntity_credentialPinnedEntity`,
`Directory.allowsMessage_credentialPinnedMessage`). The bounds of the
places are found for each entity, so a list has no one policy with them.

`SenecaAccess/BoundsExamples.lean` lays bounds on the actors of
`SenecaAccess/ContextExamples.lean`: a frozen project, a plan without a
feature, a user who may only load, a token that is scoped to one
organisation, a member of staff who acts as a user, a guard list, and the
system's own load. It also shows an entity that names a place and lies
outside its scope, the create of the record of a new project, and a user,
a member of staff and a place whose id is the text `*`.

## Saves

The rule with the guard list and the bounds takes an entity as it is given.
A save does not. It stores an entity that the plugin has filled, and that
entity is the one which is checked (`SenecaAccess/Saves.lean`). This section
is for a request that carries an identification, until its part on the
system's own save.

### An entity carries every kind of where it lies

The ownership fields of an entity name actors, which are its owners
(`Kinds.owners`). An issue with `org_id: acme` and
`project_id: website` names the organisation and the project. The record
of each owner gives a scope. On each save, each empty ownership field is
filled with the id that those scopes give its kind
(`Directory.completion`), and a value that the entity has is kept. The
save is refused unless the result is complete (`Directory.Complete`):
each owner has a record, and the entity carries each pair of the scope of
that record. So a save is refused in three cases.

- A field differs from what a record gives
  (`Directory.not_complete_of_differs`).
- An owner has no record (`Directory.not_complete_of_no_record`). An
  owner whose id is the text `*` has none, in a directory with no actor of
  that id (`Directory.StarFree.not_complete_of_owner_star`).
- The kind of entity has no field for a kind that a record gives
  (`Directory.not_complete_of_no_field`).

The records are read once. A field that is filled may name an actor
whose record gives more. The result is then not complete, and the save is
refused, so nothing is stored half filled. A complete entity is filled
with nothing (`Directory.completion_of_complete`). The records leave no
choice: a complete entity that keeps the values of another agrees with
the completion of the other wherever that has a value
(`Directory.Complete.agrees`).

A complete entity lies in the scope of each of its owners
(`Directory.Complete.liesIn_owner`). So the places whose bounds apply to
it, placed by its other ownership fields alone, are those that it names
(`Directory.Complete.entityPlaces_eq_places`). The bounds of places then
ask of it what they would ask if a bound applied only where the entity
lies in the scope of its place
(`Directory.Complete.forall_entityPlaces_iff`). The three sorts of entity
that name a place and lie outside its scope ([Bounds](#bounds)) each name
the place by an ownership field. None of them is complete, and none is
saved. The record of an organisation or a project names one place more,
its own, by its `id`. The section on records below says what holds of that
place.

### A create is filled, and then checked

Each empty ownership field of a new entity is filled from the completed
context, before the records are read (`Directory.fillFrom`,
`Directory.toStore`). `user_id` is filled from the acting user only
where the kind of entity is configured to say so
(`EntityKind.fillsUser`). The setting is for the kinds of entity that a
user alone owns. A value that the client gives is kept
(`Directory.toStore_of_isSome`), and must still lie within the context: a
create is refused where the client gives an ownership field an id that
differs from the one which the context gives its kind
(`Directory.not_allowsSave_create_of_differs`,
`Directory.within_fill_iff`). The entity as it will be stored is the one
that is checked.

An update is not filled from the context. Its empty ownership fields are
filled from the records alone.

### The record of an organisation, a project or a user

An entity that is the record of an actor carries the actor's kind by its
own `id` (`EntityKind.recordOf`). So the record of the project `website`
lies in the scope of the project, and a role of the project that may save
there could give the project another policy. The rulings close that. Such
a record is created from above, and its policy and its bound are named
from above.

- A create is checked with the record placed by its other ownership
  fields alone (`EntityKind.above`, `EntityKind.placedFor`).
- So is an update that changes a field which names a policy or a bound.
  The configuration lists those fields for each kind of entity
  (`EntityKind.names`, `EntityKind.Renames`).
- So is an update that changes an ownership field, which moves the record
  (`Kinds.Moves`), and so is a remove. Both are ruled as well, after the
  create and the fields that name a policy or a bound.
- Any other update is checked with the record placed as itself, and so is a
  load.

The ownership fields are those of every kind that entities carry
(`Kinds.ownershipFields`), whether or not the configuration has the kind of
entity carry the kind. A directory that is read from the records
(`Directory.ofRecords`) reads the scope of an actor from those fields of its
record, and two records that agree on each of them give the actor the same
scope (`Kinds.scope_congr`). So an update that is placed as the record
itself changes no field from which such a directory reads the scope of its
actor.

Placed by its other ownership fields alone, the record carries its own kind
by no field: for "within", for the policies in force and for the bounds. A
create that is allowed is then allowed by the policy of an actor which the
user's reach holds in a scope that does not give the record's own kind
(`Directory.AllowsSave.heldIn_above_of_create`). So are an update that
changes a naming field (`Directory.AllowsSave.heldIn_above_of_renames`), an
update that changes an ownership field
(`Directory.AllowsSave.heldIn_above_of_moves`) and a remove
(`Directory.AllowsOperationPlaced.heldIn_above_of_remove`). So what a role
of a project grants does not
name the policy of that project: the write is allowed by a policy that is
held above. No user's own policy lets the user choose it either: the user's
own scope gives the kind `user`, so the actor is not the user
(`Directory.ne_user_of_heldIn_of_not_gives`). The theorems are stated of a
kind that the kind of entity carries by no ownership field, and that is not
chosen. The kind that a record is the record of is one, unless the
configuration has the record carry that kind by an ownership field as well.

**In which scope such a write is held.** Each pair of the scope is of a kind
that the record carries by another ownership field, with the id that the
record has in that field, or is of a chosen kind and given by the completed
context (`Kinds.CarriedOrChosen`,
`Directory.AllowsEntityBounded.heldIn_carriedOrChosen`). That holds of a
create, of an update that changes a naming field, of a move and of a remove
(`Directory.AllowsSave.heldIn_carriedOrChosen_of_create`,
`Directory.AllowsSave.heldIn_carriedOrChosen_of_renames`,
`Directory.AllowsSave.heldIn_carriedOrChosen_of_moves`,
`Directory.AllowsOperationPlaced.heldIn_carriedOrChosen_of_remove`). For a
move there are two scopes: one of the record as it is stored, and one of the
record as it will be stored. In a configuration with no chosen kind, each
pair is of a kind that the record carries (`Kinds.CarriedOrChosen.carries`).
So where no kind is chosen and the record of a project carries the
organisation alone, the write is allowed by a policy that is held in the
record's organisation, or everywhere: for a move, one for the old
organisation and one for the new.

Neither condition can be left out. With a chosen kind, a policy that is held
in a scope of that kind alone removes the record of a project and moves it,
where the context gives the scope: the policy is held in no organisation.
And where the configuration has the record of a project carry `user` beside
the organisation, a user's own scope is a scope of the kinds that the record
carries. Where the user's own policy grants the write, the user creates a
project record that carries the user's id in an organisation of which the
user's reach holds no actor, moves it and removes it. It is the scope rule's
answer for any entity that carries `user` beside another kind, which is why
configurations keep the kind `user` off what an organisation owns. Nothing
here requires that of a configuration.
`SenecaAccess/SavesExamples.lean` has both cases, under "A record that
carries a user beside its organisation" and "With a chosen kind".

**An update is of the stored entity** (`Directory.SameEntity`). An update
gives the entity as the store holds it, and the entity that the client
would make of it. The entity as it will be stored has the `id` of the
stored one, so an update that gives the entity another `id` is refused
(`Directory.not_allowsSave_update_of_id_differs`). Without that, the
naming fields could be left alone and the `id` changed. A user with a
role in each of two organisations could store the record of one under the
`id` of the other, and the second organisation would have the policy and
the bound that the first record names, with nothing held above. Seneca's
entity interface gives a client no way to change the `id` of a stored
entity, so the rule refuses nothing that a client can ask through it.

**Why a move and a remove are placed from above.** Each theorem of this
section is of one save. Placed as the record itself, a move would let saves
that are each allowed end where one save is refused. Take a user with a role
of the project `website` of `acme` and a role of `initech`, and nothing
above the project. She moves the record to `initech`, names its policy
there, from above, and moves it back. The project of `acme` then has a
policy that nobody above it named. A remove, a create in `initech` and a
move back end the same way. Where the record of a project may hold a
`user_id`, a role of the project alone is enough: the user adds her own
`user_id`, names the policy by her own policy, and takes the field off
again. Placed from above, the first step of each is refused. An update that
is allowed keeps the `id`, and either keeps each naming field and each
ownership field or is allowed from above
(`Directory.AllowsSave.kept_or_above`). So each write that creates the
record of a place, removes it, moves it, or names its policy or its bound is
allowed by a policy that is held above, at each end. That is what the
theorems give towards a sequence of saves. Nothing here states what the
store holds after a save, so no theorem is of a sequence.

Placed as itself, a record is bound by each place that an ownership field
of it names, where the record's own kind is carried by no ownership field
(`Directory.AllowsEntityBounded.placeAllows_placed`), and a complete one
still lies in the scope of each of its owners
(`Directory.Complete.liesIn_owner_placed`). Placed so, it names its own
place as well, by its `id`. The bound of that place applies to it, and so
do the bounds of the places that the scope of its own actor gives, which
the directory reads from the stored record. The record need not lie in the
scope of its own place for that, and it need not name those places. The
record of the project `scratch` gives a user, and the kind of record
carries none: the record is complete, it lies outside the scope of its
project, and a load of it is refused where the project is shut. A kind of
record that carries no organisation is bound by the organisation that the
stored record gives. `SenecaAccess/SavesExamples.lean` has both. Placed
from above, the record does not name its own place. So the bound of a
project does not bind the move or the remove of the project's record, as
it does not bind the write that names the bound. The bounds of the places
above the project do.

The record of an organisation has no other ownership field, and neither has
the record of a user that lies in no organisation. Placed by its other
ownership fields alone, such a record carries nothing. In a configuration
with no chosen kind, only a policy that is held everywhere creates it, names
its policy or its bound, gives it an ownership field, or removes it
(`Directory.AllowsSave.heldIn_nil_of_create`,
`Directory.AllowsSave.heldIn_nil_of_renames`,
`Directory.AllowsSave.heldIn_nil_of_moves`,
`Directory.AllowsOperationPlaced.heldIn_nil_of_remove`). With a chosen
kind, a policy that is held in a scope of that kind alone does as much,
where the context gives the scope: the examples have a region whose policy
removes the record of an organisation and creates one.

**A record names only a policy that lies above it**
(`Kinds.NamedFromAbove`). Each field that names a policy or a bound names
a stored policy, and the record carries, by its other ownership fields,
every pair that the stored policy carries. The record of the project
`website` of `acme` may name a policy that carries `org_id: acme`, or one
that carries no field. It may not name a policy that carries its own
project. The record of an organisation has no other ownership field, so
the policy and the bound that it names carry none. A field that names a
policy which is not stored refuses the save. The pairs that each stored
policy carries are an argument, a function of the policy's id: how the
store is read for them is not stated.

A stored policy lies no lower than a record that names it. Take a stored
policy that, as an entity, carries no pair but those which that function
gives for its id. An actor whose policy is in force for the stored policy
is in force for each record that names it, placed by its other ownership
fields alone (`Directory.InForce.of_namesAbove`). So nobody's policy is
in force for the stored policy and out of force for the write that names
it. Whether that policy grants either write is for the policy.

**The name is tested again at each read** (`Kinds.namedPolicy`). A ruling
has it: a record that names a policy which its fields from above do not
give holds no policy, and a bound so named refuses. The test of a save is
of the record and of the stored policy as they are at the save. Nothing
here states that a stored policy stays as it was then, so the test of a
read is stated of what is read.

A store of policies gives, for an id, the pairs that the stored policy
carries and what it grants. As it is read, a record holds a stored policy
by a naming field where the field names an id under which that policy is
stored, and the record carries, by its other ownership fields, every pair
that the stored policy carries (`Kinds.namedPolicy_eq_some_iff`). That is
the test of the save: a field with a value holds a policy exactly where
the save's test passes (`Kinds.namesAbove_iff`). So a record holds none by
a field that names a policy which is not stored, or one that carries a
pair which the record's other ownership fields do not give
(`Kinds.namedPolicy_of_not_stored`, `Kinds.namedPolicy_of_not_given`). A
record as an allowed save stores it holds a policy by each naming field
that has a value (`Directory.AllowsSave.namedPolicy_isSome`).

The records are given as a function of the actor: the kind of entity that
the actor's record is, and the record. The stored policy of each actor is
what its record holds by the field (`Kinds.storedBy`), and the policy that
the actor owns is built from it as any stored policy is
(`Policy.ownedByIn`). So an actor whose record names a policy that does
not lie above the record owns the policy that grants nothing, for every
user (`Kinds.ownedByIn_storedBy_of_not_namesAbove`). Each other actor owns
what its own record holds.

The bound of an actor, as its record is read, is the stored policy that the
record holds by the field, as it is built for the acting user
(`Kinds.boundBy`). An actor with no record has none, and neither has one
whose record has no value in the field. A field that names a bound which
does not lie above the record gives the policy that grants nothing
(`Kinds.boundBy_of_not_namesAbove`). There are two cases. The ruling's is a
stored bound that carries a pair which the record's other ownership fields
do not give (`Kinds.boundBy_of_not_given`). The other is a bound under which
nothing is stored (`Kinds.boundBy_of_not_stored`). As the bound of a place
or of a user, the policy that grants nothing refuses every request on an
entity to which the bound applies, and every message that names no entity to
which it applies
(`Directory.not_allowsEntityBounded_of_place_not_namesAbove`,
`Directory.not_allowsEntityBounded_of_user_not_namesAbove`,
`Directory.not_allowsMessageBounded_of_place_not_namesAbove`,
`Directory.not_allowsMessageBounded_of_user_not_namesAbove`). Where the test
passes, the bound is the stored bound as it is built
(`Kinds.boundBy_of_namesAbove`). Built by `Policy.boundByIn` from the stored
policies as the records are read to hold them, a bound that fails the test
would be no bound, which allows more. `Kinds.boundBy` is defined apart for
that reason. For an actor with a record, the two differ exactly where the
test fails (`Kinds.boundBy_eq_boundByIn_iff`).

`SenecaAccess/SavesExamples.lean` has each case, under "The policy that a
record names, at a read". The record of the developers of `website` names
a policy of the project, and holds it. Alice is a developer, and the rule
allows her save of an issue of the project. With a record that names a
policy of `initech`, the role owns the policy that grants nothing, and the
rule refuses the save. The record of `website` names a bound of `acme`
that grants a save and nothing else: the rule with bounds allows an
administrator's create of an issue of the project, and refuses the load.
With a record that names a bound of `initech`, the bound is the policy
that grants nothing, and the create is refused. So it is with a record
that names a bound which is not stored.

The ruling says that the stored policy is read to be built in any case, so
the test reads nothing more. The Lean counts no reads. It states what the
test uses. Of the store, that is what is stored under the id that the
field names, and nothing else (`Kinds.namedPolicy_congr`): the pairs that
a stored policy carries are stored with what it grants. Of the records, it
is the record itself.

A bound that is named, and under which nothing is stored, refuses at a read
as well. The ruling's words are of a policy which the record's fields do not
give, and the Lean makes the test of a read the whole test of the save. A
later ruling has it so: such a bound is the policy that grants nothing, as a
stored bound that cannot be built is. Two points are this specification's
own reading. The records are an argument, and nothing here states that they
are the records from which the directory is read (`Directory.ofRecords`).
And the bounds stay an argument of the rule with bounds (`Limits`): the
theorems on a refusal are of a rule whose bound of the place, or of the
user, is the bound as the record is read.

### Allowed

A save is a create or an update (`Save`). It is allowed
(`Directory.AllowsSave`) when five things hold of the entity as it will
be stored.

- It is complete.
- Each field of it that names a policy or a bound names a stored policy
  that lies above it.
- The operation that the save is, placed as the last section has it, is
  allowed with the guard list and the bounds
  (`Directory.AllowsOperationPlaced`).
- Where the save is an update, it has the `id` of the stored entity
  (`Directory.SameEntity`).
- It is not the record of no actor (`Kinds.StarRecord`).

A save only takes away. One that is allowed is allowed, on the entity as
it will be stored, by the policy that applies
(`Directory.AllowsSave.applies`). No request made with a bounded
credential saves a kind of entity on the configuration's list
(`Directory.not_allowsSave_of_barred`). A new membership never takes a
save away (`Directory.AllowsSave.mono`), and a kept copy that covers the
reach gives the same answer (`Directory.allowsSave_withMemberships`).

**No record of no actor is saved** (`Directory.AllowsSave.not_starRecord`).
An actor whose id is the text `*`, or whose record gives a kind that text
as its id, is no actor ([Actors and reach](#actors-and-reach)), and a
ruling has the plugin refuse to save such a record. The record of no
actor is an entity that is the record of an actor, and holds that text as
its `id`, or in the ownership field of a kind other than the actor's own.
The ownership field of the record's own kind is not read, as it is not
read for a scope: that is this specification's reading of the ruling, and
an example saves the record of an organisation that holds the text as its
own `org_id`. An entity that is not the record of an actor is never the
record of no actor (`Kinds.not_starRecord_of_not_record`).

- A save is refused where the client gives the record of an actor that
  text as its `id`, or in the ownership field of another kind
  (`Directory.not_allowsSave_of_id_star`,
  `Directory.not_allowsSave_of_field_star`). The condition reads the
  entity as it will be stored. So an update that leaves such a value in a
  record is refused as well.
- The condition is the one by which a directory reads a record. Take a
  record that holds each ownership field as the entity does. The entity is
  the record of no actor exactly where the actor of its kind and `id`,
  with that record, is no actor (`Kinds.starRecord_iff_noActor`). So a
  record that is saved is the record of an actor
  (`Directory.AllowsSave.not_noActor`).
- In a directory with no actor of that id, a user of that id saves
  nothing (`Directory.StarFree.not_allowsSave_of_user_star`).

### Memberships

A membership is an entity that carries the ownership fields of the actor
which gains the member, and no other (`Directory.CarriesScopeOf`). A
chosen kind of that actor's scope is carried by no entity, and is left
out: a membership of a duty of `acme` carries the organisation alone.
The save of a membership is allowed when the membership as it will be
stored carries those fields, and the save is allowed as the save of any
entity is (`Directory.AllowsMembershipSave`). How a membership names the
actor that gains the member is not stated, so that actor is an argument.
No membership is saved in an actor whose id is the text `*`, in a
directory with no actor of that id: the actor that would gain the member
has no record
(`Directory.StarFree.not_allowsMembershipSave_of_joined_star`). The member
of a membership is not stated here, so nothing refuses a member of that
id as such. Where the membership carries the member's kind by an
ownership field, it names an owner of that id, and is not complete in
such a directory. Such a member reaches nothing as a user there, and
nothing is reached through it ([Actors and reach](#actors-and-reach)).

So the write of a membership is checked where the joined actor lies. Such
an entity lies in a scope exactly where each pair of the scope is of a
carried kind and is a pair of the actor's scope, or is of a chosen kind
and is given by the completed context
(`Directory.CarriesScopeOf.liesIn_iff`,
`Directory.AllowsMembershipSave.heldIn`).

"The ownership fields of the actor" are read here as the actor's scope.
The scope of an organisation, a project or a user gives that actor
itself. So the membership of the organisation `acme` carries
`org_id: acme`, and the membership of the project `website` carries the
organisation and the project. A role that is held in the organisation and
may save a membership there adds a member to the organisation itself, and
a role of a project adds one to the project. The first ruling's words are
"where the joined actor lies", and a later one has the membership carry
the whole scope of the actor.

"No other" matters. A create is filled from the context, so in the
context of a project a new membership is stored with the project. As the
membership of a role of the organisation it is then refused. Without the
condition, a role of the project that may save in the project would add
a member to a role of the organisation.

A group with no scope carries nothing
(`Directory.CarriesScopeOf.carries_nothing`). An entity that carries
nothing is allowed only by a policy that is held in a scope of chosen
kinds which the completed context gives
(`Directory.AllowsEntityIn.heldIn_chosen_of_carries_nothing`). In a
configuration with no chosen kind, that is a policy which is held
everywhere, as the ruling has it
(`Directory.AllowsEntityIn.heldIn_nil_of_carries_nothing`). With a chosen
kind it need not be: a policy that is held in a scope of chosen kinds
alone is in force for such an entity where the context chooses them.

### The system's own save

A request with no identification that began in this process is the system's
own. A ruling has its save filled and checked. It is filled from the records
as any save is, and from its context where it has one, and it is refused
where what would be stored is not complete. The system policy alone decides
whether it is allowed.

The entity as it will be stored is filled as for a user
(`Directory.systemToStore`): a new entity from the completed context, and
each saved entity from the records of the actors that its ownership fields
name. No acting user is added to what fills a new entity, since the request
carries none. So the system's own save stores what a user's save stores for
a kind of entity that is not configured to fill `user` from the acting user,
for any kind where the completed context gives a user, and for every update
(`Directory.toStore_eq_systemToStore`,
`Directory.toStore_eq_systemToStore_of_user`,
`Directory.toStore_update_eq_systemToStore`). A value that the system gives
is kept (`Directory.systemToStore_of_isSome`). A save with no context has
the empty context. Where the completed context is empty, the save is filled
from the records alone (`Directory.systemToStore_of_completed_nil`). That is
so with the empty context (`Directory.systemToStore_nil`), and in a context
that is not consistent and gives the kind `user` no id
(`Directory.completed_of_not_consistent_of_no_user`).

The save is allowed (`Directory.AllowsSystemSave`) when five things hold.
The entity as it will be stored is complete. Each of its naming fields names
a stored policy that lies above it. The policy that the configuration gives
the system allows the operation on it (`Directory.systemOperation`). An
update is of the stored entity (`Directory.SystemSameEntity`). And the
entity as it will be stored is not the record of no actor. So the save is
refused where what would be stored is not complete, whatever that policy
grants (`Directory.not_allowsSystemSave_of_not_complete`). And a save that
is allowed is, on the entity as it will be stored, a request of the system
that is allowed (`Directory.AllowsSystemSave.allowsOperationFrom`).

No policy of an actor is asked, and neither is "within", the guard list, a
bound, or the placing of a record's writes from above. Two sets of limits
that give the system the same policy answer alike
(`Directory.allowsSystemSave_congr_limits`), and so do two directories that
give each actor the same scope, whatever memberships each holds
(`Directory.allowsSystemSave_of_scope_eq`). The context is read only for
what the save stores: two contexts under which it would store the same
entity answer alike (`Directory.allowsSystemSave_congr_stored`), and an
update reads no context (`Directory.allowsSystemSave_update_congr_context`).
So a context that is not consistent refuses nothing by itself: a new entity
is filled from what such a context completes to, as any create is. Of a save
whose entity as it will be stored meets the other four conditions, the
system policy alone decides (`Directory.allowsSystemSave_iff_systemAllows`).

An entity whose other ownership fields name no actor is complete, since no
record is asked of it (`Directory.complete_of_owners_nil`). So where the
completed context is empty, a new entity of that sort is stored as it was
sent (`Directory.systemToStore_create_of_owners_nil`). Its create is allowed
exactly where three things hold of it: its names lie above it, the policy of
the system allows the create, and it is not the record of no actor
(`Directory.allowsSystemSave_create_of_owners_nil`). For a kind that is not
the record of an actor and has no naming field, that is exactly where the
policy of the system allows the create
(`Directory.allowsSystemSave_create_iff_systemAllows_of_owners_nil`). An
entity that names no place may still name an actor: a user is no place
(`Kinds.places`), so a profile that names a user with no record names no
place, and is not complete.

Five rulings fix the details of the system's own save. The first is which
conditions the system's own save keeps: what may be stored is the same for
every save (complete, naming only stored policies that lie above the record,
never the record of no actor, and with every update keeping the stored
entity's `id`), while the system policy alone decides who may save. The
second is that only a new entity is filled from the context, for a user as
for the system: an update by the system is filled from the records alone.
The third is that no acting user is among what fills a new entity, and the
fourth that a save with no context has the empty context. The fifth is that
the context fills, and is asked nothing else: a value that the system gives
is kept, and need not lie within the context. It follows that the system's
own save may store a new entity that names no actor, as it was sent.

A save is one of three, by where it comes from (`Directory.AllowsSaveFrom`):
one that carries an identification, the system's own, and one with no
identification that arrived from outside, which is refused
(`Directory.not_allowsSaveFrom_outside`). The ruling says that every entity
which is saved through the plugin is then true to where it lies, which the
bound of a place rests on. The Lean states four things of the entity that an
allowed save stores, from wherever the save comes (`Directory.storedFrom`).
It carries every kind of where it lies
(`Directory.AllowsSaveFrom.complete`). So it lies in the scope of each actor
that its ownership fields name (`Directory.AllowsSaveFrom.liesIn_owner`).
Placed by its other ownership fields alone, the places whose bounds apply to
it are those that it names
(`Directory.AllowsSaveFrom.entityPlaces_eq_places`). And it is not the
record of no actor (`Directory.AllowsSaveFrom.not_starRecord`). None of this
says that every stored entity was saved so.

The system's own save of a membership asks, as a user's does, that the
membership as it will be stored carries the ownership fields of the actor
that gains the member (`Directory.AllowsSystemMembershipSave`). Statement 66
does not speak of memberships. Statement 77 has what may be stored the same
for every save, which this specification reads of a membership too.

`SenecaAccess/SavesExamples.lean` has the cases, under "The system's own
save". In the context of the project `website`, the system's create of an
issue is stored with the organisation and the project. A policy of the
system that grants a save allows it, while the project is frozen and alice's
create is refused. With no context, an issue that names the project alone is
stored with the organisation that the record of the project gives, and an
issue that names no actor is stored with none. Both saves are allowed. Under
a policy of the system that grants everything, four creates are refused,
since what would be stored is not complete: a profile that names a user with
no record, which names no place, an issue that names a project and an
organisation other than the project's own, an issue of a project with no
record, and a note, whose kind has no field for the organisation. Under a
policy of the system that grants a load alone, the save is refused. In the
context of `website` the system creates an issue of another project, which
alice does not. In a context that is not consistent and names no user, the
new issue is stored with no place, and the save is allowed. The system
creates the record of a project, and names a policy of the organisation for
one, and no policy that is held above is asked. Under the policy that grants
everything it is refused a name that does not lie above the record, a name
under which nothing is stored, the record of no actor, and an update that
would store an entity under the `id` of another. With no context, a profile
that alice's create fills with the acting user is stored by the system with
no user. The create of the issue is shown from each of the three. The
system's own is allowed by the policy of the system, where the project is
frozen. Alice's is allowed by the rule where there is no limit, and is
refused where the project is frozen. One that arrived from outside is
refused. And the system saves a membership of the developers of `website`
that carries the organisation and the project, and not one that carries the
organisation alone.

### What the examples show, and what is not stated

`SenecaAccess/SavesExamples.lean` makes saves among the actors of
`SenecaAccess/ContextExamples.lean`: an issue that is filled from the
records and from the context, a profile that is filled from the acting user,
a task of a project whose record names a user, the record of a new project,
a record that names a policy, an update that gives a record the `id` of
another, the move of a project to another organisation, the remove of its
record, a user who may not name her own policy or move her own record, and
the memberships of a role of a project, of a role of an organisation, of an
organisation, of a project and of a group with no scope. It also shows the
records of no actor that are refused, a record that holds the text `*` in
the field of its own kind, and a membership in a group of that id. Its last
two parts are for the test of a name at a read and for the system's own
saves, and this section describes the examples of each where it states them.

Some of what bears on a save is not stated. A remove is not a save, and
neither is a load: each is checked as the operation that it is, placed as
this section has it (`Directory.AllowsOperationPlaced`), and the system's
own against the policy of the system (`Directory.AllowsOperationFrom`). An
update is given the stored entity: that the store holds it under the `id` is
for the plugin, which reads it by the `id` that the client sends. Which of
the two a save is, is given as well: that a create is of an `id` which the
store does not hold is for the plugin too. Nothing ties a stored membership
to the memberships of the directory, or a stored policy to the policy that
its actor owns. And nothing says that every stored entity was saved so: an
entity that was written before the plugin was installed, or behind its back,
is outside what is proved.

## The plain check and faster methods

The plain check is this specification read as a procedure. For an entity
operation, it gathers the facts and asks the policy, for each entity that
the operation is passed (`Policy.check`, `Policy.AllowsOperation`). For a
list, it does so for each entity the store returns, one at a time
(`Policy.visible`). For a message that names no entity, it gathers the
message, the system values and the actor's record, and asks the policy as
it is written (`Policy.checkMessage`).

Those are the checks of one policy. For a request in a context, the plain
check first finds the policy to ask. It completes the context, walks the
memberships for the reach of the user, and merges the policies in force:
for the entity of an operation, for each entity of a list in its turn, or
for the message (`Directory.AllowsOperationIn`, `Directory.visibleIn`,
`Directory.AllowsMessageIn`). An entity must also be within the context,
and the own ids of a message must repeat the context as it was sent. It
then finds the bounds that apply, and asks each of them in its turn: for a
list, those of the places that each entity names
(`Directory.AllowsOperationBounded`, `Directory.visibleBounded`,
`Directory.AllowsMessageBounded`).

The plain check is the reference, and an implementation keeps it as its
fallback. It is too slow for real use, most of all for a list, where it
reads and checks every entity the query matches. So an implementation
answers by faster methods where it can. Those are its optimisations: a
prepared policy, a kept answer, a narrower query to the store. Three rules
hold for every one of them.

- **A faster method gives the same answers.** For every policy and every
  request, it answers as the plain check does. A method that only chooses
  which entities to read reads every entity the plain check would return,
  and may read others, and the plain check then runs on each entity read.
- **The specification states it first.** A faster method is defined here,
  with a theorem that it agrees with the plain check, before it is
  implemented. An optimisation that is not stated and proved here is not
  part of SenecaAccess.
- **The implementation is held to it.** It keeps the plain check beside
  each faster method, can turn each method off, and is tested on both
  paths against the cases this specification checks. Where the two paths
  differ, the plain check is right.

Seven faster methods are stated here. The pinned policy of a reach is
under [The pinned policy](#the-pinned-policy), beside the rule that it
answers for: it merges the policies of a reach once, where the plain
check finds the policies in force for each entity in its turn. The bound
of a credential is pinned and merged in the same way. Five more
follow: the prepared policy, a kept copy of a user's reach, an entity
that is read at the fields which a check asks, a condition that the store
is sent with the query, and an answer that is given before an entity is
read. A store that reads by key answers a condition by a plan of reads.
The condition that is sent for a policy, and the answer before a read,
are both under [The policy's condition](#the-policys-condition). Every
ruling that the specification states is stated here in full.

Two things that are declared bear on what a store is sent. A condition that
the application declares for a derived value narrows it. A helper field lets
an index of its own serve a clause that fixes the fields which the helper is
worked out from. Both are under [Declared conditions and helper
fields](#declared-conditions-and-helper-fields).

A list may be asked for with a limit, as a count, or page by page. What each
of those means, and what a store may take of it, is under [Limits, order and
counts](#limits-order-and-counts).

The seventh is what else a process may keep between requests: the policy of
each actor, the actors in force, and answers that it has worked out. It is
stated as conditions under which what is kept answers as a fresh read does
([Kept copies](#kept-copies)), and the first rule above is proved of it
under those conditions only. That section says as well what a stamp gives of
a copy, and what more is asked before copies that hold what a request's
stamps count meet those conditions. A stamp alone does not give them. In the
examples there, a request whose numbers are read while a change is under way
is allowed as the plain check allowed before the change, and the plain check
refuses it from then on. Another is handled while the user's reach and a
policy change, and is allowed what the plain check refuses at every moment.

### The prepared policy

The rule reads every pattern of a policy. An implementation keeps the
patterns in patrun routers, and asks the routers
(`SenecaAccess/Prepared.lean`). What a router saves is patrun's part, and
is not stated here. What is stated is that the answers are the same.
Three forms are given. Each is for a policy that can be defined
(`Policy.Definable`), holds for every key order, and is proved to give the
answers of the rule and of the entity check. The plain check asks nothing
else of a policy: it asks `Policy.AllowsEntity` of each entity, and
`Policy.AllowsMessage`, which is the rule on the gathered query, of a
message that names none. So a form that answers as they do answers as the
plain check does.

The condition is needed. With a pattern that gives a key twice, or that has
an empty key, a router can answer otherwise than the rule, and the last
examples of `SenecaAccess/PreparedExamples.lean` show both. The plain check
answers for any policy. So a policy is prepared only once it can be
defined: `Policy.define` refuses any other, and a stored policy that cannot
be defined is not built. The proofs use no more of the condition than that
each pattern gives each key once and has no empty key.

- **A router for each clause.** The granted patterns of a clause go in one
  router, and its excluded patterns in another. The policy allows a query
  exactly when, for some clause, the first router finds something and the
  second finds nothing (`Policy.allows_iff_find`).
- **One router for all the clauses.** Every granted pattern goes in one
  router. A router keeps one data value for a pattern, and two clauses can
  grant the same pattern, so the data of a pattern is the list of the
  places of the clauses that grant it (`Policy.grantRouter`). patrun's
  `collect` gives the data of every pattern that matches. The places it
  gives are those of the clauses that grant the query
  (`Policy.mem_collect_grantRouter`), and the policy allows the query
  exactly when one of those clauses does not exclude it
  (`Policy.allows_iff_collect`).
- **A stored policy, prepared once for every user.** The router holds the
  pairs of each granted pattern that have a value, and the data of a
  pattern also lists the keys that were left open
  (`StoredPolicy.grantRouter`). What `collect` gives is then tested for
  the user: each open key has the user's id. What is built for a user
  allows a query exactly when some place that passes that test names a
  clause that, filled for the user, does not exclude the query
  (`StoredPolicy.allows_iff_collect_of_build`).

The entity check asks an exclusion in its own way: a pair whose key was
left out counts as met. A router that holds the exclusion as it was
written does not do that. So an exclusion is prepared without the keys
that were left out (`withoutKeys`, `answerable_eq_withoutKeys`). That is
once for each set of the policy's keys that is left out, and not once for
each request (`Policy.allowsEntity_iff_find`). In the forms with one router,
the clauses that `collect` names are each tested against their own
exclusion, asked as the entity check asks it
(`Policy.allowsEntity_iff_collect`,
`StoredPolicy.allowsEntity_iff_collect_of_build`). A message that names no
entity is asked by the rule itself, so the forms above serve it as they
stand.

`SenecaAccess/PreparedExamples.lean` holds one pattern that two clauses
grant, prepares one stored policy for two notes, and prepares an exclusion
without a key that was left out. It ends with two policies that cannot be
defined, for which a router answers otherwise than the rule.

### A kept copy of the reach

Walking the memberships at each request costs a read for each step. A copy
that is kept for the user saves the walk. The copy holds memberships, and
nothing of any record. The records, and so the scopes, are read as they
are at the request.

A copy covers the reach of a user when it holds only memberships, and
holds every membership of each actor that the user reaches
(`Directory.Covers`). A copy that covers the reach gives the reach that
all the memberships give: an actor is held in a scope by the one exactly
when it is by the other (`Directory.heldIn_withMemberships`,
`Directory.mem_reach_withMemberships`). So the policy that applies answers
the same, for the rule, an entity, a message that names no entity, an
operation and a list (`Directory.allows_applies_withMemberships`,
`Directory.allowsEntity_applies_withMemberships`,
`Directory.allowsMessage_applies_withMemberships`,
`Directory.allowsOperation_applies_withMemberships`,
`Directory.visible_applies_withMemberships`).

The same holds in a context. A copy that covers the reach leaves the same
policies in force, and changes no answer for an entity, an operation, a
list or a message (`Directory.inForce_withMemberships`,
`Directory.allowsEntityIn_withMemberships`,
`Directory.allowsOperationIn_withMemberships`,
`Directory.visibleIn_withMemberships`,
`Directory.inForceMessage_withMemberships`,
`Directory.allowsMessageIn_withMemberships`). The completed context is
found from the records, and reads no membership
(`Directory.completed_withMemberships`,
`Directory.completedFor_withMemberships`).

Which copies cover a reach depends on the records, since the records say
which actors are reached. So a copy can stop covering a reach when a
record changes, though no membership was written. A faithful copy depends
on no record. It lists exactly the memberships of the actors that the
memberships lead to from the user, whatever records there are
(`Directory.Faithful`), and it covers the reach under any records
(`Directory.Faithful.covers`). A copy covers the reach under every state
of the records exactly when it holds only memberships, and holds every
membership of each actor that the memberships lead to
(`Directory.covers_of_any_records_iff`). So a copy that is to cover the
reach after any change of a record holds the memberships of the faithful
copy at least. `Directory.keptCopy` gives the faithful copy from the
memberships (`Directory.faithful_keptCopy`), so a copy that is kept can be
compared with it. `SenecaAccess/ReachExamples.lean` has a copy that covers
a reach and is not faithful, and a change of one record after which it
covers no longer.

The specification gives a condition under which a copy loses nothing. The
condition is enough, and it is not the least: the examples have a copy
that does not cover a reach and gives the same reach. The specification
does not say how a copy is kept as memberships and records change. A copy
that no longer covers the reach can allow what the memberships no longer
allow, and can refuse what they allow. The examples show each for a reach.
By a copy that was made before a membership was removed, a user still
reaches an organisation that the memberships no longer give her. By the
copy that the change of a record left short, she does not reach an
organisation that the memberships give her.

What else a process may keep between requests, and what a stamp gives of a
copy that is used, is under [Kept copies](#kept-copies).

### Reading only the fields that a check asks

The plain check is passed the whole entity. A store can often give part of
an entity for less, and a list pays that for every entity that it reads.
So an implementation may ask the store for some fields alone, where the
check reads no other (`SenecaAccess/Depends.lean`,
`SenecaAccess/Reads.lean`).

The entity check of one policy reads an entity at each field of a stored
record and each derived value that the policy names, and at the mark of
each record that one of its exclusions names (`Policy.reads`). The mark
says whether the record was passed. Two entities that agree there get the
same answer (`Policy.allowsEntity_congr_entity`). So an entity that is cut
down to those keys, or to those and more (`onlyKeys`), gets the answer
that the whole entity gets (`Policy.allowsEntity_onlyKeys`,
`Policy.allowsOperation_onlyKeys`), and a list of entities that are cut
down so is the list of the whole entities, cut down
(`Policy.visible_onlyKeys`).

Of the message, the check reads the keys that the policy names
(`Policy.allowsEntity_congr_message_keys`). Of the actor's facts, it reads
each field of a stored record and each system value that the policy names,
and whether the facts state the mark of each record that an exclusion
names (`Policy.allowsEntity_congr_actor`). The check of a message that
names no entity reads the same keys of the two, and no mark
(`Policy.allowsMessage_congr`).

A request in a context reads the ownership fields too
(`Kinds.ownership`): the field by which the kind of entity carries each
kind, which is `id` for the kind that the entity is the record of.
"Within", "lies in", which policies are in force and which bounds apply
are read from those fields, and from nothing else of the entity
(`Kinds.within_congr`, `Kinds.liesIn_congr`, `Directory.inForce_congr`,
`Directory.entityBounds_congr`). So an entity that is cut down gets the
same answer where the keys that are kept hold the ownership fields, and
each key that the policy of an actor which is in force for the entity
reads (`Directory.allowsEntityIn_onlyKeys_inForce`). Which actors are in
force depends on the entity. The actors of the user's reach are all of
those that can be, so keys that are found for the user serve every entity:
for one entity, for an operation and for a list
(`Directory.allowsEntityIn_onlyKeys`,
`Directory.allowsOperationIn_onlyKeys`, `Directory.visibleIn_onlyKeys`).
With the guard list and the bounds, the keys hold as well what each bound
reads that applies to an entity which is checked
(`Directory.allowsEntityBounded_onlyKeys_inForce`,
`Directory.allowsEntityBounded_onlyKeys`,
`Directory.allowsOperationBounded_onlyKeys`,
`Directory.visibleBounded_onlyKeys`). Which bounds apply depends on the
entity too, so those keys are not found for the user alone. The system's
own request, on an operation as it is given, is checked against the policy
that the configuration gives the system, and reads what that policy reads
(`Directory.allowsOperationFrom_onlyKeys`).

Four things lie outside those theorems.

**The check of a save reads more of the stored entity**
(`Directory.AllowsSave`). It compares the `id` of the two entities. For the
record of an actor it compares each field that names a policy or a bound,
and each ownership field of the configuration, to tell whether the update is
placed from above. And the bounds that it asks are those which apply to the
stored entity as the update places it. A record that carries its own kind by
a field as well lies in other places when it is placed from above, so other
bounds may apply to it then. An update gets the same answer of a stored
entity that is cut down, and so does the update of a membership, where the
keys that are kept hold four things besides the keys that the policies of
the reach read (`Directory.allowsSave_update_onlyKeys`,
`Directory.allowsMembershipSave_update_onlyKeys`). They hold `id`. For a
kind that is not the record of an actor, they hold its ownership fields. For
the record of an actor, they hold each field that names a policy or a bound
and each ownership field of the configuration. And they hold what each of
those bounds reads. Without them the answer may differ.
`SenecaAccess/ReadsExamples.lean` has an update that takes the policy from
the record of a project. A developer of the project is refused it. With the
stored record cut down to the keys of a load, the field is gone from both
entities, and the same update is allowed. It has an update that takes a
`user_id` from such a record too, which the kind of record does not carry:
the developer is refused that move, and is allowed it where the stored
record is cut down to the fields of its own kind. And it has an update that
gives an issue a title, which is refused of the stored issue without its
ownership fields, and of the stored issue without its `id`. Nothing is said
of the entity that is sent: a save stores it whole. And nothing is said of
what the check of the system's own save reads
(`Directory.AllowsSystemSave`).

**The remove of a record reads the record as it is placed from above**
(`Directory.AllowsOperationPlaced`). The remove of the record of an actor is
checked with the record placed by its other ownership fields alone, so the
kind that it is checked as is not the kind of the record. A remove gets the
same answer of a stored record that is cut down, where the keys that are
kept hold the ownership fields of the kind as the remove places it, each key
that the policy of an actor of the reach reads, and what each bound reads
that applies to the record so placed
(`Directory.allowsOperationPlaced_remove_onlyKeys`). Where the kind carries
its own kind by no field, those ownership fields are among the ownership
fields of the kind (`Kinds.ownership_above_subset`), so the ownership fields
that a load reads serve a remove as well. The bounds are another matter:
nothing here compares the bounds that apply to the record as a remove places
it with those that apply to it placed as itself. Where the kind carries its
own kind by a field as well, the ownership fields from above are not among
those of the kind. `SenecaAccess/ReadsExamples.lean` has the record of a
project that lies in a project. Cut down to the ownership fields of its
kind, it names no project. A developer of the project above is then refused
the remove that the whole record is allowed. And where that project is
frozen, a member of the organisation is allowed the remove that the whole
record is refused.

**The check that is passed names tests every name** (`Policy.check`). It
tests them before it gathers the facts, whether the policy reads a name or
not. So where a name breaks a condition the check is an error, which the
rule on an entity that is cut down does not give. Where the names meet the
seven conditions, the check gives the answer of the entity that is cut down
(`Policy.check_eq_onlyKeys`). The calling code may then pass shorter lists,
and the check gives the answer that it gives of the whole lists
(`Policy.check_cut`). The shorter lists hold the fields of the entity and
the derived values whose keys are kept (`cutFields`, `cutDerived`), and each
record of which the mark or the key of a field is kept, whole
(`cutRecords`). The condition is on the names of the whole lists.
`SenecaAccess/ReadsExamples.lean` has a field with a wrong name that the
policy does not read: the check of the whole lists is an error, and the
check of the shorter lists, which do not hold the field, answers. Parity is
therefore stated for a store in which every entity is well named.

**A derived value is not a field of the store.** The calling code works
it out and passes it, and this specification does not say from which
fields. So a `%` key that a policy reads stands for those fields, and they
are in no list here.

The keys that a policy reads are enough. They are not the least for every
policy. `SenecaAccess/ReadsExamples.lean` has a policy that loads an issue
unless the issue is secret, and unless its owner is blocked, and each of its
three keys is needed. Without the field `status`, the secret issue is
loaded: an exclusion does not match a field that has no value. Without the
mark of the owner's record, an open issue is refused: the pair that tests
the owner is left out of the exclusion, and what is left of the pattern
matches every issue. Without the field `blocked` of the owner's record, the
issue of a blocked owner is loaded. And without its project, an issue is not
within the context of the project. But a policy whose second pattern grants
nothing that its first does not reads a key that changes no answer. And the
keys of an actor that is in force for no entity of a request are not needed:
in the context of one organisation, an issue is loaded without the field
that the user's policy in another organisation reads. A policy that names a
field of the actor's record reads that key of an entity too, and an entity
that the core writes from lists whose names meet the conditions has no value
for it, since no record that is passed is named `actor`
(`queryOf_checkedFacts_of_not_passed`).

The theorems on a request in a context are stated of the entity as a query,
where the fields of a record and its mark are keys among the others. Only
the check of one policy is stated of the lists that the calling code passes
(`Policy.check_cut`), with each record passed whole or not at all. How a
store is asked is not stated. Which keys the policies of a reach read
depends on the reach, so the keys to ask for are found for a user, or for
every stored policy at once. Which bounds apply is read from the ownership
fields of the entity. So it is not known before the entity is read, and no
theorem gives the keys of the bounds from the configuration alone.

### A condition that the store is sent

The plain check of a list reads every entity that the application's query
matches. A store can be sent a condition with the query, so that it reads
fewer (`SenecaAccess/Condition.lean`).

A **condition** is a test of one entity. It has eight forms: every entity
satisfies it, no entity does, a field equals a value, a field is one of some
values, a field has a value, and "and", "or" and "not" of conditions
(`Condition`, `Condition.Holds`). A test on a field that has no value fails,
and "not" of that test passes. A value of one type is never equal to a value
of another. A condition reads an entity at the fields that it names, and at
nothing else (`Condition.holds_congr`). It names a field by any text. It is
a condition **of stored fields** when each field that it names is a field
name by the grammar of [Keys](#keys) (`Condition.WellNamed`). Such a
condition tests the fields of the entity that is checked, and no field of a
record that is passed with it.

A condition is **sound** for a check when every entity that the check allows
satisfies it, and **exact** when the entities that satisfy it are those that
the check allows (`Condition.Sound`, `Condition.Exact`). Each is stated as
well among the entities that the application's query matches
(`Condition.SoundOn`, `Condition.ExactOn`). One condition is **weaker** than
another when every entity that satisfies the other satisfies it, and a
condition that is weaker than a sound one is sound (`Condition.Weaker`,
`Condition.Sound.weaker`).

Each store declares what it can test: "one of", "or" and "not"
(`Abilities`). A condition that the store cannot test is made weaker before
it is sent (`Condition.weaken`, `Store.sent`).

- "One of" becomes an "or" of equalities where the store tests "or", and
  otherwise the test that the field has a value.
- An "or" that the store cannot test becomes a condition that every entity
  satisfies.
- A "not" that the store cannot test becomes one as well.

Under a "not" it goes the other way. A test that the store cannot make
becomes one that no entity passes, so that the "not" of it is weaker, and
not stronger. The condition that is sent is one that the store can test
(`Condition.fits_weaken`), and it is weaker than the condition
(`Condition.weaken_weaker`), so it is sound where the condition is
(`Condition.Sound.weaken`). It is of stored fields where the condition is
(`Condition.WellNamed.weaken`). A condition that the store can test is sent
as it is (`Condition.weaken_of_fits`, `Store.sent_of_fits`).

What is sent is not always the strongest condition that the store can test.
`SenecaAccess/ConditionExamples.lean` has two cases. "One of" a single
value, for a store with neither "one of" nor "or", is sent as "has a value",
though the store can test the equality. An "or" of two values of one field,
for a store with "one of" and no "or", is sent as a condition that every
entity satisfies, though the store can test "one of" the two. What is
smallest is said of the policy's condition before it is made weaker for a
store ([The policy's condition](#the-policys-condition)), and is not said of
what a store is sent.

A store has its own reading of a condition (`Store`). It **keeps the
contract** when, for every condition of stored fields that it can test, it
gives every entity that satisfies the condition as this specification reads
it. It may give more (`Store.Keeps`). Nothing is asked of it for a condition
that names what is no field of the entity.

**A sound condition changes no list.** Where the store keeps the contract,
and the condition is of stored fields and is sound for the check, the
entities that the store gives, each checked, are the entities that the
application's query matches, each checked (`Store.filter_read`). The final
check is never skipped. So a condition that is sound and not exact costs
time, and changes no list. The theorem is stated for the list of one policy,
for a list in a context, and for a list with the guard list and the bounds
(`Policy.visible_read`, `Directory.visibleIn_read`,
`Directory.visibleBounded_read`). Where the store makes the test of the
condition that it is sent as this specification does, and that condition is
exact for the check, what the store gives is already the list
(`Store.read_eq_filter_of_exact`).

The theorems are of entities as the rule reads them, and the rule tests no
name. The check that is passed names tests every name, and is an error where
one is wrong (`Policy.check`). An entity that the store does not give is
never checked, so its error is never given.
`SenecaAccess/ConditionExamples.lean` has two issues of which the second has
a field with a wrong name. The plain check of the two is an error. The list
that is read with a sound condition is not, since the store does not give
the second. Parity is therefore stated for a store in which every entity is
well named: where the names that are passed are well formed, the check that
is passed names gives the rule's answer (`Policy.check_of_wellNamed`).

How a condition is made weaker is proposed, and the theorem does not turn on
it: any condition of stored fields that the store can test and that is sound
changes no list (`Store.filter_test`). Two other ways to send a condition
are stated, each with that theorem.

- A condition is sent in parts, one read for each part (`Condition.parts`,
  `Condition.holds_iff_parts`, `Store.readParts`, `Store.filter_readParts`).
  An "or" at the top of a condition gives the parts of its two sides, and an
  "and" at the top gives a part for each pair of the parts of its sides. The
  condition that no entity satisfies has no part.
- A store is sent what every part of the condition asks (`Condition.shared`,
  `Condition.shared_weaker`, `Store.filter_read_shared`).

Of a third way the conditions alone are stated: conditions that differ in
the value of one field alone are one condition, with "one of" for the field
(`Condition.holds_any_and_equals_iff`). Nothing here rewrites a condition
so.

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
specification's for a field name (`Store.keeps_ofTests_iff_exact`).
`SenecaAccess/ConditionExamples.lean` has two stores that do not keep the
contract: one with a looser test of one field that declares "not", and one
whose test of equality never passes. Each loses every issue that the plain
check shows.

A store in which a field with no value fails every test, "not" of one
included, is outside that shape, and no reading of it is stated. What is
proved for it is of conditions alone: "has no value, or is not" is "not", as
this specification reads the two (`Condition.holds_not_equals_iff`,
`Condition.holds_not_oneOf_iff`).

A store's reading is taken here as a test of the entity as this
specification reads it. A stored item can hold what the specification does
not count as a value, and a store's own test can turn on that. One theorem
is stated for such a store, of one read with one condition: where the store
gives each item whose entity satisfies a sound condition, the entities of
the items that it gives, each checked, are the list
(`filter_map_filter_of_gives`). The theorems for a list in a context, and
for a store that reads by key, are not stated in that form.

The first condition is the context's. For each kind that the context names
and the kind of entity carries, the ownership field equals the context's id
(`Kinds.withinCondition`). An entity satisfies it exactly when it is within
the context (`Kinds.holds_withinCondition_iff`). So it is sound for a
request in that context (`Directory.sound_withinCondition`,
`Directory.sound_withinCondition_bounded`). In a configuration that is well
named it is a condition of stored fields
(`Kinds.wellNamed_withinCondition`). So where the store keeps the contract
and the configuration is well named, a list that is read with it is the
plain check's list (`Directory.visibleIn_read_withinCondition`,
`Directory.visibleBounded_read_withinCondition`). The second is the policy's
([The policy's condition](#the-policys-condition)).

`SenecaAccess/ConditionExamples.lean` has four issues, one of them with no
status. A condition that asks for "one of", "or" and "not" is sent whole to
a store that tests all three. A store with no "or" is sent the part that
stands beside the "or", and gives one issue more. Sent the condition in
parts, the same store gives the two issues that satisfy it. A store whose
test of the status passes every entity keeps the contract while it declares
no "not". Sent "not closed", it gives all four issues, and the final check
leaves the three that the plain check shows. With "not" declared, the same
tests give none of the three. A store that holds a null under the status,
and whose own test that an item has a status passes the null, gives one item
more than this specification's test does, and the final check refuses it.

### A store that reads by key

Some stores read by key alone. A read names an index and gives each
attribute of its partition key by equality, and the store charges for every
entity that the read passes over. On such a store a weaker condition is not
free, and at the far end it is a scan of a table. A store that reads by key
refuses a request that it cannot answer from a key, before anything is read
(`SenecaAccess/Keyed.lean`).

So the keys are declared for each kind of entity (`Index`, `Keys`): the
indexes, the key of the table among them, each with the attributes of its
partition key and of its sort key; the attributes that every entity of the
kind is required to carry; and the values that a key can hold. An index
holds an entity exactly where every key attribute of the index has a value
that a key can hold (`Keys.holds`).

The configuration may declare an attribute required for a kind of entity, so
that an index whose key holds the attribute can serve a list that does not
test it, once every stored item has been checked to carry it. A required
attribute that a clause does not fix serves in the sort key of an index
alone: a read gives each attribute of a partition key by equality, so the
clause has to fix those (`Keys.canServe`). To carry a required attribute is
to have a value for it that a key can hold. And that every entity of the kind
carries each one is a hypothesis of the theorems for a list (`Keys.Carries`).
Refusing a save that lacks a required attribute is not stated here.

A list is planned before anything is read. The condition comes as clauses,
of which an entity that the check allows satisfies one. They are the parts
of a condition (`Condition.parts`, `Condition.SoundOn.parts`). A **plan** is
one read by key for each clause (`KeyedRead`, `Keys.plan`): an index, a key
condition, and the clause as the filter. An index **can serve** a clause
where it has a partition key, the clause fixes every attribute of that key,
and each attribute of its sort key is fixed by the clause or required of
every entity (`Keys.canServe`). A clause fixes a field by an equality at its
top, or under an "and" at its top, with a value that a key can hold
(`Condition.fixed`, `Keys.fixedValue`). The read is on the first declared
index that can serve the clause (`Keys.readOf`). Its key condition gives the
partition key, and the attributes of the sort key from the first, for as
long as the clause fixes each (`Keys.keyOf`).

Where some clause has no index that can serve it, the list is **refused**,
and nothing is read (`Keys.plan_eq_none_iff`, `Keys.list_eq_none_iff`). A
plan exists exactly when each clause has a declared index that can serve it
(`Keys.plan_isSome_iff`). That is worked out from the declared keys and from
the pairs that each clause fixes, so a policy can be tried against the keys
of a store before it is used. Each read of a plan is keyed: it gives every
attribute of the partition key of its index (`Keys.keyed_of_plan`). A clause
that fixes no key has no index that can serve it. So a clause that every
entity satisfies refuses a list, and the condition that no entity satisfies
has no part, and so no read.

**A list that is not refused is the plain check's list.** Where the store
keeps the contract, a read that serves a clause and has a filter of stored
fields gives every entity that satisfies the clause and carries each
required attribute (`Keys.Carries`, `Keys.gives_of_serves`). So where the
store keeps the contract, the filter of each read is of stored fields, every
entity of the kind carries each required attribute, each clause is served by
a read, and the clauses are sound together for the check, the entities that
the reads give, each once and each checked, are the plain check's list
(`Keys.filter_readPlan`). The filter of each read of a plan is its clause
(`Keys.filter_mem_of_plan`). So a list that is not refused is the plain
check's list where each clause is of stored fields (`Keys.list_eq_some`),
and so is the list of a sound condition of stored fields that is planned by
its parts (`Keys.list_parts_eq_some`). The theorem is stated for the list of
one policy, for a list in a context, and for a list with the guard list and
the bounds, each with the application's query as a test of what the reads
give (`Keys.filter_readPlan_asked`, `Policy.visible_readPlan`,
`Directory.visibleIn_readPlan`, `Directory.visibleBounded_readPlan`). As
with a condition that is sent, the theorem is of entities as the rule reads
them: parity with a check that tests names is for a store in which every
entity is well named.

The contract is asked of the store's reading of a filter alone. What an
index holds, and which entities have the values of a key condition, are as
this specification reads them.

`SenecaAccess/KeyedExamples.lean` has a table of issues that is keyed by the
organisation, with an index by the project and one by the assignee, which
not every issue has. A clause that asks for an organisation is served by the
table, and one that asks for an assignee by that index. An index whose sort
key not every issue carries cannot serve a clause that does not fix it. A
list of those two clauses reads four issues of five, each once, and shows
three. A list with a clause that asks for the open issues is refused: no
index is keyed by the status. Where the application asks for the open
issues, its query is a test of what the reads give, and the list is the open
issues, each checked.

### The policy's condition

The condition that a list is read with is worked out from the policy, before
the store is read (`SenecaAccess/Known.lean`). A list selects the smallest
superset of entities from the store that what is known before the read
determines, and this section says what is smallest.

**What is known.** Before the store is read, the message is known, and so
are the facts about the request: the system values, and the fields of the
actor's record. A record that the calling code passes once for the whole
request is known as well, where it passes that same record with every entity
(`Known`). That is a hypothesis of each theorem here that compares a
condition with the check of an entity, and it is stated of one entity. An
**entity of the request** holds each such record as the request holds it,
and holds nothing under the record of the actor (`Known.Of`). A theorem for
a list asks it of each entity that the application's query matches. Each key
that a policy may name then reads one of three things (`Known.factOf`):

- A key of the message and a system value are **known**. So is a stored key
  for which the facts about the request have a value, and a field of a
  record that is settled before the read: the actor's, or one that is passed
  once.
- Any other `@` key with no `.` reads a **field** of the entity itself,
  which a store can test.
- A derived value is **unread**, and so is a field of a record that is
  passed with one entity. Nothing is known of it, and no store can test it.

**The condition of a pattern.** A granted pattern whose known pairs fail can
match for no entity of the request, and is dropped. A pattern that is left
gives one test for each of its pairs on a field of the entity itself: a
value gives "the field equals the value", and `*` gives "the field has a
value" (`Known.left`, `Known.tests`, `Known.granted`, `Condition.ofPair`).
Its unread pairs give no test. A pair on a derived value gives one where the
application declares a condition for it: see [Declared conditions and helper
fields](#declared-conditions-and-helper-fields).

An excluded pattern **bites** where each of its known pairs is met, or has a
key that was left out: such a pair counts as met, as [What is left
out](#what-is-left-out) has it (`Known.bites`). A pattern that does not bite
takes out no entity of the request. A pattern is **covered** where none of
its pairs is unread (`Known.covers`). An excluded pattern that bites and is
covered takes out the entities that pass its tests (`Known.excluded`). One
that bites and has an unread pair may or may not take an entity out. It is
counted as taking out nothing, and is left to the final check.

**The condition of a policy** is built by structural recursion over the
policy (`Policy.conditionOf`): the "or" over the patterns of a grant and
over the two sides of a union, and for an exclusion the condition of the
base and of each excluded pattern (`Policy.condition`). Each entity of the
request that the policy allows satisfies it
(`Policy.holds_condition_of_allowsEntity`, `Policy.sound_condition`). For a
well formed policy it is a condition of stored fields
(`Policy.wellNamed_condition`). So for such a policy, where the store keeps
the contract, a list of entities of the request that is read with it is the
plain check's list (`Policy.visible_read_condition`).

The **sure** condition uses the same `Policy.conditionOf` builder, counting a
pattern with an unread pair the other way: a granted pattern as dropped, and
an excluded pattern that bites as taking out every entity that passes its
tests (`Policy.sufficient`). The policy allows each entity of the request
that satisfies it (`Policy.allowsEntity_of_holds_sufficient`). So an entity
of the request that satisfies the sure condition is allowed, and one that
does not satisfy the policy's condition is refused. For any other entity the
two conditions settle nothing, and the final check answers.

A policy is **covered** by what is known when no granted pattern that is
left, and no excluded pattern that bites, has an unread pair
(`Policy.Covered`). For a covered policy the two forms are one condition
(`Policy.sufficient_eq_condition`), and it is exact: the policy allows an
entity of the request exactly when the entity satisfies it
(`Policy.allowsEntity_iff_holds_condition`). Where the store can test the
condition, and makes the test as this specification does, what the store
gives is then already the list (`Policy.read_condition_eq_visible`). The
final check refuses nothing, and it is still made.

**Three outcomes.** A condition is folded before it is sent. An "and" with a
side that no entity satisfies is `never`, and a side that every entity
satisfies is dropped from it. An "or" with a side that every entity
satisfies is `always`, and a side that no entity satisfies is dropped from
it. "Not" of `always` is `never`, and "not" of `never` is `always`
(`Condition.simplify`). The same entities satisfy the folded condition
(`Condition.holds_simplify_iff`), and it is `always`, `never`, or a
condition with neither in it (`Condition.settled_simplify`). Folding looks
at `always` and `never` alone. So a condition that no entity satisfies may
fold to neither: the store is then read, and gives nothing.

- Where the policy's condition folds to `never`, the policy allows no entity
  of the request. The list is empty, and the store is not read
  (`Policy.not_allowsEntity_of_never`, `Policy.visible_eq_nil_of_never`).
- Where the sure condition folds to `always`, the policy allows every entity
  of the request (`Policy.allowsEntity_of_always`,
  `Policy.visible_eq_self_of_always`).
- Otherwise the folded condition is sent. For a well formed policy and a
  store that keeps the contract, it changes no list of entities of the
  request (`Policy.visible_read_simplify`).

The first two are the answers before an entity is read. Each is stated of an
operation as well, where each entity of the operation is an entity of the
request (`Policy.not_allowsOperation_of_never`,
`Policy.allowsOperation_of_always`).

**In a context.** For an entity, the rule in a context is "within" and what
the entity check answers for the pinned policy of the user's reach, under
the conditions of [The pinned policy](#the-pinned-policy). That is one
policy for every entity of a kind. So the condition of a request in a
context is the context's condition and the condition of that policy, folded
(`Directory.conditionIn`). A test of a field that the context's condition
fixes is settled first: it is `always` where the context's id passes it, and
`never` where it does not (`Condition.given`, `Condition.holds_given_iff`,
`Condition.holds_and_given_iff`). So a pattern that agrees with the context
loses that test, and a pattern that contradicts the context is dropped. An
entity satisfies the condition exactly when it is within the context and
satisfies the condition of the pinned policy
(`Directory.holds_conditionIn_iff`).

The condition is sound (`Directory.holds_conditionIn_of_allowsEntityIn`). It
is of stored fields where the policy of each actor can be defined and the
configuration is well named (`Directory.wellNamed_conditionIn`). So, where
the store keeps the contract, it changes no list in a context
(`Directory.visibleIn_read_conditionIn`). It is exact where the pinned
policy is covered (`Directory.allowsEntityIn_iff_holds_conditionIn`). Where
it is `never`, no entity of the request is allowed in the context, and a
list is empty (`Directory.not_allowsEntityIn_of_never`,
`Directory.visibleIn_eq_nil_of_never`). Where the sure condition of the
policy's part is `always`, an entity of the request is allowed exactly when
it is within the context, and the list is what the context's condition gives
(`Directory.sufficientIn`, `Directory.allowsEntityIn_iff_within_of_always`,
`Directory.visibleIn_eq_filter_within_of_always`). Both answers are stated
of an operation as well: where the condition is `never` no operation is
allowed, and where the sure condition of the policy's part is `always` an
operation is allowed exactly when each of its entities is within the context
(`Directory.not_allowsOperationIn_of_never`,
`Directory.allowsOperationIn_iff_within_of_always`). The theorems that
compare the condition with the rule ask what the pinned policy asks: the
system values say which chosen kinds the context gives, the facts about the
request state no ownership field, and no scope that an actor is held in
gives a kind the id `*`. The last holds in a directory with no actor of that
id, as a directory that is read from records is
(`Directory.StarFree.ne_star_of_heldIn`).

**Exact in a context, by the sure condition.** An entity of the request that
is within the context and satisfies the sure condition of the policy's part
is allowed in the context
(`Directory.allowsEntityIn_of_holds_sufficientIn`). So the condition of a
request in a context is exact as well where that sure condition is weaker
than it: an entity of the request is then allowed exactly when it satisfies
the condition (`Directory.allowsEntityIn_iff_holds_conditionIn_of_weaker`).
The sure condition is weaker where it is the same condition as the condition
of the pinned policy, given what the context's condition fixes, with what is
settled folded away (`Directory.sufficientIn_weaker_of_eq`). So the sure
condition is weaker where the pinned policy is covered
(`Directory.sufficientIn_weaker_of_covered`). The first of the two asks an
equation between two conditions, and whether two conditions are the same can
be computed. Where the sure condition is weaker, and the store can test the
condition of the request and makes that test as this specification does on
each entity that the application's query matches, and each of those is an
entity of the request, what the store gives is already the list
(`Directory.read_conditionIn_eq_visibleIn_of_weaker`). With the guard list
and the bounds, where the sure condition for the policies that are asked
with the guard list is weaker than the condition for those policies, an
entity of the request is allowed exactly when it satisfies that condition
and every bound that applies allows it
(`Directory.allowsEntityBounded_iff_holds_conditionIn_of_weaker`). The two
theorems that say when the sure condition is weaker ask nothing else. Each
of the other four asks what the pinned policy asks, as above. The pinned
policy of the reach need not be covered for the sure condition to be weaker.
In `SenecaAccess/TrackerExamples.lean` a user who is a guest of a second
organisation holds a grant there on a derived value. The pinned policy of
that user's reach is not covered for a load, and the conditions of two lists
in the first organisation are exact.

With the guard list and the bounds, the condition is that of the policies
that are asked with the guard list, and it changes no list
(`Directory.visibleBounded_read_conditionIn`). The bounds add no test to it:
an entity that a bound refuses is refused by the final check. Where that
condition is `never`, no entity of the request is allowed with the guard
list and the bounds, no operation is, and a list is empty
(`Directory.not_allowsEntityBounded_of_never`,
`Directory.not_allowsOperationBounded_of_never`,
`Directory.visibleBounded_eq_nil_of_never`). Where the sure condition of the
policy's part is `always`, an entity of the request is allowed exactly when
it is within the context and each bound that applies allows it
(`Directory.allowsEntityBounded_iff_within_of_always`).

A store that reads by key plans the parts of the folded condition, and a
list that it answers is the plain check's list
(`Policy.list_condition_eq_some`, `Directory.list_conditionIn_eq_some`).

**The smallest condition.** Take a policy whose granted patterns each give
each key once, and whose excluded patterns that bite are covered. Every
condition of stored fields that is sound for the entities of the request is
weaker than the policy's condition (`Policy.weaker_condition_of_sound`). So
no sound condition of stored fields takes out an entity that the policy's
condition leaves in. Where the policy is well formed as well, its condition
is itself of stored fields, and is then the smallest condition of stored
fields that is sound whatever the unread facts turn out to be. A policy that
can be defined is well formed and gives each key once
(`Policy.Definable.weaker_condition_of_sound`). The same is proved of the
condition of a request in a context
(`Directory.weaker_conditionIn_of_sound`).

Neither condition of the theorem can be dropped, and
`SenecaAccess/KnownExamples.lean` has a policy for each. A pattern that asks
one derived value to be both `a` and `b` matches for no entity, so `never`
is sound for it. The policy's condition does not see that, since an unread
pair gives no test. An excluded pattern that asks for a closed issue, and
for any value of the derived value `%late`, takes out a closed issue
whatever that value is: the `*` matches a value that is present, and a pair
whose value is absent is left out. So "not closed" is sound, and the
policy's condition counts the pattern as taking out nothing. The theorem's
condition on the excluded patterns is enough for it. Which other policies
have a smallest condition is not stated.

"Smallest" is said of the entities that satisfy a condition, and of the
condition before it is made weaker for a store. What a store with fewer
abilities is sent is weaker ([A condition that the store is
sent](#a-condition-that-the-store-is-sent)).

**As the check is passed names.** What is known is built from what the
calling code passes: the message, the system values, the fields of the
actor's record, and the records that are passed once (`Known.ofPassed`).
Where the names are as the grammar says, each record that is passed once is
passed with the entity, and no two of those records have one name, the facts
that the core writes are those of an entity of the request
(`Known.of_checkedFacts`). A condition of stored fields reads the entity's
own fields alone (`Condition.holds_checkedFacts`). So, for a well formed
policy, an entity whose check answers yes satisfies the policy's condition,
tested on its own fields (`Policy.holds_condition_of_check`). Where the
condition folds to `never` the check answers no, and where the sure
condition folds to `always` it answers yes
(`Policy.check_eq_false_of_never`, `Policy.check_eq_true_of_always`).

`SenecaAccess/KnownExamples.lean` has the four issues of the examples above.
The policy that loads an issue unless it is closed has the condition "not
closed", which is exact. For a save its condition is `never`, and the list
is empty before the store is read. A policy with a pattern on a derived
value has a condition that every entity satisfies, and a sure condition that
asks for an open issue. A policy that grants the load of an open issue, and
excludes an open issue, has a condition that no entity satisfies and that
does not fold to `never`. In the context of `acme`, a load by alice is sent
the context's condition alone. A save in the context of the project `api` is
refused before any issue is read: the one pattern that grants it is pinned
to another project. An update is refused there in the same way. In the
context of the website the policy's part of a save asks nothing more. With
the bounds of `SenecaAccess/BoundsExamples.lean`, in which that project is
frozen, the save of an issue there is left to its bounds, and the bound of
the project refuses it. A store that reads by key answers alice's list in
the context of `acme` from its table. It refuses the list of a site
administrator in no context, whose condition every entity satisfies. A
policy that loads an open issue of an open project has the condition "the
issue is open" where the record of an open project is passed once, and
`never` where that of an archived project is. An issue that is passed
another record than the request's is not an entity of the request: the
policy allows it, and the exact store gives nothing for the request's
condition, folded.

### Declared conditions and helper fields

A pair of a pattern on a derived value gives no test, so a grant on a
derived value alone narrows no list. Two things can be declared
(`SenecaAccess/Declared.lean`). A declared condition gives such a pair a
test. A helper field is a field of the stored entity. As it is read here, it
is worked out from the entity's own fields, so that an index of its own can
serve a clause which fixes those fields. Each is a hypothesis of the
theorems that use it.

**A declared condition.** The application may declare a condition that holds
whenever a derived value has a given value, and may say "exactly when". Here
a declaration names the derived value, the value, and a condition of the
entity (`Declaration`). It **holds** of an entity when the entity satisfies
the condition if its derived value meets what the pair asks, and, where the
declaration says "exactly when", when the converse holds as well
(`Declaration.Holds`). The theorems take the declaration as a hypothesis,
which the application's tests carry, and nothing here checks it.

A declaration is given as it stands for one request, so its condition may
name what the request knows, such as the id of the acting user. Its value is
compared as a pair of a pattern compares it, so a declaration for `*` is for
every entity that has the derived value. A declaration is for one pair: a
pattern gains its condition only where the pattern has that very pair, and it
gains the condition of each declaration that is for the pair. And the
theorems for a list ask that each declaration holds of each entity that the
application's query matches, whichever of them the patterns of the policy
use, and whether or not the policy allows the entity.

A granted pattern that is left then gives, beside its tests, the condition
of each declaration that is for one of its pairs (`Declaration.tests`,
`Known.grantedWith`). **The policy's condition with the declarations** is
built from those via the same `Policy.conditionOf` recursion as the policy's
condition (`Policy.declaredCondition`). Each entity of the request that the policy allows satisfies it, where each
declaration holds of the entity
(`Policy.holds_declaredCondition_of_allowsEntity`). It asks at least what
the policy's condition asks (`Policy.weaker_condition_declaredCondition`).
It is of stored fields where the policy is well formed and the condition of
each declaration is of stored fields (`Policy.wellNamed_declaredCondition`).
So, where the store keeps the contract as well, and each entity that the
application's query matches is an entity of the request of which each
declaration holds, a list that is read with it is the plain check's list
(`Policy.visible_read_declaredCondition`). With no declaration it is the
policy's condition (`Policy.declaredWith_nil`).

**Exactly when.** A declaration that holds one way does not make a pattern
covered: an entity may satisfy the declared condition while its derived
value is not the value. A pattern is **covered with the declarations** where
each of its pairs is known, tests a field of the entity itself, or is the
pair of a declaration that says "exactly when" (`Known.coversWith`). The
sure condition with the declarations counts any other granted pattern as
dropped, and the policy allows each entity of the request that satisfies it,
where each declaration holds of the entity (`Policy.declaredSufficient`,
`Policy.allowsEntity_of_holds_declaredSufficient`). A policy is covered with
the declarations where each granted pattern that is left is covered with
them, and no excluded pattern that bites has an unread pair
(`Policy.CoveredWith`). The two forms are then one condition
(`Policy.declaredSufficient_eq_declaredCondition`), and it is exact for an
entity of the request of which each declaration holds
(`Policy.allowsEntity_iff_holds_declaredCondition`). Where the store can
test it, and makes the test as this specification does, and each entity that
the application's query matches is an entity of the request of which each
declaration holds, what the store gives is already the list
(`Policy.read_declaredCondition_eq_visible`). The statement has a count that
is taken in the store rest on the declaration alone. The store then gives
the list, so the number of entities that it gives is the count of the list
([Limits, order and counts](#limits-order-and-counts)). That is so where
each declaration holds, and nothing else checks that.

**A wrong declaration.** The statement has the final check still run on
every entity that is read. So whatever condition a store is read with, the
list that is left is among the plain check's list, in its order
(`Store.filter_read_sublist`, `Policy.visible_read_sublist`). A declaration
that does not hold can lose an entity from a list, and can add none. In the
examples, a declaration that is wrong only in saying "exactly when" loses
none: the store gives one entity more than the list has, and the final check
removes it.

**An exclusion gives what it gave.** A declaration adds no test to an
excluded pattern, and an excluded pattern that bites and has a pair on a
derived value is not covered with any declarations. That is this
specification's own reading: statement 54 does not speak of exclusions. A
derived value that is missing is left out of what an exclusion asks, and its
pair then counts as met ([What is left out](#what-is-left-out)). So an
excluded pattern that asks for a derived value takes out an entity for which
the application works out none, where the rest of the pattern matches,
whatever the declared condition says of the entity. "Not the declared
condition" would then not be exact.

**In a context**, the condition with the declarations is the context's
condition and that of the pinned policy of the user's reach with the
declarations, folded (`Directory.declaredConditionIn`,
`Directory.holds_declaredConditionIn_iff`). With no declaration it is the
condition of the request in the context
(`Directory.declaredConditionIn_nil`). Each theorem that compares it with
the rule asks what those of [The policy's condition](#the-policys-condition)
ask of the system values, of the facts about the request and of the scopes.
Under those it is sound for an entity of the request of which each
declaration holds (`Directory.holds_declaredConditionIn_of_allowsEntityIn`),
and exact for such an entity where the pinned policy is covered with the
declarations (`Directory.allowsEntityIn_iff_holds_declaredConditionIn`). It
is of stored fields where the policy of each actor can be defined, the
configuration is well named, and the condition of each declaration is of
stored fields (`Directory.wellNamed_declaredConditionIn`). Under all of
those, where the store keeps the contract and each entity that the
application's query matches is an entity of the request of which each
declaration holds, it changes no list in a context
(`Directory.visibleIn_read_declaredConditionIn`). Built for the policies
that are asked with the guard list, it changes none with the guard list and
the bounds (`Directory.visibleBounded_read_declaredConditionIn`).

**A helper field.** Helper fields are written where the configuration
declares them, for a kind of entity. Here a helper has a name, the fields
that it is worked out from, and how its value is worked out from the values
of those fields (`Helper`, `Helper.valueOf`). A helper is worked out from the
entity's own fields, and from nothing else. No value is worked out for an
entity that has no value for one of the fields, or where the working out
gives none. An entity **carries** the helper when, where a value is worked
out for it, it has that value for the helper field (`Helper.Carries`). A
helper serves no list until every stored entity has been checked to carry
it, so that every entity of the kind carries each helper is a hypothesis of
the theorems for a list.

A clause that fixes every field of a helper asks for one value of the
helper, where the working out gives one: the value that is worked out from
the values that the clause fixes (`Helper.tokenFor`). The clause then gains
**the pair of the helper**, the test that the helper field has that value
(`Helper.add`, `Helper.addAll`). An entity that carries the helper satisfies
the clause with the pair exactly when it satisfies the clause
(`Helper.holds_add_iff`, `Helper.holds_addAll_iff`). The clause with the
pair fixes the helper field. So an index of the helper's own can serve it,
where a key can hold the value (`Helper.mem_fixed_add`,
`Helper.canServe_add`). A list by key that the store answers for the
clauses, each with the pairs of the helpers, is then the plain check's list,
under the conditions of [A store that reads by
key](#a-store-that-reads-by-key), and where the name of each helper is a
field name and every entity of the kind carries each helper
(`Helper.list_addAll_eq_some`). The same is stated of the parts of the
condition of a request in a context with the declarations, under the
conditions that are given above for a list in a context as well
(`Directory.list_declaredConditionIn_eq_some`). The pair is added beside the
tests of the clause, which stay. Two sets of values may give one value of a
helper, and an entity may have a value for the helper field where none is
worked out for it. The read by the helper's key then gives more entities,
and the filter of the read or the final check removes them.

The statement has helpers stand for the patterns of grants alone. Here the
pair is worked out from what a clause fixes, which is the equalities at its
top (`Condition.fixed`). A granted pattern gives those, and so do the
context's condition and a declared condition, so a helper can be worked out
from a field that any of the three fixes. A test under "not" fixes nothing,
so an excluded pattern gains no pair. That is this specification's own
reading of the statement. With one value of a helper for two values of a
field, the test of the helper under "not" would take out an entity that the
policy allows, and no final check brings an entity back.

`SenecaAccess/DeclaredExamples.lean` has four issues of `initech`, and the
policy of a guest: the load of a public issue, and of an issue that is
assigned to the acting user, which the application works out as `%assignee`.
With no declaration every issue satisfies the policy's condition. With the
declaration that `%assignee` is `true` only where `assignee_id` is alice,
the condition asks for a public issue or one whose assignee is alice, and
the list is the plain check's. An issue of alice's for which no `%assignee`
is worked out satisfies that condition, and the policy refuses it: the
declaration holds one way, and the condition is not exact. Said "exactly
when", the declaration does not hold of that issue. It holds of the four,
the policy is covered with it, and what the exact store gives is the list.
With that issue in the store, the store gives one issue more than the list
has, and the final check removes it. A declaration that names bob in the
place of alice loses alice's issue from the list, and adds none. A policy
that loads every issue unless `%blocked` is `true` has the condition that it
has with no declaration, and it takes out an issue for which no `%blocked`
is worked out. In the context of `initech`, alice's load is sent the
organisation, and a public issue or one whose assignee is alice. A helper
that holds `yes` where `public` is `true` gives the list of a visitor an
index to be read by. Without it the list is refused, since a boolean cannot
be a key there. A public issue that does not carry the helper is lost from
that list. In the context, with the declaration and the helper, the part for
a public issue gains the pair of the helper, the key of the table serves
both parts, and the list is alice's issue and the public one. A helper with
one value for the statuses `closed` and `done`, tested under "not", would
take out an issue that is done, which a policy that loads every issue unless
it is closed allows.

### Limits, order and counts

A list, as the sections above have it, is whole: the entities that the
application's query matches, each checked. `SenecaAccess/Limited.lean`
states what a limit, a count and the first match mean, what a store may take
of them itself, what reading on gives, what a page is, and what a remove of
every match removes. The check there is any check of one entity. Each list
above is the entities, each checked: that of one policy, that of a request
in a context, and that with the guard list and the bounds (`Policy.visible`,
`Directory.visibleIn`, `Directory.visibleBounded`). So what is stated of a
check is stated of each of them.

**The order asked for** is the order in which the entities that the
application's query matches are given. That is this specification's own
reading: how an order is asked for, and how a store brings entities into it,
are not stated. A check keeps the order. So the list that a limit means is
in the order asked for, whatever relation states that order
(`Listing.pairwise_limited`). What a store gives keeps the order as well
(`Store.read`), so a store that gives the entities in another order is not
stated.

**A limit, a count and the first match.** A limit means the first entities,
in the order asked for, that the user may load, and a count counts only
those. A load by a query, and a remove of one match, take the first entity
that the user may load or remove: a load by a query takes the first entity
that the user may load, and a remove of one match takes the first that the
user may remove, whether or not the user may load it. Here the list that a
limit means is the first entities that pass the check, as many as the limit
(`Listing.limited`). The count is how many pass (`Listing.count`), and the
first match is the first that passes (`Listing.first`). The list that a limit
means is a start of the whole list (`Listing.limited_prefix`). It has as many
entities as the limit, or as the count where that is less
(`Listing.length_limited`), and it is the whole list where the count is no
more than the limit (`Listing.limited_of_count_le`). The first match is the
one entity of the list that a limit of one means, where there is one
(`Listing.first_eq_head?_limited`), and there is none exactly when the count
is zero (`Listing.first_eq_none_iff`).

**What the store may take.** The store counts only where its condition is
exact. Where the store makes the test of the condition that it is sent as
this specification does, what the store gives is already the list exactly
when that condition is exact for the check, among the entities that the
application's query matches (`Store.read_eq_filter_iff_exactOn`). Both are
needed. A store that keeps the contract may give more than its condition
asks, and a condition that is exact does not then make its count right: the
examples have such a store. The condition need be exact only among the
entities that the query matches, and one that is exact of every entity is so
among any (`Condition.Exact.exactOn`). Where what the store gives is already
the list, the number of entities that it gives is the count
(`Store.length_read_eq_count`). The same holds of a limit and of the first
match: the first entities that the store gives, as many as the limit, are the
list that the limit means, and the first that it gives is the first match
(`Store.take_read_eq_limited`, `Store.head?_read_eq_first`). A limit that a
store takes is here the first of the entities that it gives for its
condition. A limit that counts the entities that a store reads, before its
own test, is another thing: what such a store gives is stated below, of a
page (`Store.filter_read_page`). [The policy's
condition](#the-policys-condition) and [Declared conditions and helper
fields](#declared-conditions-and-helper-fields) say when the condition of a
policy is exact, and what the store gives is then the list
(`Policy.read_condition_eq_visible`,
`Policy.read_declaredCondition_eq_visible`).

A condition that is sound and not exact is another matter. What follows in
this paragraph holds where the store keeps the contract, and the condition
is of stored fields and is sound for the check among the entities that the
application's query matches. The store gives at least as many entities as
the count (`Store.count_le_length_read`). It gives more exactly when it
gives an entity that the check refuses (`Store.count_lt_length_read_iff`),
and as many exactly when what it gives is the list
(`Store.length_read_eq_count_iff`). So a count that the store takes with
such a condition is never too low. The first entities that the store gives,
as many as the limit, each checked, are a start of the list that the limit
means, and may be fewer than it has (`Store.filter_take_read_prefix`). Taken
after the final check, the limit, the count and the first match are those of
the list (`Store.limited_read`, `Store.count_read`, `Store.first_read`).

**Reading on.** A **place** is a number of the entities that the
application's query matches, in the order asked for: the entities before it
have been dealt with. The end is the number of those entities, or any place
past it. Where at least as many entities as the limit pass the check, among
those before a place, the first of them, as many as the limit, are the list
that the limit means (`Listing.limited_of_enough`). They are that list too
where the place is the end, however few they are (`Listing.limited_of_end`).
Where at least one entity passes among those before a place, the first that
does is the first match (`Listing.first_eq_head?_page`). A count needs the
end: the entities that pass before a place are no more in number than the
count, and where the place is the end they are as many
(`Listing.length_page_le_count`, `Listing.length_page_eq_count_of_end`).

**A page** is the entities that pass the check, among those from one place
to another (`Listing.page`). It is the next part of the list. A page, and
the rest of the list from the place where it stops, are the rest of the list
from the place where it starts, where it does not stop before it starts
(`Listing.rest`, `Listing.page_append_rest`). Two pages that follow one
another, neither of which stops before it starts, are one page
(`Listing.page_append`), and a page that stops at the end is the rest of the
list (`Listing.page_of_end`). Pages that are read in turn, from the first
place to the end, none of which stops before it starts, are the list when
they are joined, wherever each of them stops (`Listing.pages`,
`Listing.flatten_pages`, `Listing.flatten_pages_of_end`). Each of these is
of one list of entities. So nothing is said of entities that are written
between one page and the next, and what a place then means is not stated.

**A limit and a page.** Statement 69 gives a limit its meaning for a list
from its start. That a limit is also the most entities that one page has is
this specification's own reading. A page that has as many entities as a
limit is the next entities of the list, as many as the limit
(`Listing.page_of_filled`), and so are the first entities, as many as the
limit, of a page that has more (`Listing.take_page_of_enough`). Where a page
does not stop before it starts, those first entities are themselves a page,
from the same place to some place that is no earlier than that one, and no
later than the place where the longer page stops
(`Listing.take_page_eq_page`). With the rest of the list from such a place
they are the rest of the list from the place where the page starts
(`Listing.page_append_rest`). With the rest of the list from the place where
the longer page stops they need not be, and the examples lose an entity so.
The theorem says that there is such a place, and not which it is.

What the store gives of the entities between two places, each checked, is
the page, where the store keeps the contract and the condition is of stored
fields and is sound for the check among the entities that the application's
query matches (`Store.filter_read_page`). A page of a list by key is not
stated. The reads of a plan are stated of a whole list
(`Keys.list_eq_some`), and whether such a list is refused does not turn on
the entities (`Keys.list_eq_none_iff`). A place in each read of a plan, and
how the pages of several reads are joined in one order, are not stated.

On a store that reads by key each request reads within a budget, and a page
may be short or empty without being the end. Here the place where a page
stops is an argument. So nothing is said of a budget, and a page that does
not stop before it starts is the next part of the list wherever it stops.
Where the pages stop changes which entities each of them has. It does not
change what they are together, where they are read in turn from the first
place to the end and none stops before it starts
(`Listing.flatten_pages_of_end`). No budget-exhaustion refusal is stated
here. A page that stops where it starts, or before it, has no entity
(`Listing.page_eq_nil_of_le`). Where each page moves the place on, and none
stops past the number of the entities, there are no more pages than entities
(`Listing.length_pages_le`). A place is modelled here as a number of
entities dealt with; cursors and how one is sealed are not stated here.

**A number of rows to skip** is refused, and no skip is given a meaning
here. In the examples, the row that is skipped in the store is one that the
user may not load, so the list that is left still has its first entity. A
place is itself a number of entities to pass over, and here any number may
be given as one: nothing in the Lean tells a place from a number of rows to
skip. Cursors and how they are sealed and tied to a request are not stated
here.

**A remove of every match.** By statement 70, a remove of every match is a
read of the matches, a check of each as a remove, and a remove of each that
passes. Here what it removes is the stored entities that the query matches
and that pass the check of a remove (`Listing.removed`,
`Listing.mem_removed_iff`). The others are left as they are: an entity is
left exactly when it is stored, and the query does not match it or the check
refuses it (`Listing.kept`, `Listing.mem_kept_iff`). What is removed and
what is left are, together, the stored entities
(`Listing.removed_append_kept_perm`). The statement has the caller not told
of the matches that are left. What a reply holds is not stated here, so this
specification's own reading states that of what is removed. It is the same
from two lists of stored entities that are the same once the matches that
the check refuses are taken out of each (`Listing.removed_congr_refused`),
and so it is the same from a list without those matches
(`Listing.removed_without_refused`). The remove is stated of the matches
whole, with no page. The check of a match is a check of that entity alone,
so it does not turn on which other matches are removed. Where the store
keeps the contract, and the condition is of stored fields and is sound for
the check of a remove among the stored entities that the query matches, the
entities that the store gives of those, each checked as a remove, are what
is removed (`Store.filter_read_eq_removed`).

`SenecaAccess/LimitedExamples.lean` has five issues of `initech` in an
order, with the guest's policy of `SenecaAccess/DeclaredExamples.lean`,
which shows the second and the fourth. A limit of one means the second, a
limit of two means both, and the count is two. With the declaration that
says "exactly when", among the four issues of which it holds, the store
takes the limit and the count. A store that gives every entity keeps the
contract, and with the same condition, which is exact among the four, it
gives four issues where the count is two. With the declaration that holds
one way, the condition is sound for the five and is not exact: the store
gives three, one of which the check refuses, so its count is three. A limit
of two that the store takes gives two issues, the final check leaves one of
them, and the list is one issue short. Read on from the first place, the
reading has found one issue at the second place and two at the fourth. Three
pages follow one another: the first has the second issue, the second deals
with one issue that is refused and is empty without being the end, and the
third stops at the end. Joined, they are the list. A page of two issues that
is cut to a limit of one is the page that stops at the second place. With
the rest of the list from there it is the list, and with the rest from the
fourth place, where the reading stopped, the issue that was cut is lost.
With the first row skipped in the store the list still has both issues,
where the list after its first entity has one. A remove of every issue that
has an assignee, by an actor who may remove an issue that is assigned to
alice, removes two issues and leaves bob's, with the two that the query does
not match. It removes the same two from a store that does not hold bob's
issue. A remove of one match takes the first of the two, and that actor may
load none of the five.

### Kept copies

A process that answers many requests may keep what it has read between them:
the memberships of a user's reach, the policy of each actor, the actors in
force, and answers that it has worked out. `SenecaAccess/Kept.lean` states
conditions under which an answer that is worked out from what is kept is the
answer that a fresh read gives. How a copy is kept, and how it is brought up
to date, are not stated.

**What a request reads of what is kept.** A fresh read gives the rule a
directory, the policy that each actor owns, and the limits. What a process
keeps is given here in the same shape: another directory, other policies and
other limits. That shape is this specification's own reading.

- **Policies.** A request of a user reads the policies of the actors that
  the user reaches, alone. Two sets of policies that give each actor of the
  user's reach the same policy answer alike. That is stated in a context,
  for an entity and for a message that names no entity
  (`Directory.allowsEntityIn_congr_owned`,
  `Directory.allowsMessageIn_congr_owned`). It is stated with the guard list
  and the bounds, the limits being the same, for an entity, an operation, a
  list, a message that names no entity and a save
  (`Directory.allowsEntityBounded_congr_owned`,
  `Directory.allowsOperationBounded_congr_owned`,
  `Directory.visibleBounded_congr_owned`,
  `Directory.allowsMessageBounded_congr_owned`,
  `Directory.allowsSave_congr_owned`). With the guard list, the two sets ask
  the same policy of each actor of that reach
  (`Directory.guarded_congr_owned`). So a kept policy that is out of date
  changes no answer of a user who does not reach its actor.
- **Memberships.** The kept copy of a reach holds memberships alone. A copy
  that covers the reach changes no answer, as [A kept copy of the
  reach](#a-kept-copy-of-the-reach) has it. A copy that holds the pairs which
  `Directory.keptCopy` gives of the memberships as they are stored, and no
  others, covers the reach, whatever the records are
  (`Directory.covers_of_keptCopy`). That is how this specification reads
  "equal to a fresh read" of a kept reach. Those pairs are the memberships of
  every actor that the memberships lead to from the user; that section says
  why a copy holds the ones beyond the actors that the user reaches.
- **Policies and memberships together.** What is kept is a fresh read for a
  user where three things hold (`Directory.FreshFor`). The kept directory
  gives each actor the scope that the fresh one gives. Its memberships cover
  the user's reach. And the kept policies give each actor of that reach the
  policy that the fresh ones give. What is kept then answers as the fresh
  read does for the acting user. That is stated with the guard list and the
  bounds, the limits being the same, for an entity, an operation, a list, a
  message that names no entity and a save
  (`Directory.allowsEntityBounded_of_kept`,
  `Directory.allowsOperationBounded_of_kept`,
  `Directory.visibleBounded_of_kept`,
  `Directory.allowsMessageBounded_of_kept`, `Directory.allowsSave_of_kept`).
  The first of the three is asked of every actor. That is this
  specification's own choice: which records a request reads is not stated.
- **Bounds.** Of the bounds that the records name, a request on an entity
  reads those of the places whose bounds apply to the entity
  (`Directory.entityPlaces`), of the acting user, and of the member of staff
  who acts as that user, alone. Two sets of limits answer alike where they
  have the same guard list and give each of those the same bound
  (`Directory.allowsEntityBounded_congr_bound`): the bounds that apply are
  then the same (`Directory.boundsFor_congr_bound`). For a message that
  names no entity the places are those that the completed context gives
  (`Directory.allowsMessageBounded_congr_bound`). The examples put kept
  limits with a kept directory and kept policies, for one entity.
- **The actors in force.** The list of the actors in force for an entity is
  the same for two requests of a user whose completed contexts give the same
  pairs of chosen kinds, and whose entities agree on the ownership fields
  (`Directory.inForce_congr_completed`). For a message that names no entity
  it is the same where the two contexts, as they are completed for the user,
  give the same pairs (`Directory.inForceMessage_congr_completed`). Both are
  stated of one directory.
- **Entities.** What a request reads of an entity is stated under [Reading
  only the fields that a check
  asks](#reading-only-the-fields-that-a-check-asks): two entities that agree
  there get the same answer (`Directory.allowsEntityBounded_congr_entity`).
  Nothing more is stated of a kept entity, and when one is current is not
  stated.

**A version is fixed once it is written.** A version of a stored policy is
fixed once it is written: a change writes a new version and moves the head of
the policy. `Kept.Versions` is the versions of one policy, each under a
number, and its head, which is a number where the policy has one. What a
version holds is left open: a stored policy, or what is prepared from one.
`Kept.Versions.Fixed` says of two states that each version which the earlier
holds is in the later under the same number, and is the same there. It holds
from a state to itself, and from a first state to a third where it holds from
the first to a second and from the second to the third
(`Kept.Versions.Fixed.refl`, `Kept.Versions.Fixed.trans`). Where it holds, a
copy of a version that was taken in the earlier state is what the policy
currently is in the later one, wherever the head there names that version
(`Kept.Versions.current`, `Kept.Versions.Fixed.current_eq`). So only the
head has to be known to be current. That a write leaves every version fixed
is a condition: how a version is written is not stated.

**Stamps.** The gateway stamps each request with the version of the user's
reach and one policy number, and a kept copy is used only where it is as new
as the stamp. The later messages of one request use the numbers read at its
start, and a kept copy is read again after a minute, whatever the numbers
say. The plugin writes the kept copy of a user's reach in its own actions
that write a membership, the actions that write an actor's record raise the
policy number, and another process finishes a change of membership that stops
part way; the policy number is one number for the installation, kept in
several copies where the rate of requests needs it. This part states none of
these as a rule. It states what a stamp gives where an order of writing and
of reading is kept. Who keeps the order, and how, is not stated.

`Kept.History` is this specification's own model of what is stored under one
number. Moments are natural numbers. The changes are taken in one order, the
order in which they are stored, and each write is one of them. At each
moment what is stored holds the first so many of them
(`Kept.History.written`), and each change that the number counts is one of
the first so many (`Kept.History.counted`). What is stored at a moment is
the state after the changes that it holds (`Kept.History.stored`), and that
is what a fresh read gives then. A part of what is stored has a history with
the same counts, and what is stored of the part is the part of what is
stored (`Kept.History.map`, `Kept.History.stored_map`). So one number may
count the changes of many things, of which a process keeps some, as the
policy number of statement 75 does.

An order of writing and of reading is taken here as hypotheses, of which
each theorem asks only those that it needs. A writer puts the data first and
the number last: at no moment does the number count further than what is
stored holds (`Kept.History.DataFirst`). A reader takes the number first and
the data after, which the first theorem below asks of a copy. Every read is
modelled as up to date: it gives what is stored at its moment, and the
number as it counts then. Two conditions are asked of a history beside: what
is stored holds at a later moment at least as many of the changes as at an
earlier one, and the number counts at least as far (`Kept.History.NeverBack`,
`Kept.History.NeverFalls`).

Whether writes avoid blind overwrites is not stated, beyond what
`Kept.Versions.Fixed` says of the versions of a policy. In the model each
write is one more change, and what is stored is what a fresh read gives,
whatever was written. A write that puts old data back is a change like any
other, and the three conditions above can hold of a history that has one:
the examples have such a history. So this part states when a copy is what is
stored. Whether two writers at once leave what each meant to store is not
stated.

What "as new as the stamp" means is read in two ways. A copy that is kept
under a number is as new as a stamp where that number is no lower than the
stamp's. A copy that carries its own version is as new as a stamp where it
holds at least the changes that the stamp counts (`Kept.History.Holds`).

A process compares numbers, and the theorems compare what the numbers count.
`Kept.History.Rises` says of a number, given as it stands at each moment,
that it rises with what it counts: from a moment to a later one, where it
counts further at the later, it is higher there. A number that rises so, and
never falls in what it counts, counts no less at a moment where it stands no
lower (`Kept.History.Rises.counted_le`). Where the number is kept in several
copies, a history is of one of them. Nothing is stated of a stamp that was
read from one copy and a number that was read from another.

- A copy that is kept under a number which was read no later than its data
  holds every change that a stamp counts, where that number counts no less
  than the stamp's, the data is written first and what is stored never goes
  back (`Kept.History.holds_of_numbered`).
- What holds every change that the number counts at one moment holds every
  change that it counted at any earlier moment, where the number never falls
  (`Kept.History.Holds.earlier`). So, where the number never falls, a change
  that it counted at any moment up to the reading of a request's numbers is
  held by each copy that holds every change which the request's stamp
  counts. A copy that carries its own version and is as new as the stamp is
  such a copy. By the first, so is a copy that is as new as the stamp and is
  kept under a number which was read no later than its data, where the
  number rises with what it counts as well, the data is written first and
  what is stored never goes back. That is how this specification reads "a
  change takes effect at the next request".
- A copy that holds every change which a stamp counts is what a fresh read
  gives when the copy is used, where nothing changes beyond what the stamp
  counts, up to the use (`Kept.History.stored_eq_of_holds`). Nothing changes
  so where the state is the same after every number of changes from what the
  stamp counts to what is stored at the use (`Kept.History.Unchanged`). The
  theorem asks as well that what is stored never goes back, and that the use
  is no earlier than the read of the copy.
- Such a copy is what a fresh read gives at some moment from the reading of
  the numbers to its use, where no change is under way when the numbers are
  read (`Kept.History.exists_stored_eq_of_holds`): nothing changes beyond
  what the stamp counts, up to that moment. The theorem asks as well that
  what is stored never goes back, that the use is no earlier than the read
  of the copy, and that it is no earlier than the reading of the numbers.
- A copy that was read no longer before its use than a greatest age holds
  every change that was stored that long before the use, where what is
  stored never goes back (`Kept.History.written_le_of_age`). The minute of
  the statement is here a number of moments, which is this specification's
  own reading.

A copy that is used is not always what a fresh read gives when the numbers
are read. Where a change is under way then, written and not yet counted, a
copy that is as new as the stamp can be the state before the change, which
no fresh read gives from that moment on. And a copy that was read later can
hold a change that was made after the numbers were read. The examples have
both.

The model does not say when the number comes to count a change that is
written. The examples have a writer that stops between the data and the
number. The number never counts the change, and a copy from before it is as
new as a stamp long after. The greatest age is what bounds the use of such a
copy. Statement 74 has another process finish a change of membership that
stops part way, and no such process is stated here. How long a stamp is good
for is not stated either.

**From a stamp to an answer.** `Kept.Records` is what the records of the
actors give a check: the scope of each actor, and the policy that each owns.
Take a history of the stored copy of a user's reach, under its version, and
a history of the records, under the policy number. A process keeps a copy of
the reach, and for each actor what the records gave at the moment when it
read them. Each of the two numbers of a stamp is read at a moment. Those
shapes are this specification's own reading.

The copies are a fresh read for the user, of the moment when they are used,
where six things hold (`Kept.freshFor_of_stamped`). The fresh read is the
scopes and the policies that the records give at that moment, with a list of
memberships that stands for the memberships as they are stored then.

- What is stored never goes back, in either history.
- Each copy holds every change that its stamp counts, and was read no later
  than the use.
- Nothing of the stored copy of the reach changes beyond what its stamp
  counts, up to the use.
- At the use, the stored copy of the reach holds the pairs that
  `Directory.keptCopy` gives of the memberships, and no others.
- The scope that the records give each actor does not change beyond what
  their stamp counts, up to the use.
- Nor does the policy that the records give each actor of the user's reach.

With the five theorems on what is kept, a request that is answered from the
copies then gets the answer that the plain check gives on that fresh read,
the limits being the same. A change of the policy of an actor that the user
does not reach breaks none of the six, and the examples have one. The fifth
is asked of every actor, as `Directory.FreshFor` asks the scopes. In the
examples the record of a user whom alice does not reach is removed while a
request of hers is handled. The fifth fails, and the copies are not a fresh
read for her. Her load is answered from them as the plain check answers at
the use. The part on the reach is stated alone as well: such a copy of a
reach covers the user's reach in a directory that has those memberships
(`Kept.covers_of_stamped`).

When the stored copy of a reach holds the pairs of `Directory.keptCopy` is
not stated (for instance, while a change of membership is writing the
membership and the reaches in turn, the stored copy may lag behind the
memberships). The limits are no part of the theorem: the five
theorems are stated with the same limits on both sides.

Where the third or the sixth fails, copies that hold what their stamps count
can answer otherwise than the plain check answers at the use. The examples
have two requests of alice that show it. In the first, a change that takes
the policy of a group of hers away is under way when her numbers are read:
it is written, and the number does not count it yet. Records that were read
before it hold every change that the stamp counts. A load is allowed from
them, as the plain check allows it on what was stored before the change. On
what is stored at any moment from the reading of her numbers, the plain
check refuses it. The stamp does not count the change, and this
specification's reading of "a change takes effect at the next request"
speaks only of a change that the number counts when a request's numbers are
read. In the second, she leaves a group, and the group is then given its
policy, while her request is handled. Both changes are made after her
numbers are read, so the stamps count neither, and a copy holds what they
count whenever it is read. The copy of her reach is from before she left,
and the records are from after the policy was given. A load is allowed from
the two, and the plain check refuses it on what is stored at every moment.
The copies of one request are read at different moments, and those two were
never stored together. Nothing is stated of such a combination, and no time
limit on a stamp is stated here.

**Kept answers.** An answer of one policy may be kept under what the check
reads. For an entity that is the value of each key that the policy names, in
the query that is gathered from the request, and whether each record that an
exclusion of the policy names was passed (`Policy.entityKey`). Two requests
that are alike in those get the same answer from the policy
(`Policy.allowsEntity_congr_entityKey`). For a message that names no entity
it is the value of each key that the policy names (`Policy.messageKey`,
`Policy.allowsMessage_congr_messageKey`). Here the policy is
one policy, and its version is not stated. The answer of the rule in a
context, with the guard list and the bounds, reads more, and no key is
stated for it.

`SenecaAccess/KeptExamples.lean` uses the directory of
`SenecaAccess/ContextExamples.lean` and the limits of
`SenecaAccess/BoundsExamples.lean`. Kept policies that are out of date for a
group which alice does not reach answer her as the fresh ones do, and kept
policies that are out of date for a group which she reaches refuse a load
that the fresh ones allow. A copy of her reach that was kept from before she
left a group does not cover her reach, and allows a load that a fresh read
refuses. A copy that holds the pairs which a fresh read gives is, with the
first kept policies, a fresh read for her, and gives the list that a fresh
read gives. Kept limits that are out of date for another organisation answer
alike for an issue of her project, and refuse a load of that organisation's
settings which the fresh limits allow. The kept directory, the first kept
policies and those kept limits, taken together, answer as a fresh read does
for the issue. Two issues of one project have the same actors in force. A
second version of a policy leaves the first fixed. A write that overwrites
the first leaves the head as it was, and the copy that was kept is then not
what the policy currently is. In one history a change is written at one
moment and counted at the next. A copy from before it is as new as the stamp
that is read once the change is written and before it is counted. It is the
state before the change, which no fresh read gives from then on. A copy that
was read after the change holds what an earlier stamp counts, and is not
what was stored when that stamp was read. A copy whose data was read before
its number is as new as a stamp by that number, and does not hold the change
that the stamp counts. With the number first, a copy that is read once the
number counts the change and before it is written is as new as a later
stamp, and does not hold the change. With a writer that stops before the
number, a copy from before the change is as new as the stamp of moment 60,
and is not what is stored then. Within a greatest age of five moments, a
copy that is used at moment 60 holds the change. In a history of two writes
the second puts the old data back. The data is written first in it, what is
stored never goes back and the number never falls, and the old data is
stored while the number counts two changes. One number for an installation
rises with what it counts in the history of the one change that is counted a
moment after it is written. A copy that is kept under it as it stood once it
counted the change stands no lower than a later stamp, and holds every
change that the stamp counts. A number that the change does not raise does
not rise so. In a history of the records, a change gives a group that alice
does not reach its policy while a request of hers is handled. The copies
that were read before the change are a fresh read for her when they are
used, and her request is answered as the plain check answers then. In a
second, the record of a user whom she does not reach is removed. The copies
that were read before it are not a fresh read for her, and her load is
answered from them as the plain check answers at the use. In a third, a
change that takes the policy of a group of hers away is under way when her
numbers are read. A load is allowed from records that were read before it,
and the plain check refuses it from then on. In the last, she leaves a group
and the group is then given its policy. A load is allowed from a copy of her
reach that is from before the one and records that are from after the other,
and the plain check refuses it at every moment. Two entities that an answer
is kept under alike get the same answer. Two that have the same value at
each key which the policy names, and differ in whether a record was passed,
get different answers.

### Condition normalisation and SQL three-valued `NULL` compilation

`SenecaAccess/Normalize.lean` states two layers that turn a derived
`Condition` into a compact, database-executable query:

- **Condition normalisation (`Condition.normalize`).** Flattens conjunctions
  and disjunctions, deduplicates repeated literals, folds singleton `oneOf` to
  `equals` and empty `oneOf` to `never`, drops redundant `present` tests when
  an `equals` or `oneOf` on the same field is present, detects contradictions
  (`f = v₁ ∧ f = v₂` for `v₁ ≠ v₂`, `c ∧ ¬c`, `f = v ∧ ¬present f`, and
  `f = v ∧ f ∈ vs` with `v ∉ vs`) to fold directly to `Condition.never`,
  drops strictly subsumed disjuncts, and factors `(common ∧ f = v₁) ∨ (common ∧ f = v₂)`
  into `common ∧ f ∈ [v₁, v₂]`. Proved semantics-preserving and
  `WellNamed`-preserving (`Condition.holds_normalize_iff`,
  `Condition.WellNamed.normalize`, `Condition.SoundOn.normalize`,
  `Condition.ExactOn.normalize`, `Store.filter_read_normalize`).
- **SQL three-valued `NULL` compilation (`SqlCondition.ofCondition`,
  `SqlStore.toStore`).** Models Kleene three-valued logic (`SqlVal`, `eval3`).
  Proves that naive SQL `NOT (col = v)` drops entities where `col` is `NULL`
  (`SqlCondition.not_holds_naive_not_of_none`). Polarity-aware compilation
  emits explicit `IS NULL` guards (`col IS NULL OR col != v` and
  `col IS NULL OR col NOT IN vs`), is always two-valued
  (`SqlCondition.eval3_ofCondition`), agrees identically with
  `Condition.Holds` (`SqlCondition.holds_ofCondition_iff`), and bridges any
  `SqlStore` into `Store` with full abilities including `not := true`
  (`SqlStore.keeps_toStore`, `SqlStore.test_toStore_eq_holds`,
  `SqlStore.filter_read_toStore`), enabling exact SQL exclusion pushdown,
  `COUNT`, and `LIMIT`.

### Application query conjunction, bounds pushdown, and static projection

`SenecaAccess/Pushdown.lean` closes three pushdown gaps for real queries:

- **Application query conjunction (`Condition.withQuery`,
  `Keys.listWithQuery`).** Conjoins the application's own query with the
  access condition simplified under the query's fixed equalities and
  normalized (`Condition.holds_withQuery_iff`, `Store.filter_read_withQuery`).
  For keyed stores, `Keys.listWithQuery_eq_some`,
  `Directory.listIn_withQuery_eq_some`, and
  `Directory.listBounded_withQuery_eq_some` prove that a partition key fixed
  by the application query (such as `assignee_id = u0` in a cross-org query)
  can serve an index plan even when the access condition alone fixes none.
- **Request-known and context-known bounds pushdown
  (`Directory.requestBounds`, `Directory.conditionBounded`,
  `Directory.sufficientBounded`).** Collects the bounds already known from
  the request and context (`Directory.contextPlaces`, acting user bound,
  staff bound, and pinned-and-merged credential bound) and conjoins their
  conditions with the guarded pinned reach policy. Proved sound
  (`Directory.holds_conditionBounded_of_allowsEntityBounded`,
  `Directory.visibleBounded_read_conditionBounded`), zero-read
  short-circuiting when `conditionBounded = .never` (e.g., a frozen project or
  refusing user bound: `Directory.visibleBounded_eq_nil_of_conditionBounded_never`),
  and exact for store-side `COUNT`, `LIMIT`, and `FIRST` when
  `Kinds.ContextFixesPlaces` holds and the reach and request bounds are
  covered (`Directory.allowsEntityBounded_iff_holds_conditionBounded`,
  `Directory.read_conditionBounded_eq_visibleBounded`,
  `Directory.length_read_conditionBounded_eq_count`,
  `Directory.take_read_conditionBounded_eq_limited`,
  `Directory.head?_read_conditionBounded_eq_first`).
- **Static column projection under bounds (`Directory.staticBoundedKeys`).**
  Computes the full projected column set up front before querying the store
  (`Directory.visibleBounded_onlyKeys_context`,
  `Directory.visibleBounded_onlyKeys_of_superset`).

### Special-purpose entity fields for store selection

`SenecaAccess/SpecialFields.lean` states and proves four entity-field
mechanisms:

- **Save-side enforcement of `Helper` fields and `Keys.required`
  (`Helper.write`, `Helper.writeAll`, `Directory.toStoreWithHelpers`,
  `Directory.AllowsSaveWithHelpers`).** On every save, the plugin
  deterministically computes and overwrites each helper field from the
  entity's own fields, ignoring any client-sent value in that field
  (`Helper.write_ignores_client`). Under `Helper.Independent` and
  `Helper.DisjointFromSave`, every allowed save establishes `Helper.Exact`
  (hence `Helper.Carries`) and `Keys.Carries` while preserving `Complete`,
  `NamedFromAbove`, `SameEntityOf`, and `¬ StarRecord`
  (`Directory.AllowsSaveWithHelpers.exact_helpers`,
  `Directory.AllowsSaveWithHelpers.carries_keys`).
- **Exact and injective helpers for exclusions (`not`), `oneOf`, and
  `present` (`Helper.Exact`, `Helper.Injective`, `FlagHelper`).** Proves
  exact equivalence under `Condition.not`, `Condition.oneOf`, and (when
  total) `Condition.present` (`Helper.holds_not_equals_iff_exact`,
  `Helper.holds_oneOf_iff_exact`, `Helper.holds_present_iff_total`).
  `FlagHelper` materializes an arbitrary predicate (such as an exclusion
  `¬(confidential = true)`) into a stored equality column, proved exact and
  directly partition-key indexable (`FlagHelper.carries_write`,
  `FlagHelper.holds_rewrite_iff`, `FlagHelper.canServe_rewrite`).
- **Denormalized multi-valued access / ACL token fields (`TokenStore`,
  `entityScopeTokens`, `requestScopeTokens`).** Models Postgres GIN array
  overlap, MongoDB multikey `$in`, or an inverted ACL token index. Each
  entity stores `O(#ownership fields) + 1` scope tokens, and a request
  queries only the scope tokens of reach actors whose policy condition does
  not normalize to `never`. Proved sound for `visibleIn` and `visibleBounded`
  (`TokenStore.filter_readTokens`,
  `Directory.visibleIn_readTokens_scopeTokens`,
  `Directory.visibleBounded_readTokens_scopeTokens`) and exact when the token
  scheme is exact (`TokenStore.readTokens_eq_filter_of_exact`).
- **Cross-record mirrored helper fields (`Mirror`, `Mirror.Synced`,
  `Policy.mirroredCondition`, `Directory.mirroredConditionBounded`).** Copies
  a parent record attribute such as `@project.archived` onto a stored child
  field. When `Mirror.Synced` holds (matching value and parent record
  passed), both grants and exclusions on `@record.sourceField` push directly
  into the child store query (`Policy.holds_mirroredCondition_of_allowsEntity`,
  `Policy.allowsEntity_iff_holds_mirroredCondition`,
  `Directory.visibleBounded_read_mirroredConditionBounded`), with freshness
  linked to `Kept.History` (`Mirror.synced_of_history_unchanged`).

### K-way ordered merge, keyed-plan pagination, and raw-item stores

`SenecaAccess/PagedPlan.lean` closes multi-branch execution and paging:

- **K-way ordered merge and deduplication (`StrictRank`, `mergeTwo`,
  `mergeMany`, `dedupById`).** Merges `k` sorted branch streams in global
  order while dropping cross-branch duplicates, proved identically equal to
  `Store.readPlan` (`mergeMany_readPlan`, `dedupById_mergeMany_readPlan`).
- **Multi-branch keyed-plan pagination and early-stopping `LIMIT`
  (`readPlanPage`, `planPages`, `takePassing`, `limitedPlan`, `pageLoop`).**
  Proves keyed-plan page equality with `Listing.page` (`filter_readPlanPage`),
  full-list reconstruction (`flatten_planPages_of_end`), early-stopping
  streaming `LIMIT` (`limitedPlan_eq_limited`), and adaptive page-loop
  `LIMIT` (`pageLoop_eq_limited`).
- **Raw-item store lifting (`RawStore`).** Lifts sound and exact pushdown,
  `COUNT`, `LIMIT`, and `Directory.visibleBounded` directly to raw store items
  (`RawStore.filter_read`, `RawStore.map_read_eq_filter_of_exact`,
  `RawStore.visibleBounded_read_conditionBounded`).

### End-to-end switchable fast path and composite cache key

`SenecaAccess/FastPath.lean` composes all of the above with `Kept.lean` and
`Prepared.lean`:

- **Composite bounded cache key (`Directory.boundedEntityKey`,
  `Directory.allowsEntityBounded_congr_boundedEntityKey`).** Captures guard
  hit, ownership values, policy-in-force `entityKey`, and every bound's
  `entityKey`.
- **Prepared Patrun-router bounded checks (`Policy.checkPrepared`,
  `Directory.checkEntityBoundedPrepared`,
  `Directory.checkEntityBoundedPreparedStatic`).** Replaces linear pattern
  scans with `Policy.grantRouter` lookups (`Policy.checkPrepared_eq_decide`,
  `Directory.checkEntityBoundedPrepared_eq_decide`,
  `Directory.checkEntityBoundedPreparedStatic_eq_decide`).
- **Switchable master pipelines (`Directory.fastVisibleBounded`,
  `Directory.fastLimitedBounded`, `Directory.fastKeyedLimitedBounded`).**
  Controlled by `useFastPath : Bool` (`false` runs the plain reference check;
  `true` runs kept copies + mirrors + declarations + bounds pushdown + app
  query + normalization + zero-read short-circuit + store/keyed k-way merge +
  prepared router post-check), proved identical to the plain check for both
  switch values (`Directory.fastVisibleBounded_eq_visibleBounded`,
  `Directory.fastLimitedBounded_eq_limited`,
  `Directory.fastKeyedLimitedBounded_eq_limited`).

`SenecaAccess/OptimisationExamples.lean` validates all ten optimisation
scenarios side-by-side against the plain permission check, including
counterexamples for naive SQL `NOT`, missing `Keys.required`, and stale
cross-record mirrors.

## A worked example: an issue tracker

`SenecaAccess/TrackerExamples.lean` takes one application through the
sections above: an issue tracker, and eleven requests of one user under the
scope rule. It states no rule. Each statement in it is an example of the
definitions and theorems above, which the build checks, and the table of
[What is proved](#what-is-proved) lists nothing of it.

**The set-up.** The kinds of actor are `org`, `project` and `user`, which an
entity carries as `org_id`, `project_id` and `user_id`, and `team`, which is
plain. A project lies in an organisation. An issue carries its organisation
and its project, and holds its reporter and its assignee in plain fields.
The user `u0` is a member of the team `t0`, of the organisation `o0`, and of
`g1`, a team that stands for the guests of a second organisation, `o1`. By
their records `t0` is held in the project `p0` of `o0`, and `g1` in `o1`.
The reach of `u0` is `u0`, `t0`, `o0` and `g1`: neither `o1` nor a project
is in it.

No stored pattern names an organisation or a project. The policy of `o0`
grants a load of an issue, excluding an issue whose `confidential` is
`true`. The policy of `t0` grants a load of an issue, a save of an issue of
a project that is not archived, a remove of a closed issue of such a
project, and the message of the project report. The policy of `g1` grants a
load of an issue whose `public` is `true`, and a load of an issue for which
the application works out the derived value `assignee` as `true`. In the
examples the application works that value out for an issue that is open and
is assigned to `u0`. There are fourteen issues: three of `p0`, six of the
project `p1` of `o0`, one of its project `p2`, and four of a project `q0` of
`o1`.

Each request is that of `u0` in an operation context. For a list, the
application's query is given as the issues that it matches, and the list is
those issues, each checked as a load. The exact store is the store that
declares every ability and makes each test as this specification does
(`Store.exact`). A store that declares no "not", or no "or", is here one
that makes each test so and lacks that one ability.

- **1. The issues that are assigned to `u0`, in the context of `p0`.** The
  condition is the context's alone, and the sure condition of the policy's
  part is `always`. So `u0` may load an issue of the request exactly when
  the issue is within the context. The list is the two issues of `p0` that
  are assigned to `u0`. One of them is confidential: the policy of the
  organisation does not allow its load, and the policy of the team does.
  What the exact store gives for the condition is already the list,
  whichever issues of the request the application's query matches. So the
  store may take a limit and a count.
- **2. The issues that `u0` reported, in the context of `o0` alone.** The
  condition asks for the organisation, and for an issue of `p0` or one whose
  `confidential` is not `true`. The list leaves out a confidential issue
  that `u0` reported in `p1`. The pinned policy of the reach of `u0` is not
  covered for a load: the guests' grant on the derived value is left, and is
  not covered. The sure condition of the policy's part is the policy's part
  of the condition all the same. So it is weaker than the condition, and the
  condition is exact: `u0` may load an issue of the request exactly when the
  issue satisfies it, and what the exact store gives is already the list.
  The form with the guard list and the bounds is applied as well, with no
  guard list, no bound that a record names, no member of staff and no
  bounded credential. The condition for the policies that are asked with the
  guard list is then the condition of the request, and no bound applies to
  any of the fourteen issues. A store that declares no "not" is sent the
  condition without the exclusion, which folds to the organisation alone. It
  gives the confidential issue as well, and the final check of what it gives
  leaves the list.
- **3. The open issues of `p1`, newest first, with a limit.** In the context
  of `p1` the policy of the organisation alone is in force, for each of the
  six issues of `p1`. The condition is the context's, and that
  `confidential` is not `true`. An issue with no such field is allowed, and
  so is one that holds the text `true` there. The pinned policy of the reach
  is not covered for a load here either, and the condition is exact, as in
  request 2. What the exact store gives is already the list. So with a limit
  of two, the first two issues that the exact store gives are the list that
  the limit means. The first page ends with the sixth of the nine open
  issues. The rest of the list from that place is one issue, and with the
  first page it is the list.
- **4. A count of the open issues of `p1`.** The number of issues that the
  exact store gives is the count, three. The store that declares no "not"
  gives four: it counts a confidential issue, which is not in the list.
  Counted after the final check, what that store gives is the count.
- **5. A load of one issue by its id.** The issue lies in the project `p2`.
  In the context of `p0` it is not within the context, and the load is
  refused. In the context of `o0` alone the policy of the organisation is in
  force for it, and the load is allowed. No pattern is for a comment: the
  condition of a load of a comment is `never`, and no comment of the request
  is loaded.
- **6. The issues that are assigned to `u0`, with no context.** The
  application declares that `assignee` is `true` only where `assignee_id` is
  `u0`, which holds of each of the fourteen issues. With the declaration the
  condition is the "or" of four clauses, one for each grant of a load, and
  the fourth holds the declared condition. Without the declaration the
  fourth asks for the organisation `o1` alone. The condition is sound and
  not exact: the exact store gives five issues, and the list has four of
  them. The fifth is the closed issue of `o1` that is assigned to `u0`. Its
  `assignee_id` is `u0`, and the application works out no `assignee` for it.
  The final check of what that store gives leaves the list. A store that
  declares no "or" is sent `always` for the condition whole. Read once for
  each of the four parts, it gives the same five issues, and the final check
  leaves the list. The condition that `org_id` is one of `o0` and `o1` is
  weaker than the condition of the request, and that store can test it. Sent
  it, the store gives every issue that is assigned to `u0`, and the final
  check leaves the list. Newest first, a limit of two that the exact store
  takes gives the closed issue of `o1`, which the check refuses, and one
  issue more, where the list that the limit means has two issues. Taken
  after the final check, the limit gives that list.
- **7. A guest lists the issues of `o1`.** In the context of `o1` the policy
  of the guests alone is in force, for each of the four issues of `o1`. With
  the declaration the condition is the context's, and that the issue is
  public or is assigned to `u0`. Without it the condition is the context's
  alone. The exact store gives three issues and the list has two. So that
  store's count is three where the count is two, and counted after the final
  check, what it gives is the count. The condition has two parts. A store
  that declares no "or" and is sent the condition whole is sent what both
  parts ask, and gives the four issues of `o1`. Read once for each part, it
  gives three. Either way the final check leaves the list.
- **8. A list that a derived value decides.** Here the policy of `o0` grants
  as well a load of an issue for which the application works out the derived
  value `watcher` as `true`, beside its first grant and outside the
  exclusion. With no declaration for `watcher`, the condition in the context
  of `p1` is the context's alone, and in the context of `o0` it is the
  organisation alone. The exact store gives the six issues of `p1`, and the
  list has four: the three that the exclusion does not match, and a
  confidential one that `u0` watches. Where the application declares that
  `watcher` is `true` only where a field `watched` is `true`, the condition
  asks as well that `confidential` is not `true` or `watched` is `true`. The
  exact store then gives five issues, one of which is watched and not by
  `u0`, and the final check leaves the list.
- **9. An update, and a move.** The calling code passes each issue with the
  record of its project. In the context of `p0`, with a project that is not
  archived, an update that gives an issue of `p0` a new assignee is allowed.
  With that record passed once for the whole request, the sure condition of
  the policy's part of a save is `always`. So an update of issues of the
  request passes the check in the context exactly when the stored issue and
  the updated issue are both within the context. A move of the issue to `p1`
  is refused in the context of `p0`: the updated issue is not within it. It
  is refused in the context of `o0` alone as well. There the team's policy
  is in force for the stored issue and not for the updated one, so the
  stored issue passes the check of a save and the updated one does not. A
  move to a project `p3` that has no record fails as the move to `p1` does: the updated issue is not within the context of `p0`, and in the
  context of `o0` alone it does not pass the check of a save. As a save in
  the context of `o0` it fails two of the five things that a save asks: the
  issue as it would be stored does not carry every kind of where it lies,
  and the operation is not allowed. Where the policy of `o0` grants the save
  of an issue as well, the move to `p1` is saved in the context of `o0`, and
  the rule in the context allows the move to `p3`. That move still fails the
  same two things as a save. The issue as it would be stored does not carry
  every kind of where it lies. And the operation is not allowed: the project
  that the issue names is a place with no record, and a bound that applies
  to the issue refuses it. With an archived project the update of the
  assignee is refused, and with the record of an archived project passed
  once for the whole request the condition of a save is `never`.
- **10. A remove of every closed issue of `p0`.** The remove takes the two
  closed issues of `p0`, one of them confidential, and leaves the open issue
  of `p0` and a closed issue of `p1`. Where no record is passed once, the
  condition asks for the context and for a closed issue, and the sure
  condition of the policy's part is `never`. What the exact store gives for
  the condition, each issue then checked as a remove, is what the remove of
  every match removes. With the project archived that store still gives the
  two closed issues, and the check refuses each, so the condition is not
  exact. With the record of an archived project passed once for the whole
  request the condition is `never`, and no issue of the request may be
  removed. With the record of a project that is not archived passed once,
  the pinned policy of the reach of `u0` is covered, and an issue of the
  request may be removed exactly when it satisfies the condition.
- **11. The project report.** The message names no entity. In the context of
  `p0` the team's policy is in force, and the report is allowed. A context
  that names `p0` alone is completed with `o0`, and the report is allowed
  there too. In the context of `o0` alone, and in the context of `o1`, the
  team's policy is not in force, and the report is refused.

**What is left outside this worked example.** Index selection and plans by
key are not worked here (`SenecaAccess/KeyedExamples.lean` has keyed
reads). Of request 1, the order that the store applies is not worked. Of
request 3, a store that drops an issue with no `confidential` field, and
one that compares loosely, are not worked:
`SenecaAccess/ConditionExamples.lean` has a store whose tests are loose. Of
request 5, which fields the check of the issue reads is not worked, and
neither is a kept entity that saves the read:
`SenecaAccess/ReadsExamples.lean` and `SenecaAccess/KeptExamples.lean` have
examples of each. Of request 6, the fourth clause as the application's query
folds it is not worked. Neither is a merge by id, or in order, of what the
reads of the parts give: what a store gives for a condition that is sent in
parts is by definition each entity that it gives for some part, once, in the
order of the entities that the application's query matches
(`Store.readParts`). The condition "one of" of request 6 is given to the
store by hand: sent the condition whole, a store that declares no "or" is
sent `always`. Of requests 6 and 7, reading on until a limit is met, with a
store that is read in parts, is not worked. Of request 7, the helper token
is not worked: `SenecaAccess/DeclaredExamples.lean` has a helper field. Of
request 8, a declaration that a list which the issue keeps contains the
acting user's id is not worked: a condition has no test that a list contains
a value. Neither is a list that the application narrows by the ids that it
holds. Of request 9, a derived value that is worked out for the stored issue
and for the updated one is not worked. Of request 11, a prepared router that
answers without the store is not worked:
`SenecaAccess/PreparedExamples.lean` has prepared policies.

## What is proved

| Property                                      | Where                                                  |
| --------------------------------------------- | ------------------------------------------------------ |
| A key has one value in a query                | by construction: a query is a function                 |
| Binary: the answer can be computed            | the `Decidable` instances for `Permission.Permits`, `Policy.Allows`, `Policy.AllowsMessage`, `Policy.AllowsEntity` and `Policy.AllowsOperation`, and for `Directory.AllowsEntityIn`, `Directory.AllowsOperationIn` and `Directory.AllowsMessageIn`. Whether the system values say where a request is, whether a policy names no system value of a kind, and whether a configuration is well named, can each be computed: the `Decidable` instances for `Kinds.Placed`, `Kinds.PlacedChosen`, `Policy.NamesNoKind` and `Kinds.WellNamed`. So can each other condition of the theorems on the pinned policy, and its answer with the guard: the instances for `Kinds.StatesNoField`, `Kinds.UserNotChosen`, `Directory.NoStarId`, `Directory.NamesKinds`, `Directory.AllowsEntityPinned` and `Directory.AllowsMessagePinned` |
| Default deny                                  | `Permission.not_permits_nil`, `Policy.not_allows_of_grants_eq_nil` |
| Grants only add, none takes away              | `Permission.Permits.mono`, `Policy.Allows.grant_mono`, `Policy.Allows.union_left` |
| A permission is a set                         | `Permission.permits_congr`, `Permission.permits_append` |
| The order of a pattern's pairs does not matter | `matches_congr_pairs`                                 |
| Specificity does not matter to the answer     | `Permission.permits_cons_of_contains`                  |
| Asking for less matches more                  | `Patrun.Matches.of_contains`                           |
| A permission ignores values for extra keys    | `matches_of_within`, `matches_congr`, `Permission.Permits.extend` |
| The empty pattern matches everything          | `matches_nil`, `Permission.permits_of_empty_mem`       |
| An exact value asks for that value            | `matches_single_iff`                                   |
| The star asks only that the key has a value   | `matches_star_iff`, `Permission.permits_star_iff`      |
| A query is nothing more than its values       | `Within.antisymm`                                      |
| A single grant is the permission              | `Policy.allows_grant`                                  |
| A merge allows what any part allows           | `Policy.allows_merge`, `Policy.allows_grant_append`    |
| The order of a merge does not matter          | `Policy.allows_union_comm`, `Policy.allows_union_assoc` |
| A policy without exclusions is one permission | `Policy.allows_iff_permits_grants`                     |
| A policy allows nothing its grants do not     | `Policy.Allows.permits_grants`                         |
| An exclusion only takes away, and it wins     | `Policy.Allows.of_excluding`, `Policy.not_allows_excluding_of_permits` |
| An exclusion around a merge reaches every part | `Policy.allows_excluding_union`, `Policy.Allows.excluding_one` |
| Every policy is a flat list of clauses        | `Policy.allows_iff_clauses`                            |
| When facts are added, only an exclusion can turn a yes into a no | `Policy.Allows.extend_of_not_excluded`, `Policy.Allows.extend` |
| A missing fact can escape an exclusion        | `Policy.exception_exists`                              |
| A policy sees a query only through its patterns | `Policy.allows_congr`                                |
| A key is read from the source its mark names   | `gather_of_message`, `gather_of_stored`, `gather_of_derived`, `gather_of_system` |
| The calling code states no system value        | `gather_markSystem`, `gather_of_system_eq_none`       |
| A message cannot state a fact                 | `gather_congr_message`, `Policy.allowsEntity_congr_message` |
| A fact cannot change what the message says    | `gather_congr_facts`                                   |
| Whatever it is named, a field is read as a stored fact, a derived value as a derived value and a system value as a system value | `sourceOf_markField`, `sourceOf_markRecordField`, `sourceOf_markDerived`, `sourceOf_markSystem` |
| A field of the entity whose name is a field name is never taken for a field of a named record | `markField_ne_markRecordField` |
| A stored fact and a derived value never share a key | `markField_ne_markDerived`, `markRecordField_ne_markDerived` |
| A system value shares a key with no stored fact and no derived value | `markField_ne_markSystem`, `markRecordField_ne_markSystem`, `markDerived_ne_markSystem` |
| Two fields never share a key, nor do two derived values, nor two named records whose names are field names | `markField_inj`, `markDerived_inj`, `markRecordField_inj` |
| A fact keeps its value under its marked key   | `queryOf_entityFacts`, `queryOf_recordFacts`, `queryOf_derivedFacts` |
| The check reads a field of the entity, of the actor and of a named record as it was passed, when each field of the entity has a field name, each record is passed under a field name, no two under one name, and none with the entity is named `actor` | `gather_markField`, `gather_markRecordField_actor`, `gather_markRecordField` |
| The check reads a derived value as it was derived, whatever the names are | `gather_markDerived` |
| A field of a record that is not passed has no value, under the same conditions | `gather_markRecordField_of_not_passed` |
| A record that is passed is said to be passed, under the same conditions | `gather_markRecord` |
| A field of a record that was not passed counts as left out, and a field of a record that was passed does not | `leftOut_of_not_passed`, `leftOut_of_passed` |
| Whether the names a check is passed meet the seven conditions can be computed | the `Decidable` instance for `WellNamed`, `checkNames_eq_ok_iff` |
| The check of the names gives an error exactly when a name breaks a condition, and the error is true of what was passed | `checkNames_eq_ok_iff`, `holds_of_checkNames`, `exists_holds_iff` |
| The check gives an answer exactly when the names meet the conditions, and otherwise an error that is true of what it was passed | `Policy.check_eq_ok_iff`, `Policy.holds_of_check`, `Policy.check_error_of_not_wellNamed` |
| With the names as the conditions say, a policy may name the key of every fact the calling code passes, apart from the key that says a record was passed | `isPolicyKey_of_wellNamed` |
| A well formed policy may name the key of every field, field of a named record, derived value and system value whose names follow the grammar | `isPolicyKey_markField`, `isPolicyKey_markRecordField`, `isPolicyKey_markDerived`, `isPolicyKey_markSystem` |
| The key that says a record was passed is not a key that a policy may name | `isPolicyKey_markRecord` |
| Whether a policy is well formed, whether it gives each key once, and whether it can be defined can each be computed | the `Decidable` instances for `Policy.WellFormed`, `Policy.KeyedOnce` and `Policy.Definable` |
| A policy is given back when it is defined exactly when it can be defined: it is well formed, and each of its patterns gives each key once. It is otherwise refused with an error that is true of it | `Policy.define_eq_ok_iff`, `Policy.holds_of_define`, `Policy.exists_holds_iff_not_definable` |
| The merge of policies that can be defined can be defined, and so can such a policy as it is asked | `Policy.Definable.merge`, `Policy.Definable.asked` |
| The patterns of a policy that can be defined are well keyed, so the router that holds them finds something exactly when they permit | `Policy.Definable.wellKeyed_patterns` |
| Two patterns as one match exactly the queries that both match. The one pattern gives each key once where the first does. Its keys begin with the keys of the first, and it names no key that the two do not | `matches_joinPattern_iff`, `nodup_keys_joinPattern`, `keys_joinPattern`, `keys_joinPattern_subset` |
| What two policies that can be defined both allow can be defined | `Policy.Definable.both`, `Policy.KeyedOnce.both`, `Policy.WellFormed.both` |
| Leaving a derived value, a system value or a record out never helps | `Policy.AllowsEntity.supply`, `Policy.AllowsEntity.supply_derived`, `Policy.AllowsEntity.supply_system`, `Policy.AllowsEntity.supply_record` |
| With nothing left out, the entity check is the rule | `Policy.allowsEntity_iff_allows`, `Policy.allowsEntity_iff_allows_of_passed` |
| The entity check allows nothing the rule does not | `Policy.AllowsEntity.allows`                       |
| The entity check is a flat list of clauses    | `Policy.allowsEntity_iff_clauses`                      |
| A list shows exactly the entities the actor may load | `Policy.mem_visible_iff_load`, `Policy.mem_visible_iff` |
| An update needs the stored entity allowed     | `Policy.allowsEntity_stored_of_update`                 |
| An update needs the written entity allowed    | `Policy.allowsEntity_updated_of_update`                |
| An exclusion around a policy holds on both sides of an update | `Policy.not_allowsOperation_update_of_excluded` |
| An entity that an exclusion around a policy excludes is never listed | `Policy.not_mem_visible_of_excluded` |
| Allowing more queries allows more operations  | `Policy.AllowsOperation.mono`, `Policy.mem_visible_mono` |
| For a message that names no entity, a key is read from the source its mark names, and no fact about an entity has a value | `gatherMessage_of_message`, `gatherMessage_of_stored`, `gatherMessage_of_derived`, `gatherMessage_of_system` |
| The message check reads a system value as the core filled it and a field of the actor as it was passed. A field of an entity and a field of a named record other than the actor's have no value | `gatherMessage_markSystem`, `gatherMessage_markRecordField_actor`, `gatherMessage_markField`, `gatherMessage_markRecordField` |
| A message cannot state a fact, in the message check too | `gatherMessage_congr_message`, `Policy.allowsMessage_congr_message` |
| For a policy that names no marked key, the message check is the rule on the message itself | `Policy.allowsMessage_iff_allows_of_message_keys` |
| The message check is the rule on the gathered query: a single grant, a merge, an exclusion as it is written, a flat list of clauses, and default deny | `Policy.allowsMessage_grant`, `Policy.allowsMessage_union`, `Policy.allowsMessage_merge`, `Policy.allowsMessage_excluding`, `Policy.allowsMessage_iff_clauses`, `Policy.not_allowsMessage_of_grants_eq_nil` |
| A pattern that tests a key with no value matches no query | `not_matches_of_eq_none`                             |
| An exclusion that tests a fact which is not there excludes no message: a system value that was not filled, or a derived value | `Policy.allowsMessage_excluding_of_missing`, `Policy.allowsMessage_excluding_of_unfilled`, `Policy.allowsMessage_excluding_of_derived` |
| A system value that is not filled can let a message pass: some policy that can be defined allows a message while the value is not filled, and refuses it once it is | `Policy.checkMessage_unfilled_exists` |
| What two policies both allow, for a message that names no entity. `Policy.both` of a policy and a grant that asks with the star for a system value allows a message exactly when the policy allows it and the core filled the value | `Policy.allowsMessage_both_iff`, `Policy.allowsMessage_both_filled_iff` |
| The message check allows whatever the entity check allows with no entity | `Policy.AllowsEntity.allowsMessage`, `Policy.checkMessage_of_check` |
| Where nothing that an exclusion tests was left out, the message check is the entity check with no entity, and so for a policy with no exclusion | `Policy.allowsMessage_iff_allowsEntity`, `Policy.allowsMessage_iff_allowsEntity_of_exclusions_eq_nil`, `Policy.checkMessage_eq_check` |
| The message check gives an answer exactly when each field of the actor's record has a field name, and otherwise the error that the entity check gives with no entity | `Policy.checkMessage_eq_ok_iff`, `Policy.checkMessage_of_wellNamed`, `Policy.holds_of_checkMessage`, `Policy.checkMessage_eq_error_iff` |
| A policy built from a list of clauses allows a query exactly when some clause grants it and does not exclude it. For an entity it is the same, with each pair of an exclusion whose key was left out counted as met | `Policy.allows_ofClauses`, `Policy.allowsEntity_ofClauses` |
| Storing a policy as its clauses loses nothing: the policy built from them answers as the policy does, for the rule, an entity, a message that names no entity, an operation and a list, and it can be defined exactly when the policy can | `Policy.allows_ofClauses_clauses`, `Policy.allowsEntity_ofClauses_clauses`, `Policy.allowsMessage_ofClauses_clauses`, `Policy.allowsOperation_ofClauses_clauses`, `Policy.visible_ofClauses_clauses`, `Policy.definable_ofClauses_clauses` |
| The policy of a stored policy, for a user, allows a query exactly when some clause, filled for the user, grants it and does not exclude it. For an entity it is the same, with each pair of an exclusion whose key was left out counted as met | `StoredPolicy.allows_policy_iff`, `StoredPolicy.allowsEntity_policy_iff` |
| A stored pattern filled for a user matches exactly where its pairs that hold a value match and each key left open has the user's id, for every id but the text `*` | `StoredPattern.matches_fill_iff` |
| Filled for the id `*`, a stored pattern asks only that each key left open has a value | `StoredPattern.matches_fill_star_iff` |
| A stored policy is built for a user exactly when its policy for the user can be defined, and the user's id is not the text `*` where it has an open value. It is otherwise refused with an error that is true of it | `StoredPolicy.build_eq_ok_iff`, `StoredPolicy.holds_of_build`, `StoredPolicy.exists_holds_iff_not_built` |
| Filling changes no key. So whether a stored policy can be defined does not depend on the user, and nor does the error with which `Policy.define` refuses it | `StoredPolicy.keys_patterns_policy`, `StoredPolicy.definable_policy_congr`, `StoredPolicy.define_policy_error_congr`, `Policy.definable_congr`, `Policy.define_error_congr` |
| A stored policy that is built for one user is built for every user whose id is not the text `*`. One with no open value has one policy for every user, and is built alike for all | `StoredPolicy.build_of_build`, `StoredPolicy.policy_eq_of_hasOpen_eq_false`, `StoredPolicy.build_eq_of_hasOpen_eq_false` |
| Every policy can be stored with no value left open. Its policy for every user is then the policy built from the clauses of the policy, and it is built exactly when the policy can be defined | `StoredPolicy.policy_ofPolicy`, `StoredPolicy.hasOpen_ofPolicy`, `StoredPolicy.build_ofPolicy_eq_ok_iff` |
| The found value never changes the answer      | `find_isSome_iff`, `find_gather_isSome_iff`            |
| patrun's: `find` answers as defined, in whatever order different patterns were added | `Patrun.Router.find_spec`, `Patrun.Before.total`, `Patrun.Router.find_eq_of_table_eq` |
| patrun's: `matches` answers every matching pattern with its data, and the found value is the data of the first | `Patrun.Router.matches_spec`, `Patrun.Router.find_eq_matches_head` |
| The stored form of a pattern that gives each key once matches the same queries | `matches_canon_iff` |
| Adding a pattern that gives each key once, and has no empty key, adds what it matches | `permits_ofRouter_add_iff` |
| A well keyed permission can be held in a router | `Permission.toRouter_valid`, `Permission.find_toRouter_isSome_iff` |
| A policy that can be defined is asked of a router for each clause: it allows a query exactly when, for some clause, the router that holds the granted patterns finds something and the router that holds the excluded patterns finds nothing | `Policy.allows_iff_find`, `Policy.Definable.wellKeyed_clause` |
| The pairs of a pattern that a query can answer are the pattern without the keys that the query left out. So for an entity the router of a clause's exclusion holds its patterns without those keys | `answerable_eq_withoutKeys`, `Policy.allowsEntity_iff_find`, `Policy.allowsEntity_iff_find_leftOutKeys` |
| One router holds patterns that share data. Where each pattern gives each key once and has no empty key, `collect` gives a mark exactly when a pattern that was given with it matches | `mem_collect_indexRouter`, `indexRouter_valid` |
| A policy that can be defined is asked of one router. `collect` names the clauses that grant, and the policy allows a query exactly when one of them does not exclude it, for the rule and for an entity | `Policy.mem_collect_grantRouter`, `Policy.allows_iff_collect`, `Policy.allowsEntity_iff_collect` |
| A stored policy is prepared once for every user. What is built for a user allows a query exactly when `collect` gives a place whose open keys each have the user's id, and the clause at that place, filled for the user, does not exclude the query | `StoredPolicy.exists_collect_grantRouter_iff`, `StoredPolicy.allows_iff_collect_of_build`, `StoredPolicy.allowsEntity_iff_collect_of_build`, `StoredPattern.matches_fill_iff_of` |
| The reach of a user is a finite list, whatever cycles the memberships hold: an actor is listed with a scope exactly when it is held in that scope, and each pair is listed once | `Directory.mem_reach`, `Directory.nodup_reach`, `Directory.mem_handsOn`, `Directory.mem_actors`, `Directory.reaches_iff_handsOn` |
| Every actor of a reach has a record, and so has every actor on a chain. A user with no record reaches nothing, and its reach is the empty list | `Directory.Reaches.isSome`, `Directory.HeldIn.isSome`, `Directory.HandsOn.isSome`, `Directory.not_reaches_of_no_record`, `Directory.reach_eq_nil_of_no_record`, `Directory.not_handsOn_of_no_record` |
| An actor whose id is the text `*`, or whose record gives a kind that text as its id, has no scope, whatever its record holds. An actor has a scope exactly when it is an actor and its record gives that scope, so no scope from a record gives a kind that id. A directory that is read from records has no actor of that id. In a directory with none, such an actor is in no reach and nothing is reached through it, a user of that id reaches nothing, and no scope that an actor is held in gives a kind that id | `Kinds.scope_eq_none_of_noActor`, `Kinds.scope_eq_none_of_id_star`, `Kinds.scope_eq_none_of_gives_star`, `Kinds.scope_eq_some_iff`, `Kinds.scope_eq_recordScope`, `Kinds.noActor_iff_of_recordScope`, `Kinds.id_ne_star_of_scope`, `Kinds.ne_star_of_mem_scope`, `Directory.starFree_ofRecords`, `Directory.StarFree.scope_eq_none`, `Directory.StarFree.not_reaches_of_star`, `Directory.StarFree.not_handsOn_of_star`, `Directory.StarFree.not_reaches_of_user_star`, `Directory.StarFree.reach_eq_nil_of_user_star`, `Directory.StarFree.ne_star_of_handsOn`, `Directory.StarFree.ne_star_of_heldIn` |
| The user is held in its own scope and in no other, and hands on the empty scope and no other | `Directory.heldIn_user_iff`, `Directory.HandsOn.eq_nil_of_user` |
| More memberships never take an actor out of a reach, nor out of a scope that it is held in | `Directory.HeldIn.mono`, `Directory.Reaches.mono`, `Directory.HeldIn.addMembership` |
| A scope from a record names only kinds of the configuration, and gives each kind one id at most where the configuration names each kind once | `Kinds.mem_names_of_mem_scope`, `Kinds.nodup_kinds_scope` |
| What an actor owns can be defined, whatever is stored. An actor with no stored policy, or with one that is not built, owns the policy that grants nothing | `Policy.definable_ownedBy`, `Policy.ownedBy_of_none`, `Policy.ownedBy_of_build`, `Policy.ownedBy_of_error`, `Policy.not_allows_nothing`, `Policy.not_allowsEntity_nothing` |
| The policy that applies to a user allows what the policy of some actor of the reach allows: by the rule, for an entity, and for a message that names no entity | `Directory.allows_applies`, `Directory.allowsEntity_applies`, `Directory.allowsMessage_applies`, `Directory.allows_appliesStored`, `Policy.allows_ofActors`, `Policy.allowsEntity_ofActors`, `Policy.allowsMessage_ofActors`, `Policy.allowsEntity_merge` |
| The order in which the actors of a reach are found, and an actor found twice, change no answer | `Policy.allows_ofActors_congr`, `Policy.allowsEntity_ofActors_congr`, `Policy.allowsMessage_ofActors_congr`, `Policy.allowsOperation_ofActors_congr`, `Policy.visible_ofActors_congr` |
| A new membership never takes access away | `Directory.allows_applies_mono`, `Directory.allowsEntity_applies_mono`, `Directory.allowsMessage_applies_mono`, `Directory.allowsOperation_applies_mono`, `Directory.mem_visible_applies_mono`, `Policy.Allows.ofActors_mono`, `Policy.AllowsEntity.ofActors_mono` |
| No policy is asked for a user whose id is the text `*`, in a directory with no actor of that id: the policy that applies to that user is the policy that grants nothing | `Directory.StarFree.applies_eq_nothing_of_user_star` |
| The policy that applies can be defined where each owned policy can, and so whatever is stored | `Policy.definable_ofActors`, `Directory.definable_applies`, `Directory.definable_appliesStored` |
| A kept copy that covers a user's reach gives the same reach, and so the same answers: for the rule, an entity, a message that names no entity, an operation and a list | `Directory.heldIn_withMemberships`, `Directory.mem_reach_withMemberships`, `Directory.mem_actors_withMemberships`, `Directory.allows_applies_withMemberships`, `Directory.allowsEntity_applies_withMemberships`, `Directory.allowsMessage_applies_withMemberships`, `Directory.allowsOperation_applies_withMemberships`, `Directory.visible_applies_withMemberships` |
| A faithful copy covers the reach, whatever the records are, and the copy that `Directory.keptCopy` gives is faithful | `Directory.Faithful.covers`, `Directory.faithful_keptCopy`, `Directory.handsOn_bare_iff`, `Directory.Reaches.leads`, `Directory.HandsOn.leads` |
| A copy covers the reach under every state of the records exactly when it holds only memberships, and every membership of each actor that the memberships lead to | `Directory.covers_of_any_records_iff` |
| A context is completed from the records of the actors that it names. The completed context gives each kind one id at most, whatever was sent, and a context that is not consistent is completed as its user alone | `Directory.mem_completed_of_consistent`, `Directory.mem_completed_of_mem`, `Directory.oneEach_completed`, `Directory.oneEach_completedFor`, `Directory.completed_of_not_consistent`, `Directory.fst_of_mem_completed` |
| Among the scopes that records give, a context that names a kind is not consistent where every kind of that name in the configuration is plain, and it is completed as its user alone. A context that names only kinds which the configuration names as carried or chosen is consistent exactly when every actor that it names has a scope, and together they give each kind one id at most | `Directory.not_consistent_ofRecords_of_plain`, `Directory.not_consistent_ofRecords_of_sort_plain`, `Directory.completed_ofRecords_of_plain`, `Directory.consistent_ofRecords_iff`, `Directory.givesItself_ofRecords_iff`, `Kinds.own_mem_scope_iff`, `Directory.not_consistent_of_not_givesItself` |
| Ownership never grants: whatever is allowed in a context is allowed by the policy that applies to the user | `Directory.AllowsEntityIn.applies`, `Directory.AllowsOperationIn.applies`, `Directory.AllowsMessageIn.applies`, `Directory.mem_visible_of_mem_visibleIn`, `Directory.InForce.reaches`, `Directory.InForceMessage.reaches` |
| A request in a context is the check of the merge of the policies in force, and an entity that is allowed is within the context | `Directory.allowsEntityIn_iff`, `Directory.allowsMessageIn_iff`, `Directory.AllowsEntityIn.within`, `Directory.mem_inForce`, `Directory.mem_inForceMessage`, `Directory.mem_visibleIn`, `Directory.definable_policyInForce` |
| The policy of an actor that is held in the empty scope is in force for every request. An actor that is held only in scopes which contradict the completed context is in force for no entity within the context, and for no message in it | `Directory.inForce_of_heldIn_nil`, `Directory.inForceMessage_of_heldIn_nil`, `Directory.not_inForce_of_contradicts`, `Directory.not_inForceMessage_of_contradicts` |
| A new membership never takes access away in a context | `Directory.InForce.mono`, `Directory.AllowsEntityIn.mono`, `Directory.AllowsOperationIn.mono`, `Directory.mem_visibleIn_mono`, `Directory.InForceMessage.mono`, `Directory.AllowsMessageIn.mono` |
| A kept copy that covers the reach changes no answer in a context | `Directory.inForce_withMemberships`, `Directory.allowsEntityIn_withMemberships`, `Directory.allowsOperationIn_withMemberships`, `Directory.visibleIn_withMemberships`, `Directory.inForceMessage_withMemberships`, `Directory.allowsMessageIn_withMemberships`, `Directory.completed_withMemberships`, `Directory.withinContext_withMemberships`, `Directory.completedFor_withMemberships` |
| A context that is not consistent is answered with the policies in force of the context that names its user alone, where the record of that user gives the user and nothing else. A message's own ids still have to repeat the context as it was sent, and an entity still has to be within it | `Directory.InForceMessage.user_alone`, `Directory.allowsMessageIn_of_not_consistent`, `Directory.allowsEntityIn_of_not_consistent`, `Directory.withinContext_of_not_consistent`, `Directory.completed_userAlone`, `Directory.completed_nil` |
| A user with no record is allowed nothing, in any context | `Directory.not_allowsEntityIn_of_no_record`, `Directory.not_allowsMessageIn_of_no_record` |
| A user whose id is the text `*` is allowed nothing, in any context, in a directory with no actor of that id: no entity, no operation and no message, and a list is empty. There a context that names an actor of that id is not consistent, and no completed context gives a kind other than `user` that id | `Directory.StarFree.not_allowsEntityIn_of_user_star`, `Directory.StarFree.not_allowsOperationIn_of_user_star`, `Directory.StarFree.visibleIn_eq_nil_of_user_star`, `Directory.StarFree.not_allowsMessageIn_of_user_star`, `Directory.StarFree.not_consistent_of_names_star`, `Directory.StarFree.ne_star_of_mem_completed` |
| Naming more in a context never allows an entity that was refused, where the context that names more is consistent and gives a chosen kind no more. Naming one more actor of a carried kind is such a change, where the scopes come from records and the configuration names each kind once | `Directory.AllowsEntityIn.of_more`, `Directory.AllowsEntityIn.of_more_carried`, `Directory.Consistent.of_subset`, `Directory.mem_completed_of_subset`, `Kinds.eq_own_of_mem_scope_of_chosen` |
| Where the context gives every kind of a scope, an entity that is within the context and carries those kinds lies in the scope exactly when a message would | `Kinds.liesIn_iff_messageLiesIn`, `Directory.inForce_iff_of_names`, `Kinds.gives_iff` |
| A user who holds nothing in what a context names has, for a message, the policies in force of the context that names its user alone, and the rule answers by what was sent and by those policies. The user's own scope is the user alone, and where the context names no user the records of the actors that it names give none | `Directory.inForceMessage_iff_userAlone`, `Directory.allowsMessageIn_iff_userAlone`, `Directory.mem_completedFor_userAlone_iff`, `Directory.mem_completedFor` |
| A message that is allowed in a context holds, in each ownership field, the id that the context names for the kind of the field as it was sent, and the acting user's id in the user's field where the context names no user. A key for a kind other than `user` that the context does not name is refused. Two directories in which the same actors are in force for a message answer it alike, with the same policy for each actor and the same facts about the request | `Directory.AllowsMessageIn.eq_of_mem`, `Directory.AllowsMessageIn.eq_user_of_lookup_eq_none`, `Directory.not_allowsMessageIn_of_not_named`, `Directory.allowsMessageIn_congr_inForceMessage`, `Kinds.repeats_iff`, `Kinds.repeats_iff_of_oneEach`, `Kinds.Repeats.eq_of_mem`, `Kinds.Repeats.eq_user_of_lookup_eq_none`, `Kinds.not_repeats_of_not_named`, `Kinds.repeats_of_no_field`, `mem_sentFor` |
| What the core writes for a context says where the request is, whatever other system values it fills. The values that are written for a message serve a request on an entity as well, where the kind `user` is not a chosen kind | `Kinds.placed_requestFacts`, `Kinds.Placed.chosen`, `Directory.placedChosen_of_placed_completedFor`, `Kinds.Placed.eq_some_iff`, `Kinds.PlacedChosen.eq_some_iff` |
| The rule reads a query only at the keys that the policy names. The entity check reads it there, and at whether each key of an exclusion was left out, which two queries that agree on the key do alike where they agree on whether its record was passed | `Policy.allows_congr_keys`, `Policy.allows_asked_congr`, `Policy.allows_asked_congr_exclusions`, `leftOut_congr`, `leftOut_congr_passed` |
| The entity check reads an entity at the fields of stored records and the derived values that the policy names, and at whether each record that an exclusion names was passed. It reads the message at the keys that the policy names. It reads the actor's facts at the fields of stored records and the system values that the policy names, and at whether they state the mark of each record that an exclusion names. The check of a message that names no entity reads the same keys of the two | `gather_congr`, `Policy.allowsEntity_congr`, `Policy.allowsEntity_congr_entity`, `Policy.allowsEntity_congr_actor`, `Policy.allowsEntity_congr_message_keys`, `Policy.allowsMessage_congr` |
| An entity that is cut down to the keys which a policy reads, or to those and more, gets the answer of the whole entity, for an entity and for an operation. A list of entities that are cut down so is the list of the whole entities, cut down. Where the names that it is passed meet the seven conditions, the check that is passed names gives the answer of the entity that is cut down. It gives the same answer of shorter lists: the fields and the derived values whose keys are kept, and each record of which the mark or the key of a field is kept | `Policy.allowsEntity_onlyKeys`, `Policy.allowsOperation_onlyKeys`, `Policy.visible_onlyKeys`, `Policy.check_eq_onlyKeys`, `Policy.check_cut`, `queryOf_checkedFacts_cut`, `wellNamed_cut` |
| "Within", "lies in", the places that an entity names, which policies are in force and which bounds apply are read from the ownership fields of the entity alone | `Kinds.within_congr`, `Kinds.liesIn_congr`, `Kinds.places_congr`, `Directory.inForce_congr`, `Directory.entityBounds_congr` |
| In a context, an entity that is cut down gets the answer of the whole entity where the keys that are kept hold the ownership fields and each key that the policy of an actor which is in force for the entity reads, and with the guard list and the bounds each key that a bound which applies reads | `Directory.allowsEntityIn_congr_entity`, `Directory.allowsEntityIn_onlyKeys_inForce`, `Directory.allowsEntityBounded_congr_entity`, `Directory.allowsEntityBounded_onlyKeys_inForce` |
| The same holds where the keys hold the ownership fields and each key that the policy of an actor of the user's reach reads, and with the guard list and the bounds each key that a bound reads which applies to an entity that is checked: for an entity, for an operation, and for a list, which is then the list, cut down. The system's own request, on an operation as it is given, reads what the policy that the configuration gives the system reads | `Directory.allowsEntityIn_onlyKeys`, `Directory.allowsOperationIn_onlyKeys`, `Directory.visibleIn_onlyKeys`, `Directory.allowsEntityBounded_onlyKeys`, `Directory.allowsOperationBounded_onlyKeys`, `Directory.visibleBounded_onlyKeys`, `Directory.allowsOperationFrom_onlyKeys` |
| An update is allowed of a stored entity that is cut down as it is of the whole, where the keys hold `id`, each key that the policy of an actor of the user's reach reads, each key that a bound reads which applies to the stored entity as the update places it, the ownership fields of a kind that is not the record of an actor, and of the record of an actor the fields that place the update: each field that names a policy or a bound and each ownership field of the configuration. The same holds of the update of a membership | `Directory.allowsSave_update_onlyKeys`, `Directory.allowsMembershipSave_update_onlyKeys`, `EntityKind.renames_onlyKeys`, `Kinds.moves_onlyKeys`, `EntityKind.placedFor_update_onlyKeys`, `Kinds.ownership_id_or_field` |
| The remove of a record is allowed of a stored record that is cut down as it is of the whole, where the keys hold the ownership fields of the kind as the remove places it from above, each key that the policy of an actor of the user's reach reads, and each key that a bound reads which applies to the record so placed. Where the kind of record carries its own kind by no field, those ownership fields are among the ownership fields of the kind | `Directory.allowsOperationPlaced_remove_onlyKeys`, `Kinds.ownership_above_subset`, `Kinds.fieldOf_above_of_ne` |
| A condition reads an entity at the fields that it names, and at nothing else | `Condition.holds_congr` |
| A condition that is weaker than a sound one is sound. Two conditions that are each sound are sound together, and a condition that is sound for a check is sound for one that allows no more. The condition that every entity satisfies is sound for every check. An exact condition is sound, and a condition that is sound or exact is so among any entities | `Condition.Sound.weaker`, `Condition.SoundOn.weaker`, `Condition.Sound.and`, `Condition.Sound.of_less`, `Condition.sound_always`, `Condition.Exact.sound`, `Condition.Sound.soundOn`, `Condition.Exact.exactOn`, `Condition.ExactOn.soundOn` |
| The condition that a store is sent is one that the store can test, and it is weaker than the condition, so it is sound where the condition is. It is of stored fields where the condition is. A condition that the store can test is sent as it is | `Condition.fits_weaken`, `Condition.weaken_weaker`, `Condition.Sound.weaken`, `Condition.adapt_spec`, `Condition.fits_adapt`, `Condition.WellNamed.weaken`, `Condition.fields_adapt_subset`, `Condition.adapt_of_fits`, `Condition.weaken_of_fits`, `Store.sent_of_fits` |
| An entity satisfies a condition exactly when it satisfies one of its parts, so the parts of a condition that is sound among some entities are sound together among them. What every part of a condition asks is weaker than the condition. Each part of a condition of stored fields is of stored fields, and so is what every part asks. A condition is weaker than an "or" of a list exactly when it is weaker than each condition of the list. Conditions that differ in the value of one field alone are one condition with "one of", and an "or" of equalities on one field is "one of". "Not" of a test of a value is "has no value, or is not" | `Condition.holds_iff_parts`, `Condition.holds_any_parts_iff`, `Condition.SoundOn.parts`, `Condition.shared_weaker`, `Condition.Sound.shared`, `Condition.WellNamed.of_mem_parts`, `Condition.WellNamed.shared`, `Condition.weaker_any_iff`, `Condition.holds_any_and_equals_iff`, `Condition.holds_any_equals_iff`, `Condition.holds_not_equals_iff`, `Condition.holds_not_oneOf_iff` |
| **A sound condition changes no list.** Where the store keeps the contract, and the condition is of stored fields and is sound for the check among the entities that the application's query matches, the entities that the store gives, each checked, are those entities, each checked. That holds of the condition as it is sent, of any sound condition of stored fields that the store can test, of a condition that is sent in parts, and of what every part asks | `Store.filter_read`, `Store.filter_test`, `Store.filter_readParts`, `Store.filter_read_shared` |
| The same for the list of one policy, for a list in a context, and for a list with the guard list and the bounds | `Policy.visible_read`, `Directory.visibleIn_read`, `Directory.visibleBounded_read` |
| Where the store makes the test of the condition that it is sent as this specification does, and that condition is exact for the check, each among the entities that the application's query matches, what the store gives is the list | `Store.read_eq_filter_of_exact` |
| A store that makes "and", "or" and "not" as this specification does keeps the contract where none of its three tests of a field is stricter than the specification's for a field name, and it declares no "not". It keeps it whatever it declares where its three tests are the specification's for a field name | `Store.keeps_ofTests`, `Store.keeps_ofTests_of_exact`, `Store.keeps_exact`, `Tests.test_of_holds`, `Tests.test_eq_holds`, `Tests.exact_exact` |
| Where such a store declares "not" and keeps the contract, its test of equality and its test that a field has a value are exactly the specification's for a field name. Where it declares "one of" as well, it keeps the contract exactly when each of its three tests is | `Store.equals_exact_of_keeps`, `Store.present_exact_of_keeps`, `Store.oneOf_exact_of_keeps`, `Store.keeps_ofTests_iff_exact`, `Store.test_eq_holds_of_keeps` |
| Whatever a store's test reads of a stored item: where the store gives each item whose entity satisfies a condition that is sound for the check, the entities of the items that it gives, each checked, are the entities of all the items, each checked | `filter_map_filter_of_gives` |
| An entity satisfies the condition of a context exactly when it is within the context. So the condition is sound for a request in the context. In a configuration that is well named it is of stored fields, and where the store keeps the contract as well, a list that is read with it is the plain check's list | `Kinds.holds_withinCondition_iff`, `Directory.sound_withinCondition`, `Directory.sound_withinCondition_bounded`, `Kinds.wellNamed_withinCondition`, `Directory.visibleIn_read_withinCondition`, `Directory.visibleBounded_read_withinCondition` |
| Whether an entity satisfies a condition can be computed, and whether a condition is of stored fields. So can whether a condition is sound or exact among some entities, where the check can, and whether an entity carries each required attribute | the `Decidable` instances for `Condition.Holds`, `Condition.WellNamed`, `Condition.SoundOn`, `Condition.ExactOn` and `Keys.Carries` |
| An entity that satisfies a clause has each value that the clause fixes. Where the store keeps the contract, a read that serves a clause and has a filter of stored fields gives every entity that satisfies the clause and carries each required attribute | `Condition.holds_fixed`, `Keys.value_of_fixedValue`, `Keys.canKey_of_fixedValue`, `Keys.gives_of_serves` |
| A plan exists exactly when each clause has a declared index that can serve it, and a list is refused exactly when some clause has none, whatever the store holds. Each read of a plan serves a clause, each clause is served by a read, each read is keyed, and the filter of each read is one of the clauses | `Keys.plan_isSome_iff`, `Keys.plan_eq_none_iff`, `Keys.list_eq_none_iff`, `Keys.plan_serves`, `Keys.plan_served`, `Keys.keyed_of_plan`, `Keys.filter_mem_of_plan`, `Keys.filter_of_readOf`, `Keys.canServe_iff`, `Keys.readOf_isSome_iff`, `Keys.serves_of_readOf` |
| **A list that is not refused is the plain check's list.** Where the store keeps the contract, the filter of each read is of stored fields, every entity of the kind carries each required attribute, each clause is served by a read, and the clauses are sound together for the check, the entities that the reads give, each once and each checked, are the entities of the kind, each checked. So is the list of a sound condition of stored fields that is planned by its parts | `Keys.filter_readPlan`, `Keys.filter_readPlan_asked`, `Keys.list_eq_some`, `Keys.list_parts_eq_some` |
| The same for the list of one policy, for a list in a context, and for a list with the guard list and the bounds, each with the application's query | `Policy.visible_readPlan`, `Directory.visibleIn_readPlan`, `Directory.visibleBounded_readPlan` |
| The key of a field name reads that field of the entity itself, and a key that reads a field of the entity itself is the key of that field. It is read as a stored fact, and it reads no named record. Where a policy may name the key, the field's name is a field name. A key that reads a field of a named record is the key of a field of that record. It is read as a stored fact, and it reads no field of the entity itself. The key that says the record was passed reads that record too | `ownField_markField`, `markField_of_ownField`, `sourceOf_of_ownField`, `recordOf_of_ownField`, `isFieldName_of_ownField`, `ownField_of_recordOf`, `exists_markRecordField_of_recordOf`, `sourceOf_of_recordOf`, `recordOf_markRecord_of_recordOf` |
| When a key is known before the store is read, and when it reads a field of the entity itself. A known key has one value for every entity of the request, and is left out alike for each. A key that reads a field of the entity itself has the value that the entity has for the field, and is never left out. An unread key is a derived value, or a stored key for which the facts about the request have no value, and it has the value that the entity has for it. The entity that holds the records which are passed once, and nothing else, is an entity of the request. An entity that holds no field of a record is an entity of a request for which no record is passed once | `Known.factOf_known_iff`, `Known.factOf_field_iff`, `Known.of_factOf_unread`, `Known.gather_of_known`, `Known.leftOut_of_known`, `Known.gather_of_field`, `Known.leftOut_of_field`, `Known.gather_of_unread`, `Known.of_stand`, `Known.of_queryOf` |
| A pattern matches a query exactly when the value that the query has for each of its keys meets what the pair asks: there is a value, and the pair asks for that value or for any. An entity satisfies the test of a pair exactly when its value for the field meets what the pair asks | `matches_iff_meets`, `Condition.holds_ofPair_iff`, `Condition.fields_ofPair` |
| A granted pattern that matches for an entity of the request is left, and the entity passes its tests. A pattern that is left matches for an entity of the request that passes its tests, where what is gathered for the entity meets each unread pair. An excluded pattern that takes out an entity of the request bites, and the entity passes its tests. One that bites and is covered takes out each entity of the request that passes its tests. So an entity of the request for which a granted pattern matches satisfies the condition of the pattern, and the pattern matches for one that satisfies its sure condition. An entity of the request that an excluded pattern leaves in satisfies the condition of that pattern, and the pattern leaves in one that satisfies its sure condition | `Known.left_of_matches`, `Known.matches_of_left`, `Known.bites_of_matches`, `Known.matches_of_bites`, `Known.left_iff`, `Known.bites_iff`, `Known.covers_iff`, `Known.mem_tests_iff`, `Known.holds_tests_iff`, `Known.holds_granted_of_matches`, `Known.matches_of_holds_granted`, `Known.holds_excluded_of_not_matches`, `Known.not_matches_of_holds_excluded` |
| **The policy's condition is sound.** Each entity of the request that the policy allows satisfies it. For a well formed policy it is a condition of stored fields, and so is the sure condition | `Policy.holds_condition_of_allowsEntity`, `Policy.sound_condition`, `Policy.soundOn_condition`, `Policy.wellNamed_condition`, `Policy.wellNamed_sufficient`, `Policy.wellNamed_conditionWith`, `Known.wellNamed_tests`, `Known.wellNamed_granted`, `Known.wellNamed_excluded` |
| The policy allows each entity of the request that satisfies its sure condition. For a policy that is covered by what is known, the sure condition is the policy's condition, and the policy allows an entity of the request exactly when the entity satisfies it | `Policy.allowsEntity_of_holds_sufficient`, `Policy.sufficient_eq_condition`, `Policy.allowsEntity_iff_holds_condition`, `Policy.exactOn_condition` |
| Folding changes no answer: an entity satisfies the folded condition exactly when it satisfies the condition. A folded condition is `always`, or `never`, or has neither in it. It tests no field that the condition does not test, so it is of stored fields where the condition is | `Condition.holds_simplify_iff`, `Condition.settled_simplify`, `Condition.fields_simplify`, `Condition.WellNamed.simplify`, `Condition.holds_conj_iff`, `Condition.holds_disj_iff`, `Condition.holds_neg_iff`, `Condition.Settled.conj`, `Condition.Settled.disj`, `Condition.Settled.neg`, `Condition.fields_conj`, `Condition.fields_disj`, `Condition.fields_neg` |
| A condition, given the values that some fields have, changes no answer for an entity that has those values. It tests no field that the condition does not test, so it is of stored fields where the condition is. An entity satisfies one condition and a second, given what the first fixes and folded, exactly when it satisfies both as they are | `Condition.holds_given_iff`, `Condition.fields_given`, `Condition.WellNamed.given`, `Condition.holds_and_given_iff` |
| **The answers before a read.** Where the policy's condition folds to `never`, the policy allows no entity of the request and no operation whose entities are entities of the request, and a list of entities of the request is empty. Where the sure condition folds to `always`, the policy allows every entity of the request and every such operation, and the list is every entity that the application's query matches | `Policy.not_allowsEntity_of_never`, `Policy.not_allowsOperation_of_never`, `Policy.visible_eq_nil_of_never`, `Policy.allowsEntity_of_always`, `Policy.allowsOperation_of_always`, `Policy.visible_eq_self_of_always` |
| **The policy's condition changes no list.** Where the store keeps the contract, the policy is well formed, and each entity that the application's query matches is an entity of the request, the entities that the store gives for the policy's condition, as it is built or folded, each checked, are the entities that the query matches, each checked. Under the same conditions, a list that a store which reads by key answers for the parts of the folded condition is the plain check's list of the entities of the kind, where every entity of the kind carries each required attribute. For a policy that is covered, where the store can test the condition and makes that test as this specification does on entities of the request, what the store gives is already the list | `Policy.visible_read_condition`, `Policy.visible_read_simplify`, `Policy.read_condition_eq_visible`, `Policy.list_condition_eq_some` |
| An entity satisfies the condition of a request in a context exactly when it is within the context and satisfies the condition of the pinned policy of the user's reach. Each entity of the request that is allowed in the context satisfies it, and where the pinned policy is covered an entity of the request is allowed exactly when it does. It is of stored fields where the policy of each actor can be defined and the configuration is well named. For the two that compare it with the rule, the system values say which chosen kinds the context gives, the facts about the request state no ownership field, and no scope that an actor is held in gives a kind the id `*` | `Directory.holds_conditionIn_iff`, `Directory.holds_conditionIn_of_allowsEntityIn`, `Directory.allowsEntityIn_iff_holds_conditionIn`, `Directory.wellNamed_conditionIn` |
| Under those three conditions, an entity of the request that is within the context and satisfies the sure condition of the policy's part is allowed in the context. Where that sure condition is weaker than the condition of the request, an entity of the request is allowed in the context exactly when it satisfies the condition. Where the store can test the condition as well, and makes that test as this specification does on each entity that the application's query matches, and each of those is an entity of the request, what the store gives for the condition is already the list. With the guard list and the bounds, where the sure condition of the policy's part for the policies that are asked with the guard list is weaker than the condition of the request for those policies, an entity of the request is allowed exactly when it satisfies that condition and every bound that applies allows it. Whether or not the three conditions hold, the sure condition of the policy's part is weaker than the condition of the request where it is the same condition as the condition of the pinned policy, given what the context's condition fixes, with what is settled folded away, and so where the pinned policy is covered | `Directory.allowsEntityIn_of_holds_sufficientIn`, `Directory.allowsEntityIn_iff_holds_conditionIn_of_weaker`, `Directory.read_conditionIn_eq_visibleIn_of_weaker`, `Directory.allowsEntityBounded_iff_holds_conditionIn_of_weaker`, `Directory.sufficientIn_weaker_of_eq`, `Directory.sufficientIn_weaker_of_covered` |
| Under those three conditions, where the store keeps the contract, the policy of each actor can be defined, the configuration is well named, and each entity that the application's query matches is an entity of the request, the condition changes no list in a context. The condition for the policies that are asked with the guard list changes no list with the guard list and the bounds. A list that a store which reads by key answers for the parts of the condition is the list in the context, where every entity of the kind carries each required attribute | `Directory.visibleIn_read_conditionIn`, `Directory.visibleBounded_read_conditionIn`, `Directory.list_conditionIn_eq_some` |
| Under those three conditions, where the condition of a request in a context is `never`, no entity of the request is allowed in the context, no operation whose entities are entities of the request is, and a list of such entities is empty. Where the sure condition of the policy's part is `always`, an entity of the request is allowed exactly when it is within the context, an operation exactly when each of its entities is, and a list is the entities that the query matches and that are within the context | `Directory.not_allowsEntityIn_of_never`, `Directory.not_allowsOperationIn_of_never`, `Directory.visibleIn_eq_nil_of_never`, `Directory.allowsEntityIn_iff_within_of_always`, `Directory.allowsOperationIn_iff_within_of_always`, `Directory.visibleIn_eq_filter_within_of_always` |
| The same with the guard list and the bounds, for the condition of the policies that are asked with the guard list. Where it is `never`, no entity of the request is allowed, no operation whose entities are entities of the request is, and a list of such entities is empty. Where the sure condition of the policy's part is `always`, an entity of the request is allowed exactly when it is within the context and every bound that applies allows it | `Directory.not_allowsEntityBounded_of_never`, `Directory.not_allowsOperationBounded_of_never`, `Directory.visibleBounded_eq_nil_of_never`, `Directory.allowsEntityBounded_iff_within_of_always` |
| **The policy's condition is the smallest.** For a policy whose granted patterns each give each key once, and whose excluded patterns that bite are covered, a condition of stored fields that is sound for the entities of the request is weaker than the policy's condition. A policy that can be defined gives each key once. The same holds of the condition of a request in a context, where the policy of each actor can be defined, the configuration is well named, each excluded pattern of the pinned policy that bites is covered, and the three conditions above hold | `Policy.weaker_condition_of_sound`, `Policy.Definable.weaker_condition_of_sound`, `Directory.weaker_conditionIn_of_sound`, `Policy.exists_granted_of_holds_condition`, `Known.of_supply`, `Known.supply_of_ownField`, `Known.meets_supply`, `Known.holds_tests_congr`, `queryOf_of_mem` |
| Where the names are as the grammar says, each record that is passed once for the whole request is passed with the entity, and no two of those records have one name, the facts that the core writes are those of an entity of the request. A condition of stored fields reads the entity's own fields alone. So for a well formed policy an entity whose check answers yes satisfies the policy's condition, tested on its own fields. Where the policy's condition folds to `never` the check answers no, and where the sure condition folds to `always` it answers yes | `Known.of_checkedFacts`, `Condition.holds_checkedFacts`, `Policy.holds_condition_of_check`, `Policy.check_eq_false_of_never`, `Policy.check_eq_true_of_always` |
| Whether a policy is covered by what is known can be computed, and whether a condition has neither `always` nor `never` in it | the `Decidable` instances for `Policy.Covered` and `Condition.Plain` |
| The declared tests of a pattern are the conditions of the declarations that are for one of its pairs. A pattern is covered with the declarations exactly when each of its pairs is known, tests a field of the entity itself, or is the pair of a declaration that says "exactly when". A pattern that is covered is covered with any declarations. With no declaration, a pattern has no declared test, is covered with the declarations exactly when it is covered, and the condition of a granted pattern with the declarations is the condition of the pattern | `Declaration.mem_tests_iff`, `Declaration.tests_nil`, `Known.coversWith_iff`, `Known.coversWith_of_covers`, `Known.coversWith_nil`, `Known.grantedWith_nil` |
| Where each declaration holds of an entity of the request, the entity satisfies the condition of a granted pattern with the declarations if the pattern matches for it, and the pattern matches for it if it satisfies the sure condition of the pattern with the declarations. An entity that satisfies the condition of a granted pattern with the declarations satisfies the condition of the pattern. The condition with the declarations is of stored fields where a policy may name the keys of the pattern and the condition of each declaration is of stored fields | `Known.holds_grantedWith_of_matches`, `Known.matches_of_holds_grantedWith`, `Known.holds_granted_of_holds_grantedWith`, `Known.wellNamed_grantedWith` |
| **The policy's condition with the declarations is sound.** Where each declaration holds of an entity of the request, the entity satisfies the policy's condition with the declarations if the policy allows it, and the policy allows it if it satisfies the sure condition with the declarations. Each entity that satisfies the policy's condition with the declarations satisfies the policy's condition. With no declaration, the condition of a policy with the declarations is the condition of the policy, in both its forms | `Policy.holds_declaredCondition_of_allowsEntity`, `Policy.allowsEntity_of_holds_declaredSufficient`, `Policy.weaker_condition_declaredCondition`, `Policy.declaredWith_nil` |
| For a policy that is covered with the declarations, the sure condition with the declarations is the policy's condition with them, and the policy allows an entity of the request of which each declaration holds exactly when the entity satisfies it. A policy that is covered by what is known is covered with any declarations | `Policy.declaredSufficient_eq_declaredCondition`, `Policy.allowsEntity_iff_holds_declaredCondition`, `Policy.CoveredWith.of_covered` |
| The policy's condition with the declarations is of stored fields, in both its forms, where the policy is well formed and the condition of each declaration is of stored fields. **It changes no list.** Where the store keeps the contract as well, and each entity that the application's query matches is an entity of the request of which each declaration holds, the entities that the store gives for it, each checked, are the entities that the query matches, each checked. For a policy that is covered with the declarations, where the store can test the condition and makes that test as this specification does on each entity that the query matches, and each of those is an entity of the request of which each declaration holds, what the store gives is already the list | `Policy.wellNamed_declaredWith`, `Policy.wellNamed_declaredCondition`, `Policy.visible_read_declaredCondition`, `Policy.read_declaredCondition_eq_visible` |
| **No condition adds an entity to a list.** Whatever condition a store is read with, and however the store reads it, the entities that it gives, each checked, are among the entities that the application's query matches, each checked, in their order. The same holds of the list of one policy | `Store.filter_read_sublist`, `Policy.visible_read_sublist` |
| An entity satisfies the condition of a request in a context with the declarations exactly when it is within the context and satisfies the condition with the declarations of the pinned policy of the user's reach. With no declaration it is the condition of the request in the context. It is of stored fields where the policy of each actor can be defined, the configuration is well named, and the condition of each declaration is of stored fields. Each entity of the request that is allowed in the context satisfies it, where each declaration holds of the entity, and where the pinned policy is covered with the declarations such an entity is allowed exactly when it does. For the two that compare it with the rule, the system values say which chosen kinds the context gives, the facts about the request state no ownership field, and no scope that an actor is held in gives a kind the id `*` | `Directory.holds_declaredConditionIn_iff`, `Directory.declaredConditionIn_nil`, `Directory.wellNamed_declaredConditionIn`, `Directory.holds_declaredConditionIn_of_allowsEntityIn`, `Directory.allowsEntityIn_iff_holds_declaredConditionIn` |
| Under those three conditions, where the store keeps the contract, the policy of each actor can be defined, the configuration is well named, the condition of each declaration is of stored fields, and each entity that the application's query matches is an entity of the request of which each declaration holds, the condition with the declarations changes no list in a context. The condition for the policies that are asked with the guard list changes no list with the guard list and the bounds | `Directory.visibleIn_read_declaredConditionIn`, `Directory.visibleBounded_read_declaredConditionIn` |
| An entity that satisfies a clause has, for the fields of a helper, the values that the clause fixes for them, so the value that is worked out for it is the value of the helper that the clause asks for, where the clause asks for one. Where the entity carries the helper as well, it has that value for the helper field | `Helper.mem_fixed_of_fixedFor`, `Helper.valuesOf_of_asked`, `Helper.valueOf_of_tokenFor`, `Helper.holds_equals_of_holds` |
| **The pair of a helper changes nothing.** An entity that satisfies a clause with the pair of a helper, or with the pair of each helper of a list, satisfies the clause. An entity that carries each of the helpers satisfies the clause with the pairs exactly when it satisfies the clause. A clause of stored fields with the pairs is of stored fields, where the name of each helper is a field name | `Helper.holds_of_holds_add`, `Helper.holds_add_iff`, `Helper.holds_of_holds_addAll`, `Helper.holds_addAll_iff`, `Helper.wellNamed_add`, `Helper.wellNamed_addAll` |
| A clause with the pair of a helper fixes the helper field, where the clause asks for a value of the helper. Where a key can hold that value, an index whose partition key is the helper field, with no sort key, can serve the clause with the pair | `Helper.mem_fixed_add`, `Helper.canServe_add` |
| **A list by key, with the pairs of the helpers.** Where the store keeps the contract, the name of each helper is a field name, each clause is of stored fields, every entity of the kind carries each required attribute and each helper, and the clauses are sound together for the check, a list that the store answers for the clauses, each with the pair of each helper, is the entities of the kind, each checked. So is such a list for the parts of the condition of a request in a context with the declarations, where the store keeps the contract, the policy of each actor can be defined, the configuration is well named, the condition of each declaration is of stored fields, the name of each helper is a field name, every entity of the kind carries each required attribute and each helper, each entity of the kind is an entity of the request of which each declaration holds, the system values say which chosen kinds the context gives, the facts about the request state no ownership field, and no scope that an actor is held in gives a kind the id `*` | `Helper.list_addAll_eq_some`, `Directory.list_declaredConditionIn_eq_some` |
| Whether a declaration holds of an entity can be computed, whether a policy is covered with the declarations, and whether an entity carries a helper | the `Decidable` instances for `Declaration.Holds`, `Policy.CoveredWith` and `Helper.Carries` |
| **The list that a limit means** is a start of the whole list, is among the entities in their order, and each of its entities passes the check. It has as many entities as the limit, or as the count where that is less, and is the whole list where the count is no more than the limit. Whatever relation states the order asked for, where the entities are in it, so is the list that a limit means | `Listing.limited_prefix`, `Listing.limited_sublist`, `Listing.mem_limited`, `Listing.length_limited`, `Listing.limited_of_count_le`, `Listing.pairwise_limited` |
| The first match is the one entity of the list that a limit of one means, where there is one, and there is none exactly when the count is zero | `Listing.first_eq_head?_limited`, `Listing.first_eq_none_iff` |
| **Where what the store gives is already the list, the store takes the limit, the count and the first match.** Its first entities, as many as the limit, are the list that the limit means, the number of entities that it gives is the count, and the first that it gives is the first match. A store that makes the test of the condition that it is sent as this specification does, each among the entities that the application's query matches, gives the list exactly when that condition is exact for the check among those entities | `Store.take_read_eq_limited`, `Store.length_read_eq_count`, `Store.head?_read_eq_first`, `Store.read_eq_filter_iff_exactOn` |
| **A sound condition changes no limit, count or first match that is taken after the final check.** Where the store keeps the contract, and the condition is of stored fields and is sound for the check among the entities that the application's query matches, the list that a limit means, the count and the first match among what the store gives are those among the entities that the query matches | `Store.limited_read`, `Store.count_read`, `Store.first_read` |
| Under the same conditions, the store gives at least as many entities as the count. It gives more exactly when it gives an entity that the check refuses, and as many exactly when what it gives is the list. Its first entities, as many as the limit, each checked, are a start of the list that the limit means | `Store.count_le_length_read`, `Store.count_lt_length_read_iff`, `Store.length_read_eq_count_iff`, `Store.filter_take_read_prefix` |
| **Reading on until enough are found.** Where at least as many entities as the limit pass the check, among those before a place, the first of them, as many as the limit, are the list that the limit means. They are that list where the place is the end as well. Where at least one passes among those before a place, the first that does is the first match. The entities that pass before a place are no more in number than the count, and are as many where the place is the end | `Listing.limited_of_enough`, `Listing.limited_of_end`, `Listing.first_eq_head?_page`, `Listing.length_page_le_count`, `Listing.length_page_eq_count_of_end` |
| **A page is the next part of the list.** A page, and the rest of the list from the place where it stops, are the rest of the list from the place where it starts, where it does not stop before it starts. A page is a start of the rest of the list from the place where it starts. Two pages that follow one another, neither of which stops before it starts, are one page. A page that stops at the end is the rest of the list, and a page that stops where it starts, or before it, has no entity. Where a page has at least as many entities as a limit, its first entities, as many as the limit, are the first entities of the rest of the list from the place where the page starts, and a page that has exactly as many is those entities. Where a page does not stop before it starts, its first entities, as many as a limit, are the page from the same place to some place that is no earlier than that one, and no later than the place where the page stops. The rest of the list from the first place is the list, and a page from the first place is the entities that pass the check among those before the place where it stops | `Listing.page_append_rest`, `Listing.page_prefix_rest`, `Listing.page_append`, `Listing.page_of_end`, `Listing.page_eq_nil_of_le`, `Listing.take_page_of_enough`, `Listing.page_of_filled`, `Listing.take_page_eq_page`, `Listing.rest_zero`, `Listing.page_zero` |
| **Pages that are read in turn to the end are the list.** Where each place is no earlier than those before it, the pages, joined, are the page from the first place to the last. They are the list where they start at the first place and the last place is the end as well, wherever each of them stops. There are as many pages as places where a page stops. Where each place is past those before it, and no page stops past the number of the entities, there are no more pages than entities | `Listing.flatten_pages`, `Listing.flatten_pages_of_end`, `Listing.length_pages`, `Listing.length_pages_le` |
| What the store gives of the entities between two places, each checked, is the page, where the store keeps the contract, and the condition is of stored fields and is sound for the check among the entities that the application's query matches | `Store.filter_read_page` |
| **A remove of every match removes what passes, and leaves the others.** An entity is removed exactly when it is stored, the query matches it and it passes the check of a remove. It is left exactly when it is stored, and the query does not match it or the check refuses it. What is removed and what is left are, together, the stored entities. The same entities are removed from two lists of stored entities that are the same once the matches that the check refuses are taken out of each, and so from a list without those matches. Where the store keeps the contract, and the condition is of stored fields and is sound for the check of a remove among the stored entities that the query matches, the entities that the store gives of those, each checked as a remove, are what is removed | `Listing.mem_removed_iff`, `Listing.mem_kept_iff`, `Listing.removed_append_kept_perm`, `Listing.removed_congr_refused`, `Listing.removed_without_refused`, `Store.filter_read_eq_removed` |
| **A request reads the policies of the actors that the acting user reaches, alone.** Two sets of policies that give each actor of the user's reach the same policy answer alike: in a context, for an entity and for a message that names no entity, and with the guard list and the bounds, the limits being the same, for an entity, an operation, a list, a message that names no entity and a save. With the guard list they ask the same policy of each actor of that reach | `Directory.allowsEntityIn_congr_owned`, `Directory.allowsMessageIn_congr_owned`, `Directory.allowsEntityBounded_congr_owned`, `Directory.allowsOperationBounded_congr_owned`, `Directory.visibleBounded_congr_owned`, `Directory.allowsMessageBounded_congr_owned`, `Directory.allowsSave_congr_owned`, `Directory.guarded_congr_owned` |
| A kept copy that holds the pairs which `Directory.keptCopy` gives of the memberships, and no others, covers the user's reach, whatever the records are | `Directory.covers_of_keptCopy` |
| **What is kept answers as a fresh read does**, with the guard list and the bounds, where it is a fresh read for the acting user and the limits are the same: for an entity, an operation, a list, a message that names no entity and a save. It is a fresh read for a user where the kept directory gives each actor the scope that the fresh one gives, its memberships cover the user's reach, and the kept policies give each actor of that reach the policy that the fresh ones give (`Directory.FreshFor`) | `Directory.allowsEntityBounded_of_kept`, `Directory.allowsOperationBounded_of_kept`, `Directory.visibleBounded_of_kept`, `Directory.allowsMessageBounded_of_kept`, `Directory.allowsSave_of_kept` |
| Of the bounds that the records name, a request reads those of its places, of the acting user and of the member of staff who acts as that user, alone. Two sets of limits answer alike where they have the same guard list and give each of those the same bound: for an entity, of the places whose bounds apply to it, and for a message that names no entity, of the places that the completed context gives. The bounds that apply are the same for two sets of limits that give the same bound to each of the places, to the acting user and to that member of staff | `Directory.allowsEntityBounded_congr_bound`, `Directory.allowsMessageBounded_congr_bound`, `Directory.boundsFor_congr_bound` |
| The list of the actors in force for an entity is the same for two requests of a user whose completed contexts give the same pairs of chosen kinds, and whose entities agree on the ownership fields. For a message that names no entity it is the same where the two contexts, as they are completed for the user, give the same pairs | `Directory.inForce_congr_completed`, `Directory.inForceMessage_congr_completed` |
| **A copy of a version is what the policy currently is, wherever the head names that version**, where every version is fixed from the state that the copy was taken in to the later one: each version of the earlier state is in the later under the same number, and is the same there. Every version is fixed from a state to itself, and from a first state to a third where it is from the first to a second and from the second to the third | `Kept.Versions.Fixed.current_eq`, `Kept.Versions.Fixed.refl`, `Kept.Versions.Fixed.trans` |
| **A copy that is kept under a number which was read no later than its data holds every change that a stamp counts**, where that number counts no less than the stamp's, the data is written first and what is stored never goes back. What holds every change that the number counts at a moment holds every change that it counted at any earlier moment, where the number never falls | `Kept.History.holds_of_numbered`, `Kept.History.Holds.earlier` |
| A number that stands no lower at one moment than at another counts no less there, where it rises with what it counts and never falls in what it counts. It rises so where, from a moment to a later one at which it counts further, it is higher at the later (`Kept.History.Rises`) | `Kept.History.Rises.counted_le` |
| A copy that holds every change which a stamp counts, and that is used no earlier than it was read, is what a fresh read gives at its use, where what is stored never goes back and nothing changes beyond what the stamp counts, up to the use: the state is the same after every number of changes from what the stamp counts to what is stored at the use (`Kept.History.Unchanged`). Where the use is no earlier than the stamp either, and nothing changes beyond what the stamp counts, up to the moment when the stamp is read, the copy is what a fresh read gives at some moment from the stamp to the use | `Kept.History.stored_eq_of_holds`, `Kept.History.exists_stored_eq_of_holds` |
| What is stored of a part at a moment is the part of what is stored then, where the part has the changes and the number of the whole | `Kept.History.stored_map` |
| **Copies that hold what their stamps count are a fresh read for a user when they are used**, where what is stored never goes back, each copy was read no later than the use, and three things do not change beyond what their stamps count, up to the use: the stored copy of the reach, the scope that the records give each actor, and the policy that they give each actor of the user's reach. The copies are of the stored copy of the user's reach, and of what the records give each actor. At the use the stored copy of the reach holds the pairs that `Directory.keptCopy` gives of the memberships, and no others. The fresh read is the scopes and the policies that the records give at the use, with those memberships. The part on the reach alone: such a copy covers the user's reach in a directory that has those memberships | `Kept.freshFor_of_stamped`, `Kept.covers_of_stamped` |
| A copy that was read no longer before its use than a greatest age holds at least the changes that what was stored held at the moment which is earlier than the use by the age, where what is stored never goes back | `Kept.History.written_le_of_age` |
| Two requests that an answer of a policy is kept under alike get the same answer from the policy: for an entity, with the same value at each key that the policy names, in the query that is gathered from the request, and alike in whether each record that an exclusion names was passed; for a message that names no entity, with the same value at each key that the policy names | `Policy.allowsEntity_congr_entityKey`, `Policy.allowsMessage_congr_messageKey` |
| Whether what was read at one moment holds every change that the number counts at another can be computed | the `Decidable` instance for `Kept.History.Holds` |
| Where the configuration names kinds, a policy is defined exactly when it can be defined and names no system value of a kind. Otherwise an error is given that is true, and some error is true exactly when the policy is not defined | `Policy.defineIn_eq_ok_iff`, `Policy.holds_of_defineIn`, `Policy.exists_holds_iff_not_defined` |
| What an actor owns names no system value of a kind and can be defined, whatever is stored. An actor with no stored policy owns the policy that grants nothing. Whether a stored policy names such a value does not depend on the user | `Policy.namesNoKind_ownedByIn`, `Policy.definable_ownedByIn`, `Policy.ownedByIn_of_namesNoKind`, `Policy.ownedByIn_of_none`, `Policy.namesNoKind_nothing`, `StoredPolicy.namesNoKind_policy_congr` |
| A policy that names no system value of a kind answers alike wherever the request is: for an entity, for a message, and for a request in a context. The policies that are built from stored policies do, whatever is stored | `Policy.allowsEntity_congr_placed`, `Policy.allowsMessage_congr_placed`, `Directory.allowsEntityIn_congr_placed`, `Directory.allowsMessageIn_congr_placed`, `Directory.allowsEntityIn_ownedByIn_congr_placed`, `Directory.allowsMessageIn_ownedByIn_congr_placed`, `gather_congr_acting` |
| Naming more in a context never allows an entity that was refused, whatever the core writes for either context, where no policy names a system value of a kind, and the context that names more is consistent and gives a chosen kind no more | `Directory.AllowsEntityIn.of_more_placed` |
| A pinned policy allows a request exactly when the request lies in the scope and the policy allows it. The system values say where the request is, and for an entity it is enough that they say which chosen kinds the context gives. The completed context gives each kind one id at most, and the scope gives no kind the id `*`. For an entity the facts about the request state no ownership field, and for a message the scope names only kinds of the configuration. No entity of a kind lies in a scope that has no pins for the kind | `Policy.allowsEntity_pinnedEntity`, `Policy.allowsMessage_pinnedMessage`, `Kinds.matches_pinsEntity`, `Kinds.matches_pinEntity`, `Policy.matches_pinsMessage`, `Kinds.not_liesIn_of_pinsEntity_eq_none`, `Kinds.mem_pinsEntity` |
| A pinned policy can be defined where the policy can, in a configuration that is well named, whatever key the policy names that is also pinned. For a message the scope names only kinds of the configuration | `Policy.Definable.pinnedEntity`, `Policy.Definable.pinnedMessage`, `Policy.Definable.both_grant`, `Policy.KeyedOnce.both_grant`, `Kinds.isPolicyKey_of_pinEntity`, `Kinds.WellNamed.isNameChars`, `Kinds.WellNamed.isFieldName` |
| The rule for a request in a context is what the check of one policy answers for the pinned policy of the reach: for an entity, an operation and a list beside "within", and for a message beside the condition on its own ids. The system values say where the request is, and no scope of the reach gives a kind the id `*`. For an entity the facts about the request state no ownership field, and for a message each scope of the reach names only kinds of the configuration | `Directory.allowsEntityIn_iff_pinnedEntity`, `Directory.allowsOperationIn_iff_pinnedEntity`, `Directory.visibleIn_eq_pinnedEntity`, `Directory.allowsMessageIn_iff_pinnedMessage` |
| With its guard, the pinned policy answers as the rule does whatever the scopes of the reach hold. It is used where no scope of the reach gives a kind the id `*`, and for a message where each also names only kinds of the configuration, and the rule itself answers otherwise. The system values say where the request is, and for an entity the facts about the request state no ownership field | `Directory.allowsEntityPinned_iff`, `Directory.allowsMessagePinned_iff`, `Directory.noStarId_iff`, `Directory.namesKinds_iff` |
| In a directory with no actor whose id is the text `*`, no scope of a reach gives a kind that id, so the pinned policy needs no guard for an entity. Among the scopes that records give it needs none for a message either. The pinned policy of the reach of a user of that id is the policy that grants nothing | `Directory.StarFree.noStarId`, `Directory.noStarId_ofRecords`, `Directory.StarFree.allowsEntityPinned_iff`, `Directory.allowsMessagePinned_ofRecords_iff`, `Directory.StarFree.pinnedEntity_eq_nothing_of_user_star`, `Directory.StarFree.pinnedMessage_eq_nothing_of_user_star` |
| The pinned policy of a reach can be defined where the policy of each actor can, in a configuration that is well named, and for a message where each scope of the reach names only kinds of the configuration. It can be defined for the policies that are built from stored policies, whatever is stored | `Directory.definable_pinnedEntity`, `Directory.definable_pinnedMessage`, `Directory.definable_pinnedEntity_ownedByIn`, `Directory.definable_pinnedMessage_ownedByIn` |
| What the core writes states no ownership field, in a configuration that is well named. Each scope of a reach, among the scopes that records give, names only kinds of the configuration | `Kinds.statesNoField_requestFacts`, `Kinds.statesNoField_iff`, `Directory.namesKinds_ofRecords`, `Directory.names_of_heldIn_ofRecords`, `Directory.names_of_handsOn_ofRecords`, `Directory.names_of_scope_ofRecords`, `Kinds.mem_names_of_kind`, `Kinds.mem_names_of_sort`, `Kinds.mem_of_kind` |
| The guard list and the bounds only take away: what is allowed with them is allowed by the rule in the context | `Directory.AllowsEntityBounded.allowsEntityIn`, `Directory.AllowsOperationBounded.allowsOperationIn`, `Directory.AllowsMessageBounded.allowsMessageIn`, `Directory.mem_visibleIn_of_mem_visibleBounded`, `Directory.AllowsEntityIn.of_guarded`, `Directory.AllowsMessageIn.of_guarded` |
| Only a policy that is held everywhere grants a message on the guard list, whatever a policy that is held in a scope says. The list changes nothing for a message that is not on it | `Directory.allowsMessageIn_guarded_of_permits`, `Directory.allowsEntityIn_guarded_of_permits`, `Directory.allowsMessageIn_guarded_congr`, `Directory.AllowsMessageBounded.heldIn_nil_of_permits`, `Directory.AllowsEntityBounded.heldIn_nil_of_permits`, `Directory.guarded_of_not_permits`, `Directory.guarded_nil`, `Directory.allowsEntityIn_guarded_iff`, `Directory.allowsMessageIn_guarded_iff`, `Directory.allowsEntity_guarded_iff`, `Directory.allowsMessage_guarded_iff` |
| The rule with the guard list and the bounds, in full, for an entity and for a message | `Directory.allowsEntityBounded_iff`, `Directory.allowsMessageBounded_iff`, `Directory.forall_boundsFor_iff`, `Directory.forall_placeBound_iff`, `Directory.forall_staffBounds_iff`, `Directory.allowsEntity_credentialBound`, `Directory.allowsMessage_credentialBound`, `Kinds.mem_places`, `Kinds.mem_placesOf`, `Directory.mem_visibleBounded`, `Directory.allowsOperationBounded_iff_of_not_barred` |
| Each bound binds: for an entity, that of each place that the entity names and of each place that the records of those places give; for a message, that of each place whose scope the message lies in; and for both, that of the acting user, that of the member of staff, and a part of the credential's bound | `Directory.AllowsEntityBounded.placeAllows`, `Directory.AllowsEntityBounded.aboveAllows`, `Directory.AllowsEntityBounded.userAllows`, `Directory.AllowsEntityBounded.staffAllows`, `Directory.AllowsEntityBounded.credentialAllows`, `Directory.AllowsMessageBounded.placeAllows`, `Directory.AllowsMessageBounded.userAllows`, `Directory.AllowsMessageBounded.staffAllows`, `Directory.AllowsMessageBounded.credentialAllows` |
| A place with no record refuses, and so does a bound that cannot be built: as the bound of a user for every request, and as the bound of a place for every request on an entity to which the bound of the place applies. For a message that is not on the guard list, where no record names a bound, no member of staff acts and the credential carries no bound, the answer is the rule's exactly where each place whose bound would apply has a record | `Directory.not_allowsEntityBounded_of_no_record`, `Directory.not_allowsMessageBounded_of_no_record`, `Directory.not_allowsEntityBounded_of_place_nothing`, `Directory.not_allowsEntityBounded_of_user_nothing`, `Policy.boundByIn_of_error`, `Policy.boundByIn_of_not_namesNoKind`, `Policy.boundByIn_of_none`, `Policy.definable_boundByIn`, `Directory.allowsEntityBounded_iff_of_no_bound` |
| In a directory with no actor whose id is the text `*`, a user of that id is allowed nothing with the guard list and the bounds, a member of staff of that id acts as no user, an entity that names a place of that id is refused whoever acts, and no completed context gives a place of that id | `Directory.StarFree.not_allowsEntityBounded_of_user_star`, `Directory.StarFree.not_allowsOperationBounded_of_user_star`, `Directory.StarFree.visibleBounded_eq_nil_of_user_star`, `Directory.StarFree.not_allowsMessageBounded_of_user_star`, `Directory.StarFree.not_allowsEntityBounded_of_staff_star`, `Directory.StarFree.not_allowsMessageBounded_of_staff_star`, `Directory.StarFree.not_allowsEntityBounded_of_place_star`, `Directory.StarFree.ne_star_of_mem_placesOf` |
| A credential whose every part is scoped to one place reads nothing outside that place, and a bound with no part refuses. No request made with a bounded credential writes a kind of entity on the configuration's list | `Directory.AllowsEntityBounded.carries_of_credential`, `Directory.not_allowsEntityBounded_of_no_part`, `Directory.not_allowsOperationBounded_of_barred` |
| In a context that is not consistent, no bound of a place applies to a message | `Directory.placesOf_completedFor_of_not_consistent`, `Directory.allowsMessageBounded_iff_of_not_consistent` |
| The system's own request is checked against the system's policy and against no bound: an operation as it is given, and a message that names no entity. A request with no identification that arrived from outside is refused | `Directory.allowsOperationFrom_system`, `Directory.allowsMessageFrom_system`, `Directory.not_allowsOperationFrom_outside`, `Directory.not_allowsMessageFrom_outside` |
| With bounds, a request is still the check of one policy, which can be defined. The pinned policy of the reach still answers, and the bound of a credential can be pinned and merged once | `Policy.allows_bounded_iff`, `Policy.allowsEntity_bounded_iff`, `Policy.allowsMessage_bounded_iff`, `Policy.Definable.bounded`, `Directory.allowsEntityBounded_iff_bounded`, `Directory.allowsMessageBounded_iff_bounded`, `Directory.definable_bounded_policyInForce`, `Directory.definable_bounded_policyInForceMessage`, `Directory.definable_boundsFor`, `Directory.definable_guarded`, `Directory.definable_credentialBound`, `Directory.allowsEntityBounded_iff_pinnedEntity`, `Directory.allowsMessageBounded_iff_pinnedMessage`, `Directory.allowsEntity_credentialPinnedEntity`, `Directory.allowsMessage_credentialPinnedMessage` |
| With the guard list and the bounds, a new membership never takes access away, and a kept copy that covers the reach gives the same answers | `Directory.AllowsEntityBounded.mono`, `Directory.AllowsOperationBounded.mono`, `Directory.mem_visibleBounded_mono`, `Directory.AllowsMessageBounded.mono`, `Directory.allowsEntityBounded_withMemberships`, `Directory.allowsOperationBounded_withMemberships`, `Directory.visibleBounded_withMemberships`, `Directory.allowsMessageBounded_withMemberships`, `Directory.guarded_withMemberships`, `Directory.entityBounds_withMemberships`, `Directory.messageBounds_withMemberships` |
| Naming more in a context never allows, with the guard list and the bounds, an entity or an operation that was refused, where the context that names more is consistent and gives a chosen kind no more | `Directory.AllowsEntityBounded.of_more`, `Directory.AllowsOperationBounded.of_more` |
| The places whose bounds apply to an entity are those that it names and those that the records of such places give. Where the entity names every place that those records give, they are the places that it names, and an entity that lies in the scope of each place that it names is such an entity | `Directory.mem_entityPlaces`, `Directory.mem_entityPlaces_of_mem_places`, `Directory.mem_entityPlaces_of_above`, `Directory.mem_placesAbove`, `Directory.entityPlaces_eq_places`, `Directory.entityPlaces_eq_places_of_liesIn`, `Directory.mem_places_of_liesIn`, `addNew_eq_self` |
| Among the scopes that records give, a request names every place whose scope it lies in | `Directory.mem_places_of_liesIn_ofRecords`, `Directory.mem_placesOf_of_messageLiesIn_ofRecords`, `Kinds.own_mem_scope`, `Kinds.mem_names_of_fieldOf_isSome` |
| An entity is saved only where it carries every kind of where it lies: a field that differs from what a record gives, an owner with no record, or a kind with no field refuses. A complete entity is filled with nothing, and the records leave no choice: a complete entity that keeps the values of another agrees with the completion of the other wherever that has a value | `Directory.AllowsSave.complete`, `Directory.complete_iff`, `Directory.not_complete_of_differs`, `Directory.not_complete_of_no_record`, `Directory.not_complete_of_no_field`, `Directory.completion_of_complete`, `Directory.Complete.agrees`, `Kinds.fill_source` |
| A save keeps each value that the client gives. A new entity that is filled lies within a consistent context exactly where each ownership field that the client gave agrees with the context, where the carried kinds have a field each. A create is refused where one differs | `Directory.toStore_of_isSome`, `Directory.completion_of_isSome`, `Directory.within_fill_iff`, `Directory.within_completion`, `Directory.not_allowsSave_create_of_differs` |
| A save only takes away: one that is allowed is allowed by the policy that applies, on the entity as it will be stored. No request made with a bounded credential saves a kind of entity on the configuration's list | `Directory.AllowsSave.applies`, `Directory.not_allowsSave_of_barred` |
| No record of no actor is saved: a save is refused where what would be stored is the record of an actor and holds the text `*` as its `id`, or in the ownership field of a kind other than the actor's own. That is exactly the record of an actor that is no actor, so a record that is saved is the record of an actor. An entity that is not the record of an actor is never refused so. In a directory with no actor of that id, an entity that names such an actor by an ownership field is not complete, a user of that id saves nothing, and no membership is saved in an actor of that id | `Directory.AllowsSave.not_starRecord`, `Directory.not_allowsSave_of_id_star`, `Directory.not_allowsSave_of_field_star`, `Kinds.starRecord_iff_noActor`, `Directory.AllowsSave.not_noActor`, `Kinds.not_starRecord_of_not_record`, `Kinds.mem_otherFields`, `Directory.StarFree.not_complete_of_owner_star`, `Directory.StarFree.not_allowsSave_of_user_star`, `Directory.StarFree.not_allowsMembershipSave_of_joined_star` |
| A complete entity lies in the scope of each of its owners, and the places whose bounds apply to it are those that it names, placed by its other ownership fields alone. The bounds of places then ask of it what they would ask if a bound applied only where the entity lies in the scope of its place. The bound of each place that an ownership field names binds an entity that is placed as itself, where the kind that it is the record of is carried by no ownership field, and a complete one lies in the scope of each of its owners so placed | `Directory.Complete.liesIn_owner`, `Directory.Complete.entityPlaces_eq_places`, `Directory.Complete.forall_entityPlaces_iff`, `Directory.Complete.liesIn_owner_placed`, `Directory.AllowsEntityBounded.placeAllows_placed`, `Kinds.carriedId_above_of_ne`, `Kinds.ne_recordOf_of_carriedId_above` |
| A create, a remove, an update that changes a field which names a policy or a bound, and an update that changes an ownership field, is allowed only by the policy of an actor that is held in a scope which does not give the record's own kind: a kind that the kind of entity carries by no ownership field, and that is not chosen. Such an actor is not the user, where the user's own scope gives the kind | `Kinds.not_liesIn_above_of_not_mem`, `Directory.AllowsEntityBounded.heldIn_above`, `Directory.AllowsSave.heldIn_above_of_create`, `Directory.AllowsSave.heldIn_above_of_renames`, `Directory.AllowsSave.heldIn_above_of_moves`, `Directory.AllowsOperationPlaced.heldIn_above_of_remove`, `Directory.ne_user_of_heldIn_of_not_gives` |
| Each pair of that scope is of a kind that the record carries by another ownership field, with the id that the record has in that field, or is of a chosen kind and given by the completed context. For a move that holds of two scopes: one of the stored record, and one of the record as it will be stored. In a configuration with no chosen kind, each pair is of a kind that the record carries | `Kinds.CarriedOrChosen`, `Kinds.LiesIn.carriedOrChosen`, `Kinds.CarriedOrChosen.carries`, `Directory.AllowsEntityBounded.heldIn_carriedOrChosen`, `Directory.AllowsSave.heldIn_carriedOrChosen_of_create`, `Directory.AllowsSave.heldIn_carriedOrChosen_of_renames`, `Directory.AllowsSave.heldIn_carriedOrChosen_of_moves`, `Directory.AllowsOperationPlaced.heldIn_carriedOrChosen_of_remove` |
| An update that is allowed stores an entity with the `id` of the stored one, and an update that gives the entity another `id` is refused. An update that is allowed either keeps each field which names a policy or a bound, and each ownership field, or is allowed from above as the last row has it. Records that agree on each ownership field give an actor the same scope | `Directory.AllowsSave.sameEntity`, `Directory.not_allowsSave_update_of_id_differs`, `Directory.AllowsSave.kept_or_above`, `Directory.sameEntity_withMemberships`, `Kinds.scope_congr`, `Kinds.mem_ownershipFields`, `EntityKind.placedFor_update_of_renames`, `EntityKind.placedFor_update_of_moves`, `EntityKind.placedFor_update_of_kept` |
| In a configuration with no chosen kind, only a policy that is held everywhere creates a record with no other ownership field, names its policy or its bound, gives it an ownership field, or removes it | `Directory.AllowsSave.heldIn_nil_of_create`, `Directory.AllowsSave.heldIn_nil_of_renames`, `Directory.AllowsSave.heldIn_nil_of_moves`, `Directory.AllowsOperationPlaced.heldIn_nil_of_remove`, `Kinds.carriedId_above_of_carries_nil` |
| An actor whose policy is in force for a stored policy is in force for each record that names it from above, placed by its other ownership fields alone, where the stored policy, as an entity, carries no pair but those that are given for its id | `Directory.InForce.of_namesAbove`, `Kinds.namedFromAbove_iff` |
| As it is read, a record holds a stored policy by a naming field exactly where the field names an id under which that policy is stored, and the record carries, by its other ownership fields, every pair that the policy carries. A field with a value holds a policy exactly where the test of the save passes. A record holds none by a field that has no value, that names a policy which is not stored, or that names one which carries a pair that those fields do not give. Of the store, a read uses what is stored under the id that the field names | `Kinds.namedPolicy_eq_some_iff`, `Kinds.namesAbove_iff`, `Kinds.namedPolicy_of_not_namesAbove`, `Kinds.namedPolicy_of_no_value`, `Kinds.namedPolicy_of_not_stored`, `Kinds.namedPolicy_of_not_given`, `Kinds.namedPolicy_congr`, `Kinds.NamedFromAbove.namedPolicy_isSome` |
| The stored policy of an actor, as its record is read, is what the record holds by the field, and an actor with no record holds none. An actor whose record names a policy that does not lie above the record owns the policy that grants nothing, for every user. A bound that is so named is the policy that grants nothing: one that carries a pair which the record's other ownership fields do not give, and one under which nothing is stored. As the bound of a place or of a user, it refuses every request on an entity to which the bound applies, and every message that names no entity to which it applies. Where the test passes, the bound is the stored bound as it is built, and for an actor with a record only there. An actor with no record, or with no value in the field, has no bound. The bound of an actor, as its record is read, can be defined | `Kinds.storedBy_of_record`, `Kinds.storedBy_of_no_record`, `Kinds.ownedByIn_storedBy_of_not_namesAbove`, `Kinds.boundBy_of_no_record`, `Kinds.boundBy_of_no_value`, `Kinds.boundBy_of_not_namesAbove`, `Kinds.boundBy_of_not_given`, `Kinds.boundBy_of_not_stored`, `Kinds.not_namesAbove_of_not_given`, `Kinds.not_namesAbove_of_not_stored`, `Kinds.boundBy_of_namesAbove`, `Kinds.boundBy_eq_boundByIn_iff`, `Kinds.definable_boundBy`, `Directory.not_allowsEntityBounded_of_place_not_namesAbove`, `Directory.not_allowsEntityBounded_of_user_not_namesAbove`, `Directory.not_allowsMessageBounded_of_place_not_namesAbove`, `Directory.not_allowsMessageBounded_of_user_not_namesAbove` |
| A record as an allowed save stores it holds a stored policy by each naming field that has a value. An actor whose policy is in force for a stored policy is in force for each record that holds it, as the record is read, placed by its other ownership fields alone, where the stored policy, as an entity, carries no pair but those that the store gives for its id | `Directory.AllowsSave.namedPolicy_isSome`, `Directory.InForce.of_namedPolicy` |
| An entity that carries the ownership fields of an actor lies in a scope exactly where each pair of the scope is of a carried kind and is of the actor's scope, or is of a chosen kind that the completed context gives. A membership is saved by a policy that is held in such a scope, where its kind of entity is the record of no actor | `Directory.CarriesScopeOf.liesIn_iff`, `Directory.AllowsMembershipSave.heldIn`, `Directory.carriesScopeOf_iff` |
| The membership of an actor with the empty scope carries nothing. An entity that carries nothing is allowed only by a policy that is held in a scope of chosen kinds which the completed context gives, and in a configuration with no chosen kind by one that is held everywhere | `Directory.CarriesScopeOf.carries_nothing`, `Kinds.LiesIn.chosen_of_carries_nothing`, `Directory.AllowsEntityIn.heldIn_chosen_of_carries_nothing`, `Directory.AllowsEntityIn.heldIn_nil_of_carries_nothing` |
| A new membership never takes a save away, and a kept copy that covers the reach gives the same answer for a save | `Directory.AllowsSave.mono`, `Directory.allowsSave_withMemberships` |
| The system's own save stores what a user's save stores, for a kind of entity that is not configured to fill `user` from the acting user, for any kind where the completed context gives a user, and for every update. A value that the system gives is kept. Where the completed context is empty, the save is filled from the records alone: with the empty context, and in a context that is not consistent and gives the kind `user` no id | `Directory.toStore_eq_systemToStore`, `Directory.toStore_eq_systemToStore_of_user`, `Directory.toStore_update_eq_systemToStore`, `Directory.systemToStore_of_isSome`, `Directory.systemToStore_of_completed_nil`, `Directory.systemToStore_nil`, `Directory.completed_of_not_consistent_of_no_user` |
| An entity whose other ownership fields name no actor is complete. Where the completed context is empty, the system's create of a new entity of that sort stores it as it was sent, and is allowed exactly where its names lie above it, the policy of the system allows the create, and it is not the record of no actor. For a kind that is not the record of an actor and has no naming field, that is exactly where the policy of the system allows the create | `Directory.complete_of_owners_nil`, `Directory.systemToStore_create_of_owners_nil`, `Directory.allowsSystemSave_create_of_owners_nil`, `Directory.allowsSystemSave_create_iff_systemAllows_of_owners_nil` |
| The system's own save is refused where what would be stored is not complete, whatever the policy of the system grants. One that is allowed stores an entity that is complete, that names only stored policies which lie above it, that is not the record of no actor and, for an update, that has the `id` of the stored entity, and the policy of the system allows the operation on it, so it is a request of the system that is allowed. Of a save whose entity as it will be stored meets those four conditions, the system policy alone decides | `Directory.not_allowsSystemSave_of_not_complete`, `Directory.AllowsSystemSave.complete`, `Directory.AllowsSystemSave.namedFromAbove`, `Directory.AllowsSystemSave.not_starRecord`, `Directory.AllowsSystemSave.sameEntity`, `Directory.AllowsSystemSave.systemAllows`, `Directory.AllowsSystemSave.allowsOperationFrom`, `Directory.allowsSystemSave_iff_systemAllows` |
| The system's own save reads no bound, no guard list and no membership: two sets of limits that give the system the same policy answer alike, and so do two directories that give each actor the same scope. It reads its context only for what it stores: two contexts under which it would store the same entity answer alike, and an update reads none | `Directory.allowsSystemSave_congr_limits`, `Directory.allowsSystemSave_of_scope_eq`, `Directory.systemToStore_withMemberships`, `Directory.systemOperation_withMemberships`, `Directory.systemSameEntity_withMemberships`, `Directory.allowsSystemSave_congr_stored`, `Directory.allowsSystemSave_update_congr_context` |
| From wherever an allowed save comes, the entity that it stores carries every kind of where it lies, lies in the scope of each actor that its ownership fields name, and is not the record of no actor, and the places whose bounds apply to it, placed by its other ownership fields alone, are those that it names. The system's own save is allowed as the rows above have it, and a save with no identification that arrived from outside is refused | `Directory.AllowsSaveFrom.complete`, `Directory.AllowsSaveFrom.liesIn_owner`, `Directory.AllowsSaveFrom.not_starRecord`, `Directory.AllowsSaveFrom.entityPlaces_eq_places`, `Directory.allowsSaveFrom_system`, `Directory.not_allowsSaveFrom_outside` |
| A membership that an allowed save by the system stores carries the ownership fields of the actor that gains the member. In a directory with no actor whose id is the text `*`, the system saves no membership in an actor of that id | `Directory.AllowsSystemMembershipSave.carriesScopeOf`, `Directory.StarFree.not_allowsSystemMembershipSave_of_joined_star` |
| Roles are a special case                      | `Policy.ofRoles_allows_iff`, `Permission.permits_flatMap` |
| Access lists are a special case               | `Permission.permits_ofValues_iff`, `Permission.permits_ofValues_iff_of_star_not_mem` |
| Exceptions are a special case of a policy     | `Policy.allows_excluding_ofValues_iff`                 |
| First-match rule lists are a special case     | `Policy.ofRules_allows_iff`                            |
| A permission cannot express an exception      | `Permission.no_exception`                              |
| A permission cannot require absence           | `Permission.no_permission_requires_absence`            |
| A policy can require absence                  | `Policy.allows_excluding_star_iff`, `Policy.absence_exists` |
| A policy cannot tell apart values it does not write | `Policy.allows_congr_unwritten`                  |
| Two facts cannot be related                   | `Policy.no_policy_relates_two_keys`                    |
| The text `*` cannot be asked for              | `Policy.no_policy_asks_for_star_text`                  |
| Condition normalisation preserves `Holds`, `WellNamed`, soundness, exactness, and store reads | `Condition.holds_normalize_iff`, `Condition.WellNamed.normalize`, `Condition.SoundOn.normalize`, `Condition.ExactOn.normalize`, `Store.filter_read_normalize` |
| Naive SQL `NOT (col = v)` drops missing fields; polarity-aware compilation with `IS NULL` guards is two-valued, exact, and keeps `Store.Keeps` with `not := true` | `SqlCondition.not_holds_naive_not_of_none`, `SqlCondition.eval3_ofCondition`, `SqlCondition.holds_ofCondition_iff`, `SqlStore.keeps_toStore`, `SqlStore.test_toStore_eq_holds` |
| Conjoining the application query with the access condition preserves lists and enables keyed index plans driven by query keys | `Condition.holds_withQuery_iff`, `Store.filter_read_withQuery`, `Keys.listWithQuery_eq_some`, `Directory.listIn_withQuery_eq_some`, `Directory.listBounded_withQuery_eq_some` |
| Request-known and context-known bounds push down soundly, short-circuit to `[]` with zero reads on `Condition.never`, give exact `COUNT`/`LIMIT`/`FIRST` under `Kinds.ContextFixesPlaces`, and determine static column projections up front | `Directory.holds_conditionBounded_of_allowsEntityBounded`, `Directory.visibleBounded_eq_nil_of_conditionBounded_never`, `Directory.visibleBounded_read_conditionBounded`, `Directory.allowsEntityBounded_iff_holds_conditionBounded`, `Directory.read_conditionBounded_eq_visibleBounded`, `Directory.visibleBounded_onlyKeys_context` |
| Deterministic save-side helper writes ignore client-spoofed values, establish `Helper.Exact`/`Carries`, enforce `Keys.required`, and preserve save invariants | `Helper.write_ignores_client`, `Helper.exact_writeAll`, `Directory.complete_writeAll_iff`, `Directory.AllowsSaveWithHelpers.exact_helpers`, `Directory.AllowsSaveWithHelpers.carries_keys` |
| Exact injective helpers rewrite `not`, `oneOf`, and total `present` identically; `FlagHelper` makes exclusions partition-key-servable | `Helper.holds_not_equals_iff_exact`, `Helper.holds_oneOf_iff_exact`, `Helper.holds_present_iff_total`, `FlagHelper.carries_write`, `FlagHelper.holds_rewrite_iff`, `FlagHelper.canServe_rewrite` |
| Denormalized multi-valued scope token fields (`TokenStore`) soundly narrow `visibleIn` and `visibleBounded` while pruning irrelevant reach actors | `TokenStore.filter_readTokens`, `TokenStore.readTokens_eq_filter_of_exact`, `Directory.visibleIn_readTokens_scopeTokens`, `Directory.visibleBounded_readTokens_scopeTokens` |
| Synced cross-record `Mirror` fields push both grants and exclusions on `@record.sourceField` into child store queries and compose with `Kept.History` | `Mirror.synced_of_history_unchanged`, `Policy.holds_mirroredCondition_of_allowsEntity`, `Policy.allowsEntity_iff_holds_mirroredCondition`, `Directory.visibleBounded_read_mirroredConditionBounded` |
| K-way ordered merge with deduplication equals `Store.readPlan`; keyed-plan pages, early-stopping `limitedPlan`, `pageLoop`, and `RawStore` match the plain reference list | `mergeMany_readPlan`, `dedupById_mergeMany_readPlan`, `filter_readPlanPage`, `flatten_planPages_of_end`, `limitedPlan_eq_limited`, `pageLoop_eq_limited`, `RawStore.filter_read`, `RawStore.visibleBounded_read_conditionBounded` |
| Composite bounded cache keys, prepared patrun-router bounded checks, and switchable end-to-end fast paths agree identically with the plain reference check | `Directory.allowsEntityBounded_congr_boundedEntityKey`, `Directory.checkEntityBoundedPrepared_eq_decide`, `Directory.fastVisibleBounded_eq_visibleBounded`, `Directory.fastLimitedBounded_eq_limited`, `Directory.fastKeyedLimitedBounded_eq_limited` |

Every theorem is proved in full. There is no `sorry`. The worked examples
are proofs as well.

No theorem here, and none of patrun's that the table cites, depends on
anything beyond Lean's three standard axioms: `propext`,
`Classical.choice` and `Quot.sound`. Many depend on none of them. Lean's
`#print axioms` shows which.

## Scope

- A key is a string. A value is a string, a number or a boolean. A pattern
  value is compared for exact equality, and a value of one type is never
  equal to a value of another, unless the pattern value is the star, which
  takes any value of any type. The text `*` cannot be asked for as an exact
  value. Keeping that text out of the values written into permissions is
  the calling code's part: see [Escaping the star](#escaping-the-star). For
  the id that fills an open value of a stored policy, the building does
  it: see [Stored policies](#stored-policies).
- Only the top-level properties of a message are visible.
- Permissions only allow. Exclusions belong to a policy, and a policy has
  no other way to refuse.
- A policy only merges and excludes. It has no hook for other kinds of
  rule. A richer test, such as a range, would be a change to patterns,
  which are patrun's, and not to policies. patrun's definition covers exact
  values and the star. A number is a value, and it is tested for equality
  like any other: no policy puts two numbers in order
  (`Policy.no_policy_orders_two_numbers`). The globs and intervals a patrun
  router can be given are outside the definition, and outside this spec.
- An exclusion tests only the facts it is given. If the sender of a
  message can leave a property out of it and have it do the same thing, an
  exclusion on that property can be escaped. The sender cannot leave out a
  fact about an entity: those come from the store, and not from the
  message. The calling code can. A derived value that it leaves out counts
  as met in an exclusion, and so does a field of a named record that it
  does not pass. A field that a passed record lacks does not: a pattern
  of an exclusion that tests it does not match. So the calling code
  passes every record that an exclusion tests, with a value for each
  field tested. See [What is left out](#what-is-left-out). For a message
  that names no entity, nothing that is missing counts as met: an
  exclusion on a system value keeps such a message out only where the
  core fills the value. See [Messages that name no
  entity](#messages-that-name-no-entity).
- Entity fields come from the store. A value the sender writes in a
  message is never taken as a fact about a stored entity: a key with a
  mark is never read from the message.
- A key of an access pattern follows the grammar under [Keys](#keys), and
  a well formed policy names no other key. So a key of a message that the
  grammar does not admit, one with a capital letter among them, is tested
  by no well formed policy, and an implementation refuses a policy that
  is not well formed when the policy is defined. Every name the calling
  code passes is checked: the fields of the actor's record, the entity's
  fields, the records and their fields, and the derived values. A name
  that is not as the grammar says gives an error, and no answer. The names
  of the system values are not checked, as the core fills them. A system
  value under a name that is not as the grammar says is as one left out.
  The grammar is for access patterns alone: the patterns that route
  Seneca messages are as they were.
- A key holds no data, and its value is never a list. An id is a value.
  Whether a value is one of a list is a derived value.
- Neither patrun nor this specification derives a value. The calling code
  works out each derived value, for each check, and the check takes the
  value it is given. What a derived value means, and that it is worked out
  rightly, is outside this spec.
- This specification names one system value for each kind of actor, which
  says where a request is, and no other. Which other values Seneca
  establishes about a request, under which `$` keys, and that the core
  fills each of them rightly, is outside this spec.
- The facts about the actor are the system values, under `$`, and the
  fields of the actor's record, under `@actor.`. The facts about the
  entity are its own fields, the fields of each record it is passed with,
  and the derived values. The check reads each as it was passed under the
  first four of the conditions on names that [Keys](#keys) gives, and an
  implementation checks all seven before it gathers the facts, and gives
  an error where one is broken (`Policy.check`). `gather` itself takes the
  facts as queries and checks no name, and what follows is what it reads
  where a condition is broken. Where a record passed with the entity is
  named `actor`, `gather` takes the actor's value for a key the two
  share, and that record's value for a key the actor's own record leaves
  without one. So such a record states facts about the actor. Where two
  records are passed under one name, each field is read from the first of
  them that has it. A derived value is read from the facts about the
  entity alone.
- Permissions on individual fields are not covered.
- Whose policies a user holds is stated, and which of them are in force for
  a request: the reach of the user, the operation context, where an entity
  or a message lies, and the policies in force for it. The policy that
  applies is not the answer to a request, and neither is the rule in a
  context alone: the guard list and the bounds are stated as well
  (`Directory.AllowsOperationFrom`, `Directory.AllowsMessageFrom`), and so
  is a save, from wherever it comes: what it stores, and how it is checked
  (`Directory.AllowsSave`, `Directory.AllowsSystemSave`,
  `Directory.AllowsSaveFrom`). That is not yet the whole of it. It is not
  stated that every stored entity was saved so. The policy that a record
  names is tested when the record is saved, and again when it is read. The
  test at a read is of records and of a store of policies that are
  arguments. It is not stated that they are the records from which the
  directory is read, nor that the policies and the bounds which the rule is
  given are those that the records hold so. How a membership names the actor
  that gains the member, which pairs a stored policy carries, and the stored
  entity of an update, are arguments. The identification is an argument: how
  a request is identified, and that the bound which a check is given is the
  one that the credential carries, are not stated. Nor is it stated that the
  saves which an action makes carry the identification of the request that
  caused them. The context reaches a check of one policy as system values,
  and that is stated as a condition (`Kinds.Placed`): that the core writes
  them so, and how the context reaches the core, is not stated. Nor is it
  stated that the facts about the actor which a check is passed are those of
  the user whose reach is read. How a kept copy of a reach is kept as
  memberships and records change is not stated either. A configuration of
  kinds is not checked: that it is well named (`Kinds.WellNamed`) is a
  condition of the theorems that need it.
- A store is stated as far as a list needs it: what it declares that it can
  test, its own reading of a condition, and for a store that reads by key
  its declared keys ([A condition that the store is
  sent](#a-condition-that-the-store-is-sent)). The entities that the
  application's query matches are an argument, and so are the entities of a
  kind. What a store gives is the entities that pass its test: a read that
  fails, or that is cut short, is not stated. The contract is asked for
  conditions of stored fields, and of the store's reading of a filter. What
  an index holds, and which entities have the values of a key condition, are
  as this specification reads them. A table and its indexes are one state
  here, so an index that trails its table is not stated. How an order is
  asked for and applied is not stated. Neither is what a read costs: a read
  by key gives every attribute of a partition key, and nothing bounds how
  many entities it passes over. What is sent to a store is not always the
  strongest condition that the store can test. A query in the store's own
  language is not stated. Which attributes every entity of a kind is
  required to carry, and which values a key can hold, are arguments, and it
  is not stated that a save keeps them so. The lists are of entities as the
  rule reads them, and the rule tests no name. Parity with a check that
  tests names is for a store in which every entity is well named, and it is
  not stated that every stored entity is. The policy's condition is worked
  out from what is known before the store is read. That a record is passed
  once for the whole request, and is the record that each entity is passed,
  is a hypothesis: how the calling code keeps it is not stated. "Smallest"
  is proved of the policy's condition before it is made weaker for a store,
  for granted patterns that give each key once, and where each excluded
  pattern that bites is covered. Which other policies have a smallest
  condition is not stated. The bounds add no test to the condition of a
  request. The answers before a read are stated of the rule in a context,
  with the guard list and the bounds and without them. They are not stated
  of the check of a save, of a remove that is placed from above, or of the
  system's own request. A condition that no entity satisfies does not always
  fold to `never`. A condition that the application declares for a derived
  value is stated as it stands for one request. That it holds of each entity
  is a hypothesis: how the application writes a declaration, and how one is
  made to stand for a request, are not stated, and nothing checks one. A
  declaration adds a test to a granted pattern alone, and what one could
  give an excluded pattern is not stated. A helper field is stated as a
  field of the stored entity that is worked out from its own fields. That
  every entity of the kind carries it is a hypothesis. How a save writes a
  helper, which names are kept for helpers, a helper that holds a list of
  values, and a helper for a pair that asks only that a field has a value
  are not stated. A limit, a count, the first match and a page are stated of
  entities that are given in the order asked for ([Limits, order and
  counts](#limits-order-and-counts)), and a store that gives them in another
  order is not stated. Where a page stops is an argument: a budget, a
  cursor, what a reply holds, and the refusal of a number of rows to skip
  are not stated, and nothing tells a place from a number of rows to skip.
  The pages are of one list of entities, so entities that are written
  between one page and the next are not stated. A page of a list by key is
  not stated: the reads of a plan are stated of a whole list, and a place in
  each read is not. A remove of every match is stated as what it removes and
  what it leaves, of the matches whole: that the store then holds what is
  left is not stated.
- An actor whose id is the text `*` is no actor in a directory that is
  read from records (`Directory.ofRecords`). Each theorem on how such an
  actor fares in a directory is of a directory with no actor of that id
  (`Directory.StarFree`): in a reach, by the rule, with the bounds, and
  as the owner that a saved entity names. A `Directory` that is written
  by hand may hold one, and nothing refuses it. There the rule compares
  the id as a value, and the pinned policy is proved to be the rule only
  where no scope of the reach gives a kind that id. With its guard, the
  rule itself answers for such a reach (`Directory.AllowsEntityPinned`,
  `Directory.AllowsMessagePinned`).
  - `StoredPolicy.build` is as it was before the ruling on such an
    actor. For a user of that id it refuses a stored policy that has an
    open value, and builds one that has none as for any other user. The
    ruling takes the place of the one which asked that. This
    specification states it as an empty reach, in a directory with no
    actor of that id, and does not make the build refuse every stored
    policy for that id. That is its own choice, and it has not been put
    to the maintainer.
  - The refusal to save the record of no actor is stated of a save that
    carries an identification, as every save here is. Nothing is said of
    a record that was stored before the plugin was installed, or behind
    its back. A directory that is read from the records counts the actor
    of such a record as having no record. Nothing is asked of the `id`
    that a store gives a new record.
  - The member of a membership is not stated. So nothing refuses the
    save of a membership because its member has that id. Where the
    membership carries the member's kind by an ownership field, it is
    not complete in a directory with no actor of that id.
  - The ruling is on an actor's id and on what its record gives. The
    scope of a part of a credential, the scope that a stored policy
    carries and the context as it was sent are none of these, and the
    rule compares each as a value. The pinned form of a credential's
    bound is proved where no part's scope gives a kind that id.
- A context that names a plain kind is not consistent in a directory that
  is read from records (`Directory.ofRecords`). The ruling is stated by
  the records: a context is consistent only where the record of each
  actor that it names gives the actor itself (`Directory.GivesItself`),
  and the scope of a record gives its actor only where the configuration
  names the actor's kind as carried or chosen. Where the configuration
  gives one name to a plain kind and to a kind that is not plain, a
  context that names it can be consistent: the theorem asks that every
  kind of the name is plain. A `Directory` that is written by hand has no
  kinds. There a context is consistent where the scope of each actor that
  it names gives the actor itself, and together they give each kind one
  id at most, whatever the kinds are.
- A message's own ids are compared with the context as it was sent, as a
  ruling has it. Two points are this specification's own reading, which
  the ruling does not word. A key for a kind that the context names with
  two ids is refused. And the ids are compared with what was sent in a
  context that is not consistent as well, where another ruling answers as
  the context that names its user alone: a message there may hold ids
  that do not hold together.
- The same ruling says that no answer then shows what a record holds.
  That is proved of the comparison, and of the answer of the rule under
  three conditions: the user's own scope is the user alone, the user holds
  nothing else in what the context names, and where the context names no
  user the records of what it names give none. It does not hold of every
  answer. The Lean shows three cases, which need not be the only ones:
  where the record of a project gives a user, the bound of a place, and
  the bound of a credential
  ([What a context names](#what-a-context-names)). None of the three has
  been put to the maintainer.
- The bound of every place that an entity names applies, with the bound
  of every place that the records of those places give, as a ruling has
  it. Three points are this specification's own reading: a place that such
  a record gives must have a record, the records are followed one step,
  and the ruling is read of entities alone ([Bounds](#bounds)). Three
  consequences have not been put to the maintainer. The ruling's sentence
  on the records that are read does not hold as a count over a whole
  entity that is untrue to where it lies. "Bound at least as much as a
  true one" is stated of the bounds of places, and not of the bound of a
  credential. And a record that is placed as itself is bound by its own
  place, and by the places that its stored record gives, whether or not it
  lies in the scope of its place and whether or not it names those places
  ([Saves](#saves)).
- The system's own save is stated with the conditions on what is stored that
  a user's save has, and with the policy of the system in the place of the
  rule, the guard list and the bounds. Rulings have each of five things that
  the Lean first read on its own ([Saves](#saves)): that the save keeps each
  of those conditions, that only a new entity is filled from the context,
  that no acting user is among what fills it, that a save with no context
  has the empty context, and that a value which the system gives is not
  asked to lie within its context. A ruling has what follows from them as
  well. With no context, or in a context that is not consistent and names no
  user, a new entity whose other ownership fields name no actor is stored as
  it was sent, where its names lie above it, the policy of the system allows
  the create, and it is not the record of no actor. What the check of the
  system's own save reads of an entity is not stated.
- The test of the policy that a record names, at a read, is stated of what
  is read: the records, as a function of the actor, and a store of
  policies. Nothing here states that those records are the ones from which
  the directory is read, and nothing counts what a read costs. A bound which
  is named, and under which nothing is stored, refuses at a read, as a
  ruling has it ([Saves](#saves)).
- A stored policy is a value here: a list of clauses, in which the id of
  the acting user is the one value that can be left open. The list is the
  form in which this specification writes one. How a store lays a policy
  out, where it is kept and how its versions follow each other are outside
  this spec. It is not stated that the user whose id fills an open value
  is the one whose record a check is given. A stored policy is saved as
  any entity is ([Saves](#saves)), and the specification gives it no kind
  of entity of its own.
  That a version is fixed once it is written is stated as a condition ([Kept
  copies](#kept-copies)).
- A prepared policy is stated as routers and as what is asked of them. The
  routers are those of patrun's definition, which are given no globs and
  no intervals. How long an implementation keeps a prepared policy is
  outside this spec. Under what it is kept, and how it is known to be
  current, are stated only as conditions ([Kept copies](#kept-copies)).
- What a process may keep between requests is stated as conditions under
  which it answers as a fresh read does ([Kept copies](#kept-copies)). The
  moments, the changes and the counts of a history are a model of this
  specification's own. The order of writing and of reading is a hypothesis,
  and is not stated as a rule. It is not stated
  that a writer or a reader keeps that order, that no write overwrites
  blindly, how a number is stored or read, what a stamp is carried in, how
  long a stamp is good for, or what the greatest age is. Nothing is stated
  of a number that is kept in several copies, or of when the stored copy of
  a reach holds what the memberships give. Where the stored copy of a reach,
  the scope of an actor or the policy of an actor of the user's reach
  changes beyond what a request's stamps count, nothing is stated of the
  copies that the request uses, taken together. Which records a request
  reads is not stated, and neither is when a kept entity is current. No key
  is stated under which an answer of the rule in a context is kept.
- The yes or no answer is fixed by the policy alone: its sets of patterns,
  and where its exclusions sit. It does not depend on the order patterns
  were added in, on the order of a merge, or on which match is the most
  specific. For one policy, an implementation conforms when its answers
  agree with `Policy.AllowsMessage` for a message that names no entity,
  and with `Policy.AllowsOperation` for an operation on an entity. Each is
  asked about the gathered query, and neither about the message as it was
  sent. One without exclusions has only to agree with them for a single
  grant, which is `Permission.Permits`. For a request of a user in a
  context, the policy alone is not the answer. As far as this
  specification states it, the answer is `Directory.AllowsOperationIn` for
  an operation, `Directory.visibleIn` for a list and
  `Directory.AllowsMessageIn` for a message that names no entity: an
  entity is also within the context, and the own ids of a message also
  repeat the context as it was sent.
  That holds for every method it answers by, as
  [The plain check and faster methods](#the-plain-check-and-faster-methods)
  says.
- The rule gives every list of pairs a meaning. A pattern as a router
  holds it gives each key once, as an object's properties do, and has no
  empty key, which patrun refuses. A policy with a pattern that gives one
  key twice is refused when it is defined (`Policy.define`), so an
  implementation makes no check with one.
- The found value is the answer of one router. An implementation that uses
  the found value, or the star, needs patrun 8.0.0 or later: patrun 7.3.0
  finds another pattern for some queries, and reads `*` as an exact value.
  The releases are checked up to patrun 11.0.0. patrun 10.0.0 changes how a
  router is called, and 11.0.0 keeps the type of a value. See
  [docs/models.md](docs/models.md).
- A value keeps its type in patrun's definition, and in patrun from 11.0.0
  on npm and from 0.6.0 of the Go module. The releases before them do not
  keep it. patrun 7.3.0, 8.0.0, 8.1.0, 9.0.0 and 10.0.0 read a number or a
  boolean as its text, `NaN` and the infinities among the numbers: on them
  the number `7` and the string `"7"` are one value. So an implementation
  on one of them answers as this specification
  says only where no key is given a number or a boolean in one place, a
  pattern or a query, and its text in another, and none is given `NaN` or
  an infinity. The Go module 0.5.0 takes strings alone, so the calling code
  writes each number or boolean as a string, and the same holds where it
  writes one as its text. See [docs/models.md](docs/models.md).
- In patrun a router has a key order: the keys it is told come first, and
  then every other key in the order of its text. Both of patrun's ports
  order text by code point, as its definition does. A mark is part of a
  key's text, so in that order a `%` key comes before an `@` key, and both
  come before a key with no mark, which begins with a lower-case letter.
  The key order matters only between two matching patterns with as many
  pairs. No yes or no answer depends on it.

## Coverage

[docs/coverage](docs/coverage/README.md) tries the rule on permission
models from outside. Each analysis puts a model as a numbered list of
rules, builds it with the rule as it stands, and says what share of the
rules a policy decides. The examples are proofs, under
`SenecaAccess/Coverage/`.

The analyses share two modules. `SenecaAccess/Both.lean` has the policy
that allows what two policies both allow. It can be built from the three
constructors there are (`Policy.both`, `Policy.allows_both_iff`), and the
same holds for an entity and for a message that names no entity
(`Policy.allowsEntity_both_iff`, `Policy.allowsMessage_both_iff`). It puts
each pattern that the one grants with each pattern that the other grants,
as one pattern (`joinPattern`), and keeps the exclusions of both as they
are written. So it can be defined where the two policies can
(`Policy.Definable.both`). The pinned policy is built with it too.
`SenecaAccess/Coverage/Basic.lean` states limits that the analyses meet:

| Limit | Where |
| ----- | ----- |
| An update allowed one way is allowed the other way | `Policy.allowsOperation_update_comm` |
| An update cannot relate what is stored to what is written | `Policy.AllowsOperation.update_mix` |
| A value is tested for equality, and for nothing else | `Policy.no_policy_tests_property` |
| No policy asks for the start of a string | `Policy.no_policy_tests_prefix` |
| No policy puts two numbers in order, as number values or written another way in which no two are alike | `Policy.no_policy_orders_two_numbers`, `Policy.no_policy_orders_two_keys` |
| No policy asks for the text `*` itself | `Policy.no_policy_asks_for_star` |

## Reading the Lean

- A `def` is a definition and a `theorem` is a proved fact about the
  definitions.
- A `Prop` is a statement that is either true or false. `Within`,
  `Matches`, `Permits` and `Allows` are statements of this kind.
- `policy.Allows query` is a function applied to two arguments. It is
  short for `Policy.Allows policy query`: Lean finds `Allows` in the
  namespace of the type of `policy`. It is not a field of the policy.
- An `inductive` type lists the ways a value can be built. A `Policy` is a
  `grant`, a `union` or an `excluding`, and a definition over policies has
  one line for each.
- `Except NameError Bool`, what `Policy.check` and `Policy.checkMessage`
  give, is `.ok answer` or `.error error`, where the error says which name
  is wrong and how.
  `Policy.define` gives `Except PolicyError Policy`: `.ok policy`, the
  policy given back, or `.error error`, which names a key that a policy
  may not name, or one that a pattern gives twice.
  `StoredPolicy.build` gives `Except BuildError Policy`: the policy built
  for the user, or the reason that none is built.
  `Policy.defineIn` gives `Except Policy.KindError Policy`: the policy
  given back, or `.error error`, which is an error of `Policy.define` or
  names a kind whose system value the policy names.
- `open Patrun` near the top of each file lets it use patrun's names
  without the prefix: there `Matches` is `Patrun.Matches`.
- A `Query` is a function. `query key` is the value the query gives the
  key: `some value`, or `none` when it gives it none.
- A pattern is written as its list of pairs, such as
  `[("cmd", "load"), ("name", "*")]`, and a permission as a list of
  patterns.
- A value is written as what it is. A string literal is a text, `true` and
  `false` are booleans, and a numeral is a number: patrun's definition says
  how Lean reads each of them as a value. Lean has to know that a value is
  meant, so where a list could be a list of something else the examples say
  what it is, as in `([("a", "2")] : Pattern)`.
- In the examples, `queryOf [...]` is patrun's way to write a finite query
  from its pairs. A key it does not list has no value, and a key listed
  twice takes its first value. The examples list each key once.
- In the entity examples a fact is written under its marked key, as the
  core writes it: `("@owner", "alice")` is the field `owner` of the entity
  that is checked, `("%member", true)` is a derived value, `("$sign_in",
  "sso")` is a system value, and `("@org.", true)` says that the record
  `org` was passed.
- An `instance : Decidable …` is the procedure that computes whether such a
  statement is true. It is what makes the rule executable.
- An `example` is a proved fact that is not given a name. Each one in
  `SenecaAccess/Examples.lean`, `SenecaAccess/EntityExamples.lean` and
  `SenecaAccess/StoredExamples.lean` is proved `by decide`, which runs the
  decision procedure and accepts the answer only if it is the one stated.
  So is each one in `SenecaAccess/PreparedExamples.lean` that does not ask
  `collect`, and each one in `SenecaAccess/ReachExamples.lean`,
  `SenecaAccess/ContextExamples.lean`, `SenecaAccess/PinnedExamples.lean`,
  `SenecaAccess/BoundsExamples.lean`, `SenecaAccess/SavesExamples.lean`
  and `SenecaAccess/ReadsExamples.lean` that walks no memberships and
  applies no theorem. So is each one in
  `SenecaAccess/ConditionExamples.lean` and
  `SenecaAccess/KeyedExamples.lean`, apart from fourteen of the first and
  four of the second. Twelve of the first and the four of the second apply
  a theorem, and the other two show from one entity that a store does not
  keep the contract.
  In `SenecaAccess/KnownExamples.lean`, sixty of the hundred and three
  examples are proved `by decide`, and seventeen `by decide +kernel`, of
  which sixteen walk the memberships. The other twenty-six apply a theorem
  or are proved in full.
  In `SenecaAccess/DeclaredExamples.lean`, fifty-four of the sixty-eight
  examples are proved `by decide`, and five, which walk the memberships, `by
  decide +kernel`. The other nine apply a theorem.
  In `SenecaAccess/LimitedExamples.lean`, thirty-two of the fifty-nine
  examples are proved `by decide`. The other twenty-seven apply a theorem,
  or hold by the definitions.
  In `SenecaAccess/KeptExamples.lean`, thirty-two of the eighty-two examples
  are proved `by decide`, and sixteen, which walk the memberships, `by
  decide +kernel`. The other thirty-four apply a theorem or are proved in
  full.
  In `SenecaAccess/TrackerExamples.lean`, a hundred and nineteen of the
  hundred and forty-eight examples are proved `by decide`. The other
  twenty-nine apply a theorem, hold by the definitions, or are proved in
  full.
- In an analysis under `SenecaAccess/Coverage/`, the proof that a policy
  can be defined is `by decide +kernel`, which has Lean's kernel run the
  same procedure. A large policy lists more keys than `decide` walks
  within its depth of recursion. An example that asks `collect` of a
  router is proved in the same way: `collect` sorts what it gives, and
  `decide` does not unfold the sort. So is an example of
  `SenecaAccess/ReachExamples.lean`, `SenecaAccess/ContextExamples.lean`,
  `SenecaAccess/PinnedExamples.lean`, `SenecaAccess/BoundsExamples.lean`,
  `SenecaAccess/SavesExamples.lean` or `SenecaAccess/ReadsExamples.lean`
  that walks the memberships. In the first of those files the walk is, for
  most of its examples that walk the memberships, more than `decide`
  unfolds within that depth. Seven examples of the first file, six of the
  second, ten of the third, eight of the fourth, thirteen of the fifth and
  six of the sixth apply a theorem instead, or are proved in full.

## Checking the spec

The Lean version is pinned in `lean-toolchain`, and patrun's definition is
checked with the same version. The build fetches patrun's definition from
GitHub, at the commit `lake-manifest.json` pins, so the first build needs
the network. With Lean installed:

```bash
cd spec
lake build --wfail
```

The build checks every proof, the worked examples included. `--wfail` turns
warnings into failures, so a proof left as `sorry` fails the build.

GitHub Actions runs the same build on each pull request and on each push
to `main`, by [`.github/workflows/spec.yml`](../.github/workflows/spec.yml).
A clean build there takes about a quarter of an hour. A run that passes
keeps its build, and a later run starts from it, so Lake checks again only
the files that changed and the files that import them.

## Sessions

- [Policies: merging permissions and excluding from them](https://claude.ai/code/session_01U3n7wWmvBRC9G4e2w16UvW)
- [Patterns, queries and the found value taken from patrun's definition, and brought up to patrun 11.0.0. The coverage analyses. Escaping the star. Values that keep their type. Keys that say which source they read, and derived values. The build on GitHub Actions. Records left out, name errors, system values and lists. Every name checked, and policies refused when defined. The plain check and faster methods](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
- [The check of a message that names no entity. Each key given once in a pattern, and two patterns as one. Stored policies, with the acting user's id left open. The prepared policy. Actors, the reach of a user and a kept copy of it. The operation context and the policies in force. The system values of a context, and the pinned policy. Bounds, the guard list and the system's own messages. Saves. What a check reads of an entity. A condition that the store is sent, and a store that reads by key. The policy's condition. An actor whose id is the text `*`. Declared conditions and helper fields. Limits, order and counts. Kept copies. A worked issue tracker, and a condition in a context that is exact by its sure condition](https://claude.ai/code/session_01MCLq6RWnxzCE3gPhgjfDwp)
