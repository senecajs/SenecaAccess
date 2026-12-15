# The core engine and other permission models

What the pattern-set core can express, what a policy adds to it, where
both stop, and how they compare with the usual families of permission
system. Names in `code` are definitions and theorems in the Lean spec. A
name under `Patrun` comes from
[patrun's own Lean definition](https://github.com/rjrodger/patrun/tree/master/spec),
which the spec requires.

## The core in one paragraph

A decision starts from a query: a value, or none, for each key. A value is
a string, a number or a boolean, and it keeps its type: the number `7` is
not the string `"7"`. The query is gathered, each key read from the source
its mark names. For a message that names no entity it is gathered from the
message, the system values and the facts about the actor. For an entity it
is gathered from those and from the facts about the entity as loaded from
the store. A message is its own query only for a policy that names no
marked key. A key and its value in a query is a fact. A
permission is a list of patterns, and each pattern asks for some keys to
have exact values, or, with the star `*`, to have any value. The query is
permitted when at least one pattern matches it (`Patrun.Matches`). Nothing
else is consulted.

In logical terms a permission is a positive formula in disjunctive normal
form over tests of the shapes `key = value` and `key is present`. Three
properties follow, and they explain everything below.

- **Allow only.** There is no way to refuse. Adding a pattern can only
  permit more (`Permission.Permits.mono`).
- **Monotone in the facts.** What is permitted stays permitted when facts
  are added (`Permission.Permits.extend`).
- **One fact at a time.** A test looks at one fact. It compares its value
  with a value written in the pattern, for equality and for nothing else,
  or, with the star, asks only that the fact is there. It never compares
  two facts with each other.

## Policies in one paragraph

A policy is what answers. It merges permissions, and takes exclusions away
(`Policy`, `Policy.Allows`). An exclusion is a permission too, so nothing
new is tested: the same patterns are used to refuse as to grant. However a
policy is nested, it comes to a flat list of clauses, each saying "this
permission permits, and that one does not" (`Policy.allows_iff_clauses`).
A policy with no exclusions is one permission
(`Policy.allows_iff_permits_grants`).

Of the three properties above, a policy changes two and keeps one.

- **Allow, and exclude.** An exclusion wins over whatever is granted inside
  it (`Policy.not_allows_excluding_of_permits`). Nothing is ever allowed
  that the grants do not permit (`Policy.Allows.permits_grants`).
- **No longer monotone in the facts.** An added fact can turn a yes into a
  no, though only by meeting an exclusion
  (`Policy.Allows.extend_of_not_excluded`). So a fact that is missing can
  escape an exclusion (`Policy.exception_exists`).
- **Still one fact at a time.** An exclusion tests facts the way a grant
  does.

Where an exclusion sits is how far it reaches. Inside one part of a merge,
it is that part's own: another role can still grant what this role
excludes. Around the whole merge, it applies to every part
(`Policy.allows_excluding_union`).

## Comparison

| Model | It decides from | Here | What is missing |
| --- | --- | --- | --- |
| Access list, access matrix | (actor, record, right) entries | Direct. One pattern per record: `Permission.ofValues`, `Permission.permits_ofValues_iff` | Size grows with records times actors. "Who can reach this record?" means scanning every actor. |
| Capabilities | Tokens the actor holds | An actor's permission is a list of capabilities, each a pattern | Rules for handing a capability on or narrowing it. Administration is out of scope. |
| Role-based (flat) | Actor to roles, role to permissions | Direct. The merge of the roles' policies: `Policy.ofRoles`, `Policy.ofRoles_allows_iff`. When roles only grant, the union of their permissions: `Permission.permits_flatMap` | Nothing, for the decision itself. Which roles a user holds is worked out beforehand: they are in the user's reach (`Directory.reach`). |
| Role-based with a hierarchy | Roles inherit from roles | Not in a policy, and stated beside it. A role is an actor, and where one role is a member of another, whoever holds the first reaches the second: the reach of a user follows memberships in any number of steps (`Directory.Reaches`), and the policy that applies merges what the actors of the reach own (`Directory.applies`) | A policy follows no membership itself. The reach is worked out first, and with it the scope that each actor is held in. A policy is in force only for a request that lies in such a scope (`Directory.InForce`, `Directory.InForceMessage`). |
| Role constraints (separation of duty) | Roles that must not be held or used together | Not expressible in general | Roles are not facts, so no exclusion tests them. "Not the actor's own request" relates two facts. It can be said for one actor at a time, with an exclusion that names them. |
| Attribute-based | Conditions on attributes of actor, resource, action and environment | The same idea, restricted. Facts are the attributes, the conditions are `key = value` and `key is present`, absence is required by an exclusion, and conditions combine by merging and excluding | Comparisons and ranges, "list contains", comparing two attributes. Each is left to the calling code, which passes the answer as a derived value. |
| Relationship-based (Zanzibar) | A graph of relationships, with rules that follow it recursively | One step only, when the relationship is a field on the entity (`@folder: a`). Membership between actors is followed in any number of steps, before the policy is asked (`Directory.Reaches`) | Following a chain of relationships between entities. A change in such a relationship does not reach the permission unless something rewrites it. |
| Levels (no read up) | An order on clearance and classification | By listing: one pattern for each allowed pair of levels | No test for "at least". The listing grows with the square of the number of levels. |
| Allow and deny rules | Both kinds of rule, with a precedence | Direct, in a policy. Deny wins: an exclusion around the grants. First match wins: `Policy.ofRules`, `Policy.ofRules_allows_iff` | A third answer. The answer is yes or no, so "not applicable" is the same as no. |

## The limits, stated as theorems

- **A permission has no exceptions** (`Permission.no_exception`). If a
  query is permitted, no added fact can make it refused. "Every note in
  the folder except this one" takes a policy
  (`Policy.allows_excluding_ofValues_iff`).
- **A permission cannot require absence**
  (`Permission.no_permission_requires_absence`). No permission permits
  exactly the queries that lack a given key. A policy can: excluding
  `key: *` refuses every query that has the key
  (`Policy.allows_excluding_star_iff`, `Policy.absence_exists`).
- **Two facts cannot be related** (`Policy.no_policy_relates_two_keys`). No
  policy says "`@owner` equals `@actor.user`" for every value. It takes
  one pattern per value, and neither exclusions nor the star change that.
- **The text `*` cannot be asked for**
  (`Policy.no_policy_asks_for_star_text`). Written in a pattern, `*` is the
  star, which takes any value. So a value from data that is the text `*`
  must not be written into a pattern as it is: see
  [Escaping the star](../README.md#escaping-the-star).

The last two rest on one fact: a policy cannot tell apart two values that
none of its patterns writes (`Policy.allows_congr_unwritten`). Two queries
that give values to the same keys, and differ only in values no pattern
writes, get the same answer. The star writes no value, and there is no end
of values.

Five consequences for design:

- **"The entity is the actor's own"** needs either a pattern with the
  actor's own value in it (`@owner: alice` in alice's permission), or a
  value the calling code derives for the check (`%own: true`). A stored
  policy writes the first once for every user. It leaves the value open,
  and building fills it with the id of the acting user
  ([Stored policies](../README.md#stored-policies)).
- **A value written from data is escaped.** `@owner: alice` is written
  from alice's record. Were her id the text `*`, the pattern would take
  every owner. The calling code keeps a value from data from being read
  as the star, by a mechanism of its own choice
  ([Escaping the star](../README.md#escaping-the-star)). A stored policy
  with an open value is not built for a user whose id is that text.
- **A key has one value.** A query gives each key one value. An actor
  with several roles, or an entity field holding a list, cannot be a
  single fact. Roles are handled by merging and not by a `role` fact. A
  list is not spread over keys that name its members either: a key holds
  no data. Whether a value is one of a list is a value the calling code
  derives.
- **A grant fails closed, and an exclusion fails open.** When a fact is
  missing, a grant that asks for it does not match, and access is refused.
  An exclusion that tests it does not match either, and access stays. Where
  a fact may be missing, ask for the safe value in the grant
  (`@private: false`) rather than excluding the unsafe one
  (`@private: true`). Or have the grant ask, with the star, that the fact
  is present (`@private: *`), so that a check without it is refused.
- **What is left out is the exception.** In the entity check, three
  kinds of fact count as left out: a derived value that was not passed,
  a system value that was not filled, and a field of a named record that
  was not passed (`leftOut`). An exclusion that tests one still applies.
  So nothing is gained for a request by leaving one out
  (`Policy.AllowsEntity.supply`, and `Policy.AllowsEntity.supply_system`
  for a system value). A field that a passed record lacks is
  no exception: a pattern of an exclusion that tests it does not match.
  So the calling code passes each record with a value for every field an
  exclusion tests, or the grant asks for the field in one of the two ways
  above.

## Zanzibar in particular

Neither system contains the other.

- Changing who belongs to a group changes Zanzibar's answers. Here it
  changes the reach of a user, and so the policy that applies to the user
  (`Directory.applies`), and no permission is rewritten. Membership
  between actors is the only relationship that is followed here: a chain
  of relationships between entities is not.
- Changing a field of an entity changes answers here. It cannot change
  Zanzibar's, which never looks at the content of an object.

Each can imitate the other only by working answers out in advance. Any
snapshot of Zanzibar can be flattened into one `@id` pattern per actor and
record, but one change of membership may then touch many permissions. The
other way round, field values have to be mirrored as relationships.

What the core has that Zanzibar finds hard: a policy is already a filter,
so listing what an actor may load needs nothing extra
(`Policy.mem_visible_iff_load`).

## Entities

Entity fields are known only after loading, so the check comes after the
load. The message, the facts about the actor and the facts about the
entity are gathered into one query (`gather`).

Each source has its own keys, and a key says which it reads by its mark
(`sourceOf`). [Keys](../README.md#keys) has the grammar.

| Mark | Read from |
| --- | --- |
| none, as in `cmd` | The Seneca message. |
| `@`, as in `@status`, `@actor.role` | A stored record: the entity that is checked, or a record passed under a name, as the actor's is under `actor`. |
| `%`, as in `%member` | A value the calling code derived for this check. |
| `$`, as in `$sign_in` | A system value: one that Seneca establishes about the request. The core fills it. |

The calling code passes fields, records and derived values under their
names, and the core adds the marks. The core also fills the system
values, and writes for each record passed with the entity that it was
passed (`markRecord`). Three things follow, whatever the names are.

- **A message cannot state a fact.** A key with a mark is never read from
  the message, so values the sender writes in a message are never taken as
  facts about a stored entity (`Policy.allowsEntity_congr_message`).
- **A fact cannot change what the message says.** A key with no mark is
  read from the message alone (`gather_congr_facts`).
- **The calling code states no system value.** A `$` key is read from
  what the core filled, and from nowhere else (`gather_markSystem`,
  `gather_of_system_eq_none`). This specification names one system value
  for each kind of actor, which says where a request is. Which others
  there are is for Seneca to define.

The check reads each fact as it was passed when the names are as the
grammar says: each field of the entity has a field name, each record is
passed under a field name, no two records are passed under one name, and
no record passed with the entity is named `actor` (`gather_markField`,
`gather_markRecordField_actor`, `gather_markRecordField`). A derived value
is read as it was derived, whatever the names are (`gather_markDerived`).

Where a name is not so, a fact can be read as another: a field of the
entity named `org.plan` is read as the field `plan` of the record `org`,
and a record named `actor` that is passed with the entity states facts
about the actor wherever the actor's own record has none. A field of a
named record or of the actor's record, or a derived value, that is passed
under a name the grammar does not admit is written under a key that no
well formed policy names, so no pattern of one reads it. So an
implementation checks seven conditions before it gathers the facts: those
four, and that each field of the actor's record and of each record has a
field name, and each derived value's name is a name by the grammar.
Together they cover every name the calling code passes. Whether the names
meet them can be computed (`WellNamed`). Where one does not, the check
gives no answer: it fails with an error that names the offending name
(`Policy.check`, `NameError`). The names of the system values are not
checked, as the core fills them: a system value under a name that is not
as the grammar says is as one left out.

A policy that names a key a policy may not name, such as `@org.`, is not
well formed. An implementation refuses it when it is defined, with an
error that names the key (`Policy.define`, `PolicyError`), and makes no
check with it. It refuses in the same way a policy with a pattern that
gives one key twice.

`SenecaAccess/EntityExamples.lean` has a message that writes `@org` and
`@private` as if it could state them, and is refused all the same.

| Operation | What is checked (`Policy.AllowsOperation`) |
| --- | --- |
| load | the stored entity |
| remove | the stored entity |
| create | the entity to be written |
| update | the stored entity and the entity to be written, both |
| list | each entity returned, as the load of that entity (`Policy.visible`) |

Checking both sides of an update refuses two things: writing permitted
values over someone else's entity, and moving an entity out of the actor's
own reach.

An exclusion around the whole policy holds on both sides of an update as
well (`Policy.not_allowsOperation_update_of_excluded`). An actor can
neither change an entity it excludes into one they may keep, nor turn an
entity into one it excludes. An entity it excludes is never listed
(`Policy.not_mem_visible_of_excluded`).

A list is checked one entity at a time, each as though the actor had
asked to load it. The message of each check is the one that asks to load
an entity, and not the one that asked for the list. So a list shows
exactly what the actor may load, and one grant serves both
(`Policy.mem_visible_iff_load`).

### Derived values

A derived value is one that no record stores and the rule cannot work
out: whether a time is past, whether the actor is one of the people an
entity lists, how two fields compare. The calling code works it out
before the check and passes it under a name, with the facts about the
entity. A pattern tests it under its `%` key, for equality, as it tests
any other value. Neither patrun nor the spec derives a value.

A rule that relates two facts, puts two numbers in order or asks whether
a list holds a value is one the limits above put out of a policy's reach.
A policy decides such a rule once the calling code passes the answer to
that one question as a derived value. The policy still decides who may do
what: a derived value is about the data, and is not itself an answer
about access.

### What is left out

A fact that is left out is treated in the way that is safe. Three kinds
count as left out (`leftOut`): a derived value that the calling code did
not pass, a system value that the core did not fill, and a field of a
named record that was not passed with the entity.

| Where the fact that was left out is tested | What happens |
| --- | --- |
| In a grant | The grant gives nothing, as for any missing fact. |
| In an exclusion | The pair counts as met, so the exclusion still applies (`Policy.asked`). |

So an entity that is allowed with a fact left out is allowed with it
supplied, whatever its value is (`Policy.AllowsEntity.supply`). With
nothing left out, the entity check is the rule itself
(`Policy.allowsEntity_iff_allows`,
`Policy.allowsEntity_iff_allows_of_passed`), and it never allows what the
rule does not (`Policy.AllowsEntity.allows`).

So a named record that is left out fails closed in an exclusion: with the
organisation's record not passed, an exclusion of `@org.suspended: true`
applies, and reading is refused. The calling code passes with each entity
every record that an exclusion tests (`Policy.excludedRecords`), with no
fields where the entity has no such record: the core writes that it was
passed.

Nothing else is counted this way. A pair of an exclusion that tests a key
the message lacks is not met. Nor is one that tests a field the entity
lacks, a field the actor's record lacks, or a field that a passed record
lacks. So a record that is passed without the field still fails open:
with the record `org` passed and no field `suspended` in it, the
exclusion keeps nothing out. The calling code passes each record with a
value for each field an exclusion tests. Or the rule is written as a
grant on the safe value, `@org.suspended: false`, which gives nothing
when the field is missing. Or the exclusion stays, and the grant asks
with the star that the field has a value, `@org.suspended: *`.
`SenecaAccess/EntityExamples.lean` has each, under "Named records".

All of this is the check of an entity. A message that names no entity is
asked by the rule itself (`Policy.AllowsMessage`), on the message, the
system values and the actor's record. There a pair of an exclusion is met
only by a fact that is there, so an exclusion on a system value that the
core did not fill does not apply
(`Policy.allowsMessage_excluding_of_unfilled`). See [Messages that name no
entity](../README.md#messages-that-name-no-entity).

Not covered: permissions on individual fields. What a derived value
means, and that the calling code works it out rightly, is outside the
spec.

## The found value

A pattern can hold data, as in patrun. Patterns that hold data are a
patrun router (`Patrun.Router`), and the found value is what the router's
`find` answers (`Patrun.Router.find`). Which pattern is found is patrun's
to say, and patrun proves it. `find` gives the data of the matching pattern
that comes before every other match (`Patrun.Router.find_spec`), in this
order:

- More pairs come first, and a pair with the star counts as a pair
  (`Patrun.Before`).
- Two matching patterns with as many pairs are compared pair by pair, each
  with its keys in the router's key order. At the first pair where they
  differ, the pattern whose key comes first comes first
  (`Patrun.Before.of_key_lt`). With no key order given, keys come in the
  order of their text. A mark is part of a key's text, so there a `%` key
  comes before an `@` key, and both come before a key with no mark, which
  begins with a lower-case letter.
- When the key at that pair is the same, the pattern with an exact value
  there comes first, and not the one with the star
  (`Patrun.Before.of_exact_star`).
- So an earlier pair decides before a later one. A router that holds only
  `a: 1, c: x` and `a: *, b: x` finds the first for a query that matches
  both: at `a` the exact value comes before the star, though `b` comes
  before `c`. `SenecaAccess/Examples.lean` has this case.
- Two different matching patterns are never level
  (`Patrun.Before.total`), so the result does not depend on the order in
  which different patterns were added
  (`Patrun.Router.find_eq_of_table_eq`).

The found value never changes the yes or no answer: something is found
exactly when the router's patterns, as a permission, permit the query
(`find_isSome_iff`). That holds for every router made by adding patterns to
an empty one.

The found value is one pattern's data. patrun's `matches` answers every
pattern that matches a query, with its data, each once and in the order
above (`Patrun.Router.matches`, `Patrun.Router.matches_spec`). Its first
entry holds the found value (`Patrun.Router.find_eq_matches_head`). Both
hold for every router made by adding patterns to an empty one. So when the
data says where a permission came from, that can be read for every pattern
that matches, and not only for the one that is found. patrun's `collect`
answers the same data without the patterns, in an order of its own
(`Patrun.Router.collect`, `Patrun.Router.matches_perm_collect`).

A permission can be kept in a router. The router stores each pattern in
canonical form (`Patrun.canon`), each key once, and refuses a pattern with
an empty key. A permission is well keyed (`Permission.WellKeyed`) when each
of its patterns gives each key once, as an object's properties do, and has
no empty key. The router that holds a well keyed permission finds something
exactly when the permission permits (`Permission.find_toRouter_isSome_iff`),
with any key order. The patterns of a policy that can be defined are well
keyed (`Policy.Definable.wellKeyed_patterns`).

One thing the found value cannot do: a router holds one value per pattern.
If two sources grant the same pattern, only the data added last is kept
(`Patrun.Router.get_add_same`).

The found value is not used to refuse. A refusal carried as data would
depend on which match is found. An exclusion is a set of patterns in the
policy instead, and its answer does not depend on which pattern is found.

### Which patrun releases answer as the definition does

Checked by running the published packages, with routers made by
`patrun()` with no options, except where an option is named, and in the Go
module by `New`, or by `NewWith` where an option is named. patrun 11.0.0
and the Go module 0.6.0 answer as the definition does in every case
checked, a value's type included. Where no key is given a number or a
boolean in one place and its text in another, and none is given `NaN` or
an infinity, patrun 8.0.0, 8.1.0, 9.0.0 and 10.0.0 answer as the definition
does too: from 8.0.0, `find` picks the pattern as the definition says, and
`*` is the star. The Go module 0.5.0 answers the same in these cases.
patrun 7.3.0 finds another pattern for some queries, as in the two cases
below, and reads `*` as an exact value. No release before patrun 11.0.0
and the Go module 0.6.0 keeps the type of a value, as the definition does:
each earlier npm release reads a number or a boolean as its text, and the
Go module 0.5.0 takes strings alone. The second table below has the cases.
patrun's
[change log](https://github.com/rjrodger/patrun/blob/master/ts/CHANGELOG.md)
has the details.

| Stored patterns | Query | Definition | patrun 7.3.0 | patrun 8.0.0, 8.1.0, 9.0.0, 10.0.0, 11.0.0 |
| --- | --- | --- | --- | --- |
| `{a:1}`=A, `{b:1,c:1}`=BC | `{a:1,b:1,c:1}` | BC | A | BC |
| `{}`=ROOT, `{c:1}`=C, `{a:1,b:1}`=AB | `{a:1,c:1}` | C | ROOT | C |

On 7.3.0, in the second row, a pattern that does not match changes which
matching pattern is returned.

In the two cases above each value is a number wherever it is given. The
definition keeps the type of a value: the number `1` is not the string
`'1'`, and `true` is not the string `'true'`. patrun 11.0.0 keeps it too.
Each npm release before it reads a number or a boolean as its text, `NaN`
and the infinities among the numbers. So it parts from the definition
where a key is given a number or a boolean in one place and its text in
another, and where a key is given `NaN` or an infinity.

| Stored patterns | Query | Definition | patrun 7.3.0 | patrun 8.0.0, 8.1.0, 9.0.0, 10.0.0 | patrun 11.0.0 |
| --- | --- | --- | --- | --- | --- |
| `{a:1}`=A | `{a:'1'}` | nothing | A | A | nothing |
| `{a:true}`=T | `{a:'true'}` | nothing | T | T | nothing |
| `{a:1}`=A, then `{a:'1'}`=B | `{a:1}` | A | B | B | A |
| `{a:'NaN'}`=N | `{a:NaN}` | nothing | N | N | nothing |
| `{a:'*'}`=S | `{a:NaN}` | nothing | nothing | S | nothing |
| `{a:'null'}`=X | `{a:null}` | nothing | X | nothing | nothing |

In the third row the releases before 11.0.0 hold one pattern, and the
definition and 11.0.0 two. In the fourth and fifth, `NaN` is no value in
the definition, so the key has none in the query, and the same holds of an
infinity. From 8.0.0 to 10.0.0 the star takes `NaN` and the infinities, as
it takes any number. So on those releases a grant written with the star
permits a query whose key holds `NaN`, and an exclusion written with the
star refuses it, where this specification does neither. In 11.0.0 `NaN`
and the infinities are no value in a query, as in the definition, and a
pattern that holds one is refused. In the sixth row, `null` is no value in
the definition. patrun 7.3.0 reads every value of a query as its text,
`null`, an object and an array among them. From 8.0.0 each of those three
is no value, as in the definition.

The Go module 0.5.0 takes strings alone, so the calling code writes each
number or boolean as a string. Where it writes one as its text, the number
and its text are one value there too. The Go module 0.6.0 takes a string,
a number or a boolean, and keeps its type.

patrun 11.0.0 and the Go module 0.6.0, both released on 2026-12-09, are
the first to keep the type of a value. Each answers as the definition does
in the two rows of the first table and in all six of the second, where
`nil` stands for `null` in the Go module, as run on 2026-12-09. This
package requires patrun's definition as it is at the release of patrun
11.0.0, and the Go module 0.6.0 has the same definition. On an npm release
before 11.0.0 an implementation answers as this specification says only
where no key is given a number or a boolean in one place, a pattern or a
query, and its text in another, and none is given `NaN` or an infinity.

patrun 7.3.0 reads `*` as an exact value: the pattern `{a:'*'}` matches
only a query whose `a` it reads as the text `*`. With its `gex` option it
reads `*` as a glob, which also matches a value that is an object, and the
definition gives such a value no place in a query.

What is safe to rely on in 7.3.0, for exact values, where each key of a
pattern and of the query holds a string, a number other than `NaN` and the
infinities, or a boolean, and no key is given a number or a boolean in one
place and its text in another:

- **The yes or no answer.** `find` returned a value whenever some pattern
  matched, and never otherwise.
- **All matches.** `find(query, false, true)` returned the value of every
  matching pattern.

The single value from `find`, and the star, need patrun 8.0.0 or later.
The two cases, and the first three rows on a value's type, are proved with
the definition's answers in `SenecaAccess/EntityExamples.lean`.

A key with a mark is a key like any other to patrun. The found-value
cases of `SenecaAccess/EntityExamples.lean` that use `@id`, `@org` and
`%member` get the definition's answers on each npm release named here and
on the Go module 0.6.0, as run on 2026-12-09. The one exception is the
case with a key order, which needs patrun 8.0.0 or later: 7.3.0 has no
`order` option, and finds the other pattern.

patrun 10.0.0 changes how a router is called, and no answer in the cases
checked here:

- **`find` takes the query alone.** The two flags that each earlier
  release took after the query are removed, and a flag that is set throws
  a `TypeError`. What `find(query, false, true)` gave, the data of every
  matching pattern, is `collect(query)`, which patrun has from 9.0.0.
- **`matches(query)` is new.** It gives each matching pattern with its
  data, the most specific first, as the definition's `matches` does
  (`Patrun.Router.matches`).
- **`add` needs data.** It throws a `TypeError` for a pattern given with
  no data, which each earlier release named here took. A router that
  holds a permission gives each pattern some data, as
  `Permission.toRouter` gives `()`.
- **`remove` answers whether the pattern held data** (`Patrun.Remove`,
  `Patrun.Router.held`). Each earlier release named here answered nothing.

patrun 11.0.0 keeps the type of a value, as the Go module does from 0.6.0.
It changes the answers of the second table above, and no other answer in
the cases checked here. The patterns that `list` and `matches` give hold
each value in its type, where 10.0.0 gave each as a string.
