# The core engine and other permission models

What the pattern-set core can express, what a policy adds to it, where
both stop, and how they compare with the usual families of permission
system. Names in `code` are definitions and theorems in the Lean spec.

## The core in one paragraph

A decision starts from a set of facts: key and value pairs gathered from
the context of the operation, the actor, and (for entities) the entity as
loaded from the store. A permission is a list of patterns, and each pattern
asks for some keys to have exact values. The facts are permitted when at
least one pattern is within them. Nothing else is consulted.

In logical terms a permission is a positive formula in disjunctive normal
form over tests of the shape `key = value`. Three properties follow, and
they explain everything below.

- **Allow only.** There is no way to refuse. Adding a pattern can only
  permit more (`Permission.Permits.mono`).
- **Monotone in the facts.** What is permitted stays permitted when facts
  are added (`Permission.Permits.extend`).
- **Equality with a written value.** A test compares one fact with a value
  written in the pattern. It never compares two facts with each other.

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
  (`Policy.Allows.extend_of_not_excluded`). So a fact that is left out can
  escape an exclusion (`Policy.exception_exists`).
- **Still equality with a written value.** An exclusion tests facts the way
  a grant does.

Where an exclusion sits is how far it reaches. Inside one part of a merge,
it is that part's own: another role can still grant what this role
excludes. Around the whole merge, it applies to every part
(`Policy.allows_excluding_union`).

## Comparison

| Model | It decides from | Here | What is missing |
| --- | --- | --- | --- |
| Access list, access matrix | (actor, record, right) entries | Direct. One pattern per record: `Permission.ofValues`, `Permission.permits_ofValues_iff` | Size grows with records times actors. "Who can reach this record?" means scanning every actor. |
| Capabilities | Tokens the actor holds | An actor's permission is a list of capabilities, each a pattern | Rules for handing a capability on or narrowing it. Administration is out of scope. |
| Role-based (flat) | Actor to roles, role to permissions | Direct. The merge of the roles' policies: `Policy.ofRoles`, `Policy.ofRoles_allows_iff`. When roles only grant, the union of their permissions: `Permission.permits_flatMap` | Nothing, for the decision itself. Which roles an actor holds is worked out beforehand. |
| Role-based with a hierarchy | Roles inherit from roles | Outside the spec. Work out the full list of roles first, then merge | The inheritance rule lives in whatever works out the roles. |
| Role constraints (separation of duty) | Roles that must not be held or used together | Not expressible in general | Roles are not facts, so no exclusion tests them. "Not the actor's own request" relates two facts. It can be said for one actor at a time, with an exclusion that names them. |
| Attribute-based | Conditions on attributes of actor, resource, action and environment | The same idea, restricted. Facts are the attributes, the only condition is `key = value`, and conditions combine by merging and excluding | Comparisons and ranges, "list contains", comparing two attributes. |
| Relationship-based (Zanzibar) | A graph of relationships, with rules that follow it recursively | One step only, when the relationship is a field on the entity (`folder: a`) | Following a chain of relationships. A change in a relationship does not reach the permission unless something rewrites it. |
| Levels (no read up) | An order on clearance and classification | By listing: one pattern for each allowed pair of levels | No test for "at least". The listing grows with the square of the number of levels. |
| Allow and deny rules | Both kinds of rule, with a precedence | Direct, in a policy. Deny wins: an exclusion around the grants. First match wins: `Policy.ofRules`, `Policy.ofRules_allows_iff` | A third answer. The answer is yes or no, so "not applicable" is the same as no. |

## The limits, stated as theorems

- **A permission has no exceptions** (`Permission.no_exception`). If some
  facts are permitted, no added fact can make them refused. "Every note in
  the folder except this one" takes a policy
  (`Policy.allows_excluding_ofValues_iff`).
- **Absence cannot be required** (`Permission.no_permission_requires_absence`,
  `Policy.no_policy_requires_absence`). No permission permits exactly the
  facts that lack a given key. A policy can rule out the values it lists.
  When there is no end of possible values, one it does not list gets
  through.
- **Two facts cannot be related** (`Policy.no_policy_relates_two_keys`). No
  policy says "`owner` equals `actor`" for every value. It takes one
  pattern per value, and exclusions do not change that.

The last two rest on one fact: a policy cannot tell unfamiliar values apart
(`Policy.allows_iff_allows_empty`). Facts whose values no pattern mentions
get the answer the empty facts get.

Three consequences for design:

- **"The entity is the actor's own"** needs either a pattern written for
  each actor with their own value in it (`owner: alice` in alice's
  permission), or a fact worked out when the facts are gathered
  (`owner_is_actor: yes`).
- **A key has one value.** Facts are a map. An actor with several roles, or
  an entity field holding a list, cannot be a single fact. Roles are
  handled by merging and not by a `role` fact.
- **A grant fails closed, and an exclusion fails open.** When a fact is
  missing, a grant that asks for it does not match, and access is refused.
  An exclusion that tests it does not match either, and access stays. Where
  a fact may be missing, ask for the safe value in the grant
  (`private: no`) rather than excluding the unsafe one (`private: yes`).

## Zanzibar in particular

Neither system contains the other.

- Changing who belongs to a group changes Zanzibar's answers. It cannot
  change an answer here unless something rewrites the actor's permission.
- Changing a field of an entity changes answers here. It cannot change
  Zanzibar's, which never looks at the content of an object.

Each can imitate the other only by working answers out in advance. Any
snapshot of Zanzibar can be flattened into one `id` pattern per actor and
record, but one change of membership may then touch many permissions. The
other way round, field values have to be mirrored as relationships.

What the core has that Zanzibar finds hard: a policy is already a filter,
so listing what an actor may read needs nothing extra
(`Policy.mem_visible_iff`).

## Entities

Entity fields are known only after loading, so the check comes after the
load. Values a caller writes in a message are never taken as facts about a
stored entity.

| Operation | What is checked (`Policy.AllowsOperation`) |
| --- | --- |
| load | the stored entity |
| remove | the stored entity |
| create | the entity to be written |
| update | the stored entity and the entity to be written, both |
| list | the read check on each entity returned (`Policy.visible`) |

Checking both sides of an update refuses two things: writing permitted
values over someone else's entity, and moving an entity out of the actor's
own reach.

An exclusion holds on both sides of an update as well
(`Policy.not_allowsOperation_update_of_excluded`). An actor can neither
change an excluded entity into one they may keep, nor turn an entity into
an excluded one. An excluded entity is never listed
(`Policy.not_mem_visible_of_excluded`).

Not covered: permissions on individual fields, and what happens when the
context, the actor and the entity use the same key. For the second,
`Facts.collect` takes the context's value first, then the actor's. A clash
can stand in for a field a grant asks for, and can hide a field an
exclusion tests. `SenecaAccess/EntityExamples.lean` has an example.

## The found value

A pattern can carry data, as in patrun, and one of the matching patterns is
the one found (`Allowances.find?`). The rule is patrun's intended rule.

- The pattern with the most keys wins (`Allowances.size_le_of_find?`).
- Alphabetical order of the keys only breaks ties
  (`Allowances.not_keys_lt_of_find?`).
- Two different matching patterns are never level
  (`Pattern.eq_of_not_outranks`), so the result does not depend on the
  order patterns were added in (`Allowances.find?_pattern_eq`).
- The found value never changes the yes or no answer
  (`Allowances.find?_isSome_iff`).

One thing the found value cannot do: a patrun holds one value per pattern.
If two sources grant the same pattern, only the value added last is kept.

The found value is not used to refuse. A refusal carried as data would
depend on which match is found. An exclusion is a set of patterns in the
policy instead, and its answer does not depend on which pattern is found.

### patrun 7.3.0 does not follow this rule yet

Checked against patrun 7.3.0 with literal values. It walks keys in
alphabetical order, takes the first key that matches, and goes back to try
another key only if it has found no value at all.

| Stored patterns | Facts | Rule | patrun 7.3.0 |
| --- | --- | --- | --- |
| `{a:1}`=A, `{b:1,c:1}`=BC | `{a:1,b:1,c:1}` | BC | A |
| `{}`=ROOT, `{c:1}`=C, `{a:1,b:1}`=AB | `{a:1,c:1}` | C | ROOT |

In the second row a pattern that does not match changes which matching
pattern is returned.

What is safe to rely on in 7.3.0:

- **The yes or no answer.** `find` returned a value whenever some pattern
  matched, and never otherwise.
- **All matches.** `find(facts, false, true)` returned the value of every
  matching pattern.

So an implementation on patrun 7.3.0 should decide with either of those,
and should not use the single value from `find` where its meaning matters.
The same cases are proved with the intended answers in
`SenecaAccess/EntityExamples.lean`.
