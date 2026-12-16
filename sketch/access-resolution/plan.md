# Plan: resolving access quickly, and keeping to the specification

This is a working paper. It plans, in words, how the Lean specification
under [spec/](../../spec/README.md) is extended. It holds no Lean, and
nothing in it is adopted until the maintainer rules on it. Where it proposes
something the maintainer did not state, it says "proposed", and the open
points are gathered in [README.md](README.md#questions-for-the-maintainer).

The maintainer ruled on 2026-12-11, 2026-12-12, 2026-12-14, 2026-12-15 and
2026-12-16 on twenty-two of this plan's questions, one of them in part, on
thirty-two that the working papers add, on sixteen points that the first two
steps of the Lean raised, and on six readings that the Lean's part on writes
had made on its own. [Section 1](#1-what-was-set-out) gives the rulings as
statements 15 to 82. What a statement rules is adopted, and this page says
"ruled" with the statement's number where it is brought in line. Where a
passage still says "proposed" of something that a statement rules, the
statement stands. Two rulings went against what this page proposed: the core
is not changed (statement 16), and a message that names no entity is asked
by the rule itself (statement 27). Two statements take the place of earlier
ones: statement 55 that of statement 38, and statement 56 that of statement
32.

The maintainer replied on 2026-12-10 with more detail, and kept the
questions open. Five pages take up the reply:
[interception.md](interception.md) on a check that waits,
[contexts.md](contexts.md) on operation contexts that add policies, with its
cases in [use-cases.md](use-cases.md), [loading.md](loading.md) on how a
policy is loaded and built, and [dynamodb.md](dynamodb.md) on lists by key.
This page is brought in line with them, and points to each where it has the
detail.

## 1. What was set out

The maintainer's request of 2026-12-10 says the following. The numbers are
used through the rest of this paper.

1. **The plain check is the fallback.** A basic implementation checks each
   message and each entity against a policy. That is too slow, so an
   implementation uses optimisations, and the Lean specification is used to
   keep them in parity with it at all times.
2. **Interception.** The plugin sees each message through Seneca's internal
   mechanisms, and not by wrapping an action or by a prior.
3. **Identification travels, the policy does not.** The meta data of a
   message says who is acting. The policy is found from that, from a cache
   or from the store, and is prepared by loading its permissions into a
   patrun instance.
4. **Entities.** The fields of an entity enter the check, so the entity is
   loaded as needed. One entity is cheap and may be cached.
5. **Lists.** A list selects the smallest superset of entities from the
   store, and each entity it returns is still checked.
6. **Actors.** A policy is owned by an actor. An actor has a kind and an id.
   Only the kind `user` is assumed, and the other kinds, such as an
   organisation, a group or a role, are configuration.
7. **Membership.** Actors can be members of other actors, and a member also
   gets the policy of what it is a member of. The union of the policies of
   the actor context is the policy that applies.
8. **The operation context.** It holds the current actors of a message, with
   one of each kind at most. An entity can be worked with only where it is
   owned by those actors.
9. **Ownership fields.** A field named for a kind, such as `user_id` or
   `org_id`, says which actor owns an entity. Not every kind appears on an
   entity, or in a context. These fields never give a permission.
10. **More is needed.** The operation context narrows a query, but not
    enough, and further optimisations are wanted.

The maintainer's reply of the same day added four statements.

11. **The check waits.** Loading a policy waits on a store, so the plugin
    has to be able to hold a message while it waits.
12. **Operation contexts add policies.** Use cases are to show how.
13. **Loading and building.** How a policy is loaded and built is to be set
    out in detail, within the framework of the Lean specification.
14. **DynamoDB.** The plan has to run on DynamoDB, with lists answered from
    indexes at low cost, and with no scan of a table.

The maintainer's rulings of 2026-12-11 added thirteen. Each answers a
question of [README.md](README.md#questions-for-the-maintainer).

15. **The scope rule.** A policy holds only inside the scope of the actor
    that owns it: that actor's own kind and id, and the ownership fields of
    its record. An entity is placed by its own ownership fields, and a
    message that names no entity by the completed context.
16. **The core is not changed to wait.** The plugin works alone. It checks
    from memory, loads policies at the gateway, and diverts a message where
    the memory is cold. A `direct$` message is refused when its policy is
    not in memory.
17. **Lists by key.** On a store that reads by key, a list that cannot be
    planned as Queries on declared keys is refused before anything is read.
    Each request reads within a budget and returns a cursor. A page may be
    short or empty without being the end. The end of a list is a reply with
    no cursor, and a number of rows to skip is refused.
18. **A change takes effect at the next request.** The gateway stamps each
    request with the version of the user's reach and one policy number, and
    a kept copy is used only where it is as new as the stamp. The later
    messages of one request use the numbers read at its start. A kept copy
    is read again after a minute, whatever the numbers say.
19. **Bounds.** A request must also be allowed by every bound that applies
    to it: the bound of a place, of a user and of a credential. The bound of
    a credential is stated with the condition under which it holds.
    Statement 43 says how that condition is kept, and statement 44 whom a
    bound of a place binds.
20. **No stored pattern tests the context.** A stored pattern names no
    system value of a kind, such as `$org`. The pairs that test one are
    added only when a policy is built for its owner's scope, and a policy
    whose pattern names one is refused when it is defined.
21. **Within.** Being within the context is a rule of its own. An entity is
    within the context when, for each kind that the completed context gives
    and the kind of entity is configured to carry, its ownership field
    equals that id. A field with no value is not a match, and a kind that
    the context does not give puts no condition.
22. **The acting user** is identified apart from the context. A context
    names the kind `user` only where the work is on that user's own
    entities. For a message that names no entity, where the context names no
    user, the acting user is the user of the context.
23. **Roles.** A role is an actor like any other. It lies in its
    organisation by the `org_id` of its own record, and not by membership.
    Membership is followed through any number of steps. No flag passes every
    check.
24. **No identification.** A message with none is the system's own where it
    began in this process, and is checked against a policy that the
    configuration gives the system. One that arrived from outside is
    refused.
25. **The context is checked for consistency alone.** The gateway sets it
    from what the client names. Each service completes it from the records
    of the actors it names, and checks only that those records agree. One
    that fails is answered as the context that names its user alone, and is
    not refused.
26. **A pattern gives each key once.** A policy with a pattern that gives
    one key twice is refused when it is defined.
27. **A message that names no entity** is asked by the rule on the message.
    The policy is asked about the message, the system values and the actor's
    record by the rule itself, and a fact that is missing is not counted as
    met in an exclusion.

Four more rulings followed on the same day. They answer the questions that
the first step of the Lean waited on.

28. **A group with no scope** is held where the actor that led to it is
    held. The user hands on the empty scope, and not its own, so a group
    that the user joins directly is held everywhere. An actor reached by two
    paths can be held in two scopes.
29. **Chosen kinds.** There is a kind that no entity carries and a context
    may name, as for a role that must be switched on before it holds. A
    chosen role holds only while the context names it, and adds to the
    others in force.
30. **An open value.** A stored pattern may leave a value open for the
    acting user's id, and for that id alone. Building fills it, so the
    policy that is asked holds plain values.
31. **The kind `user` stays off what an organisation owns.** An entity that
    an organisation owns holds its author or assignee in a plain field, and
    a role of the organisation grants "the acting user's own" by an open
    value on that field. A user's own policy reaches only what that user
    alone owns.

Three more followed as the first step of the Lean was planned, and one
ruling was confirmed.

32. **The text `*` as a user's id.** A policy that has an open value is not
    built for a user whose id is the text `*`. A pattern reads that text as
    the star, so the filled pattern would grant what every user owns.
    Building gives an error, and the actor holds no policy for that user. A
    policy with no open value is built as for any user. Statement 56 has
    since taken the place of this one.
33. **A stored policy that cannot be defined when it is loaded** leaves its
    actor with no policy. The request goes on with the other policies in
    force, and the error is reported to the operator. A bound that cannot be
    defined refuses instead.
34. **The Lean is done in the nine steps of section 8, in that order.** A
    large step may be split into several pull requests, each with its own
    independent review. Step 1 is done as three.

The maintainer also confirmed how statement 27 is read: the actor's record
is among the facts of a message that names no entity.

Four more followed on 2026-12-11, on points that the rest of the first
step and the second step rest on.

35. **A record that lacks a required ownership field** counts as no record.
    The configuration says which ownership fields the record of each kind
    of actor must carry. An actor whose record lacks one is in no reach:
    its policy is held nowhere, and nothing is reached through it.
36. **The kept copy of a reach** holds memberships alone. It lists the
    memberships of the actors that the user reaches, and nothing of any
    record. The scope and the policy of each actor are read from the
    actors' records.
37. **An entity carries every kind of where it lies.** On each save the
    plugin fills the ownership fields from the records of the actors that
    they name. It refuses the save where they disagree, where an actor that
    they name has no record, or where the kind of entity has no field for a
    kind that they give.
38. **A message's own ids repeat the context.** A key of a message that
    names no entity, where the configuration names it as an ownership
    field, must equal the id that the completed context gives its kind. A
    key for a kind that the completed context does not give is refused.
    Statement 55 has since taken the place of this one.

Four more followed on 2026-12-12, each the choice that the papers proposed.

39. **A create is filled, and then checked.** The plugin fills each empty
    ownership field of a new entity from the completed context, and the
    entity as it will be stored is the one checked. A value that the client
    gives is kept, and must still lie within the context. `user_id` is
    filled from the acting user only where the kind of entity is configured
    to say so.
40. **A pinned field.** A granted pattern may name a field that building
    also pins. Where its value agrees with the pin, nothing is added. Where
    it differs, the pattern is left out of that form, so no pattern gives a
    key twice.
41. **A membership** is an entity that carries the ownership fields of the
    actor that gains the member, and its write is checked there. A group
    with no scope carries nothing, so only a policy that is held everywhere
    adds to it or creates it.
42. **Stored policies are an organisation's own, and what decides the
    access of others is set from above.** A stored policy is an entity that
    carries the ownership fields of the organisation that wrote it, or
    none. The record of an actor may name only a policy whose fields its
    own scope gives, or one that carries none. The policy and the bound of
    an organisation, a project or a user are named from above.

Four more followed later on 2026-12-12. Three settle what was still to
settle of the questions on bounds and on stored policies, and one confirms
three readings.

43. **The bound of a credential is kept by a list in the configuration.**
    The configuration names the kinds of entity that no request made with a
    bounded credential may create or change, whatever its bound says:
    credentials and what leads to one, stored policies, and whatever starts
    a message later. That covers the saves that an action makes for the
    request as well.
44. **Whom the bound of a place binds.** It binds support staff as it binds
    any user. The system's own messages are checked against the policy that
    the configuration gives the system (statement 24), and against no
    bound.
45. **Messages that are not confined to their context.** A list in the
    configuration names the messages for which only a policy that is held
    everywhere is in force. No role of an organisation can be granted one,
    whatever its stored policy says.
46. **Three readings, confirmed.** A message that names no entity is
    refused where a key which is named as an ownership field differs from
    the completed context (statement 38). The record of an organisation, a
    project or a user is created from above, and each write that creates
    it, or that names its policy or its bound, is checked with the record
    placed by its other ownership fields alone (statement 42). And the
    setting that fills `user_id` from the acting user is for the kinds of
    entity that a user alone owns (statement 39). Statement 55 has since
    taken the place of the first of the three.

Eight more followed on 2026-12-14, each the choice that was put forward
with its question. Two settle points that earlier rulings had left, and six
answer questions of this plan and of dynamodb.md.

47. **An exclusion may leave a value open**, as a grant may (statement 30).
    "Any expense but the acting user's own" is then written once for every
    user. One hazard is recorded with it. Where a policy is built with the
    id as a number and the entities hold it as a text, the exclusion does
    not apply, and more is allowed. So the calling code builds with the id
    in the form in which the entities hold it.
48. **Which policy the record of an organisation, a project or a user may
    name.** The policy, and the bound, that such a record names carry only
    the ownership fields that the record's other fields give (statement
    42). The bound of the organisation `o0` carries no field, and that of
    the project `p0` may carry `org_id: o0`. An organisation that wants one
    policy for all its members gives it to a role.
49. **Each store declares what it can test**: "one of", "or" and "not". For
    a store that cannot make a test, the condition is made weaker, which is
    still sound, and the plain check runs on what is read. A store that
    reads by key declares its keys and indexes, with the attributes that
    each requires, and may refuse a request that none of them serves.
50. **Parity is stated for a store in which every entity is well named.**
    The plugin checks the names of an entity on every save. An entity that
    was written before the plugin was installed, or behind its back, is
    outside what is proved.
51. **A filtered read is allowed within the budget of the request**, on a
    store that reads by key. The budget is a number of read units and a
    largest number of Queries, both set in the configuration. A filter that
    reads much gives short pages, and a list whose page spends a whole
    budget and cannot move its place on is refused.
52. **A record passed once for a whole list.** The application may pass a
    record once for the request, where it would pass that same record with
    every entity of the list. The theorem takes that as a hypothesis. A
    pair on the record then counts as known before the store is read.
53. **Helper fields are written where the configuration declares them**,
    for a kind of entity, under names that the plugin reserves. On DynamoDB
    a helper is one string or number with an index of its own. A helper
    serves no list until every stored entity has been checked to carry it,
    and helpers stand for the patterns of grants alone.
54. **A declared condition for a derived value.** The application may
    declare a condition that holds whenever a derived value has a given
    value, and may say "exactly when". The theorem takes the declaration as
    a hypothesis, and the application's tests carry it. The final check
    still runs on every entity that is read. A count that is taken in the
    store rests on the declaration alone.

Sixteen more followed on 2026-12-15, each the choice that was put forward
with its question. Fourteen settle points that the second step of the Lean
raised, and two answer questions of this plan. The Lean already has four as
they are ruled: statements 57, 59, 60 and 61. Four change what it states,
and it has them: statements 55, 56, 58 and 63. Six are for its part on
writes, and that part has the rule of each of them: statements 62, 64, 65,
66, 67 and 68. Section 8 says under which conditions it proves what
statements 62 and 68 say follows, and what it reads beyond the words of
statements 65 and 66. Two are for step 7, which has them: statements 69
and 70.

55. **A message's own ids are compared with the context as it was sent.** A
    key of a message that names no entity, where the configuration names it
    as an ownership field, must equal the id that the context names for its
    kind as it was sent, or the acting user's id for the user's field where
    the context names no user. A key for a kind that the sent context does
    not name is refused. No answer then shows what a record holds. This
    takes the place of statement 38, which compared the key with the
    completed context: a user who may send some message learnt from the
    answers where a project lies. The Lean has since shown three cases in
    which an answer still shows what a record holds. Section 8 lists them.
56. **An actor whose id is the text `*` is no actor.** An actor whose id is
    that text, a user among them, or whose record gives a kind that text as
    its id, counts as having no record. It is in no reach, nothing is
    reached through it, and such a user is allowed nothing. The plugin
    refuses to save such a record. This takes the place of statement 32: no
    policy is built for such a user.
57. **The user that a record gives is the user of the context.** Take a
    message that names no entity, in a context that names a project and no
    user, where the record of the project carries a user. The completed
    context gives that user, and the acting user is not added. Each kind
    keeps one id. The acting user's own policy is then out of force for the
    message, as it is in a context that names another user.
58. **A context that names a plain kind is not consistent.** A plain kind
    is one that is neither carried nor chosen, such as a role or a group. A
    context that names one is answered as every context that does not hold
    together is: as the context that names its user alone.
59. **The guard list holds for a request on an entity as well.** A message
    on the list of statement 45 is guarded whether or not it names an
    entity. For a request on an entity, only the policy of an actor that is
    held everywhere is asked, and "within" and the bounds still apply.
60. **A remove is a write, for a bounded credential.** No request made with
    a bounded credential may create, change or remove an entity of a kind
    on the list of statement 43. Loads are not barred.
61. **The system's own request is the check of the system policy alone.**
    It reads no context, no "within", no guard list and no bound. What the
    system may do is what its policy grants, wherever the entity lies.
62. **The record of an organisation, a project or a user is removed from
    above**, as it is created (statement 46). The remove is checked with
    the record placed by its other ownership fields alone. A role of the
    organisation removes a project, and only a policy that is held
    everywhere removes an organisation or a user. No user's own policy
    removes the user's record.
63. **The bound of every place that an entity names applies, and of every
    place above those.** That is the bound of each place that the entity
    names, and of each place that the records of those places give. An
    entity that is untrue to where it lies is then bound at least as much
    as a true one. No more records are read than a true entity needs.
64. **A record may name only a policy that is stored.** The save of a
    record that names a policy, or a bound, under which nothing is stored
    is refused.
65. **The policy that a record names is tested again at each read.** A
    record that names a policy which its fields from above do not give
    holds no policy, and a bound so named refuses. The stored policy is
    read to be built in any case, so the test reads nothing more.
66. **The system's own save is filled and checked.** It is filled from the
    records as any save is, and from its context where it has one, and is
    refused where what would be stored is not complete. The system policy
    alone decides whether it is allowed. Every entity that is saved through
    the plugin is then true to where it lies, which the bound of a place
    rests on.
67. **A membership carries the whole scope of the actor that gains the
    member** (statement 41). The membership of the project `website`
    carries the organisation and the project, and the membership of `acme`
    carries `org_id: acme`. So a role of the project that may save
    memberships there adds a member to the project, and a role of the
    organisation adds one to the organisation. A user's own policy, where
    it grants that save, adds a member to the user.
68. **The record of a project or a user is moved from above, at both
    ends.** An update that changes an ownership field of such a record is
    checked with the record placed by its other ownership fields alone,
    where it lies and where it will lie. A policy that is held above it in
    the old organisation, and one in the new, must allow it. What lies in
    the project is left for the application.
69. **A limit means the first entities, in the order asked for, that the
    user may load.** A count counts only those, and the store counts only
    where its condition is exact. On every store a page goes on from a
    cursor, and a number of rows to skip is refused. A load by a query, and
    a remove of one match, take the first entity that the user may load or
    remove.
70. **A remove of every match removes what passes.** It becomes a read of
    the matches, a check of each as a remove, and a remove of each that
    passes. The others are left as they are. The caller is not told of
    them, as a list shows only what the user may load.

Twelve more followed on 2026-12-16, each the choice that was put forward
with its question. Six answer questions of loading.md and dynamodb.md on how
a plugin and a store are built: statements 71 to 76. The Lean states none of
them as a rule. Where a step speaks of what one of them settles, it takes a
hypothesis, however a plugin meets it: step 8 takes the order of writing and
reading of loading.md section 5, which statements 73 to 75 bear on. Six
settle readings that the Lean's part on writes had made on its own:
statements 77 to 82. The Lean already states each as it is ruled.

71. **An attribute may be required of every entity of a kind.** The
    configuration may declare an attribute required for a kind of entity,
    and the plugin refuses a save that lacks it. An index whose key holds
    the attribute can then serve a list that does not test it. The attribute
    counts for a plan only once every stored item has been checked to carry
    it.
72. **The cursor of a list is sealed, and tied to its request.** It is
    encrypted under a key of the service, and tied to the user's id and to a
    digest of the query and of the plan. A cursor that does not fit the
    request it comes back with is refused, and the caller starts the list
    again. A caller learns no key from it, and a change of policy between
    two pages cannot point a place into another plan.
73. **A version of a stored policy is fixed once it is written.** A change
    writes a new version and moves the head of the policy. A prepared policy
    that is kept under the policy's id and version is then never out of
    date, and only the head has to be known to be current.
74. **The plugin writes the kept copy of a user's reach**, in its own
    actions that write a membership, so that the application cannot forget.
    The actions that write an actor's record raise the policy number in the
    same way. A change of membership is recorded before it starts, so that
    another process finishes one that stops part way.
75. **The policy number is one number**, for the installation, kept in
    several copies where the rate of requests needs it. A change anywhere
    makes every service read again the heads and the records that it keeps.
76. **A list may be as out of date as the index that it is read from.** A
    list is as fresh as its index, and parity is stated against what the
    index shows. A setting, for a kind of entity that needs it, reads each
    item again from the table before it is checked, at one read unit more
    for each item.
77. **The system's own save keeps the conditions on what is stored that a
    user's save has.** What may be stored is the same for every save. So the
    system's own save is refused of a record that names a policy which is
    not stored or does not lie above the record, of the record of no actor,
    and of an update that would store an entity under the id of another. The
    system policy decides who may save, in the place of the rule, the guard
    list and the bounds.
78. **Only a new entity is filled from the context.** An update is placed by
    the ownership fields that it sends and by the records, and its context
    places nothing, for a user and for the system alike.
79. **The context of the system's own save only fills.** A value that the
    system gives is kept, and the context fills the empty ownership fields
    alone. What would be stored must still be complete. In the context of
    one project, the system can so create an issue of another project of the
    same organisation.
80. **The system's own save may store a new entity that names no actor.**
    Such an entity is complete, since no record is asked of it. With no
    context, or in a context that does not hold together and names no user,
    nothing is filled from the context, and the entity is stored as it was
    sent where the system policy allows the save. An entity that names no
    actor lies nowhere, and is true to that. The system's code decides where
    what it makes belongs.
81. **No acting user fills the system's new entity, and a save with no
    context has the empty context.** The system's own request carries no
    acting user. A kind of entity that is filled with the acting user in a
    user's save is filled with a user only where the completed context gives
    one. A save with no context is filled as with the empty context, from
    the records alone.
82. **A bound that a record names, and that is not stored, refuses at a
    read.** A record that was written before the plugin was installed, or
    whose stored bound was removed since, can name such a bound. It is the
    policy that grants nothing, as a stored bound that cannot be built is.
    Every request to which the bound applies is refused until the record
    names a stored bound, or none.

## 2. What the specification has today

- A policy grants permissions, merges and excludes (`Policy.grant`,
  `Policy.union`, `Policy.excluding`, `Policy.merge`), and answers yes or no
  for a query (`Policy.Allows`).
- A query is gathered from the message, the system values, the actor's
  record, the entity's fields, the records passed with the entity and the
  derived values (`gather`, `Policy.check`).
- An entity operation is a load, a remove, a create or an update
  (`EntityOperation`, `Policy.AllowsOperation`).
- A list is the entities the store returned, each checked as a load
  (`Policy.visible`, `Policy.mem_visible_iff_load`).
- A message that names no entity is asked by the rule itself, about the
  message, the system values and the actor's record (`Policy.AllowsMessage`,
  `Policy.checkMessage`). It was added on 2026-12-11, as statement 27 rules.
- A policy is defined only where each of its patterns gives each key once
  (`Policy.define`), as statement 26 rules. A stored policy is a list of
  clauses that may leave the acting user's id open, and it is built for a
  user (`StoredPolicy`, `StoredPolicy.build`), as statements 30 and 32
  rule. Both are parts of the first step of section 8.
- A policy that can be defined is asked of patrun routers, and answers as
  the rule and the entity check do (`Policy.allows_iff_find`,
  `Policy.allows_iff_collect`,
  `StoredPolicy.allows_iff_collect_of_build`). It is the first faster
  method of section 6 that the specification states, and a part of the
  first step of section 8.
- Actors, memberships and the reach of a user are stated, with the scope
  that each actor of a reach is held in, the policy that each actor owns
  and the policy that applies (`Directory.reach`, `Directory.HeldIn`,
  `Policy.ownedBy`, `Directory.applies`), as statements 23, 28, 33, 35
  and 36 rule. A kept copy of a reach is the second faster method that
  the specification states (`Directory.Covers`, `Directory.Faithful`).
  They are the last part of the first step of section 8.
- The operation context is stated, with the policies in force for a
  request (`Directory.completed`, `Kinds.LiesIn`, `Kinds.Within`,
  `Directory.InForce`, `Directory.AllowsOperationIn`,
  `Directory.visibleIn`, `Directory.AllowsMessageIn`), as statements 15,
  21, 22, 25, 29 and 38 rule. It is the first part of the second step of
  section 8.
- Where a request is, is written as system values, one for each kind of
  actor (`Kinds.Placed`, `Kinds.placeValues`), and no stored pattern tests
  one: a policy that names one is refused when it is defined
  (`Policy.defineIn`), as statement 20 rules. The pinned policy is stated
  in its two forms (`Policy.pinnedEntity`, `Policy.pinnedMessage`), with a
  pinned field as statement 40 rules, and the rule for a request in a
  context is proved to be what the check of one policy answers for the
  pinned policy of a reach (`Directory.allowsEntityIn_iff_pinnedEntity`,
  `Directory.allowsOperationIn_iff_pinnedEntity`,
  `Directory.visibleIn_eq_pinnedEntity`,
  `Directory.allowsMessageIn_iff_pinnedMessage`), under the conditions
  that contexts.md section 6 names. With its guard it answers as the rule
  does whatever the scopes of the reach hold
  (`Directory.allowsEntityPinned_iff`,
  `Directory.allowsMessagePinned_iff`). It is the third faster
  method that the specification states, and the second part of the second
  step of section 8.
- Bounds are stated, of a place, a user and a credential, with the two
  lists of the configuration and the system's own request
  (`Directory.AllowsOperationBounded`, `Directory.visibleBounded`,
  `Directory.AllowsMessageBounded`, `Directory.AllowsOperationFrom`), as
  statements 19, 24, 43, 44 and 45 rule. They are the third part of the
  second step of section 8.
- A save is stated: what it stores, and how it is checked
  (`Directory.toStore`, `Directory.Complete`, `EntityKind.placedFor`,
  `Kinds.NamedFromAbove`, `Directory.AllowsSave`,
  `Directory.AllowsMembershipSave`), as statements 37, 39, 41, 42, 46, 48,
  62, 64, 67 and 68 rule. It is the last part of the second step of
  section 8.
- What an answer reads is stated. The rule reads a query only at the keys
  that the policy names, and the entity check reads an entity at the
  fields that the policy names and at which records were passed
  (`Policy.allows_congr_keys`, `Policy.allowsEntity_congr_entity`). A
  request in a context reads the ownership fields as well
  (`Directory.allowsEntityIn_congr_entity`,
  `Directory.allowsEntityBounded_congr_entity`). An entity that is cut
  down to those keys gets the same answer (`Policy.allowsEntity_onlyKeys`,
  `Directory.allowsEntityBounded_onlyKeys`), which is the fourth faster
  method that the specification states: a partial read. The check of a
  save reads more of the stored entity, and with those keys kept an
  update gets the same answer too
  (`Directory.allowsSave_update_onlyKeys`). The remove of a record is
  placed from above, and reads the ownership fields of the kind so placed
  (`Directory.allowsOperationPlaced_remove_onlyKeys`). It is the third
  step of section 8. Caches rest on it too.
- The store and conditions are stated: a condition of one entity, sound and
  exact, what a store declares that it can test, the condition that it is
  sent, and its contract (`Condition`, `Condition.Sound`, `Abilities`,
  `Store.sent`, `Store.Keeps`). Statement 49 rules that a store declares
  what it can test, and that a condition is made weaker for a store that
  cannot make a test. How it is made weaker, and the contract, are proposed.
  A sound condition of stored fields changes no list (`Store.filter_read`),
  and the condition of a context is sound
  (`Directory.sound_withinCondition`). For a store that reads by key,
  statement 17 rules that a list which cannot be planned on declared keys is
  refused before anything is read. The Lean plans one read by key for each
  clause, as dynamodb.md section 5 proposes, and refuses a list where a
  clause has no index that can serve it (`Keys.plan`, `Keys.list`). A list
  that is not refused is the plain check's list (`Keys.list_eq_some`). It is
  the fifth faster method that the specification states, and the fourth step
  of section 8.
- The policy's condition is stated: what is known of a request before the
  store is read, what each key reads then, the condition of a pattern and of
  a policy, and the condition of a request in a context (`Known`,
  `Known.factOf`, `Policy.condition`, `Directory.conditionIn`). Statement 52
  rules that a record which is passed once for the whole request counts as
  known, where that same record is passed with every entity. The Lean takes
  that as a hypothesis, of one entity (`Known.Of`). The condition is sound
  (`Policy.sound_condition`), and for a well formed policy it is of stored
  fields (`Policy.wellNamed_condition`). So it changes no list of entities
  of the request, under the conditions that `spec/README.md` gives with each
  theorem (`Policy.visible_read_condition`,
  `Directory.visibleIn_read_conditionIn`,
  `Directory.visibleBounded_read_conditionIn`). It is exact where no pattern
  that counts has an unread pair (`Policy.Covered`,
  `Policy.allowsEntity_iff_holds_condition`). For a policy whose granted
  patterns give each key once, and whose excluded patterns that bite are
  covered, every sound condition of stored fields is weaker than it
  (`Policy.weaker_condition_of_sound`,
  `Directory.weaker_conditionIn_of_sound`). That is the reading that section
  6 gives to "the smallest superset" of statement 5. Folded, the condition
  is `always`, `never` or a condition that is sent
  (`Condition.settled_simplify`). The first two give an answer before an
  entity is read (`Directory.not_allowsOperationIn_of_never`,
  `Directory.allowsOperationIn_iff_within_of_always`), which is the sixth
  faster method that the specification states. It is the fifth step of
  section 8.

What was absent when this plan was written is now stated: a rule for a
write, bounds, a theorem on what an answer reads of an entity's fields, the
store, and the policy's condition, which is what a store is sent for a
policy.

## 3. The model to add

### The request

- A **request** is a message with its identification: the acting user and
  the operation context. The core sets both from the meta data, as it sets a
  system value. No field of the message states them, so a sender cannot.
- The identification is ids only. The user's record, the memberships and the
  policies are found from it, and do not travel.
- A message may have no identification. Section 5 says what becomes of it.

### Actors, membership and the policy that applies

- An **actor** is a kind and an id. A kind is a name from the plugin's
  configuration, and `user` is always one. An id is a value.
- Each actor **owns** one policy. An actor with none owns the policy that
  grants nothing.
- **Membership** is a relation between actors that the application's records
  give: this actor is a member of that one.
- The **actor context** of a request is the acting user and every actor it
  reaches by membership. Ruled (statement 23): in any number of steps, so a
  user in a team of an organisation reaches the organisation. The later
  pages call it the **reach** of the user.
- The **policy that applies** is the merge of the policies those actors own.
  This is statement 7, and it is `Policy.merge` over the actor context. By
  statements 12 and 15, each of those policies holds only inside the scope
  of its owner, and [contexts.md](contexts.md) has the rule.
- Ruled (statement 23): a role is an actor like any other. "A guest of
  organisation o1" is membership of an actor that stands for the guests of
  o1, and that owns the guests' policy. That actor lies in o1 by the
  `org_id` of its own record, and not by being a member of o1. So what the
  guests hold, they hold in o1 alone.

To be proved, all from theorems the specification has:

- the order in which the actors are found, and an actor found twice, change
  no answer (`Policy.allows_merge`, `Policy.allows_union_comm`,
  `Policy.allows_union_self`);
- a new membership never takes access away (`Policy.Allows.union_left`,
  `Policy.mem_visible_mono`);
- the policy that applies can be defined where each owned policy can
  (`Policy.Definable.merge`).

The second point has a cost that must be said plainly. An exclusion sits
inside the policy of one actor. It cannot take away what the policy of
another actor grants. So nothing can be denied for everyone, as an
organisation that is suspended would want. That needs a rule of its own,
and statement 19 rules one in: the bound, which contexts.md section 7 sets
out.

### The operation context and ownership

- The **operation context** gives each kind one id at most. The core fills
  it from the identification of the request, as it fills a system value. A
  sender cannot state it.
- Each kind has an **ownership field**, by default the kind's name and
  `_id`. The configuration says, for each kind of entity, which ownership
  fields it carries (statement 21).
- Ruled (statement 25): the context is **completed** from the records of the
  actors it names. A context that names a project alone also gives the
  organisation that the project lies in. contexts.md section 2 has the
  definition.
- An entity is **within** an operation context when, for each kind that the
  completed context gives and the kind of entity carries, the field holds
  that id. Ruled (statement 21): a field with no value there is not a match.
- A kind that the completed context does not give puts no condition on the
  entity. That is what lets "all my issues over all projects" be asked: the
  context names the organisation and no project.

Ruled (statement 22): the acting user is identified apart from the operation
context. A context names the kind `user` only where the work is on the
user's own entities. Otherwise an administrator could work with nothing but
what the administrator owns. For a message that names no entity, where the
context names no user, the acting user is the user of the context. The
user's own policy is then in force for it.

Ruled (statement 21): being within the context is a condition of its own,
beside the policy. A request on an entity is allowed when the entity is
within the context **and** the policy allows it. So the ownership fields can
refuse and can never grant, which is statement 9. The theorem to prove is
that every request allowed in a context is allowed by the policy alone. A
policy may itself test an ownership field, as it may test any stored field.
Then it is the policy that allows.

Ruled (statement 37): on every save the plugin completes the ownership
fields from the records of the actors they name, and refuses the save where
they disagree, so that an entity carries the whole of where it lies
(contexts.md section 3). Ruled (statement 39): for a create, the entity as
it will be stored is the one checked, and the plugin first fills an empty
ownership field from the completed context. For an update, both the stored
and the updated entity are within the context, by the rule of statement 15,
so an update cannot move an entity out of a kind the context names.

The first draft of this plan merged every policy of the actor context in
every operation context, and left each policy to say where it holds, by a
pattern that names an id. Statements 12 and 15 replace that: a policy holds
only inside the scope of the actor that owns it. An entity says where it
lies by its ownership fields, and a message that names no entity is placed
by the completed context. The ids are added when a policy is built, so the
stored policy of a scoped actor needs none to say where it holds. For a
request on an entity they are pairs on the entity's ownership fields, or on
`id` where the entity is itself the record of an actor of the kind. For a
message that names no entity they are pairs on system values named for each
kind, such as `$org`, which the core writes from the completed context. The
id is a value there, and never part of a key. The rule relies on three
conditions, which contexts.md section 3 states: an entity carries the whole
of where it lies, a message's own ids repeat the context, and a stored
pattern does not test where the request is. All three are ruled (statements
37, 55 and 20). By statement 55 the ids repeat the context as it was sent,
where statement 38 had them repeat the completed context.

Ruled (statement 25), in place of a check of the context against membership:
a context is checked for consistency alone. It is consistent where every
actor it names has a record, and those records agree with it and with each
other, so a project it names lies in the organisation it names. By statement
58, a context that names a plain kind is not consistent either: the record
of each actor that it names has to give the actor itself, and a record gives
its actor only where the configuration names the actor's kind as carried or
chosen. A context that the user has no part in brings in no policy scoped to
it, and needs no other check. A context that is not consistent is not
refused. Its completed context gives the user alone. So a message in it lies
in no organisation and no project, its action is given none to work in, and
"within" reads the context as it was sent. A refusal would differ from the
answer that a context with no part for the user gets, and would tell a
sender where a project lies. The context is still a fact as well as a
filter: an action reads it to choose what to work on, and what it is given
is the completed context. contexts.md sections 2, 3 and 5 give the detail.

## 4. The plain check as a procedure

The plain check is the reference. Each faster method below is measured
against it.

- **A message.** Find the acting user and the operation context from the
  meta data, and complete the context from the records of the actors it
  names. Find the actor context, and the scope each actor is held in. Load
  the policy of each actor that is in force for the request, and merge them.
  Gather the facts. Ask the policy. [loading.md](loading.md) sets out these
  steps. Ruled (statement 27): a message that names no entity is asked by
  the rule itself (`Policy.Allows`), about the facts gathered from the
  message, the system values and the actor's record. The specification now
  defines that check (`Policy.AllowsMessage`). A pair of an exclusion
  whose fact is missing is then not met, where the check of an entity counts
  it as met. So an exclusion that tests a system value which the core did
  not fill does not apply, and the message passes. This plan had proposed
  the check of an entity with no entity (`Policy.check`), and the ruling
  went against it. Every bound that applies is asked as well (statement 19),
  in the same way.
- **One entity.** Do the same, and load the entity, the records the policy's
  exclusions test and the derived values. Refuse if the entity is not within
  the context. Otherwise ask the policy. The policies in force are found
  from the entity's own ownership fields.
- **A list.** Let the store return every entity that the application's query
  matches, each one whole, whatever fields the application asked for. Check
  each one as a load, as for one entity, with the policies in force for that
  entity. Return those that pass, trimmed to the fields that were asked for.
- **An error.** The check of an entity can also end in an error, where a
  name it is passed is broken. The plain check of a list gives that error
  where any entity the query matches has a broken name.

## 5. How a message reaches the check

The specification proves nothing about Seneca's internals. It can say what
the plugin needs of them, and [seneca-today.md](seneca-today.md) says what
they give now.

- **Where.** The core runs its inward tasks on every message that finds an
  action, and its outward tasks on every reply. The plugin adds a task to
  each. That is statement 2: no action is wrapped and no prior is added, so
  an action that is added later is covered too.
- **When.** The inward task runs once the core has settled the meta data,
  and before a subscriber or a log is shown the message. The method the core
  offers for adding a task puts it last, after the subscribers. The list
  itself can place a task by name. The change that
  [interception.md](interception.md) proposed would have let the method do
  so too, and it is not taken (statement 16).
- **Waiting.** The core runs these tasks without waiting, and a message
  whose task returns a promise fails. So a check that loads a policy or an
  entity cannot run there. This plan proposed that the core gain an inward
  step that may wait. interception.md reports a second reading of the core
  for any other way. It found six ways that wait today. Four wrap the action
  or the API under another name. One replaces a function inside the core's
  module. The sixth loads at the gateway, and covers only the requests that
  come through it. The change was tried on a copy of the core, in about 60
  lines, and the core's own tests still pass. Ruled (statement 16): the core
  does not take the change. The plugin checks against what is in memory,
  loads at the gateway, and diverts a message where the memory is cold. The
  divert wraps each message that it diverts, and rests on behaviour that the
  core does not promise to keep, as interception.md section 4 says. A
  `direct$` message cannot wait, and is refused when its policy is not in
  memory.
- **Refusing.** The task stops the message with an error, and the action
  does not run. Every failure of the check refuses. The task catches
  whatever its own code throws. The core lets a message through where a task
  throws a value that is not an `Error` (interception.md section 6).
- **Entity messages.** A load, a list, a remove and a save are messages to
  the store. A load is checked when the store has answered, and a list has
  each refused entity taken out of its answer. That check is made in the
  outward list, which cannot wait, so it has only what is in memory. This
  plan proposed that the outward list gain the same change as the inward
  list, so that a record or a derived value that needs a read can be had
  there (interception.md section 7). That is a change to the core, and
  whether it is made is open (interception.md question 6). Without it, a
  load whose check needs such a read is read by its id while its message is
  diverted, and a list whose check needs one for each entity is refused. A
  remove and an update load the stored entity first, in the same way. The
  plugin reads every field the policy names and every ownership field,
  whatever fields the application asked for, and trims the answer after the
  check. Ruled (statement 70): a remove of every match becomes a read of
  the matches, a check of each as a remove, and a remove of each that
  passes. The others are left, and the caller is not told of them. The
  other choices were to refuse the whole remove where any match is refused,
  and to refuse every remove of every match. Ruled (statement 69): a load
  by a query, and a remove of one match, take the first entity the actor
  may load or remove, as a list with a limit of one does.
- **Ways round.** A message that asks for the store's own driver, as
  `native$` does, is checked as a message, and nothing that is done with the
  driver can be. A query in the store's own language, where a store takes
  one, cannot be narrowed or understood. Proposed: both are refused unless a
  permission grants that message by name.
- **Seen more than once.** Each step of a chain of priors is a message, and
  runs the inward list. A sender can mark a message as a later step of a
  chain. Proposed: a chain is checked once, at its first step, only where
  the task can tell a real step from a claimed one. Otherwise each step is
  checked like any message (interception.md section 6). A message that the
  core translates into another is checked as the message it becomes, so that
  an allowed name cannot reach a refused one.
- **No identification.** The set-up messages of a plugin carry none, and
  neither does a message sent from the root instance. Ruled (statement 24):
  such a message is the system's own where it began in this process, and is
  checked against a policy the configuration gives the system. One that
  arrived from outside is refused. A message that a plugin sends through its
  own instance carries `fatal$`, and the core ends the process where such a
  message is refused. Proposed: a refusal by the plugin is not fatal
  (interception.md section 6). That would be a change to the core, and the
  question is open (interception.md question 5).
- **Identification that can be trusted.** Today the identification is the
  whole user and login records, held where any action can replace them for
  the rest of the call chain, and a transport passes them on unchecked. The
  plan needs ids only: the acting user and the operation context. It also
  needs the core to keep them where an action cannot write. Whether a
  receiving service trusts what a transport hands it is a question for the
  maintainer.

## 6. Faster methods, and what each must prove

Each method is stated in the specification with its theorem before it is
implemented. The methods are grouped by what they save.

### Finding and preparing the policy

- **A prepared policy for each actor.** Each owned policy is prepared once,
  in its own shape: a patrun router for each of its grants and for each of
  its exclusions. A request is allowed when the prepared policy of some
  actor in force for it allows it. Rests on `Policy.allows_merge` and
  `Permission.find_toRouter_isSome_iff`. Two conditions go with it. Each
  pattern gives each key once (`Permission.WellKeyed`): the rule reads
  every pair of a pattern, and a router keeps one value for a key, the one
  given last. So a pattern that gives a key two different exact values
  matches nothing by the rule, and as a router holds it matches where the
  key has the second. The patterns of a policy that was defined meet the
  condition (`Policy.Definable.wellKeyed_patterns`). And an exclusion is
  asked as the specification asks it, where a pair whose fact was left out
  counts as met (`Policy.asked`). A router of the exclusion as written does
  not do that. So an exclusion is prepared once for each set of its keys
  that can be left out, with those pairs removed, or it is tested without a
  router. That is for a request on an entity. For a message that names no
  entity an exclusion is asked as it is written (statement 27), and a
  router of the exclusion as written is right. An exclusion stays inside the
  policy it was written in. loading.md section 3 adds a second form, one
  router for all the clauses of a policy. The specification states both
  forms, and a third for a stored policy that is prepared once for every
  user (`SenecaAccess/Prepared.lean`).
- **Kept policies and kept memberships.** A prepared policy and an actor
  context are kept between requests. The theorem is conditional: where what
  is kept equals what a fresh read would give, the answers are the same.
  Keeping them fresh is an obligation on the implementation. Ruled
  (statement 18): each user's reach carries a version, and one policy number
  grows whenever a stored policy or an actor's record changes. A kept copy
  is used only where it is as new as the two numbers read for the request.
  Ruled (statement 36): the kept copy of a reach holds memberships alone,
  and nothing of any record. Ruled (statements 73 to 75): a version of a
  stored policy is fixed once it is written, the plugin writes the kept copy
  of a reach in its own actions that write a membership, and the policy
  number is one number. Proposed: the reach is one record. Each write is
  conditional, and the number is raised by an atomic add, so that two
  writers at once cannot leave old data under a new number. A writer that
  stops part way is bounded. A kept copy is read again after a minute, and a
  change of membership is recorded before it starts, so that another process
  finishes it. Both are ruled (statements 18 and 74). A version on a
  membership record alone does not show that the record is gone. loading.md
  section 5 says what is kept, under what, and how it is known to be
  current. The specification states the conditions
  (`SenecaAccess/Kept.lean`, section 8 step 8): which policies and which
  bounds a request reads, what it is for a version to be fixed, and what a
  stamp gives. What is kept answers as a fresh read does, the limits being
  the same, where the kept directory gives each actor the scope that the
  fresh one gives, its memberships cover the reach of the acting user, and
  the kept policies are the fresh ones for that reach
  (`Directory.FreshFor`). The order of writing and reading is a hypothesis
  there. With it, a copy that is as new as a stamp, and is kept under a
  number which was read no later than its data, holds every change that the
  stamp counts, where the number rises with what it counts and never falls
  in it, and what is stored never goes back. That is less than "equal to a
  fresh read". Copies that hold what their stamps count, and were read no
  later than their use, are a fresh read for the user at the use where what
  is stored never goes back, the stored copy of the reach holds what the
  memberships give, and neither that copy, nor the scope that the records
  give any actor, nor the policy that they give an actor of the user's reach
  changes beyond what the stamps count, up to the use
  (`Kept.freshFor_of_stamped`). The specification's README says where the
  two part. Its examples have a request whose reach and whose records change
  after its numbers are read: it is allowed from copies of different
  moments, and the plain check refuses it at every moment.
- **Kept answers.** The answer for a message is kept under the version of
  the policy that applies and the values of the keys it names. For an entity
  it is also kept under which records were passed, because a field of a
  record that is not passed counts as met in an exclusion. The theorem
  that the answer of one policy depends on nothing else is stated
  (`Policy.allowsMessage_congr`, `Policy.allowsEntity_congr`). The key is
  stated for one policy (`Policy.messageKey`, `Policy.entityKey`): two
  requests that an answer is kept under alike get the same answer from the
  policy (`Policy.allowsMessage_congr_messageKey`,
  `Policy.allowsEntity_congr_entityKey`). The version of the policy is not
  part of the key that is stated, and no key is stated for the answer of the
  rule in a context.

### One entity

- **An answer before the entity is read.** With the message, the system
  values and the actor's record known, some requests are refused whatever
  the entity holds, because no granted pattern can still match. Those are
  refused without a read. A pattern that contradicts the context counts as
  one that cannot match: an entity it could match is outside the context,
  and is refused for that. Others are allowed whatever it holds. A remove
  then still reads the ownership fields, and what each bound that applies
  reads: for the record of an actor, the ownership fields are those of the
  kind as the remove places it from above
  (`Directory.allowsOperationPlaced_remove_onlyKeys`). An update reads the
  `id` as well, and of the record of an actor each field that names a policy
  or a bound and each ownership field of the configuration, which the check
  of a save compares to place the update
  (`Directory.allowsSave_update_onlyKeys`). The two answers are stated for
  the rule in a context, with the guard list and the bounds and without
  them. Each is of entities of the request (`Known.Of`), which hold each
  record that is passed once as the request holds it, and nothing under the
  record of the actor. Each asks what the pinned policy asks. Where the
  condition of the request is `never`, an operation on such entities is
  refused whatever else they hold
  (`Directory.not_allowsOperationIn_of_never`,
  `Directory.not_allowsOperationBounded_of_never`). Where the sure condition
  of the policy's part is `always`, an operation is allowed exactly when
  each of its entities is within the context, and with the bounds an entity
  is allowed exactly when it is within the context and each bound that
  applies allows it (`Directory.allowsOperationIn_iff_within_of_always`,
  `Directory.allowsEntityBounded_iff_within_of_always`). They are not stated
  for the check of a save, or for a remove that is placed from above.
- **Reading only what is tested.** A check reads only the ownership fields
  and the fields the policy names. The theorem is stated:
  `Policy.AllowsEntity` depends on the entity only at those fields, and at
  which records were passed (`Policy.allowsEntity_congr_entity`,
  `Directory.allowsEntityBounded_onlyKeys`). The check of a save reads
  more of the stored entity, as the point above says. The same theorem is
  what lets the application ask for some fields only: the check is given
  the fields it reads, and the answer is trimmed after. A derived value
  is no field of the store, so the fields that it is worked out from are
  read too, and the specification does not list them.
- **A kept entity.** As for a kept policy, on the condition that it equals a
  fresh read. The specification states what a request reads of an entity
  (`Directory.allowsEntityBounded_congr_entity`), and nothing more of a kept
  one. When a kept entity is current is not stated.

### Lists

A **condition** is a test on the stored fields of one entity: a field equals
a value, a field is one of some values, a field is present, and "and", "or"
and "not" of these. The store is sent the application's query and a
condition. A condition is **sound** for a request when every entity that the
plain check would return satisfies it. It is **exact** when it is sound and
every entity that satisfies it would be returned.

The theorem all of the list methods rest on: where the condition is sound,
the list from the narrowed query, checked one entity at a time, is the list
the plain check returns. The final check is never skipped, so a condition
that is sound but not exact costs time and changes no answer.

- **The context's condition.** For each kind the context names and the kind
  of entity carries, the ownership field equals the context's id. Sound and
  exact for the "within" half of the check.
- **The policy's condition.** Before the store is read, the message, the
  system values and the actor's record are known. Ruled (statement 52): so
  is a record that the application passes once for the whole request, such
  as the record of the project that the context names, on the condition
  that it passes that same record with every entity of the list. The message
  is the load of each entity for a list, as the specification defines, and
  the remove for a remove of every match. A granted pattern whose known
  pairs fail can never match, and is dropped. Each pattern that is left
  gives a condition from its pairs on the entity's own fields: `@state:
  'open'` gives "`state` equals `open`", and a star gives "is present". Its
  pairs on a derived value, or on a record that hangs off the entity, give
  no condition. The condition of the policy is the "or" over the patterns
  left, and the "or" over the parts of a merge. Under contexts.md each part
  of the merge that comes from a scoped actor begins with the ids of the
  scope that the actor is held in. Each pattern of an exclusion whose every
  pair is known, or is on the entity's own fields, takes out the entities it
  matches. A pattern of an exclusion with any other pair takes out nothing,
  and is left to the final check. A known pair of an exclusion is judged as
  the specification asks it: one whose fact was left out counts as met
  (`Policy.asked`).
  The specification states it (`Known.factOf`, `Known.granted`,
  `Known.excluded`, `Policy.condition`). What is known is said of one entity
  of the request (`Known.Of`).
- **Three outcomes.** The condition may be settled before the store is read.
  Where no pattern is left, no entity can pass: the list is empty, and the
  store is not read. Where a pattern is left that has no pair on the
  entity's own fields, and no exclusion takes anything out, the policy's
  part is true of every entity, and only the context's condition is sent.
  Otherwise the condition is sent. A pair that the context's condition
  already settles is treated as known first. One that agrees with it is
  removed, and a pattern with one that disagrees, such as "`org_id` equals
  `o1`" in a context that names `o0`, is dropped. The specification states
  the outcomes of a condition that is folded (`Condition.simplify`,
  `Condition.settled_simplify`), and the pair that the context settles by
  the condition of a request in a context (`Condition.given`,
  `Directory.conditionIn`). A condition that no entity satisfies does not
  always fold to `never`: the store is then read, and gives nothing.
- **When it is exact.** The condition is exact where no pattern that is
  left, and no pattern of an exclusion, has a pair on a derived value or on
  a record that hangs off the entity, and the store makes every test as the
  specification does, no more loosely. Then the final check refuses nothing,
  and it is still made. It is proved, and of more policies: the patterns
  that count are the granted patterns that are left and the excluded
  patterns that bite (`Policy.Covered`,
  `Policy.allowsEntity_iff_holds_condition`,
  `Policy.read_condition_eq_visible`).
- **Sound, and smallest in a stated sense.** The condition is stated first
  with the specification's own test of a value, and section 7 says what
  becomes of a test that a store cannot make. To prove: this condition is
  sound for every policy. For a policy whose exclusions read no derived
  value and no record that hangs off the entity, it is also the smallest
  condition on stored fields that is sound whatever those unread facts turn
  out to be. That is the precise meaning this plan gives to "the smallest
  superset" of statement 5. Both are proved (`Policy.sound_condition`,
  `Policy.weaker_condition_of_sound`,
  `Directory.weaker_conditionIn_of_sound`). The second is proved as "every
  sound condition of stored fields is weaker than this one", and this one is
  itself of stored fields for a well formed policy
  (`Policy.wellNamed_condition`). It asks less of the exclusions than this
  point does: only an excluded pattern that bites has to be free of unread
  pairs. That is enough, and which other policies have a smallest condition
  is not stated. It asks that each granted pattern gives each key once, as
  section 8 says. An example shows that it fails without either
  (`SenecaAccess/KnownExamples.lean`).
- **Conditions the application declares.** A derived value such as "the
  actor is the assignee" is worked out by the application, and the
  specification does not say how. Ruled (statement 54): the application may
  declare a condition that holds whenever a derived value has a given value,
  such as "`assignee_id` equals the actor's id". The theorem takes that as a
  hypothesis. The application vouches for it, and tests it. With a
  declaration that holds one way only, an entity may satisfy the declared
  condition while its derived value is not the value. So a declaration may
  also say "exactly when", and its pair is then as good as a pair on a
  stored field. Proposed, and not part of the ruling: a declared condition
  may ask that a list the entity holds contains a value, as in
  "`watcher_ids` contains the actor's id", where the store can test that. A
  pattern cannot test a list, and a derived value with such a declaration
  stands in for it. The Lean states the ruling, with readings of its own
  (`SenecaAccess/Declared.lean`). Section 8 names three of them, and the
  description of the step's pull request lists them all. The Lean has a
  declaration (`Declaration`), when it holds of an entity
  (`Declaration.Holds`), and the policy's condition with the declarations
  (`Policy.declaredCondition`). That condition is sound, and it changes no
  list (`Policy.holds_declaredCondition_of_allowsEntity`,
  `Policy.visible_read_declaredCondition`). It is exact for a policy that is
  covered with declarations that say "exactly when" (`Policy.CoveredWith`,
  `Policy.allowsEntity_iff_holds_declaredCondition`). A declaration that
  does not hold can lose an entity from a list and can add none, since the
  final check runs on every entity that is read
  (`Store.filter_read_sublist`). A test that a list contains a value is not
  stated, since a condition there has no such test.
- **Helper fields.** Ruled (statement 53): helper fields are written where
  the configuration declares them, for a kind of entity, under names that
  the plugin reserves. On DynamoDB a helper is one string or number with an
  index of its own. A helper serves no list until every stored entity has
  been checked to carry it, and helpers stand for the patterns of grants
  alone. The rest of this point is proposed, and what a helper is worked out
  from is part of it. The plugin writes a helper on an entity when the
  entity is saved, worked out from the entity's own fields and from nothing
  else. The patterns of the policies test a few sets of fields together. For
  each set, the entity holds one token: a hash of the set's field names and
  the entity's typed values for them. A pattern left after the known pairs
  then asks for one token. There are two forms. Where a store can index a
  list, the tokens are one list, and the policy's condition is "the tokens
  hold one of these". DynamoDB cannot index a list, and
  [dynamodb.md](dynamodb.md) section 6 gives the form that works there: a
  helper attribute of its own for each set of fields, with its own index. A
  pair that only asks that a field is present needs a token of its own. A
  token says nothing about any actor, so a change of membership rewrites no
  entity. A bit for each fact that patterns test often is smaller, but few
  stores can use an index for a test of bits, so bits serve only once an
  entity is read. A condition on a helper field is sound where the helper
  agrees with the fields. For the patterns of a grant, hashes that collide,
  and bits shared as in a Bloom filter, only let more entities through, and
  the final check removes them. Under "not" a collision takes an allowed
  entity out, so helpers stand for the patterns of grants alone. A policy
  that brings a new set of fields is not served by tokens until every entity
  carries the new token, and the method is off until then. See
  [prior-art.md](prior-art.md). The Lean states the form with a helper
  attribute for each set of fields (`SenecaAccess/Declared.lean`): a helper
  is a field that is worked out from the entity's own fields (`Helper`), and
  that every entity of the kind carries it is a hypothesis
  (`Helper.Carries`). A clause that fixes the fields of a helper gains the
  test of the helper's value (`Helper.add`), and an index of the helper's
  own can then serve it, where a key can hold the value
  (`Helper.canServe_add`). A list by key that is answered for the clauses
  with those tests is the plain check's list (`Helper.list_addAll_eq_some`).
  The test is added beside the clause's own. It is worked out from the
  equalities at the top of the clause, whichever of a granted pattern, the
  context's condition and a declared condition gives them, so nothing under
  "not" gains one. That is how the Lean reads "the patterns of grants
  alone". How a value is worked out is left open, so a hash is one case of
  it. The form with one list of tokens, a token for a pair that only asks
  that a field is present, bits, and how a save writes a helper are not
  stated.
- **Limits, order and counts.** Ruled (statement 69): the list that a limit
  means is the first entities, in the order asked for, that the actor may
  load, and a count counts only those. By the same statement the store
  counts only where its condition is exact. Proposed: where it is exact the
  store applies the order and the limit as well. Where it is not, the
  implementation reads on until it has enough, and a count needs every
  entity checked. On a store that charges for every item read, the reading
  has a budget. A page is then the next part of that list and may be shorter
  than the limit, and the end of the list is a reply with no cursor: see
  dynamodb.md section 5. On every store a page continues from a cursor, and
  a number of rows to skip is refused (statement 69). The store cannot tell
  which rows were refused. The cursor marks the place before which every
  entity has been dealt with: given, refused, or dropped by the store's
  filter. Where the page filled first, that is the last entity dealt with,
  since a read can go past what the page had room for. Where the budget was
  spent first, it is how far the store has read, so that a long run which
  the filter drops is passed. It can mark an entity that was refused, so it
  is sealed. Statement 17 rules the budget, the short page and the reply
  with no cursor, for a store that reads by key. Statement 51 rules that a
  read there may be filtered within the budget, and that the budget is set
  in the configuration. Statement 72 rules that the cursor is sealed, and
  what it is tied to. What the cursor marks is proposed. The Lean states the
  meanings, what the store may take, reading on, the page and the remove of
  every match (`SenecaAccess/Limited.lean`, section 8 step 7). There a place
  is a number of the entities that the query matches, each dealt with, and
  the place where a page stops is an argument. Of what is proposed here for
  a cursor the Lean has one part. Where a page is cut to a limit, its
  entities are the page that stops at some place no later, and the reading
  goes on from there with nothing lost (`Listing.take_page_eq_page`,
  `Listing.page_append_rest`). The Lean says that there is such a place, and
  not that the last entity dealt with is one. Where a budget is spent first
  is not stated, as no budget is. So no budget, no cursor and no reply is
  stated, and neither is a refusal.

### Errors

The check of an entity can end in an error, where a name it is passed is
broken. A method that does not read an entity cannot give the error that the
plain check would give for it. Ruled (statement 50): parity is stated for a
store in which every entity is well named. The plugin keeps the store so by
checking the names of an entity when it is saved. An entity that was
written before the plugin was installed, or behind its back, is outside
what is proved. Such an entity gives its error only where a method reads
it, and no ruling says more of it.

### What cannot change an answer

The order in which entities are checked, checking them at once, and loading
a record once for a whole list change no answer, because the plain check is
a function of its inputs. They are stated so that nobody has to ask.

## 7. What the store must do

The specification will treat the store as a list of entities for each kind
of entity, and a function that returns those that satisfy a query and a
condition. An implementation is correct on a store only where the store
keeps this contract:

- it returns every entity that satisfies what it was sent, read as the
  specification reads it, and it may return more;
- for a test that is not under "not", it never treats two values as
  different that the specification treats as equal. A value of one type is
  never equal to a value of another, so a store that makes such a test more
  loosely is safe, and one that makes it more strictly is not;
- under "not" it is the other way about. A test that the store makes more
  loosely takes out entities that the specification leaves in. What the
  specification does not count as a value, such as a list or a null, is no
  value, and "not" of a test on it passes. A store that cannot make a test
  under "not" exactly as the specification does is sent the condition
  without that part;
- a test on a field that has no value fails, and "not" of that test passes.
  A store in which a missing field fails every test, "not" included, as a
  null does in SQL, is sent "is missing, or is not" in place of "not", or
  the condition without that part;
- a query in the store's own language, where a store takes one, is not
  narrowed, so it is either refused or checked entity by entity.

That contract keeps a condition sound. It does not keep it exact. A store
that compares more loosely returns entities the final check refuses, so its
count is too high and its limit gives short pages. The store applies the
order, the limit and the count only where it makes each test exactly as the
specification does.

Ruled (statement 49): each store declares whether it can test "one of",
"or" and "not". A condition the store cannot express is made weaker before
it is sent, which is still sound, and the plain check runs on what is read.
How a condition is made weaker is proposed. A store with no "or" is sent
one query for each part, or only the pairs that all parts share, or "one
of" where the parts differ in one field alone. A store with no "not" is
sent the condition without its exclusions. The specification is to prove
once that each weaker condition is sound. It does
(`Condition.weaken_weaker`, `Store.filter_readParts`,
`Condition.shared_weaker`, `Condition.holds_any_and_equals_iff`), and it
proves that any sound condition of stored fields which the store can test
changes no list (`Store.filter_test`). Of "one of" where the parts differ in
one field alone it proves that the two conditions are one, and states
nothing that rewrites a condition so. What its own way sends is not always
the strongest condition that the store can test.

A weaker condition reads more. On a store that reads by key and charges for
every item read, that is a cost, and at the far end it is a scan of a table.
Ruled (statement 17), from statement 14: a store that reads by key
**refuses** a request that it cannot answer from a key, before anything is
read. Parity then says that wherever the store answers, it gives the plain
check's list. dynamodb.md works this out for DynamoDB. It finds that
DynamoDB makes each test as the specification does, "not" included, with one
difference: a stored null, a list and a set count as present. It also finds
that an index there can trail the table by a moment, which the contract has
to state, and that an index serves a clause only where it holds every entity
that the clause can match.

The specification states this section as its fourth step
(`SenecaAccess/Condition.lean`, `SenecaAccess/Keyed.lean`). The entities
that the application's query matches are a list there, a store's reading of
a condition is a test of one entity (`Store.test`), and the contract is its
first point, asked for the conditions that name stored fields alone
(`Store.Keeps`, `Condition.WellNamed`). The second and third points are what
it takes to keep the contract, for a store that makes "and", "or" and "not"
as the specification does (`Tests.NoStricter`, `Store.keeps_ofTests`,
`Store.keeps_ofTests_iff_exact`). That a stricter test breaks the contract,
and a looser one under "not", is shown by an example of each
(`SenecaAccess/ConditionExamples.lean`). Of the fourth it is proved only
that "has no value, or is not" is "not", as the specification reads the two
(`Condition.holds_not_equals_iff`): no store of that sort is stated, and
nothing sends it that condition. A query in the store's own language is not
stated, and neither is an index that trails its table: a table and its
indexes are one state there. The description of the step's pull request says
what else the step takes beyond the rulings.

## 8. The Lean, in order

Each step is a pull request, or several where the step is large (statement
34). Each pull request is read by an independent reviewer, and each step
adds its rows to "What is proved". The description of each pull request
lists what its Lean takes beyond the words of the rulings. The Lean states
what is allowed, what a list is, and the hypothesis under which a faster
method gives the same answer. It does not state how a plugin or a store
meets a hypothesis. Steps 6, 7 and 8 were held for six questions of
loading.md and dynamodb.md, which are ruled since (statements 71 to 76).
None of the three need have been held. Neither a required attribute nor a
sealed cursor (questions 8 and 9 of dynamodb.md) changes what steps 6 and 7
state. Step 8 takes the order of writing and reading of loading.md section 5
as a hypothesis. Questions 1, 6 and 7 of loading.md bear on that order: a
version is fixed, the plugin writes the copy, and the policy number is one
number. The detail of the order is still proposed. Question 4 of dynamodb.md
has parity stated against what an index shows, which is how step 4 states
it: a table and its indexes are one state there. The other open questions
are for the plugin and the stores, and no step waits on them: questions 9,
14, 15 and 19 of README.md, questions 3, 5, 6 and 7 of interception.md, and
questions 5 and 6 of dynamodb.md. Before the first step, the check of a
message that names no entity was defined as statement 27 rules it
(`Policy.AllowsMessage`, `Policy.checkMessage`).

Four rulings of 2026-12-15 change what the first two steps state: a
message's own ids are compared with the context as it was sent (statement
55), an actor whose id is the text `*` is no actor (statement 56), a context
that names a plain kind is not consistent (statement 58), and the bound of
every place that an entity names applies (statement 63). Two more add to the
part on writes: the policy that a record names is tested again at each read
(statement 65), and the system's own save is filled and checked (statement
66). Each is made in the Lean as a pull request with its own review.
Statement 56 is made (`Kinds.NoActor`, `Directory.StarFree`,
`Kinds.StarRecord`). A directory that is read from records gives such an
actor no scope, and a save is refused where what would be stored is the
record of one. No policy is then asked for a user of that id, since its
reach is empty: that is how the Lean reads "no policy is built for such a
user". `StoredPolicy.build` itself is as statement 32 had it: for that id it
refuses a stored policy that has an open value, and builds one that has none
as for any other user. The Lean does not make the build refuse every stored
policy for that id. That is its own choice, and it has not been put to the
maintainer. Statement 58 is made (`Directory.GivesItself`,
`Directory.Consistent`). A context is consistent only where the record of
each actor that it names gives the actor itself. In a directory that is read
from records, the scope of a record gives its actor only where the
configuration names the actor's kind as carried or chosen. So a context that
names a kind is not consistent there where every kind of that name is plain,
and the condition is as it was for a context that names only kinds which the
configuration names as carried or chosen. Statement 55 is made (`sentFor`,
`Kinds.Repeats`). A message's own ids are compared with the context as it
was sent, with the acting user's id for the kind `user` where the context
names no user, and no record is read for the comparison. Two readings are
the specification's own, which the statement does not word. A key for a kind
that the context names with two ids is refused. And the ids are compared
with what was sent in a context that is not consistent as well. By the rule,
a user who holds nothing in what a context names is then answered by what
was sent and by the policies in force of the context that names its user
alone, under three conditions (`Directory.allowsMessageIn_iff_userAlone`).
The statement's last sentence, that no answer then shows what a record
holds, is proved so far. It does not hold of every answer: the Lean shows
three cases, which need not be the only ones, and none of them has been put
to the maintainer. Where the record of a project gives a user, statement 57
puts the acting user's own policy out of force in a consistent context.
Statement 25 leaves it in force in one that is not, where the context names
no user and the user's own scope is the user alone. So the answers to a
message that the policy alone grants show which organisation the project
lies in. The bound of a place applies to a message by the completed context,
and so does the bound of a credential. Statement 63 is made
(`Directory.entityPlaces`, `Directory.placesAbove`). The bound of each place
that an entity names applies, and of each place that the records of those
places give, wherever the entity lies. An entity that names every place
which those records give is bound by the places that it names alone
(`Directory.entityPlaces_eq_places`). Three readings are the specification's
own: a place that such a record gives must have a record, the records are
followed one step, and a message that names no entity is bound as it was.
Three consequences have not been put to the maintainer. The statement's
sentence on the records that are read does not hold as a count over a whole
entity that is untrue to where it lies. "Bound at least as much as a true
one" is stated of the bounds of places, and not of the bound of a
credential. And a record that is placed as itself is bound by its own place,
and by the places that its stored record gives, whether or not it lies in
the scope of its place and whether or not it names those places. The answer
changes for a kind of record that does not carry every kind which the stored
record gives: a load of such a record was free of the bound of its own
place, and of the bound of each place that it does not name, and is now
bound by them. Statement 65 is made (`Kinds.namedPolicy`, `Kinds.storedBy`,
`Kinds.boundBy`). As it is read, a record holds the stored policy that a
naming field names where that policy is stored and the record carries, by
its other ownership fields, every pair that the policy carries. That is the
test of the save. The actor of a record that names any other policy owns the
policy that grants nothing. A bound that is so named is the policy that
grants nothing, which refuses. The Lean counts no reads: it states that the
test uses, of the store, what is stored under the id that the field names.
A bound that is named, and under which nothing is stored, refuses at a read
as well. The statement's words are of a policy which the record's fields do
not give, and statement 82 rules it of a bound that is not stored. Two
points are the specification's own. The records are an argument, and nothing
states that they are the records from which the directory is read. And the
bounds stay an argument of the rule with bounds. Statement 66 is made
(`Directory.systemToStore`, `Directory.AllowsSystemSave`,
`Directory.AllowsSaveFrom`). The system's own save is filled from the
completed context and from the records. It is refused where what would be
stored is not complete. The policy that the configuration gives the system
is the only policy that is asked, and no "within", no guard list and no
bound is. From wherever an allowed save comes, the entity that it stores
carries every kind of where it lies (`Directory.AllowsSaveFrom.complete`).
The part made five readings of its own, and one consequence followed from
them. The six were ruled on 2026-12-16, each as the Lean has it. The save
keeps the other three conditions on what is stored that the save of a user
has (statement 77). A record names only a stored policy that lies above it
(statements 42, 48 and 64). No record of no actor is saved (statement 56).
And an update is of the stored entity, which is the Lean's own condition for
a user. So the sentence that the system policy alone decides is of who may
save, and not of what may be stored. Only a new entity is filled from the
context, for a user as for the system (statement 78): an update by the
system is filled from the records alone. No acting user is among what fills
a new entity, and a save with no context has the empty context (statement
81). The context fills, and is asked nothing else, so a value that the
system gives need not lie within it (statement 79). And where the completed
context is empty, a new entity whose other ownership fields name no actor is
stored as it was sent (`Directory.systemToStore_create_of_owners_nil`),
where its names lie above it, the policy of the system allows the create,
and it is not the record of no actor (statement 80). The statement's words
are of an entity whose ownership fields name no actor. The Lean states it of
the other ownership fields, since the record of an actor names the actor
itself. The system's own save of a membership keeps the condition that the
save of a membership has: the membership carries the scope of the actor that
gains the member (statements 41 and 67). Statement 77 has what may be stored
the same for every save, which the specification reads of a membership too.
Nothing states that every stored entity was saved so. The six rulings of
2026-12-15 are then made, and [spec/README.md](../../spec/README.md)
describes the Lean as it is.

1. **Stored policies, actors and reach.** A stored policy as a list of
   clauses, and the policy built from it. Actor, kind, id, scope, owned
   policy, membership, the actor context with the scope each actor is held
   in, and the policy that applies. The three theorems of section 3. The
   prepared policy of an actor, with its two conditions: each pattern gives
   each key once, which `Policy.define` then requires (statement 26), and
   for a request on an entity an exclusion is asked with its left-out pairs
   counted as met. loading.md section 8 lists the parts. The step is done
   as three pull requests: stored policies, with open values and the
   refusal of a key given twice; the prepared policy; and actors and reach.
   The first of the three came as two. The refusal of a key given twice is
   done: a policy can be defined when it is well formed and each of its
   patterns gives each key once (`Policy.KeyedOnce`, `Policy.Definable`).
   With it, two patterns are put together as one, which gives each key once
   where the first does (`joinPattern`), and `Policy.both` is built on
   that, so that what it builds can be defined where the two policies can.
   Stored policies with open values are done as well: a policy as a list of
   clauses (`Policy.ofClauses`), the acting user's id left open
   (`StoredValue.actingUser`), and the policy that is built for a user
   (`StoredPolicy.build`). The prepared policy is done too, in three
   forms that are each proved to answer as the rule and the entity check
   do: a router for each clause (`Policy.allows_iff_find`,
   `Policy.allowsEntity_iff_find`), one router for all the clauses
   (`Policy.allows_iff_collect`), and one router for a stored policy,
   prepared once for every user
   (`StoredPolicy.allows_iff_collect_of_build`). Actors and reach are done
   as well, and they end the step: the reach of a user with the scope that
   each actor is held in (`Directory.HeldIn`, `Directory.reach`), the
   policy that applies (`Directory.applies`) with the three theorems of
   section 3, and a kept copy of a reach
   (`Directory.heldIn_withMemberships`). The refusal of a pattern that
   names a system value of a kind is in step 2.
2. **The operation context and the policies in force.** The request and its
   identification, the context, "consistent", the completed context, the
   ownership fields, "within", "lies in", "in force", the pinned policy in
   its two forms, the check in a context for each operation and for a list,
   and the theorem that ownership never grants. The theorems of contexts.md
   section 6. Bounds, all three sorts (statement 19). The refusal, when a
   policy is defined, of a pattern that names a system value of a kind
   (statement 20). The statement of what it is to conform changes with this
   step: an answer in a context is "within" and `Policy.AllowsOperation`
   under the policies in force, and not the second alone. The first part
   is done: the context, "consistent", the completed context, "within",
   "lies in", "in force", and the check in a context for each operation,
   for a list and for a message that names no entity
   (`Directory.AllowsOperationIn`, `Directory.visibleIn`,
   `Directory.AllowsMessageIn`). Proved with it: ownership never grants
   (`Directory.AllowsEntityIn.applies`), and statements 1, 2, 3 and 5 of
   contexts.md section 6, with the first sentence of statement 6, which
   needs two conditions more than the paper gives. Its last sentence is
   false of the rule as it is ruled: contexts.md section 6 says why. What
   it is to conform is restated for a request in a context, as far as the
   specification states the answer yet. The second part is done as
   well: the system values that say where a request is (`Kinds.Placed`),
   the refusal of a pattern that names one (`Policy.defineIn`), and the
   pinned policy in its two forms. Proved with it: statement 4 of
   contexts.md section 6, for every context and not for a consistent one
   alone (`Directory.allowsEntityIn_iff_pinnedEntity`,
   `Directory.allowsMessageIn_iff_pinnedMessage`). It asks three things
   that the paper does not give, and a fourth for a message, and
   contexts.md section 6 names them.
   The third part is done too: the identification of a request, the
   guard list, the bounds of a place, a user and a credential, the kinds
   of entity that a bounded credential may not write, and the system's
   own messages (`Directory.AllowsOperationBounded`,
   `Directory.visibleBounded`, `Directory.AllowsMessageBounded`,
   `Directory.AllowsOperationFrom`). Proved with it: the lists and the
   bounds only take away, and a request with bounds is still the check of
   one policy (`Directory.allowsEntityBounded_iff_bounded`,
   `Directory.allowsMessageBounded_iff_bounded`), and naming more in a
   context still never allows an entity that was refused
   (`Directory.AllowsEntityBounded.of_more`). It reads twelve points
   beyond the words of the rulings, and [its pull
   request](https://github.com/senecajs/SenecaAccess/pull/41) lists them.
   Four of the twelve were ruled on 2026-12-15. Three are as the Lean has
   them: the guard list is read for a request on an entity (statement
   59), a remove is a write for a bounded credential (statement 60), and
   the system's own request reads no context and neither list (statement
   61). The fourth was not, and is made since: the bound of a place held
   in the Lean only for the entities that carry every kind of where they
   lie, and statement 63 has the bound of every place that an entity
   names apply (`Directory.entityPlaces`).
   One more of the twelve waited on saves: by the rule of the third part
   alone, the record of a new organisation or project cannot be created.
   The fourth part is done, and it ends the step: what a save stores
   (`Directory.completion`, `Directory.toStore`), the entity that
   carries every kind of where it lies (`Directory.Complete`), the
   record that is placed by its other ownership fields alone
   (`EntityKind.placedFor`), the policy that a record may name
   (`Kinds.NamedFromAbove`), the save that is allowed
   (`Directory.AllowsSave`) and the save of a membership
   (`Directory.AllowsMembershipSave`). Proved with it: a save only takes
   away (`Directory.AllowsSave.applies`), the places whose bounds apply
   to an entity that is complete, placed by its other ownership fields
   alone, are those that it names
   (`Directory.Complete.entityPlaces_eq_places`), the bound of each place
   that an ownership field names binds a record that is placed as itself,
   where the kind that it is the record of is carried by no ownership
   field (`Directory.AllowsEntityBounded.placeAllows_placed`), and
   statement 7 of contexts.md section 6
   (`Directory.AllowsSave.heldIn_above_of_create`,
   `Directory.AllowsSave.heldIn_above_of_renames`,
   `Directory.AllowsSave.kept_or_above`). An update is of the stored
   entity: one that changes the `id` is refused (`Directory.SameEntity`).
   That rule is the specification's own. A remove of a record, and an
   update that changes an ownership field of one, are placed from above
   as a create is (statements 62 and 68: `Kinds.Moves`,
   `Directory.AllowsSave.heldIn_above_of_moves`,
   `Directory.AllowsOperationPlaced.heldIn_above_of_remove`). What is
   proved of each is that the policy which allows it is held in a scope that
   does not give the record's own kind, and that each pair of that scope is
   of a kind which the record carries by another ownership field, with the
   record's id for it, or is of a chosen kind that the context gives
   (`Kinds.CarriedOrChosen`,
   `Directory.AllowsSave.heldIn_carriedOrChosen_of_moves`,
   `Directory.AllowsOperationPlaced.heldIn_carriedOrChosen_of_remove`).
   Statements 62 and 68 say more: a policy that is held in the organisation
   of a project, and for the record of an organisation or a user only a
   policy that is held everywhere. The Lean gives that under two conditions.
   The first is that the configuration has no chosen kind
   (`Kinds.CarriedOrChosen.carries`,
   `Directory.AllowsOperationPlaced.heldIn_nil_of_remove`). With one, a
   policy that is held in a scope of that kind alone removes and moves the
   record of a project, and removes that of an organisation, where the
   context gives the scope. The second is that each record carries what the
   statements take it to carry: the record of a project the organisation
   alone, and the record of an organisation or a user no other ownership
   field. Where the record of a project carries a user as well, the user's
   own scope is a scope of the kinds that the record carries, and the user's
   own policy creates, moves and removes the record with nothing held in the
   organisation. Statement 31 keeps the kind `user` off what an organisation
   owns, and the Lean does not require that of a configuration. And where
   the record of a user carries an organisation, a role of that organisation
   removes it. A record may name only a policy that is stored (statement
   64), the policy that it names is tested again at each read (statement
   65), a membership carries the whole scope of the actor that gains the
   member (statement 67), and the system's own save is filled and checked
   (statement 66). The part reads sixteen points beyond the words of the
   rulings, and the description of its pull request lists them. The test at
   each read was added afterwards, with its own pull request, whose
   description lists what it reads beyond the words of statement 65. The
   system's own save was added after that, in the same way, for statement
   66.
3. **What an answer depends on.** `Policy.Allows` depends on the query only
   at the keys the policy names, and the entity check on the entity only at
   the fields it names and at which records were passed. Built from
   `matches_congr`, `Policy.allows_congr` and `gather_congr_facts`. Its
   first theorems were stated with the second part of step 2, which needs
   them (`SenecaAccess/Depends.lean`): what the rule and the entity check
   read of a query. The step is done: what the entity check reads of a
   message, of the actor's facts and of an entity
   (`Policy.allowsEntity_congr_entity`), the keys that a policy reads of an
   entity (`Policy.reads`), and the entity that is cut down to a list of
   keys (`onlyKeys`), which gets the same answer where the list holds those
   keys (`Policy.allowsEntity_onlyKeys`, `Policy.visible_onlyKeys`). The
   same is stated of a request in a context, which reads the ownership
   fields as well (`Kinds.ownership`, `Directory.allowsEntityIn_onlyKeys`),
   and with the guard list and the bounds
   (`Directory.allowsEntityBounded_onlyKeys`, `SenecaAccess/Reads.lean`),
   for an entity, for an operation and for a list. The keys of an actor that
   is not in force for an entity are not read of it
   (`Directory.allowsEntityIn_onlyKeys_inForce`). The check of a save reads
   the `id` of the stored entity as well, and of the record of an actor each
   field that names a policy or a bound and each ownership field of the
   configuration, and its bounds are those of the stored entity as the
   update places it (`Directory.allowsSave_update_onlyKeys`). The remove of
   a record reads the ownership fields of the kind as the remove places it
   from above (`Directory.allowsOperationPlaced_remove_onlyKeys`). The check
   that is passed names gives the same answer where the names are as the
   grammar says (`Policy.check_eq_onlyKeys`), and of shorter lists that keep
   those keys as well (`Policy.check_cut`). It is an error otherwise
   (`Policy.check_eq_ok_iff`). It is the fourth faster method: a store may
   be asked for the fields that those keys stand for.
4. **The store and conditions.** The store, a condition and what it is for
   an entity to satisfy one, sound and exact, weaker conditions, and the
   theorem that a sound condition changes no list. For a store that reads by
   key: declared keys, a plan as a list of keyed reads, "refused" as an
   outcome, and the theorem that a plan that answers gives the plain check's
   list. dynamodb.md section 13 has the statement. The step is done: a
   condition and what satisfies it (`Condition`, `Condition.Holds`), sound,
   exact and weaker (`Condition.Sound`, `Condition.Exact`,
   `Condition.Weaker`), what a store declares and the condition that it is
   sent (`Abilities`, `Condition.weaken`), the contract (`Store.Keeps`), and
   the theorem (`Store.filter_read`), for the list of one policy, for a list
   in a context and for a list with the guard list and the bounds. The
   condition of a context is stated with it (`Kinds.withinCondition`,
   `Directory.sound_withinCondition`). For a
   store that reads by key: the declared keys (`Index`, `Keys`), the index
   that can serve a clause (`Keys.canServe`), the plan (`Keys.plan`), the
   list that is refused (`Keys.list_eq_none_iff`), the theorem that a list
   which is not refused is the plain check's list (`Keys.list_eq_some`), and
   the theorem that says when a plan exists (`Keys.plan_isSome_iff`). It
   reads eighteen points beyond the words of the rulings, and the
   description of its pull request lists them. An index that trails its
   table is not stated.
5. **The policy's condition.** Known and unread facts, the condition of a
   pattern, a permission and a policy, soundness, the three outcomes, the
   "smallest" theorem for the stated policies, and the answer before a read.
   The "smallest" theorem is for patterns that give each key once, as a
   router holds them, because a pattern that gives a key two different
   values, neither of them `*`, can never match. The step is done
   (`SenecaAccess/Known.lean`): what is known of a request, with the records
   that are passed once (`Known`, `Known.Of`), what each key reads
   (`Known.factOf`), the condition of a pattern that is granted and of one
   that is excluded (`Known.granted`, `Known.excluded`), and the condition
   of a policy in two forms, the second of which is enough to allow
   (`Policy.condition`, `Policy.sufficient`). The condition is sound, and of
   stored fields for a well formed policy (`Policy.sound_condition`,
   `Policy.wellNamed_condition`), and it is exact for a policy that is
   covered (`Policy.Covered`, `Policy.allowsEntity_iff_holds_condition`).
   Folded, it has one of three outcomes (`Condition.simplify`,
   `Condition.settled_simplify`), and two of them are the answers before a
   read (`Policy.not_allowsEntity_of_never`,
   `Policy.allowsEntity_of_always`). The condition of a request in a context
   is the context's and that of the pinned policy (`Directory.conditionIn`).
   The same is proved of it, with the guard list and the bounds as well
   (`Directory.visibleBounded_read_conditionIn`,
   `Directory.not_allowsEntityBounded_of_never`). The "smallest" theorem is
   `Policy.weaker_condition_of_sound`, and in a context
   `Directory.weaker_conditionIn_of_sound`. It asks that each granted
   pattern gives each key once, and that each excluded pattern which bites
   is covered, and an example of each shows that neither can be dropped
   (`SenecaAccess/KnownExamples.lean`). The check that is passed names
   agrees (`Policy.holds_condition_of_check`,
   `Policy.check_eq_false_of_never`). The step reads fifteen points beyond
   the words of the rulings, and the description of its pull request lists
   them. A condition that the application declares, and a helper field, are
   step 6.
6. **Declared conditions and helper fields.** Each as a hypothesis, with the
   theorem that follows from it. The step is done
   (`SenecaAccess/Declared.lean`). A declaration is stated as it stands for
   one request (`Declaration`), with what it is for it to hold of an entity
   (`Declaration.Holds`). The condition of a granted pattern is stated with
   the declarations, and so is that of a policy, each in two forms
   (`Known.grantedWith`, `Policy.declaredCondition`,
   `Policy.declaredSufficient`). The policy's condition with the
   declarations is sound, asks at least what the policy's condition asks, is
   of stored fields, and changes no list
   (`Policy.holds_declaredCondition_of_allowsEntity`,
   `Policy.weaker_condition_declaredCondition`,
   `Policy.wellNamed_declaredCondition`,
   `Policy.visible_read_declaredCondition`). It is exact for a policy that
   is covered with declarations that say "exactly when", and what a store
   that can test it gives is then already the list (`Policy.CoveredWith`,
   `Policy.allowsEntity_iff_holds_declaredCondition`,
   `Policy.read_declaredCondition_eq_visible`). No condition adds an entity
   to a list, which is what the final check gives where a declaration is
   wrong (`Store.filter_read_sublist`). The condition of a request in a
   context is stated with the declarations too
   (`Directory.declaredConditionIn`). It is sound, of stored fields, and
   exact where the pinned policy is covered with the declarations, and it
   changes no list, in a context and with the guard list and the bounds
   (`Directory.visibleBounded_read_declaredConditionIn`). A helper is a
   field that is worked out from the entity's own fields (`Helper`), and
   that an entity carries it is the hypothesis (`Helper.Carries`). A clause
   that fixes its fields gains its pair (`Helper.add`), an index of its own
   can then serve the clause (`Helper.canServe_add`), and a list by key that
   is answered for the clauses with the pairs is the plain check's list
   (`Helper.list_addAll_eq_some`,
   `Directory.list_declaredConditionIn_eq_some`). The attributes that
   statement 71 lets a kind of entity require are those of step 4
   (`Keys.required`), where that each entity has, for each, a value that a
   key can hold is a hypothesis (`Keys.Carries`). Examples show a
   declaration that holds one way, one that is wrong, an entity that does
   not carry a helper, and a helper under "not"
   (`SenecaAccess/DeclaredExamples.lean`). The step reads seventeen points
   beyond the words of the rulings, and the description of its pull request
   lists them. Among them: a declaration is given as it stands for one
   request, it gives a test to a granted pattern alone, and the pair of a
   helper is worked out from what a clause fixes, so that the context's
   condition and a declared condition feed a helper as a granted pattern
   does. How a declaration is written, what one could give an excluded
   pattern, and how a save writes a helper are not stated.
7. **Limits, order and counts.** The meaning of a limited list, the exact
   case, reading on until enough are found, and a page as the next part of
   that list where the reading has a budget. The step is done
   (`SenecaAccess/Limited.lean`). The list that a limit means, the count and
   the first match are stated of any check of one entity, for entities that
   are given in the order asked for (`Listing.limited`, `Listing.count`,
   `Listing.first`). Where what the store gives is already the list, the
   store takes the limit, the count and the first match
   (`Store.take_read_eq_limited`, `Store.length_read_eq_count`,
   `Store.head?_read_eq_first`). A store that makes the test as the
   specification does gives the list exactly where the condition that it is
   sent is exact for the check, among the entities that the query matches
   (`Store.read_eq_filter_iff_exactOn`). Where the store keeps the contract,
   and the condition is of stored fields and is sound for the check among
   those entities, a count that the store takes is never too low, is too
   high exactly where the store gives an entity that the check refuses, and
   is right only where the store gives the list, and a limit that the store
   takes gives a start of the limited list (`Store.count_le_length_read`,
   `Store.count_lt_length_read_iff`, `Store.length_read_eq_count_iff`,
   `Store.filter_take_read_prefix`). Under the same conditions each, taken
   after the final check, is that of the list (`Store.limited_read`,
   `Store.count_read`, `Store.first_read`). Reading on until enough pass
   gives the limited list, and a count needs the end
   (`Listing.limited_of_enough`, `Listing.length_page_eq_count_of_end`). A
   page is the entities that pass among those from one place to another, and
   a page that does not stop before it starts is the next part of the list
   wherever it stops (`Listing.page`, `Listing.page_append_rest`). The
   entities of such a page that is cut to a limit are the page that stops at
   some place no later (`Listing.take_page_eq_page`). Pages that are read in
   turn from the first place to the end, none of which stops before it
   starts, are the list (`Listing.flatten_pages_of_end`). Where each page
   moves the place on and none stops past the number of the entities, there
   are no more pages than entities (`Listing.length_pages_le`). A remove of
   every match is stated as what it removes and what it leaves, and what it
   removes does not turn on the matches that the check refuses
   (`Listing.removed`, `Listing.kept`, `Listing.removed_congr_refused`).
   Examples show a store that keeps the contract and whose count is wrong
   with an exact condition, a count that the store takes and that is too
   high, a limit that the store takes and that comes up short, a page that
   is empty and is not the end, a page that is cut to a limit, and a skip of
   rows (`SenecaAccess/LimitedExamples.lean`). The step reads twelve points
   beyond the words of the rulings. The specification's README says each
   where it states it, and the description of the step's pull request lists
   them. Among them: the order asked for is the order in which the entities
   are given, a place is a number of the entities that the query matches, a
   limit is also the most entities that one page has, and the place where a
   page stops is an argument. A budget, a cursor, what a reply holds, what
   tells a place from a number of rows to skip, the refusal of such a
   number, and a page of a list by key are not stated.
8. **Kept policies, memberships, entities and answers.** Each as "equal to a
   fresh read", with the theorem that follows. The order of writing and
   reading of loading.md section 5, with writes that do not overwrite
   blindly, is stated as the condition under which a stamped request has
   that equality. The step is done (`SenecaAccess/Kept.lean`). A request of
   a user reads the policies of the actors that the user reaches, alone, so
   kept policies that are the fresh ones for that reach answer alike
   (`Directory.allowsEntityBounded_congr_owned`). A kept copy that holds the
   pairs which a fresh read of the memberships gives covers the reach
   (`Directory.covers_of_keptCopy`). What is kept is a fresh read for a user
   where the kept directory gives each actor the scope that the fresh one
   gives, its memberships cover the user's reach, and the kept policies are
   the fresh ones for that reach (`Directory.FreshFor`). It then answers as
   the fresh read does for the acting user, the limits being the same: for
   an entity, an operation, a list, a message that names no entity and a
   save (`Directory.allowsEntityBounded_of_kept`,
   `Directory.visibleBounded_of_kept`, `Directory.allowsSave_of_kept`). Of
   the bounds that the records name, a request reads those of its places, of
   the acting user and of the member of staff who acts as that user, alone
   (`Directory.allowsEntityBounded_congr_bound`,
   `Directory.allowsMessageBounded_congr_bound`). The list of the actors in
   force is the same for two requests of a user whose completed contexts
   give the same pairs of chosen kinds, and whose entities agree on the
   ownership fields (`Directory.inForce_congr_completed`). A copy of a
   version is what the policy currently is wherever the head names that
   version, where every version is fixed (`Kept.Versions.Fixed`,
   `Kept.Versions.Fixed.current_eq`). A stamp is stated in a model of what
   is stored under one number, moment by moment, with the changes in the
   order in which they are stored (`Kept.History`). The order of writing and
   reading is taken as hypotheses: the data first and the number last
   (`Kept.History.DataFirst`), and the number read no later than the data.
   Two conditions are asked beside, which are the specification's own: what
   is stored never goes back, and the number never falls
   (`Kept.History.NeverBack`, `Kept.History.NeverFalls`). With the data
   first and what is stored never going back, a copy that is kept under a
   number which was read no later than its data holds every change that a
   stamp counts, where that number counts no less than the stamp's
   (`Kept.History.holds_of_numbered`). A number that rises with what it
   counts, and never falls in it, counts no less where it stands no lower
   (`Kept.History.Rises.counted_le`). That is less than the equality. Where
   what is stored never goes back, and the use is no earlier than the read
   of the copy, the copy is what a fresh read gives at its use where nothing
   changes beyond what the stamp counts, up to the use
   (`Kept.History.stored_eq_of_holds`). It is what a fresh read gives at
   some moment from the stamp to its use, the use being no earlier than the
   stamp, where no change is under way when the numbers are read
   (`Kept.History.exists_stored_eq_of_holds`). Where a change is under way
   then, the copy can be the state before it, and an example has such a
   copy. Copies of a user's reach and of what the records give, which hold
   what their stamps count and were read no later than their use, are a
   fresh read for the user at the use, where what is stored never goes back,
   the stored copy of the reach holds what the memberships give, and neither
   that copy, nor the scope that the records give any actor, nor the policy
   that they give an actor of the user's reach changes beyond what the
   stamps count, up to the use (`Kept.freshFor_of_stamped`). That is the
   theorem from a stamp to an answer, and the equality is proved under those
   conditions. A copy within a greatest age holds every change that was
   stored that long before its use (`Kept.History.written_le_of_age`). An
   answer of one policy is kept under the values of the keys that the policy
   names, and for an entity under which records were passed as well
   (`Policy.entityKey`, `Policy.messageKey`,
   `Policy.allowsEntity_congr_entityKey`,
   `Policy.allowsMessage_congr_messageKey`). Examples show kept policies and
   kept limits that are out of date where a request reads them and where it
   does not, a copy of a reach from before a membership was removed, a
   version that is overwritten, a change that is under way when a stamp is
   read, a number that is written first, a writer that stops, a write that
   puts old data back, a request that is answered from copies while the
   policy of an actor whom the user does not reach changes, another while
   the record of such an actor is removed, a request that is allowed as
   before a change which is under way when its numbers are read, and a
   request that is allowed from copies of different moments where the plain
   check refuses at every moment (`SenecaAccess/KeptExamples.lean`). The
   step reads fourteen points beyond the words of the rulings. The
   specification's README says each where it states it, and the description
   of the step's pull request lists them. Among them: what is kept has the
   shape of what a fresh read gives, a history is of moments, of changes in
   the order in which they are stored and of how far one number counts, the
   order of loading.md section 5 is a hypothesis, and "as new as the stamp"
   is read in two ways. That a writer or a reader keeps the order, that no
   write overwrites blindly, a number that is kept in several copies, when
   the stored copy of a reach holds what the memberships give, a combination
   that is read at different moments while something in it changes, how long
   a stamp is good for, which records a request reads, when a kept entity is
   current, and a key for an answer of the rule in a context are not stated.
9. **A worked example.** The issue tracker of [queries.md](queries.md), with
   each query's condition and list proved by `decide`. The step is done
   (`SenecaAccess/TrackerExamples.lean`). It works the tracker in the set-up
   that queries.md gives under the scope rule, with the paper's eleven
   requests. For each request the examples give what the plain check
   answers. For each list they give the condition of the request, what a
   store gives for it, and whether that is already the list. Each condition
   and each answer is the one that queries.md has. Most of the examples are
   proved by `decide`. The others apply a theorem, of an earlier step or of
   this one, hold by the definitions, or are proved in full. The example
   showed one thing missing from step 5. The pinned policy of the user's
   reach is not covered for a load in the context of either of requests 2
   and 3: the guests' grant on a derived value is left and is not covered.
   So the theorem for a covered policy does not give that the conditions of
   those requests are exact, though neither condition has a clause for that
   grant. The step adds six theorems to `SenecaAccess/Known.lean` for it. An
   entity of the request that is within the context and satisfies the sure
   condition of the policy's part is allowed
   (`Directory.allowsEntityIn_of_holds_sufficientIn`). So the condition of a
   request in a context is exact where that sure condition is weaker than it
   (`Directory.allowsEntityIn_iff_holds_conditionIn_of_weaker`). What a
   store gives for it is then already the list, where the store can test the
   condition and makes that test as the specification does, and each entity
   that the application's query matches is an entity of the request
   (`Directory.read_conditionIn_eq_visibleIn_of_weaker`). With the guard
   list and the bounds, where the sure condition for the policies that are
   asked with the guard list is weaker than the condition for those
   policies, an entity of the request is allowed exactly when it satisfies
   that condition and every bound that applies allows it
   (`Directory.allowsEntityBounded_iff_holds_conditionIn_of_weaker`). Each
   of these four is under the three conditions of the pinned policy. The
   sure condition is weaker where it is the same condition as the condition
   of the pinned policy, given what the context's condition fixes, with what
   is settled folded away (`Directory.sufficientIn_weaker_of_eq`), and so
   where the pinned policy is covered
   (`Directory.sufficientIn_weaker_of_covered`). With them the examples
   show, for requests 1, 2 and 3, that what the exact store gives for the
   condition is already the list, whichever issues of the request the
   application's query matches. One example applies the form with the guard
   list and the bounds, where no limit is configured. The step states no
   rule, and it reads nothing of the rulings that steps 1 to 8 do not read.
   The examples differ from the paper in five places. The paper moves the
   issue of request 9 to a project `p3`, of which its set-up keeps no
   record, and a save that names an actor with no record is refused
   (statement 37). So the examples make the paper's two points with a move
   to `p1`, and show the move to `p3` beside them, also where the
   organisation grants the save. They add a project `q0` of `o1`, they name
   the reporter's plain field `reporter_id`, and they take a limit of two
   where request 3 has a page of twenty. And they have the application work
   out `assignee` for an issue that is open and is assigned to the user,
   where the paper does not say for which issues it does. The indexes of
   each request and the plans by key of dynamodb.md section 9 are not
   worked. Neither are these: the order of request 1, a store of request 3
   that drops an issue with no `confidential` field or that compares
   loosely, which fields the check of request 5 reads and a kept entity
   there, the fourth clause of request 6 as the application's query folds
   it, a merge by id or in order of what the reads of the parts give,
   reading on for a limit with a store that is read in parts, the helper
   token of request 7, the declaration of request 8 on a list that the issue
   keeps and a list that the application narrows by the ids that it holds, a
   derived value of request 9 that is worked out for each of the two issues,
   a prepared router for request 11, and the paper's first set-up. A
   condition has no test that a list contains a value.

## 9. How parity is kept

- **Theorem first.** No faster method is implemented before its theorem is
  merged. The page on the plain check lists each method with its theorem.
- **Rows.** The specification's build writes its worked cases out as rows: a
  policy, a request, a store, and the answer or the list. The plugin's tests
  run every row twice, on the plain check and on the faster methods, and
  both must give the row's answer. patrun already shares rows between its
  definition and its two ports in this way.
- **Random cases.** The plugin's tests also make policies, requests and
  stores at random, and compare its two paths. The same cases can be put to
  the specification itself, built as a program. Cedar is tested against its
  Lean model in that way.
- **A switch and a watch.** Each faster method can be turned off. A watch
  mode runs the plain check beside the faster methods and reports any
  difference.

## 10. What can go wrong

- **A store that compares more strictly** than the specification drops an
  entity the plain check allows. The contract of section 7 is the guard, and
  each store needs a test of it.
- **A write that goes round the plugin** leaves a helper field wrong. A
  helper that is wrong can drop an entity. So helpers need a way to be
  checked and rebuilt, and are not used on a store that other code writes
  to. An attribute that an index needs on every entity is in the same case.
  dynamodb.md section 5 lets it serve a plan only once every stored item has
  been checked to carry it.
- **Something kept that is out of date** gives an old answer. Ruled
  (statement 18): with the stamps of loading.md section 5, a change takes
  effect at the next request, and the later messages of one request use the
  numbers read at its start.
- **A limit applied before the check** returns short pages, and a count
  taken in the store tells the actor how many entities it may not see.
- **A change between the check and the write.** An entity can change after
  it is checked and before it is written or removed. The plain check has the
  same gap. Closing it needs the store to test the condition again as it
  writes.
- **A count from the store** reads no entity, so no final check stands
  behind it. It is the one answer that rests on the store alone, and it is
  right only where the condition is exact.
- **A message with no identification** has no policy. The existing plugins
  let it through, which is the wrong default for this one. Treating it as
  the system's own, as statement 24 rules, trusts every action in the
  process not to send its work from the root instance. By statement 44 such
  work meets no bound of a place either.
- **Identification that an action can replace** makes every check worthless.
  Until the core protects it, the plugin is only as strong as the least
  careful action.
- **A message that repeats an earlier id** is answered from the core's
  history, by a task that runs before the identification is settled, and so
  before a check placed where section 5 proposes. The sender of the repeat
  then gets a result that was worked out for another. A message that claims
  to be a later step of a prior chain passes round a wrapped action in a
  like way. interception.md section 6 has both, as they were run, and
  proposes a change to the core for the first.
- **A check that fails open.** The core lets a message through where a task
  throws a value that is not an `Error`. Proposed: the plugin's task catches
  everything and refuses.
- **A divert that the core outgrows.** By statement 16 the plugin diverts a
  message whose check has to wait, and runs its action by hand. That rests
  on behaviour of the core that the core does not promise to keep, so a
  release of the core can break it while the core's own tests pass. The
  plugin needs tests of its own for each thing that the divert relies on,
  run against each release of the core that it supports.
- **A message that is checked by the rule itself.** By statement 27 a pair
  of an exclusion whose fact is missing is not met for a message that names
  no entity. So an exclusion, or a bound written as "everything but", that
  tests a system value keeps a message out only where the core fills that
  value for every request.
- **A refusal that ends the process.** A message that a plugin sends through
  its own instance carries `fatal$`, and the core ends the process where one
  is refused. The system's own messages are of this kind.
- **A check that loads through the root instance** hangs a gated message
  until it times out. Proposed: the check loads through the instance of the
  message it is checking.
- **Two writers at once.** A policy number raised by a read and then a
  write, or a reach written over another writer's change, leaves old data
  under a new number. loading.md section 5 makes each write conditional and
  raises the number by an atomic add. A writer that finds the users below an
  actor by a read that may be a moment out of date passes over a user who
  joined a moment before. The same section has a writer read strongly
  consistent.
- **A writer that stops part way.** A change whose data is written and whose
  number is not raised is in force for some services and not for others.
  loading.md section 5 bounds that. A kept copy is read again after a stated
  time. A change of membership is recorded before it starts and held as a
  lease, which each of its writes tests, so that another process finishes it
  and the first writer then writes nothing more.
- **A place that sets its own limits.** The record of an organisation, a
  project or a user places itself by its own id. So a role held in the place
  could clear its bound or name another policy as the place's own, and a
  user could name the user's own policy. contexts.md section 5 has those
  writes, and the creation of the record, checked from above. That the
  policy and the bound are named from above is ruled (statement 42), and so
  is which policy such a record may name (statement 48).
- **A bounded credential that gets free of its bound.** A request that the
  bound allows may write a credential, write the stored policy that the
  bound names, or leave work that is sent later without the credential.
  contexts.md section 7 states the condition. Ruled (statement 43): the
  configuration lists the kinds that such a request may not write. A kind
  left off the list is a way out, so the list is only as good as whoever
  writes it. This part of bounds is the least settled.
- **A message that acts beyond its context.** A scoped policy can grant any
  message, and an organisation that writes its own policies can grant one to
  its own role. An action that is not confined to the context it is given is
  then open to that role. Ruled (statement 45): a list in the configuration
  names the messages for which only a policy that is held everywhere is in
  force. A message that is left off the list is not guarded.
- **A list in pages.** A cursor that marks how far the store has read passes
  over entities that were read and not given. One that marks only the last
  entity dealt with never passes a run that the store's filter drops and
  that costs more than a budget to read. A page that is cut inside a run of
  entities which tie on the order passes over the rest of the run. Two reads
  that are merged can give an entity twice. dynamodb.md section 5 has the
  rule for each.
- **A read that is not by key** is a scan, on a store that charges for every
  item. Ruled (statement 17): the planning rule of dynamodb.md refuses it.
  Proposed: a denial in the store's own access control makes a scan a failed
  call.
- **An index that trails its table** shows an entity as it was a moment ago,
  and the final check then runs on that. Ruled (statement 76): a list may be
  as out of date as its index, and parity is stated against what the index
  shows. A setting, for a kind of entity that needs it, reads each item
  again from the table before it is checked, at one read unit more for each
  item.
- **A policy that holds outside its scope.** Under contexts.md the stored
  policy of a scoped actor needs no id to say where it holds, and its scope
  comes from the record of its owner. A wrong ownership field on that record
  moves every grant of the policy. A record that lacks a field which its
  kind must carry counts as no record, so that a role which lost its
  `org_id` is held nowhere. An actor that is held everywhere is kept in by
  no scope, so an id forgotten in one of its patterns is a leak, as it was
  for every policy in the first draft.
