# How policies are loaded and built

This is a working paper. Nothing in it is adopted until the maintainer rules
on it. It adds detail to [plan.md](plan.md), on a point the maintainer
raised: how a policy is loaded and built, within the framework of the Lean
specification. It writes no Lean.

The specification starts with a policy in hand, or with a stored policy and
the id of the acting user, from which it builds one (`StoredPolicy.build`).
Its pages say that which permissions an actor holds "is worked out before
the policy is asked".
This page sets out the steps that come before: from the identification that
a message carries to a policy that can be asked. For each step it says
whether the step waits on a store, what can be kept between messages, and
what the specification would define and prove.

It uses the rule of [contexts.md](contexts.md) for which policies are in
force, and the costs of [dynamodb.md](dynamodb.md). Where the step that
waits can sit in Seneca is the subject of
[interception.md](interception.md).

**Rulings of 2026-12-11, 2026-12-14, 2026-12-15 and 2026-12-16.** The
maintainer ruled on five of this page's questions on 2026-12-11, and on the
other three on 2026-12-16. [Section 9](#9-questions-this-raises) marks them.
A ruling of 2026-12-14 adds to the third point, and one of 2026-12-15 takes
the place of a part of it.

- The gateway stamps each request with two numbers, the version of the
  user's reach and one policy number (question 2).
- A change takes effect at the next request, and not at the next check. A
  kept copy is used only where it is as new as the stamp, the later messages
  of one request use the numbers read at its start, and a kept copy is read
  again after a minute whatever the numbers say (question 3).
- A stored pattern may leave a value open for the acting user's id, and for
  that id alone. Building fills it (question 4). Ruled on 2026-12-14: an
  exclusion may leave a value open, as a grant may. The first ruling had a
  policy with an open value not built for a user whose id is the text `*`.
  Ruled on 2026-12-15, in place of that: an actor whose id is that text, a
  user among them, counts as having no record, and such a user is allowed
  nothing.
- A stored policy that cannot be defined when it is loaded leaves its actor
  with no policy, and a bound that cannot be defined refuses (question 5).
- The kept copy of a reach holds memberships alone. The scope and the policy
  of each actor are read from the actors' records (question 8).
- A version of a stored policy is fixed once it is written. A change writes
  a new version and moves the head of the policy (question 1, 2026-12-16).
- The plugin writes the kept copy of a reach, in its own actions that write
  a membership. The actions that write an actor's record raise the policy
  number in the same way, and a change of membership is recorded before it
  starts (question 6, 2026-12-16).
- The policy number is one number for the installation, kept in several
  copies where the rate of requests needs it (question 7, 2026-12-16).

Nine other rulings bear on this page. The rule of contexts.md is the rule
for contexts. Bounds are wanted, all three sorts. A policy is refused when
it is defined where a pattern gives one key twice, or names a system value
of a kind. The gateway sets the operation context, and each service
completes it. A message that names no entity is asked by the rule itself, so
an exclusion is asked as it is written there. A record of an actor that
lacks an ownership field which its kind must carry counts as no record.
Seneca's core is not changed to let an inward task wait: the wait sits in
the divert of [interception.md](interception.md) section 4. And two rulings
of 2026-12-12: a granted pattern may name a field that building pins, and
is left out of a form in which its value differs from the pin, and a stored
policy is an entity that carries the ownership fields of the organisation
that wrote it, or none.

What these rule is adopted. Where a passage below still says "proposed" of
one of them, the ruling stands. The rest of the page is proposed.

## 1. What is stored

Proposed, but for three points that are ruled: a record of an actor that
lacks an ownership field which its kind must carry counts as no record, the
reach of a user copies memberships alone, and a stored policy is an entity
that carries the ownership fields of the organisation that wrote it, or
none. The application owns the first four kinds of record. The fifth is
worked out from them.

- **A version of a stored policy.** It has the policy's id, a version number
  and a list of clauses. A clause is a pair: the patterns it grants, and the
  patterns it excludes from that grant. A pattern is a set of pairs of a key
  and a typed value. The specification already proves that this flat form
  loses nothing: every policy, however it was put together, allows exactly
  what its list of clauses allows (`Policy.clauses`,
  `Policy.allows_iff_clauses`). A stored policy names no actor. Under the
  rule of contexts.md the policy of a scoped actor needs no id of an
  organisation or a project to say where it holds, so one stored policy
  serves the same role everywhere. A stored policy is an entity. It carries
  the ownership fields of the organisation that wrote it, or none, as ruled
  on 2026-12-12 (contexts.md section 5).
- **The head of a stored policy.** The policy's id, and the number of its
  current version.
- **An actor's record.** Its kind and id, its ownership fields, and the id
  of the stored policy it owns. The ownership fields, with the kind and id,
  give the actor its scope. The configuration says which ownership fields
  the record of each kind must carry, and a record that lacks one counts as
  no record. A record may name a second stored policy as its bound.
  contexts.md section 5 says who may write the fields that name the two.
- **A membership.** A member actor and the actor it is a member of.
- **The reach of a user.** Every actor the user reaches by membership, in
  any number of steps. Each is listed with the actors that led to it. This
  is a copy of memberships, kept as one record so that one read finds it and
  no reader sees it half written. It copies nothing from an actor's record.
  The scope that an actor is held in, and the policy it owns, are worked out
  from the actors' records each time. So a change to an actor's record
  rewrites no reach. Whoever writes a membership keeps the copy true. It
  carries a version, a number that only grows. A small record beside it, its
  head, holds that number alone, so that the number can be read without the
  whole.

A version of a stored policy is never changed once written. A change writes
a new version and moves the head. A copy kept under the id and the version
can then never be out of date. Only the head can.

One more number is kept, the **policy number**. It grows whenever the head
of a policy moves, or an actor's record is written or removed. Section 5
says what it is for.

## 2. The steps

Proposed.

| Step | From | To | Waits on a store | Kept under |
|---|---|---|---|---|
| 1. Identify | the meta data of the message | the acting user's id, the operation context, the stamps | no | nothing |
| 2. Resolve | the user's id | the user's reach, and the records of its actors | yes, one read, and one more for records not kept | the reach under the user's id and its version, the records under the policy number |
| 3. Complete | the context | the completed context, or the fact that it is not consistent | yes, one read, unless the records are kept | the policy number |
| 4. Select | the reach with its records, the completed context, and for an entity its ownership fields | the actors in force, each with the scope it is held in | no | the same, with the policy number |
| 5. Fetch | the ids of the policies in force | their heads, and the stored versions | yes, unless kept | the policy number, and the policy's id and version |
| 6. Build | a stored version | a policy as the specification has it, or an error | no | with step 7 |
| 7. Prepare | a policy | patrun routers | no | the policy's id and version |
| 8. Ask | the prepared policies in force and the facts | yes, no or an error | only for the facts of an entity | see plan.md section 6 |

Three steps wait: resolving the reach, completing the context, and fetching
a head or a version that is not kept. A process that keeps nothing makes up
to four reads in turn for its first message: the reach, the records of its
actors, the heads of their policies, and the versions. Each needs what the
one before found. The records of the actors that the context names are asked
for with the reach, since the message names them. A stored policy and an
actor's record are shared by many users and change rarely, so a process
fetches each once, and makes one read for a user who is new to it. A reach
belongs to one user and changes when a membership does. So for a process
that has been running a while, the waits in steps 1 to 7 are these: the
first message of a user, the first after that user's reach changed, and the
first after anything was published.

The facts of step 8 wait as well, for an entity that has to be read. That
wait is separate, and plan.md section 6 and dynamodb.md deal with it.

## 3. Each step, and what the specification would say

Proposed, step by step.

### Identify

The message carries ids only: the acting user, and the operation context as
one id at most for each kind. The policy does not travel. Proposed: the
message also carries two stamps, which are numbers that the gateway read, as
section 5 explains. A stamp grants nothing.

The specification takes these as given. It proves nothing about where they
come from, and plan.md section 5 says what the plugin needs of the core for
them to be trusted.

### Resolve

The reach of a user is the user and every actor that a chain of memberships
leads to, each with the scope it is held in.

To define: an actor as a kind and an id; a scope; a membership as a pair of
actors; "reaches" as the closure of membership; the scope an actor is held
in along a path; and a function that lists the reach from a finite set of
memberships and records. The walk stops at an actor that has no record: that
actor is not in the reach, and nothing is reached through it. To prove:

- the function lists exactly the actors reached, and ends, whatever cycles
  the memberships hold;
- the order of the list, and an actor listed twice, change no answer
  (`Policy.allows_merge`, `Policy.allows_union_self`);
- a new membership never takes an actor out of a reach.

The kept copy is a faster method, and has the usual condition. It is
**faithful** when it lists exactly the actors that the memberships reach,
each with the actors that led to it. It may list an actor that has no
record. That actor is dropped, with whatever is reached only through it,
when the records are read, and so is an actor whose record lacks a field
that its kind must carry. The scope that each actor is held in is then
worked out along the paths, as contexts.md section 2 defines it. Where the
copy is faithful, every later step gives what a walk of the memberships
would give. Keeping it faithful is an obligation on whoever writes
memberships. A test can check it: walk the memberships, and compare.

### Complete

The records of the actors that the context names are read. Where each has a
record and they agree, they give the completed context. Otherwise the
context is not consistent, and point 6 of the rule in contexts.md applies:
the completed context gives the user alone. Each service that checks a
message does this itself, from records that it keeps under the policy
number. The gateway does not, and section 6 says why.

To define: "consistent" and the completed context. To prove: statement 6 of
contexts.md section 6, on what a user with no part in a context can learn
from it.

### Select

contexts.md gives the rule. The policy of a reached actor is in force for a
request when the request lies in a scope the actor is held in. An entity
lies in a scope by its own ownership fields. A message that names no entity
lies in a scope by the completed context, in which the acting user is the
user where the context names none. The step is a function of the reach, the
completed context and the ownership fields of the entity. It reads no store.

To define: the three sorts of kind; a scope and a context, each giving a
kind one id at most; "lies in"; "in force". To prove: the statements of
contexts.md section 6. Two of them shape this step.

- An actor outside the reach is never in force, whatever the context says.
  So naming an actor in a context cannot bring in a policy that the user
  does not hold.
- An actor that is held only in scopes which contradict the completed
  context is in force for nothing in it. So it is passed over before any
  policy is fetched, and the context decides which policies are loaded.

### Fetch and build

A stored policy becomes a policy of the specification in three moves.

1. The clauses are put together: each clause is a grant with its exclusion,
   and the clauses are merged. The specification defines this function
   (`Policy.ofClauses`), and proves that the policy it gives allows a query
   exactly when some clause grants the query and does not exclude it
   (`Policy.allows_ofClauses`).
2. The result is passed through `Policy.define`. A policy that names a key
   that a policy may not name is refused with an error, and so is one with
   a pattern that gives one key twice, as ruled on 2026-12-11
   (`Policy.define_eq_ok_iff`, `Policy.Definable`). One more refusal is
   ruled: a pattern that names a system value of a kind. The specification
   states it where the configuration names kinds (`Policy.defineIn`,
   `Policy.defineIn_eq_ok_iff`).
3. Each granted pattern is given the ids of a scope that the actor is held
   in, once for each such scope. A granted pattern may already name a field
   that this move pins. Where the values agree, nothing is added. Where they
   differ, the pattern is left out of that form, since it can match nothing
   that lies in the scope. So no pattern gives a key twice. That is ruled
   (2026-12-12). contexts.md section 5 describes the two forms. One is for a
   message that names no entity, pinned on the system values of the
   completed context. The other is for a request on an entity. It is built
   for the kind of entity, and pinned on the fields by which that kind of
   entity carries each kind of the scope. The specification proves, for
   each form, that the pinned policy allows a request exactly when the
   request lies in the scope and the policy allows it
   (`Policy.allowsEntity_pinnedEntity`,
   `Policy.allowsMessage_pinnedMessage`). It proves that under the
   conditions that contexts.md section 6 names: the system values say
   where the request is, the facts about the request state no ownership
   field, the scope gives no kind the id `*`, and for a message the scope
   names only kinds of the configuration.

The first two moves are also made when a policy is written to the store, so
a policy that cannot be defined is never stored. They are made again when it
is loaded, because the store can be written by other code.

The third move is how the rule is stated, and it need not be how it is run.
By its theorem, an implementation tests that the request lies in the scope,
and then asks the policy as stored. So nothing is built for one actor or one
user alone.

The policy in force is the merge of the pinned policies of the actors the
user reaches (`Policy.merge`). It need not be built as one value either.
`Policy.allows_merge` says that the merge allows a query exactly when one of
its parts does, and `Policy.asked_merge` says the same of a policy as it is
asked about an entity. So an implementation asks each prepared policy in
force in turn, and stops at the first that allows.

### Prepare

A policy is prepared once for each version, and every user who holds it
shares the result. Two forms rest on the specification.

- **A router for each clause.** The granted patterns of a clause go in one
  patrun router, and its excluded patterns in another. The router finds
  something exactly when the patterns permit the query
  (`Permission.find_toRouter_isSome_iff`), where no pattern has an empty key
  and each gives each key once (`Permission.WellKeyed`). The patterns of a
  policy that was defined are such (`Policy.Definable.wellKeyed_patterns`).
  The specification states the form (`Policy.allows_iff_find`,
  `Policy.allowsEntity_iff_find`).
- **One router for all clauses.** Every granted pattern goes in one router.
  A router keeps one data value for a pattern (`Router.get_add_same`), and
  two clauses can grant the same pattern. So the data of a pattern is the
  list of the clauses that grant it. patrun's `collect` returns the data of
  every pattern that matches (`Patrun.Router.collect_spec`). The clauses so
  named are the ones that grant, and each is then tested against its own
  exclusion. This asks one router where the first form asks one for each
  clause. The specification has its theorem (`Policy.allows_iff_collect`,
  `Policy.allowsEntity_iff_collect`).

In both forms, for a request on an entity, an exclusion is asked as the
specification asks it: a pair whose fact was left out counts as met
(`Policy.asked`). plan.md section 6 says how a prepared exclusion keeps to
that. For a message that names no entity an exclusion is asked as it is
written, by the ruling of 2026-12-11, and a router of the exclusion as
written is right.

### Ask

Unchanged from plan.md section 4, with one difference. The policies asked
are those in force for the request, and for a list they are found for each
entity.

### Bounds

Bounds are ruled in (2026-12-11), all three sorts of contexts.md section 7.
A bound is a stored policy. It is fetched, built, prepared and kept as any
other.

- **The bound of a place** is named by the record of its actor, which is an
  organisation or a project. For a message that names no entity, they are
  the organisation and the project that the completed context gives, and the
  step Complete has read their records. For an entity they are the
  organisation and the project that its ownership fields name. So a list
  reads the record of each organisation and project that its entities name,
  once, and keeps them under the policy number.
- **The bound of a user** is named by the record of the acting user, which
  the step Resolve has read with the reach. It applies to every request that
  the user makes. Where support staff act as a user, the credential of the
  impersonation names the staff member. That member's record is read as
  well, and both bounds apply.
- **The bound of a credential** is named by the credential's record, which
  has a version as a reach has. The identification names the credential by
  its id. The gateway reads that record to identify the user, and stamps its
  version beside the other two numbers. A service keeps the parts of the
  bound under the credential's id and that version.

A request is then allowed when a policy in force allows it and every bound
that applies allows it (`Policy.both`). The specification states that
(`Directory.AllowsOperationBounded`, `Directory.AllowsMessageBounded`),
with the bound that a record names as it is built for the acting user
(`Policy.boundByIn`).

## 4. Open values in a stored policy

A grant such as "an issue assigned to the acting user" names the user. A
pattern holds values, and cannot compare a field with another fact
(`no_policy_relates_two_keys`). There are three ways to store such a grant.

- **A policy for each user**, with the id written in as a value:
  `@assignee_id: 'u0'`. It needs no new idea. It stores one policy for each
  user, and a change to the grant rewrites them all.
- **An open value.** A stored pattern may leave a value open, marked as "the
  acting user's id". Building fills it. The policy that is asked holds a
  plain value, as now. One stored policy serves every user.
- **A derived value.** The application works out `%assignee`, and declares
  the condition that goes with it for a list, as plan.md section 6 has it.
  That an application may declare such a condition was ruled on 2026-12-14.
  This is what [queries.md](queries.md) does. Nothing changes in how a
  policy is stored.

Ruled on 2026-12-11: an open value is allowed, for the acting user's id
alone. The scope of the owning actor already does this work for the ids of
an organisation or a project. The Lean defines a stored pattern whose values
are either a value or the mark, and a function that fills it
(`StoredValue`, `StoredPattern.fill`). An id is still a value, and never
part of a key.

Ruled on 2026-12-14: a value may be left open in an exclusion, as in a
grant. "Any expense but the acting user's own" is then written once for
every user. One hazard is recorded with the ruling. Where a policy is built
with the id as a number and the entities hold it as a text, the exclusion
does not apply, and more is allowed. So the calling code builds a policy
with the id in the form in which the entities hold it. The other choices
were that building refuses a stored policy whose exclusion leaves a value
open, and that building refuses an id which is not a text wherever a value
is left open.

Ruled on 2026-12-11 as well: a policy that has an open value is not built
for a user whose id is the text `*`. A pattern reads that text as the star,
which takes any value. Filled with it, "an issue assigned to the acting
user" would be a grant on every issue that is assigned to anyone. So
building gives an error for that user, and the actor holds no policy for
that user, as section 7 has it for a policy that cannot be defined. A policy
with no open value is built as for any user. For every other id, the filled
pattern matches exactly where the rest of the pattern matches and each open
key holds the user's id (`StoredPattern.matches_fill_iff`,
`StoredPolicy.build`).

Ruled on 2026-12-15, in place of that ruling: an actor whose id is the text
`*`, a user among them, or whose record gives a kind that text as its id,
counts as having no record. It is in no reach, nothing is reached through
it, and such a user is allowed nothing. So no policy is built for such a
user, with an open value or without, and the plugin refuses to save such a
record. The other choices were to keep the actor in the reach with its
policy out of force in a scope that gives a kind that text, and to ask its
policy by the rule for each request. The specification states the ruling
(`Kinds.NoActor`, `Directory.StarFree`, `Kinds.StarRecord`): among the
records such a user has an empty reach, so no policy is asked for it. That
is how the specification reads "no policy is built". `StoredPolicy.build`
itself is as the earlier ruling had it, whatever directory it is used
with: for that id it gives the error `BuildError.star` for a policy that
has an open value, and builds one that has none as for any other user. The
specification does not make the build refuse every policy for that id.
That is its own choice, and it has not been put to the maintainer.

contexts.md leans on the open value. By the ruling on its question 2, an
entity which an organisation owns holds a user's id in a plain field, and a
role of the organisation grants "the acting user's own" by an open value on
that field.

A prepared policy can still be shared. The pattern goes in the router
without its open pair, and its data holds the open pairs beside the number
of the clause. `collect` returns every pattern that matches, and each open
pair is then tested against the user's id. The specification proves that
this is the filled pattern's answer
(`StoredPolicy.exists_collect_grantRouter_iff`,
`StoredPolicy.allows_iff_collect_of_build`). The data there holds the keys
that were left open, since the acting user's id is the one value that can
be.

## 5. What is kept, and how it is known to be current

| Kept | Under | Goes out of date |
|---|---|---|
| a prepared policy | the policy's id and version | never |
| a user's reach | the user's id and the reach's version | when a higher version is written, or at its greatest age |
| the records of actors, and the heads of policies | the policy number | when the number grows, or at their greatest age |
| the actors in force | the reach's version, the policy number, the completed context and the entity's ownership fields | with the reach or the number, or when a copy it was worked out from is read again |

There are three ways to know that what is kept is current. Ruled
(2026-12-11): the first is the one used.

- **A small read for each request.** When a request arrives, the gateway
  reads two numbers: the version of the user's reach, from its head, and the
  policy number. It stamps the request with both. Each service that handles
  a message of that request uses a kept reach whose version is at least the
  stamp's, and reads the reach again otherwise. It uses its kept heads and
  actors' records where it read them under a policy number that is at least
  the stamp's, and reads them again otherwise.
- **A notice of change.** Whoever writes a membership or a policy sends a
  message, and each process drops what it keeps. A notice can be lost or
  late, so this needs the next way as its guard.
- **A bounded delay.** A kept copy is used for a stated time without asking.
  This is the cheapest and the weakest. It was put to the maintainer as the
  other choice, and was not taken.

The first way is safe only with an order of writing and of reading. The
order is proposed.

- **A writer puts the data first and the number last.** A new version of a
  policy is written, then the head is moved, then the policy number is
  raised. An actor's record is written, then the policy number is raised. A
  reach is written whole, with its new version inside, and then its head.
- **A kept copy has a greatest age.** A writer that stops between the data
  and the number leaves the old number standing. A service that keeps the
  old data would then go on using it, while a service that keeps nothing
  reads the new, until some other change raised the number. So a kept reach,
  record or head is read again once it is older than a stated time, a minute
  by default, whatever the numbers say. Whatever was worked out from a copy
  is dropped when that copy is read again, and the actors in force are of
  that sort. That time then bounds how long a change that was written and
  not announced goes unseen.
- **A change of membership writes the membership first.** Its writer then
  finds the users that the change touches: the member, where that is a user,
  and otherwise every user below it, by walking down the memberships as they
  are stored. For each of those users it works the reach out by the rule
  below: the stored version is read first, and the memberships are walked up
  from the user after. Both walks are strongly consistent reads. Take two
  changes made at the same time. The writer whose membership was stored
  second makes both its walks after the first was stored, so it sees it. A
  walk that may be a moment out of date breaks this. A user who joined a
  role a moment before is then passed over by the writer that takes the role
  out of a group, and keeps that group's policies.
- **A change of membership is finished by another process where its writer
  stops.** Such a change can touch the reach of many users. It is complete
  when the last reach and its head are written. The writer first stores a
  record of the change, which names the member. It holds that record as a
  lease, which it renews while it works, and removes it after its last
  write. Each write of the change is made on the condition that its writer
  still holds the lease, in one transaction with that test. So a writer that
  has lost the lease writes nothing more, however late it finds that out.
  This asks the store for a write that is conditional on another record. A
  record whose lease has run out counts as left behind, and the plugin looks
  for such records at a stated interval. A process that finds one takes the
  lease first. It then finds the users as a writer does, works their reaches
  out again and writes them and their heads. It works from the memberships
  as they are stored, and never from what the record says was to be written.
  So finishing an old record undoes no later change. A change that still
  cannot be finished after a stated number of tries is reported to the
  operator, and the head of each reach that could not be written is moved
  on. A service then finds that reach older than its stamp, and refuses the
  user until the reach is written.
- **A reader takes the number first and the data after.** The gateway reads
  the numbers. A service reads the data later, when it finds that a stamp is
  ahead of what it keeps. What it then keeps, it keeps under the stamp of
  the request that began the read, and never under a higher stamp that
  another request brought while the read was under way. A reach that is
  still older than its stamp after that read is not used, and the request is
  refused.
- **No write overwrites blindly.** A version of a policy is written only
  where none is stored under that id and number. A reach is worked out from
  the memberships as they are stored, and never by changing the stored
  reach. Its writer reads the stored version first and the memberships
  after. It writes only where the stored version is still the one it read,
  and a writer that finds otherwise reads and works the reach out again. So
  a reach that was left wrong is put right by the next writer. Its new
  version is above its head's. A head is moved only to a higher number. An
  actor's record carries a version, and is written only where the stored
  version is still the one that was read. The policy number is raised by an
  atomic add in the store, and never by a read and then a write. Without
  these, two writers at once can leave old data under a new number.
- **Every one of these reads is strongly consistent.** A read that may be a
  moment out of date can return the old number after a change, or the old
  data after the new number.

With that order, data read after a number is at least as new as the state
that the number stood for. A service can hold data that is newer than its
stamp. That is the state of a moment later, and never an older one. Without
the order, a service can read a new number and then an old head, keep the
old head under the new number, and use it until the next change.

Three smaller points.

- A user with neither a reach record nor a head has the reach of the user
  alone. A user who is removed keeps a head, with a higher version and an
  empty reach, so that a kept copy of the old reach is not taken as current.
  Where the gateway finds no head, the stamp says so, and a service then
  takes the reach of the user alone, whatever it keeps.
- A stamp is good for a stated time, a few seconds by default. A service
  that meets an older one reads the numbers itself. So a chain of messages
  that runs long does not keep the state of its start.
- The specification's pages say today that a change of membership "takes
  effect at the next check". With stamps it takes effect at the next
  request, which is weaker: the later messages of one request use the
  numbers read at its start. That is accepted, by the ruling of 2026-12-11.

To prove, once and for all three ways: where what is kept equals what a
fresh read would give, every answer is the same. The specification states
that, with which policies and which bounds a request reads
(`SenecaAccess/Kept.lean`). This paper had the first way make that condition
true as of the moment the gateway read the numbers. It does not, quite. With
the order above, a copy that is as new as a stamp, and is kept under a
number which was read no later than its data, holds every change that the
stamp's number counts, where the number rises with what it counts and never
falls in it, and what is stored never goes back
(`Kept.History.holds_of_numbered`, `Kept.History.Rises.counted_le`). Where
no change is under way when the numbers are read, such a copy is what a
fresh read gives at some moment from then to its use, what is stored never
going back, and the use being no earlier than the read of the copy and no
earlier than the reading of the numbers
(`Kept.History.exists_stored_eq_of_holds`). Where a change is under way
then, with its data written and its number not yet raised, the copy can be
the state before the change, which a fresh read no longer gives. That is the
state that the number stood for. The specification's examples have such a
copy, and a request that is allowed from one as before the change. The
copies of a request are together a fresh read of the moment of use where
each holds what its stamp counts and was read no later than the use, what is
stored never goes back, the stored copy of the reach holds what the
memberships give, and neither that copy, nor the scope of any actor, nor the
policy of an actor of the user's reach changes beyond what the stamps count,
up to the use (`Kept.freshFor_of_stamped`). The specification takes the
order as hypotheses, and it does not state the rule that no write overwrites
blindly: in its model a write that puts old data back is a change like any
other. The other two ways make the condition true most of the time, and the
specification would say so in those words.

The records of one request are read at different moments: the numbers, then
perhaps the reach, then perhaps a head. Each record read is a state that did
exist. The combination may never have: a request can meet a membership as it
was before one change with a policy as it is after another. The window is
the life of one request. It is stated here so that nobody assumes otherwise.
The specification's examples have such a request: it is allowed, and the
plain check refuses it on what is stored at every moment
(`SenecaAccess/KeptExamples.lean`). A store that can read several records in
one transaction closes the gap where a use needs that.

A stamp that is forged is no worse than an identification that is forged. A
sender who can write the meta data can already name another user.

## 6. What the gateway does, and where the waiting sits

Steps 2 to 4 are ruled (2026-12-11), and the rest is proposed. For each
request, the gateway:

1. finds the acting user, as `seneca-gateway-auth` does now, and puts the
   user's id in the identification;
2. sets the operation context from what the client names, as ids;
3. reads, in one batch and strongly consistent, the two numbers: the head of
   the user's reach, and the policy number;
4. stamps the identification with the two numbers and the time;
5. removes what a client may not set, as it removes `id$` now.

The gateway reads numbers, and no data. The context is completed by each
service that checks a message, from the records of the actors that the
context names. The service keeps those under the policy number, as it keeps
any actor's record. Reading those records at the gateway, in the same batch
as the numbers, would break the order of section 5. A batch read promises no
order among its items. So it can return a record as it stood before a
change, beside the number as it stands after. A context completed from that
record would then travel under a current stamp.

The gateway's own hooks can wait, so none of this needs anything new.

A message that begins elsewhere has no gateway: one from a timer, a
scheduled job or the set-up of a plugin. Where such a message carries an
identification, the code that starts it does steps 3 and 4, or the first
service does, while it diverts the message. Where it carries none, it is the
system's own, as the ruling of 2026-12-11 on plan.md section 5 has it. The
system's policy is configuration, so nothing is loaded for it and it needs
no stamp.

The waits, then:

- **At the edge, for every request:** the small read of step 3.
- **In any service, on the first message of a user or after a change:** the
  read of the reach, and of any actor's record, head or version not yet
  kept. The records of the actors that the context names are among them.
  This is the wait that the check itself has to make. By the ruling of
  2026-12-11 it is made in the divert of interception.md section 4, since
  the core's inward task cannot wait.
- **In any service, for an entity operation:** the read of the entity, where
  the answer needs its fields and the operation does not already return it.

A service that receives a message whose stamps are met by what it keeps
makes the whole check without waiting. That is the common case, and it has
to stay as fast as it is now.

## 7. When a step fails

Proposed: a failure refuses, and does not allow. The one exception is the
last in the list. Two points are ruled (2026-12-11): what becomes of a
stored policy that cannot be defined, and of a bound that cannot be.

- **A store that cannot be read.** The request is refused with an error that
  says the policy could not be found. Nothing kept is used in place of a
  read that failed.
- **A stored policy that cannot be defined.** Its actor then holds no
  policy, the request goes on with the others in force, and the error is
  reported to the operator. Fewer grants can only refuse more: an exclusion
  sits inside its own policy, so leaving a whole policy out of the merge
  takes away its grants and nothing else (`Policy.allows_merge`,
  `Policy.allowsEntity_union`, `Policy.AllowsOperation.mono`). The other
  choice is to refuse every request of every user who holds it.
- **A bound that cannot be loaded or defined, or whose owner has no
  record.** Every request in its scope is refused, or every request of the
  user it is named for, or every request made with the credential that
  carries it. A bound takes away, so leaving it out would allow more.
- **A membership whose actor has no record.** The walk stops there. That
  actor is not in the reach, and nothing is reached through it. So a missing
  record can only take policies away.
- **An actor's record that lacks a field its kind must carry.** It counts as
  no record, as ruled on 2026-12-11. Otherwise a role that lost its `org_id`
  would be held everywhere.
- **A reach whose head is missing.** The stamp says that there is none, and
  the user has the reach of the user alone.
- **A reach that is older than its stamp after a fresh read.** The request
  is refused. A change of membership that cannot be finished leaves its
  users in that state on purpose.
- **An actor's record that names a policy or a bound which its ownership
  fields do not give.** The actor holds no policy, and such a bound refuses
  every request that it would apply to, as contexts.md section 5 proposes.
- **A reach that is too large to read or keep.** The request is refused, and
  the limit is configuration. dynamodb.md section 11 gives the limit that
  DynamoDB sets.
- **A writer that stops part way.** This failure does not refuse at once. A
  change to a policy or to an actor's record that was written and not
  announced is seen by every service within the greatest age of a kept copy.
  A change of membership is finished by another process. Until then a
  service that keeps the old state answers by it. So a grant that was taken
  away can go on allowing for that time, as section 5 has it.

## 8. What this adds to the Lean

Proposed. These fill in steps 1, 2 and 8 of plan.md section 8. The first two
items are its step 1, and both are done. So is the refusal of a pattern
that gives one key twice (`Policy.KeyedOnce`, `Policy.Definable`). The
first item has its prepared form (`Policy.ofClauses`, `StoredPolicy.build`,
`Policy.allows_iff_collect`, `StoredPolicy.allows_iff_collect_of_build`).
The second has the reach and its kept copy (`Directory.HeldIn`,
`Directory.reach`, `Directory.Covers`, `Directory.Faithful`,
`Directory.heldIn_withMemberships`).

1. **Stored policies.** A stored policy as a list of clauses; building it;
   the theorem that the built policy allows what its clauses allow; an open
   value and filling it, as question 4 is ruled; the prepared form with one
   router for all clauses.
2. **Actors and reach.** An actor, the three sorts of kind, a scope, a
   membership, "reaches", the scope an actor is held in, the function that
   lists a reach, and its theorems. The kept copy and what it is for it to
   be faithful.
3. **The context and the policies in force.** The context, "consistent", the
   completed context, "within", "lies in", "in force", the pinned policy in
   its two forms, and the check in a context for each operation and for a
   list. The theorems of contexts.md section 6. Bounds, all three sorts.
4. **Kept copies.** For a reach, a head and an actor's record, "equal to a
   fresh read", with the theorem that follows, as step 8 of plan.md has it.
   The order of writing and reading, with writes that do not overwrite
   blindly, is stated as the condition under which the first way gives that
   equality. The theorem is about writers that finish. Section 5 says what
   bounds the harm of one that does not. The step is done
   (`SenecaAccess/Kept.lean`). The order is a hypothesis there, and what it
   gives is that a copy which is as new as a stamp holds every change that
   the stamp counts, under the conditions that section 5 names. That section
   says where that falls short of the equality. Writes that do not overwrite
   blindly are not stated there, beyond the versions of a policy
   (`Kept.Versions.Fixed`). A writer that does not finish is in the
   examples, with the greatest age (`Kept.History.written_le_of_age`).

## 9. Questions this raises

These add to the questions of [README.md](README.md). All eight are ruled:
2, 3, 4, 5 and 8 on 2026-12-11, and 1, 6 and 7 on 2026-12-16.

1. **Is a version of a stored policy fixed once written?** Ruled, on
   2026-12-16: yes. A change writes a new version and moves the head of the
   policy. A prepared policy that is kept under the policy's id and version
   is then never out of date, and only the head has to be known to be
   current. The other choice was a stored policy that is changed where it
   stands, with no versions.
2. **Does the gateway stamp each request with the two numbers?** Ruled: yes.
   It costs one small read for each request, and it lets a service know
   whether what it keeps is current. The gateway reads the numbers and no
   data, and each service completes the context itself.
3. **Does a change take effect at the next request, and not at the next
   check?** Ruled: yes. A request is answered as of the moment it arrived,
   and the later messages of one request use the numbers read at its start.
   A kept copy is read again after a minute whatever the numbers say, which
   bounds the harm of a writer that stops part way. Still proposed: a stamp
   is good for a few seconds.
4. **May a stored policy leave the acting user's id open?** Ruled: yes, for
   that id alone. Building fills it, so the policy that is asked holds plain
   values, and one stored policy serves every user. The other choices were
   a derived value that the application works out, and a policy for each
   user. A policy that has an open value is not built for a user whose id
   is the text `*`, which a pattern would read as the star. Ruled on
   2026-12-15, in place of that last sentence: an actor whose id is that
   text counts as having no record, and such a user is allowed nothing.
5. **What becomes of a stored policy that cannot be defined when it is
   loaded?** Ruled: its actor holds no policy, the request goes on with the
   other policies in force, and the error is reported to the operator. A
   bound that cannot be defined refuses instead, since a bound takes away.
   The other choice was to refuse every request of every user who holds the
   policy.
6. **Who writes the kept copy of a reach?** Ruled, on 2026-12-16: the
   plugin, in its own actions that write a membership, so that the
   application cannot forget. The actions that write an actor's record raise
   the policy number in the same way. A change of membership is recorded
   before it starts, so that another process finishes one that stops part
   way. The other choices were the application, which calls the plugin to
   work the copies out again, and no stored copy at all.
7. **Is the policy number one number?** Ruled, on 2026-12-16: yes, one for
   the installation, kept in several copies where the rate of requests needs
   it. A change anywhere makes every service read again the heads and the
   records that it keeps. The other choice was a number for each
   organisation, which a request with an empty context cannot use.
8. **Does the reach copy what an actor's record holds?** Ruled: no. It
   copies memberships alone. The scope and the policy of each actor are read
   from the actors' records, which are kept under the policy number. A
   change to a record is then one write, and it takes effect at the next
   request. The other choice copies them into each reach. A process that
   keeps nothing then makes one read less in turn, and a change to an
   actor's record rewrites the reach of every user who reaches that actor.
