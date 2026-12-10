# How policies are loaded and built

This is a working paper. Nothing in it is adopted until the maintainer rules
on it. It adds detail to [plan.md](plan.md), on a point the maintainer
raised: how a policy is loaded and built, within the framework of the Lean
specification. It writes no Lean.

The specification starts today with a policy in hand. Its pages say that
which permissions an actor holds "is worked out before the policy is asked".
This page sets out the steps that come before: from the identification that
a message carries to a policy that can be asked. For each step it says
whether the step waits on a store, what can be kept between messages, and
what the specification would define and prove.

It uses the rule of [contexts.md](contexts.md) for which policies are in
force, and the costs of [dynamodb.md](dynamodb.md). Where the step that
waits can sit in Seneca is the subject of
[interception.md](interception.md).

## 1. What is stored

Four kinds of record are read. The application owns the first three. The
fourth is worked out from them.

- **A stored policy.** It has an id, a version and a list of clauses. A
  clause is a pair: the patterns it grants, and the patterns it excludes
  from that grant. A pattern is a set of pairs of a key and a typed value.
  The specification already proves that this flat form loses nothing: every
  policy, however it was put together, allows exactly what its list of
  clauses allows (`Policy.clauses`, `Policy.allows_iff_clauses`). A stored
  policy names no actor. Under the rule of contexts.md it holds no id of an
  organisation or a project either, so one stored policy serves the same
  role everywhere.
- **An actor's record.** Its kind and id, its ownership fields, and the id
  of the stored policy it owns. The ownership fields, with the kind and id,
  give the actor its scope. Where bounds are adopted, it may name a second
  stored policy as its bound.
- **A membership.** A member actor and the actor it is a member of.
- **The reach of a user.** Every actor the user reaches by membership, in
  any number of steps. Each is listed with the scope it is held in and the
  id of its policy. This is a copy, kept flat so that one read finds it.
  Whoever writes a membership or an actor's record keeps it true. It carries
  a version that changes whenever its content does.

Proposed: a version of a stored policy is never changed once written. A
change writes a new version and moves a pointer. A copy kept under the id
and the version can then never be out of date. Only the pointer can.

## 2. The steps

| Step | From | To | Waits on a store | Kept under |
|---|---|---|---|---|
| 1. Identify | the meta data of the message | the acting user's id, the operation context | no | nothing |
| 2. Resolve | the user's id | the user's reach | yes, one read | the user's id and the version of the reach |
| 3. Select | the reach, the context, and for an entity its ownership fields | the actors in force | no | the reach's key and the context |
| 4. Fetch | the ids and versions of the policies in force | the stored policies | yes, unless kept | the policy's id and version |
| 5. Build | a stored policy | a policy as the specification has it, or an error | no | with step 6 |
| 6. Prepare | a policy | a patrun router | no | the policy's id and version |
| 7. Ask | the prepared policies in force and the facts | yes, no or an error | only for the facts of an entity | see plan.md section 6 |

Two steps wait: resolving the reach, and fetching a stored policy that is
not kept. A stored policy is shared by many actors and changes rarely, so a
process fetches each version once. A reach belongs to one user and changes
when a membership does. So for a process that has been running a while, the
only wait in steps 1 to 6 is the first message of a user, or the first after
that user's reach changed.

The facts of step 7 wait as well, for an entity that has to be read. That
wait is separate, and plan.md section 6 and dynamodb.md deal with it.

## 3. Each step, and what the specification would say

### Identify

The message carries ids only: the acting user, and the operation context as
one id at most for each kind. The policy does not travel. Proposed: the
gateway also stamps the request with two versions that it read, as section 5
explains. A stamp is a number. It grants nothing.

The specification takes these as given. It proves nothing about where they
come from, and plan.md section 5 says what the plugin needs of the core for
them to be trusted.

### Resolve

The reach of a user is the user and every actor that a chain of memberships
leads to, each with the scope it is held in.

To define: an actor as a kind and an id; a scope; a membership as a pair of
actors; "reaches" as the closure of membership; the scope an actor is held
in along a path; and a function that lists the reach from a finite set of
memberships and records. To prove:

- the function lists exactly the actors reached, and ends, whatever cycles
  the memberships hold;
- the order of the list, and an actor listed twice, change no answer
  (`Policy.allows_merge`, `Policy.allows_union_comm`);
- a new membership never takes an actor out of a reach.

The flat copy is a faster method, and has the usual condition. It is
**faithful** when it lists exactly the actors reached, and gives each the
scope and the policy that the walk would give. Where the copy is faithful,
every later step gives what a walk of the memberships would give. Keeping it
faithful is an obligation on whoever writes memberships. A test can check
it: walk the memberships, and compare.

### Select

contexts.md gives the rule. The policy of a reached actor is in force for a
request when the request lies in a scope the actor is held in. An entity
lies in a scope by its own ownership fields, and a message that names no
entity by the context. The step is a function of the reach, the context and
the ownership fields of the entity. It reads no store.

To define: the three sorts of kind; a scope and a context, each giving a
kind one id at most; "lies in"; "in force". To prove: the statements of
contexts.md section 6. Two of them shape this step.

- An actor outside the reach is never in force, whatever the context says.
  So naming an actor in a context cannot bring in a policy that the user
  does not hold.
- An actor whose scope contradicts the context is in force for nothing
  within it. So it is passed over before any policy is fetched, and the
  context decides which policies are loaded.

### Fetch and build

A stored policy becomes a policy of the specification in three moves.

1. The clauses are put together: each clause is a grant with its exclusion,
   and the clauses are merged. To define: this function, here called
   `Policy.ofClauses`. To prove: the policy it gives allows a query exactly
   when some clause grants the query and does not exclude it. That follows
   from `Policy.allows_merge`.
2. The result is passed through `Policy.define`. A policy that names a key
   that a policy may not name is refused with an error
   (`Policy.define_eq_ok_iff`). plan.md proposes that a pattern that gives
   one key twice is refused there as well.
3. Each granted pattern is given the ids of the scope the actor is held in,
   as contexts.md section 5 describes. To prove: the pinned policy allows a
   request exactly when the request lies in the scope and the policy as
   stored allows it.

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
its parts does. So an implementation asks each prepared policy in force in
turn, and stops at the first that allows.

### Prepare

A policy is prepared once for each version, and every user who holds it
shares the result. Two forms rest on the specification.

- **A router for each clause.** The granted patterns of a clause go in one
  patrun router, and its excluded patterns in another. The router finds
  something exactly when the patterns permit the query
  (`Permission.find_toRouter_isSome_iff`), where each pattern gives each key
  once (`Permission.WellKeyed`).
- **One router for all clauses.** Every granted pattern goes in one router,
  with the number of its clause as its data. patrun's `collect` returns the
  data of every pattern that matches (`Patrun.Router.collect_spec`). The
  clauses it names are the ones that grant, and each is then tested against
  its own exclusion. This asks one router where the first form asks one for
  each clause. Its theorem is new, and short.

In both forms an exclusion is asked as the specification asks it: a pair
whose fact was left out counts as met (`Policy.asked`). plan.md section 6
says how a prepared exclusion keeps to that.

### Ask

Unchanged from plan.md section 4, with one difference. The policies asked
are those in force for the request, and for a list they are found for each
entity.

## 4. Open values in a stored policy

A grant such as "an issue assigned to the acting user" names the user. A
pattern holds values, and cannot compare a field with another fact
(`no_policy_relates_two_keys`). There are three ways to store such a grant.

- **A policy for each user**, with the id written in as a value:
  `@assignee_id: 'u0'`. This is what [queries.md](queries.md) does. It needs
  no new idea. It stores one policy for each user, and a change to the grant
  rewrites them all.
- **An open value.** A stored pattern may leave a value open, marked as "the
  acting user's id". Building fills it. The policy that is asked holds a
  plain value, as now. One stored policy serves every user.
- **A derived value.** The application works out `%assigned_to_actor`, and
  declares the condition that goes with it for a list, as plan.md section 6
  proposes. Nothing changes in how a policy is stored.

Proposed: allow an open value for the acting user's id alone. The scope of
the owning actor already does this work for the ids of an organisation or a
project. The Lean would define a stored pattern whose values are either a
value or the mark, and a function that fills it. An id is still a value, and
never part of a key.

A prepared policy can still be shared. The pattern goes in the router
without its open pair. `collect` returns every pattern that matches, and the
open pair of each is then tested against the user's id. To prove: that this
is the filled pattern's answer.

## 5. What is kept, and how it is known to be current

| Kept | Under | Goes out of date |
|---|---|---|
| a prepared policy | the policy's id and version | never |
| a user's reach | the user's id and the reach's version | when a newer version is written |
| the actors in force | the reach's key, the context and the entity's ownership fields | with the reach |
| which version of each policy is current | the policy's id | when a new version is published |

Only the last column needs care. There are three ways to know that a kept
reach, and the kept pointers to policies, are current.

- **A small read for each request.** The gateway reads two numbers when a
  request arrives: the version of the user's reach, and one number that
  changes whenever any policy is published. It stamps the request with both.
  Each service that handles a message of that request uses what it keeps
  where the stamps match, and reads again where they do not. So a change of
  membership or of policy takes effect at the next request, as the
  specification's pages say now. The gateway reads the records of the actors
  that the context names in the same call, to check the context. dynamodb.md
  gives the cost.
- **A notice of change.** Whoever writes a membership or a policy sends a
  message, and each process drops what it keeps. A notice can be lost or
  late, so this needs the next way as its guard.
- **A bounded delay.** A kept copy is used for a stated time without asking.
  This is the cheapest and the weakest. Question 11 of README.md proposes
  that it is not the default.

To prove, once and for all three: where what is kept equals what a fresh
read would give, every answer is the same. The first way makes that
condition true by a read. The other two make it true most of the time, and
the specification would say so in those words.

The records of one request are read at slightly different moments: the
reach, then perhaps a policy. A membership and a policy that both change in
between can be seen in a combination that never existed. The harm is small,
because each read is of a state that did exist, and a request that races a
change could as well have arrived a moment earlier. It is stated here so
that nobody assumes otherwise. A store that can read several records in one
transaction closes the gap where a use needs that.

A stamp that is forged is no worse than an identification that is forged. A
sender who can write the meta data can already name another user.

## 6. Where the waiting sits

- **At the edge, for every request:** the small read of the two versions and
  of the context's actors. The gateway's own hooks can wait, so this needs
  nothing new.
- **In any service, on the first message of a user or after a change:** the
  read of the reach, and of any policy version not yet kept. This is the
  wait that the check itself has to make, and interception.md is about how.
- **In any service, for an entity operation:** the read of the entity, where
  the answer needs its fields and the operation does not already return it.

A service that receives a message with matching stamps and has everything in
memory makes the whole check without waiting. That is the common case, and
it has to stay as fast as it is now.

## 7. When a step fails

Every failure refuses. None allows.

- **A store that cannot be read.** The request is refused with an error that
  says the policy could not be found. Nothing kept is used in place of a
  read that failed, unless the bounded delay was chosen.
- **A stored policy that cannot be defined.** Proposed: its actor then holds
  no policy, the request goes on with the others in force, and the error is
  reported to the operator. Fewer grants can only refuse more
  (`Policy.AllowsOperation.mono`). The other choice is to refuse every
  request of every user who holds it.
- **A bound that cannot be loaded or defined.** Every request in its scope
  is refused. A bound takes away, so leaving it out would allow more.
- **A membership whose actor has no record.** That actor holds no policy and
  has no scope. It is passed over.
- **A reach that is too large to read or keep.** The request is refused, and
  the limit is configuration. dynamodb.md says what size costs.

## 8. What this adds to the Lean

These replace steps 1 and 2 of plan.md section 8, and add to step 8.

1. **Stored policies.** A stored policy as a list of clauses; building it;
   the theorem that the built policy allows what its clauses allow; an open
   value and filling it, if that is ruled in; the prepared form with one
   router for all clauses.
2. **Actors and reach.** An actor, the three sorts of kind, a scope, a
   membership, "reaches", the scope an actor is held in, the function that
   lists a reach, and its theorems. The flat copy and what it is for it to
   be faithful.
3. **The context and the policies in force.** The context, "within", "lies
   in", "in force", the pinned policy, and the check in a context for each
   operation and for a list. The theorems of contexts.md section 6. Bounds,
   if they are ruled in.
4. **Kept copies.** For a reach and for a pointer to a policy, "equal to a
   fresh read", with the theorem that follows, as step 8 of plan.md has it.

## 9. Questions this raises

These add to the questions of [README.md](README.md). All stay open.

- **Is a version of a stored policy fixed once written?** Proposed: yes.
- **Does the gateway stamp each request with the two versions?** Proposed:
  yes. It costs one small read for each request and makes every kept copy
  safe to use.
- **May a stored policy leave the acting user's id open?** Proposed: yes,
  for that id alone.
- **What becomes of a stored policy that cannot be defined when it is
  loaded?** Proposed: its actor holds no policy, and the error is reported.
- **Who writes the flat copy of a reach?** Proposed: the plugin, in the
  actions that write a membership, so that the application cannot forget.
