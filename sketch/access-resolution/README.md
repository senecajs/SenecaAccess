# Resolving access quickly, and keeping to the specification

Working papers. The maintainer ruled on 54 of their 64 questions, between
2026-12-11 and 2026-12-16, and each question says whether it is
ruled. What is ruled is adopted. The rest is proposed, and nothing of it is
adopted. The specification under [spec/](../../spec/README.md) takes six
things from these papers. One is the principle that they serve, [The plain
check and faster
methods](../../spec/README.md#the-plain-check-and-faster-methods). Four
are rulings, each stated there as it was ruled: the check of a message that
names no entity ([Messages that name no
entity](../../spec/README.md#messages-that-name-no-entity)), the refusal of
a pattern that gives one key twice ([Keys](../../spec/README.md#keys)), a
stored policy that leaves the acting user's id open ([Stored
policies](../../spec/README.md#stored-policies)), and the reach of a user
with a kept copy of it ([Actors and
reach](../../spec/README.md#actors-and-reach)). The sixth is a faster
method, [the prepared
policy](../../spec/README.md#the-prepared-policy). No ruling names its
forms. They are what [plan.md](plan.md) section 6 and
[loading.md](loading.md) sections 3 and 4 propose, and the specification
states them as its own and proves each.

The maintainer's request of 2026-12-10 set out how access is to be resolved:
a message is seen by the core's own mechanisms, its identification finds the
policies of its actors, an operation context says which actors are current,
and ownership fields say who owns an entity without granting anything. It
asked for a plan, in words, for extending the Lean specification to cover
this, and for faster methods that keep to it.

The maintainer replied the same day, kept the questions below open, and
added detail on four points: the check has to wait while a policy loads, an
operation context adds policies, the loading and building of a policy need
to be set out, and the plan has to run on DynamoDB with no scan of a table.
The last five pages of the table take those up.

On 2026-12-11, 2026-12-12, 2026-12-14, 2026-12-15 and 2026-12-16 the
maintainer ruled on 54 of the 64 questions, on sixteen points that the Lean
raised, and on six readings that the Lean had made on its own. Three rulings
went against what these papers proposed: Seneca's core is not changed, all
three sorts of bound are wanted, and a message that names no entity is
checked by the rule itself. Each page opens with the rulings that bear on
it, and [plan.md section 1](plan.md#1-what-was-set-out) has them all, as its
statements 15 to 82. The ten questions that are still open are for the
plugin and the stores, and no step of the Lean waits on them.

| Page | What it holds |
|---|---|
| [plan.md](plan.md) | The plan: the model to add, the plain check as a procedure, each faster method with what it must prove, the store's contract, the Lean in nine steps, and how parity is kept |
| [queries.md](queries.md) | A worked example: eleven requests on issues and projects, each taken through the plan. The specification works them as examples, in the set-up under the scope rule (`spec/SenecaAccess/TrackerExamples.lean`) |
| [prior-art.md](prior-art.md) | How other systems list what a subject may see, and what to take from them |
| [seneca-today.md](seneca-today.md) | What Seneca's core and its plugins do today, with citations |
| [interception.md](interception.md) | A second reading of the core for every way to hold a message while a policy loads, the six ways that wait today, a small change to the core that was tried, with [its patch](inward-wait.diff), and what a check has to guard against |
| [contexts.md](contexts.md) | What it means for an operation context to add policies: the rule proposed, what it relies on, the rules it was tested against, and bounds |
| [use-cases.md](use-cases.md) | 22 cases worked through those rules |
| [loading.md](loading.md) | How a policy is loaded and built: what is stored, the eight steps, how a kept copy is known to be current, what the gateway does, and what each adds to the Lean |
| [dynamodb.md](dynamodb.md) | What DynamoDB can do, a rule for planning every list on keys, the eleven requests planned with their cost, and what the store for DynamoDB lacks |

The Lean is written in the nine steps of [plan.md section
8](plan.md#8-the-lean-in-order). It states what is allowed, what a list is,
and the hypothesis under which a faster method gives the same answer. No
step waits on a question that is still open. The first step is done, in four
parts: `Policy.define` refuses a policy with a pattern that gives one key
twice, a stored policy is built for an acting user, whose id it may leave
open (`StoredPolicy.build`), a policy is asked of patrun routers, which is
the prepared policy (`Policy.allows_iff_collect`), and the reach of a user
gives the policy that applies (`Directory.reach`, `Directory.applies`). The
second step is done as well, in four parts: the operation context with the
policies in force, the pinned policy, bounds, and saves. Six rulings of
2026-12-15 changed what those parts state, and the Lean has each of them:
plan.md section 8 names them. The third, fourth, fifth and sixth steps are
done too: what an answer depends on, the store with its conditions, the
policy's condition, and declared conditions with helper fields. So is the
seventh: limits, order and counts. So is the eighth: kept copies. So is the
ninth: the issue tracker of queries.md, worked as examples
(`spec/SenecaAccess/TrackerExamples.lean`). With it the nine steps are done.

## The plan in short

- **The model.** An actor is a kind and an id, and owns a policy. The policy
  that applies to a request is the merge of the policies of the acting user
  and of every actor the user reaches by membership. Ruled: each of those
  policies holds only inside the scope of the actor that owns it. The scope
  is the actor's own kind and id, where that kind is carried or chosen, and
  the ownership fields of the actor's own record (contexts.md section 2).
  The operation context names one current actor of a kind at most. It is
  completed from the records of the actors it names. Where those disagree,
  the completed context gives the user alone, and a message in it lies in no
  organisation. An entity is within the context when its ownership fields
  hold the ids of the completed context. A request on an entity is allowed
  when the entity is within the context and a policy in force allows it. So
  ownership can refuse, and can say where a policy holds, and can never
  grant. A request must also be allowed by every bound that applies to it:
  the bound of a place, of a user or of a credential.
- **The plain check** is the reference: find the policy, gather the facts,
  ask. For a list it checks every entity the query matches. A message that
  names no entity is asked by the rule itself, on the message, the system
  values and the actor's record.
- **Faster methods**, each with a theorem that it changes no answer: a
  prepared policy for each actor; kept policies, memberships, entities and
  answers; an answer before an entity is read; reading only the fields a
  policy names; and, for a list, a condition sent to the store.
- **The condition for a list** has two parts. The context's part is the
  ownership fields set to the context's ids. The policy's part is what is
  left of each granted pattern once the message, the system values and the
  actor's record are known: an "or" of "and"s of tests on the entity's own
  fields. It is sound, so the final check on each entity read is still made
  and changes nothing but time. Where it is also exact, the store applies
  the order, the limit and the count.
- **Parity.** A method is stated and proved before it is implemented. The
  specification's cases are written out as rows that the plugin runs on both
  paths. Each method has a switch.
- **Waiting.** For a process that keeps nothing, loading a user's policies
  is up to four reads in turn: the user's reach, the records of its actors,
  the heads of their policies, and the stored versions. A process keeps what
  it loads. So a user who is new to it costs one read, and a check waits
  only on the first message of a user or after a change. Six ways to wait
  work today. Four wrap something, one replaces a function inside the core,
  and the sixth covers only the requests of a gateway. A change of about 60
  lines would let an inward task wait, and was tried on a copy of the core.
  Ruled: the core does not take it. The plugin checks from memory, loads
  policies at the gateway, and diverts a message where the memory is cold.
- **A store that reads by key.** Every list is planned as reads on declared
  keys, and clauses of the condition that share a key share a read. A
  request that cannot be planned so is refused before the store is read.
  Each request reads within a budget and returns a cursor.

## Questions for the maintainer

Each says whether it is ruled. A question that is ruled gives the ruling, of
2026-12-11 unless it says otherwise, and one that is open gives what the
plan proposes. Twenty-two are ruled: 1 to 7, 10 to 13, 16 to 18 and 20 to
26, with 8 in part. The other four are open: 9, 14, 15 and 19. They are for
the plugin and the stores, and no Lean step waits on them. [plan.md section
1](plan.md#1-what-was-set-out) has each ruling as a numbered statement.
[The questions that the reply of 2026-12-10
adds](#questions-added-by-the-reply) follow the list.

1. **Which policies apply in an operation context?** The reply set the
   direction: an operation context adds policies. Ruled: the scope rule. A
   policy holds only inside the scope of the actor that owns it. An entity
   says where it lies by its ownership fields, and a message that names no
   entity is placed by the completed context. The other choice was that the
   context alone decides, and the application sends one request for each
   project. See [contexts.md](contexts.md).
2. **May a pattern test the operation context?** Ruled: no. The core writes
   the completed context as system values named for each kind, such as
   `$org`. The pairs that test them are added only when a policy is built
   for its owner's scope. A stored pattern names none, and a policy whose
   pattern does is refused when it is defined.
3. **Is being within the context a rule of its own?** Ruled: yes. An entity
   outside the current context is refused, whatever the policy says.
   Otherwise the context would place only a message that names no entity. A
   list could then not be narrowed by it, since an entity outside the
   context could still be allowed.
4. **When is an entity within the context?** Ruled: for each kind the
   completed context gives, and the kind of entity is configured to carry,
   the field equals that id. A missing value is not a match. A kind the
   completed context does not give puts no condition.
5. **Is the acting user part of the operation context?** Ruled: no. The user
   is identified apart, and a context names `user` only where the work is on
   the user's own entities. For a message that names no entity, where the
   context names no user, the acting user is the user of the context, so
   that the user's own policy is in force for it.
6. **How is a guest, or an administrator, of one organisation modelled?**
   Ruled: as a member of an actor that stands for that role in that
   organisation, and that owns the role's policy. That actor lies in the
   organisation by the `org_id` of its own record, and not by membership.
   Membership is followed through any number of steps. There is no flag that
   passes every check: an administrator is an actor with a wide policy.
7. **What becomes of a message with no identification?** Ruled: one that
   began in this process is the system's own, and is checked against a
   policy the configuration gives the system. One that arrived from outside
   is refused. The other choices were to refuse all of them, or to pass all
   of them as the plugins do now.
8. **May the core change?** Its inward tasks cannot wait, so a check that
   loads a policy or an entity cannot run there. The plan proposed that the
   core gain an inward step that may wait, and a way to place a task before
   the subscribers. Ruled, against that: the core does not take the change.
   The plugin works alone. It checks from memory, loads policies at the
   gateway, and diverts a message where the memory is cold. Open:
   [interception.md](interception.md) asks for four smaller changes to the
   core: to the replay of a kept result, to a refused `fatal$` message, to
   the outward list, and to a task that fails with a value that is not an
   `Error`. They are its questions 3, 5, 6 and 7, and are to be put again
   for a plugin that works alone.
9. **Where is the identification kept, and is it trusted from a transport?**
   Proposed: ids only, kept by the core where an action cannot replace them.
   A receiving service trusts a transport as it does now, and that is stated
   as an assumption.
10. **Who sets the operation context, and is it checked?** Ruled: the
    gateway sets it, for each request, from what the client names. Each
    service that checks a message completes it from the records of the
    actors it names. It is checked for consistency alone: those records have
    to agree with it and with each other. One that fails is not refused. It
    is answered as the context that names its user alone: a message in it
    lies in no organisation and no project, and its action is given none. It
    is not checked against membership, as the first draft proposed.
11. **May a kept policy or membership be out of date?** Ruled: a change
    takes effect at the next request. Each user's reach carries a version,
    and one policy number grows whenever a stored policy or an actor's
    record changes. The gateway reads both numbers for each request and
    stamps it, and a kept copy is used only where it is as new as the stamp.
    The later messages of one request use the numbers read at its start. A
    kept copy is read again after a minute, whatever the numbers say. Still
    proposed: that holds where every write is conditional, the number is
    raised by an atomic add, and every read is strongly consistent, a
    writer's, the gateway's and each service's. A change of membership whose
    writer stops part way is finished by another process. A change of
    membership that touches many users is complete only when the last reach
    is written. See [loading.md](loading.md) section 5.
12. **What does a limit mean?** Ruled, on 2026-12-15: the first entities,
    in the order asked for, that the actor may load. A count counts only
    those, and is taken from the store only where the condition is exact. A
    load by a query, and a remove of one match, take the first entity the
    actor may load or remove. On every store a page goes on from a cursor,
    and a number of rows to skip is refused. The other choices were to keep
    a number of rows to skip on a store that has one, and to let the store
    apply the limit to what the query matches, before the check. Ruled
    earlier, for a store that reads by key: each request reads within a
    budget and returns a cursor. A page is the next part of that list. It
    may be shorter than the limit, or empty, without being the end. The end
    of a list is a reply with no cursor. Still proposed: the cursor marks
    the place before which every entity has been dealt with. That is how
    far the store has read only where nothing it returned is left over. See
    [dynamodb.md](dynamodb.md) section 5.
13. **Ownership fields on create and update.** Ruled. Every save completes
    the ownership fields from the records of the actors they name, so that
    an entity carries every kind of where it lies. The save is refused
    where they disagree, where an actor that they name has no record, or
    where the kind of entity has no field for a kind that they give. Ruled
    on 2026-12-12: a create fills each empty ownership field from the
    completed context, and the entity as it will be stored is the one
    checked. A value that the client gives is kept, and must still lie
    within the context. It follows from the rule that an update cannot
    change a field of a kind that the context names, since the stored
    entity and the updated one are both within the context. See
    [contexts.md](contexts.md) section 3.
14. **The store's own driver and language.** Proposed: refused, unless a
    permission grants that message by name.
15. **A refused load by id.** Proposed: it answers as if nothing was found,
    so that a refusal does not tell that the entity exists.
16. **What may the plugin ask of a store?** Ruled, on 2026-12-14: each
    store declares whether it can test "one of", "or" and "not". The
    condition is made weaker for a store that cannot, which is still sound,
    and the plain check runs on what is read. A store that reads by key
    declares its keys and indexes, with the attributes that each requires,
    and may refuse a request that none of them serves. The other choices
    were to send only pairs of a field and a value, and to narrow a list
    only where the store tests the whole condition exactly.
17. **May the plugin write helper fields on entities?** Ruled, on
    2026-12-14: yes, where the configuration declares one for a kind of
    entity, under names the plugin reserves. On DynamoDB a helper is one
    string or number with an index of its own, and not a list. A helper
    serves no list until every stored entity has been checked to carry it,
    and helpers stand for the patterns of grants alone. The other choices
    were no helper fields, and helpers for every kind with no declaration.
18. **May the application declare a condition for a derived value?**
    Ruled, on 2026-12-14: yes, and a declaration may say "exactly when".
    The theorem takes it as a hypothesis, and the application's tests carry
    it. The final check still runs on every entity that is read, so a wrong
    declaration can drop an entity from a list and can never add one. A
    count that is taken in the store rests on the declaration alone. The
    other choices were no declarations, and a declaration that the plugin
    also compares with the derived value of each entity it reads.
19. **Does SenecaAccess replace seneca-owner and seneca-perm?** Proposed:
    yes. In seneca-owner without its role system, a matching ownership field
    is the whole permission, which the request forbids. seneca-perm keeps
    its permissions on the user's record, and has a flag that passes every
    check.
20. **May a pattern give one key twice?** Ruled: no. A policy with such a
    pattern is refused when it is defined. The question said that a router
    keeps one value for a key, and that the specification reads such a
    pattern as one that matches nothing, so the two would differ. That is
    so where the pattern gives the key two different exact values. A
    pattern that gives a key a value, and the star as well, matches where
    the key has that value, and a router keeps the pair that is given last.
    The specification has the refusal (`Policy.KeyedOnce`,
    `Policy.Definable`, `Policy.define`).
21. **May nothing be denied for everyone?** An exclusion takes away only
    from the policy it is written in, so the merge cannot say that an
    organisation is suspended. The first draft proposed to accept that.
    Ruled: bounds, all three sorts. A bound is a second policy that a
    request must also be allowed by. An organisation or a project may have
    one, and so may a user and a credential. The bound of a credential is
    stated with the condition under which it holds: no request that it
    allows can cause one that is free of it. Ruled on 2026-12-12: that
    condition is kept by a list in the configuration, of the kinds of
    entity that no request made with a bounded credential may create or
    change. The bound of a place binds support staff as it binds any user,
    and no bound applies to the system's own messages. See contexts.md
    section 7.
22. **What does a remove of every match do where some are refused?**
    Ruled, on 2026-12-15: it removes those that pass and leaves the rest,
    and the caller is not told of them. It becomes a read of the matches, a
    check of each as a remove, and a remove of each that passes. The other
    choices were to refuse the whole remove where any match is refused, and
    to refuse every remove of every match.
23. **What becomes of a broken name in an entity that is never read?** The
    plain check gives an error for it, and a faster method that does not
    read the entity cannot. Ruled, on 2026-12-14: parity is stated for a
    store in which every entity is well named, and the plugin checks the
    names on every save. An entity that was written before the plugin was
    installed, or behind its back, is outside what is proved. The other
    choices were that no faster method may pass over an entity, and that a
    list leaves out an entity with a broken name.
24. **May the application pass a record once for a whole list?** Ruled, on
    2026-12-14: yes, where it would pass that same record with every
    entity. The theorem takes that as a hypothesis, and the application
    vouches for it. A pair on the record is then settled before the store
    is read. The other choices were a record with each entity only, and
    only the record of an actor that the completed context names.
25. **Are nine Lean steps, each its own pull request, the right size and
    order?** Ruled: yes, the nine steps of
    [plan.md](plan.md#8-the-lean-in-order) in their order. A large step may
    be split into several pull requests, each with its own independent
    review. Step 1 is done as three: stored policies, the prepared policy,
    and actors and reach.
26. **How is a message that names no entity checked?** Ruled: by the rule on
    the message. The message, the system values and the actor's record are
    the facts, and the policy is asked about them by the rule itself
    (`Policy.Allows`). A fact that is missing is not counted as met in an
    exclusion. So an exclusion that tests a system value which the core did
    not fill is not met, and the message passes. The plan had proposed the
    entity check with no entity, in which a pair of an exclusion whose fact
    was left out counts as met. The ruling went against that. The
    specification now defines the check (`Policy.AllowsMessage`).

## Questions added by the reply

Each page ends with its own questions. Each question there says whether it
is ruled, and gives the ruling or what the page proposes. Thirty-two of
the 38 are ruled. In short, by each page's own numbers:

- **[interception.md](interception.md#9-questions-this-raises), seven.**
  Ruled: 1, 2 and 4. (1) Does the core take the change that lets an inward
  task wait? (2) What does the plugin do before then? (3) Is a replayed
  message checked? (4) Is a `direct$` message refused when its policy is not
  in memory? (5) Does a refusal end the process where the message carries
  `fatal$`? (6) May the outward list wait as well? (7) Does a task that
  fails with any value refuse the message?
- **[contexts.md](contexts.md#9-questions-this-raises), fourteen.** Ruled:
  all fourteen, of which 8, 11 and 14 on 2026-12-12, and what that left of
  14 on 2026-12-14. Question 5 was ruled again on 2026-12-15: the key is
  compared with the context as it was sent. (1) Which rule? (2) Is the
  user's own policy scoped to the user? (3) Is a group with no scope held
  where the actor that led to it is held? (4) Is the context checked for
  consistency alone, and what becomes of one that fails? (5) Does a key of a
  message that is named as an ownership field have to repeat the completed
  context? (6) Are there chosen kinds? (7) Are there bounds? (8) Who fills
  an ownership field on a create? (9) Does a context that names a project
  also name its organisation? (10) Is the acting user the user of the
  context, where the context names none? (11) Who may write a membership?
  (12) Does an entity carry every kind of where it lies? (13) May a stored
  pattern name a system value of a kind? (14) Who may write a stored policy,
  and which may an actor own?
- **[loading.md](loading.md#9-questions-this-raises), eight.** Ruled: all
  eight, of which 1, 6 and 7 on 2026-12-16. (1) Is a version of a stored
  policy fixed once written? (2) Does the gateway stamp each request with
  the two numbers? (3) Does a change take effect at the next request, and
  not at the next check? (4) May a stored policy leave the acting user's id
  open? (5) What becomes of a stored policy that cannot be defined when it
  is loaded? (6) Who writes the kept copy of a reach? (7) Is the policy
  number one number? (8) Does the reach copy what an actor's record holds?
- **[dynamodb.md](dynamodb.md#14-questions-this-raises), nine.** Ruled: 1
  and 3, 2 and 7 on 2026-12-14, and 4, 8 and 9 on 2026-12-16. Open: 5 and 6.
  (1) Is a list that cannot be keyed refused? (2) Is a filtered read
  allowed, and within what budget? (3) May a page be short? (4) May a list
  be as out of date as an index? (5) Is seneca-dynamo-store changed, or is a
  new store written? (6) One table for each kind of entity, or one for all?
  (7) Does the plugin write helper attributes? (8) May the plugin require an
  attribute on every entity of a kind? (9) Is the cursor sealed?

## Sessions

- [The principle, the plan and the
  readings](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
- [The reply: waiting, contexts, loading and
  DynamoDB](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
- [The rulings of 2026-12-11, 2026-12-12, 2026-12-14, 2026-12-15 and
  2026-12-16](https://claude.ai/code/session_01MCLq6RWnxzCE3gPhgjfDwp)
