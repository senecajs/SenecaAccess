# Resolving access quickly, and keeping to the specification

Working papers. Nothing here is adopted. The specification under
[spec/](../../spec/README.md) is unchanged by them, except for the principle
that they serve: [The plain check and faster
methods](../../spec/README.md#the-plain-check-and-faster-methods).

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


| Page | What it holds |
|---|---|
| [plan.md](plan.md) | The plan: the model to add, the plain check as a procedure, each faster method with what it must prove, the store's contract, the Lean in nine steps, and how parity is kept |
| [queries.md](queries.md) | A worked example: eleven requests on issues and projects, each taken through the plan |
| [prior-art.md](prior-art.md) | How other systems list what a subject may see, and what to take from them |
| [seneca-today.md](seneca-today.md) | What Seneca's core and its plugins do today, with citations |
| [interception.md](interception.md) | A second reading of the core for every way to hold a message while a policy loads, the four ways that work today, and a small change to the core that was tried, with [its patch](inward-wait.diff) |
| [contexts.md](contexts.md) | What it means for an operation context to add policies: the rule proposed, the rules it was tested against, and bounds |
| [use-cases.md](use-cases.md) | 22 cases worked through those rules |
| [loading.md](loading.md) | How a policy is loaded and built: what is stored, the steps, what is kept, and what each adds to the Lean |
| [dynamodb.md](dynamodb.md) | What DynamoDB can do, a rule for planning every list on keys, the eleven requests planned with their cost, and what the store for DynamoDB lacks |


No Lean is written before the maintainer has ruled on the plan.

## The plan in short

- **The model.** An actor is a kind and an id, and owns a policy. The policy
  that applies to a request is the merge of the policies of the acting user
  and of every actor the user reaches by membership. Proposed, from the
  reply: each of those policies holds only inside the scope of the actor
  that owns it, which the actor's own ownership fields give. The operation
  context names one current actor of a kind at most, and is refused where
  the records of the actors it names disagree. An entity is within the
  context when its ownership fields hold the context's ids. A request on an
  entity is allowed when the entity is within the context and a policy in
  force allows it. So ownership can refuse, and can say where a policy
  holds, and can never grant.
- **The plain check** is the reference: find the policy, gather the facts,
  ask. For a list it checks every entity the query matches.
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
- **Waiting.** A policy is loaded in two reads at most, and a process keeps
  what it loads, so a check waits only on the first message of a user or
  after a change. The core has no step that can wait without wrapping
  something. A change of about 60 lines gives it one, and was tried on a
  copy of the core.
- **A store that reads by key.** Every list is planned as reads on declared
  keys, one for each clause of the condition. A request that cannot be
  planned so is refused before the store is read. Each request reads within
  a budget and returns a cursor.


## Questions for the maintainer

Each has what the plan proposes. The first seven, with 10, 20 and 26, shape
the first Lean steps. The rest can wait for the step they belong to. All
stay open. Where the reply of 2026-12-10 bears on a question, the question
says so, and [the questions that the reply
adds](#questions-added-by-the-reply) follow the list.


1. **Which policies apply in an operation context?** The reply set the
   direction: an operation context adds policies. What is open is the rule.
   Proposed: a policy holds only inside the scope of the actor that owns it.
   An entity says where it lies by its ownership fields, and a message that
   names no entity is placed by the context. Otherwise: the context alone
   decides, and the application sends one request for each project. See
   [contexts.md](contexts.md).
2. **May a pattern test the operation context?** Proposed: the core writes
   the context as system values named for each kind, such as `$org`. The
   pairs that test them are added when a policy is built for its owner's
   scope, so a stored pattern has no need to name one.
3. **Is being within the context a rule of its own?** Proposed: yes. An
   entity outside the current context is refused, whatever the policy says.
   Otherwise the context is a hint, and narrowing by it is sound only for
   policies that pin every pattern.
4. **When is an entity within the context?** Proposed: for each kind the
   context names, and the kind of entity is configured to carry, the field
   equals the context's id. A missing value is not a match. A kind the
   context does not name puts no condition.
5. **Is the acting user part of the operation context?** Proposed: no. The
   user is identified apart, and a context names `user` only where the work
   is on the user's own entities. For a message that names no entity, the
   acting user counts as named, so that the user's own policy is in force
   for it.
6. **How is a guest, or an administrator, of one organisation modelled?**
   Proposed: as a member of an actor that stands for that role in that
   organisation, and that owns the role's policy. That actor lies in the
   organisation by the `org_id` of its own record, and not by membership.
   Membership is followed through any number of steps. There is no flag that
   passes every check: an administrator is an actor with a wide policy.
7. **What becomes of a message with no identification?** Proposed: one that
   began in this process is the system's own, and is checked against a
   policy the configuration gives the system. One that arrived from outside
   is refused. Otherwise: refuse all of them, or pass all of them as the
   plugins do now.
8. **May the core change?** Its inward tasks cannot wait, so a check that
   loads a policy or an entity cannot run there. Proposed: the core gains an
   inward step that may wait, and a way to place a task before the
   subscribers. A second reading found no other way that wraps nothing. The
   change was tried, and the core's own tests still pass. See
   [interception.md](interception.md).
9. **Where is the identification kept, and is it trusted from a transport?**
   Proposed: ids only, kept by the core where an action cannot replace them.
   A receiving service trusts a transport as it does now, and that is stated
   as an assumption.
10. **Who sets the operation context, and is it checked?** Proposed: the
    gateway sets it, for each request, from what the client names. It is
    refused unless it is consistent: the records of the actors it names
    agree with it and with each other. It is not checked against membership,
    because a context that the user has no part in brings in no policy
    scoped to it. The first draft proposed a check against membership.
11. **May a kept policy or membership be out of date?** Proposed: not by
    default. Each policy, and each user's reach, carries a version, and a
    kept copy is used only while its version is current. The gateway reads
    the versions for each request. A bounded delay is a separate, weaker
    method. See [loading.md](loading.md) section 5.
12. **What does a limit mean?** Proposed: the first entities, in the order
    asked for, that the actor may load. A count counts only those, and is
    taken from the store only where the condition is exact. A page continues
    from the last entity returned. A load by a query, and a remove of one
    match, take the first entity the actor may load or remove. On a store
    that charges for every item read, a page may be short. See
    [dynamodb.md](dynamodb.md) section 5.
13. **Ownership fields on create and update.** Proposed: a create fills an
    empty ownership field from the context, and refuses a value that differs
    from it. An update cannot change a field of a kind that the context
    names.
14. **The store's own driver and language.** Proposed: refused, unless a
    permission grants that message by name.
15. **A refused load by id.** Proposed: it answers as if nothing was found,
    so that a refusal does not tell that the entity exists.
16. **What may the plugin ask of a store?** Proposed: each store declares
    whether it can test "one of", "or" and "not". The condition is made
    weaker for a store that cannot. A store that reads by key declares its
    keys and indexes, and may refuse a request that none of them serves.
17. **May the plugin write helper fields on entities?** Proposed: yes, where
    the configuration asks for it for a kind of entity, under names the
    plugin reserves. On DynamoDB a helper is one string or number with an
    index of its own, and not a list.
18. **May the application declare a condition for a derived value?**
    Proposed: yes. The theorem takes it as a hypothesis, and the
    application's tests carry it.
19. **Does SenecaAccess replace seneca-owner and seneca-perm?** Proposed:
    yes. In seneca-owner without its role system, a matching ownership field
    is the whole permission, which the request forbids. seneca-perm keeps
    its permissions on the user's record, and has a flag that passes every
    check.
20. **May a pattern give one key twice?** Proposed: no, and a policy with
    such a pattern is refused when it is defined. A router keeps one value
    for a key, and the specification reads such a pattern as one that
    matches nothing, so the two would differ.
21. **May nothing be denied for everyone?** An exclusion takes away only
    from the policy it is written in, so the merge cannot say that an
    organisation is suspended. The first draft proposed to accept that.
    Proposed now: a bound, a second policy that every request in a scope
    must also be allowed by. See contexts.md section 7.
22. **What does a remove of every match do where some are refused?**
    Proposed: it removes those that pass and leaves the rest. Otherwise: it
    refuses the whole remove.
23. **What becomes of a broken name in an entity that is never read?** The
    plain check gives an error for it, and a faster method that does not
    read the entity cannot. Proposed: parity is stated for a store in which
    every entity is well named, and the plugin checks the names on every
    save.
24. **May the application pass a record once for a whole list?** Proposed:
    yes, where it would pass that same record with every entity. A pair on
    it is then settled before the store is read.
25. **Are nine Lean steps, each its own pull request, the right size and
    order?** See [plan.md](plan.md#8-the-lean-in-order).
26. **How is a message that names no entity checked?** Proposed: as an
    entity is, with no entity. A pair of an exclusion whose fact was left
    out then counts as met there too.

## Questions added by the reply

Each page ends with its own questions, and each question there has what the
page proposes. In short:

- **[interception.md](interception.md#9-questions-this-raises).** Does the
  core take the change that lets an inward task wait? What does the plugin
  do before then? Is a message that repeats an earlier id checked? Is a
  `direct$` message refused when its policy is not in memory?
- **[contexts.md](contexts.md#9-questions-this-raises).** Which rule? Is the
  user's own policy scoped to the user? Is a group with no scope held where
  its member is held? Is the context checked for consistency alone? Does a
  key of a message that is named as an ownership field have to agree with
  the context? Are there kinds that a context has to choose? Are there
  bounds? Who fills an ownership field on a create? Does a context that
  names a project also name its organisation? Does the acting user count as
  named for a message that names no entity? Who may write a membership?
- **[loading.md](loading.md#9-questions-this-raises).** Is a version of a
  stored policy fixed once written? Does the gateway stamp each request with
  the versions it read? May a stored policy leave the acting user's id open?
  What becomes of a stored policy that cannot be defined? Who writes the
  flat copy of a user's reach?
- **[dynamodb.md](dynamodb.md#14-questions-this-raises).** Is a list that
  cannot be keyed refused? Is a filtered read allowed, and within what
  budget? May a page be short? May a list be as out of date as an index? Is
  the store for DynamoDB changed, or a new one written? One table for each
  kind of entity, or one for all? Does the plugin write helper attributes?

## Sessions

- [The principle, the plan and the
  readings](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
- [The reply: waiting, contexts, loading and
  DynamoDB](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
