# Handover

Where the work on SenecaAccess stands at the end of 2026-12-10, for whoever
takes it up. It is a working paper, as everything under `sketch/` is: it
adopts nothing, and where it differs from a page it cites, the cited page is
right.

The specification began on 2026-11-26. Its first five pull requests came
before [the
session](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp) that did
everything from [#6](https://github.com/senecajs/SenecaAccess/pull/6) on,
from 2026-12-04, on SenecaAccess and on
[patrun](https://github.com/rjrodger/patrun), whose definition the
specification takes. [Sessions](#sessions) lists the sessions that worked on
it.

## 1. In short

- **The specification is complete for one check.** It says whether a
  message, or an operation on one entity or on a list, is allowed by a
  policy, with keys that say which source they read, derived values, system
  values, what counts as left out and a check of every name passed. Every
  theorem is proved, with no `sorry`, and the build on GitHub Actions checks
  every proof.
- **Five coverage analyses** tried the access rule on an online shop, a B2B
  SaaS, Slack, GitHub and Cloudflare. Of 299 rules, a policy decides 235, or
  79%, from the message, stored facts and system values alone, and all 299
  once derived values are added.
- **patrun** gives the patterns, the queries and the found value. npm 11.0.0
  and Go 0.6.0, released on 2026-12-09, keep a value's type, as the
  specification does.
- **A plan for resolving access quickly** is written in text, with four
  working papers on waiting for a policy, contexts that add policies,
  loading and building policies, and DynamoDB. They are proposals. Nothing
  in them is adopted, and no Lean is written for them.
- **64 questions wait on the maintainer**: the 26 of the plan and the 38
  that the working papers add. Five shape the rest. [Section
  6](#6-the-open-questions) lists every one.
- **The plugin is not written.**

## 2. Where everything is

| Path | What it holds |
|---|---|
| [spec/README.md](../spec/README.md) | The specification: the rule, policies, entities, keys, the found value, escaping the star, the plain check, what is proved, and its scope |
| `spec/SenecaAccess/` | The Lean. `Examples.lean` and `EntityExamples.lean` hold the worked examples, and `Coverage/` the five analyses |
| [spec/docs/models.md](../spec/docs/models.md) | What the rule can and cannot express, against role, attribute and relationship models |
| [spec/docs/coverage/](../spec/docs/coverage/README.md) | The method of the coverage analyses, and the five analyses |
| [.github/workflows/spec.yml](../.github/workflows/spec.yml) | The build: Lean 4.36.0, every proof checked, a warning fails it. It runs on each pull request and each push to `main`. A clean build takes a quarter of an hour or more |
| [sketch/access-resolution/](access-resolution/README.md) | The plan for resolving access quickly, the four working papers and the questions. Its README is the place to start |
| [AGENTS.md](../AGENTS.md) | How work is done here, the rule of the plain check first |

Outside this repository:

- **patrun**: its Lean definition is under `spec/` of
  [rjrodger/patrun](https://github.com/rjrodger/patrun), at the commit that
  `spec/lake-manifest.json` here pins. The npm package is in `ts/` and the
  Go module in `go/`. Its site is <https://rjrodger.github.io/patrun>.
- **Seneca**: five issues name what Seneca has to change or check to take
  patrun's new releases. All are open:
  [senecajs/seneca#976](https://github.com/senecajs/seneca/issues/976),
  [#977](https://github.com/senecajs/seneca/issues/977),
  [#978](https://github.com/senecajs/seneca/issues/978),
  [#979](https://github.com/senecajs/seneca/issues/979) and
  [#980](https://github.com/senecajs/seneca/issues/980).
- **The change to Seneca's core** that lets an inward task wait is [a patch
  in this repository](access-resolution/inward-wait.diff). It has not been
  put to Seneca.

## 3. What the maintainer has ruled

Each ruling, by the date it was given, with where it is now stated. A ruling
about patrun alone is left out, unless SenecaAccess rests on it.

**2026-12-04**

- The specification uses patrun's Lean definition, and does not define
  messages and patterns again. patrun is the source of truth for definitions
  and names: a query is `Patrun.Query`, a pattern `Patrun.Pattern`, and a
  match `Patrun.Matches` ([spec/README.md](../spec/README.md)).
- Both definitions are built with Lean 4.36.0, and patrun's was brought up
  to it.
- patrun's matching is taken whole, the star included. A pattern value `*`
  asks only that the key has a value.
- The found value is what patrun's `find` answers ([The found
  value](../spec/README.md#the-found-value)).

**2026-12-07**

- The coverage analyses test whether the access model can express each
  example, and not how fast it is. Each check is made fresh, one at a time,
  with nothing kept.

**2026-12-08**

- The star cannot be asked for as an exact value. Escaping a value taken
  from data is the calling code's part, by a means of its choice ([Escaping
  the star](../spec/README.md#escaping-the-star)).
- Neither patrun nor SenecaAccess derives a value, or says how one is
  derived. The calling code passes a derived value, and a pattern tests it
  under a `%` key ([Derived values](../spec/README.md#derived-values)).
- A key of an access pattern is `/^[$@%]?[a-z][a-z_0-9.]*$/`. A key with no
  mark is a key of the message, `@` a stored field, `%` a derived value and
  `$` a system value. The `.` separates a namespace. The grammar is for
  access patterns alone, and the patterns that route Seneca messages are as
  they were ([Keys](../spec/README.md#keys)).
- The name of a field of a Seneca entity is `/^[a-z][a-z_0-9]*$/`.
- An id never goes in a key. An id is a value.
- A key never holds a list. Where a rule meets a list, the calling code
  passes a derived value.
- The facts of the actor's own record, and of a record that an entity points
  to, are named records under `@`, as `@actor.role` and `@org.plan`.
- Where a person holds several memberships, a derived value is about the one
  that the message names.
- In an exclusion, a derived value that was left out counts as met. Leaving
  a value out can then never help a request ([What is left
  out](../spec/README.md#what-is-left-out)).
- A value keeps its type: `true` is not `"true"`, and `7` is not `"7"`.
  patrun's npm 11.0.0 and Go 0.6.0 answer so. In Go a pattern and a query
  are `map[string]any`, and each of patrun's matchers takes values of its
  own type.

**2026-12-09**

- In an exclusion, a field of a named record that was not passed counts as
  met, as a derived value does. A record that does not exist is passed
  empty.
- A broken name gives an error that names it, and no answer. That holds for
  every name the calling code passes: the fields of the entity, of each
  record and of the actor's record, the records, and the derived values.
- A policy that is not well formed is refused with an error when it is
  defined (`Policy.define`).
- Facts that the system establishes about a request, such as how the actor
  signed in, are system values under `$` keys. The core fills them, and the
  calling code passes none ([System
  values](../spec/README.md#system-values)).
- A list shows the entities that the actor may load: each entity returned is
  checked as the load of that entity.
- A list of people kept on an entity, such as those who may post in a
  channel, counts as a record that each listed person holds, as a membership
  does.
- In the coverage analyses a rule is classed by its own condition.
- The specification is built on GitHub Actions.

**2026-12-10**

- The plain check, which tests each message and each entity against the
  policy as the specification defines, is the reference and the fallback.
  Every faster method gives the same answers, and is stated and proved in
  the specification before it is implemented ([AGENTS.md](../AGENTS.md),
  [The plain check and faster
  methods](../spec/README.md#the-plain-check-and-faster-methods)).
- How access is to be resolved: the plugin sees a message through Seneca's
  own mechanisms, and does not wrap actions or use a prior. Only the
  identification travels with a message, and the policy is found from it. An
  actor has a kind and an id. The policy that applies is the union of the
  policies of the actors a user reaches by membership. The operation context
  names the current actors, one of each kind at most. Users are the one kind
  that SenecaAccess assumes, and every other kind is configuration. An
  ownership field, such as `org_id`, says who owns an entity, and never
  grants access: access comes from policy alone. The plan is written in text
  before any Lean.
- The questions of the plan stay open while more detail is added. Loading a
  policy takes time, so the check has to wait for it. An operation context
  adds policies, and use cases are to show what that means. The plan has to
  run on DynamoDB, with every list read through keys and indexes,
  efficiently and at a low cost, and never by a scan of a table.

## 4. What is done

In SenecaAccess, [#1](https://github.com/senecajs/SenecaAccess/pull/1) to
[#5](https://github.com/senecajs/SenecaAccess/pull/5) wrote the first form:
the rule, messages and patterns as maps, the fact engine with entities and
the found value, the agent guide, and policies that merge and exclude. From
[#6](https://github.com/senecajs/SenecaAccess/pull/6) on, each change was a
pull request built in full before it was merged: by hand until
[#22](https://github.com/senecajs/SenecaAccess/pull/22) added the build in
CI, and in CI after it.

- **The specification on patrun's definition**:
  [#6](https://github.com/senecajs/SenecaAccess/pull/6),
  [#7](https://github.com/senecajs/SenecaAccess/pull/7),
  [#15](https://github.com/senecajs/SenecaAccess/pull/15) for values that
  keep their type, and
  [#29](https://github.com/senecajs/SenecaAccess/pull/29) for patrun 11.0.0
  and Go 0.6.0.
- **The coverage analyses**: the method in
  [#8](https://github.com/senecajs/SenecaAccess/pull/8), the five analyses
  in [#9](https://github.com/senecajs/SenecaAccess/pull/9) to
  [#13](https://github.com/senecajs/SenecaAccess/pull/13), redone on the
  keys in [#17](https://github.com/senecajs/SenecaAccess/pull/17) to
  [#21](https://github.com/senecajs/SenecaAccess/pull/21), and brought up to
  the rulings of 2026-12-09 in
  [#24](https://github.com/senecajs/SenecaAccess/pull/24) to
  [#28](https://github.com/senecajs/SenecaAccess/pull/28). The maintainer
  also has a report on them as a claude.ai artifact, [SenecaAccess coverage
  report](https://claude.ai/artifact/NfygafRQuHhVtpueEmUauM).
- **Escaping the star**:
  [#14](https://github.com/senecajs/SenecaAccess/pull/14).
- **Keys that say which source they read, and derived values**:
  [#16](https://github.com/senecajs/SenecaAccess/pull/16).
- **The build in CI**:
  [#22](https://github.com/senecajs/SenecaAccess/pull/22).
- **Records left out, name errors, system values and lists**:
  [#23](https://github.com/senecajs/SenecaAccess/pull/23). Every name
  checked, and a policy that is not well formed refused:
  [#30](https://github.com/senecajs/SenecaAccess/pull/30).
- **The plain check as the reference, and the plan**:
  [#31](https://github.com/senecajs/SenecaAccess/pull/31). The four working
  papers: [#32](https://github.com/senecajs/SenecaAccess/pull/32).

In patrun: Lean 4.36.0
([rjrodger/patrun#68](https://github.com/rjrodger/patrun/pull/68)), the
order of `find`, `collect` and `list`
([#69](https://github.com/rjrodger/patrun/pull/69)), an API that refuses
mistakes, with errors and no panics in Go
([#70](https://github.com/rjrodger/patrun/pull/70)), released as npm 10.0.0
and Go 0.5.0 on 2026-12-07, the note that the text `*` has no exact value
([#73](https://github.com/rjrodger/patrun/pull/73)), and values that keep
their type ([#74](https://github.com/rjrodger/patrun/pull/74)), released as
npm 11.0.0 and Go 0.6.0 on 2026-12-09.

## 5. What the working papers propose

[The plan in short](access-resolution/README.md#the-plan-in-short) gives the
whole of it. The proposals that the rest depends on:

- **Waiting** ([interception.md](access-resolution/interception.md)).
  Nothing in Seneca's core can hold every message today without wrapping or
  replacing something. Six ways wait: four wrap something, one replaces a
  function inside the core, and the sixth, at the gateway, covers only its
  own requests. A change of about 60 lines lets an inward task wait. It was
  tried on a copy of the core, whose own 504 tests pass, with 11 new ones.
  Section 6 of interception.md lists what a check has to guard against, and
  section 10 of plan.md takes up four of those points: a task that fails
  with a value that is not an `Error` lets its message through, a refused
  `fatal$` message ends the process, a replayed message is answered before
  the identification is settled, and a check that loads through the root
  instance can hang a gated message until it times out.
- **Contexts** ([contexts.md](access-resolution/contexts.md),
  [use-cases.md](access-resolution/use-cases.md)). A policy holds only
  inside the scope of the actor that owns it: the actor's own kind and id,
  where that kind is carried or chosen, and the ownership fields of the
  actor's own record. An entity says where it lies by its own ownership
  fields, and a message that names no entity is placed by the context. One
  stored policy then serves the same role in every organisation, since the
  policy of a scoped actor needs no id of an organisation or a project to
  say where it holds. Section 4 of contexts.md tests it on the 22 use cases
  against three other rules, R0, R1 and R3, of which R3 leaks. The scope
  rule gives the expected answer in all 22. Three of them need bounds, a
  second policy that a request must also be allowed by, and two need a
  condition that contexts.md proposes beside the rule: option M in case 11,
  and no kind `user` on what an organisation owns in case 14.
- **Loading** ([loading.md](access-resolution/loading.md)). A policy is
  stored as fixed versions of a flat list of clauses. Eight steps lead from
  the identification to an answer. The first seven give the prepared
  policies, patrun routers kept under each policy's id and version, and the
  eighth asks them. The gateway stamps each request with two numbers, the
  version of the user's reach and one policy number, and a kept copy is used
  only where it is as new as the stamp. So a change takes effect at the next
  request. That holds only with an order of writing and of reading in which
  no write overwrites blindly, the policy number is raised by an atomic add,
  and every read is strongly consistent: a writer's, the gateway's and each
  service's. It holds for a writer that finishes. Where a writer stops part
  way, a service can answer by the old state for a bounded time: a kept copy
  is read again after a minute by default, and another process finishes a
  change of membership.
- **DynamoDB** ([dynamodb.md](access-resolution/dynamodb.md)). Every list is
  planned as Queries on declared keys, and the scope rule supplies most of
  the keys. A request that cannot be planned so is refused before anything
  is read. Each request reads within a budget, and returns a cursor that can
  pass a run of items the store's filter drops. seneca-dynamo-store scans by
  default, reads every page into memory and ignores a limit, and a query
  object of the entity API cannot state a plan. So the plan proposes a new
  interface for planned reads, which that store would implement, or a new
  store.

The Lean comes in nine steps, each its own pull request ([plan.md section
8](access-resolution/plan.md#8-the-lean-in-order)). None is started before
the plan is ruled on.

## 6. The open questions

Every question below is open. Each gives the question and what is proposed
for it, in short. The page linked has the argument and the other choices.

**Five shape the rest:**

1. Is the scope rule the rule for contexts? (Plan question 1, contexts
   question 1.)
2. Does the core take the change that lets an inward task wait? (Plan
   question 8, interception question 1.)
3. Is a list that cannot be keyed refused, and may a page be short or empty?
   (DynamoDB questions 1 and 3, plan question 12.)
4. May a change take effect at the next request, and not at the next check?
   (Loading question 3, plan question 11.)
5. Are bounds wanted? (Plan question 21, contexts question 7.)

Of the plan's own questions, the first seven, with 10, 20 and 26, shape the
first Lean steps. The rest can wait for the step they belong to.

### 6.1 The plan's 26

From [the questions for the
maintainer](access-resolution/README.md#questions-for-the-maintainer).

1. **Which policies apply in an operation context?** The reply of 2026-12-10
   set the direction: a context adds policies. Proposed: a policy holds only
   inside the scope of the actor that owns it. An entity is placed by its
   ownership fields, and a message that names no entity by the completed
   context.
2. **May a pattern test the operation context?** Proposed: the core writes
   the completed context as system values named for each kind, such as
   `$org`. The pairs that test them are added when a policy is built for its
   owner's scope, and a stored pattern names none.
3. **Is being within the context a rule of its own?** Proposed: yes. An
   entity outside the current context is refused, whatever the policy says.
4. **When is an entity within the context?** Proposed: for each kind that
   the completed context gives and the kind of entity is configured to
   carry, the field equals that id. A missing value is not a match.
5. **Is the acting user part of the operation context?** Proposed: no. A
   context names `user` only where the work is on the user's own entities.
   For a message that names no entity, where the context names no user, the
   acting user is the user of the context.
6. **How is a guest, or an administrator, of one organisation modelled?**
   Proposed: as a member of an actor that stands for that role in that
   organisation, and owns its policy. That actor lies in the organisation by
   the `org_id` of its own record. No flag passes every check.
7. **What becomes of a message with no identification?** Proposed: one that
   began in this process is the system's own, and is checked against a
   policy that the configuration gives the system. One that arrived from
   outside is refused.
8. **May the core change?** Proposed: the core gains an inward step that may
   wait, and a way to place a task before the subscribers. interception.md
   asks for four smaller changes beside it.
9. **Where is the identification kept, and is it trusted from a transport?**
   Proposed: ids only, kept by the core where an action cannot replace them.
   A transport is trusted as now, and that is stated as an assumption.
10. **Who sets the operation context, and is it checked?** Proposed: the
    gateway sets it from what the client names. Each service completes it
    from the records of the actors it names, and checks it for consistency
    alone. One that fails is answered as the context that names its user
    alone, and is not refused.
11. **May a kept policy or membership be out of date?** Proposed: not by
    default. Each request is stamped with the version of the user's reach
    and one policy number, and a kept copy is used only where it is as new
    as the stamp. That holds under the order of writing and reading of
    loading.md section 5. A writer that stops part way is bounded: a kept
    copy is read again after a stated time, and another process finishes a
    change of membership.
12. **What does a limit mean?** Proposed: the first entities, in the order
    asked for, that the actor may load. A count counts only those, and is
    taken from the store only where the condition is exact. A page continues
    from a cursor, and not from a number of rows to skip. On a store that
    charges for every item read, a page may be shorter than the limit.
13. **Ownership fields on create and update.** Proposed: a create fills an
    empty ownership field from the completed context, and refuses a value
    that differs from it. Every save completes the ownership fields from the
    records of the actors they name. An update cannot change a field of a
    kind that the context names.
14. **The store's own driver and language.** Proposed: refused, unless a
    permission grants that message by name.
15. **A refused load by id.** Proposed: it answers as if nothing was found.
16. **What may the plugin ask of a store?** Proposed: each store declares
    whether it can test "one of", "or" and "not", and the condition is made
    weaker for one that cannot. A store that reads by key declares its keys
    and indexes, and may refuse a request that none of them serves.
17. **May the plugin write helper fields on entities?** Proposed: yes, where
    the configuration asks for it, under names the plugin reserves. On
    DynamoDB a helper is one string or number with an index of its own.
18. **May the application declare a condition for a derived value?**
    Proposed: yes. The theorem takes it as a hypothesis, and the
    application's tests carry it.
19. **Does SenecaAccess replace seneca-owner and seneca-perm?** Proposed:
    yes.
20. **May a pattern give one key twice?** Proposed: no. A policy with such a
    pattern is refused when it is defined.
21. **May nothing be denied for everyone?** Proposed: a bound, a second
    policy that a request must also be allowed by. An organisation or a
    project may have one, and so may a user and a credential. The bound of a
    credential holds only under a condition that is not yet settled.
22. **What does a remove of every match do where some are refused?**
    Proposed: it removes those that pass and leaves the rest.
23. **What becomes of a broken name in an entity that is never read?**
    Proposed: parity is stated for a store in which every entity is well
    named, and the plugin checks the names on every save.
24. **May the application pass a record once for a whole list?** Proposed:
    yes, where it would pass that same record with every entity.
25. **Are nine Lean steps, each its own pull request, the right size and
    order?** Proposed: yes.
26. **How is a message that names no entity checked?** Proposed: as an
    entity is, with no entity. A pair of an exclusion whose fact was left
    out then counts as met there too.

### 6.2 Waiting: seven

From [interception.md section
9](access-resolution/interception.md#9-questions-this-raises).

1. **Does the core take the change?** Proposed: yes. It is small, it costs
   nothing for a message that does not wait, and it is the only way found
   that covers every message, wraps nothing and replaces nothing of the
   core.
2. **What does the plugin do before the core has it?** Proposed: check from
   memory, load at the gateway, and divert where the memory is cold.
3. **Is a replayed message checked?** Proposed: yes. The core's replay task
   moves after the check, or gives a kept result only to the same
   identification.
4. **Is a `direct$` message refused when its policy is not in memory?**
   Proposed: yes, with an error that says so.
5. **Does a refusal end the process where the message carries `fatal$`?**
   Proposed: no. A refusal is an answer, and not a failure of the system.
6. **May the outward list wait as well?** Proposed: yes, by the same change.
7. **Does a task that fails with any value refuse the message?** Proposed:
   yes, in the core or in `ordu`, as a condition of the change. The plugin's
   own task refuses in any case.

### 6.3 Contexts: fourteen

From [contexts.md section
9](access-resolution/contexts.md#9-questions-this-raises).

1. **Which rule?** Proposed: the scope rule. Otherwise the context alone,
   with the application sending a request for each project and organisation,
   or every policy everywhere, with a copy of each policy for each actor.
2. **Is the user's own policy scoped to the user?** Proposed: yes, as every
   actor's is. An entity that an organisation owns does not carry the kind
   `user`. What a user may do everywhere comes from a group with no scope.
3. **Is a group with no scope held where the actor that led to it is held?**
   Proposed: yes.
4. **Is the context checked for consistency alone, and what becomes of one
   that fails?** Proposed: yes. One that fails is answered as the context
   that names its user alone, and is not refused.
5. **Does a key of a message that is named as an ownership field have to
   repeat the completed context?** Proposed: yes, and a key for a kind that
   the context does not give is refused.
6. **Are there chosen kinds?** Proposed: yes. A chosen role adds to the
   others in force, and does not replace them.
7. **Are there bounds?** Proposed: yes: the bound of a place, the bound of a
   user, which follows the acting user, and the bound of a credential. The
   bound of a credential holds only while no request that it allows can
   cause one that is free of it. To settle: how that condition is kept, and
   whether support staff and the system's own messages are bound.
8. **Who fills an ownership field on a create?** Proposed: the plugin fills
   an empty one from the completed context. `user_id` is filled from the
   acting user only where the kind of entity is configured to say so.
9. **Does a context that names a project also name its organisation?**
   Proposed: yes. The context is completed from the records of the actors it
   names.
10. **Is the acting user the user of the context, where the context names
    none?** Proposed: yes, for a message that names no entity.
11. **Who may write a membership?** Proposed: a membership carries the
    ownership fields of the actor joined, and the write is checked there.
12. **Does an entity carry every kind of where it lies?** Proposed: yes. The
    plugin completes the ownership fields on a save, and refuses a save
    where they disagree.
13. **May a stored pattern name a system value of a kind?** Proposed: no.
14. **Who may write a stored policy, and which may an actor own?** Proposed:
    a stored policy carries the ownership fields of the organisation that
    wrote it, or none, and its write is checked there. An actor owns a
    policy whose fields its own scope gives, or one that carries none. The
    record of an organisation, a project or a user is created from above,
    and its policy and its bound are named from above. To settle: whether an
    organisation may write policies of its own, and what keeps its roles
    from a message whose action is not confined to the context.

### 6.4 Loading: eight

From [loading.md section
9](access-resolution/loading.md#9-questions-this-raises).

1. **Is a version of a stored policy fixed once written?** Proposed: yes.
2. **Does the gateway stamp each request with the two numbers?** Proposed:
   yes. It costs one small read for each request. The gateway reads no data,
   and each service completes the context itself.
3. **Does a change take effect at the next request, and not at the next
   check?** Proposed: yes. A stamp is good for a few seconds, and a kept
   copy is read again after a minute whatever the numbers say.
4. **May a stored policy leave the acting user's id open?** Proposed: yes,
   for that id alone.
5. **What becomes of a stored policy that cannot be defined when it is
   loaded?** Proposed: its actor holds no policy, and the error is reported.
6. **Who writes the kept copy of a reach?** Proposed: the plugin, in the
   actions that write a membership. A change of membership is recorded
   before it starts, so that another process finishes one that stops part
   way.
7. **Is the policy number one number?** Proposed: yes, kept in several
   copies where the rate of requests needs it.
8. **Does the reach copy what an actor's record holds?** Proposed: no. It
   copies memberships alone.

### 6.5 DynamoDB: nine

From [dynamodb.md section
14](access-resolution/dynamodb.md#14-questions-this-raises).

1. **Is a list that cannot be keyed refused?** Proposed: yes, before the
   store is read. The caller is told that the list cannot be answered, and
   the operator which index it lacks.
2. **Is a filtered read allowed, and within what budget?** Proposed: yes,
   within a budget of read units and a largest number of Queries for each
   request, both set in the configuration.
3. **May a page be short?** Proposed: yes. Section 5 of dynamodb.md also
   lets a page that gives nothing move the place on. The end of a list is a
   reply with no cursor, and a number of rows to skip is refused on this
   store.
4. **May a list be as out of date as an index?** Proposed: yes by default,
   with a second read from the table as a setting.
5. **Is seneca-dynamo-store changed, or is a new store written?** Proposed:
   a new interface for planned reads, which that store then implements.
6. **One table for each kind of entity, or one for all?** Proposed: one for
   each kind, as now.
7. **Does the plugin write helper attributes?** Proposed: yes, where the
   configuration declares one for a kind of entity.
8. **May the plugin require an attribute on every entity of a kind?**
   Proposed: yes, where an index sorts by it.
9. **Is the cursor sealed?** Proposed: yes. It can hold the key of an entity
   that the caller may not see, and it is tied to the user, the query and
   the plan.

## 7. What is not verified, and what is least settled

- Nothing ran on the DynamoDB service. The facts are from Amazon's pages and
  from runs on DynamoDB Local, and no figure was measured on the service.
- Seneca's gateway and the three access plugins were read and not run. The
  scripts run against Seneca's core ran on Node 22, and the core asks for
  Node 24.
- The change to the core was tried on a copy alone, and was not timed with
  care. Its 11 new tests leave out eleven kinds of case, which section 5 of
  interception.md lists, among them a failure with a value that is not an
  `Error`.
- A change of membership under a lease, with two writers at once and a
  writer that stops, was reasoned through and not run. Nor was it tried
  whether one transaction that writes a change and raises its number keeps
  the order of writing and reading. Nothing in contexts.md, use-cases.md or
  loading.md was run. Section 8 of interception.md and section 12 of
  dynamodb.md list the rest of what was not verified.
- Five rounds of independent review read the working papers, the first of
  them three reviews at once, and the automatic review of
  [#32](https://github.com/senecajs/SenecaAccess/pull/32) read them as well.
  Each found faults, mostly in the text that corrected the round before. The
  rule for contexts and the order of writes were each broken and repaired
  more than once. The corrections after the last review were checked by
  their author alone.
- Two short forms in [the plan's README](access-resolution/README.md) say
  less than the papers behind them. Its model gives the scope of an actor as
  its own ownership fields, where section 2 of contexts.md adds the actor's
  own kind and id. Its question 11 asks a writer's reads to be strongly
  consistent, where section 5 of loading.md asks that of every read. The
  papers are the fuller statement.
- **Least settled**: bounds, above all the bound of a credential, and
  recovery from a writer that stops part way. Read them as proposals that
  have been attacked, and not as proved.

## 8. What follows the rulings

1. **The rulings.** The five questions of section 6 first, and then the
   first seven of the plan's, with 10, 20 and 26.
2. **The Lean, in nine steps**, each its own pull request with an
   independent review, in the order of [plan.md section
   8](access-resolution/plan.md#8-the-lean-in-order). Each adds its rows to
   "What is proved" in [spec/README.md](../spec/README.md#what-is-proved).
3. **The faster methods**, each implemented only once its theorem is merged,
   with the plain check kept beside it and a switch to turn it off
   ([AGENTS.md](../AGENTS.md)).
4. **The plugin.** It is written to the specification, and tested on both
   paths against the rows the specification checks.
5. **Outside this repository.** If the change to the core is ruled in, it
   goes to Seneca as a pull request. The interface for planned reads goes to
   the stores. Seneca's issues on patrun 10 and 11 stay open until Seneca
   takes those releases.

## 9. How work is done here

- [AGENTS.md](../AGENTS.md) holds the rules. The plain check comes first,
  and no faster method is implemented that the specification does not state
  and prove.
- `sketch/` holds working papers. Nothing in it is adopted until the
  maintainer rules, and no page under `spec/` relies on it.
- Every theorem is proved in full, and depends on nothing beyond Lean's
  three standard axioms. The build in CI checks every proof, and a warning
  fails it.
- patrun is the source of truth for definitions and names. What a router
  answers belongs to patrun, whose definition and two ports change together.
- The pages are written in plain declarative sentences, in British spelling.

## Sessions

The sessions that [spec/README.md](../spec/README.md#sessions) lists:

- [Policies: merging permissions and excluding from
  them](https://claude.ai/code/session_01U3n7wWmvBRC9G4e2w16UvW)
- [Everything from 2026-12-04 on: the specification on patrun's definition,
  the coverage analyses, the rulings, the plan, the working papers and this
  handover](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
