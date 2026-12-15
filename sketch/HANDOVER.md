# Handover

Where the work on SenecaAccess stands after the rulings of 2026-12-11,
2026-12-12 and 2026-12-14, for whoever takes it up. It is a working paper,
as everything under `sketch/` is. It adopts nothing of its own: it records
what the maintainer has ruled. Where it differs from a page it cites, the
cited page is right.

The specification began on 2026-11-26. Its first five pull requests came
before [the
session](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp) that did
everything from [#6](https://github.com/senecajs/SenecaAccess/pull/6) to
this handover as it stood at the end of 2026-12-10, on SenecaAccess and on
[patrun](https://github.com/rjrodger/patrun), whose definition the
specification takes. [A third
session](https://claude.ai/code/session_01MCLq6RWnxzCE3gPhgjfDwp) took the
work up on 2026-12-11, put the questions to the maintainer and recorded the
answers here. [Sessions](#sessions) lists the sessions that worked on it.

## 1. In short

- **The specification is complete for one check.** It says whether a
  message, or an operation on one entity or on a list, is allowed by a
  policy, with keys that say which source they read, derived values, system
  values, what counts as left out and a check of every name passed. A
  message that names no entity has a check of its own, and a policy with a
  pattern that gives one key twice is refused when it is defined, both as
  ruled on 2026-12-11. Every theorem is proved, with no `sorry`, and the
  build on GitHub Actions checks every proof.
- **Five coverage analyses** tried the access rule on an online shop, a B2B
  SaaS, Slack, GitHub and Cloudflare. Of 299 rules, a policy decides 235, or
  79%, from the message, stored facts and system values alone, and all 299
  once derived values are added.
- **patrun** gives the patterns, the queries and the found value. npm 11.0.0
  and Go 0.6.0, released on 2026-12-09, keep a value's type, as the
  specification does.
- **A plan for resolving access quickly** is written in text, with four
  working papers on waiting for a policy, contexts that add policies,
  loading and building policies, and DynamoDB. What the maintainer has ruled
  of them is adopted. The rest is proposed. Of the Lean that they call for,
  the check of a message that names no entity is written, and so is the
  plan's first step, in four parts: the refusal of a key given twice,
  stored policies with the acting user's id left open, the prepared
  policy, and actors and reach. The second step is begun, in three parts
  so far: the operation context with the policies in force, the system
  values of a context with the pinned policy, and bounds with the guard
  list and the system's own messages. Writes are to come. The prepared
  policy is the first faster method that the
  specification states, a kept copy of a user's reach is the second, and
  the pinned policy of a reach is the third. The other seven steps are
  not started. Three theorems of the third step, on what an answer reads
  of a query, are written, since the theorems on where a request is use
  them.
- **The maintainer ruled on 47 of the plan's 64 questions, on 2026-12-11,
  2026-12-12 and 2026-12-14**, the five that shape the rest among them, and
  those that the first five steps of the Lean waited on. Three rulings went
  against what the papers proposed: Seneca's core is not changed, all three
  sorts of bound are wanted, and a message that names no entity is checked
  by the rule itself. Two more rulings answer points that the first step of
  the Lean raised: a user whose id is the text `*`, and an exclusion that
  leaves a value open. [Section 3](#3-what-the-maintainer-has-ruled) has
  the rulings.
- **17 questions wait on the maintainer**, with the rest of the plan's
  question 12, which is ruled in part. [Section 6](#6-the-questions) lists
  every question, ruled or open. [Section
  7](#7-what-is-not-verified-and-what-is-least-settled) has points that
  the Lean raised and that are not asked yet. The first to ask is what a
  message's own ids are compared with: as it is ruled, an answer can show
  where a project lies. Four more come with the part on bounds: where the
  bound of a place applies, whether the guard list is read for a request
  on an entity, whether a remove is a write for a bounded credential, and
  whether the system's own request reads a context.
- **The plugin is not written.**

## 2. Where everything is

| Path | What it holds |
|---|---|
| [spec/README.md](../spec/README.md) | The specification: the rule, policies, entities, keys, messages that name no entity, the found value, escaping the star, stored policies, actors and reach, the operation context with the system values of a context and the pinned policy, bounds with the guard list and the system's own messages, the plain check, the prepared policy, a kept copy of the reach, what is proved, and its scope |
| `spec/SenecaAccess/` | The Lean. `Examples.lean`, `EntityExamples.lean`, `StoredExamples.lean`, `PreparedExamples.lean`, `ReachExamples.lean`, `ContextExamples.lean`, `PinnedExamples.lean` and `BoundsExamples.lean` hold the worked examples, and `Coverage/` the five analyses |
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
- **The change to Seneca's core** that would let an inward task wait is [a
  patch in this repository](access-resolution/inward-wait.diff). The
  maintainer ruled on 2026-12-11 that the core does not take it. It is kept
  as a record of what was tried, and it is not put to Seneca.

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
  defined (`Policy.define`). The ruling of 2026-12-11 on a key given twice
  adds a second refusal.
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

**2026-12-11**

Each of these answers a question of [section 6](#6-the-questions), which
gives the question's number. Until the Lean states them, they are stated in
the working papers: [the plan's
README](access-resolution/README.md#questions-for-the-maintainer) marks each
of its questions that is ruled, and each paper opens with the rulings that
bear on it.

- **The scope rule is the rule for contexts.** A policy holds only inside
  the scope of the actor that owns it: that actor's own kind and id, and the
  ownership fields of its record. An entity is placed by its own ownership
  fields, and a message that names no entity by the completed context
  ([contexts.md](access-resolution/contexts.md) sections 2 and 3).
- **Seneca's core does not take the change that lets an inward task wait.**
  The plugin works alone. It checks from memory, loads policies at the
  gateway, and diverts a message where the memory is cold. The divert wraps
  each message that it diverts, and rests on internals that the core does
  not promise to keep. A `direct$` message is refused when its policy is not
  in memory. This went against the proposal
  ([interception.md](access-resolution/interception.md) sections 4 and 7).
- **A list that cannot be keyed is refused, and a page may be short.** On a
  store that reads by key, a list that cannot be planned as Queries on
  declared keys is refused before anything is read. The caller is told that
  it cannot be answered, and the operator which index is missing. Each
  request reads within a budget and returns a cursor, so a page may be short
  or empty without being the end. The end of a list is a reply with no
  cursor, and a number of rows to skip is refused
  ([dynamodb.md](access-resolution/dynamodb.md) section 5).
- **A change takes effect at the next request.** The gateway reads two
  numbers for each request, the version of the user's reach and one policy
  number, and stamps the request. A service uses a kept copy only where it
  is as new as the stamp. The later messages of one request use the numbers
  read at its start. A kept copy is read again after a minute whatever the
  numbers say ([loading.md](access-resolution/loading.md) section 5).
- **Bounds are wanted, all three sorts**: the bound of a place, the bound of
  a user and the bound of a credential. A request must also be allowed by
  every bound that applies. They go into the Lean with the contexts. The
  bound of a credential is stated together with its open condition: it holds
  only while no request that it allows can cause a request that is free of
  it. This went beyond the recommendation put with the question, which was
  to leave the bound of a credential until that condition is settled
  ([contexts.md](access-resolution/contexts.md) section 7). How the
  condition is kept was ruled on 2026-12-12, below.
- **A stored pattern names no system value of a kind**, such as `$org` or
  `$project`. The pairs that test them are added only when a policy is built
  for its owner's scope, and a policy whose pattern names one is refused
  when it is defined.
- **Being within the operation context is a rule of its own.** An entity
  outside the current context is refused, whatever the policy says. An
  entity is within the context when, for each kind that the completed
  context gives and the kind of entity is configured to carry, its ownership
  field equals that id. A field with no value is not a match, and a kind
  that the context does not give puts no condition.
- **The acting user is identified apart from the operation context.** A
  context names the kind `user` only where the work is on that user's own
  entities. For a message that names no entity, where the context names no
  user, the acting user is the user of the context.
- **A role is an actor.** A guest or an administrator of one organisation is
  a member of an actor that stands for that role there and owns the role's
  policy. That actor lies in the organisation by the `org_id` of its own
  record, and not by membership. Membership is followed through any number
  of steps. No flag passes every check.
- **A message with no identification is the system's own where it began in
  this process**, and is checked against a policy that the configuration
  gives the system. One that arrived from outside is refused.
- **The gateway sets the operation context, and it is checked for
  consistency alone.** Each service completes it from the records of the
  actors it names, so a project brings its organisation, and checks only
  that those records agree. A context that fails is not refused. It is
  answered as the context that names its user alone.
- **A pattern gives each key once.** A policy with a pattern that gives one
  key twice is refused when it is defined (`Policy.define`). The
  specification has it ([Keys](../spec/README.md#keys)).
- **A message that names no entity is checked by the rule on the message.**
  Its facts are the message, the system values and the actor's record, and
  the policy is asked about them by the rule itself (`Policy.Allows`). A
  fact that is missing is then not counted as met in an exclusion, as it is
  in the check of an entity. So an exclusion that tests a system value which
  the core did not fill is not met, and the message passes. This went
  against the proposal, which was to check such a message as an entity is,
  with no entity. The Lean states it (`Policy.AllowsMessage`,
  `Policy.checkMessage`). The answer did not name the actor's record, and
  the maintainer confirmed later that day that it is among the facts.
  [Section 7](#7-what-is-not-verified-and-what-is-least-settled) says how
  the ruling is read.
- **A group with no scope is held where its path is held.** An actor with
  the empty scope is held where the actor that led to it is held, so a group
  reached through a role of the organisation `o1` holds in `o1` alone. The
  user hands on the empty scope, and not its own, so a group that the user
  joins directly holds everywhere. An actor reached by two paths can be held
  in two scopes ([contexts.md](access-resolution/contexts.md) section 2).
- **There are chosen kinds, and a chosen role adds.** A chosen kind is one
  that no entity carries and a context may name, as for a role that must be
  switched on before it holds. Such a role holds only while the context
  names it, and its policy then adds to the others in force. A context that
  names it alone is completed from its record.
- **A stored pattern may leave the acting user's id open**, and no other
  value. Building fills it, so the policy that is asked holds plain values,
  and one stored policy serves every user
  ([loading.md](access-resolution/loading.md) section 4). The
  specification has it ([Stored
  policies](../spec/README.md#stored-policies)).
- **An entity that an organisation owns does not carry the kind `user`.** It
  holds its author or assignee in a plain field, such as `author_id`, and a
  role of the organisation grants "the acting user's own" by an open value
  on that field. A user's own policy reaches only what that user alone owns,
  and what a user may do everywhere comes from a group with no scope.
- **A policy with an open value is not built for a user whose id is the text
  `*`.** A pattern reads that text as the star, which takes any value, so
  the filled pattern would grant what every user owns. Building gives an
  error, and the actor holds no policy for that user. A policy with no open
  value is built as for any user. The question was not among the 64: the
  first step of the Lean raised it. The specification has the building and
  its error (`StoredPolicy.build`), and what the actor then owns: the
  policy that grants nothing (`Policy.ownedBy`).
- **A stored policy that cannot be defined when it is loaded leaves its
  actor with no policy.** The request goes on with the other policies in
  force, and the error is reported to the operator. A bound that cannot be
  defined refuses instead, since a bound takes away
  ([loading.md](access-resolution/loading.md) section 7). The
  specification builds no stored policy that cannot be defined
  (`StoredPolicy.build`), and the actor of one that is not built owns the
  policy that grants nothing (`Policy.ownedBy`). A stored bound that is
  not built is that policy as well, and as a bound it refuses
  (`Policy.boundByIn`, `Policy.boundByIn_of_error`).
- **A record of an actor that lacks a required ownership field counts as no
  record.** The configuration says which ownership fields the record of
  each kind of actor must carry, such as `org_id` for a project and for a
  role. An actor whose record lacks one is in no reach: its policy is held
  nowhere, and nothing is reached through it. So a role whose record has
  lost its `org_id` grants nothing, and does not become a role that is held
  everywhere ([contexts.md](access-resolution/contexts.md) section 2).
- **The kept copy of a reach holds memberships alone.** It lists the
  memberships of the actors that the user reaches, and nothing of any
  record. The scope and the policy of each actor are read from the actors'
  records. A change to a record is then one write, and holds from the next
  request ([loading.md](access-resolution/loading.md) section 1).
- **An entity carries every kind of where it lies, and the plugin completes
  it on each save.** The plugin fills the ownership fields from the records
  of the actors that they name. It refuses the save where they disagree,
  where an actor that they name has no record, or where the kind of entity
  has no field for a kind that they give. A check then reads the entity
  alone, and a store can narrow a list by the fields
  ([contexts.md](access-resolution/contexts.md) section 3).
- **A key of a message that names no entity repeats the completed
  context**, where the configuration names the key as an ownership field,
  as it does `org_id`. The key must equal the id that the completed context
  gives its kind, and a key for a kind that the completed context does not
  give is refused. An action that reads the key then works only where the
  policies in force hold. A message about another user therefore names
  that user in the context
  ([contexts.md](access-resolution/contexts.md) section 3).
- **The Lean is done in the plan's nine steps, in the plan's order.** A
  large step may be split into several pull requests, each with its own
  independent review. Step 1 is done as three: stored policies, the prepared
  policy, and actors and reach.
- **How the work is done.** Each change is a pull request. Each Lean step is
  read by an independent reviewer, and the session that opened it merges it
  once the review's findings are dealt with and the build passes. Nothing is
  released, and nothing is pushed to a default branch directly.

**2026-12-12**

Four more answers, each to a question of [section 6](#6-the-questions).
Each was the choice that the papers proposed.

- **A create is filled from the completed context, and then checked.** The
  plugin fills each empty ownership field of a new entity from the
  completed context, and the entity as it will be stored is the one
  checked. A value that the client gives is kept, and must still lie within
  the context. `user_id` is filled from the acting user only where the kind
  of entity is configured to say so
  ([contexts.md](access-resolution/contexts.md) section 9, question 8).
- **A granted pattern may name a field that building also pins.** Where its
  value agrees with the pin, nothing is added. Where it differs, the
  pattern can match nothing in that scope, and it is left out of that form.
  So no pattern gives a key twice, and one stored policy still serves roles
  in several organisations. The join that the specification has gives this
  (`joinPattern`).
- **The write of a membership is checked where the joined actor lies.** A
  membership is an entity that carries the ownership fields of the actor
  that gains the member. So only a user with a policy in force in the
  organisation `o0` adds a member to a role of `o0`. A group with no scope
  carries nothing, so only a policy that is held everywhere adds to it or
  creates it ([contexts.md](access-resolution/contexts.md) section 5).
- **An organisation writes its own stored policies, and what decides the
  access of others is set from above.** A stored policy is an entity that
  carries the ownership fields of the organisation that wrote it, or none.
  The record of an actor may name only a policy whose fields its own scope
  gives, or one that carries none. The policy and the bound of an
  organisation, a project or a user are named from above: a role of the
  organisation names a project's, and only a policy that is held everywhere
  names an organisation's or a user's. What keeps an organisation's roles
  from a message whose action is not confined to the context was settled
  later that day, below
  ([contexts.md](access-resolution/contexts.md) sections 5 and 8).

Four more followed later that day. Three settle what was still to settle
of two questions, and one confirms three readings. Each was the choice
that was put forward with the question.

- **The bound of a credential is kept by a list in the configuration.**
  The configuration names the kinds of entity that no request made with a
  bounded credential may create or change, whatever its bound says:
  credentials and what leads to one, stored policies, and whatever starts
  a message later. That covers the saves that an action makes for the
  request as well. A kind that is left off the list is a way out of every
  such bound ([contexts.md](access-resolution/contexts.md) section 7).
- **The bound of a place binds support staff, and not the system's own
  messages.** Support staff are bound as any user is: to write in a
  suspended organisation they first lift its bound, from above. The
  system's own messages are checked against the policy that the
  configuration gives the system, and against no bound. So no bound of a
  place refuses the system's work. Two reasons came with the choice. A
  message of a plugin's own that is refused ends the process. And AWS
  exempts its service-linked roles from service control policies in the
  same way.
- **A list in the configuration guards the messages that are not confined
  to their context.** It names the messages for which only a policy that
  is held everywhere is in force. No role of an organisation can then be
  granted one, whatever its stored policy says. A message that is left
  off the list is not guarded
  ([contexts.md](access-resolution/contexts.md) section 8).
- **Three readings are confirmed.** A message that names no entity is
  refused where a key which is named as an ownership field differs from
  the completed context. The record of an organisation, a project or a
  user is created from above, as its policy and its bound are named from
  above, and each of those writes is checked with the record placed by its
  other ownership fields alone. And the setting that fills `user_id` from
  the acting user is for the kinds of entity that a user alone owns
  ([section 7](#7-what-is-not-verified-and-what-is-least-settled)).

**2026-12-14**

Eight answers, in two dialogs. Each was the choice that was put forward
with the question. Six answer questions of [section 6](#6-the-questions).
Two answer points that the earlier rulings had left: where an open value
may stand, and which policy the record of an organisation, a project or a
user may name.

- **An exclusion may leave a value open, as a grant may.** "Any expense but
  the acting user's own" is then written once for every user. One hazard is
  recorded with it. Where a policy is built with the id as a number and the
  entities hold it as a text, the exclusion does not apply, and more is
  allowed. The calling code builds with the id in the form in which the
  entities hold it. An exclusion that is written by hand on an id has the
  same hazard. The other choices were that building refuses a stored
  policy whose exclusion leaves a value open, and that building refuses an
  id which is not a text wherever a value is left open. The Lean for
  stored policies allowed such an exclusion already, and the specification
  says why the hazard is there: it compares an id as a value, and a number
  is not a text ([Stored policies](../spec/README.md#stored-policies)).
- **The record of an organisation, a project or a user names only a policy
  whose fields come from above.** The policy, and the bound, that such a
  record names carry only the ownership fields that the record's other
  fields give. The bound of the organisation `o0` then carries no field,
  and that of the project `p0` may carry `org_id: o0`. So no administrator
  of `o0` can rewrite the policy behind the bound of `o0`. An organisation
  that wants one policy for all its members gives it to a role
  ([contexts.md](access-resolution/contexts.md) section 5). The answer of
  2026-12-12 had left this open, and
  [section 7](#7-what-is-not-verified-and-what-is-least-settled) says how.
- **Each store declares what it can test.** A store declares whether it
  can test "one of", "or" and "not". For a store that cannot, the condition
  is made weaker, which is still sound, and the plain check runs on what is
  read. A store that reads by key declares its keys and indexes, with the
  attributes that each requires, and may refuse a request that none of
  them serves (plan question 16;
  [plan.md](access-resolution/plan.md) section 7).
- **Parity is stated for a store in which every entity is well named.**
  The plugin checks the names of an entity on every save. An entity that
  was written before the plugin was installed, or behind its back, is
  outside what is proved (plan question 23; plan.md section 6).
- **A filtered read is allowed, within the budget of the request.** On a
  store that reads by key, a keyed Query may read more than it returns. The
  budget bounds the cost: a number of read units and a largest number of
  Queries, both set in the configuration. The plugin cannot tell a cheap
  filter from a dear one before the read, so a dear one gives short pages.
  A list whose page spends a whole budget and cannot move its place on is
  refused (DynamoDB question 2;
  [dynamodb.md](access-resolution/dynamodb.md) sections 4 and 5).
- **The application may pass a record once for a whole list**, where it
  would pass that same record with every entity of the list. The theorem
  takes that as a hypothesis, and the application vouches for it. A pair on
  the record then counts as known before the store is read (plan question
  24; plan.md section 6).
- **The plugin writes helper fields where the configuration declares
  them.** A helper is declared for a kind of entity, under a name that the
  plugin reserves. On DynamoDB a helper is one string or number with an
  index of its own. A helper serves no list until every stored entity has
  been checked to carry it, and helpers stand for the patterns of grants
  alone (plan question 17 and DynamoDB question 7).
- **The application may declare a condition for a derived value.** The
  condition holds whenever the derived value has a given value, and a
  declaration may say "exactly when". The theorem takes the declaration as
  a hypothesis: the application vouches for it, and its tests carry it. The
  final check still runs on every entity that is read. So a wrong
  declaration can drop an entity from a list, and can never add one. A
  count that is taken in the store rests on the declaration alone (plan
  question 18; plan.md section 6).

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
- **The rulings of 2026-12-11, 2026-12-12 and 2026-12-14**, recorded here
  and in the working papers:
  [#33](https://github.com/senecajs/SenecaAccess/pull/33), and those that
  followed with [#34](https://github.com/senecajs/SenecaAccess/pull/34),
  [#36](https://github.com/senecajs/SenecaAccess/pull/36) and
  [#37](https://github.com/senecajs/SenecaAccess/pull/37).
- **The check of a message that names no entity**, as ruled:
  [#34](https://github.com/senecajs/SenecaAccess/pull/34).
- **A pattern gives each key once**, as ruled, and two patterns are put
  together as one, which gives each key once where the first does. It is
  the first part of the first step of the plan's Lean:
  [#35](https://github.com/senecajs/SenecaAccess/pull/35).
- **Stored policies.** As ruled: the acting user's id as the one value
  that can be left open, the policy that is built for a user, and no
  policy built for the id `*` where a value is open. The specification
  writes a stored policy as a flat list of clauses. That form is what
  loading.md proposes, and it is not ruled (section 7). It is the second
  part of the first step:
  [#36](https://github.com/senecajs/SenecaAccess/pull/36).
- **The prepared policy**, the first faster method that the specification
  states. A policy that can be defined is asked of patrun routers, in
  three forms: a router for each clause, one router for all the clauses,
  and one router for a stored policy, which is prepared once for every
  user. Each is proved to give the answers of the rule and of the entity
  check. It is the third part of the first step:
  [#37](https://github.com/senecajs/SenecaAccess/pull/37).
- **Actors and reach.** As ruled: a role is an actor, the reach of a user
  follows memberships in any number of steps, a group with no scope is
  held where the actor that led to it is held, an actor whose record lacks
  a field that its kind must carry counts as having no record, and the
  actor of a stored policy that is not built holds no policy. The policy
  that applies to a user is the merge of the policies that the actors of
  the reach own. A kept copy of a reach holds memberships alone, as ruled,
  and is the second faster method that the specification states. It is
  the last part of the first step:
  [#38](https://github.com/senecajs/SenecaAccess/pull/38).
- **The operation context and the policies in force**, the first part of
  the second step. As ruled: a context is completed from the records of
  the actors that it names, and one that is not consistent is completed
  as its user alone. An entity says where it lies by its ownership fields,
  and a message that names no entity is placed by the completed context.
  The policy of an actor is in force where the request lies in a scope
  that the actor is held in. An update is checked at both ends, a list one
  entity at a time, and a message's own ids repeat the context. Proved of
  it: ownership never grants, an actor that is held only in scopes which
  contradict the context is in force for nothing in it, a new membership
  takes nothing away, a kept copy that covers the reach changes no answer,
  and three statements of contexts.md section 6 on what a context names:
  [#39](https://github.com/senecajs/SenecaAccess/pull/39).
- **The system values of a context, and the pinned policy**, the second
  part of the second step. As ruled: the core writes where a request is
  as system values, one for each kind of actor, and no stored pattern
  tests the context. A policy that is built for an actor gains the ids of
  a scope that the actor is held in, in one form for a kind of entity and
  in another for a message that names no entity. A granted pattern that
  names a pinned field keeps it once, or is left out where the two
  differ. Proved of it: a policy that names no system value of a kind
  answers alike wherever the request is, a pinned policy can be defined
  where the policy can, in a configuration that is well named, and the
  rule for a request in a context is what the check of one policy
  answers for the pinned policy of the reach, under the conditions that
  [section 7](#7-what-is-not-verified-and-what-is-least-settled) lists.
  With its guard, the pinned policy answers as the rule does whatever
  the scopes of the reach hold. The theorem on the rule is statement 4
  of contexts.md section 6, and makes the pinned policy the third faster
  method that the specification states:
  [#40](https://github.com/senecajs/SenecaAccess/pull/40).
- **Bounds, the guard list and the system's own messages**, the third
  part of the second step. As ruled: a request must also be allowed by
  every bound that applies to it, the bound of a place, of a user and of
  a credential. The bound of a place binds whoever acts. A list in the
  configuration names the kinds of entity that no request made with a
  bounded credential may write, and another the messages for which only a
  policy that is held everywhere is in force. A bound that cannot be
  defined refuses. A request with no identification is the system's own
  where it began in this process, and is checked against the policy that
  the configuration gives the system and against no bound. One that
  arrived from outside is refused. Proved of it: the lists and the bounds
  only take away, each bound binds, a place with no record refuses,
  naming more in a context still never allows an entity that was
  refused, and a request with bounds is still the check of one policy,
  for which the pinned policy of the reach still answers. Two things
  wait on writes, which are the part that follows: the record of a new
  organisation or project cannot be created yet, and the bound of a
  place holds only for the entities that carry every kind of where they
  lie ([section 7](#7-what-is-not-verified-and-what-is-least-settled)):
  [#41](https://github.com/senecajs/SenecaAccess/pull/41).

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

## 5. What the working papers hold

[The plan in short](access-resolution/README.md#the-plan-in-short) gives the
whole of it. What the rest depends on, with what is ruled of each:

- **Waiting** ([interception.md](access-resolution/interception.md)).
  Nothing in Seneca's core can hold every message today without wrapping or
  replacing something. Six ways wait: four wrap something, one replaces a
  function inside the core, and the sixth, at the gateway, covers only its
  own requests. A change of about 60 lines would let an inward task wait. It
  was tried on a copy of the core, whose own 504 tests pass, with 11 new
  ones. Ruled: the core does not take it. The plugin checks from memory in
  an inward task, loads policies at the gateway, and diverts a message where
  the memory is cold. Section 6 of interception.md lists what a check has to
  guard against, and section 10 of plan.md takes up four of those points: a
  task that fails with a value that is not an `Error` lets its message
  through, a refused `fatal$` message ends the process, a replayed message
  is answered before the identification is settled, and a check that loads
  through the root instance can hang a gated message until it times out. For
  the first three the papers proposed a change to the core, and those
  questions are open: they have to be put again for a plugin that works
  alone.
- **Contexts** ([contexts.md](access-resolution/contexts.md),
  [use-cases.md](access-resolution/use-cases.md)). Ruled: a policy holds
  only inside the scope of the actor that owns it. The scope is the actor's
  own kind and id, where that kind is carried or chosen, and the ownership
  fields of the actor's own record. An entity says where it lies by its own
  ownership fields, which the plugin completes on each save, and a message
  that names no entity is placed by the context. One stored policy then
  serves the same role in every organisation, since the policy of a scoped
  actor needs no id of an organisation or a project to say where it holds.
  Section 4 of contexts.md tests it on the 22 use cases against three other
  rules, R0, R1 and R3, of which R3 leaks. The scope rule gives the expected
  answer in all 22. Three of them need bounds, a second policy that a
  request must also be allowed by, and bounds are ruled in, all three sorts.
  Two need a condition that contexts.md puts beside the rule, and both are
  ruled: option M in case 11, and no kind `user` on what an organisation
  owns in case 14.
- **Loading** ([loading.md](access-resolution/loading.md)). A policy is
  stored as fixed versions of a flat list of clauses. Eight steps lead from
  the identification to an answer. The first seven give the prepared
  policies, patrun routers kept under each policy's id and version, and the
  eighth asks them. Ruled: the gateway stamps each request with two numbers,
  the version of the user's reach and one policy number, and a kept copy is
  used only where it is as new as the stamp. So a change takes effect at the
  next request. The kept copy of a reach holds memberships alone, which is
  ruled as well. Proposed: that holds only with an order of writing and of
  reading in which no write overwrites blindly, the policy number is raised
  by an atomic add, and every read is strongly consistent: a writer's, the
  gateway's and each service's. It holds for a writer that finishes. Where a
  writer stops part way, a service can answer by the old state for a bounded
  time. A kept copy is read again after a minute, which is ruled, and
  another process finishes a change of membership, which is proposed.
- **DynamoDB** ([dynamodb.md](access-resolution/dynamodb.md)). Ruled: every
  list is planned as Queries on declared keys, and a request that cannot be
  planned so is refused before anything is read. Each request reads within a
  budget, and returns a cursor. The scope rule supplies most of the keys.
  Proposed: the cursor can pass a run of items that the store's filter
  drops, and it is sealed. seneca-dynamo-store scans by default, reads every
  page into memory and ignores a limit, and a query object of the entity API
  cannot state a plan. So the plan proposes a new interface for planned
  reads, which that store would implement, or a new store.

The Lean comes in nine steps, each its own pull request ([plan.md section
8](access-resolution/plan.md#8-the-lean-in-order)). The rulings of
2026-12-11 open the first. [Section 8](#8-what-follows) says what each of
the first steps still waits on.

## 6. The questions

The plan has 64 questions: its own 26, and the 38 that the working papers
add. Each is given below under its number, and the numbers do not change. A
question that is ruled says so, with the ruling in short, and [section
3](#3-what-the-maintainer-has-ruled) has each ruling in full. A question
that is open says what is proposed for it. The page linked has the argument
and the other choices.

**47 are ruled**, on 2026-12-11, 2026-12-12 and 2026-12-14:

- of the plan's own, 1 to 7, 10, 11, 13, 16 to 18, 20, 21 and 23 to 26,
  with 8 and 12 in part;
- on waiting, 1, 2 and 4;
- on contexts, all fourteen;
- on loading, 2 to 5 and 8;
- on DynamoDB, 1 to 3 and 7.

**17 are open**, with the rest of the plan's question 12:

- of the plan's own, 9, 14, 15, 19 and 22;
- on waiting, 3, 5, 6 and 7, which are also the open part of the plan's
  question 8;
- on loading, 1, 6 and 7;
- on DynamoDB, 4 to 6, 8 and 9.

Two rulings answer points that are not among the 64: a policy with an open
value is not built for a user whose id is the text `*`, and an exclusion
may leave a value open as a grant may.

The five questions that shape the rest are all ruled: the rule for contexts
(plan question 1), the change to the core (plan question 8), lists by key
(DynamoDB questions 1 and 3), when a change takes effect (loading question
3) and bounds (plan question 21). [Section 8](#8-what-follows) says which
open questions each Lean step waits on.

### 6.1 The plan's 26

From [the questions for the
maintainer](access-resolution/README.md#questions-for-the-maintainer).

1. **Which policies apply in an operation context?** Ruled: the scope rule.
   A policy holds only inside the scope of the actor that owns it. An entity
   is placed by its ownership fields, and a message that names no entity by
   the completed context.
2. **May a pattern test the operation context?** Ruled: no. The core writes
   the completed context as system values named for each kind, such as
   `$org`. The pairs that test them are added only when a policy is built
   for its owner's scope. A stored pattern names none, and a policy whose
   pattern does is refused when it is defined.
3. **Is being within the context a rule of its own?** Ruled: yes. An entity
   outside the current context is refused, whatever the policy says.
4. **When is an entity within the context?** Ruled: for each kind that the
   completed context gives and the kind of entity is configured to carry,
   the field equals that id. A missing value is not a match, and a kind that
   the context does not give puts no condition.
5. **Is the acting user part of the operation context?** Ruled: no. The user
   is identified apart. A context names `user` only where the work is on
   that user's own entities. For a message that names no entity, where the
   context names no user, the acting user is the user of the context.
6. **How is a guest, or an administrator, of one organisation modelled?**
   Ruled: as a member of an actor that stands for that role in that
   organisation, and owns its policy. That actor lies in the organisation by
   the `org_id` of its own record. Membership is followed through any number
   of steps. No flag passes every check.
7. **What becomes of a message with no identification?** Ruled: one that
   began in this process is the system's own, and is checked against a
   policy that the configuration gives the system. One that arrived from
   outside is refused.
8. **May the core change?** Ruled in part: the core gains no inward step
   that may wait. The plugin works alone, as question 1 of 6.2 has it. Open:
   the four smaller changes to the core that interception.md asks for, which
   are questions 3, 5, 6 and 7 of 6.2.
9. **Where is the identification kept, and is it trusted from a transport?**
   Proposed: ids only, kept by the core where an action cannot replace them.
   A transport is trusted as now, and that is stated as an assumption.
10. **Who sets the operation context, and is it checked?** Ruled: the
    gateway sets it from what the client names. Each service completes it
    from the records of the actors it names, and checks it for consistency
    alone. One that fails is answered as the context that names its user
    alone, and is not refused.
11. **May a kept policy or membership be out of date?** Ruled: a change
    takes effect at the next request. Each request is stamped with the
    version of the user's reach and one policy number, and a kept copy is
    used only where it is as new as the stamp. The later messages of one
    request use the numbers read at its start. A kept copy is read again
    after a minute, whatever the numbers say. Still proposed: the order of
    writing and reading of loading.md section 5, under which that holds, and
    that another process finishes a change of membership whose writer
    stopped (question 6 of 6.4).
12. **What does a limit mean?** Ruled in part, for a store that reads by
    key: each request reads within a budget and returns a cursor. A page may
    be short or empty without being the end. The end of a list is a reply
    with no cursor, and a number of rows to skip is refused. Open, and
    proposed: a limit means the first entities, in the order asked for, that
    the actor may load. A count counts only those, and is taken from the
    store only where the condition is exact. A load by a query, and a remove
    of one match, take the first entity that the actor may load or remove.
13. **Ownership fields on create and update.** Ruled. A create fills each
    empty ownership field from the completed context, and the entity as it
    will be stored is the one checked. A value that the client gives is
    kept, and must still lie within the context (2026-12-12, with question
    8 of 6.3). Every save completes the ownership fields from the records
    of the actors they name, and a save where they disagree is refused, as
    question 12 of 6.3 has it. It follows from the rule that an update
    cannot change a field of a kind that the context names: the stored
    entity and the updated one are both within the context.
14. **The store's own driver and language.** Proposed: refused, unless a
    permission grants that message by name.
15. **A refused load by id.** Proposed: it answers as if nothing was found.
16. **What may the plugin ask of a store?** Ruled, on 2026-12-14: each
    store declares whether it can test "one of", "or" and "not". The
    condition is made weaker for one that cannot, which is still sound, and
    the plain check runs on what is read. A store that reads by key
    declares its keys and indexes, with the attributes that each requires,
    and may refuse a request that none of them serves.
17. **May the plugin write helper fields on entities?** Ruled, on
    2026-12-14: yes, where the configuration declares one for a kind of
    entity, under names the plugin reserves. On DynamoDB a helper is one
    string or number with an index of its own. A helper serves no list
    until every stored entity has been checked to carry it, and helpers
    stand for the patterns of grants alone.
18. **May the application declare a condition for a derived value?**
    Ruled, on 2026-12-14: yes, and a declaration may say "exactly when".
    The theorem takes it as a hypothesis, and the application's tests
    carry it. The final check still runs on every entity that is read. A
    count that is taken in the store rests on the declaration alone.
19. **Does SenecaAccess replace seneca-owner and seneca-perm?** Proposed:
    yes.
20. **May a pattern give one key twice?** Ruled: no. A policy with such a
    pattern is refused when it is defined. The specification has it
    (`Policy.KeyedOnce`, `Policy.Definable`, `Policy.define`).
21. **May nothing be denied for everyone?** Ruled: bounds, all three sorts.
    A bound is a second policy that a request must also be allowed by. An
    organisation or a project may have one, and so may a user and a
    credential. The bound of a credential is stated with its condition: it
    holds only while no request that it allows can cause one that is free of
    it. How that condition is kept was ruled on 2026-12-12: by a list in
    the configuration (question 7 of 6.3).
22. **What does a remove of every match do where some are refused?**
    Proposed: it removes those that pass and leaves the rest.
23. **What becomes of a broken name in an entity that is never read?**
    Ruled, on 2026-12-14: parity is stated for a store in which every
    entity is well named, and the plugin checks the names on every save.
    An entity that was written before the plugin was installed, or behind
    its back, is outside what is proved.
24. **May the application pass a record once for a whole list?** Ruled, on
    2026-12-14: yes, where it would pass that same record with every
    entity. The theorem takes that as a hypothesis, and a pair on the
    record counts as known before the store is read.
25. **Are nine Lean steps, each its own pull request, the right size and
    order?** Ruled: yes, the nine steps in the plan's order. A large step
    may be split into several pull requests, each with its own independent
    review. Step 1 is done as three.
26. **How is a message that names no entity checked?** Ruled: by the rule on
    the message. The message, the system values and the actor's record are
    the facts, and the policy is asked about them by the rule itself. A fact
    that is missing is not counted as met in an exclusion. The proposal was
    the entity check with no entity, and the ruling went against it.

### 6.2 Waiting: seven

From [interception.md section
9](access-resolution/interception.md#9-questions-this-raises).

1. **Does the core take the change?** Ruled: no. The plugin works alone.
2. **What does the plugin do before the core has it?** Ruled, as what the
   plugin does for good: it checks from memory, loads policies at the
   gateway, and diverts a message where the memory is cold.
3. **Is a replayed message checked?** Open. Proposed before question 1 was
   ruled: yes, by a change to the core, whose replay task moves after the
   check, or gives a kept result only to the same identification. A plugin
   that works alone can turn the kept results off, by the option
   `history.active`.
4. **Is a `direct$` message refused when its policy is not in memory?**
   Ruled, with question 1: yes. A `direct$` message cannot wait, so the
   divert cannot hold it.
5. **Does a refusal end the process where the message carries `fatal$`?**
   Open. Proposed before question 1 was ruled: no, by a change to the core,
   since a refusal is an answer and not a failure of the system. In the core
   as it is, a refused `fatal$` message ends the process. What a plugin that
   works alone can do about it has not been examined.
6. **May the outward list wait as well?** Open. Proposed before question 1
   was ruled: yes, by the same change to the core. Without it, the check of
   a reply has only what is in memory, and a list whose check needs a read
   for each entity is refused (interception.md section 7).
7. **Does a task that fails with any value refuse the message?** Open.
   Proposed before question 1 was ruled: yes, in the core or in `ordu`, as a
   condition of the change. The plugin's own task catches everything and
   refuses in any case.

Questions 3, 5, 6 and 7 each propose a change to the core. They are to be
put to the maintainer again, for a plugin that works alone.

### 6.3 Contexts: fourteen

From [contexts.md section
9](access-resolution/contexts.md#9-questions-this-raises).

1. **Which rule?** Ruled: the scope rule.
2. **Is the user's own policy scoped to the user?** Ruled: yes, as every
   actor's is. An entity that an organisation owns does not carry the kind
   `user`, and holds its author or assignee in a plain field. What a user
   may do everywhere comes from a group with no scope.
3. **Is a group with no scope held where the actor that led to it is held?**
   Ruled: yes. The user hands on the empty scope, so a group that the user
   joins directly is held everywhere.
4. **Is the context checked for consistency alone, and what becomes of one
   that fails?** Ruled: yes. One that fails is answered as the context that
   names its user alone, and is not refused.
5. **Does a key of a message that is named as an ownership field have to
   repeat the completed context?** Ruled: yes, and a key for a kind that
   the completed context does not give is refused.
6. **Are there chosen kinds?** Ruled: yes. A chosen role holds only while
   the context names it, and adds to the others in force. It does not
   replace them.
7. **Are there bounds?** Ruled: yes, all three: the bound of a place, the
   bound of a user, which follows the acting user, and the bound of a
   credential. The bound of a credential holds only while no request that it
   allows can cause one that is free of it, and it is stated with that
   condition. Ruled on 2026-12-12: the condition is kept by a list in the
   configuration, of the kinds of entity that no request made with a
   bounded credential may create or change. The bound of a place binds
   support staff as it binds any user. The system's own messages are
   checked against the configuration's policy alone, and no bound applies
   to them.
8. **Who fills an ownership field on a create?** Ruled, on 2026-12-12: the
   plugin fills an empty one from the completed context, and the entity as
   it will be stored is the one checked. A value that the client gives is
   kept, and must still lie within the context. `user_id` is filled from
   the acting user only where the kind of entity is configured to say so.
9. **Does a context that names a project also name its organisation?**
   Ruled: yes. The context is completed from the records of the actors it
   names.
10. **Is the acting user the user of the context, where the context names
    none?** Ruled: yes, for a message that names no entity.
11. **Who may write a membership?** Ruled, on 2026-12-12: a membership is
    an entity that carries the ownership fields of the actor that gains the
    member, and the write is checked there. A group with no scope carries
    nothing, so only a policy that is held everywhere adds to it or creates
    it.
12. **Does an entity carry every kind of where it lies?** Ruled: yes. The
    plugin completes the ownership fields on each save from the records of
    the actors that they name. It refuses a save where they disagree, where
    an actor that they name has no record, or where the kind of entity has
    no field for a kind that they give. A record of an actor that lacks an
    ownership field which its kind must carry counts as no record: its
    actor is in no reach, and nothing is reached through it.
13. **May a stored pattern name a system value of a kind?** Ruled: no. A
    policy whose pattern names one is refused when it is defined. Ruled as
    well, on 2026-12-12: a granted pattern may name a field that building
    also pins, and it is left out of a form in which its value differs from
    the pin.
14. **Who may write a stored policy, and which may an actor own?** Ruled,
    on 2026-12-12: a stored policy is an entity that carries the ownership
    fields of the organisation that wrote it, or none, and its write is
    checked there. So an organisation writes policies of its own. The
    record of an actor may name only a policy whose fields its own scope
    gives, or one that carries none. The policy and the bound of an
    organisation, a project or a user are named from above: a role of the
    organisation names a project's, and only a policy that is held
    everywhere names an organisation's or a user's. Ruled as well, later
    that day: the record itself is created from above, and a list in the
    configuration names the messages for which only a policy that is held
    everywhere is in force. That keeps an organisation's roles from a
    message whose action is not confined to the context. Ruled on
    2026-12-14: the policy, and the bound, that the record of an
    organisation, a project or a user names carry only the ownership
    fields that the record's other fields give.

### 6.4 Loading: eight

From [loading.md section
9](access-resolution/loading.md#9-questions-this-raises).

1. **Is a version of a stored policy fixed once written?** Proposed: yes.
2. **Does the gateway stamp each request with the two numbers?** Ruled: yes.
   It reads the version of the user's reach and one policy number for each
   request. The gateway reads no data, and each service completes the
   context itself, as the plan's question 10 has it.
3. **Does a change take effect at the next request, and not at the next
   check?** Ruled: yes. The later messages of one request use the numbers
   read at its start, and a kept copy is read again after a minute whatever
   the numbers say. Still proposed: a stamp is good for a few seconds.
4. **May a stored policy leave the acting user's id open?** Ruled: yes, for
   that id alone. Building fills it.
5. **What becomes of a stored policy that cannot be defined when it is
   loaded?** Ruled: its actor holds no policy, the request goes on with the
   other policies in force, and the error is reported to the operator. A
   bound that cannot be defined refuses instead.
6. **Who writes the kept copy of a reach?** Proposed: the plugin, in the
   actions that write a membership. A change of membership is recorded
   before it starts, so that another process finishes one that stops part
   way.
7. **Is the policy number one number?** Proposed: yes, kept in several
   copies where the rate of requests needs it.
8. **Does the reach copy what an actor's record holds?** Ruled: no. It
   copies memberships alone, and the scope and the policy of each actor
   are read from the actors' records.

### 6.5 DynamoDB: nine

From [dynamodb.md section
14](access-resolution/dynamodb.md#14-questions-this-raises).

1. **Is a list that cannot be keyed refused?** Ruled: yes, before the store
   is read. The caller is told that the list cannot be answered, and the
   operator which index it lacks.
2. **Is a filtered read allowed, and within what budget?** Ruled, on
   2026-12-14: yes, within a budget of read units and a largest number of
   Queries for each request, both set in the configuration. A filter that
   reads much gives short pages, and a list whose page spends a whole
   budget and cannot move its place on is refused.
3. **May a page be short?** Ruled: yes. Each request reads within a budget
   and returns a cursor, so a page may be short or empty without being the
   end. The end of a list is a reply with no cursor, and a number of rows to
   skip is refused on this store. Still proposed: a page that gives nothing
   moves the place on (dynamodb.md section 5).
4. **May a list be as out of date as an index?** Proposed: yes by default,
   with a second read from the table as a setting.
5. **Is seneca-dynamo-store changed, or is a new store written?** Proposed:
   a new interface for planned reads, which that store then implements.
6. **One table for each kind of entity, or one for all?** Proposed: one for
   each kind, as now.
7. **Does the plugin write helper attributes?** Ruled, on 2026-12-14, with
   the plan's question 17: yes, where the configuration declares one for a
   kind of entity.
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
- **The divert is now the design, and it was run in one script.** The
  ruling of 2026-12-11 has the plugin work alone. Its divert runs the action
  by hand, which is a wrapping for each message that it diverts, on
  behaviour of the core that the core does not promise to keep. Section 4 of
  interception.md has what the run showed and what it leaves: a `direct$`
  message is refused when its policy is not in memory, a message that times
  out while it waits still runs later unless the task guards against it, and
  a task placed last runs after the subscribers have seen the message, while
  one placed earlier keeps a diverted message from them. What the divert
  needs of the core is not written down as a contract, and no test of the
  core covers it.
- **How the ruling on the core is read.** The question put was the change
  that lets an inward task wait, and the answer was "No, the plugin alone".
  It is read as settling that change and the divert. The answer says that a
  `direct$` message is refused when its policy is not in memory, so question
  4 of 6.2 is counted as ruled with it. It is not read as settling the four
  smaller changes to the core, questions 3, 5, 6 and 7 of 6.2, which stay
  open.
- **How the ruling on a message that names no entity is read.** The answer
  was "by the plain rule on the message's own facts", with the note that an
  exclusion on a system value which the core did not fill is then not met.
  It is read so: the facts are the message, the system values and the
  actor's record, gathered as they are for an entity, and the policy is
  asked about them by `Policy.Allows`, without the step that counts a fact
  which was left out as met (`Policy.asked`). The Lean defines it so
  (`Policy.AllowsMessage`, `Policy.checkMessage`), and the specification's
  page says the same ([Messages that name no
  entity](../spec/README.md#messages-that-name-no-entity)). Three things
  follow from this reading, and each is proved there. A system value that is
  not filled can let a message pass. An exclusion that tests a fact about an
  entity, which is a field, a field of a named record or a derived value,
  takes nothing away from a message, so a policy that keeps an entity out by
  such an exclusion does not keep a message out by it. And no derived value,
  and no record but the actor's, is passed for a message. One point went
  beyond the words of the answer: that the actor's record is among the
  facts. The answer said "the message's own facts", and its note shows that
  the system values are read. It does not say that the actor's record is.
  The independent review of the Lean raised this, and the maintainer
  confirmed on 2026-12-11 that the facts are the message, the system values
  and the actor's record.
- **How the ruling on a message's own ids is read.** The answer was that a
  key which is named as an ownership field must repeat the completed
  context, and that a key for a kind which the context does not give is
  refused. It is read so: a message whose key differs from the context is
  refused as well, and is not answered in some other place. The answer
  does not say so in those words. The maintainer confirmed the reading on
  2026-12-12, and the second step of the Lean states it.
- **How two rulings of 2026-12-12 were read.** Each answer was the choice
  that the papers proposed, and section 3 records each in the words of the
  answer. Three points went by the paper where the answer's words were
  shorter. The maintainer confirmed the first two later that day, and
  ruled for the third on 2026-12-14. The second step of the Lean states
  all three.
  - **The record of an organisation, a project or a user is created from
    above as well.** The answer says that the policy and the bound of such
    an actor are named from above, and that it is what contexts.md
    proposes. Question 14 of contexts.md also has the record itself
    created from above, and has each of those writes checked with the
    record placed by its other ownership fields alone. Both are read as
    ruled with it.
  - **Filling `user_id` from the acting user is for what a user alone
    owns.** The answer says that it is filled only where the kind of
    entity is configured to say so. By the ruling of 2026-12-11, an entity
    that an organisation owns does not carry the kind `user`. So the
    setting is read as one for the kinds of entity that a user alone owns,
    such as a profile or a token.
  - **Which policy such a record may name.** contexts.md proposed that
    the policy, and the bound, which the record of an organisation, a
    project or a user names carry only the ownership fields that the
    record's other fields give. The bound of `o0` then carries no field,
    and no administrator of `o0` can rewrite it. The answer of 2026-12-12
    did not say so. Its words were that the record of an actor may name a
    policy whose fields its own scope gives, and the scope of `o0` gives
    `org_id: o0`. By those words alone the record of `o0` could name, as
    its bound, a policy that `o0` itself may write. The maintainer ruled
    for the narrower rule on 2026-12-14.
- **What refusing a key given twice changed, beyond the words of the
  ruling.** The maintainer ruled on none of these by itself.
  - **The join is in the specification proper.** Two patterns are put
    together as one (`joinPattern`, in `SenecaAccess/Join.lean`). The one
    pattern matches what both match, and gives each key once where the
    first pattern does. No pattern is given where a pair of the second
    asks a key for one value and the pattern that it is put with asks it
    for another. It is stated beside the keys of a policy, and not among
    the coverage analyses. Leaving a pattern out where two values differ is
    also what the maintainer ruled on 2026-12-12 for a granted pattern that
    names a pinned field (contexts 13). The join was written before that
    ruling. It says what two patterns both match, and the second step of
    the Lean pins a policy with it (`Policy.pinnedEntity`,
    `Policy.pinnedMessage`).
  - **`Policy.both` is built on the join.** The coverage analyses hold by
    it a policy that two policies must both allow, and the working papers
    name it for bounds (loading.md section 3, contexts.md section 7). It
    put each pair of granted patterns end to end, which gives twice each
    key that both name, so what it built could not be defined where the
    two policies named one key. It now puts the two together by the join,
    and leaves out a pair of clauses that grants nothing, with the
    exclusions of that pair. What the policy allows is unchanged, and
    proved so (`Policy.allows_both_iff`, `Policy.allowsEntity_both_iff`,
    `Policy.allowsMessage_both_iff`). The policies are smaller. In the
    GitHub analysis the largest was that of mia's pending fine-grained
    token, at 64813 keys written, and it is now 1049. The largest now is
    that of olivia's classic token, at 4890, which was 18714.
    `Permission.both` is also called directly, in the Slack, SaaS and
    Cloudflare analyses. The other way was to leave `Policy.both` as it
    was, and to hold that what it builds is never defined.
  - **What `Policy.both` does with a policy that cannot be defined is not
    ruled.** It is proved to allow what both allow for any two policies,
    and to be one that can be defined where the two can. From a policy
    that cannot be defined it may still build one that can. The join puts
    each pair of the second pattern in so that its key is given once, and
    a pattern that is left out takes its keys with it. A pattern of the
    first policy that gives a key twice keeps it twice. Nothing rests on
    this: a policy is defined as a whole, as it is built, and `both` is a
    way to build one.
  - **The Cloudflare analysis** built the patterns of an account token
    with `@account` twice. It now builds them with the same join, and each
    of its answers is proved as before. The other builders of the analyses
    still put pairs end to end. What is proved is that each policy of each
    world can be defined, and not that every policy a builder could give
    can.
  - **The error names the key alone** (`PolicyError.twice`), as the error
    for a key that a policy may not name does. It does not say which
    pattern gives the key twice, and in a policy of hundreds of patterns
    that is little to go on. An implementation may say more. The entity
    check has an error of the same name for two records passed under one
    name (`NameError.twice`).
  - **Where an implementation sees a key given twice is not said.** A
    pattern held as an object, or read by a JSON parser, keeps one value
    for a key. So a pattern that it holds gives no key twice, and the
    refusal can be made only where a pattern is read as a list of pairs,
    or on the stored text. That is for the step that writes the plugin.
  - **What the question said of the specification**: that it reads a
    pattern which gives a key twice as one that matches nothing. That is
    so of the rule for two different exact values. A pattern that asks a
    key for a value and also with the star matches where the key has that
    value, and a router that holds it can differ from the rule even so: it
    keeps the pair given last, which may be the star. And it is not all
    that the entity check did with such a pattern where it is excluded.
    Where the key was left out, both pairs counted as met, and the
    exclusion applied. So the exclusion refused exactly the checks that
    left the value out. Such a policy is now refused when it is defined.
    No policy that the five analyses check did this: each is proved to
    give each key once, and the change touched none of their exclusions.
    A policy that must refuse where a value was left out asks in a grant,
    with the star, that the value is there. `EntityExamples.lean` shows
    both.
- **What stored policies take beyond the words of the rulings.** The
  maintainer ruled that a stored pattern may leave the acting user's id
  open, that building fills it, that a policy with an open value is not
  built for a user whose id is the text `*`, and that the actor of a
  stored policy which cannot be defined holds no policy. The Lean has the
  first three (`StoredValue.actingUser`, `StoredPolicy.policy`,
  `StoredPolicy.build`), and it builds no stored policy that cannot be
  defined. What the actor then holds is stated with actors, in the last
  part of the step. Eight points went further, or were left open. One of
  them is ruled since: a value that is left open in an exclusion.
  - **The flat list of clauses is the form that loading.md proposes**
    (section 1), and that proposal is not ruled. The Lean defines the form
    and proves that it loses nothing
    (`Policy.allows_ofClauses_clauses` and the theorems after it). That
    holds whether or not a store keeps policies so, and the specification
    says that the form is its own. The ids, versions and heads of
    loading.md are not in the Lean.
  - **A value can be left open in an excluded pattern**, as in a granted
    one. The ruling of 2026-12-11 speaks of a stored pattern, and its
    example is a grant. The maintainer ruled on 2026-12-14 that an
    exclusion may leave a value open as a grant may, with one hazard
    recorded. An exclusion with an open value can fail open, in one way.
    The id is compared as a value, so a number is not a text. Built for
    the number 7, "any note but the acting user's own" lets that user save
    a note that holds its owner as the text `7`. A grant with an open
    value fails closed there. So the calling code builds with the id in
    the form in which the entities hold it. Where the fact that the
    exclusion tests was left out, the pair counts as met and every user is
    refused, as for any exclusion
    (`StoredPolicy.allowsEntity_policy_iff`). The specification says both,
    and `StoredExamples.lean` shows them.
  - **The refusal for the id `*` covers every open value**, one in an
    exclusion among them. The ruling's reason is that the filled pattern
    would grant what every user owns. A filled exclusion would take more
    away, and grant nothing. So for a stored policy whose only open value
    is in an exclusion the reason does not apply, and the refusal is kept
    all the same: it is one rule for every open value, and it fails
    closed.
  - **Any key that a policy may name can be left open**, and any number of
    the keys of one pattern. The ruling says "a value", and the plan uses
    it on a plain field of the entity (statements 30 and 31). So a key of
    the message can be left open, and so can a system value. A pattern
    that names a system value of a kind is refused when the policy is
    defined (contexts 13), and the second step states that refusal, where
    kinds are stated (`Policy.defineIn`). So `$user` is not a key that a
    stored pattern may name, open or not, where the configuration names
    the kind `user`.
  - **The acting user's id is any value**: a text, a number or a boolean.
    An id that is a number fills as a number, and matches no text.
    `StoredExamples.lean` shows it.
  - **The id is an argument, and nothing ties it to the check.**
    `StoredPolicy.build` takes the id as it is given. The policy that
    applies to a user builds each stored policy with the id of that user
    (`Directory.appliesStored`). The specification does not yet say that
    this user is the one whose record a check is given. That comes with
    the second step, which states the request. So a policy that is
    built for alice can be asked with bob's facts. Each value that was left
    open then holds alice's id, whatever those facts say. Nothing says what
    is built where there is no acting user. The empty text is an id like any
    other: a policy that is built for it allows a note whose owner is the
    empty text. By statement 24 a message with no identification is the
    system's own or is refused, so the plan builds no stored policy of an
    actor for one.
  - **When the check of the keys is made is not fixed.** Whether a stored
    policy can be defined does not depend on the user
    (`StoredPolicy.definable_policy_congr`). So an implementation could
    make the check when a policy is written. The ruling has a policy that
    cannot be defined found when it is loaded, and `StoredPolicy.build`
    makes the check each time it builds. A check that is made once and
    kept is a kept answer, and would be stated as a faster method.
  - **Which error is reported is not fixed** where more than one is true.
    `StoredPolicy.build` reports the id `*` first, and then what
    `Policy.define` reports. Any error that is true is a right one
    (`BuildError.Holds`, `StoredPolicy.holds_of_build`).
- **What the prepared policy states, and what it leaves.** No ruling
  names the forms of a prepared policy. They are what plan.md section 6
  and loading.md sections 3 and 4 propose. The Lean states each with its
  theorem, as a faster method is stated before it is implemented. Seven
  points are left.
  - **The answers are proved, and the speed is not.** That a router finds
    a match without reading every pattern is patrun's part, and nothing
    here states it.
  - **The forms with one router name the clauses that grant**, and each
    clause that is named is then asked whether it excludes. How that is
    asked is not fixed. The form with a router for each clause gives one
    way.
  - **For an entity, an exclusion is prepared for a set of keys that was
    left out** (`Policy.allowsEntity_iff_find`). How many such routers an
    implementation keeps, and when it builds each, is not fixed.
  - **An exclusion of a stored policy has no prepared form of its own.**
    The exclusion of a clause is filled for the user, and is then asked as
    any exclusion is.
  - **The order in which `collect` gives its data is not used.** The
    theorems speak of what is among the data, and of nothing else.
  - **No policy is prepared that cannot be defined.** With a pattern that
    gives a key twice, or that has an empty key, a router can answer
    otherwise than the rule, and `PreparedExamples.lean` shows both. The
    plain check answers for any policy, so the forms are no substitute for
    it there. `Policy.define` refuses such a policy, and a stored policy
    that cannot be defined is not built.
  - **The conditions are enough, and are not the least.** The proofs use
    of `Policy.Definable` only that each pattern gives each key once and
    has no empty key. The forms with one router need that of the granted
    patterns alone. `Policy.allowsEntity_iff_find` asks that its list of
    keys agree with what was left out on every key of the policy, where
    the keys of the excluded patterns would do. And
    `StoredPolicy.exists_collect_grantRouter_iff` asks that the user's id
    is not the text `*` where any value is open, where the open values of
    the granted patterns would do. A reviewer proved the weaker form of
    the first three, and the proof of the fourth uses no more. The
    theorems keep the conditions that building a policy gives.
- **What actors and reach take beyond the words of the rulings.** The
  maintainer ruled that the reach follows memberships in any number of
  steps, that a role is an actor, that a group with no scope is held where
  the actor that led to it is held, that the user hands on the empty
  scope, that an actor whose record lacks a required field counts as no
  record, that a kept copy of a reach holds memberships alone, and that
  the actor of a stored policy which is not built holds no policy. The
  Lean has each (`Directory.Reaches`, `Directory.HeldIn`, `Kinds.scope`,
  `Directory.Covers`, `Policy.ownedBy`). Eight points go further.
  - **Every actor of a reach has a record**, and so has every actor on
    the chain that leads to it. A user with no record has an empty reach,
    and a membership of an actor with no record leads nowhere. contexts.md
    says that a record which counts as no record is "held nowhere", and
    the Lean reads that as "not reached, and nothing reached through it".
  - **No step of a chain leads to the user.** The rulings do not speak of
    memberships that lead back to the user, as where a group that the
    user is a member of is itself a member of the user. Had the Lean
    followed such a step, the user would hand on its own scope as well as
    the empty one, against the ruling. So the Lean does not follow a
    membership of another actor in the user, in that user's own reach.
    The user is then held in its own scope alone, and hands on the empty
    scope alone (`Directory.heldIn_user_iff`,
    `Directory.HandsOn.eq_nil_of_user`). Following the step would reach no
    further actor. It would hold some actors in further scopes, and each
    such actor is held already in the empty scope. The specification does
    not prove that. The independent review of this part proved it, for
    the relations that follow the step, in about sixty lines of Lean that
    are not kept.
  - **Four actors have no scope.** An actor of a kind that the
    configuration does not name has none, as an actor with no record has
    none. Nor has an actor of a kind for which the configuration requires
    what no record can give: a plain kind, a chosen kind that is not its
    own, or a kind that is not named. The configuration is not checked.
    Nothing refuses one that names a kind twice, or that requires such a
    kind, and `ReachExamples.lean` shows one of each. Whether the plugin
    refuses such a configuration when it starts is not asked yet.
  - **Which memberships a kept copy holds.** The ruling has the copy list
    the memberships of the actors that the user reaches, and has a change
    to a record be one write. The Lean states the first as a copy that
    covers the reach (`Directory.Covers`): it holds only memberships, and
    holds every membership of each actor that the user reaches. Such a
    copy loses nothing (`Directory.heldIn_withMemberships`). Which copies
    cover a reach depends on the records, since they say who is reached,
    so a copy can stop covering when a record changes and no membership
    is written. The ruling's second sentence asks more: that no copy is
    written again for a change to a record. A copy covers the reach under
    every state of the records exactly when it holds only memberships,
    and holds every membership of each actor that the memberships lead to
    (`Directory.covers_of_any_records_iff`). The faithful copy of
    loading.md section 3 is the least such copy (`Directory.Faithful`,
    `Directory.Faithful.covers`). So the two sentences of the ruling hold
    together where "the actors that the user reaches" is read without the
    records, as the actors that the memberships lead to. That reading is
    this page's and is not in the words of the ruling. That the copy
    holds no membership besides is loading.md's, and is proposed.
  - **The policy that applies reads no scope.** `Directory.applies` is the
    merge that plan.md section 3 defines, over every actor of the reach.
    It is not the answer to a request: which policies are in force is
    step 2, which proves that whatever is allowed in a context is allowed
    by it (`Directory.AllowsEntityIn.applies`).
  - **The user whose reach is taken is not yet tied to a check.**
    `Directory.appliesStored` builds each stored policy with the id of
    that user. That the record a check is passed is that user's own is
    for the part of step 2 that states the request. Nor does the Lean ask
    that the user is of the kind `user`: a reach is defined for any actor.
  - **The walk is one way to list a reach.** `Directory.reach` adds what
    each round finds until a round finds nothing, and is proved to list
    exactly what `Directory.HeldIn` says. An implementation may walk in
    another order. The order of the list is not part of the meaning.
  - **How a kept copy is kept is not stated.** The Lean gives a condition
    under which a copy loses nothing. The condition is enough, and it is
    not the least: a copy that does not cover a reach can give the same
    reach, and `ReachExamples.lean` has one. Who writes the copy, and how
    its version is known to be current, are loading.md's, and questions
    1, 6 and 7 of that page are open.
- **What the operation context takes beyond the words of the rulings.**
  The maintainer ruled the rule of contexts.md section 3, with its terms:
  consistent, completed, lies in, within, in force. The Lean has each
  (`Directory.Consistent`, `Directory.completed`, `Kinds.LiesIn`,
  `MessageLiesIn`, `Kinds.Within`, `Directory.InForce`,
  `Directory.AllowsOperationIn`, `Directory.AllowsMessageIn`). Nine
  points go further, or read the words one way where they allow two.
  - **Where the acting user is added.** The ruling gives a message that
    names no entity the acting user "where the context names none". The
    Lean adds the acting user where the completed context gives no user
    (`Directory.completedFor`). The two differ where the context names no
    user and the record of an actor that it names carries one, as the
    record of a project that a user owns. The completed context then gives
    that user, and the acting user is not added: had it been, the
    completed context would give the kind two ids. The acting user's own
    policy is then out of force for the message, as in a context that
    names another user. `ContextExamples.lean` has the case. It is not
    asked yet.
  - **A context that names a plain kind is not refused.** contexts.md says
    that a context names carried and chosen kinds only. The Lean asks of a
    consistent context only that each actor which it names has a record,
    and that the ids agree. So a context that names a role is completed
    with the organisation of the role's record, and a message in it lies
    in that organisation. No policy is in force for the role's own pair,
    since no scope names a plain kind. Whether such a context is refused,
    or answered as one that is not consistent, is not asked yet.
  - **A context that is not consistent, and a user whose record carries
    more.** The ruling answers such a context "as the context that names
    its user alone". The Lean completes it as the kind `user` alone, as
    contexts.md section 2 has it. The two are the same where the record of
    that user gives the user and nothing else, or the user has no record,
    and the theorems say so
    (`Directory.allowsMessageIn_of_not_consistent`,
    `Directory.allowsEntityIn_of_not_consistent`). Where the record of a
    user carries an organisation, the context that names the user alone is
    completed with that organisation, and the context that is not
    consistent is not.
  - **A context that names two users.** It is not consistent, and it is
    completed with the first of the two (`userAlone`).
  - **Statement 2 of contexts.md section 6** is proved for an entity that
    is the same in both contexts, and in a wider form: naming more never
    allows an entity that was refused, where the context that names more
    is consistent and a chosen kind is given no more
    (`Directory.AllowsEntityIn.of_more`). With scopes from records, and
    each kind named once, naming one more actor of a carried kind is such
    a change (`Directory.AllowsEntityIn.of_more_carried`). The third
    condition of contexts.md section 3 is not used: no system value is
    read from a context here, so the facts about the request are the same
    in both. The part on the pinned policy uses it, and proves the
    statement with the system values that are written for each context
    (`Directory.AllowsEntityIn.of_more_placed`). The statement says "in a
    consistent context", and the Lean reads that of the context that
    names more. Read of the smaller context alone, the statement is
    false. Naming one more actor can make a consistent context one that
    is not. "Within" then reads what was sent, and an entity can be
    within that and outside the completed context of the smaller one. The
    independent review found the case: the context of a project, with
    another organisation added, and an entity that carries that
    organisation.
  - **Statement 3** is proved as a statement about where a request lies:
    where the completed context gives every kind of a scope, an entity
    that is within the context and carries those kinds lies in the scope
    exactly when a message would (`Kinds.liesIn_iff_messageLiesIn`,
    `Directory.inForce_iff_of_names`). The rule that reads the context
    alone is not defined in the Lean.
  - **The first sentence of statement 6 is proved, under two conditions
    that the paper leaves out.** The user's own scope is the user alone,
    and where the context names no user, the records of the actors that
    it names give none (`Directory.inForceMessage_iff_userAlone`). Without
    the second, a user can tell a consistent context from one that is not
    by the user's own policy: it is out of force in the first, by the
    point above on where the acting user is added, and in force in the
    second.
  - **The last sentence of statement 6 is false of the rule as it is
    ruled, and two rulings meet there.** The sentence says that such a
    user can tell a consistent context from one that is not only by what
    an action does with the context. The independent review showed that
    the answer tells them apart. A message's own ids repeat the completed
    context (the ruling on question 5 of contexts.md), and a context that
    is not consistent is completed as its user alone (the ruling on
    question 4). So a message that holds `org_id` is refused where the
    context is not consistent, and may be allowed where it is. There is a
    plainer case, with no context that fails: in the context of a project
    alone, a message may hold the id of the organisation that the project
    lies in, and the id of no other. A user whose own policy grants some
    message, or who holds a policy that is held everywhere, then learns
    from the answers where a project lies. The ruling on question 4 chose
    not to refuse so that a sender could not learn that. The Lean states
    both rulings as they were given, and `ContextExamples.lean` has both
    cases. Comparing a message's own ids with the context as it was sent,
    and not with the completed one, would show nothing of any record. A
    client that sends `org_id` would then name the organisation in the
    context. It is not asked yet, and it is the first thing to ask.
  - **What is not stated in this part.** The context is an argument, and
    how the core finds it is not stated. The facts about the actor are
    passed as they are, and nothing ties them to the user whose reach is
    read. An entity is read as it is given: that it carries the whole of
    where it lies, and what fills a create, are for the part on writes.
    Statement 4 of contexts.md section 6 is proved in the part on the
    pinned policy, and the next point has it. Statement 7 is for the part
    on writes, and statement 5 is proved here
    (`Directory.not_inForce_of_contradicts`,
    `Directory.not_inForceMessage_of_contradicts`).
- **What the pinned policy takes beyond the words of the rulings.** The
  maintainer ruled that no stored pattern tests the context, that a policy
  is built with pins for a scope that its owner is held in, in the two
  forms of contexts.md section 5, and that a granted pattern which names
  a pinned field keeps it once, or is left out where the two differ. The
  Lean has each (`Policy.NamesNoKind`, `Policy.defineIn`,
  `Kinds.pinsEntity`, `pinsMessage`, `Policy.pinnedEntity`,
  `Policy.pinnedMessage`). It proves statement 4 of contexts.md section 6
  for every context, consistent or not, beside "within" for an entity and
  beside the condition on a message's own ids for a message. Thirteen
  points go further.
  - **Which system values say where a request is.** The ruling has the
    core write, from the completed context, a system value named for each
    kind. The Lean reads it so: for each kind that the configuration
    names, the value is the id that the completed context gives the kind,
    and there is no value where it gives none (`Kinds.Placed`). A name of
    a context that is not the name of a kind writes nothing
    (`Kinds.placeValues`). The ruling does not speak of such a name.
  - **The system values are a condition, and not a step.** They are an
    argument of a check, as before. So each theorem asks that they say
    where the request is, and `Kinds.placed_requestFacts` proves that
    what `Kinds.placeValues` writes does. That the core writes them so,
    and how the context reaches the core, is not stated.
  - **`$user` for a request on an entity is not fixed.** For a message
    the completed context gains the acting user where it gives no user,
    and `$user` is then the acting user. It gives a user where the
    context names one, or where the record of an actor that the context
    names carries one. For an entity the completed context gains no
    user. The entity form reads the system values of the chosen kinds
    alone (`Kinds.PlacedChosen`), so either value of `$user` serves it,
    and the values that are written for a message serve an entity as
    well. That is proved where the kind `user` is not a chosen kind
    (`Kinds.UserNotChosen`,
    `Directory.placedChosen_of_placed_completedFor`). Nothing refuses a
    configuration in which it is one.
  - **A granted pattern that asks a pinned key with the star.** The
    ruling speaks of a value that agrees with the pin, and of one that
    differs. A pattern that asks only that the key has a value does
    neither. The Lean keeps the key once, with the pin's value, which is
    what the two both match (`joinPattern`). `PinnedExamples.lean` shows
    it.
  - **The pinned policy of a reach is called a faster method.**
    loading.md section 3 has the pins as how the rule is stated, and not
    as how it is run. The specification has it the other way about. It
    keeps the rule of contexts.md section 3 as the reference
    (`Directory.AllowsEntityIn`, `Directory.AllowsMessageIn`), and states
    the merge of the pinned policies as a method that is proved to give
    its answers. By that theorem the two say the same. The pinned policy
    of a reach is built from the reach, so it changes when a membership
    or a record does. How long it may be kept is for step 8.
  - **A scope that gives a kind the id `*`.** A pin with that id is read
    as the star, and matches every id, where the rule compares the id as
    a value. So the theorems ask that no scope which an actor of the
    reach is held in gives a kind that id (`Directory.NoStarId`). The id
    may be one that a record carries, the acting user's own, or the own
    id of an actor of a chosen kind. By statement 32 of plan.md a policy
    with an open value is not built for a user whose id is that text.
    That does not reach a policy with no open value, which is built as
    for any user. Its pin on the user's own scope then matches every
    user, and `PinnedExamples.lean` has the case. Nothing is ruled for
    an id that is that text, in any of the three places. Until it is,
    the rule itself answers there. It is not asked yet.
  - **The pinned policy has a guard, which no ruling gives.** Whether a
    scope of the reach gives a kind the id `*`, and whether each names
    only kinds, are read from the reach and can be computed. The Lean
    states the method with its guard: the pinned policy where both hold,
    and the rule itself where they do not
    (`Directory.AllowsEntityPinned`, `Directory.AllowsMessagePinned`).
    With its guard it answers as the rule does whatever the scopes hold
    (`Directory.allowsEntityPinned_iff`,
    `Directory.allowsMessagePinned_iff`). If an id that is the text `*`
    is ruled out, that half of the guard falls away.
  - **A scope that names what is not a kind.** The message form pins
    every pair of a scope, and the system values say only what the kinds
    are given. So the theorem for a message asks that each scope which an
    actor is held in names only kinds of the configuration
    (`Directory.NamesKinds`). The scopes that records give do
    (`Directory.namesKinds_ofRecords`). A directory that is written by
    hand need not. That the pinned policy of a reach can be defined, for
    a message, is proved under the same condition
    (`Directory.definable_pinnedMessage`).
  - **The facts about the request state no ownership field.** The
    theorem for an entity asks it (`Kinds.StatesNoField`), and no ruling
    gives it. The entity check reads a field of the entity from the
    facts about the request first, so a fact under the key of an
    ownership field would be read in place of the entity's own. What the
    core writes states none, in a configuration that is well named
    (`Kinds.statesNoField_requestFacts`).
  - **What "defined" means for a pinned policy.** Statement 20 has a
    policy that names a system value of a kind refused when it is
    defined, and has the pairs that test one added only when a policy is
    built. A pinned policy names such values by construction. So it is
    never put to `Policy.defineIn`, which would refuse it. The pages say
    that it can be defined in the sense of `Policy.Definable`: it is well
    formed, and gives each key once. The refusal is of a policy as it is
    stored, or as it is written by hand.
  - **A stored policy that names a system value of a kind leaves its
    actor with no policy** (`Policy.ownedByIn`). Statement 20 of plan.md
    has such a policy refused when it is defined, and statement 33 has
    the actor of a stored policy that cannot be defined hold none. The
    Lean reads the two together, and no answer said so in one sentence.
    The rule for a request in a context takes the policy of each actor
    as an argument, and the theorems ask of it what `Policy.ownedByIn`
    gives. Four corollaries say so for the policies that it builds
    (`Directory.allowsEntityIn_ownedByIn_congr_placed`,
    `Directory.allowsMessageIn_ownedByIn_congr_placed`,
    `Directory.definable_pinnedEntity_ownedByIn`,
    `Directory.definable_pinnedMessage_ownedByIn`).
  - **A configuration that is well named is a condition.** The pins are
    under keys that a policy may name where the name of each kind is a
    name by the grammar of keys, and each ownership field is a field name
    (`Kinds.WellNamed`). Nothing checks a configuration, as the point on
    actors and reach says. With a name that is not well formed, the
    pinned policy may be one that cannot be defined, and the facts about
    the request may state an ownership field.
  - **Which error is reported is not fixed** where a policy both names a
    system value of a kind and cannot be defined. `Policy.defineIn`
    reports the kind first. Any error that is true is a right one
    (`Policy.KindError.Holds`, `Policy.holds_of_defineIn`).
- **What the part on bounds takes beyond the words of the rulings.** The
  maintainer ruled that there are bounds of all three sorts, that the
  bound of a place binds staff as it binds any user, that two lists in
  the configuration keep the bound of a credential and guard the messages
  which are not confined to their context, that a bound which cannot be
  defined refuses, and that the system's own messages meet the system's
  policy and no bound. The Lean has each (`Directory.AllowsEntityBounded`,
  `Directory.AllowsOperationBounded`, `Directory.AllowsMessageBounded`,
  `Directory.guarded`, `EntityKind.closed`, `Policy.boundByIn`,
  `Directory.AllowsOperationFrom`). Twelve points go further, and none of
  them is ruled.
  - **Where the bound of a place applies.** contexts.md section 7 has it
    apply to every request that lies in the scope of the place, and the
    Lean follows those words. It asks the bound of each place that the
    request names (`Kinds.places`, `Kinds.placesOf`), where the request
    lies in the scope of that place. Among the scopes that records give,
    no other place can bind the request
    (`Directory.mem_places_of_liesIn_ofRecords`). An entity that names a
    place lies in its scope only where it carries every kind that the
    scope gives. So three sorts of entity name a place and are free of
    its bound. One is of a kind that carries the project and not the
    organisation, where the scope of the project gives the organisation:
    neither bound applies to it. One is of a project whose record names
    a user, where the entity carries no user. And one names a project
    and an organisation other than the project's own. The independent
    review found the first two, and the examples show them. Each entity
    is untrue to where it lies, and nothing in this part keeps it out of
    the store. Statement 37 of plan.md does, in the part on writes: an
    entity is saved only where it carries every kind of where it lies.
    Until that part is stated, a bound of a place holds only for the
    entities that are true to where they lie. The other choice is that
    the bound of every place which a request names applies. Not asked
    yet.
  - **A place with no record refuses, where no bound is laid at all.**
    contexts.md section 7 has it as what follows for the check, since the
    record that would name the bound cannot be read. So an entity whose
    organisation or project has lost its record is refused to everyone
    who is identified, staff among them
    (`Directory.not_allowsEntityBounded_of_no_record`,
    `Directory.allowsEntityBounded_iff_of_no_bound`). No answer's words
    give it.
  - **The guard list is read for a request on an entity as well.** The
    ruling speaks of messages. The Lean reads the message of a request on
    an entity against the list as it reads a message that names none
    (`Directory.allowsEntityIn_guarded_of_permits`). The other reading is
    that the list is for a message that names no entity alone. Not asked
    yet.
  - **The guard list is matched against the message as it was sent.** A
    pattern of the list that names a marked key reads what the message
    holds under that key, which a sender can set. Nothing checks that the
    list names keys of a message alone, as nothing checks the rest of the
    configuration.
  - **A remove is a write.** The ruling has the kinds that a bounded
    credential may not create or change. The Lean refuses a remove of
    such a kind as well (`Directory.not_allowsOperationBounded_of_barred`).
    A kind that holds what was revoked is a way out by a remove. Not
    asked yet.
  - **The system's own request reads no context.** The ruling has it
    checked against the policy that the configuration gives the system,
    and against no bound. The Lean asks that policy alone, by the check of
    one policy: no context is read, no "within", and neither list of the
    configuration (`Directory.allowsOperationFrom_system`). What facts
    about the request the core gives for the system is not stated. Not
    asked yet.
  - **A member of staff who acts as a user must have a record.**
    loading.md section 3 has the member's record read for its bound, and
    section 7 has a bound whose owner has no record refuse. The Lean
    reads the two together (`Directory.staffBounds`). The reach that is
    walked is that of the user acted as, as case 18 of use-cases.md has
    it.
  - **A stored bound is built for the acting user**, as a stored policy
    is, and one that names a system value of a kind is the policy that
    grants nothing (`Policy.boundByIn`). Statements 20 and 33 of plan.md
    are read together here, as they are for a stored policy. Nothing ties
    `Policy.boundByIn` to the rule yet: the rule takes the bound that
    each record names as an argument.
  - **The parts of the bound of a credential are an argument**
    (`Identification.credential`). Where the scope of a part comes from,
    and what becomes of a part whose policy cannot be built, are not
    stated. Left out, such a part makes the bound allow less.
  - **An update meets the bounds at both ends.** The stored entity is
    asked with the bounds that apply to it, and the updated entity with
    those that apply to it, as the rule asks the policies in force for
    each. So a frozen project refuses a move out of it as well as a move
    into it. No ruling said so for a bound.
  - **The bound of a place applies to the record of the place.** The
    record of an organisation carries the organisation by its own id, so
    the bound of a place binds a request on its own record. By statement
    46 of plan.md, a write that names its bound is checked with the
    record placed by its other ownership fields alone, which is how staff
    lift a bound from above. That is for the part on writes, and until it
    is stated nothing here lets anyone lift a bound that refuses writes.
  - **The record of a new organisation or project cannot be created
    yet.** Such a record names its own place by its `id`, and a place
    with no record refuses. So the create is refused to everyone who is
    identified, with or without a bound, and only the system's own
    request makes it. The rule in the context allows it, and the update
    of the record of a place that has one is allowed. Statement 46 of
    plan.md has such a record created from above, placed by its other
    ownership fields alone, and then the record's own place is not
    asked. That is for the part on writes. The independent review found
    it, and an example shows it.
- **What the two lists in the configuration leave open.** By the rulings
  of 2026-12-12 one list names the kinds of entity that a bounded
  credential may not write, and another the messages for which only a
  policy that is held everywhere is in force. Each fails open for what is
  left off it. The Lean can state what a list does. It cannot state that a
  list is complete: that an application's actions cause no request which
  is free of a bound, or act outside their context, is for whoever writes
  the list. And by the ruling on the system's own messages, work that an
  action sends with no identification meets no bound of a place, as it
  meets no policy of a user.
- **Least settled**: the bound of a credential, and recovery from a writer
  that stops part way. Bounds are ruled in, all three sorts, and the bound
  of a credential is to be stated with the condition under which it holds.
  The condition is kept by a list in the configuration, as ruled on
  2026-12-12. Read both as proposals that have been attacked, and not as
  proved.

## 8. What follows

1. **The Lean, in nine steps**, in the order of [plan.md section
   8](access-resolution/plan.md#8-the-lean-in-order). Each step is a pull
   request with an independent review, or several where the step is large.
   Each adds its rows to "What is proved" in
   [spec/README.md](../spec/README.md#what-is-proved). The table below says
   which open questions each step waits on. The check of a message that
   names no entity came before the first step, and is done. So is step 1,
   in four parts: the refusal of a key given twice, stored policies with
   open values, the prepared policy, and actors and reach. Step 2 is
   begun, in three parts so far: the operation context with the policies
   in force, the system values of a context with the pinned policy, and
   bounds with the two lists of the configuration and the system's own
   messages. Its last part is next: writes.
2. **The faster methods**, each implemented only once its theorem is merged,
   with the plain check kept beside it and a switch to turn it off
   ([AGENTS.md](../AGENTS.md)).
3. **The plugin.** It is written to the specification, and tested on both
   paths against the rows the specification checks. It works without a
   change to Seneca's core. Questions 3, 5, 6 and 7 of 6.2 are put again
   before it is written.
4. **Outside this repository.** The change to the core is not put to Seneca.
   The interface for planned reads goes to the stores. Seneca's issues on
   patrun 10 and 11 stay open until Seneca takes those releases.

The open questions that each Lean step waits on, by the numbers of [section
6](#6-the-questions):

| Step | Waits on |
|---|---|
| 1. Stored policies, actors and reach | Done, as four pull requests: the refusal of a key given twice, stored policies with open values, the prepared policy, and actors and reach |
| 2. The operation context and the policies in force, with bounds | Begun: the context, the policies in force, the system values of a context, the pinned policy, the bounds, the two lists of the configuration and the system's own messages are stated. Writes are left. No numbered question for them. Points that the Lean raised are to be asked first (section 7): what a message's own ids are compared with, what becomes of an id that is the text `*` (one that a record carries, the acting user's own, or the own id of an actor of a chosen kind), and the readings that the part on bounds takes. Plan 13 and contexts 8, 11 and 13 were ruled on 2026-12-12, and so was what was still to settle of contexts 7 and 14. The readings that section 7 gives of them are all confirmed, the last on 2026-12-14: which policy the record of an organisation, a project or a user may name |
| 3. What an answer depends on | Nothing. Three of its theorems are written, for the theorems on where a request is (`SenecaAccess/Depends.lean`) |
| 4. The store and conditions | Nothing: plan 16 and 23 and DynamoDB 2 were ruled on 2026-12-14 |
| 5. The policy's condition | Nothing: plan 24 was ruled on 2026-12-14 |
| 6. Declared conditions and helper fields | DynamoDB 8. Plan 17 and 18 and DynamoDB 7 were ruled on 2026-12-14 |
| 7. Limits, order and counts | The rest of plan 12. Plan 22. DynamoDB 9 |
| 8. Kept policies, memberships, entities and answers | Loading 1, 6 and 7. DynamoDB 4 |
| 9. A worked example | Nothing |

The other open questions are for the plugin and the stores, and no Lean step
waits on them: plan 9, 14, 15 and 19, waiting 3, 5, 6 and 7, and DynamoDB 5
and 6.

## 9. How work is done here

- [AGENTS.md](../AGENTS.md) holds the rules. The plain check comes first,
  and no faster method is implemented that the specification does not state
  and prove.
- `sketch/` holds working papers. Nothing in it is adopted until the
  maintainer rules, and no page under `spec/` relies on it. What is ruled is
  recorded in section 3, and marked in the papers.
- Each change is a pull request. A Lean step is read by an independent
  reviewer, and is merged once what the review found is dealt with and the
  build passes.
- Every theorem is proved in full, and depends on nothing beyond Lean's
  three standard axioms. The build in CI checks every proof, and a warning
  fails it.
- patrun is the source of truth for definitions and names. What a router
  answers belongs to patrun, whose definition and two ports change together.
- The pages are written in plain declarative sentences, in British spelling.

## Sessions

The sessions that worked on SenecaAccess.
[spec/README.md](../spec/README.md#sessions) lists those that changed the
specification.

- [Policies: merging permissions and excluding from
  them](https://claude.ai/code/session_01U3n7wWmvBRC9G4e2w16UvW)
- [Everything from 2026-12-04 to 2026-12-10: the specification on patrun's
  definition, the coverage analyses, the rulings, the plan, the working
  papers and this handover as it first
  stood](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
- [The rulings of 2026-12-11, 2026-12-12 and 2026-12-14, and the work
  that follows
  them](https://claude.ai/code/session_01MCLq6RWnxzCE3gPhgjfDwp)
