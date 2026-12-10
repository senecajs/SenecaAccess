# Seneca today: identification, interception and ownership

This is a working paper, and nothing in it is adopted. It records what
Seneca's core and its plugins do today about who is acting, how a message
can be seen without wrapping, who owns an entity and what may be done. The
plan in [plan.md](plan.md) keeps what works and drops what contradicts it.
Citations are `repo/path:line`. The questions each part raised are gathered,
with the others, in [README.md](README.md#questions-for-the-maintainer).

The repositories were read at these commits: seneca `c877881`, seneca-entity
`085c9cd`, seneca-gateway `4d205bd`, seneca-gateway-auth `e7c650f`,
seneca-auth `c4125dd`, seneca-user `255db27`, seneca-owner `eced998`,
seneca-perm `cca9169`, seneca-allow `61e6fd8`, seneca-member `429ca68` and
seneca-group `efc733e`.

Three findings matter most for the plan.

- **An ownership field alone can grant access today.** In seneca-owner
  without its role system, an entity whose owner field matches the caller is
  allowed. The plan forbids that: the fields say who owns, and only a policy
  allows. The `own` mode of seneca-perm is nearer the plan: its operations
  come from the user's record, and a matching `owner` only restricts them.
- **The existing plugins wrap actions or add priors.** The core's inward and
  outward tasks see every message without either, but they cannot wait for a
  policy or an entity to load.
- **No plugin gives an actor a policy of its own,** or merges policies over
  memberships. Memberships are stored, and nothing enforces them.

## Part 1. Identification and interception in the core

A reading of the Seneca core (`seneca`, commit `c87788113a`),
`seneca-entity`, `seneca-gateway`, `seneca-gateway-auth`, `seneca-auth` and
`seneca-user`, for the design of SenecaAccess. Paths are given as
`repo/path:line`. Where a claim was checked by running code, the run used a
build of the same core commit.

### 1. How a message is identified today

#### From an outside request to the action

1. A web adapter calls the gateway's `handler(json, ctx)`
   (`seneca-gateway/src/gateway.ts:196`).
2. `prepare` builds a `custom` object from the `custom` option, then runs
   each `custom` hook, which may be asynchronous
   (`seneca-gateway/src/gateway.ts:358-370`).
3. `seneca-gateway-auth` adds such a hook. It reads a token from a cookie,
   sends `sys:user,auth:user`, and on success sets `custom.principal.user`
   and `custom.principal.login`
   (`seneca-gateway-auth/src/gateway-auth.ts:150-163`, `:279-283`). The
   Cognito variant puts the token claims in `principal.user`
   (`seneca-gateway-auth/src/gateway-auth.ts:249-253`).
4. The gateway makes a new delegate for the request with `custom` as fixed
   meta: `root.delegate(fixed, { custom })`
   (`seneca-gateway/src/gateway.ts:389`).
5. The JSON is internalised and then cleaned: every property ending in `$`
   is removed, `custom$` and `meta$` among them
   (`seneca-gateway/src/gateway.ts:203-204`,
   `seneca/lib/common.ts:388-402`).
6. The allow list is checked, then the `action` hooks run. With
   `user.require`, a request without `principal.user` gets a 401
   (`seneca-gateway/src/gateway.ts:217-298`,
   `seneca-gateway-auth/src/gateway-auth.ts:166-179`).
7. The message is sent with `seneca.act`
   (`seneca-gateway/src/gateway.ts:308`).

#### Where the identification lives

- It lives only in `meta.custom`, under the key `principal`. No field of the
  message carries it.
- `meta.custom` starts from `msg.custom$` or `msg.meta$.custom`
  (`seneca/lib/meta.ts:86`).
- In the inward task `inward_msg_meta`, it becomes the parent's `custom`
  object (or the caller's, or a new one), with the caller's values and then
  the delegate's `fixedmeta.custom` assigned over it
  (`seneca/lib/inward.ts:345-356`). So the fixed meta wins.
- `principal.user` and `principal.login` are whole entities, not ids.
  `auth:user` loads the login by token, then the user with the standard
  fields (`seneca-user/lib/auth_user.js:15`, `:37-43`, `:53-57`).
- A login holds `user_id`, a random UUID token, and any `login_data` the
  caller of `login:user` gives (`seneca-user/user.js:370`, `:381-395`,
  `seneca-user/lib/login_user.js:25`). Nothing holds an organisation or
  other operation context.
- `seneca-auth` (version 1.1.0) is older. It puts the user and login on
  `req.seneca.user` and `req.seneca.login`, properties of the request's
  instance, not of meta (`seneca-auth/lib/express-auth.js:94-96`). These do
  not travel with messages.

#### Can a sender forge it

- An outside client cannot. The gateway removes `custom$` (step 5), and the
  fixed meta wins in any case. A test checks this
  (`seneca-gateway/test/gateway.test.ts:52-54`).
- Code inside the process can. Any action can send a child message with
  `custom$`. Because the parent's `custom` object is reused and assigned
  into, the child's values replace the parent's for the rest of the call
  chain. A run showed a child's `custom$: { principal: 'forged' }` change
  `meta.custom.principal` in the parent action too.
- A reply can also write into the caller's `custom`: `outward_msg_meta`
  assigns `reply_meta.custom` into `meta.custom`
  (`seneca/lib/outward.ts:181-189`).

#### Sub-messages

- A child message sent from inside an action finds its parent through
  `private$.act`, set on the action's delegate (`seneca/lib/act.ts:433-440`,
  `seneca/lib/inward.ts:339-356`). It shares the same `custom` object.
- A message sent from `seneca.root`, or from an entity made on the root, has
  no parent. It loses `custom`; a run confirmed `meta.custom` is `{}` there.
  `seneca-gateway-auth` itself loads users with `seneca.root.entity`
  (`seneca-gateway-auth/src/gateway-auth.ts:44`).

#### Over a transport

- The sender puts the whole meta, `custom` included, in `msg.meta$`
  (`seneca/lib/transport.ts:48-56`).
- The receiver copies `meta.custom` into `msg.custom$` and sets `remote$`
  (`seneca/lib/transport.ts:96-116`). It does not check it. Whoever can
  reach a listener can set any principal.
- The whole user entity travels with each message.

### 2. Seeing every message without wrapping

#### How a handler is added

- `seneca.inward(fn)` and `seneca.outward(fn)` add a task to the root's
  `order.inward` or `order.outward`, which are Ordu task lists
  (`seneca/lib/api.ts:249-260`, `seneca/seneca.ts:1447-1478`).
- Ordu appends a task without `before` or `after` at the end
  (`ordu/dist/ordu.js:136-147`, ordu 2.2.0). So a plugin's inward handler
  runs after `inward_sub` and `inward_announce`: subscribers and the
  `act-in` event have already seen the message.
- `seneca.root.order.inward.add(fn, { before: 'inward_prepare_delegate' })`
  places a task by name. The `inward` method does not offer this, but the
  Ordu list is reachable.
- To see the final `meta.custom`, the handler must run after
  `inward_msg_meta`.

#### What a handler receives

- `spec.ctx`: the action's delegate, the original message, the reply, the
  options, and `actdef`, the action definition with its pattern and plugin
  (`seneca/lib/act.ts:100-106`, `:355-357`).
- `spec.data`: `msg`, `meta` and `reply` (`seneca/lib/act.ts:360`). The
  handler may change `data.msg`; the action receives it
  (`seneca/lib/act.ts:404`).

#### How it refuses

- It returns `{ op: 'stop', out: { kind: 'error', code, info } }`. The
  caller's reply gets a Seneca error with that code
  (`seneca/lib/act.ts:464-491`). A run confirmed `err.code` was
  `access-denied`.
- `kind: 'result'` instead replies with a result and skips the action
  (`seneca/lib/act.ts:492-500`).
- To a remote caller the error is redacted (`seneca/lib/act.ts:292-297`).

#### It must be synchronous

The core runs both lists with `execSync` (`seneca/lib/act.ts:362`, `:306`).
If a task returns a promise, Ordu goes on later but `execSync` returns
`undefined` (`ordu/dist/ordu.js:184-206`). The core then reads
`inwardres.err` (`seneca/lib/act.ts:364`) and throws.

An `async` function always returns a promise. A run with one empty `async`
inward handler made every message fail with `Cannot read properties of
undefined (reading 'err')`. So a handler cannot load a policy or an entity.
It can only use what is already in memory.

#### Cost per message

One more task: a call, a `TaskResult` object and a task log entry
(`ordu/dist/ordu.js:180-250`), plus the handler's own work. This was not
measured.

#### Which messages pass through

- Every message that finds an action passes, including `direct` calls
  (`seneca/lib/act.ts:166-184`, `:129`).
- Each step of a prior chain passes again, as a prior is sent as a new
  message with `prior$` (`seneca/lib/prior.ts:63-65`,
  `seneca/lib/act.ts:350-352`). `meta.prior` tells these apart.
- Plugin set-up messages pass, such as `role:seneca,plugin:init`
  (`seneca/lib/plugin.ts:793-803`), and `sys:seneca` messages.
- A message from a transport passes on the receiving side, as an ordinary
  `act` with `remote$`.
- A translated message passes twice: once for the translation action, once
  for its target (`seneca/lib/api.ts:542-552`).
- Some messages stop earlier: one with no action
  (`seneca/lib/inward.ts:126-199`), one answered from history
  (`seneca/lib/inward.ts:263-303`), one sent after close
  (`seneca/lib/inward.ts:88-104`), and one with too many parents
  (`seneca/lib/inward.ts:45-69`).

#### Compared with a prior, wrap and sub

- A prior is added for one pattern and is asynchronous. `wrap` adds a prior
  to each pattern that exists when it is called (`seneca/lib/api.ts:34-46`),
  so later actions are not covered.
- A `sub` sees messages that match its pattern, runs inside `inward_sub`,
  and refuses by throwing (`seneca/lib/inward.ts:416-457`). It is
  synchronous too, and is skipped for prior steps.

#### Is the preference feasible

Yes for messages whose check needs only what is in memory: the principal in
`meta.custom`, a cached policy, and the message itself. No for anything that
must load first: a policy not yet cached, or the stored entity for `load`,
`remove` and an update. That needs an asynchronous inward step, which the
core does not have.

### 3. Entity messages

#### Patterns

- `sys:entity,cmd:save|load|list|remove|native`, with `name`, `base` and
  `zone` for the canon. A store adds them
  (`seneca-entity/src/lib/store.ts:76-104`).
- `sys` comes from the `pattern_fix` option
  (`seneca-entity/src/entity.ts:76`).
- `role:entity,cmd:*` is translated to `sys:entity`
  (`seneca-entity/src/entity.ts:155-159`).

#### What each carries

- `save`: `ent`, the whole entity, and `q`, its directives
  (`seneca-entity/src/lib/make_entity.ts:306-350`). For an update, the
  stored record is not in the message.
- `load`, `list`, `remove`: `q`, the query, and `qent`, a template entity
  (`seneca-entity/src/lib/make_entity.ts:395-517`).
- Directives from `ent.directive$` are copied to the message
  (`seneca-entity/src/lib/make_entity.ts:34-58`).
- The message is sent from the instance the entity was made on
  (`seneca-entity/src/lib/make_entity.ts:146-151`). Made inside an action,
  it carries the caller's `custom`.

#### The query language

- Field conditions use equality. `sort$`, `skip$`, `limit$` and `fields$`
  are directives, plus `all$` and `load$` for `remove`
  (`seneca-entity/docs/reference/query-directives.md:30-45`).
- Which directives a store honours is up to the store
  (`seneca-entity/docs/reference/store-protocol.md:54-59`).
- Arrays of values and the operators `$gte`, `$in` and the like belong to
  `@seneca/mem-store`, not to the API
  (`seneca-entity/docs/reference/query-directives.md:19-25`).
- `q` may also be a string, a number or an array of ids
  (`seneca-entity/docs/reference/query-directives.md:11-17`).
- No `native$` query directive is documented in this checkout.

#### Adding conditions and filtering

- An inward handler can add equality conditions such as `org_id: 'o0'` to
  `data.msg.q` before the store sees it. It must handle the non-object forms
  and a caller's own conflicting value. With equality only, a set of owners
  can be expressed portably only by one query per owner.
- An outward handler can replace `data.res` (`seneca/lib/act.ts:275`,
  `seneca/lib/outward.ts:226-233`), so it can drop entities from a list. It
  must be synchronous, and a filter breaks `limit$` and `skip$` paging.

#### Operations that bypass checks

- `native$` and `sys:entity,cmd:native` return the store's driver
  (`seneca-entity/src/lib/make_entity.ts:361-374`). After that, no message
  is sent.
- `remove` with `all$` removes every match without listing them.
- `load$` and `remove$` with an empty query send no message
  (`seneca-entity/src/lib/make_entity.ts:409-414`, `:509-514`). This is
  harmless.

### 4. Gaps for the planned design

- The core has no asynchronous inward step. One is needed, or the policy and
  the needed entities must be loaded before the message is sent.
- `meta.custom` is shared and writable by any action, and trusted from any
  transport. The core needs an identification that a child message cannot
  change and that a listener can verify.
- A message sent from the root, or from an entity made there, loses its
  identification. Today it would look anonymous.
- The principal carries whole user and login entities. Only `{ kind, id }`
  pairs need travel. `seneca-gateway-auth` would set an operation context,
  for example `custom.principal.context: { user: 'u0', org: 'o0' }`, beside
  `principal.user`.
- Nothing chooses or checks the operation context. `seneca-user` stores no
  organisation. A login's `login_data` could hold the chosen context; the
  gateway would still need to check membership.
- A plugin's inward handler is placed last. It needs a public way to run
  after `inward_msg_meta` and before `inward_sub`.
- Entity queries are equality only, so pushing a set of owners into a query
  depends on the store.

### 5. Questions this reading raised

1. May SenecaAccess change the core, for example to add an asynchronous
   inward step, or must it work with the core as it is?
2. Should the identification be signed or otherwise protected across a
   transport, or are listeners trusted?
3. Should messages from the root and from plugin set-up be treated as the
   system actor, or refused?
4. Who chooses the operation context: the client per request, the login, or
   a separate message?
5. Is `native$` to be refused, allowed only to some actors, or left outside
   access control?
6. May SenecaAccess depend on store features beyond equality, such as `$in`?

## Part 2. Ownership, membership and permissions in the plugins

This is a reading of five public Seneca plugins and one private organisation
service. It records what each does today about who is acting, who owns an
entity and what may be done, so that SenecaAccess can keep what works and
drop what contradicts its rule. Citations are `repo/path:line`. The private
service is described in general terms only.

### The plugins

#### seneca-owner

**Purpose.** It limits entity operations to the entities whose ownership
fields match the caller (`seneca-owner/docs/explanation.md:16-19`).

**Who is acting.** An owner record on `meta.custom`, under `sysowner` by
default, with dot paths allowed (`seneca-owner/src/Owner.ts:48`,
`seneca-owner/src/Owner.ts:174`). A gateway puts it there with
`delegate(null, {custom: ...})` (`seneca-owner/docs/explanation.md:49-54`).
An optional `role` on the record selects a role
(`seneca-owner/src/Owner.ts:192`).

**Ownership fields.** The `fields` option lists axes, most specific first:
the first is the user axis, the second the tenant axis
(`seneca-owner/src/Owner.ts:115-122`). A field may be written
`owner:entity`, mapping a property of the owner record to an entity field
(`seneca-owner/src/Owner.ts:598-603`), for example `id:owner_id`
(`seneca-owner/test/gateway.test.js:19`). Names are free.

**Queries.** For `list`, `remove` and `load` by query, the owner's values
are written into the query (`seneca-owner/src/refine_query.ts:28-77`). An
array value becomes an `$in`-style query, and a query value outside the
array fails (`seneca-owner/src/refine_query.ts:41-68`). `load` by id is not
refined; the loaded entity is checked field by field
(`seneca-owner/src/Owner.ts:314-373`). `save` fills empty fields from the
owner record (`inject`), rejects a created entity whose field differs from
the owner's (`write`), and on update reloads the stored entity and rejects a
changed field unless `alter` is set (`seneca-owner/src/Owner.ts:385-487`).

**Permission.** With `rolesys`, roles compile to one patrun per role, from
entity pattern to operations and spec
(`seneca-owner/src/build_roles.ts:228-259`). A role's `scope` relaxes the
axes narrower than it (`seneca-owner/src/build_roles.ts:136-174`). Without
roles, a matching ownership field is the whole permission.

**Mechanism.** It both wraps and adds each `annotate` pattern
(`seneca-owner/src/Owner.ts:506-509`).

**Lists.** The store filters by the refined query; there is no second pass,
except an optional case modifier (`seneca-owner/src/Owner.ts:258-271`).

**Limits.** A missing owner record is unrestricted, so it fails open
(`seneca-owner/docs/explanation.md:62-68`). `remove` lists the matches but
then sends the original message, not their ids, as a comment admits
(`seneca-owner/src/Owner.ts:292`). The loaded-entity check passes a field
the entity lacks (`seneca-owner/src/Owner.ts:552-559`), while the refined
list query excludes it, so `load` by id and `list` disagree. `inject` takes
the first value of an array (`seneca-owner/src/Owner.ts:399-401`).

#### seneca-perm

**Purpose.** An early (2013-2014) permission plugin with several modes:
`allow`, `act`, `entity`, `own`, and ACLs (`seneca-perm/perm.js:1`,
`seneca-perm/perm.js:123-192`).

**Who is acting.** Message arguments, not meta: `perm$` and `user$`, set on
a per-request delegate by a web middleware (`seneca-perm/perm.js:327-352`).
The ACL context is `{user: args.user$}`
(`seneca-perm/lib/ACLMicroservicesBuilder.js:448-452`).

**Ownership fields.** One fixed field, `owner`, holding the user id
(`seneca-perm/perm.js:162`, `seneca-perm/README.md:202-203`). ACL rules can
also test any attribute against the user, such as `owner: '{user.id}'`
(`seneca-perm/README.md:448-472`).

**Queries.** In `own` mode, `list` and `load` by query set `q.owner`;
`load`, `save` and `remove` by id load the stored entity and compare `owner`
(`seneca-perm/perm.js:155-190`). ACL `list` loads everything, then
authorises each entity
(`seneca-perm/lib/ACLMicroservicesBuilder.js:177-209`). ACL `remove` refuses
a query without an id
(`seneca-perm/lib/ACLMicroservicesBuilder.js:139-141`).

**Permission.** Operation letters `crudq` found by a router on the entity
canon (`seneca-perm/perm.js:78-103`), or ACLs with roles, attribute
conditions and `required`, `requisite` and `sufficient` controls, from the
`access-controls` package (`seneca-perm/README.md:362-372`).

**Mechanism.** `seneca.add` over existing patterns, calling `prior`
(`seneca-perm/perm.js:205-241`,
`seneca-perm/lib/ACLMicroservicesBuilder.js:81-104`). No `perm$` means no
check (`seneca-perm/perm.js:195-200`).

**Limits.** The `roles` branch calls `acls`, which is not defined
(`seneca-perm/perm.js:140`). An admin user skips every check
(`seneca-perm/perm.js:330-333`). The ownership check loads through the
global instance, bypassing itself (`seneca-perm/perm.js:166`).

#### seneca-allow

**Purpose.** A static allow list: the `check` patterns say which calls may
pass (`seneca-allow/README.md:30-41`).

**Who is acting.** A check key is a path into the message, or into
`meta.custom` when it starts with `custom$.`
(`seneca-allow/src/allow.ts:91-94`).

**Ownership fields.** None.

**Queries.** It does not change queries, load entities or filter results;
only the message's own fields are read (`seneca-allow/src/allow.ts:71-115`).

**Permission.** One patrun with glob values holds every check
(`seneca-allow/src/allow.ts:38-51`). An object or array value is allowed
only under `*` (`seneca-allow/src/allow.ts:104-110`). Denial fails with
`not_allowed` (`seneca-allow/src/allow.ts:80`).

**Mechanism.** `seneca.wrap` on the `wrap` patterns
(`seneca-allow/src/allow.ts:66-69`).

**Lists.** Nothing.

**Limits.** Checks are fixed at load, the same for every actor; there is no
per-actor policy.

#### seneca-member

**Purpose.** Generic parent-child membership between entities
(`seneca-member/README.md:3`).

**Who is acting.** It does not look.

**Ownership fields.** It stores `sys/member` rows with `p` (parent), `c`
(child), `k` (kind), `d` (code) and `t` (tags)
(`seneca-member/member.js:82-89`). A kind maps to parent and child entity
canons (`seneca-member/member.js:287-288`).

**Queries, permission, lists.** None of its own. `list:children` and
`list:parents` return ids, rows or loaded entities
(`seneca-member/member.js:218-276`).

**Limits.** `remove:member` pushes the whole list once per row
(`seneca-member/member.js:175`). Loading items assumes one kind per list
(`seneca-member/member.js:286-288`). The README example uses `cmd:'add'`
(`seneca-member/README.md:32`), which is not a pattern it defines
(`seneca-member/member.js:32`).

#### seneca-group

**Purpose.** Groups owned by an owner, with users in groups, built on
seneca-member (`seneca-group/group.js:4-9`).

**Who is acting.** It does not look; `owner_id` and `user_id` are message
arguments (`seneca-group/group.js:55-65`).

**Ownership fields.** Ownership is a membership of kind `grpown` from a
`sys/user` (an organisation is a kind of user) to a `sys/group`; users are
in groups by kind `usrgrp` (`seneca-group/group.js:16-25`). `owner_id` is
written on the group only for a unique group
(`seneca-group/group.js:88-93`).

**Queries, permission, lists.** None. `list:user-group` with `owner_id`
keeps the user's groups that the owner owns
(`seneca-group/group.js:372-411`).

**Limits.** `add_group` does not await a load, so the group's code and tags
are lost (`seneca-group/group.js:204-217`). A second
`list_user_group.validate` overwrites the first
(`seneca-group/group.js:418`). `is:user-group-owner` tests membership
without a kind (`seneca-group/group.js:451-456`).

#### An organisation service

A private application service was also read. It is described in general
terms only, and nothing is cited from it.

- It builds a principal for each request: the user, one current
  organisation, the user's groups in that organisation, and every
  organisation the user belongs to.
- The current organisation is the one the request names, or else the user's
  preferred one, or else the first the user joined. A user who is not a
  member of the organisation that the request names gets no principal.
- Memberships are generic relations: a user in a group, a user in an
  organisation, a group in an organisation.
- Entity enforcement is handed to a library that builds on seneca-owner.

This is the plan's operation context in practice: one organisation at a
time, chosen for each request.

### Terms mapped

| Term | seneca-owner | seneca-perm | seneca-allow | seneca-member / seneca-group | Organisation service |
|---|---|---|---|---|---|
| actor | owner record | `user$` | none | parent or child of a relation | user, organisation, group |
| kind | axis position in `fields` | user only | none | relation kind (`k`) | user, organisation, group |
| id | owner record value | `user.id` | none | `p`, `c` | ids of each |
| membership | none; case modifiers by hand | none | none | `sys/member` rows | seneca-member |
| actor context | owner record's `role` | `perm$` from user's `perm` | none | none | groups in principal |
| operation context | owner record, one value or an array per axis | one user | `meta.custom` paths | none | current organisation |
| ownership field | configured axes, such as `owner_id`, `org_id` | `owner` | none | `owner_id` on unique groups | organisation and user ids |
| policy owner | role (global config) | user's `perm` | plugin options | none | none found |

### What carries over

**Candidates to keep.** The plan says where it departs from each.

- Identity set once by a gateway and carried through the call tree
  (`seneca-owner/docs/explanation.md:49-60`). The plan keeps this, and moves
  it out of `meta.custom`, where any action can replace it.
- Writing the context ids into the store query, with arrays as `$in`
  (`seneca-owner/src/refine_query.ts:39-72`). This is the superset selection
  the request wants.
- Not refining `load` by id, to keep id caching
  (`seneca-owner/docs/explanation.md:149-156`).
- Reloading the stored entity on update, and checking old and new values
  (`seneca-owner/src/Owner.ts:448-487`,
  `seneca-perm/lib/ACLMicroservicesBuilder.js:229-238`).
- Quiet read denial, loud write denial
  (`seneca-owner/docs/explanation.md:124-139`).
- Compiling roles once to patrun
  (`seneca-owner/docs/explanation.md:96-102`).
- Membership as generic relations with a configured kind
  (`seneca-member/member.js:287-288`).

**Contradicts the request.**

- In seneca-owner without roles, a matching ownership field is the
  permission (`seneca-owner/src/Owner.ts:338-363`). The `own` mode of
  seneca-perm does not go so far: its operations come from the user's `perm`
  record, and `owner` equal to the user restricts them
  (`seneca-perm/perm.js:148-153`, `seneca-perm/README.md:340-341`).
- Fail-open on a missing identity (`seneca-owner/docs/explanation.md:62-66`)
  and on a missing `perm$` (`seneca-perm/perm.js:195-200`).
- An admin flag that skips all checks (`seneca-perm/perm.js:330-333`).
- Wrapping and priors as the mechanism (`seneca-owner/src/Owner.ts:506-509`,
  `seneca-allow/src/allow.ts:68`), which the request rules out.
- Treating an entity without the field as matching
  (`seneca-owner/src/Owner.ts:556`).

**Missing.**

- A policy per actor, the union over memberships, and exclusions.
- Checking every listed entity against the policy after the narrowed query.
- Context kinds that are not ownership axes, such as `project_id`.

### Edge cases and how they were settled

**Entity without an owner field.** seneca-owner: `load` by id passes
(`seneca-owner/src/Owner.ts:556`); a refined list does not return it.
seneca-perm `own`: denied, since `undefined !== owner`
(`seneca-perm/perm.js:171`).

**Context without a kind the entity has.** seneca-owner drops that field
from the query, so the axis is unrestricted for lists
(`seneca-owner/src/refine_query.ts:71-76`), but `load` by id fails unless
the entity also lacks it (`seneca-owner/src/Owner.ts:349`).

**Creating.** seneca-owner fills empty fields, then rejects a supplied value
that is not the owner's (`seneca-owner/src/Owner.ts:394-436`). seneca-perm
`own` overwrites `owner` (`seneca-perm/perm.js:161-163`). seneca-perm ACLs
check the new attributes against conditions
(`seneca-perm/lib/ACLMicroservicesBuilder.js:266`).

**Changing an owner field on update.** seneca-owner rejects it unless
`alter` (`seneca-owner/src/Owner.ts:467-486`). seneca-perm `own` forces it
back to the user (`seneca-perm/perm.js:162`). seneca-group forbids changing
`owner_id` (`seneca-group/group.js:127-130`).

**Administrator on another user's entities.** seneca-owner's default `admin`
role is scoped to the tenant axis, relaxing the user axis only
(`seneca-owner/src/build_roles.ts:121-126`). seneca-perm skips all checks
for `user.admin` (`seneca-perm/perm.js:330-333`).

**Lists across organisations.** seneca-owner accepts an array of
organisation ids as an `$in` query
(`seneca-owner/src/refine_query.ts:41-43`), but saves into the first
(`seneca-owner/src/Owner.ts:399-401`). The organisation service fixes one
current organisation per request and keeps the full list of the user's
organisations beside it.

### Questions this reading raised

1. Should a missing identity deny every guarded message, or keep
   seneca-owner's pass for internal callers that have none?
2. When the context lacks a kind the entity has, should the query stay
   unnarrowed on that kind, or should the entity be excluded?
3. On create, should SenecaAccess fill ownership fields from the operation
   context, or only check what the caller supplied?
4. Is an administrator an actor with a wide policy, or is there any bypass
   at all?
5. Should a user's view across all organisations be one operation context
   with many ids per kind, or one query per organisation?
6. Should SenecaAccess replace seneca-owner and seneca-perm, or sit beside
   them during migration?
