# Operation contexts that add policies

This is a working paper. Nothing in it is adopted until the maintainer rules
on it. It adds detail to [plan.md](plan.md) section 3, on a point where the
maintainer set the direction: an operation context adds policies. plan.md
had proposed that every policy a user holds is in force in every context.
This page says what "adds" has to mean, and proposes a rule.
[use-cases.md](use-cases.md) works 22 cases through the rules. It writes no
Lean.

## 1. The proposal in short

**A policy holds only inside the scope of the actor that owns it.**

- An organisation's role has that organisation as its scope. A project's
  role has the project, and the organisation the project lies in.
- For a request on an entity, the entity says where it is, by its ownership
  fields. A policy is in force for it when the entity lies in the policy's
  scope.
- For a message that names no entity, the context says where the work is. A
  policy is in force when the context gives its scope. Where the context
  names no user, the acting user is the user of the context.
- The context still narrows: an entity outside the context is refused, as
  plan.md has it.

So naming an organisation in the context brings in the policies scoped to
that organisation. No policy scoped to another organisation can be in force
for anything within it. What follows:

- the stored policy of a scoped actor holds no id of an organisation or a
  project, and one stored policy serves the same role everywhere;
- the policy of an actor with a scope cannot reach outside that scope, so an
  id forgotten in one of its patterns is no leak between tenants;
- for a request in a context, a policy whose scope contradicts the context
  is not loaded;
- each clause that a scoped actor adds to a list's condition begins with the
  ids of its scope, which is what a store that looks up by key needs. A
  clause from an actor that is held everywhere begins with none. See
  [dynamodb.md](dynamodb.md).

The maintainer's statement stays true of the policies as they are built: the
union of the policies of the actor context is the policy that applies. Each
policy is pinned to the scope of its owner when it is built, where plan.md
left that to whoever wrote the patterns. Ownership fields still never grant.
They say where a policy holds, and the policy alone allows.

Sections 2 and 3 are the proposal. Section 5 says what it needs of the rest
of the plan, and section 8 what it costs.

## 2. Terms

What plan.md section 3 defines stays: an actor, membership, the reach of a
user, the operation context, ownership fields, and "within". These are new.

**Three sorts of kind.** The configuration gives each kind of actor one
sort.

- **Carried.** Entities carry an ownership field for it: `org`, `project`,
  `user`. An entity of the kind itself carries that kind by its own id. The
  record of project `p0` carries `project` as `p0`.
- **Chosen.** No entity carries it, and a context may name it. A role that
  has to be switched on before it holds has a chosen kind.
- **Plain.** Neither: `role`, `group`.

A context names carried and chosen kinds only.

**The scope of an actor** gives some kinds an id. It is the actor's own kind
and id, where that kind is carried or chosen, and the ownership fields of
the actor's own record. Every ownership field on the record counts. So the
record of a role holds no `user_id` for the user who created it.

| Actor | Its record holds | Its scope |
|---|---|---|
| the organisation `o0` | | org `o0` |
| the project `p0` | `org_id: 'o0'` | org `o0`, project `p0` |
| a role for the members of `o0` | `org_id: 'o0'` | org `o0` |
| a role for the developers of `p0` | `org_id: 'o0'`, `project_id: 'p0'` | org `o0`, project `p0` |
| the user `u0` | | user `u0` |
| a group of site administrators | | empty |

Membership and scope are different things. Membership says whose policies a
user holds. Scope says where each one holds. A project lies in an
organisation by its `org_id`, and not by being a member of it.

**Held in.** The reach of a user lists each actor with the scope it is held
in.

- The user is held in its own scope.
- An actor with a scope of its own is held in that scope, however it was
  reached.
- An actor with the empty scope is held where the actor that led to it is
  held. A group reached through a role of `o1` is held in org `o1`.
- The user hands on the empty scope, and not its own. So a group that the
  user is a member of directly is held everywhere.
- An actor reached by two paths can be held in two scopes.

**Consistent, and completed.** The context is taken together with the
records of the actors it names. They are **consistent** when every actor
that the context names has a record, and together they give each kind one id
at most. What they give together is the **completed context**. A context
that names the project `p0` alone is completed with the organisation `o0`,
from the record of `p0`. A context that names `p0` and the organisation `o1`
is not consistent. For a message that names no entity, where the context
names no user, the completed context also gives the kind `user` the acting
user's id. "Within" and "lies in" read the completed context.

**Lies in.**

- An entity lies in a scope when it carries every carried kind of the scope,
  with the scope's id, and the completed context gives every chosen kind of
  the scope, with the scope's id.
- A message that names no entity lies in a scope when the completed context
  gives every kind of the scope, with the scope's id.
- Everything lies in the empty scope.

## 3. The rule

Proposed.

1. The policy of an actor the user reaches is **in force** for a request
   when the request lies in a scope the actor is held in.
2. A request on an entity is **allowed** when the entity is within the
   context and a policy in force allows it.
3. A message that names no entity is allowed when a policy in force allows
   it.
4. An update is checked twice: the stored entity with the policies in force
   for it, and the updated entity with the policies in force for it. Both
   are within the context.
5. A list is checked one entity at a time, each with the policies in force
   for that entity.
6. In a context that is not consistent, nothing is completed, and no policy
   is in force whose scope names a kind that the context names.

An entity that does not carry a kind of a scope does not lie in it. A
project's role says nothing about the settings of the organisation, which
carry no `project_id`, and an organisation's role says nothing about a
catalogue that no organisation owns. Those need a policy with a wider scope.

Point 4 means that moving an issue from one project to another needs the
update to be granted at both ends.

Point 6 treats a context that does not hold together as one the user has no
part in. The user's own policy and the policies held everywhere stay in
force, and "within" reads the context as it was sent. Section 5 says why
such a context is not refused outright.

### What the rule relies on

Three conditions keep the rule sound. Each is proposed.

- **An entity carries the whole of where it lies.** An entity that carries
  `project_id: 'p0'` also carries `org_id: 'o0'`, because `p0` lies in `o0`.
  Otherwise it lies in the scope of no role of `p0`, since such a scope
  names both. On a save the plugin completes the ownership fields of the
  entity from the records of the actors they name, as it completes a
  context. It refuses the save where they disagree, where an actor they name
  has no record, or where the kind of entity has no field for a kind they
  give. The record of an actor is an entity too, and the same holds for it.
- **A message's own ids repeat the context (option M).** "Within" covers
  entities. A message that names no entity and holds `org_id: 'o1'` as a
  plain key escapes it, and an action that reads that key works in `o1`
  under a policy of `o0`. So a key of such a message that the configuration
  names as an ownership field has to equal the id that the completed context
  gives its kind. A key for a kind that the completed context does not give
  is refused. An action that reads only the context needs no such key.
- **A stored pattern does not test where the request is.** It names no
  system value of a kind, such as `$org`, and no field that building pins
  for its owner. Otherwise an exclusion on `$project` would refuse more in a
  context that names no project than in one that does, and naming a kind
  would grant.

## 4. The rules it was tested against

- **R0, every policy everywhere.** plan.md as merged. Each policy says where
  it holds by a pattern that names an id, and a context is valid only where
  the user reaches every actor it names.
- **R1, the context alone adds.** A policy is in force when the context
  names every kind of its scope. The entity plays no part.
- **R3, the context only filters.** A policy is in force unless its scope
  contradicts the context, and is then asked about every entity within the
  context.

What the 22 cases of use-cases.md show:

- **R1 fails every view across projects or organisations.** In the context
  of an organisation alone, a project's role is not in force. So "all my
  issues over all projects" misses the issues that only a project's role
  grants, and a dashboard over every organisation is empty. The answer for
  one issue depends on which page it was opened from. The application would
  have to send one request for each project and merge the pages itself.
- **R0 is right only with a copy of every policy for every actor,** each
  with its ids written in. One missing id is a leak between tenants. Its
  check of the context needs memberships that nobody wants, such as an
  organisation that is a member of each of its 5,000 projects.
- **R3 leaks.** In the context of an organisation, a role in one project
  would be asked about the issues of every project.
- **The proposed rule gives the expected answer** in the cases that the
  others fail. For an actor with a scope of its own, it agrees with R1
  wherever the context names every kind of that scope and the entity carries
  those kinds.

## 5. What follows for the rest of the plan

Each point is proposed with the rule.

- **Building.** When a stored policy is built for an actor in a user's
  reach, each granted pattern gains the ids of the scope that the actor is
  held in. The result is the **pinned policy**. It has two forms, because a
  request is placed in two ways. For a request on an entity, the pins are
  pairs on the fields by which the entity carries each kind: the ownership
  field, or the id for a record of the kind itself. For a message that names
  no entity they are pairs on system values named for each kind, such as
  `$org`, which the core writes from the completed context. A chosen kind is
  pinned on its system value in both forms. Question 2 of
  [README.md](README.md) proposed those system values, and this is what they
  are for. An exclusion gains no pin. The rest of the specification then
  applies as it stands: the policy that applies is the merge
  (`Policy.merge`), and the rule above is what that merge answers.
- **Loading.** An actor whose scope contradicts the completed context can be
  in force for nothing in that context. So its policy is not loaded.
  [loading.md](loading.md) has the steps.
- **Lists.** The condition for a list is the "or", over the policies in
  force, of the scope's ids and the condition of each policy, as plan.md
  section 6 works it out. A user with roles in 500 projects has 500 such
  parts in the context of the organisation alone. dynamodb.md section 5 says
  when those share one read, and when the request is refused.
- **The context is checked for consistency, and not against membership.** A
  context that the user has no part in brings in no scoped policy, so it
  needs no check for the policy's sake. An action still reads the context to
  choose what to act on, so the project it names has to lie in the
  organisation it names. A context that fails this is not refused. It is
  answered as point 6 of the rule says, as a context that the user has no
  part in would be. A refusal would differ from the empty list that such a
  context gives, and a sender could try a project's id with each
  organisation in turn to learn where the project lies. One thing can still
  be learnt. A member of `o0` whose role grants a message for every project
  can tell that an id is a project of `o0`: the message is allowed in that
  context, and refused where the id names nothing.
- **Writing a membership, or an actor's record, is checked where the actor
  lies.** A membership is an entity. It carries the ownership fields of the
  actor that gains the member. Then only a user with a policy in force in
  the organisation `o0` can add a member to a role of `o0`. A group with no
  scope carries nothing, so only a policy that is held everywhere lets a
  user add to it, or create it.
- **The kind `user` is a dimension of its own.** A user lies in no
  organisation. So a user's own policy is in force for every entity that
  carries that user's id, in any organisation. Take a draft that carries
  both `org_id` and `user_id`, and a user's own policy that grants drafts.
  The user can create a draft with the `org_id` of an organisation the user
  has no part in, and can still read a draft after leaving its organisation.
  Case 14 of use-cases.md shows both. So an entity that an organisation owns
  does not carry the kind `user`. It holds the user's id in a plain field,
  and a role of the organisation grants "the acting user's own" by an open
  value (loading.md section 4). A user's own policy then grants only what a
  user alone owns, such as a profile and tokens. When the service starts,
  the plugin reports a kind of entity that carries `user` beside another
  carried kind, unless a setting allows it.
- **A move is a rewrite.** Scopes are copied into the records of actors, and
  ownership fields into entities. Moving a project to another organisation
  rewrites its issues and the records of its roles. A store that looks up by
  key needs the copies.

## 6. To be proved

All from what the specification has, once scopes are defined. They are
stated for the rule without bounds.

1. Every request that is allowed is allowed by the policy of an actor the
   user reaches. So ownership never grants, and a context cannot bring in a
   policy the user does not hold. Ownership chooses which of the policies
   held are asked.
2. For an entity whose ownership fields are given, naming one more carried
   kind in a consistent context never allows a request that was refused
   without it. A create that the plugin fills from the context is outside
   this: it is checked as filled, and what is filled depends on the context.
   The statement needs the third condition of section 3.
3. For an actor with a scope of its own, the rule agrees with R1 for an
   entity that carries every kind of that scope, where the context names
   every kind of it. An actor with the empty scope is in force everywhere
   under R1, and only where it is held under the rule.
4. In a consistent context, the rule is what the specification's check
   answers for the merge of the pinned policies, in the form that fits the
   request. That is R0 without its check of the context against reach. It is
   the statement that ties this page to the specification as it stands. The
   pins depend on the scope that an actor is held in, so they belong to a
   user's reach, and not to the actor alone.
5. An actor whose scope contradicts the completed context is in force for no
   request in it.
6. Take a user who reaches no actor scoped to a kind that a context names,
   or to a kind that its records add. That user gets the same policies in
   force whether or not the context is consistent. So the answers tell such
   a user nothing about the actors that the context names.

## 7. Bounds, an option

Under any of the rules, an exclusion sits inside one policy and cannot take
away what another policy grants. So a suspended organisation, a plan without
a feature, and a freeze before a release cannot be written. Question 21 of
README.md asked what to do.

Proposed: a **bound**, a second policy that a request must also be allowed
by. A bound grants nothing. There are two sorts.

- **The bound of a place.** An actor of a carried kind may own one. It
  applies to every request that lies in that actor's scope, whoever acts. So
  the bounds that apply to an issue are those of its organisation and its
  project. For a message that names no entity they are those of the actors
  that the completed context gives. A user's bound therefore applies to that
  user's own messages, and to anyone's work on an entity that carries the
  user's id.
- **The bound of a credential.** An API token, or a session in which support
  staff act as a user, may carry one. It is built as a user's policy is:
  from parts, each a stored policy with a scope, pinned and merged. Every
  request made with the credential must be allowed by it. A token that may
  only read one organisation has one part, scoped to that organisation. It
  then reads nothing outside it, and so no catalogue that no organisation
  owns. A token that is to read the catalogue has a second part with no
  scope.

A bound is a policy, so it can say "everything but saves", or "only
billing". A request is allowed when it is within the context, a policy in
force allows it, and every bound that applies allows it. The specification
has the operation for that (`Policy.both`). A bound for the whole
installation, for an hour in which nothing may be written, would be
configuration of the plugin.

Two things follow for the check.

- The bounds of a place are found from the entity, so a list over many
  projects reads the bound of each project it meets. Bounds are kept as
  policies are.
- A bound that cannot be found has to refuse. So where the record of an
  entity's organisation or project cannot be found, the request is refused.
  Without bounds, no such read is made.

AWS service control policies work as the bound of a place does: they grant
nothing, and an account has only what every level above it permits. AWS
session policies work as the bound of a credential does. An AWS permissions
boundary is set on a user or a role and binds every session of it. Here that
is the bound of a credential which every credential of one user carries.

## 8. What the rule costs

- The policies in force differ from one entity to the next. A list is
  checked with a policy for each entity, where the specification has one
  policy for the list.
- A list's condition has a part for each scoped actor in reach that the
  context does not rule out.
- Scopes and ownership fields are copies. So a move is a rewrite, and a save
  reads the records of the actors that the entity names.
- In an empty context, a message that names no entity gets no policy that is
  scoped to an organisation, and no bound of one.
- An entity that carries two kinds, of which neither lies in the other, is
  open to the policies of both. The kind `user` beside `org` is the case
  that matters, and section 5 proposes to keep them apart.
- An actor that is held everywhere is kept in by no scope. An id forgotten
  in one of its patterns is a leak, as it was for every policy in the first
  draft.
- With bounds, a list reads the bound of each organisation and project that
  its entities name.

## 9. Questions this raises

These bear on questions 1, 2, 3, 4, 5, 6, 10, 13 and 21 of
[README.md](README.md), which now say what this page proposes. All stay
open.

1. **Which rule?** Proposed: the rule of section 3. Otherwise R1, with the
   application sending a request for each project and organisation, or R0
   with a copy of each policy for each actor.
2. **Is the user's own policy scoped to the user?** Proposed: yes, as every
   actor's is. It then holds for what the user alone owns, and an entity
   that an organisation owns does not carry the kind `user`. What a user may
   do everywhere comes from a group with no scope.
3. **Is a group with no scope held where the actor that led to it is held?**
   Proposed: yes. Otherwise an administrator of one organisation, by adding
   a role to such a group, grants its policy in every organisation.
4. **Is the context checked for consistency alone, and what becomes of one
   that fails?** Proposed: yes. A context that fails brings in no policy
   scoped to a kind it names. It is answered as a context that the user has
   no part in, and is not refused.
5. **Does a key of a message that is named as an ownership field have to
   repeat the completed context?** Proposed: yes, and a key for a kind that
   the context does not give is refused.
6. **Are there chosen kinds?** Proposed: yes. A chosen role adds to the
   others in force, and does not replace them.
7. **Are there bounds?** Proposed: yes, as policies that must also allow:
   the bound of a place, owned by an actor of a carried kind, and the bound
   of a credential. To settle: whether support staff and the system's own
   messages are bound by them.
8. **Who fills an ownership field on a create?** Proposed: the plugin fills
   an empty one from the completed context. `user_id` is filled from the
   acting user only where the kind of entity is configured to say so.
9. **Does a context that names a project also name its organisation?**
   Proposed: yes. The context is completed from the records of the actors it
   names.
10. **Is the acting user the user of the context, where the context names
    none?** Proposed: yes, for a message that names no entity. Otherwise a
    user's own policy grants no message unless every context names the user,
    which narrows every list to the user's own entities. A context that
    names another user puts the acting user's own policy out of force for
    such a message.
11. **Who may write a membership?** Proposed: a membership carries the
    ownership fields of the actor joined, so the write is checked there.
12. **Does an entity carry every kind of where it lies?** Proposed: yes. The
    plugin completes the ownership fields on a save, and refuses a save
    where they disagree.
13. **May a stored pattern name a system value of a kind?** Proposed: no,
    and no field that building pins for its owner.
