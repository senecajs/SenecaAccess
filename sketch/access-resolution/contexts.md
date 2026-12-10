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
- For a message that names no entity, the context and the acting user say
  where the work is. A policy is in force when they name its scope.
- The context still narrows: an entity outside the context is refused, as
  plan.md has it.

So naming an organisation in the context brings in the policies scoped to
that organisation, and no others can be in force for anything within it.
What follows:

- a stored policy holds no id of an organisation or a project, and one
  stored policy serves the same role everywhere;
- a policy cannot reach outside its scope, so a forgotten id in a pattern is
  no longer a leak between tenants;
- for a request in a context, only the policies whose scope agrees with the
  context have to be loaded;
- every clause of a list's condition begins with the ids of a scope, which
  is what a store that looks up by key needs. See
  [dynamodb.md](dynamodb.md).

The maintainer's statement stays true as written: the union of the policies
of the actor context is the policy that applies. Each policy is pinned to
the scope of its owner when it is built, where plan.md left that to whoever
wrote the patterns. Ownership fields still never grant. They say where a
policy holds, and the policy alone allows.

## 2. Terms

What plan.md section 3 defines stays: an actor, membership, the reach of a
user, the operation context, ownership fields, and "within". These are new.

**Three sorts of kind.** The configuration gives each kind of actor one
sort.

- **Carried.** Entities carry an ownership field for it: `org`, `project`,
  `user`. An entity of the kind itself carries that kind by its own id. The
  record of project `p0` carries `project` as `p0`.
- **Chosen.** No entity carries it, and a context may name it. A role that
  has to be switched on, as GitHub's sudo mode is, has a chosen kind.
- **Plain.** Neither: `role`, `group`.

A context names carried and chosen kinds only.

**The scope of an actor** gives some kinds an id. It is the actor's own kind
and id, where that kind is carried or chosen, and the ownership fields of
the actor's own record.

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
in. The user is in its own reach, held in its own scope.


- An actor with a scope of its own is held in that scope, however it was
  reached.
- An actor with the empty scope is held where its member is held. A group
  reached through a role of `o1` is held in org `o1`. A group that the user
  is a member of directly is held everywhere.
- An actor reached by two paths can be held in two scopes.

**Lies in.**

- An entity lies in a scope when it carries every carried kind of the scope,
  with the scope's id, and the context names every chosen kind of the scope,
  with the scope's id.
- A message that names no entity lies in a scope when the context names
  every kind of the scope, with the scope's id. For this alone, the acting
  user counts as named for the kind `user`. So a user's own policy is in
  force for that user's messages, and "within" is no narrower for it.
- Everything lies in the empty scope.

**Consistent, and completed.** The context is taken together with the
records of the actors it names. They are **consistent** when together they
give each kind one id at most. What they give together is the **completed
context**. A context that names the project `p0` alone is completed with the
organisation `o0`, from the record of `p0`. A context that names `p0` and
the organisation `o1` is not consistent. "Within" and "lies in" read the
completed context.


## 3. The rule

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

An entity that does not carry a kind of a scope does not lie in it. A
project's role says nothing about the settings of the organisation, which
carry no `project_id`, and an organisation's role says nothing about a
catalogue that no organisation owns. Those need a policy with a wider scope.

Point 4 means that moving an issue from one project to another needs the
update to be granted at both ends.

## 4. The rules it was tested against

- **R0, every policy everywhere.** plan.md as merged. Each policy says where
  it holds by a pattern that names an id.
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
  others fail. It agrees with R1 wherever the context names every kind of
  the scopes in play and the entity carries those kinds.

## 5. What follows for the rest of the plan

- **Building.** When a stored policy is built for an actor, each granted
  pattern gains the scope's ids. For an entity they are pairs on its
  ownership fields. For a message that names no entity, and for a chosen
  kind, they are pairs on the context, written as system values such as
  `$org`. Question 2 of [README.md](README.md) proposed those system values,
  and this is what they are for. The rest of the specification then applies
  as it stands: the policy that applies is the merge (`Policy.merge`), and
  the rule above is what that merge answers.
- **Loading.** An actor whose scope contradicts the context can be in force
  for nothing in that context. So its policy is not loaded.
  [loading.md](loading.md) has the steps.
- **Lists.** The condition for a list is the "or", over the policies in
  force, of the scope's ids and the condition of each policy, as plan.md
  section 6 works it out. A user with roles in 500 projects has 500 such
  parts in the context of the organisation alone. dynamodb.md says how that
  is planned.
- **The context is checked for consistency, and not against membership.** A
  context that the user has no part in brings in no scoped policy, so it
  needs no check for the policy's sake. An action still reads the context to
  choose what to act on. So a context that is not consistent is refused: the
  project it names has to lie in the organisation it names. The refusal
  reads as any other refusal, so it does not tell a sender where a project
  lies. A context that names an actor with no record is consistent, and no
  entity is within it.
- **Writing a membership is checked in the scope of the actor joined.** A
  membership is an entity. Proposed: it carries the ownership fields of the
  actor that gains the member. Then only a user with a policy in force in
  the organisation `o0` can add a member to a role of `o0`.
- **A message that carries an id of its own.** "Within" covers entities. A
  message that names no entity, and holds `org_id: 'o1'` as a plain key,
  escapes it. Proposed: such a key, named as an ownership field, has to
  agree with the context, as an entity's field does.
- **A field is an ownership field only where it means ownership.** Every
  ownership field now chooses policies. If `user_id` on an issue means the
  reporter, a user's own policy is in force for every issue that user
  reported, in an organisation the user has left as well. It grants there
  whatever it grants by name. So a user's own policy names the kinds of
  entity that users own. Where that is not enough, the kind of entity is
  configured without the kind `user`, and the reporter is a plain field.
- **A move is a rewrite.** Scopes are copied into the records of actors, and
  ownership fields into entities. Moving a project to another organisation
  rewrites its issues and the records of its roles. A store that looks up by
  key needs the copies.

## 6. To be proved

All from what the specification has, once scopes are defined.

- Every request that is allowed is allowed by the policy of an actor the
  user reaches. So ownership never grants, and a context cannot bring in a
  policy the user does not hold.
- For an entity, naming a carried kind in the context never allows a request
  that was refused without it.
- The rule agrees with R1 for an entity that carries every kind the context
  names, where the context names every kind of every scope in the user's
  reach.
- The rule is what R0 answers when each granted pattern is given the ids of
  its scope. That is the statement that ties this page to the specification
  as it stands.
- An actor whose scope contradicts the context is in force for no request
  within it.

## 7. Bounds, an option

Under any of the rules, an exclusion sits inside one policy and cannot take
away what another policy grants. So a suspended organisation, a plan without
a feature, and a freeze before a release cannot be written. Question 21 of
README.md asked what to do.

The cases point to one answer: a **bound**, a second policy that a request
must also be allowed by. A bound grants nothing. There are two sorts.

- **The bound of a place.** An actor of a carried kind may own one. Every
  request that lies in that actor's scope must also be allowed by it,
  whoever acts. The bounds that apply to an entity are those of the actors
  it lies in: its organisation and its project. For a message that names no
  entity they are those of the actors the completed context names.
- **The bound of a credential.** An API token, or a session in which support
  staff act as a user, may carry one, with a scope of its own. Every request
  made with it must lie in that scope and be allowed by the bound. A token
  that may only read one organisation is written so.

A bound is a policy, so it can say "everything but saves", or "only
billing". A request is allowed when it is within the context, a policy in
force allows it, and every bound that applies allows it. The specification
has the operation for that (`Policy.both`). A bound for the whole
installation, for an hour in which nothing may be written, would be
configuration of the plugin.

AWS service control policies work as the bound of a place does: they grant
nothing, and an account has only what every level above it permits. AWS
permissions boundaries and session policies work as the bound of a
credential does.

## 8. What the rule costs

- The policies in force differ from one entity to the next. A list is
  checked with a policy for each entity, where the specification has one
  policy for the list.
- A list's condition has a part for each scoped actor in reach that the
  context does not rule out.
- Scopes and ownership fields are copies, so a move is a rewrite.
- In an empty context, a message that names no entity gets no policy that is
  scoped to an organisation, and no bound of one.
- A user's own policy is in force for every entity that carries the user's
  id, so it has to name the kinds of entity it grants.
- An entity that lies in two scopes, such as a user's own draft in an
  organisation, is open to a policy of either. Leaving the organisation does
  not close the user's own policy over it.

## 9. Questions this raises

These bear on questions 1, 2, 5, 6, 10 and 21 of [README.md](README.md),
which now say what this page proposes. All stay open.

1. **Which rule?** Proposed: the rule of section 3. Otherwise R1, with the
   application sending a request for each project and organisation, or R0
   with a copy of each policy for each actor.
2. **Is the user's own policy scoped to the user?** Proposed: yes, as every
   actor's is. It then holds for the user's own entities. What a user may do
   everywhere comes from a group with no scope.
3. **Is a group with no scope held where its member is held?** Proposed:
   yes. Otherwise an administrator of one organisation, by adding a role to
   such a group, grants its policy in every organisation.
4. **Is the context checked for consistency alone?** Proposed: yes.
5. **Does a key of a message that is named as an ownership field have to
   agree with the context?** Proposed: yes.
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
   names, and refused where they disagree.
10. **Does the acting user count as named, for a message that names no
    entity?** Proposed: yes. Otherwise a user's own policy grants no message
    unless every context names the user, which narrows every list to the
    user's own entities.
11. **Who may write a membership?** Proposed: a membership carries the
    ownership fields of the actor joined, so the write is checked there.
