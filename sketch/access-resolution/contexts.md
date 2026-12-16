# Operation contexts that add policies

This is a working paper. Nothing in it is adopted until the maintainer rules
on it. It adds detail to [plan.md](plan.md) section 3, on a point where the
maintainer set the direction: an operation context adds policies. plan.md
had proposed that every policy a user holds is in force in every context.
This page says what "adds" has to mean, and proposes a rule.
[use-cases.md](use-cases.md) works 22 cases through the rules. It writes no
Lean.

**Rulings of 2026-12-11, 2026-12-12, 2026-12-14, 2026-12-15 and
2026-12-16.** The maintainer has ruled on all fourteen of this page's
questions, and [section 9](#9-questions-this-raises) marks them. What was
still to settle of questions 7 and 14 was ruled later on 2026-12-12, but for
one part of question 14, which was ruled on 2026-12-14. Fourteen rulings of
2026-12-15 settle points that the Lean of this page raised. One of them
takes the place of the ruling on question 5. Six rulings of 2026-12-16
settle readings that the Lean's part on writes had made on its own. The list
below ends with the two sets.

- The rule of section 3 is the rule for contexts (question 1).
- A context is checked for consistency alone. One that fails is answered as
  the context that names its user alone, and is not refused (question 4).
- There are bounds, all three sorts of section 7 (question 7).
- A context is completed from the records of the actors it names (question
  9).
- For a message that names no entity, the acting user is the user of the
  context where the context names none (question 10).
- A stored pattern names no system value of a kind, and a policy whose
  pattern names one is refused when it is defined (question 13).
- A user's own policy holds in the user's own scope. An entity that an
  organisation owns does not carry the kind `user`, and holds its author or
  assignee in a plain field (question 2).
- An actor with the empty scope is held where the actor that led to it is
  held, and the user hands on the empty scope (question 3).
- There are chosen kinds, and a chosen role adds to the others in force
  (question 6).
- An entity carries every kind of where it lies. The plugin completes its
  ownership fields on each save, and refuses a save where they disagree. A
  record of an actor that lacks an ownership field which its kind must
  carry counts as no record (question 12).
- A key of a message that names no entity, where it is named as an
  ownership field, repeats the context as it was sent. A key for a kind
  that the sent context does not name is refused (question 5, as ruled
  again on 2026-12-15: the first ruling compared the key with the completed
  context).
- A create is filled from the completed context, and the entity as it will
  be stored is the one checked (question 8, ruled on 2026-12-12).
- The write of a membership is checked where the actor that gains the
  member lies (question 11, 2026-12-12).
- A granted pattern may name a field that building also pins. It is left
  out of a form in which its value differs from the pin (question 13, the
  part that was still proposed, 2026-12-12).
- A stored policy is an entity that carries the ownership fields of the
  organisation that wrote it, or none. The record of an actor names only a
  policy whose fields its own scope gives, or one that carries none. The
  policy and the bound of an organisation, a project or a user are named
  from above (question 14, 2026-12-12).
- The bound of a credential is kept by a list in the configuration, of the
  kinds of entity that no request made with a bounded credential may create
  or change. The bound of a place binds support staff as it binds any user,
  and no bound applies to the system's own messages (question 7, later on
  2026-12-12).
- A list in the configuration names the messages for which only a policy
  that is held everywhere is in force. The record of an organisation, a
  project or a user is created from above, as its policy and its bound are
  named from above (question 14, later on 2026-12-12).
- The policy, and the bound, that the record of an organisation, a project
  or a user names carry only the ownership fields that the record's other
  fields give (question 14, the part that was still proposed, 2026-12-14).
- An actor whose id is the text `*`, or whose record gives a kind that text
  as its id, counts as having no record. It is in no reach, and such a user
  is allowed nothing (2026-12-15, as are the points that follow).
- For a message that names no entity, where the record of a project that
  the context names carries a user, that user is the user of the context,
  and the acting user is not added.
- A context that names a plain kind is not consistent.
- The guard list holds for a request on an entity as well. A remove is a
  write, for the kinds that a bounded credential may not write. The
  system's own request is the check of the system policy alone.
- The bound of each place that an entity names applies, and of each place
  that the records of those places give.
- The record of an organisation, a project or a user is removed from above,
  as it is created, and the record of a project or a user is moved from
  above, at both ends.
- A record may name only a policy that is stored, and the policy that a
  record names is tested again at each read.
- The system's own save is filled and checked.
- A membership carries the whole scope of the actor that gains the member.
- The system's own save keeps the conditions on what is stored that a user's
  save has. Its context only fills: a value that the system gives is kept.
  No acting user fills its new entity, and with no context it has the empty
  context. It may store a new entity that names no actor (2026-12-16, as are
  the two points that follow).
- Only a new entity is filled from the context, for a user and for the
  system alike.
- A bound that a record names, and that is not stored, refuses at a read.

Four rulings on the plan's own questions bear on this page as well. Being
within the context is a rule of its own, and a field with no value is not a
match. A role is an actor, and membership is followed through any number of
steps. And a message that names no entity is asked by the rule itself, and
not as an entity is: section 3 says what that changes here.

What these rule is adopted. Where a passage below still says "proposed" of
one of them, the ruling stands. The rest of the page is proposed.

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

- the stored policy of a scoped actor needs no id of an organisation or a
  project to say where it holds, and one stored policy serves the same role
  everywhere;
- the policy of an actor with a scope cannot reach outside that scope, so an
  id forgotten in one of its patterns is no leak between tenants;
- for a request in a context, the policy of an actor that is held only in
  scopes which contradict the context is not loaded;
- each clause that a scoped actor adds to a list's condition begins with the
  ids of its scope, which is what a store that looks up by key needs. A
  clause from an actor that is held everywhere begins with none. See
  [dynamodb.md](dynamodb.md).

The maintainer's statement stays true of the policies as they are built: the
union of the policies of the actor context is the policy that applies. Each
policy is pinned to the scope of its owner when it is built, where plan.md
left that to whoever wrote the patterns. A bound of section 7 is asked
beside that union. Ownership fields still never grant. They say where a
policy holds, and the policy alone allows.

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

A context names carried and chosen kinds only. Ruled on 2026-12-15: one
that names a plain kind is not consistent, and is answered as the context
that names its user alone. The Lean states it by the records: a context is
consistent only where the record of each actor that it names gives the
actor itself, and the scope of a record gives its actor only where the
configuration names the actor's kind as carried or chosen
(`Directory.GivesItself`, `Directory.not_consistent_ofRecords_of_plain`).

**The scope of an actor** gives some kinds an id. It is the actor's own kind
and id, where that kind is carried or chosen, and the ownership fields of
the actor's own record. Every ownership field on the record counts. So the
record of a role holds no `user_id` for the user who created it. The
configuration says which ownership fields the record of each kind of actor
must carry, such as `org_id` for a project and for a role. A record that
lacks one counts as no record. So a role whose record has lost its `org_id`
is held nowhere, and not everywhere. Ruled on 2026-12-11: such an actor is
in no reach, and nothing is reached through it.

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
that the context names has a record which gives the actor itself, and
together they give each kind one id at most. A record gives its actor only
where the configuration names the actor's kind as carried or chosen. So a
context that names a kind is not consistent where every kind of that name in
the configuration is plain. What they give together is the **completed
context**. A context that names the project `p0` alone is completed with the
organisation `o0`, from the record of `p0`. A context that names `p0` and
the organisation `o1` is not consistent. For a message that names no entity,
where the context names no user, the completed context also gives the kind
`user` the acting user's id. Ruled on 2026-12-15: where a record gives the
kind `user` an id, as the record of a user's own project does, that user is
the user of the context, and the acting user is not added. The acting user's
own policy is then out of force for the message.

Where the context is not consistent, the completed context gives the kind
`user` alone: the id that the context names for it, or else the acting
user's id for a message that names no entity. It gives no organisation, no
project and no chosen kind.

"Lies in" reads the completed context. An action is given the completed
context, and never the context as it was sent. "Within" reads the completed
context where the context is consistent, and the context as it was sent
where it is not.

**Lies in.**

- An entity lies in a scope when it carries every carried kind of the scope,
  with the scope's id, and the completed context gives every chosen kind of
  the scope, with the scope's id.
- A message that names no entity lies in a scope when the completed context
  gives every kind of the scope, with the scope's id.
- Everything lies in the empty scope.

**Contradicts.** A scope contradicts a context when the scope and the
completed context give one kind different ids.

## 3. The rule

Ruled on 2026-12-11.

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
6. In a context that is not consistent, the completed context gives the kind
   `user` alone. So a message that names no entity lies in no organisation,
   no project and no chosen kind. An entity is placed by its own fields, as
   always, and is given no chosen kind.

An entity that does not carry a kind of a scope does not lie in it. A
project's role says nothing about the settings of the organisation, which
carry no `project_id`, and an organisation's role says nothing about a
catalogue that no organisation owns. Those need a policy with a wider scope.

Point 4 means that moving an issue from one project to another needs the
update to be granted at both ends.

"Allows" is read in two ways, by the ruling of 2026-12-11 on a message that
names no entity. In point 3 it is the rule itself, asked about the message,
the system values and the actor's record (`Policy.Allows`). A pair of an
exclusion whose fact is missing is then not met. In points 2, 4 and 5 it is
the check of an entity, in which a pair of an exclusion whose fact was left
out counts as met (`Policy.AllowsEntity`).

Point 6 answers a context that does not hold together as it answers the
context that names its user alone. The request is not refused for it. The
user's own policy and the policies held everywhere stay in force, and no
policy or bound that is held in an organisation or a project is in force for
a message. The action is given no organisation and no project to work in.
For an entity, "within" reads the context as it was sent. An entity that
carries ids which do not hold together cannot be saved, by the first
condition below, so nothing is within such a context but what was stored
before the rule. Section 5 says why such a context is not refused outright.

### What the rule relies on

Three conditions keep the rule sound. All three are ruled: they are
questions 12, 5 and 13, of 2026-12-11. Two parts followed on 2026-12-12:
that a key which differs is refused, and that a granted pattern may name a
field which building also pins. The second condition was ruled again on
2026-12-15.

- **An entity carries the whole of where it lies.** An entity that carries
  `project_id: 'p0'` also carries `org_id: 'o0'`, because `p0` lies in `o0`.
  Otherwise it lies in the scope of no role of `p0`, since such a scope
  names both. On a save the plugin completes the ownership fields of the
  entity from the records of the actors they name, as it completes a
  context. It refuses the save where they disagree, where an actor they name
  has no record, or where the kind of entity has no field for a kind they
  give. A check then reads the entity alone, and a store can narrow a list
  by the fields. Proposed with it, and not in the words of the ruling: the
  record of an actor is an entity too, and the same holds for its ownership
  fields. It is completed from the records of the actors that those fields
  name, and never from its own stored record. So the record of the project
  `p0` can be moved from `o0` to `o1`: the update is completed from the
  record of `o1`.
- **A message's own ids repeat the context (option M).** "Within" covers
  entities. A message that names no entity and holds `org_id: 'o1'` as a
  plain key escapes it, and an action that reads that key works in `o1`
  under a policy of `o0`. So a key of such a message that the configuration
  names as an ownership field has to equal the id that the completed context
  gives its kind. A key for a kind that the completed context does not give
  is refused, and so is a key that differs. An action that reads the key
  then works only where the policies in force hold, and an action that reads
  only the context needs no such key. A message about another user therefore
  names that user in the context. An administrator of `o0` who removes `u9`
  from it sends the message in the context `{ org: o0, user: u9 }`. The
  acting user's own policy is then out of force, and a role of the
  organisation has to grant the message. Ruled again on 2026-12-15: the
  key has to equal the id that the context names for its kind as it was
  sent, and not the id that the completed context gives. A key for a kind
  that the sent context does not name is refused. Where the context is
  consistent, the completed context gives every id that was sent, so the
  action still works only where the policies in force hold. Section 5 says
  what the first ruling let a sender learn.
- **A stored pattern does not test where the request is.** It names no
  system value of a kind, such as `$org`. Otherwise an exclusion on
  `$project` would be escaped by a context that names no project, and a
  grant on `$project` would hold only where the context names the project,
  so that naming a kind would grant. A granted pattern may name a field that
  building also pins. Where the two values agree, the pin adds nothing.
  Where they differ, the pattern can match nothing that lies in the scope,
  and it is left out of that form. So no pattern gives a key twice. An
  exclusion gains no pin, and may name any field: the role of an
  organisation's members may exclude `@project_id: 'p2'`.

## 4. The rules it was tested against

- **R0, every policy everywhere.** plan.md as merged. Each policy says where
  it holds by a pattern that names an id, and a context is valid only where
  the user reaches every actor it names.
- **R1, the context alone adds.** A policy is in force when the context
  names every kind of its scope, with the scope's ids. The entity plays no
  part.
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

Each point was proposed with the rule. Six are ruled. Three were ruled on
2026-12-11: a policy is built with pins for its owner's scope, the context
is checked for consistency and not against membership, and an entity that
an organisation owns does not carry the kind `user`. Three were ruled on
2026-12-12, and are the points on writing: a membership, a stored policy,
and the record of an organisation, a project or a user. One part of the
last was ruled on 2026-12-14: which fields the policy that such a record
names may carry. The other points are proposed.

- **Building.** When a stored policy is built for an actor in a user's
  reach, each granted pattern gains the ids of a scope that the actor is
  held in. The result is a **pinned policy**, and an actor that is held in
  two scopes gives two. It has two forms, because a request is placed in two
  ways. For a message that names no entity, the pins are pairs on system
  values named for each kind, such as `$org`, which the core writes from the
  completed context. For a request on an entity, the form is built for the
  kind of entity that the request is on, which the request names. Each kind
  of the scope is pinned on the entity's ownership field for it. Where the
  entity is itself the record of an actor of that kind, the kind is pinned
  on `id`, and a pin on `id` is made for no other kind of entity. A chosen
  kind is pinned on its system value in both forms. Question 2 of
  [README.md](README.md) proposed those system values, and this is what they
  are for. An exclusion gains no pin. The rest of the specification then
  applies as it stands: the policy that applies is the merge
  (`Policy.merge`), and the rule above is what that merge answers.
- **Loading.** An actor that is held only in scopes which contradict the
  completed context can be in force for nothing in that context. So its
  policy is not loaded. [loading.md](loading.md) has the steps.
- **Lists.** The condition for a list is an "or" over the actors in reach.
  Each part is the ids of a scope that the actor is held in, together with
  the condition of its policy, as plan.md section 6 works it out. A bound,
  where bounds are adopted, adds an "and". A user with roles in 500 projects
  has 500 such parts in the context of the organisation alone. dynamodb.md
  section 5 says when those share one read, and when the request is refused.
- **The context is checked for consistency, and not against membership.** A
  context that the user has no part in brings in no scoped policy, so it
  needs no check for the policy's sake. An action reads the context to
  choose what to act on. So it is given the completed context, in which the
  project lies in the organisation. A context that is not consistent is not
  refused. It is answered as point 6 of the rule says, as the context that
  names its user alone would be, and the action is given no organisation and
  no project. A refusal would differ from the empty list that a context the
  user has no part in gives, and a sender could try a project's id with each
  organisation in turn to learn where the project lies. Two things can still
  be learnt. A member of `o0` whose role grants a message for every project
  can tell that an id is a project of `o0`: the message is allowed in that
  context, and refused where the id names nothing. And an action that a
  policy held everywhere grants, or the user's own policy, is given an
  organisation where the ids hold together and none where they do not. Such
  an action has to show nothing of an organisation to a user who has no part
  in it. The independent review of the Lean found a third, which no action
  can prevent. A message's own ids have to repeat the completed context, and
  the completed context holds what the records give. So in the context of a
  project alone, a message may hold the id of the organisation that the
  project lies in, and the id of no other. And a message that holds the id
  of an organisation is refused where the context is not consistent, and
  may be allowed where it is. A user whose own policy grants some message,
  or who holds a policy that is held everywhere, then learns from the
  answers where a project lies. That is what not refusing was to prevent.
  The two rulings met here. Ruled on 2026-12-15: a message's own ids are
  compared with the context as it was sent, or with the acting user's id
  for the user's field where the context names no user. A key for a kind
  that the sent context does not name is refused. The answer then shows
  nothing of any record, and a client that sends `org_id` names the
  organisation in the context. In a context that does not hold together, a
  message may then hold ids that do not hold together, under the user's own
  policy and the policies that are held everywhere alone. The other choices
  were to leave the comparison with the completed context, and to refuse
  every such key. The Lean has the comparison so (`sentFor`,
  `Kinds.Repeats`), and compares with what was sent in a context that does
  not hold together as well, which is its own reading. For a user who
  holds nothing in what the context names, it proves that the rule's
  answer is that of what was sent and of the policies in force of the
  context that names its user alone, under three conditions
  (`Directory.allowsMessageIn_iff_userAlone`). It also shows three cases
  in which an answer still shows something of a record, and they need not
  be the only ones. So the ruling's sentence on that holds of the
  comparison and not of every answer. None of the three has been put to
  the maintainer. Where the record of a project gives a user, the acting
  user's own policy is out of force in a context that holds together, by
  the ruling on such a record. It is in force in one that does not, where
  the context names no user and the user's own scope is the user alone. So
  the answers to a message that the policy alone grants show which
  organisation the project lies in. The bound of a place applies to a
  message by the completed context, so the answer in the context of a
  project alone depends on how the organisation that its record gives is
  bound. And the bound of a credential applies by the completed context,
  so the answer shows whether a project lies in the organisation of the
  credential.
- **Writing a membership, or an actor's record, is checked where the actor
  lies.** A membership is an entity. It carries the ownership fields of the
  actor that gains the member. Then only a user with a policy in force in
  the organisation `o0` can add a member to a role of `o0`. A group with no
  scope carries nothing, so only a policy that is held everywhere lets a
  user add to it, or create it. Ruled on 2026-12-15: the membership of an
  organisation, a project or a user carries the whole scope of that actor,
  its own kind among it. So a role of the project `p0` that may save
  memberships there adds a member to `p0`, and a user's own policy, where
  it grants that save, adds a member to the user. The other choices were
  that such a membership carries only what lies above the actor, and that
  the membership of a user alone does. The Lean has it so
  (`Directory.CarriesScopeOf`).
- **A stored policy is an entity, and its write is checked where it lies.**
  It carries the ownership fields of the organisation that wrote it, or none
  where the installation offers it to every organisation. So an
  administrator of `o0` can write the policies of `o0` and no others. An
  actor's record may name a stored policy only where the actor's scope gives
  every ownership field that the policy carries, with the same id. So a role
  of `o0` owns a policy of `o0`, or one that carries no field, and never a
  policy of `o1`. Otherwise an administrator of `o1` would decide what the
  members of `o0` may do in `o0`. The next point narrows this for the record
  of an organisation, a project or a user, where the id of the record itself
  does not count. That narrowing was ruled on 2026-12-14. The plugin tests
  this on every write of an actor's record, a move among them, and again
  when it reads the record. A record that names a policy which its fields
  do not give holds no policy. One that names such a bound refuses every
  request that the bound would apply to. The test at each read was ruled on
  2026-12-15: a record that names a policy which its fields from above do
  not give holds no policy, and a bound so named refuses. The stored policy
  is read to be built in any case, so the test reads nothing more. Ruled
  with it: a record may name only a policy that is stored when the record
  is saved, and a save that names one which is not stored is refused. A
  name that leads nowhere could come to lead somewhere later, when someone
  else stores a policy under that id. The Lean refuses the save
  (`Kinds.NamedFromAbove`). It states the test at a read of the records and
  of the store of policies as they are read (`Kinds.namedPolicy`,
  `Kinds.boundBy`). Ruled on 2026-12-16: a bound which is named, and under
  which nothing is stored, refuses at a read too, as a stored bound that
  cannot be built does.
- **The record of an organisation, a project or a user is set from above.**
  Such a record places itself, since it carries its own kind by its own id.
  So a role of `o0` that may save the records of `o0`'s actors may save the
  record of `o0` as well. Two fields of such a record decide what its
  holders may do: the field that names the actor's own policy, and the field
  that names its bound, where bounds are adopted. Ruled on 2026-12-12: the
  policy and the bound of such a record are named from above, and the record
  is created from above. So a write that creates such a record, or that
  changes either field, is checked with the record placed by its other
  ownership fields alone. That holds for the policies in force and for the
  bounds that apply. For that check no kind is pinned on `id`, and the
  policy of an actor is left out for every scope it is held in that gives
  the record's own kind. So a role of the organisation creates a project,
  names its policy and sets its bound, and no role of the project changes
  either by such a write. Only a policy that is held everywhere creates an
  organisation or a user, or names the policy or the bound of one. The
  ruling names those writes. Two more are checked in the same way, by the
  rulings of 2026-12-15 that end this point: the remove of such a record,
  and an update that changes an ownership field of it, which moves it.
  Without this rule, the administrator of a suspended organisation clears
  its bound. A user who may edit the user's own record names a policy that
  grants everything, and that policy is in force for the user's messages in
  every context that names no other user. And a role that may only rename a
  project names an administrator's policy as the project's own. Ruled on
  2026-12-14: the stored policy that either field names carries only
  ownership fields that those other fields give. So the policy of `p0` may
  carry `org_id: o0`, and the policy of `o0` or of a user carries no field.
  Whoever may not change the field then may not rewrite the policy behind
  it. The own policy of an organisation is then one that the installation
  wrote. An organisation that wants a policy of its own for all its members
  gives it to a role, which is its own to write. The words of the ruling of
  2026-12-12 allowed more where they were read alone: the record of an actor
  may name a policy whose fields its own scope gives, and the scope of `o0`
  gives `org_id: o0`. The record of `o0` could then name, as its bound, a
  policy that an administrator of `o0` may rewrite. The ruling of 2026-12-14
  closes that. Ruled on 2026-12-15: the remove of such a record is checked
  from above as well, as its create is, since a remove takes the record's
  bound away with the record. So a role of the organisation removes a
  project, and no user's own policy removes the user's record. And an update
  that changes an ownership field of the record of a project or a user,
  which moves it, is checked from above where the record lies and where it
  will lie. Checked as any update is, a user with a role of a project and a
  role of a second organisation could move the project there, name its
  policy, and move it back, with nothing held above the project. The Lean
  places both so (`EntityKind.placedFor`, `Kinds.Moves`). What it proves is
  that the policy which allows such a write is held in a scope of the kinds
  that the record carries by its other ownership fields, and of chosen kinds
  (`Kinds.CarriedOrChosen`). For the record of a project that is a policy of
  its organisation, or one that is held everywhere, and for the record of an
  organisation or a user it is one that is held everywhere, under two
  conditions. The configuration has no chosen kind: with one, a policy that
  is held in a scope of that kind alone makes the same writes, where the
  context gives the scope. And each record carries no more than those words
  take it to carry: the record of a project the organisation alone, and the
  record of an organisation or a user no other ownership field. Where a
  configuration has the record of a project carry a user as well, against
  the next point, the user's own policy makes them.
- **The kind `user` is a dimension of its own.** Ruled on 2026-12-11
  (question 2), but for the report that ends this point, which stays
  proposed. A user lies in no organisation. So a user's own policy is in
  force for every entity that carries that user's id, in any organisation.
  Take a draft that carries both `org_id` and `user_id`, and a user's own
  policy that grants drafts. The user can create a draft with the `org_id`
  of an organisation the user has no part in, and can still read a draft
  after leaving its organisation.
  Case 14 of use-cases.md shows both. So an entity that an organisation owns
  does not carry the kind `user`. It holds the user's id in a plain field,
  and a role of the organisation grants "the acting user's own" by an open
  value (loading.md section 4). A user's own policy then grants only what a
  user alone owns, such as a profile and tokens. When the service starts,
  the plugin reports a kind of entity that carries `user` beside another
  carried kind, unless a setting allows it.
- **A move is a rewrite.** Scopes are copied into the records of actors, and
  ownership fields into entities. Moving a project to another organisation
  rewrites its issues and the records of its roles. The project's record,
  and each role's record, also names its policy and its bound anew where
  those carry the id of the organisation it left. A store that looks up by
  key needs the copies.

## 6. To be proved

All from what the specification has, once scopes are defined. They are
stated for the rule without bounds. Bounds are ruled in, and the end of
this section says what becomes of each statement with them.

Statements 1, 2, 3 and 5 are proved, and the first sentence of statement
6, in `SenecaAccess/Context.lean` and `SenecaAccess/Naming.lean`.

- Statement 2 is proved in a wider form: naming more never allows an
  entity that was refused, where the context that names more is consistent
  and a chosen kind is given no more. Read of a context that is consistent
  only before more is named, the statement is false: naming more can make
  the context one that is not consistent, and "within" then reads what was
  sent.
- Statement 3 is proved as a statement about where a request lies, for an
  entity that is within the context.
- The first sentence of statement 6 holds under two conditions that it
  does not give: the user's own scope is the user alone, and where the
  context names no user, the records of the actors that it names give
  none. Without the second it is false. Where the record of a project
  carries a user, a context that names the project is completed with that
  user, and the acting user's own policy is out of force in it, while it
  is in force in a context that is not consistent.
- The last sentence of statement 6 is false of the rule as it is ruled.
  The answer to a message that holds an id of its own tells a consistent
  context from one that is not, whatever an action does. Section 5 has the
  case, under the point on consistency.

Statement 4 is proved as well, in `SenecaAccess/Pinned.lean`, and for
every context: where a context is not consistent, the completed context
is the user alone, and the pins read that. The rule is what the check of
one policy answers for the merge of the pinned policies, beside "within"
for an entity and beside the condition on a message's own ids for a
message. Three conditions are asked that the statement does not give,
and a fourth for a message.

- The system values say where the request is: for each kind of actor, the
  system value with the kind's name holds the id that the completed
  context gives the kind, and has no value where it gives none. For an
  entity only the chosen kinds are read.
- The facts about the request state no ownership field of the kind of
  entity. The entity check reads a field of the entity from those facts
  first, so one that they stated would be read in place of the entity's
  own. What the core writes states none, in a configuration that is well
  named. The condition is for an entity alone.
- No scope that an actor of the reach is held in gives a kind the id `*`.
  A pin with that id is read as the star, and matches every id, while the
  rule compares the id as a value. The id may be one that a record
  carries, the acting user's own, or the own id of an actor of a chosen
  kind. Ruled on 2026-12-15: an actor whose id is that text, or whose
  record gives a kind that text as its id, counts as having no record. So
  the condition holds for the scopes that records give
  (`Directory.noStarId_ofRecords`). It is still asked of a directory that
  is written by hand.
- For a message, each scope that an actor of the reach is held in names
  only kinds of the configuration. The scopes that records give do.

The last two are read from the reach. The specification also states the
pinned policy with its guard: it is used where they hold, and the rule
itself answers where they do not. With its guard it answers as the rule
does whatever the scopes of the reach hold
(`Directory.allowsEntityPinned_iff`, `Directory.allowsMessagePinned_iff`).
Among the scopes that records give both hold, so the guard is never used
there (`Directory.StarFree.allowsEntityPinned_iff`,
`Directory.allowsMessagePinned_ofRecords_iff`).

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
5. An actor that is held only in scopes which contradict the completed
   context is in force for no request in it.
6. Take a user none of whose actors, the user itself apart, is held in a
   scope that gives an id which the context names, or which the records of
   the actors it names give. For a message of that user that names no
   entity, the policies in force are those of the context that names its
   user alone, whether or not the context is consistent. Such a user can
   tell a consistent context from one that is not only by what an action
   does with the context it is given, where a policy held everywhere or the
   user's own grants the message.
7. Take a write that creates the record of an organisation, a project or a
   user, or that changes the field which names its policy. It is allowed
   only by the policy of an actor held in a scope that does not give the
   record's own kind. So no role of a place names the policy of that place
   by such a write, and no user's own policy lets the user choose it. Where
   bounds are adopted, the same holds of a field that names a bound. The
   statement is of one write. For it to hold of what a user can bring about
   in several writes, the write that moves such a record, and the write that
   removes it, are made from above as well, as was ruled on 2026-12-15. The
   Lean places them so.

**With the guard list and the bounds.** The third part of the second step
of the Lean adds them (`SenecaAccess/Bounds.lean`). For a request that
carries an identification they only take away.

- Statement 1 holds with them. A request that is allowed with the guard
  list and the bounds is allowed by the rule in the context, and so by
  the policy of an actor that the user reaches
  (`Directory.AllowsEntityBounded.allowsEntityIn`,
  `Directory.AllowsMessageBounded.allowsMessageIn`). It is not a statement
  about the system's own request, which the rule does not check.
- Statement 2 holds with them, under the same two conditions
  (`Directory.AllowsEntityBounded.of_more`). A bound of a place that
  applied still applies where more is named, and a part of the bound of a
  credential that the request lies in was one that it lay in before.
- Statements 3, 5 and 6 are about which policies are in force. The bounds
  change none of that. The guard list leaves it as it was too, and asks an
  actor that is not held everywhere as an actor with no policy. No theorem
  restates the three with the list.
- Statement 4 holds with them, under its conditions: the pinned policy of
  the reach, with the bounds that apply, answers as the rule does with
  them (`Directory.allowsEntityBounded_iff_pinnedEntity`,
  `Directory.allowsMessageBounded_iff_pinnedMessage`).
- Statement 7 is proved in the fourth part, on saves
  (`SenecaAccess/Saves.lean`). A create, and an update that changes a
  field which names a policy or a bound, is checked with the record
  placed by its other ownership fields alone. Where such a save is
  allowed, the policy of an actor that the user's reach holds in a scope
  which does not give the record's own kind allows it
  (`Directory.AllowsSave.heldIn_above_of_create`,
  `Directory.AllowsSave.heldIn_above_of_renames`). The theorems ask that
  the kind of entity carries the record's own kind by no ownership
  field, and that the kind is not chosen. The actor is not the user,
  where the user's own scope gives the kind
  (`Directory.ne_user_of_heldIn_of_not_gives`). The configuration lists
  the fields that name a policy or a bound together, so the statement
  holds of a field that names a bound as it holds of one that names a
  policy. No other update names one. An update that is allowed stores an
  entity with the `id` of the stored one (`Directory.SameEntity`), and it
  either keeps each naming field and each ownership field or is allowed from
  above (`Directory.AllowsSave.kept_or_above`). The rule on the `id` is the
  specification's own: without it, a role in each of two places stores the
  record of one under the `id` of the other. A remove, and an update that
  changes an ownership field, are placed from above as a create is, as was
  ruled on 2026-12-15
  (`Directory.AllowsOperationPlaced.heldIn_above_of_remove`,
  `Directory.AllowsSave.heldIn_above_of_moves`): without that, the three
  writes of section 5 end where the one update is refused. Each theorem is
  of one write, and nothing is proved of a sequence of writes.

## 7. Bounds

Under any of the rules, an exclusion sits inside one policy and cannot take
away what another policy grants. So a suspended organisation, a plan without
a feature, and a freeze before a release cannot be written. Question 21 of
README.md asked what to do.

Ruled on 2026-12-11: a **bound**, a second policy that a request must also
be allowed by. A bound grants nothing. There are three sorts, and all three
are ruled in. The bound of a credential is to be stated with the condition
under which it holds: no request that it allows can cause a request that is
free of it. How that condition is kept was ruled on 2026-12-12: by a list in
the configuration, as below.

- **The bound of a place.** An organisation or a project may own one: an
  actor of a carried kind, the kind `user` apart. It applies to every
  request that lies in that actor's scope, whoever acts. By the ruling of
  2026-12-12 that takes in support staff, who lift the bound from above
  before they write in a suspended organisation. It leaves out the system's
  own messages: those are checked against the policy that the configuration
  gives the system, and against no bound. Two reasons came with the choice:
  a message of a plugin's own that is refused ends the process, and AWS
  exempts its service-linked roles from service control policies in the same
  way. So the bounds that apply to an issue are those of its organisation
  and its project. For a message that names no entity they are those of the
  organisation and the project that the completed context gives. In a
  context that is not consistent the completed context gives the user alone.
  So no bound of an organisation applies to a message there, and its action
  is given no organisation to work in. A user owns no bound of a place. By
  option M, a message about another user names that user in the context. A
  user's bound of a place would then be lifted from the acting user's own
  message, and the named user's bound would be laid on someone else's work.
- **The bound of a user.** The record of a user may name one, and that field
  is set from above, as section 5 has it. It applies to every request that
  the user makes, whatever the context names and whatever the request is on.
  It follows the acting user, and not the place. So it holds for a message
  about another user, and for a message from a timer that carries the user's
  id and no credential. Where support staff act as a user, the bound of the
  staff member applies as well as that of the user acted as.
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

The specification states the three sorts
(`Directory.AllowsOperationBounded`, `Directory.AllowsMessageBounded`), in
the third part of the second step of the Lean. The places whose bounds are
asked are those that an entity names by its ownership fields with those
that the records of such places give, or those that the completed context
gives a message (`Directory.entityPlaces`, `Kinds.placesOf`). The
bound of a credential is asked one request at a time, as the merge of the
parts whose scope the request lies in (`Directory.credentialBound`), and
pinned and merged it answers the same
(`Directory.allowsEntity_credentialPinnedEntity`). A request with bounds
is still the check of one policy
(`Directory.allowsEntityBounded_iff_bounded`). The Lean reads twelve
points beyond these words, and [its pull
request](https://github.com/senecajs/SenecaAccess/pull/41) lists them.

Four of the twelve were ruled on 2026-12-15, with a fifth point on the
system's own saves.

- **The guard list** holds for a request on an entity as it does for a
  message that names none. Only the policy of an actor that is held
  everywhere is asked for it, and "within" and the bounds still apply. The
  Lean has it so.
- **A remove is a write**, for the kinds of entity that a bounded
  credential may not write. Removing a stored policy or a membership
  changes what others may do, as changing it does. Loads are not barred.
  The Lean has it so.
- **The system's own request** is the check of the system policy alone. It
  reads no context, no "within", no guard list and no bound. The Lean has
  it so.
- **The bound of a place** applies for each place that an entity names,
  and for each place that the records of those places give. An entity that
  names a project, and not the organisation that the project's record
  gives, lies in neither scope, and was free of both bounds. The bounds of
  the project and of that organisation now apply to it. The Lean has it so
  for the bounds of places (`Directory.entityPlaces`). It follows the
  records one step, it refuses where a place that such a record gives has
  no record, and it reads the ruling of entities alone. The three are its
  own reading. It has no theorem that sets an untrue entity beside a true
  one: each bound is put to the entity as it is, and the bound of a
  credential still asks where the entity lies.
- **The system's own save** is filled from the records as any save is, and
  from its context where it has one, and is refused where what would be
  stored is not complete. The system policy alone decides whether it is
  allowed. Every entity that is saved through the plugin is then true to
  where it lies. The Lean has it so (`Directory.AllowsSystemSave`,
  `Directory.AllowsSaveFrom`). It made five readings of its own, and each
  was ruled on 2026-12-16 as the Lean has it. The system's own save keeps
  the other conditions on what is stored that the save of a user has: its
  names lie above it, it is not the record of no actor, and an update is of
  the stored entity. Only a new entity is filled from the context, for a
  user as for the system. No acting user is among what fills the system's
  new entity. A save with no context has the empty context. And a value that
  the system gives is kept, and is not asked to lie within the context.
  Ruled with them: the system's own save may store a new entity that names
  no actor, as it was sent.

Three things follow for the check.

- The bounds of a place are found from the entity, so a list over many
  projects reads the bound of each project it meets. Bounds are kept as
  policies are.
- A bound that cannot be found has to refuse. So where the record of an
  entity's organisation or project cannot be found, the request is refused.
  Without bounds, no such read is made.
- The bound of a credential holds only while no request that it allows can
  cause a request that is free of it. Three ways are known. The request
  writes a credential, or what leads to one: a login identifier, a recovery
  address, a password. It writes the stored policy that the bound names. Or
  it leaves work that is sent later with the user's id and no credential: a
  scheduled job, a webhook, a rule. A bound that grants named things, as
  READONLY does in case 17, is safe so long as it grants none of these. A
  bound written as "everything but" is only as strong as its exclusions.
  Ruled on 2026-12-12: the configuration names the kinds of entity that a
  request made with a bounded credential may not create or change, whatever
  its bound says. They are credentials and what leads to one, stored
  policies, and whatever starts a message later. That holds for the saves
  that an action makes for the request as well, such as the save behind a
  message that sets a password. A kind that is left off the list is a way
  out of every such bound. The other choices were that the bound of a
  credential may only grant named things, so that whoever writes the bound
  has to keep these out of it, and both together. The bound of a user needs
  none of this, since the user's record is set from above.

AWS service control policies work as the bound of a place does: they grant
nothing, and an account has only what every level above it permits. AWS
session policies work as the bound of a credential does. An AWS permissions
boundary is set on a user or a role and binds every session of it. Here that
is the bound of a user.

## 8. What the rule costs

- The policies in force differ from one entity to the next. A list is
  checked with a policy for each entity, where the specification has one
  policy for the list.
- A list's condition has a part for each scoped actor in reach that the
  context does not rule out.
- Scopes and ownership fields are copies. So a move is a rewrite, and a save
  reads the records of the actors that the entity names.
- In an empty context, a message that names no entity gets no policy that is
  scoped to an organisation, and no bound of one. The same holds in a
  context that is not consistent.
- An entity that carries two kinds, of which neither lies in the other, is
  open to the policies of both. The kind `user` beside `org` is the case
  that matters, and section 5 proposes to keep them apart.
- An actor that is held everywhere is kept in by no scope. An id forgotten
  in one of its patterns is a leak, as it was for every policy in the first
  draft.
- A scoped policy can grant any message. The pin keeps it to the contexts
  that name its scope, and does not confine what the action does. So a
  message whose action is not confined to the context it is given, such as
  one that acts as another user, is safe to grant only from a policy that is
  held everywhere. An organisation that writes its own policies can grant
  such a message to a role of its own. So can one that names a policy which
  the installation wrote for its staff. The rule does not prevent either,
  so a guard is needed. Ruled on 2026-12-12: a list in the configuration of
  the messages for which only a policy that is held everywhere is in force.
  It fails open for a message that is left off the list. The other choices
  were the bound of the organisation, set from above, which guards only an
  organisation that has a bound, and no guard in the plugin.
- With bounds, a list reads the bound of each organisation and project that
  its entities name.
- The record of an organisation, a project or a user is checked in two ways:
  from above where it is created or where its policy or its bound is named,
  and by its own id otherwise.

## 9. Questions this raises

These bear on questions 1, 2, 3, 4, 5, 6, 10, 13 and 21 of
[README.md](README.md). All fourteen are ruled: 8, 11, 14 and the rest of
13 on 2026-12-12, and the others on 2026-12-11. What was still to settle
of questions 7 and 14 was ruled on 2026-12-12 as well, but for one part of
question 14, which was ruled on 2026-12-14. Rulings of 2026-12-15 add to
questions 4, 7, 10, 11 and 14, and replace the ruling on question 5.

1. **Which rule?** Ruled: the rule of section 3. The other choices were R1,
   with the application sending a request for each project and organisation,
   and R0 with a copy of each policy for each actor.
2. **Is the user's own policy scoped to the user?** Ruled: yes, as every
   actor's is. It holds for what the user alone owns. An entity that an
   organisation owns does not carry the kind `user`. It holds its author or
   assignee in a plain field, such as `author_id`, and a role of the
   organisation grants "the acting user's own" by an open value on that
   field. What a user may do everywhere comes from a group with no scope.
   The other choice let an entity carry `org_id` and `user_id` together. A
   user's own policy then reaches a draft in an organisation that the user
   has left.
3. **Is a group with no scope held where the actor that led to it is held?**
   Ruled: yes. The user hands on the empty scope, so a group that the user
   joins directly is held everywhere, and an actor reached by two paths can
   be held in two scopes. Otherwise an administrator of one organisation, by
   adding a role to such a group, grants its policy in every organisation.
4. **Is the context checked for consistency alone, and what becomes of one
   that fails?** Ruled: yes. A context that fails is answered as the context
   that names its user alone, and its action is given no organisation and no
   project. It is not refused. A refusal is simpler, and tells any sender
   whether the ids hold together. Ruled on 2026-12-15: a context that names
   a plain kind, such as a role or a group, is not consistent either. The
   other choices were to ignore the pair, and to complete the context from
   the record of the actor that it names.
5. **Does a key of a message that is named as an ownership field have to
   repeat the completed context?** Ruled: yes, and a key for a kind that
   the completed context does not give is refused. The other choices were
   to let such a key pass where the context gives its kind no id, and to
   make no check and tell actions to read the context alone. Ruled again
   on 2026-12-15: the key repeats the context as it was sent, and not the
   completed context, so that no answer shows what a record holds. Section
   5 says how the first ruling let a sender learn where a project lies.
6. **Are there chosen kinds?** Ruled: yes. A chosen role holds only while
   the context names it. It adds to the others in force, and does not
   replace them.
7. **Are there bounds?** Ruled: yes, as policies that must also allow, and
   all three sorts: the bound of a place, owned by an organisation or a
   project, the bound of a user, which follows the acting user, and the
   bound of a credential. The bound of a credential holds only while a
   request that it allows cannot cause one that is free of it, and it is
   stated with that condition. Section 7 lists the ways known. Ruled on
   2026-12-12: it is kept by a list in the configuration, of the kinds of
   entity that no request made with a bounded credential may create or
   change. The other choices were bounds that only grant named things, and
   both. Ruled with it: the bound of a place binds support staff as it
   binds any user, and no bound applies to the system's own messages, which
   are checked against the configuration's policy alone. The other choices
   were to bind the system's own messages too, and to free from the bounds
   of a place every request that a policy held everywhere allows. Ruled on
   2026-12-15, on points that the Lean raised: the guard list holds for a
   request on an entity as well, a remove is a write for a bounded
   credential, the system's own request is the check of the system policy
   alone, and the bound of every place that an entity names applies, with
   the bounds of the places above those. Section 7 has each.
8. **Who fills an ownership field on a create?** Ruled, on 2026-12-12: the
   plugin fills an empty one from the completed context, and the entity as
   it will be stored is the one checked. A value that the client gives is
   kept, and must still lie within the context. `user_id` is filled from
   the acting user only where the kind of entity is configured to say so.
   The other choices were to fill nothing from the acting user, so that a
   client names the user in the context, and to fill nothing at all, so
   that the client sends every id.
9. **Does a context that names a project also name its organisation?**
   Ruled: yes. The context is completed from the records of the actors it
   names.
10. **Is the acting user the user of the context, where the context names
    none?** Ruled: yes, for a message that names no entity. Otherwise a
    user's own policy grants no message unless every context names the user,
    which narrows every list to the user's own entities. A context that
    names another user puts the acting user's own policy out of force for
    such a message. A message about another user names that user in the
    context, and a role of the organisation has to grant it. Ruled on
    2026-12-15: where the record of a project that the context names
    carries a user, that user is the user of the context. The other
    choices were the acting user, and a context that is not consistent
    where the two differ.
11. **Who may write a membership?** Ruled, on 2026-12-12: a membership is
    an entity that carries the ownership fields of the actor that gains the
    member, so the write is checked there. A group with no scope carries
    nothing, so only a policy that is held everywhere adds to it or creates
    it. The other choices were to check the write where the new member lies
    as well, and to leave the placing of a membership to the application.
    Ruled on 2026-12-15: the membership of an organisation, a project or a
    user carries the whole scope of that actor, its own kind among it.
12. **Does an entity carry every kind of where it lies?** Ruled: yes. The
    plugin completes the ownership fields on a save, from the records of the
    actors that they name. It refuses a save where they disagree, where an
    actor that they name has no record, or where the kind of entity has no
    field for a kind that they give. A check then reads the entity alone,
    and a store can narrow a list by the fields. The configuration says
    which ownership fields the record of each kind of actor must carry, and
    a record that lacks one counts as no record: its actor is in no reach,
    and nothing is reached through it. The other choices were to check the
    fields and fill none, or to look up the nearest owner's record at each
    check. For a record that lacks a field they were to refuse every request
    of its members, or to give the actor the scope that the record does
    give.
13. **May a stored pattern name a system value of a kind?** Ruled: no, and
    a policy whose pattern names one is refused when it is defined. Ruled
    as well, on 2026-12-12: a pattern may name a field that building also
    pins. Where the value of a granted pattern agrees with the pin, nothing
    is added, and where it differs the pattern is left out of that form.
    The other choices were an error when such a policy is built, and to
    refuse a policy whose granted pattern names an ownership field.
14. **Who may write a stored policy, and which may an actor own?** Ruled, on
    2026-12-12, as it was proposed: a stored policy carries the ownership
    fields of the organisation that wrote it, or none, and its write is
    checked there. So an organisation writes policies of its own. An actor
    owns a policy whose fields its own scope gives, or one that carries
    none. The record of an organisation, a project or a user is created from
    above, and its policy and its bound are named from above: the write is
    checked with the record placed by its other ownership fields alone. The
    answer names the policy and the bound. That the record is created from
    above as well, and how those writes are checked, were confirmed later
    that day. Ruled on 2026-12-14: the policy named carries only fields
    that those other fields give. No administrator of an organisation can
    then rewrite the policy behind its bound, and an organisation that
    wants one policy for all its members gives it to a role. This page
    draws from the ruling that the own policy of an organisation is one
    that the installation wrote. The other choices then were the record's
    own scope, as the first answer was worded, and the own policy by that
    scope with the bound from above. Section 5 says what the words of the
    first answer allowed. The other choices on 2026-12-12 were that the
    installation alone writes stored policies, and that these writes are
    left to the application. Ruled later on 2026-12-12: a list in the
    configuration names the messages for which only a policy that is held
    everywhere is in force. That keeps an organisation's roles from a
    message whose action is not confined to the context. The other choices
    were the organisation's bound, and no guard in the plugin. Ruled on
    2026-12-15: the record of an organisation, a project or a user is
    removed from above, and the record of a project or a user is moved from
    above, at both ends. A record may name only a policy that is stored,
    and the policy that it names is tested again at each read. Section 5
    has each.
