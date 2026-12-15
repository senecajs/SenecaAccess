# Use cases for operation contexts that add policies

This is a working paper. Nothing in it is adopted until the maintainer rules
on it. It belongs with [contexts.md](contexts.md), which states the rules
that these cases test. It writes no Lean.

The maintainer ruled on 2026-12-11 that the scope rule is the rule for
contexts, and that bounds are wanted, all three sorts. Later rulings of
that day settle what cases 11, 14, 15 and 21 turn on. A key of a message
that names no entity, where it is named as an ownership field, has to
repeat the completed context, which is option M of case 11. An entity that
an organisation owns does not carry the kind `user`, which is version B of
case 14. A chosen role adds to the others in force, as in case 15. And a
group with no scope is held where the actor that led to it is held, as in
case 21. Two more rule what the set-up takes as given: an entity carries
every kind of where it lies, and a record of an actor that lacks an
ownership field which its kind must carry counts as no record. Rulings of
2026-12-12 settle three more points that the cases leave to contexts.md. A
create is filled from the completed context, as in case 12. The write of a
membership is checked where the actor that gains the member lies, as in
cases 9 and 21. And the policy and the bound of an organisation, a project
or a user are named from above, as in case 16. Later that day three more
were ruled. The bound of a place binds support staff, as cases 16 and 18
have it, and no bound applies to the system's own messages. The bound of a
credential, as in cases 17 and 18, is kept by the list in the configuration
that case 18 names. And a list in the configuration names the messages for
which only a policy that is held everywhere is in force, which is the guard
that case 18 asks for. A ruling of 2026-12-15 changes option M: the key
has to repeat the context as it was sent, and not the completed context.
Case 11 is answered the same under both. The cases are as they were
written before the rulings. The summary, and what stays open, are brought
up to them.

## The three rules, in a line each

- **R0.** As [plan.md](plan.md) is merged: every policy the user holds is in
  force everywhere, and each policy pins the ids of where it holds.
- **R1.** The context alone adds: a policy is in force when the context
  names every kind of its scope, with the scope's ids.
- **The scope rule.** A policy holds only inside the scope of the actor that
  owns it. An entity says where it is by its ownership fields, and a message
  that names no entity is placed by the context. Where the context names no
  user, the acting user is its user.

[contexts.md](contexts.md) has the full statements, with the sorts of kind,
the scope an actor is held in, the completed context, the consistency check
and bounds. "Option M" below is its condition, ruled on 2026-12-11, that a
key of a message, where it is named as an ownership field, has to repeat
the completed context. By the ruling of 2026-12-15 it repeats the context
as it was sent.

## The common set-up

Every case starts from this set-up and adds to it. The names follow
[queries.md](queries.md) where they can.

- **Kinds.** `org`, `project` and `user` are carried. `sudo` is chosen.
  `role` and `group` are plain. The record of a `project`, a `role` or a
  `sudo` must carry `org_id`. A `group` need carry nothing.
- **Entities and their ownership fields.** An `issue` carries `org_id`,
  `project_id` and `user_id`, the reporter, as in [queries.md](queries.md).
  A `project` record carries `org_id`, and its own kind by its id. A `user`
  record carries its own kind by its id. An organisation's `settings` carry
  `org_id`. A `product` of a global catalogue carries nothing. contexts.md
  proposes that an entity which an organisation owns holds a user's id in a
  plain field. The cases keep `user_id` on an issue as queries.md has it,
  and only case 14 gives a user's own policy a grant.
- **Records.** Organisations `o0` and `o1`. Projects `p0`, `p1` and `p2`
  with `org_id: o0`. Project `p5` with `org_id: o1`.
- **Roles, all of the plain kind `role`.** `m0`, the members of `o0`, record
  `{ org_id: o0 }`. `dev0`, the developers of `p0`, record `{ org_id: o0,
  project_id: p0 }`. `gst1`, the guests of `o1`, record `{ org_id: o1 }`.
  `adm0` and `adm1`, the administrators of `o0` and `o1`.
- **Scopes.** `m0` and `adm0`: "org o0". `dev0`: "org o0, project p0".
  `gst1` and `adm1`: "org o1". The actor `o0`: "org o0". A user `u` has the
  scope "user u".
- **Users.** `u0` is a member of `m0`, `dev0` and `gst1`. `u1` is a member
  of `m0` alone.
- **Templates**, each stored once and owned by reference:
  - MEMBER grants `sys:entity, cmd:load, name:issue` and `sys:entity,
    cmd:load, name:project`. It excludes `@confidential: true`.
  - DEV grants `sys:entity, cmd:load, name:issue` and `sys:entity, cmd:save,
    name:issue`.
  - GUEST grants `sys:entity, cmd:load, name:issue, @public: true` and
    `sys:entity, cmd:load, name:issue, %assignee: true`. The application
    declares that `%assignee: true` holds only where `assignee_id` is the
    actor's id.
  - ADMIN grants `sys:entity, cmd:*, name:*` and `role:org, cmd:*`.
- **Under R0** each template is copied for each actor and pinned. Its entity
  patterns gain `@org_id: 'o0'`, and its message patterns `$org: 'o0'`. R0
  checks a context against reach, so each role joins its organisation, and
  each organisation its projects.
- **The store.** The lookup counts assume a store that reads by equality on
  a key that begins with ownership fields. It has indexes on `org_id` and on
  `org_id` with `project_id`. Every other test is a filter. A clause with no
  ownership field needs a scan.

"Right" below means the answer the application expects.

## The cases

### 1. Switching organisation

Modelled on the organisation switcher of GitHub and the workspaces of Slack.

- **Set-up.** Common.
- **Request.** `u0`, context `{ org: o1 }`, a list of issues.
- **R0.** Every policy is in force. The copies for `m0` and `dev0` pin `o0`,
  so they match no issue within `o1`. Right, given every pin.
- **R1.** Only `gst1`. Right.
- **Scope rule.** Only `gst1` is held in a scope that an issue of `o1` lies
  in. Right.
- **Expected.** Public issues of `o1`, and those assigned to `u0`.
- **List.** `org_id = o1 AND (public = true OR assignee_id = u0)`. One
  lookup.
- **Notes.** Under R0 one missing pin is a leak. R1 and the scope rule have
  no pin to forget.

### 2. The same role in many organisations from one template

Modelled on the roles that Auth0 gives inside each organisation.

- **Set-up.** 300 organisations. Each `oN` has a role `mN`, record `{
  org_id: oN }`, owning the one MEMBER. Each also has roles `devN`, whose
  records name `oN` and one of its projects, owning the one DEV. `u1` is in
  `m0`, and in `dev7`, the role of a project of `o7`.
- **Request.** `u1`, context `{ org: o0 }`, a list of issues.
- **R0.** With shared templates and no pins, DEV of `dev7` is in force in
  `o0`, so `u1` reads every confidential issue of `o0`. A leak. R0 works
  only with a pinned copy for every actor.
- **R1.** `m0` alone. Right.
- **Scope rule.** `m0` for every issue of `o0`. `dev7` for none. Right.
- **Expected.** One template serves every organisation.
- **List.** `org_id = o0 AND NOT confidential = true`. One lookup.
- **Notes.** An organisation that wants its own MEMBER copies the template.

### 3. Project focus

- **Set-up.** Common.
- **Request.** `u0`, context `{ org: o0, project: p0 }`, a list of issues
  with `state: open`.
- **R0.** MEMBER and DEV copies hold, GUEST's pin fails. Right.
- **R1.** `m0` and `dev0`. Right.
- **Scope rule.** `m0` and `dev0` for every issue within the context. Right.
- **Expected.** Every open issue of `p0`, confidential ones too.
- **List.** `org_id = o0 AND project_id = p0 AND state = open`. DEV leaves
  no pair, so the policy adds nothing. One lookup.
- **Notes.** Every rule agrees when the context names every kind that
  matters.

### 4. An organisation-wide role opens a project it holds no role in

Modelled on GitHub's base permission for an organisation's members.

- **Set-up.** Common. `u1` holds `m0` alone.
- **Request.** `u1`, context `{ org: o0, project: p1 }`, a list of issues.
- **R0.** The context is valid only if `u1` reaches `p1`, so `o0` must be a
  member of each of its projects. Without that, refused.
- **R1.** `m0` is in force, since the context names `o0`. Right.
- **Scope rule.** The context is consistent, since `p1` has `org_id: o0`.
  Every issue of `p1` lies in "org o0", so `m0` is in force. Right.
- **Expected.** The non-confidential issues of `p1`.
- **List.** `org_id = o0 AND project_id = p1 AND NOT confidential = true`.
  One lookup.
- **Notes.** No membership of a project is needed. Case 22 shows why that
  matters.

### 5. All my assigned issues in this project

- **Set-up.** Common.
- **Request.** `u0`, context `{ org: o0, project: p0 }`, a list of issues
  with `assignee_id: u0`. A variant uses `{ org: o1, project: p5 }`.
- **R0.** As in case 3. Right.
- **R1.** `m0` and `dev0`; `gst1` alone in the variant. Right.
- **Scope rule.** The same as R1. Right.
- **Expected.** The same.
- **List.** `org_id = o0 AND project_id = p0 AND assignee_id = u0`. The
  variant sends `org_id = o1 AND project_id = p5 AND assignee_id = u0`,
  since the GUEST clause on the assignee adds nothing. One lookup each.
- **Notes.** `assignee_id` grants nothing and is not an ownership field, so
  it chooses no policy (case 14).

### 6. All my issues over all projects of one organisation

Modelled on a Jira search with the project filter cleared.

- **Set-up.** Common.
- **Request.** `u0`, context `{ org: o0 }`, a list of issues with
  `assignee_id: u0`.
- **R0.** MEMBER's copy gives the non-confidential issues of `o0`. DEV's
  copy gives every issue of `p0`. Right.
- **R1.** `m0` alone, since the context names no project. The confidential
  issues of `p0` are missing. Wrong.
- **Scope rule.** `m0` for every issue of `o0`, and `dev0` for each issue
  whose `project_id` is `p0`. Right.
- **Expected.** Non-confidential issues of `o0`, and every issue of `p0`.
- **List.** `org_id = o0 AND assignee_id = u0 AND (NOT confidential = true
  OR project_id = p0)`. One lookup on `org_id`, or two if each clause is
  read from its own key.
- **Notes.** Under R1 a confidential issue of `p0` opens from the project's
  page and is refused from the organisation's page. A correct list needs one
  request for each role, merged by the application.

### 7. A dashboard over every organisation

Modelled on GitHub's list of what is assigned to the user.

- **Set-up.** Common.
- **Request.** `u0`, context `{}`, a list of issues with `assignee_id: u0`.
- **R0.** Each pinned copy holds where it is pinned. Right.
- **R1.** No scoped policy is in force, so the list is empty. Wrong.
- **Scope rule.** Each issue says where it is. `m0` and `dev0` hold in `o0`,
  `gst1` in `o1`. Right.
- **Expected.** The union over every organisation `u0` works in.
- **List.** `assignee_id = u0 AND ((org_id = o0 AND NOT confidential = true)
  OR (org_id = o0 AND project_id = p0) OR (org_id = o1 AND (public = true OR
  assignee_id = u0)))`. Two lookups, one for each organisation reached.
- **Notes.** Under the scope rule the clauses grow with the scoped actors
  reached.

### 8. A private project inside an open organisation

Modelled on a private repository on GitHub and a private channel on Slack.

- **Set-up.** Common. `p2` has `private: true`. MEMBER also excludes
  `@project.private: true`, with the record `project` passed with each
  issue, and excludes `sys:entity, cmd:load, name:project, @private: true`.
  `u2` holds `dev2`, record `{ org_id: o0, project_id: p2 }`.
- **Request.** (a) `u0`, context `{ org: o0 }`, a list of issues. (b) `u0`,
  context `{ org: o0, project: p2 }`, a list of issues.
- **R0.** (a) Right. (b) The context is valid, since `o0` is a member of
  `p2`. The list is empty.
- **R1.** (a) Misses the confidential issues of `p0`, as in case 6. (b)
  Empty.
- **Scope rule.** (a) Right: nothing of `p2`, every issue of `p0`. (b) The
  context is consistent. MEMBER's exclusion takes out every issue, and the
  list is empty.
- **Expected.** (a) Nothing of `p2`. (b) GitHub answers "not found".
- **List.** (a) `org_id = o0 AND (NOT confidential = true OR project_id =
  p0)`. The pair on the record `project` gives no condition, so it is not
  exact. A copy of `private` on each issue makes it exact. One lookup.
- **Notes.** In (b) the context is consistent, so the application must
  answer "not found" itself. A context that names a project with no record
  gives the same empty list. A member can still tell that `p2` exists where
  MEMBER grants a message for every project: that message is allowed in the
  one context and refused in the other. The exclusion sits in MEMBER and
  spares `dev2`; a bound would deny `p2`'s developers too.

### 9. An organisation that is a member, and nested groups

Modelled on Slack Connect, where two companies share a channel.

- **Set-up.** The actor `o0` is a member of role `v5`, record `{ org_id: o1,
  project_id: p5 }`, which owns VIEWER, `sys:entity, cmd:load, name:issue`.
  `u3` is in group `gA`, record `{ org_id: o0 }`. `gA` is in group `gB`,
  which has no fields. `gB` is in `v5`. Who reaches `o0` is the
  application's choice.
- **Request.** `u3`, context `{ org: o1, project: p5 }`, a list of issues.
- **R0.** VIEWER's copy pins `o1` and `p5`. Right for anyone who reaches
  `v5`.
- **R1.** `v5` is in force. Right.
- **Scope rule.** `v5` has its own scope, so it is held there however it is
  reached. `gB` has the empty scope and is reached through `gA`, so it is
  held in "org o0". `v5` gives every issue of `p5`. Right.
- **Expected.** Every member of `o0` reads `p5`.
- **List.** `org_id = o1 AND project_id = p5`. One lookup.
- **Notes.** Under R0 every role of `o0` joins `o0` to make contexts valid,
  so `o0`'s guests read `p5` too. Under the scope rule a group for the
  members of `o0` can stand in place of `o0`, and keep guests out.

### 10. An agency that administers client organisations

Modelled on delegated administration for partners and resellers.

- **Set-up.** The agency is an organisation `a0`. Group `sA`, record `{
  org_id: a0 }`, holds `u5`. Client `o0` creates role `ag0`, record `{
  org_id: o0 }`, owning ADMIN, with member `sA`. Client `o1` creates `ag1`
  in the same way.
- **Request.** (a) `u5`, context `{ org: o1 }`, save `o1`'s settings. (b)
  `u5`, context `{}`, a list of issues.
- **R0.** Pinned copies for each client. Right.
- **R1.** (a) `ag1`. Right. (b) Empty. Wrong.
- **Scope rule.** (a) `ag1`, and `sA`'s own policy does not hold in `o1`.
  Right. (b) `ag0` for the issues of `o0`, `ag1` for those of `o1`. Right.
- **Expected.** Each client grants, and each client can revoke.
- **List.** (b) `org_id = o0 OR org_id = o1`. Two lookups.
- **Notes.** A scope holds one id for each kind, so each client creates its
  own role. A timesheet the agency owns for client `o0` cannot carry two
  `org_id`s, and needs a second carried kind.

### 11. A message that names no entity

- **Set-up.** Role `bil0`, record `{ org_id: o0 }`, owns BILLING,
  `role:billing, cmd:report`. `u0` holds `bil0`. `u4` holds `adm0`, whose
  ADMIN grants `role:org, cmd:invite`.
- **Request.** (a) `u0`, context `{ org: o0 }`, `role:billing, cmd:report`.
  (b) The same in `{}`. (c) The same in `{ org: o1 }`. (d) `u4`, context `{
  org: o0 }`, `role:org, cmd:invite, org_id: o1, email: x`.
- **R0.** BILLING pins `$org: 'o0'`. (a) allowed, (b) and (c) refused. (d)
  allowed.
- **R1.** (a) allowed, (b) and (c) refused. (d) allowed.
- **Scope rule.** The message lies in "org o0" only when the context names
  `o0`. (a) allowed, (b) and (c) refused. Right. (d) Without option M it is
  allowed, and an action that reads `org_id` from the message invites into
  `o1`. With option M it is refused, since `org_id` does not repeat the
  context.
- **Expected.** (a) alone. The action works on the context's organisation.
- **List.** Not a list.
- **Notes.** Option M covers only keys named as ownership fields. A message
  that names the organisation as `org`, or deeper in an object, escapes it.
  So option M needs the application to name such keys as ownership fields,
  or its actions to read only the context. A message about another user is
  sent in a context that names that user. To remove `u9` from `o0`, `u4`
  sends `role:org, cmd:remove_member, user_id: u9` in `{ org: o0, user: u9
  }`. The key repeats the context, the message lies in "org o0", and ADMIN
  grants it. In `{ org: o0 }` the key names a user other than the acting
  user, and the message is refused.

### 12. Creating an entity, moving an issue, moving a project

Modelled on moving an issue in Jira and transferring a repository on GitHub.

- **Set-up.** Common. `u8` holds `adm0` and `adm1`.
- **Request.** (a) `u0`, context `{ org: o0, project: p0 }`, create an
  issue. (b) `u0`, context `{ org: o0 }`, create an issue with `project_id:
  p0` given by the client. (c) `u0`, context `{ org: o0 }`, update issue
  `i3` from `p0` to `p1`. (d) `u8`, context `{}`, update project `p0` from
  `org_id: o0` to `o1`.
- **R0.** (a) and (b) allowed by the pinned DEV. (c) Refused: the pinned DEV
  does not match an issue of `p1`, and MEMBER grants no save. (d) Allowed by
  the pinned ADMIN copies.
- **R1.** (a) allowed. (b) and (c) refused, since `dev0` is not in force
  where the context names no project. (d) Refused, since no scoped policy
  holds in `{}`.
- **Scope rule.** (a) contexts.md proposes that the plugin fills `org_id`
  and `project_id` from the context. DEV allows it. (b) The new issue lies
  in "org o0, project p0", so DEV allows it. (c) The stored issue is in
  `p0`, so DEV holds. The updated issue is in `p1`, where `u0` holds only
  `m0`, and MEMBER grants no save. Refused, as Jira asks for rights at both
  ends. (d) The stored record lies in `adm0`'s scope and the updated one in
  `adm1`'s. The updated record is completed from the record of `o1`, and
  never from the stored record of `p0`, so the two ends are not a
  disagreement. Allowed, as GitHub asks for rights at both ends.
- **Expected.** As the scope rule gives.
- **List.** Not a list.
- **Notes.** A create leaves `user_id` empty unless a rule fills it from the
  acting user. After (d) the issues of `p0`, and `dev0`'s record, still have
  `org_id: o0`. A move is a migration of entities and actor records, and it
  is not atomic. The update of (d) also names `p0`'s policy and bound anew
  where those carry `org_id: o0`, or the save is refused (contexts.md
  section 5). The record of each role of `p0` is moved under the same
  condition. `dev0` names DEV, which carries no field of an organisation, so
  its record changes and its policy stays.

### 13. Entities that carry no field of some kind

Modelled on a shop where merchants are organisations.

- **Set-up.** A `product` of the global catalogue carries nothing. `u4`
  holds `adm0`. Role `padm0`, record `{ org_id: o0, project_id: p0 }`, owns
  ADMIN for a project. `u6` holds `padm0`. Group `gcat`, with no fields, is
  reached straight from the catalogue's editors and grants `sys:entity,
  cmd:save, name:product`.
- **Request.** (a) `u4`, context `{ org: o0 }`, save product `x1`. (b) `u6`,
  context `{ org: o0, project: p0 }`, save settings `s0`, which have
  `org_id: o0`.
- **R0.** ADMIN's copy pins `@org_id: 'o0'`, and `x1` has none. PADMIN pins
  `@project_id: 'p0'`, and `s0` has none. Both refused. Right.
- **R1.** (a) `adm0` is in force and allows the save. (b) `padm0` is in
  force and allows it. Both leak.
- **Scope rule.** (a) `x1` carries no `org`, so it does not lie in "org o0",
  and `adm0` does not hold. Refused. Right. (b) `s0` carries no `project`,
  so it does not lie in `padm0`'s scope. Refused. Right. `gcat` is held
  everywhere, so its members edit the catalogue.
- **Expected.** Both refused. Catalogue editors may edit.
- **List.** A list of products has no ownership field to key on: a scan.
- **Notes.** An empty-scope group reached through a scoped role is held in
  that role's scope, so it never reaches the catalogue. Only actors reached
  straight from the user reach entities that carry nothing.

### 14. The user's own things

Modelled on a personal account on GitHub, a profile and drafts.

- **Set-up.** `u0` owns OWN: `sys:entity, cmd:*, name:user`, `sys:entity,
  cmd:*, name:token` and `role:account, cmd:logout`. A `token` carries
  `user_id` alone. Drafts are set up in two versions. In version A a `draft`
  carries `org_id` and `user_id`, and OWN also grants `sys:entity, cmd:*,
  name:draft`. In version B, as contexts.md proposes, a `draft` carries
  `org_id` and holds its author in the plain field `author_id`. MEMBER then
  grants `sys:entity, cmd:*, name:draft` with `@author_id` left open for the
  acting user's id. Draft `dr1` is in `o0` and is `u0`'s. Draft `dr2` is in
  `o0` and is `u1`'s. Organisations `o2` and `o9` have records. `u0` wrote
  draft `dr9` in `o2` and has since left it. `u0` never had a part in `o9`.
- **Request.** (a) `u0`, context `{ org: o0 }`, a list of drafts. (b) `u0`,
  context `{ org: o0 }`, load the record of `u0`. (c) `u0`, context `{ org:
  o0 }`, `role:account, cmd:logout`. (d) `u0`, context `{ org: o2 }`, load
  `dr9`. (e) `u0`, context `{}`, create a draft with `org_id: o9` and, in
  version A, `user_id: u0`.
- **R0.** Version A: OWN must pin `@user_id: 'u0'`, or (a) lists `dr2`. (d)
  is refused, since `u0` no longer reaches `o2`. (e) is allowed: a leak.
  Version B: MEMBER needs a copy for each user, with that user's id.
- **R1.** OWN holds only when the context names `user: u0`. (b) and (c) are
  refused in `{ org: o0 }`. In `{ org: o0, user: u0 }` every list narrows to
  what `u0` owns. Wrong both ways.
- **Scope rule.** (b) The record carries `user` by its id, so OWN holds.
  Right. (c) The context names no user, so the acting user is the user of
  the context, and the message lies in "user u0". Allowed. Right. Version A:
  (a) `dr1` lies in "user u0" and `dr2` does not. Right. (d) `dr9` lies in
  "user u0", so OWN allows it: a leak. (e) The new draft lies in "user u0",
  so OWN allows it, and `u0` has put a draft into `o9`: a leak. Version B:
  (a) `m0` holds for both drafts, and the open value keeps its grant to
  `dr1`. Right. (d) and (e) Nothing that `u0` holds is in force in `o2` or
  in `o9`. Refused. Right.
- **Expected.** As version B gives. GitHub removes access when a member
  leaves.
- **List.** (a) Version B: `org_id = o0 AND author_id = u0`. One lookup, on
  an index of `org_id` with `author_id`.
- **Notes.** A user lies in no organisation. So the kind `user` on an entity
  lets that user's own policy in, whatever organisation the entity is in.
  Version B keeps `user` off what an organisation owns. The same holds for
  an issue. With `user_id` as an ownership field for the reporter, a user's
  own policy that grants issues reads what the user reported in an
  organisation the user has left.

### 15. A role that must be chosen

Modelled on GitHub's sudo mode and on assuming a role in AWS.

- **Set-up.** Role `root0` is of the chosen kind `sudo`, record `{ org_id:
  o0 }`, and owns ADMIN. Its scope is "org o0, sudo root0". `u0` is a member
  of it.
- **Request.** `u0` saves `o0`'s settings, in (a) `{ org: o0, sudo: root0 }`
  and (b) `{ org: o0 }`.
- **R0.** Every ADMIN pattern pins `$sudo: 'root0'`, a copy for each actor.
- **R1.** (a) allowed. (b) refused. Right.
- **Scope rule.** The settings carry `org` as `o0`, and only (a) names the
  chosen kind. (a) allowed, (b) refused. `m0` and `dev0` are plain roles, so
  they hold in both. Right.
- **Expected.** As the scope rule gives.
- **List.** In (a), a list of settings sends `org_id = o0`. One lookup.
- **Notes.** A chosen role adds to the others, whereas assuming a role in
  AWS replaces them. The time limit of sudo mode belongs to the gateway. A
  context `{ sudo: root0 }` that names no organisation is completed from
  `root0`'s record, to `{ org: o0, sudo: root0 }`.

### 16. A suspended organisation, a plan without a feature, a freeze

Modelled on the service control policies of AWS.

- **Set-up.** `o1` is suspended: its bound grants `role:billing` and every
  load. `o0`'s plan has no export: its bound grants everything and excludes
  `role:export`. `p0` is frozen: its bound grants everything and excludes
  `cmd:save` and `cmd:remove`. A support user `s1` holds a group that grants
  everything everywhere. `u4` holds `adm0`, and ADMIN here also grants
  `role:export, cmd:run`.
- **Request.** (a) `adm1`'s holder, context `{ org: o1 }`, save settings.
  (b) `u0`, context `{ org: o0 }`, save issue `i3` of `p0`. (c) `s1`,
  context `{ org: o1 }`, save an issue. (d) `u4`, context `{ org: o0 }`,
  `role:export, cmd:run`.
- **R0.** Cannot deny for everyone. Each template, each user's policy and
  each site group needs its own exclusion on the organisation's record, and
  one omission leaks.
- **R1.** The same as R0.
- **Scope rule.** Without bounds, the same as R0. With bounds: (a) refused,
  since the settings lie in "org o1"; (b) refused, since `i3` lies in `p0`'s
  scope whatever the context names; (c) refused, since a bound binds whoever
  acts; (d) ADMIN allows it, and `o0`'s bound refuses it, since the context
  names `o0`.
- **Expected.** Denied for everyone, unless the maintainer names an
  exemption. AWS exempts its management account.
- **List.** A bound adds its own condition, joined by "and". For a list of
  issues in `o1` the suspension bound allows every load, so it adds nothing.
- **Notes.** These are bounds of a place. A bound is a policy, so "only
  billing" can be written. A user owns no bound of a place. With one, a
  message about another user, which names that user in its context, would
  escape the acting user's bound and meet the named user's. What limits
  everything one user does is the bound of that user, which follows the
  acting user wherever the context points. The administrator of `o0` cannot
  clear the bound that takes export away. A write that changes the field of
  `o0`'s record which names the bound is checked from above, where no role
  of `o0` is in force (contexts.md section 5). In `{}` no organisation's
  bound applies to a message that names no entity, so a site group that
  grants `role:export` escapes `o0`'s plan there. The action is then given
  no organisation, and option M refuses a key that names one, so it has
  nothing of `o0` to export. A context that is not consistent is answered in
  the same way, and `{ org: o0, project: p5 }` is one.

### 17. An API token with less access than its user

Modelled on GitHub's fine-grained tokens, which have one resource owner.

- **Set-up.** Token `tk1` acts for `u0`. It is limited to `o0` and to
  reading. It carries the bound of a credential, with one part: the scope
  "org o0", and a policy READONLY that grants `sys:entity, cmd:load`.
- **Request.** `tk1`, context `{}`, lists issues, then saves an issue of
  `o0`.
- **R0.** No intersection. A token as its own actor is a union, and keeps
  its access after `u0` loses it.
- **R1.** The same as R0.
- **Scope rule.** Without the bound, the token limits nothing, unless the
  gateway fixes the context to `{ org: o0 }`. With the bound, the list holds
  the issues of `o0` that `u0` may load, and the save is refused. Right.
- **Expected.** What `u0` may do and what `tk1` permits, both.
- **List.** `org_id = o0`, with `u0`'s clauses as in case 6. One lookup.
- **Notes.** READONLY grants no message that names no entity, so the token
  sends none. A token that may send one has it granted in its bound, and the
  context then has to name `o0`. The token reads nothing that lies outside
  "org o0", and so not the catalogue of case 13. A second part with no scope
  would grant that. A service account is its own actor, and the union suits
  it. `u0`'s own policy grants `u0`'s tokens, so a request made with a token
  whose bound allowed the save could clear that bound. READONLY grants no
  save, so this token cannot. contexts.md section 7 gives the condition that
  the bound of a credential holds under, and the three ways known to break
  it.

### 18. Support staff in any organisation, and impersonation

Modelled on the support tools of help desks.

- **Set-up.** Group `gsup`, no fields, owns SUPREAD, `sys:entity, cmd:load,
  name:*`. `s1` is a member. In a consent variant, `o1` creates role `sup1`,
  record `{ org_id: o1 }`, with SUPREAD and member `gsup`, and `gsup` owns
  nothing. `u0`'s own policy grants `role:account, cmd:set_password`.
- **Request.** (a) `s1`, context `{ org: o1 }`, a list of issues. (b) `s1`,
  context `{}`, a list of issues. (c) `s1` acts as `u0` in `{ org: o0 }` and
  sends `role:account, cmd:set_password`.
- **R0.** (a) Refused, since `s1` does not reach `o1`. Support must join
  every organisation, or be exempt.
- **R1.** (a) `gsup` holds everywhere. Right. (b) Every issue of every
  tenant.
- **Scope rule.** (a) `gsup` is reached straight from `s1`, so it holds
  everywhere. The context is consistent. Right. In the consent variant
  `sup1` holds only in `o1`. (b) As R1 in the first set-up. In the consent
  variant `gsup` owns nothing and `sup1` is held in "org o1", so the list
  holds `o1`'s issues alone. (c) The acting user is `u0`, so `u0`'s own
  policy holds and allows it. The credential of the impersonation carries a
  bound that grants everything and excludes `cmd:set_password`. Refused.
- **Expected.** Support reads, and cannot act as the user in full.
- **List.** (a) `org_id = o1`. One lookup. (b) No condition: a scan of every
  tenant.
- **Notes.** The bounds of `o1` bind support too (case 16). A bound on the
  credential needs no system value that the core might forget to fill. In
  (c) that bound grants everything but one message, so it is only as strong
  as its exclusions. It allows the save of a token, of a stored policy and
  of a scheduled job, and each is a way out of it (contexts.md section 7).
  The list in the configuration closes those three, or the bound is written
  to grant named things. Where users have bounds, that of `s1` applies in
  (c) as well as that of `u0`. The message that starts an impersonation is
  not confined to its context. So no role of an organisation is to be
  granted it, and contexts.md section 8 says what guard that needs.

### 19. One entity shared with a user of another organisation

Modelled on sharing in Google Drive and Notion, and on GitHub's outside
collaborators.

- **Set-up.** Document `d7`, `{ org_id: o0, project_id: p0 }`. `u9` is in
  `o1` alone, and is a member of `sh7`. In version A, role `sh7`, record `{
  org_id: o0, project_id: p0 }`, owns `sys:entity, cmd:load, name:doc, @id:
  'd7'`. In version B, `doc` is a carried kind, `sh7`'s record names the
  document by `doc_id: d7`, and it owns DOCVIEW, `sys:entity, cmd:load,
  name:doc` and `sys:entity, cmd:load, name:comment`, with no pin.
- **Request.** (a) `u9`, context `{}`, what is shared with `u9`. (b) `u9`,
  context `{ org: o0, project: p0 }`, load `d7`.
- **R0.** (a) Right. (b) Valid only if `u9` reaches `o0` and `p0`, so `sh7`
  joins `o0`. `u9` then holds whatever `o0` owns or is a member of, as in
  case 9. A leak wherever `o0` holds anything.
- **R1.** (a) Empty. (b) Right, if `u9` knows to choose `o0` and `p0`.
- **Scope rule.** Version A: (a) `d7` lies in `sh7`'s scope, and the pin
  keeps it to `d7`. (b) The context is consistent. Right in both. Version B:
  `d7` carries `doc` by its id, and comments carry `doc_id`. Right in both,
  with no pin.
- **Expected.** As the scope rule gives.
- **List.** (a) In both versions, `org_id = o0 AND project_id = p0 AND id =
  d7`: a read by id.
- **Notes.** A move of `d7` rewrites every record that carries `doc_id: d7`,
  which finds `sh7` in version B. In version A only a value in a pattern
  ties `sh7` to `d7`, so the move leaves it behind. `u9` needs no membership
  of `o0`.

### 20. A context the user has no part in, and an inconsistent context

- **Set-up.** Common. Group `gpub`, no fields, reached straight from every
  user, owns `sys:entity, cmd:load, name:issue, @public: true`. MEMBER also
  grants `role:report, cmd:project`.
- **Request.** (a) `u0`, context `{ org: o9 }`, an organisation that `u0`
  has no part in, a list of issues. (b) `u0`, context `{ org: o0, project:
  p5 }`, where `p5` is in `o1`, `role:report, cmd:project`.
- **R0.** (a) Refused, since `u0` does not reach `o9`. (b) Valid, since `u0`
  reaches both `o0` and `p5`. MEMBER's pin on `$org` holds, and the report
  on `p5` leaks.
- **R1.** (a) `gpub` alone. (b) `m0` is in force, since the context names
  `o0`. Allowed, and the report leaks.
- **Scope rule.** (a) Nothing that `u0` holds is scoped to `o9`, so only
  `gpub` holds: `o9`'s public issues. The answer is of the same kind where
  `o9` has no record. (b) The context is not consistent, because `p5`'s
  record disagrees with `o0`. So the message lies in no organisation and no
  project, and `m0` is not in force. Refused. Right.
- **Expected.** (a) What `gpub` means. (b) Refused.
- **List.** (a) `org_id = o9 AND public = true`. One lookup.
- **Notes.** No reach check is needed. The consistency check closes (b),
  which leaks under both other rules. A context that is not consistent is
  answered as the context that names `u0` alone. So `gpub` and `u0`'s own
  policy still hold in it, and its action is given no organisation and no
  project.

### 21. A group reached only through a role in another organisation

- **Set-up.** A site administrator adds `gst1` to group `gAI`, no fields,
  which owns `role:ai, cmd:summarise`. `o0` has not bought it.
- **Request.** `u0`, `role:ai, cmd:summarise`, in (a) `{ org: o0 }`, (b)
  `{}` and (c) `{ org: o1 }`.
- **R0.** (a) and (b) allowed, unless `gAI` pins `$org`. A leak.
- **R1.** `gAI` has the empty scope, so all three are allowed. A leak.
- **Scope rule.** `gAI` is held in "org o1". Only (c) is allowed. Right. In
  a context that is not consistent, such as `{ org: o1, project: p0 }`, the
  message lies in no organisation, so `gAI` is not in force there.
- **Expected.** As the scope rule gives.
- **List.** Not a list.
- **Notes.** If `gAI` is also reached straight from `u0`, it holds
  everywhere again. A role of `o0` has its own scope, so `gst1` added to it
  would hold in `o0`. contexts.md proposes that a membership carries the
  ownership fields of the actor joined. That write is then checked in `o0`,
  where the administrator of `o1` holds nothing. A membership of `gAI`
  carries nothing, so only someone who holds a policy everywhere can write
  it.

### 22. 500 project roles, and 5,000 projects every member reads

- **Set-up.** (a) `u7` holds roles `devK`, records `{ org_id: o0,
  project_id: pK }`, for 500 projects, and no organisation role. (b) `o0`
  has 5,000 projects, and `m0` lets every member read.
- **Request.** (a) `u7`, context `{ org: o0, project: p17 }`, a list of
  issues. Then `u7`, context `{ org: o0 }`, issues assigned to `u7`. (b)
  `u1`, context `{ org: o0, project: p4000 }`, a list of issues.
- **R0.** (a) 500 pinned copies, merged on every request. (b) Valid only if
  `u1` reaches `p4000`: 5,000 memberships in each member's reach.
- **R1.** (a) One role in `p17`. Over `{ org: o0 }`, none, so the
  application makes 500 requests. (b) `m0` alone. Cheap.
- **Scope rule.** (a) In `p17`, one role. Over `{ org: o0 }`, all 500 can
  hold, and each issue picks its own. (b) `m0` alone. Cheap.
- **Expected.** As the scope rule gives.
- **List.** (a) In `p17`, `org_id = o0 AND project_id = p17`, one lookup.
  Over `o0`, `org_id = o0 AND assignee_id = u7 AND project_id` is one of 500
  ids. That is 500 lookups on an index of `org_id` with `project_id`, or one
  lookup on an index of `assignee_id` with `org_id`, with the 500 ids tested
  after the read. dynamodb.md section 5 has the rule. (b) One lookup.
- **Notes.** An organisation-wide role scales, and roles in many projects do
  not.

## A shortcut that leaks

R3 lets the context only filter. An actor is in force when its scope does
not contradict the context, and its policy is then asked about every entity
within the context. It leaks in many of the cases, among them 6, 7, 10, 13,
21 and 22.

Case 6 shows it. `u0` lists issues in `{ org: o0 }`. `dev0`'s scope, "org
o0, project p0", does not contradict the context, so DEV holds. It is then
asked about every issue of `o0`, and grants each one. `u0` reads the
confidential issues of `p1`, and every issue of `p2`. In `{}` the same DEV
grants every issue in the store.

## Summary

| Case | R0 | R1 | Scope rule | Needs a bound | Still open |
|---|---|---|---|---|---|
| 1 Switch organisation | right, pinned | right | right | no | |
| 2 One template | leaks unless copied | right | right | no | |
| 3 Project focus | right, pinned | right | right | no | |
| 4 Organisation role, new project | memberships per project | right | right | no | |
| 5 Assigned in project | right, pinned | right | right | no | |
| 6 Mine, all projects | right, pinned | misses roles | right | no | |
| 7 Dashboard | right, pinned | empty | right | no | |
| 8 Private project | right | misses roles | right | no | "not found" |
| 9 Organisation as member | guests leak | right | right | no | who reaches `o0` |
| 10 Agency | right, copied | empty dashboard | right | no | two owners of a kind |
| 11 No entity | message keys leak | message keys leak | right with option M | no | keys not named as fields |
| 12 Create, move | right, pinned | refuses (b) and (d) | right | no | migrations |
| 13 No field of a kind | right | leaks | right | no | |
| 14 Own things | leaks in version A; a copy for each user in version B | wrong | right, where an organisation's entities carry no `user` | no | |
| 15 Chosen role | pinned | right | right | no | |
| 16 Suspension, plan, freeze | cannot | cannot | right with bounds | yes | |
| 17 Token | cannot | cannot | right with a bound | yes | |
| 18 Support | refused | right | right | for impersonation | |
| 19 Shared entity | leaks | wrong context | right | no | |
| 20 Inconsistent context | leaks | leaks | right | no | |
| 21 Group through a role | leaks | leaks | right | no | |
| 22 Scale | costly | misses roles | many clauses | no | long lists |

## What the cases show

**Where R1 fails.** R1 is right only when the context names every kind of
every scope that matters. It fails each view that crosses projects or
organisations, in cases 6, 7, 8, 10, 19 and 22, and it refuses the create
and the move of case 12. It refuses a user's own things unless the context
names the user (case 14). It leaks where an entity does not carry a kind of
a scope (case 13), through empty-scope groups (case 21), through a message's
own keys (case 11) and through an inconsistent context (case 20). It has no
bound, so it cannot deny for everyone or limit a token (cases 16 and 17).

**Where R0 fails.** R0 needs a pinned copy of every template for every actor
(case 2). Its reach check needs memberships that leak or cost (cases 4, 9,
19 and 22), and it refuses support (case 18). It leaks through a message's
own keys (case 11), through an inconsistent context (case 20) and through a
group that forgets a pin (case 21). Where a draft carries `user`, it lets a
user's own policy into an organisation that the user has no part in, and
where it does not, it needs a copy of MEMBER for each user (case 14). It has
no bound, so it cannot deny for everyone or limit a token (cases 16 and 17).

**What the scope rule costs.**

- The policies in force differ from entity to entity, so the Lean of a list
  takes a policy for each entity.
- A list's condition has a clause for each scoped actor that can hold: 500
  in case 22.
- Scopes are copied into actor records, so a move is a migration (case 12).
- Every ownership field chooses policies. So an entity that an organisation
  owns holds a user's id in a plain field, or the user's own policy reaches
  into the organisation (case 14).
- In an empty context, or one that is not consistent, a message that names
  no entity gets no policy scoped to an organisation, and no bound of one
  (cases 11, 16 and 20).
- Option M holds only for keys named as ownership fields (case 11).
- A limit on one user is not a bound of a place. It is the bound of a user,
  which follows the acting user (case 16).
- The record of an organisation, a project or a user is created from above,
  and its policy and its bound are named from above (case 16).
- The bound of a credential holds only while no request that it allows can
  cause one that is free of it (cases 17 and 18).
- A scoped policy can grant any message, so a message whose action is not
  confined to its context needs a guard (case 18).

**What stays open.** What a refused load answers (case 8). Who reaches an
organisation that is itself a member (case 9). An entity with two owners of
one kind (case 10). Keys of a message that are not named as ownership
fields (case 11). How a move is carried out (case 12). Long lists of
clauses (case 22).

**What was open, and is ruled.** Exemptions from bounds (case 16): the
bound of a place binds support staff, and not the system's own messages.
How the bound of a credential is kept (cases 17 and 18): by a list in the
configuration. Who fills `user_id` on a create (case 12): the plugin, from
the acting user, and only where the kind of entity is configured to say
so. Which kinds of entity carry `user` (case 14): an entity that an
organisation owns does not. Which memberships a tenant may write (cases 9
and 21): the write is checked where the actor that gains the member lies.

## Sources

- AWS Organizations, "Service control policies (SCPs)". It says that an SCP
  grants nothing, that an account has only what every parent permits, and
  that SCPs do not bind the management account.
  <https://docs.aws.amazon.com/organizations/latest/userguide/orgs_manage_policies_scps.html>
- GitHub Docs, the page on adding outside collaborators to an organisation's
  repositories. It says that an outside collaborator is not a member of the
  organisation and has access to some of its repositories.
  <https://docs.github.com/en/organizations/managing-user-access-to-your-organizations-repositories/managing-outside-collaborators/adding-outside-collaborators-to-repositories-in-your-organization>

Other products are named from general knowledge, only to say what users of
such products expect.

