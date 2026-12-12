# Coverage: a closed multi-tenant SaaS with guests

The model is a business application in which each organisation is
closed, and a user who is a member of one organisation may be a guest of
others. Of its 49 rules, 38 are covered: 78%. With derived values, all 49
are decided: 100%. The closed boundary is proved for every actor, under
conditions on the application that are stated next to it.

The classes, and what the application may do before the rule is asked,
are set out in [the method](README.md).

## Scope

The model is a kind of application, not a product. The rules are those a
standard multi-tenant business application has, in the reading under
Sources.

In:

- The closed boundary: what an actor reaches in an organisation, from
  the records they hold in it, and the moves and copies between
  organisations.
- Members, their roles, their suspension; invitations; open and private
  projects, the people named on them, archiving, folders and content;
  comments; guests and their shares; sign-in settings; the allow-list of
  addresses; an organisation's standing; API keys; the vendor's support
  staff; the audit log; who reaches billing.

Left out, as business rules outside access:

- What billing charges, what a plan includes, and how a payment lapses.
  What a lapsed payment does to access is in (rule 38), and so is who
  reaches the billing details (rule 49).
- What the audit log records, and that it records every change. That
  nobody may change it is in (rule 48).
- Membership being made when an invitation is accepted, and a guest's
  access being made when something is shared. The application does those
  as consequences. Who may accept and who may share is in.
- What a screen shows, such as the seats left.
- Content carried by hand from one organisation into another: an actor
  with reach in both reads in one and writes in the other, as two
  separate messages. No access check sees what a person copies, so this
  is not a rule of access. The moves and copies the application makes
  are in (rules 3 and 4).
- Support staff acting as a named user. Where an application offers it,
  it builds the policy of that user for the session, so the access is the
  user's, under rules already listed; the conditions on support's entry
  are rules 46 and 47, and who grants it is rule 49. It is not a rule of
  its own.

## Sources

The reading taken:

- **Organisations.** Each organisation is closed. It shares nothing with
  another, and nothing of it is reached by an actor who holds no record
  in it.
- **Records.** An actor reaches an organisation through a record they
  hold there: a membership, a guest's access, a pending invitation
  addressed to them, or, for the vendor's support staff, a support grant
  the organisation has made.
- **Members.** A user is a member of at most one organisation, with one
  role: `owner`, `admin` or `member`. Owners and admins are the managers.
  Every member reads the organisation and its member list, and reads,
  writes and comments on its open projects. A private project is reached
  only by the members named on it, owners and admins included. Managers
  administer: settings, the audit log, invitations, people, shares,
  keys. Only an owner deletes the organisation, reaches its billing
  details, and grants support access.
- **Roles and suspension.** An owner gives any role. An admin gives
  `admin` or `member`, and changes the role only of an admin or a member.
  Nobody raises their own role. A guest's membership is given no role by a
  change of role. An owner removes, suspends and reinstates anyone; an
  admin anyone but an owner. A suspended member reaches nothing of the
  organisation, by any record. The last owner can neither leave, be
  removed, be suspended, nor be demoted. Members and guests may leave.
- **Projects.** A project is created open. A manager who reaches a project
  names people on it, makes it private, archives, unarchives or deletes
  it. An archived project's content is read-only. Documents and files sit
  in folders within a project, nested to any depth.
- **Guests.** A guest reaches only the projects or folders shared with
  them, as a viewer (read and comment) or an editor (also write documents
  and files), and nothing else of the organisation; what is shared on a
  folder reaches everything under it. A guest's access may expire. An
  organisation may bar guests altogether. A guest who is a member of no
  organisation becomes a member by accepting an invitation to a member's
  role.
- **Invitations.** Managers invite, offering a role they may give. An
  invitation is pending, accepted or revoked; only a pending one is
  accepted or revoked, and only by the person it was sent to, from a
  verified address. It expires. An organisation may limit invitations to a
  member's role to its email domain; a guest is from outside, and a
  guest's invitation is not held to it. A member joins only while a seat
  is free; a guest takes no seat. A user who is a member elsewhere joins
  only as a guest.
- **Sign-in, network and standing.** An organisation may require single
  sign-on of its members; guests sign in through their own organisation
  and are not held to it. An organisation may require two-factor of every
  person. An organisation may set an allow-list of network addresses,
  which holds for every request to it. An organisation whose payment has
  lapsed is read-only, apart from its billing details; access can still be
  taken away in it.
- **API keys.** Managers create keys of the organisation, in their own
  name, and revoke them. A key is its own credential: it is held to the
  allow-list, and not to the two sign-in settings. It does only what its
  scopes and its creator's reach both allow, in its own organisation,
  while it is active and not expired. It never changes how the
  organisation is run. Nobody reads a key's secret once it is made.
- **Support.** The vendor's support staff, under a support grant from the
  organisation and until it ends, read its configuration: the
  organisation, its settings, memberships, invitations and shares. They
  read no content, no audit log, no keys and no billing, and write
  nothing.
- **Moves and copies.** No entity moves to another organisation. A
  project is copied only within its own organisation.

## The facts

Each key is under its mark. A key with no mark is read from the message, a
key marked `@` from the stored facts, a key marked `%` from the derived
values, which the application passes with the facts about the entity, and
a key marked `$` from the system values, which the core fills for the
request and the application cannot pass.

| Key | Source | Meaning |
| --- | ------ | ------- |
| `cmd` | message | `load`, `save`, `remove`, or a named action: `accept`, `revoke`, `setRole`, `suspend`, `reinstate`, `setVisibility`, `archive`, `unarchive`, `copy` |
| `name` | message | The kind of entity |
| `part` | message | The part of the entity asked about: `secret`, for a key |
| `new_role` | message | The role a `setRole` asks for |
| `target_org` | message | The organisation a `copy` writes into |
| `folder` | message | The folder a guest acts under, as `folder: specs` |
| `@actor.id` | stored, on the record `actor` | The user's id |
| `$sign_in` | system, a fact of the request | How the person signed in: `sso` or `password` |
| `$two_factor` | system, a fact of the request | `true` when the person signed in with two-factor |
| `@actor.email_verified` | stored, on the record `actor` | `true` when the user's address is verified |
| `@actor.key` | stored, on the record `actor` | The API key's id, for a request made with a key |
| `@actor.key_state` | stored, on the record `actor` | The state of the key making the request: `active` or `revoked` |
| `$address` | system, a fact of the request; used only in `no_policy_tests_address_range` | The address the call came from |
| `@id` | stored, on the entity | The entity's id |
| `@org` | stored, on the entity | The organisation the entity is in |
| `@project` | stored, on the entity | The project a document, file, comment, share or project member is in; for a project, its own id, which the application passes |
| `@user` | stored, on the entity | The user a membership, a share or a project member is for |
| `@role` | stored, on the entity | A membership's role (`owner`, `admin`, `member`, `guest`); the role an invitation offers |
| `@author` | stored, on the entity | A comment's author |
| `@invitee` | stored, on the entity | The address an invitation was sent to |
| `@state` | stored, on the entity | An invitation's state: `pending`, `accepted` or `revoked` |
| `@creator` | stored, on the entity | The user who made an API key |
| `@key_state` | stored, on the entity | A key record's state: `active` or `revoked` |
| `@folder` | stored, on the entity | The folder a document or file is in; for a comment, the folder of the document or file it is on; the folder a share is of. A project has none. A share of a folder reaches what is directly in it by this field, and `%under_folder` is worked out from it |
| `@title`, `@text` | stored, on the entity | Fields the examples change; no pattern names them |
| `@org.` | written by the core | `true`: the record `org` was passed (`markRecord`) |
| `@org.sso` | stored, on the record `org` | `required` or `optional` |
| `@org.two_factor` | stored, on the record `org` | `required` or `optional` |
| `@org.standing` | stored, on the record `org` | `good` or `lapsed` |
| `@org.guests` | stored, on the record `org` | `allowed` or `barred` |
| `@project.` | written by the core | `true`: the record `project` was passed (`markRecord`) |
| `@project.visibility` | stored, on the record `project` | `open` or `private` |
| `@project.archived` | stored, on the record `project` | `true` or `false` |
| `%address_allowed` | derived | `true` when the organisation has no allow-list or the request's address is in one of its ranges; worked out from `$address` and the ranges stored on the organisation |
| `%org_changed` | derived | `false` when a save writes the `org` that is stored, or is a create; worked out from the stored entity and the entity to be written |
| `%place_changed` | derived | `false` when a save leaves as stored a project's `visibility` and `archived`, and the project and folder an entity is in; worked out from the stored entity and the entity to be written. On a create, which has nothing stored to change, it is `false` |
| `%last_owner` | derived | `false` unless the membership is the only owner's; worked out from the organisation's memberships |
| `%seat_free` | derived | `true` while the members are fewer than the seats bought; worked out from the organisation's memberships and its plan |
| `%invitee_in_domain` | derived | `true` when the organisation sets no email domain, or the invitation's `invitee` ends with it |
| `%invitation_current` | derived | `true` while the time of the check is before the invitation's expiry |
| `%guest_current` | derived | `true` while the actor's guest access in the entity's organisation has not expired, or has no expiry |
| `%support_current` | derived | `true` while the time of the check is before the end of the support grant |
| `%key_current` | derived | `true` while the key making the request has not expired, or has no expiry |
| `%under_folder` | derived | `true` when the entity lies under the folder the message names, at any depth; worked out by following the stored links from the entity's `@folder` to its parent, and on up. For a comment, that is the folder of what it is on; a project lies in no folder, so for a project it is `false` |
| `%now`, `@expires_at` | theorem only | The time of a check and a stored expiry, in `no_policy_checks_expiry` |
| `%seats_used`, `@org.seats_bought` | theorem only | Two counts, in `no_policy_checks_seats` |

A stored yes or no is a boolean, and so is each derived value and
`$two_factor`. The other values are strings.

The analysis takes the core to fill three system values, the facts about
the request that the system establishes when it authenticates the call:

- `$sign_in`: how the person signed in;
- `$two_factor`: whether they signed in with a second factor;
- `$address`: the address the call came from.

Each was a field of the record `actor` before, as `@actor.sign_in` was. None
is stored about the actor: each is true of one request, and the application
does not state it. The facts that a record stores about the actor stay under
`@actor.`: the user's id, whether the user's address is verified, and for a
request made with a key, the key's id and its stored state. The key's id is
the id of the record that acts, as `@actor.id` is for a user, and its state
is stored on the key. Which kind of credential made the call, a person's
sign-in or a key, is not a key of any pattern: it picks which policy is
built, `policyOf` for a person and `keyPolicy` for a key. So the analysis
takes no system value for it, and the core fills no other system value that
a policy here tests. A request made with a key has neither sign-in value, as
a key is held to neither sign-in setting.

The application passes three named records, each under a name of its own:

- `actor`: the stored fields of the user, or for a request made with a
  key, of the key. The sender writes none of them. With the system values,
  it is the whole of the actor query.
- `org`: the stored record of the organisation the entity is in, with
  every entity. For a written entity, it is the record of the organisation
  the written entity names.
- `project`: the stored record of the project an entity of content is in,
  with every document, file, comment, share and project member. For a
  project, the application itself passes the project's id as `@project`,
  with the project's own `visibility` and `archived` as the record
  `project`: on the written side of an update, as it would be written. The
  sender does not write `@project` on a project. A policy cannot check
  that a field is the entity's own id (rule 24).

The core writes, with each record passed with the entity, the key that
says it was passed: `@org.: true` and `@project.: true` (`markRecord`).

A record that an exclusion tests has to be passed with every entity,
empty where the entity has none, as a record not passed counts as left
out, and a pair of an exclusion that tests one of its fields counts as
met. Here there is no such record. The exclusions test `part`, a key of
the message; `cmd` and `name`; `@role` of an invitation, which every
invitation has; and `@org`, a field of the entity, which every entity
has. `testedRecords` lists the records the exclusions test, and is empty;
`excludedRecords_tested` checks it against `Policy.excludedRecords` of
every policy that a case or a theorem of the file uses (`policies`). No
exclusion of those tests a derived value or a system value either
(`exclusions_test_no_value`). So for each of them the entity check is the
policy as written, whatever is passed or left out
(`allowsEntity_iff_allows_of_mem`, from
`Policy.allowsEntity_iff_allows_of_passed`). One policy is outside the
list by design: the one written under rule 35 to show an exclusion that
tests a system value.

Every check passes `org` all the same, and every check of content passes
`project`, as grants test them. Every field of `org` and `project` that a
pattern tests is tested in a grant, and so is every system value, so a
record or a system value that is missing takes grants away and gives
none. It does not take away every grant:

- With `org` left out, every write is refused, as it asks for
  `@org.standing: good`, and so is every guest's pattern and a guest's
  invitation, which ask for `@org.guests: allowed`. The sign-in gate asks
  for the organisation's setting or the actor's own sign-in, so it loses
  only the first. A person whose own sign-in is by single sign-on with
  two-factor still reads, and still ends access as a member, as `carol`
  reads `roadmap`. That is safe: such a sign-in meets every setting. An
  API key's reads through its creator's membership test no field of
  `org`, as the model holds a key to neither sign-in setting. The answers
  are the same with `org` passed with no fields, and a write is refused
  too with `org` passed without `standing`, which is then absent, not
  left out. The file shows each, under rules 34 and 38.
- With `project` left out, a member reaches no content, as each scope of
  a member asks for `@project.visibility`, and every write of content is
  refused, as it asks for `@project.archived: false`. A guest still reads
  what is shared, by `@project` or `@folder`. That is safe: a share
  reaches its content whatever the project's visibility.
- The record `actor` is never left out. A field it lacks is absent, and
  the grants that ask for it are taken away: a verified address, the
  state of a key.
- With a system value not filled, the grants that ask for it are taken
  away: the actor's own sign-in, so that the organisation's settings
  alone decide the gate. In an exclusion such a value would count as met,
  but no exclusion here tests one. The file shows the grant under rules
  35 and 36. Under rule 35 it also shows a sign-in rule written as an
  exclusion, which no policy of the analysis has: with `$sign_in` not
  filled, the exclusion applies and the request is refused.

The application passes `org` and `project` with a value for each field
the patterns test, and each yes or no as `true` or `false`.

A list checks each entity it returns as the load of that entity
(`Policy.visible`): with the message that asks to load one entity of that
kind, and not with the message that asked for the list. Each list of the
file is checked so: memberships with the message that loads one
membership, documents with the message that loads one document, files
with the message that loads one file, and the documents under a folder
with the message that loads one document and names the folder the guest
acts under (`underSpecs`). The message of a load is the one the actor
would send to load that one entity, so it keeps what the sender names of
what they act under, as the folder is here. With a load that names no
folder, the guest is shown only what lies directly in the folder shared.

With marks, the four sources cannot clash. A membership's `@user` and the
actor's `@actor.id` are two keys. So are a key record's `@key_state` and
the requesting key's `@actor.key_state`, the entity's own `@org` and the
fields `@org.sso` and the rest of the record `org`, and the entity's own
`@project` and the fields of the record `project`. A field name has no
`.`, so no field of an entity is read as a field of a record. The order in
which the facts are passed decides nothing.

## The policy of an actor

`policyOf` goes record by record through what the actor holds. Each
record gives the patterns of its kind, from the model's fixed tables, with
its own values written in. A record may also take away.

| Record | What it gives | What it takes away |
| ------ | ------------- | ------------------ |
| Membership (organisation, role, state, private projects named on) | While `active`: the patterns of every member; the content of the open projects (`@project.visibility: open`) and of each private project named (`@project` and `@project.visibility: private`); for a manager, the managing of those same projects; the role's rows of the tables `offers`, `removes`, `changes`; for an owner, `ownerOnly`. While `suspended`: nothing | Accepting a member's role (`@role`), anywhere. While `suspended`, also all of its organisation (`@org`) |
| Guest's access (organisation, shares) | For each share of a project (`@project`) or a folder (`@folder`, and `folder` with `%under_folder: true`, each with the `@project` the folder is in), reading and commenting (`viewer`) or also writing documents and files (`editor`); leaving; each with `%guest_current: true` and `@org.guests: allowed` | Nothing |
| Pending invitation (organisation, id) | Accepting that invitation with its `@id` and the actor's address as `@invitee`, while `@state: pending`, with `%invitation_current: true` and `@actor.email_verified: true`; for a member's role also `%seat_free: true`; for a guest's role `@org.guests: allowed`; reading it | Nothing |
| Support grant (organisation) | Reading the organisation, settings, memberships, invitations and shares, with `%support_current: true` | Nothing |

Every write asks for `@org.standing: good`, apart from an owner's save of
the billing details and the commands that take access away. Every save asks
for `%org_changed: false` and `%place_changed: false`. Every write of
content asks for `@project.archived: false`. Each pattern of a person's
record is put with the sign-in it requires (`Record.gate`): for a member,
`@org.sso: optional` or `$sign_in: sso`, and `@org.two_factor: optional` or
`$two_factor: true`; for anyone else, the second. Then each pattern is
stamped with the record's organisation (`@org`) and `%address_allowed: true`
(`inOrg`). The parts are merged, and `part: secret` (`everywhere`) and what
every record takes away are excluded from the whole.

An API key's policy is `Policy.both` of two policies. One is its scopes,
put in its organisation with `@actor.key_state: active` and
`%key_current: true`, apart from `keyNever`: saving or removing the
organisation, its settings, memberships, invitations, shares, project
members, keys, support grants, billing or audit log. `keyNever` tests only
`cmd` and `name`; that is enough because every pattern of the creator's
reach names its kind, so a query without `name` is refused there. The
other is the creator's reach, built afresh by the same function without
sign-in (`reach false`).

The builder never looks at the entity checked, compares two values, counts,
or reads a clock. The records are found by the actor's id, or for an
invitation by the actor's address, and the invitation's pattern writes that
address again as `@invitee`. The membership's state and role, and the
share's level, pick rows of fixed tables. The people named on a private
project are stored one to a record, each a `projectMember` that names one
person. A listing that names the actor is a record the actor holds, as
ruled: the application finds the ones that name the actor, and the actor's
membership lists the private projects they name (`Record.member`), each of
which gives its patterns. A share of a folder writes the folder's id as the
value of `@folder`, for what lies directly in the folder, and as the value
of `folder`, with `%under_folder: true`, for what lies deeper. Each of the
two also asks, as `@project`, for the project the folder is in, which the
share's record names. A policy cannot check that the folder an entity names
is in the project it names, as no policy relates two keys
(`Policy.no_policy_relates_two_keys`). With the project written in, a guest
who edits a folder cannot write a document that names the folder and another
project, and a document of another project that names the folder is not
reached through the share. No id is part of a key.

Every key each policy names is one a policy may name, and each pattern
gives each key once. The file proves of the policy of each actor of the
world, and of each key's policy it uses, that it can be defined
(`Policy.Definable`).

### What a fact left out does

A grant asks for every fact it depends on at its safe value, so a fact
left out, or given a value the model does not know, refuses. This holds of
the derived values: each is tested by a grant alone, so one that is left
out gives nothing, and the file shows it for each derived value. One fact
is tested only by an exclusion, where a fact that is absent allows:
`part`, a key of the message. The message is never left out, so the pair
is not met when `part` is absent, as when the whole entity is asked for.
That is safe only because a load of the whole key record never returns
the secret. No exclusion tests a named record or a system value, so a
record that is not passed, or a system value that is not filled, makes
no exclusion apply, and only takes grants away.

### The closed boundary, as proved

Every pattern the builder gives is stamped with the organisation of the
record that gave it, under `@org`, a stored key that no message can
state. These hold for every actor (`holdings`), with or without sign-in
(`reach signIn holdings`, of which `policyOf` is `reach true`):

- `org_of_allows_reach`: if no record's organisation is `*`, and the
  reach allows a query, then the query's `@org` is the organisation of one
  of the actor's records. This holds for every query.
- `entity_org_of_allowsEntity`: if no record's organisation is `*`, the
  actor query gives no `@org`, and the reach allows an entity, then the
  entity's `@org` is the organisation of one of the actor's records,
  whatever the message holds. `update_orgs_of_allowsOperation` says the
  same of the stored and the written entity of an update.
- `allows_records_in_of_allows_reach`: if no record's organisation is
  `*`, a query's `@org` is a given organisation, and the reach allows it,
  then the reach built from the actor's records in that organisation alone
  allows it. A record elsewhere gives nothing here. The converse is not
  claimed: a membership elsewhere takes away a member's invitation here
  (rule 20).
- `entity_org_of_allowsEntity_key`: if the key's organisation is not `*`,
  no organisation of its creator's records is `*`, and the actor query
  gives no `@org`, then what the key's policy allows is in the key's
  organisation, and in one of its creator's.

The theorems assume only what their hypotheses say. Every answer of the
model, the boundary included, also rests on these, which the application
keeps:

- **The actor query is the system values and the record `actor`, and
  nothing else.** Its keys are `$` keys, which the core fills, and
  `@actor.` keys, so it gives no `@org`. That is a hypothesis of the
  entity theorems. A message gives none either: a key with a mark is never
  read from it (`Policy.allowsEntity_congr_message`).
- **No value written from a record into a pattern is `*`.** A pattern
  reads `*` as the star, which takes any value. An organisation id `*`
  would reach every organisation, and that one is a hypothesis of every
  boundary theorem. A user id `*` would edit every comment and remove
  every membership, an address `*` would accept any invitation, a folder
  id or a project id `*` would reach every folder or project. The
  application gives ids and addresses that are never `*`: see
  [Escaping the star](../../README.md#escaping-the-star).
- **The names the check tests meet its seven conditions** (`WellNamed`).
  The check tests every name the calling code passes. Each field of an
  entity has a field name, with no `.`, so a field a sender writes on an
  entity cannot be read as `@org.guests` or `@project.archived`. The
  records `org` and `project` are looked up in the store, each is passed
  under a field name and once, and no record passed with the entity is
  named `actor`. Each field of the actor's record and of each record has
  a field name, and each derived value's name is a name by the grammar.
  Where a name breaks one of these conditions, the check gives an error
  that names it, and no answer (`Policy.check`, `NameError`). The check
  does not test the names of the system values, which the core fills.
  The file checks the seven conditions for every name the analysis
  passes, taken together: the fields of the actor's record, the fields of
  an entity, both records with their fields, and the derived values. It
  shows the check answering on facts passed by name, and giving an error
  for a field of an entity named `org.guests`.
- **For a project, `@project` is the project's own id, passed by the
  application.** The sender does not write `@project` on a project. A
  policy cannot check that a field is the entity's own id, as no policy
  relates two keys (`Policy.no_policy_relates_two_keys`). Were the sender
  to write it, `carol`, named on the private project `secret`, could
  create a project `p9` with `@project: secret` and
  `@project.visibility: private`, which matches her scope of `secret`;
  the file shows the check allowing it.
- **The derived values are worked out rightly, for each check.** An
  update is two checks, and each side carries its own. `%under_folder` is
  about the folder the message names, and no other.

The theorems are about the `@org` passed. A wrong `@org`, or a derived
value worked out wrongly, is outside them.

## Rules

### The closed organisation

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 1 | Nothing of an organisation is reachable by an actor who holds no record in it | Covered | Every pattern names the organisation of its record under `@org`; proved for every actor (`entity_org_of_allowsEntity`) |
| 2 | A member of one organisation who is a guest of another has in the second at most a guest's reach | Covered | Proved for every actor (`allows_records_in_of_allows_reach`) |
| 3 | An update never moves an entity to another organisation | Derived value | `%org_changed: false` in every save |
| 4 | A manager copies a project they reach, and only within its organisation | Covered | `copy` with the message's `target_org` written as the record's own organisation, in the scopes the manager reaches |

### The organisation, its members and their roles

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 5 | Every member reads the organisation's profile and its list of members; a guest does not | Covered | Grant of every member |
| 6 | Managers administer the organisation: they read and change the settings, and read the audit log, invitations, shares and keys; members do not | Covered | The managers' rows of `roleTable` |
| 7 | Roles change only by the table: an owner changes `owner`, `admin` or `member` to any of them; an admin changes `admin` or `member` to either; a member changes none. So nobody raises their own role, and a guest's membership is given no role | Covered | `setRole` with the stored `@role` and the message's `new_role` from the table `changes`, which has no `guest` and nothing above the actor's role |
| 8 | The last owner can neither leave, be removed, be suspended, nor lose the role | Derived value | `%last_owner: false` in every pattern that removes, suspends or changes a membership |
| 9 | A member or a guest may leave the organisation | Covered | `remove` of a membership with `@user` written as the actor |
| 10 | An owner removes anyone; an admin removes admins, members and guests, and no owner | Covered | `remove` with `@role` from the table `removes` |
| 11 | An owner suspends and reinstates anyone; an admin anyone but an owner | Covered | `suspend` and `reinstate` with `@role` from the table `removes` |
| 12 | A suspended member reaches nothing of the organisation, by any record | Covered | The suspended membership takes away its organisation (`@org`), around the whole reach |

### Invitations

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 13 | Managers invite, offering only a role they may give | Covered | `save` of a pending invitation with `@role` from `offers`, or `guest` |
| 14 | An invitation is accepted only by the person it was sent to | Covered | The invitation's `@id` and the actor's address as `@invitee`, from the invitation record |
| 15 | An invitation is accepted only from a verified address | Covered | `@actor.email_verified: true` |
| 16 | Only a pending invitation is accepted or revoked; managers revoke it | Covered | `@state: pending` in `accept` and `revoke` |
| 17 | An invitation expires | Derived value | `%invitation_current: true` |
| 18 | An organisation that limits invitations to its email domain sends a member's invitation to no other; a guest's is not held to it | Derived value | `%invitee_in_domain: true`, in the patterns of a member's role only |
| 19 | A member joins only while a seat is free; a guest takes no seat | Derived value | `%seat_free: true`, in the patterns of a member's role only |
| 20 | A member of one organisation joins another only as a guest; a guest who is a member of none may join as a member | Covered | A limit of one: every membership takes away accepting a member's role (`@role`) |

### Projects and their content

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 21 | Every member reads, writes and comments on the open projects, and creates projects, open | Covered | Grants with `@project.visibility: open` |
| 22 | A private project is reached only by the members named on it, owners included | Covered | Grants with `@project` and `@project.visibility: private`, for each project named |
| 23 | A manager who reaches a project names people on it, and removes them | Covered | `save` and `remove` of a project member, in the manager's scopes |
| 24 | Only a manager who reaches a project makes it private or open, archives, unarchives or deletes it; a project is created open | Covered | `setVisibility`, `archive`, `unarchive` and `remove` in the manager's scopes; a member's save of a new project matches only `@project.visibility: open`. Rests on the application passing a project's own id as `@project` |
| 25 | An ordinary save changes neither a project's visibility or archived state, nor the project or folder an entity is in | Derived value | `%place_changed: false` in every save |
| 26 | An archived project's content is read-only | Covered | `@project.archived: false` in every write of content |
| 27 | Access to a folder reaches all that is under it, to any depth | Derived value | Below the shared folder, the message names the folder acted under (`folder`), and `%under_folder: true` says the entity lies under it |
| 28 | Only its author edits or deletes a comment, member or guest | Covered | `@author` written as the actor, in every reading scope |
| 29 | Managers remove any comment in the projects they reach, while the project is not archived | Covered | `remove` of a comment, in the manager's scopes, with `@project.archived: false` |

### Guests

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 30 | A guest reaches only the projects and folders shared with them, and what is in them, and nothing else of the organisation | Covered | Grants written for each share: a share of a project by the stored `@project`, and of a folder, for what is directly in it, by the stored `@folder` with the `@project` the folder is in. How far below the folder it reaches is rule 27 |
| 31 | A guest who views reads and comments; a guest who edits also writes documents and files; a guest saves no project | Covered | The level of the share picks the grants |
| 32 | A guest's access expires | Derived value | `%guest_current: true` |
| 33 | Managers share a project or a folder they reach, and end the share | Covered | `save` and `remove` of a share in the manager's scopes; a folder's share is in its project |
| 34 | An organisation may bar guests altogether | Covered | `@org.guests: allowed` in every guest's pattern and guest's invitation |

### Sign-in, network and standing

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 35 | In an organisation that requires single sign-on, a member reaches it only signed in that way; a guest is not held to it | Covered | `@org.sso: optional` or `$sign_in: sso`, in a member's patterns |
| 36 | In an organisation that requires two-factor, a person reaches it only signed in with it | Covered | `@org.two_factor: optional` or `$two_factor: true`, in every person's patterns |
| 37 | An organisation's allow-list of network addresses holds for every request to it | Derived value | `%address_allowed: true` |
| 38 | An organisation whose payment has lapsed is read-only, apart from its billing details; removing, revoking, suspending, leaving and ending a support grant still go through | Covered | `@org.standing: good` in every write but the owner's save of billing and the commands that take access away |

### API keys

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 39 | Managers create active keys, in their own name, and revoke them; a save does not bring back a revoked key | Covered | `@creator` written as the actor and `@key_state: active` in the key's save |
| 40 | Nobody reads a key's secret once it is made | Covered | `part: secret`, excluded everywhere |
| 41 | A key does only what its scopes and its creator's reach both allow; a key whose creator has left does nothing | Covered | `Policy.both`, with the creator's reach built afresh |
| 42 | A key never changes how the organisation is run: it saves or removes no settings, people, invitations, shares, project members, keys, support grants, billing or audit log, and makes no named change. It may read what its scopes and its creator allow | Covered | `keyNever`, excluded from the key's scopes, which hold no named action |
| 43 | A key acts only in its own organisation, wherever its creator is a guest | Covered | The scopes put in the key's organisation; proved (`entity_org_of_allowsEntity_key`) |
| 44 | A revoked key does nothing | Covered | `@actor.key_state: active` in every scope |
| 45 | A key expires | Derived value | `%key_current: true` |

### The vendor's support staff

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 46 | Support staff, under the organisation's grant, read its configuration (the organisation, settings, memberships, invitations, shares) and nothing else, and write nothing | Covered | The support grant record gives `load` of those kinds in its organisation |
| 47 | A support grant ends at the time the organisation set | Derived value | `%support_current: true` |

### The audit log and the owner

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 48 | Nobody changes or deletes an entry of the audit log, an owner included | Covered | No table has a row that saves or removes `audit`, and every grant names its kind (`alice_grants_only_read_audit`) |
| 49 | Only an owner deletes the organisation, reads or changes its billing details, or grants and ends support access | Covered | The rows of `ownerOnly` |

## Failings

**An update cannot hold a field to its value.** Rules 3 and 25. The stored
entity and the written entity are checked each on its own
(`Policy.AllowsOperation.update_mix`), and the rule cannot relate a field as
stored to the same field as written (`Policy.no_policy_relates_two_keys`).

- Across organisations: an actor who may write in two organisations, as
  `bob` may as an admin of `acme` and a guest editor in `globex`, may
  rewrite a document of the one as a document of the other. The boundary
  theorem still holds: both are in organisations `bob` holds a record in.
- Within one: a member named on a private project may save it in the
  private scope and in the open scope, so the stored side matches one and
  the written side the other. With a plain save, `carol` opens `secret`,
  hides a project she is named on, and moves a document out of `secret`
  into `roadmap`. A fixed set of values does not help: the two sides are
  each allowed, by different patterns.

The way round: the application works out which fields the save changes,
and passes `%org_changed` and `%place_changed` with each side; every save
asks for `false`. The named changes (copying, changing the visibility,
archiving) are messages of their own, checked against the stored entity,
and need neither value.

**No clock.** Rules 17, 32, 45 and 47. Whether a time is before an expiry
is an order between two numbers, which no policy decides
(`no_policy_checks_expiry`, from `Policy.no_policy_orders_two_numbers`). The
way round: the application works out `%invitation_current`,
`%guest_current`, `%key_current` and `%support_current`, and each grant
asks for `true`.

**No count.** Rules 8 and 19. The last owner and a free seat each need a
count of memberships, which no fact stored on one entity holds, and a
comparison with a limit (`no_policy_checks_seats`). The way round:
`%last_owner` and `%seat_free`, asked for in the grants. A limit of one is
not a count: a user's single membership is said by the membership record,
which takes away a second (rule 20).

**No part of a text.** Rules 18 and 37. An email domain is the end of an
address (`no_policy_tests_email_domain`, from
`Policy.no_policy_tests_property`), and a network range is the start of
one (`no_policy_tests_address_range`, from `Policy.no_policy_tests_prefix`).
The way round: `%invitee_in_domain` and `%address_allowed`.

**A key holds no list.** Rule 27. The folders an entity lies under are a
chain of stored links from the folder it is in, up through each parent:
a list reached from the entity. A key has one value and holds no data, so
neither the chain nor its members are facts, and no key may carry a
folder's id. What lies directly in a folder is a stored fact, the entity's
own `@folder`, and needs nothing worked out (rule 30). The way round, for
what lies deeper: the message names the folder the guest acts under
(`folder`), the share's patterns ask for that folder, and the application
works out `%under_folder`, whether the entity lies under the folder named.
A guest who names a folder not shared with them is refused, and so is one
who names a shared folder for an entity outside it.

No rule is left not covered. Each failing has a derived value the
application can work out from data alone, and none of those values is the
answer itself.

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1, 2, 4 to 7, 9 to 16, 20 to 24, 26, 28 to 31, 33 to 36, 38 to 44, 46, 48, 49 | 38 |
| Derived value | 3, 8, 17, 18, 19, 25, 27, 32, 37, 45, 47 | 11 |
| Not covered | none | 0 |

A rule is classed by its own condition, as ruled. Every save also asks
for `%org_changed: false` and `%place_changed: false`, every pattern of
an organisation for `%address_allowed: true`, and every guest's pattern
for `%guest_current: true`. Those are rules 3, 25, 37 and 32, in that
order. A rule such as 21 or 31, whose own condition is decided from the
message and stored facts, is covered all the same.

38 of 49 rules are covered: 38 / 49 = 0.776, so 78%. With derived values,
38 + 11 = 49 of 49: 100%.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.Saas
```

The build fails if any example is wrong. The theorems use no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

The Lean is
[`SenecaAccess/Coverage/Saas.lean`](../../SenecaAccess/Coverage/Saas.lean).
