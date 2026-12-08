# Coverage: a closed multi-tenant SaaS with guests

The model is a business application in which each organisation is
closed, and a user who is a member of one organisation may be a guest of
others. Of its 49 rules, 39 are covered: 80%. With computed facts, all 49
are decided: 100%. The closed boundary is proved for every actor, under
conditions on the application that are stated next to it.

The classes, and what the application may do before the rule is asked,
are set out in [the method](README.md).

This analysis was made on [the earlier method](README.md#the-earlier-method),
before a key said which source it reads, and is to be redone. Until it is,
the keys of its facts have no marks, a list is passed as one fact for each
member with the member named in the key, and what the method now calls a
derived value is called a computed fact here.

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

| Key | From | Meaning |
| --- | ---- | ------- |
| `cmd` | context | `load`, `save`, `remove`, or a named action: `accept`, `revoke`, `setRole`, `suspend`, `reinstate`, `setVisibility`, `archive`, `unarchive`, `copy` |
| `name` | context | The kind of entity |
| `part` | context | The part of the entity asked about: `secret`, for a key |
| `newRole` | context | The role a `setRole` gives |
| `targetOrg` | context | The organisation a `copy` writes into |
| `addressAllowed` | context, computed | `yes` when the request's address is in the organisation's list, or it has none |
| `orgChanged` | context, computed | `no` when a save writes the `org` that is stored, or is a create |
| `placeChanged` | context, computed | `no` when a save leaves as stored a project's `visibility` and `archived`, and the project and folders an entity is in |
| `lastOwner` | context, computed | `no` unless the membership is the only owner's |
| `seatFree` | context, computed | `yes` while the members are fewer than the seats bought |
| `inviteeInDomain` | context, computed | `yes` when the invitee's address is in the organisation's domain, or it sets none |
| `invitationCurrent` | context, computed | `yes` while the invitation has not expired |
| `guestCurrent` | context, computed | `yes` while the actor's guest access in the entity's organisation has not expired |
| `supportCurrent` | context, computed | `yes` while the support grant has not ended |
| `keyCurrent` | context, computed | `yes` while the key has not expired |
| `actor` | actor | The user's id |
| `signIn` | actor | How the person signed in: `sso` or `password` |
| `twoFactor` | actor | `yes` when the person signed in with two-factor |
| `emailVerified` | actor | `yes` when the user's address is verified, stored on the user |
| `key` | actor | The API key's id, for a request made with a key |
| `keyState` | actor; entity | The key's stored state, `active` or `revoked`: of the key making the request, or of a key record |
| `org` | the organisation | The organisation the entity is in |
| `orgSso` | the organisation | `required` or `optional` |
| `orgTwoFactor` | the organisation | `required` or `optional` |
| `orgStanding` | the organisation | `good` or `lapsed` |
| `orgGuests` | the organisation | `allowed` or `barred` |
| `visibility` | the project | `open` or `private` |
| `archived` | the project | `yes` or `no` |
| `under_<folder>` | the folders | `yes`, one for each folder the entity is under, following the stored links from folder to parent |
| `id` | entity | The entity's id |
| `project` | entity | The project a document, file, comment, share or project member is in; a project's own id |
| `user` | entity | The user a membership, a share or a project member is for |
| `role` | entity | A membership's role (`owner`, `admin`, `member`, `guest`); the role an invitation offers |
| `author` | entity | A comment's author |
| `invitee` | entity | The address an invitation was sent to |
| `state` | entity | An invitation's state: `pending`, `accepted` or `revoked` |
| `creator` | entity | The user who made an API key |
| `folder`, `title`, `text` | entity | Fields the examples carry or change; no pattern names them |
| `now`, `expiresAt` | theorem only | Two times, in `no_policy_checks_expiry` |
| `seatsUsed`, `seatsBought` | theorem only | Two counts, in `no_policy_checks_seats` |
| `address` | theorem only | A request's address, in `no_policy_tests_address_range` |

The three queries use different keys. A membership's `user` is an entity
key, and the actor's id is `actor`, so that one does not hide the other
when the query is gathered. The entity is given with the organisation's
stored settings first, then the facts stored on its project and folders,
then its own fields.

## The policy of an actor

`policyOf` goes record by record through what the actor holds. Each
record gives the patterns of its kind, from the model's fixed tables, with
its own values written in. A record may also take away.

| Record | What it gives | What it takes away |
| ------ | ------------- | ------------------ |
| Membership (organisation, role, state, private projects named on) | While `active`: the patterns of every member; the content of the open projects (`visibility: open`) and of each private project named (`project` and `visibility: private`); for a manager, the managing of those same projects; the role's rows of the tables `offers`, `removes`, `changes`; for an owner, `ownerOnly`. While `suspended`: nothing | Accepting a member's role, anywhere. While `suspended`, also all of its organisation (`org`) |
| Guest's access (organisation, shares) | For each share of a project (`project`) or a folder (`under_<folder>: yes`), reading and commenting (`viewer`) or also writing documents and files (`editor`); leaving; each with `guestCurrent: yes` and `orgGuests: allowed` | Nothing |
| Pending invitation (organisation, id) | Accepting that invitation with its `id` and the actor's address as `invitee`, while `pending`, with `invitationCurrent: yes` and `emailVerified: yes`; for a member's role also `seatFree: yes`; for a guest's role `orgGuests: allowed`; reading it | Nothing |
| Support grant (organisation) | Reading the organisation, settings, memberships, invitations and shares, with `supportCurrent: yes` | Nothing |

Every write asks for `orgStanding: good`, apart from an owner's save of
the billing details and the commands that take access away. Every save
asks for `orgChanged: no` and `placeChanged: no`. Every write of content
asks for `archived: no`. Each pattern of a person's record is put with
the sign-in it requires (`Record.gate`): for a member, `orgSso: optional`
or `signIn: sso`, and `orgTwoFactor: optional` or `twoFactor: yes`; for
anyone else, the second. Then each pattern is stamped with the record's
organisation (`org`) and `addressAllowed: yes` (`inOrg`). The parts are
merged, and `part: secret` (`everywhere`) and what every record takes
away are excluded from the whole.

An API key's policy is `Policy.both` of two policies. One is its scopes,
put in its organisation with `keyState: active` and `keyCurrent: yes`,
apart from `keyNever`: saving or removing the organisation, its settings,
memberships, invitations, shares, project members, keys, support grants,
billing or audit log. `keyNever` tests only `cmd` and `name`; that is
enough because every pattern of the creator's reach names its kind, so a
query without `name` is refused there. The other is the creator's reach,
built afresh by the same function without sign-in (`reach false`).

The builder never looks at the entity checked, compares two values,
counts, or reads a clock. The records are found by the actor's id, or for
an invitation by the actor's address, and the invitation's pattern writes
that address again as `invitee`. The membership's state and role, and the
share's level, pick rows of fixed tables.

### What a fact left out does

A grant asks for every fact it depends on at its safe value, so a fact
left out, or given a value the model does not know, refuses. One fact is
tested only by an exclusion, where a fact left out allows: `part`. It is
absent when the whole entity is asked for, and that is safe only because
a load of the whole key record never returns the secret.

### The closed boundary, as proved

Every pattern the builder gives is stamped with the organisation of the
record that gave it. These hold for every actor (`holdings`), with or
without sign-in (`reach signIn holdings`, of which `policyOf` is
`reach true`):

- `org_of_allows_reach`: if no record's organisation is `*`, and the
  reach allows a query, then the query's `org` is the organisation of one
  of the actor's records. This holds for every query.
- `entity_org_of_allowsEntity`: if no record's organisation is `*`, the
  context gives no `org`, the actor query gives no `org`, and the reach
  allows an entity, then the entity's `org` is the organisation of one of
  the actor's records. `update_orgs_of_allowsOperation` says the same of
  the stored and the written entity of an update.
- `allows_records_in_of_allows_reach`: if no record's organisation is
  `*`, a query's `org` is a given organisation, and the reach allows it,
  then the reach built from the actor's records in that organisation alone
  allows it. A record elsewhere gives nothing here. The converse is not
  claimed: a membership elsewhere takes away a member's invitation here
  (rule 20).
- `entity_org_of_allowsEntity_key`: if the key's organisation is not `*`,
  no organisation of its creator's records is `*`, and neither the
  context nor the actor query gives `org`, then what the key's policy
  allows is in the key's organisation, and in one of its creator's.

The theorems assume only what their hypotheses say. Every answer of the
model, the boundary included, also rests on these, which the application
keeps:

- **The context and the actor give no `org`, and are not built from
  fields a caller supplies.** `gather` takes the context's value first,
  then the actor's, so an `org` there would stand in for the entity's.
  This one is a hypothesis of the entity theorems.
- **No value written from a record into a pattern is `*`.** A pattern
  reads `*` as the star, which takes any value. An organisation id `*`
  would reach every organisation, and that one is a hypothesis of every
  boundary theorem. A user id `*` would edit every comment and remove
  every membership, an address `*` would accept any invitation, a folder
  key or a project id `*` would reach every folder or project. The
  application gives ids, addresses and keys that are never `*`: see
  [Escaping the star](../../README.md#escaping-the-star).
- **Every fact a pattern tests of the context or the actor is always
  given there.** `gather` takes the entity's value for a key the context
  and the actor leave out, and a written entity is supplied by the caller.
  So every computed fact is always in the context, and every actor fact
  (`signIn`, `twoFactor`, `emailVerified`, `keyState`) always in the
  actor.
- **The stored facts are given by the application, and a written entity
  cannot take their place.** The settings stored on the organisation, and
  the facts stored on the project and the folders, are passed as stored,
  before the entity's own fields, and a field the caller writes with one of
  their names is not taken. Otherwise a guest could write `orgGuests:
  allowed`, or `under_specs: yes`, onto an entity they create.

The theorems are about the `org` passed. A wrong `org`, or a computed fact
worked out wrongly, is outside them.

## Rules

### The closed organisation

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 1 | Nothing of an organisation is reachable by an actor who holds no record in it | Covered | Every pattern names the organisation of its record; proved for every actor (`entity_org_of_allowsEntity`) |
| 2 | A member of one organisation who is a guest of another has in the second at most a guest's reach | Covered | Proved for every actor (`allows_records_in_of_allows_reach`) |
| 3 | An update never moves an entity to another organisation | Computed fact | `orgChanged: no` in every save |
| 4 | A manager copies a project they reach, and only within its organisation | Covered | `copy` with `targetOrg` written as the record's own organisation, in the scopes the manager reaches |

### The organisation, its members and their roles

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 5 | Every member reads the organisation's profile and its list of members; a guest does not | Covered | Grant of every member |
| 6 | Managers administer the organisation: they read and change the settings, and read the audit log, invitations, shares and keys; members do not | Covered | The managers' rows of `roleTable` |
| 7 | Roles change only by the table: an owner changes `owner`, `admin` or `member` to any of them; an admin changes `admin` or `member` to either; a member changes none. So nobody raises their own role, and a guest's membership is given no role | Covered | `setRole` with `role` and `newRole` from the table `changes`, which has no `guest` and nothing above the actor's role |
| 8 | The last owner can neither leave, be removed, be suspended, nor lose the role | Computed fact | `lastOwner: no` in every pattern that removes, suspends or changes a membership |
| 9 | A member or a guest may leave the organisation | Covered | `remove` of a membership with `user` written as the actor |
| 10 | An owner removes anyone; an admin removes admins, members and guests, and no owner | Covered | `remove` with `role` from the table `removes` |
| 11 | An owner suspends and reinstates anyone; an admin anyone but an owner | Covered | `suspend` and `reinstate` with `role` from the table `removes` |
| 12 | A suspended member reaches nothing of the organisation, by any record | Covered | The suspended membership takes away its organisation, around the whole reach |

### Invitations

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 13 | Managers invite, offering only a role they may give | Covered | `save` of a pending invitation with `role` from `offers`, or `guest` |
| 14 | An invitation is accepted only by the person it was sent to | Covered | The invitation's `id` and the actor's address as `invitee`, from the invitation record |
| 15 | An invitation is accepted only from a verified address | Covered | `emailVerified: yes` |
| 16 | Only a pending invitation is accepted or revoked; managers revoke it | Covered | `state: pending` in `accept` and `revoke` |
| 17 | An invitation expires | Computed fact | `invitationCurrent` |
| 18 | An organisation that limits invitations to its email domain sends a member's invitation to no other; a guest's is not held to it | Computed fact | `inviteeInDomain`, in the patterns of a member's role only |
| 19 | A member joins only while a seat is free; a guest takes no seat | Computed fact | `seatFree`, in the patterns of a member's role only |
| 20 | A member of one organisation joins another only as a guest; a guest who is a member of none may join as a member | Covered | A limit of one: every membership takes away accepting a member's role |

### Projects and their content

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 21 | Every member reads, writes and comments on the open projects, and creates projects, open | Covered | Grants with `visibility: open` |
| 22 | A private project is reached only by the members named on it, owners included | Covered | Grants with `project` and `visibility: private`, for each project named |
| 23 | A manager who reaches a project names people on it, and removes them | Covered | `save` and `remove` of a project member, in the manager's scopes |
| 24 | Only a manager who reaches a project makes it private or open, archives, unarchives or deletes it; a project is created open | Covered | `setVisibility`, `archive`, `unarchive` and `remove` in the manager's scopes; a member's save of a new project matches only `visibility: open` |
| 25 | An ordinary save changes neither a project's visibility or archived state, nor the project or folder an entity is in | Computed fact | `placeChanged: no` in every save |
| 26 | An archived project's content is read-only | Covered | `archived: no` in every write of content |
| 27 | Access to a folder reaches all that is under it, to any depth | Covered | `under_<folder>: yes`, which the application gathers by following the stored links from the entity's folder up through each parent |
| 28 | Only its author edits or deletes a comment, member or guest | Covered | `author` written as the actor, in every reading scope |
| 29 | Managers remove any comment in the projects they reach, while the project is not archived | Covered | `remove` of a comment, in the manager's scopes, with `archived: no` |

### Guests

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 30 | A guest reaches only the projects and folders shared with them, and what is in them, and nothing else of the organisation | Covered | Grants written for each share |
| 31 | A guest who views reads and comments; a guest who edits also writes documents and files; a guest saves no project | Covered | The level of the share picks the grants |
| 32 | A guest's access expires | Computed fact | `guestCurrent` |
| 33 | Managers share a project or a folder they reach, and end the share | Covered | `save` and `remove` of a share in the manager's scopes; a folder's share is in its project |
| 34 | An organisation may bar guests altogether | Covered | `orgGuests: allowed` in every guest's pattern and guest's invitation |

### Sign-in, network and standing

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 35 | In an organisation that requires single sign-on, a member reaches it only signed in that way; a guest is not held to it | Covered | `orgSso: optional` or `signIn: sso`, in a member's patterns |
| 36 | In an organisation that requires two-factor, a person reaches it only signed in with it | Covered | `orgTwoFactor: optional` or `twoFactor: yes`, in every person's patterns |
| 37 | An organisation's allow-list of network addresses holds for every request to it | Computed fact | `addressAllowed` |
| 38 | An organisation whose payment has lapsed is read-only, apart from its billing details; removing, revoking, suspending, leaving and ending a support grant still go through | Covered | `orgStanding: good` in every write but the owner's save of billing and the commands that take access away |

### API keys

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 39 | Managers create active keys, in their own name, and revoke them; a save does not bring back a revoked key | Covered | `creator` written as the actor and `keyState: active` in the key's save |
| 40 | Nobody reads a key's secret once it is made | Covered | `part: secret`, excluded everywhere |
| 41 | A key does only what its scopes and its creator's reach both allow; a key whose creator has left does nothing | Covered | `Policy.both`, with the creator's reach built afresh |
| 42 | A key never changes how the organisation is run: it saves or removes no settings, people, invitations, shares, project members, keys, support grants, billing or audit log, and makes no named change. It may read what its scopes and its creator allow | Covered | `keyNever`, excluded from the key's scopes, which hold no named action |
| 43 | A key acts only in its own organisation, wherever its creator is a guest | Covered | The scopes put in the key's organisation; proved (`entity_org_of_allowsEntity_key`) |
| 44 | A revoked key does nothing | Covered | `keyState: active` in every scope |
| 45 | A key expires | Computed fact | `keyCurrent` |

### The vendor's support staff

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 46 | Support staff, under the organisation's grant, read its configuration (the organisation, settings, memberships, invitations, shares) and nothing else, and write nothing | Covered | The support grant record gives `load` of those kinds in its organisation |
| 47 | A support grant ends at the time the organisation set | Computed fact | `supportCurrent` |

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
and passes `orgChanged` and `placeChanged`; every save asks for `no`. The
named changes (copying, changing the visibility, archiving) are messages
of their own, checked against the stored entity, and need neither fact.

**No clock.** Rules 17, 32, 45 and 47. Whether a time is before an expiry
is an order between two numbers, which no policy decides
(`no_policy_checks_expiry`, from `Policy.no_policy_orders_two_numbers`). The
way round: the application works out `invitationCurrent`, `guestCurrent`,
`keyCurrent` and `supportCurrent`, and each grant asks for `yes`.

**No count.** Rules 8 and 19. The last owner and a free seat each need a
count of memberships, which no fact stored on one entity holds, and a
comparison with a limit (`no_policy_checks_seats`). The way round:
`lastOwner` and `seatFree`, asked for in the grants. A limit of one is not
a count: a user's single membership is said by the membership record,
which takes away a second (rule 20).

**No part of a text.** Rules 18 and 37. An email domain is the end of an
address (`no_policy_tests_email_domain`, from
`Policy.no_policy_tests_property`), and a network range is the start of
one (`no_policy_tests_address_range`, from `Policy.no_policy_tests_prefix`).
The way round: `inviteeInDomain` and `addressAllowed`.

No rule is left not covered. Each failing has a fact the application can
work out from data alone, and none of those facts is the answer itself.

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1, 2, 4 to 7, 9 to 16, 20 to 24, 26 to 31, 33 to 36, 38 to 44, 46, 48, 49 | 39 |
| Computed fact | 3, 8, 17, 18, 19, 25, 32, 37, 45, 47 | 10 |
| Not covered | none | 0 |

39 of 49 rules are covered: 80%. With computed facts, 49 of 49: 100%.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.Saas
```

The build fails if any example is wrong. The theorems use no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

The Lean is
[`SenecaAccess/Coverage/Saas.lean`](../../SenecaAccess/Coverage/Saas.lean).
