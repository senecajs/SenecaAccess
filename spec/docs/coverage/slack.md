# Coverage: the permission model of Slack

The permission model of one Slack workspace, with its guests, Slack Connect
channels, apps, workflows and the Enterprise organisation above it, built
with the access rule as it stands. Of 70 rules, 64 are covered: 91%. With
computed facts, all 70 are decided: 100%.

The classes, and what the application may do before the rule is asked, are set out in [the method](README.md).

## Scope

In scope:

- **One workspace.** The roles: the Primary Owner, Workspace Owners,
  Workspace Admins, members, Multi-Channel Guests, Single-Channel Guests and
  deactivated accounts. Channel Managers, and an invited person who has not
  yet joined.
- **Channels.** Public and private channels, channels in several workspaces
  of an organisation, direct messages and group direct messages, membership
  of each, and the general channel. Creating, joining, adding and removing
  people, archiving and unarchiving, deleting, renaming, converting,
  setting the posting permission, restricting, and assigning managers. An
  archived channel closed to new activity.
- **Messages.** Reading, posting under a channel's posting permission,
  `@channel`, `@here` and `@everyone`, editing and deleting, bot messages.
- **Invitations.** Of members and of guests, with and without admin
  approval, and the 30 days an invitation lasts.
- **Guests.** What they reach, who adds them to channels, whom they write
  to, and an account that expires on a date.
- **Direct messages.** Within an organisation, with guests, and with people
  of other organisations, one to one and in groups. A direct message is
  outside channels: it is not archived, deleted or managed, and anyone in a
  group direct message names it.
- **Slack Connect.** The organisation that owns a shared channel, who sends
  and who approves an invitation, what an external organisation may do, who
  removes an organisation, and who removes an app from a shared channel.
- **Apps.** Installing under app approval, approving and restricting at the
  workspace and the organisation, who uses an app and where it is added, a
  bot acting within its scopes and its workspace's channels, a user token,
  and a workflow token with its borrowed visibility.
- **Workflows.** Who builds a workflow, who manages it, who uses and copies
  it, and a guest who runs one.
- **Enterprise organisation.** Org Owners, Org Admins and the Org Primary
  Owner and who changes those roles; an organisation policy that overrides
  a workspace setting unless the workspaces may edit it; removal from a
  workspace; deactivation at the organisation level. A person holds a role
  in each workspace of the organisation they are in, and holds each only
  there.

Each "who may" setting of a workspace is a set of boxes, one for each role
type: Workspace Owners, Workspace Admins, Full Members, Multi-Channel
Guests, Single-Channel Guests, and Org Owners and Org Admins together. A
setting is passed as one fact for each role type, as its boxes are. Where a
table marks a box "Available only if a Workspace Owner chooses", the box is
read as not ticked by default, in every table.

Left out, and why:

- **Billing and plan limits.** Not about access: which plan has guests, the
  number of Single-Channel Guests a paid member allows, invitation limits,
  the Billing page.
- **Limits on the size of a thing.** An invite link used by up to 400
  people, up to 100 Channel Managers, up to 250 organisations in a channel,
  up to 100 people named in a posting permission. Each is a count, decided
  as rule 33 is, with a computed fact. They are capacities, and are not
  listed one by one. The cap of nine people in a group direct message is
  used by rule 43.
- **System roles and custom roles** of Business+ and Enterprise plans
  (Channels Admin, Security Admin, Users Admin and others), and **Frontline
  Members**. Each is a role with a table of its own, built as the roles here
  are.
- **Unsending a message within 15 seconds.** It is an undo in the desktop
  app. Who may unsend is who may delete their own message (rule 36).
- **What is not access:** the warning shown before a mention in a channel of
  six or more, notifications, retention, exports, legal holds, huddles,
  canvases, profile fields, and what a screen shows.
- **Making a group direct message a private channel.**
  [Understand direct messages](https://slack.com/help/articles/212281468-Understand-direct-messages)
  names it, and does not say who may. The Lean allows no one.

### Where the pages are silent

Each point the pages read do not settle, and the answer the Lean gives.

- **A Channel Manager who is not in the channel.** The assignment holds all
  the same: they archive and rename the channel and add people to it.
  Reading and posting in a private channel still take being in it.
- **Adding people to a channel one is not in.** Owners and admins add
  people to any public channel of their workspace. Anyone else adds people
  only to a channel they are in or manage, and so does an owner or admin
  where the channel is private.
- **Inviting teammates to a shared channel one is not in.** Where an
  external organisation may post and invite, any of its accounts that is
  not a guest invites teammates, in the channel or not (rule 49).
- **An owner or admin and a private channel they are not in.** They neither
  delete nor rename it. They do not read it either (rules 15 and 22).
- **A Workspace Admin and an Org Owner.** A workspace's tables go by the
  workspace role of the account acted on, whatever its organisation role:
  an admin removes from the workspace, or changes the role of, a member who
  is an Org Owner. Deactivating the Org Primary Owner is refused to
  everyone (rule 68).
- **Bot messages in a shared channel.** Any full member in the channel
  deletes them, of whichever organisation (rule 38).
- **A workflow token's borrowed visibility.** The Tokens page says "as
  though the bot user is a member" and also "only grants visibility". Rule
  60 gives reading only.
- **Leaving a direct message, `@channel` in a group direct message, and an
  app in a direct message.** Each is decided as it is for a channel.

### Where the pages disagree

Each disagreement, and the reading taken.

- **Guests and `@channel`.** The table of
  [Permissions by role](https://slack.com/help/articles/201314026-Permissions-by-role-in-Slack)
  ticks `@channel` and `@here` for guests. The guest table of
  [Understand guest roles](https://slack.com/help/articles/202518103-Understand-guest-roles-in-Slack)
  marks them "only if a Workspace Owner chooses", and
  [Notify a channel or workspace](https://slack.com/help/articles/202009646-Notify-a-channel-or-workspace)
  and
  [Manage who can notify a channel or workspace](https://slack.com/help/articles/115004855143-Manage-who-can-notify-a-channel-or-workspace)
  speak of members. Read: not ticked for guests by default.
- **Private channels made by Multi-Channel Guests.**
  [Create a channel](https://slack.com/help/articles/201402297-Create-a-channel)
  says Multi-Channel Guests create private channels by default. The guest
  table marks it "only if a Workspace Owner chooses". Read as the mark is
  read throughout: not ticked by default.
- **Who changes the `@channel` setting.** The page on managing who can
  notify opens with "owners and admins can adjust" it, and then, under
  "Available permissions", says "Owners can choose who can use @channel and
  @here". Read: Workspace Owners only (rule 67).
- **Unarchiving.**
  [Adjust channel management permissions](https://slack.com/help/articles/115004988303-Adjust-channel-management-permissions)
  lists unarchiving among what members may do, if the workspace permits it,
  and names no default for that box. Read: owners, admins and members
  ticked, as for archiving.
- **Leaving a channel.** The guest table ticks leaving private channels for
  Multi-Channel Guests and leaves leaving public channels blank. Read as the
  table gives it.
- **Guests adding people to private channels.**
  [Limit channel invitations in an Enterprise organization](https://slack.com/help/articles/29661601203603-Limit-channel-invitations-in-an-Enterprise-organization)
  says any member, "but not guests", adds people to a private channel. The
  guest table ticks "Invite other members to a private channel" for
  Multi-Channel Guests. Read: the guest table, so a Multi-Channel Guest adds
  people to a private channel they are in (rule 17).
- **Members inviting guests.** The table of Permissions by role ticks
  "Send invites to new guests" for members. The guest roles page says
  Workspace Owners and Admins invite guests and members may only request.
  Read: the guest roles page (rule 11).
- **Building workflows.**
  [Guide to Slack Workflow Builder](https://slack.com/help/articles/360035692513-Guide-to-Slack-Workflow-Builder)
  says "anyone (except Frontline Members) can build a workflow", and at its
  foot "all Full Members can create workflows". The table of Permissions by
  role ticks building for members and not guests. Read: Full Members (rule
  62).
- **Group direct messages and the Grid guest rule.** The guest table's
  footnote says "On Grid, members must share workspace membership with a
  guest to start a DM with them". It does not name group direct messages;
  Slack calls them DMs. Read: the condition holds for group direct messages
  too (rule 40).

## Sources

Slack's help centre:

- [Permissions by role in Slack](https://slack.com/help/articles/201314026-Permissions-by-role-in-Slack):
  the roles' tables, deleting bot messages, using and building workflows,
  multi-workspace channels, the organisation tables, app approval at two
  levels.
- [Types of roles in Slack](https://slack.com/help/articles/360018112273-Types-of-roles-in-Slack):
  the roles, the Primary Owner, Channel Managers, invited members, the
  organisation roles.
- [Understand guest roles in Slack](https://slack.com/help/articles/202518103-Understand-guest-roles-in-Slack):
  what guests may do, who invites them, deactivation dates, who adds them to
  channels, a Single-Channel Guest's one channel, direct messages with
  guests, guests and workflows.
- [Understand the Primary Owner role](https://slack.com/help/articles/360038161033-Understand-the-Primary-Owner-role):
  deleting and transferring a workspace.
- [Change a member's role](https://slack.com/help/articles/218124397-Change-a-members-role):
  who promotes and demotes whom in a workspace and in the organisation,
  guests made members first, and a guest or member who belongs to one
  workspace or to several.
- [Deactivate a member's account](https://slack.com/help/articles/204475027-Deactivate-a-members-account):
  who deactivates whom, removal from a workspace in an Enterprise
  organisation, deactivation at the organisation level.
- [Invite new members to your workspace](https://slack.com/help/articles/201330256-Invite-new-members-to-your-workspace):
  who invites, the 30 days, invite links.
- [Require admin approval for invitations to Slack](https://slack.com/help/articles/115004854783-Require-admin-approval-for-invitations-to-Slack):
  the approval setting, guests always needing an owner or admin.
- [Understand Channel Managers in Slack](https://slack.com/help/articles/8328303095443-Understand-Channel-Managers-in-Slack):
  what a Channel Manager does, converting with a role that may create
  private channels, assigning managers, restricting archiving, adding
  people and external invitations.
- [Create a channel](https://slack.com/help/articles/201402297-Create-a-channel):
  who creates public and private channels.
- [Join a channel](https://slack.com/help/articles/205239967-Join-a-channel):
  public channels for members, private channels by being added.
- [Add people to a channel](https://slack.com/help/articles/201980108-Add-people-to-a-channel):
  who adds people.
- [Limit channel invitations in an Enterprise organization](https://slack.com/help/articles/29661601203603-Limit-channel-invitations-in-an-Enterprise-organization):
  restricting who adds people to a channel, and who restricts it.
- [Remove someone from a channel](https://slack.com/help/articles/201898668-Remove-someone-from-a-channel):
  who removes people, and not from the general channel.
- [Archive or delete a channel](https://slack.com/help/articles/213185307-Archive-or-delete-a-channel):
  archiving, unarchiving and deleting, the general channel, an archived
  channel "closed to new activity".
- [Convert a channel to private or public](https://slack.com/help/articles/213185467-Convert-a-channel-to-private-or-public):
  who converts each way.
- [Adjust channel management permissions](https://slack.com/help/articles/115004988303-Adjust-channel-management-permissions):
  the role-type settings, their defaults, and organisation settings
  overriding the workspace's.
- [Use the general channel to share announcements](https://slack.com/help/articles/220105027-Use-the-general-channel-to-share-announcements):
  the general channel.
- [Manage channel posting permissions](https://slack.com/help/articles/360004635551-Manage-channel-posting-permissions):
  who posts in a channel, who sets it, the channel's allowance of mentions,
  and Slack Connect channels.
- [Notify a channel or workspace](https://slack.com/help/articles/202009646-Notify-a-channel-or-workspace):
  `@channel`, `@here`, `@everyone`, and channels of 10,000 members.
- [Manage who can notify a channel or workspace](https://slack.com/help/articles/115004855143-Manage-who-can-notify-a-channel-or-workspace):
  the mention settings, and the organisation's policy over the workspace's,
  with whether workspaces may edit it.
- [Edit or delete messages](https://slack.com/help/articles/202395258-Edit-or-delete-messages):
  editing, deleting, unsending, owners and admins deleting others'
  messages.
- [Manage permissions for message editing and deletion](https://slack.com/help/articles/115004868646-Manage-permissions-for-message-editing-and-deletion):
  the editing window and who deletes their own messages.
- [Understand direct messages](https://slack.com/help/articles/212281468-Understand-direct-messages):
  direct and group direct messages, "conversations in Slack that happen
  outside of channels", of up to nine people, and giving a group direct
  message a name.
- [Slack Connect guide](https://slack.com/help/articles/115004151203-Slack-Connect-guide--Work-with-external-organizations):
  channel ownership, what only the owning organisation does, direct
  messages across organisations by a shared channel or an invitation, group
  direct messages across organisations, and removing an app another
  organisation added.
- [Use Slack Connect to work with other companies in channels](https://slack.com/help/articles/360035092414-Use-Slack-Connect-to-work-with-other-companies-in-channels):
  inviting, "Can post & invite" and "Can only post".
- [Manage Slack Connect channel approval settings and invitation requests](https://slack.com/help/articles/115005912706-Manage-Slack-Connect-channel-approval-settings-and-invitation-requests):
  who approves invitation requests.
- [Remove organizations from a Slack Connect channel](https://slack.com/help/articles/360026489273-Remove-organizations-from-a-Slack-Connect-channel):
  removing other organisations, leaving as an organisation, and direct
  messages that go on while another channel is shared.
- [Add apps to your Slack workspace](https://slack.com/help/articles/202035138-Add-apps-to-your-Slack-workspace):
  installing, app approval, restricted apps.
- [Manage app approval for your workspace](https://slack.com/help/articles/222386767-Manage-app-approval-for-your-workspace):
  approving and restricting, app managers.
- [Manage app settings and permissions](https://slack.com/help/articles/1500009181142-Manage-app-settings-and-permissions):
  the app settings of a workspace.
- [Guide to apps in Slack](https://slack.com/help/articles/360001537467-Guide-to-apps-in-Slack):
  apps, scopes, and adding apps to channels.
- [Manage apps in an Enterprise organization](https://slack.com/help/articles/360000281563-Manage-apps-in-an-Enterprise-organization):
  Org Owners and Org Admins approving and restricting apps for the
  organisation, who may use an app, and where it may be added.
- [Guide to Slack Workflow Builder](https://slack.com/help/articles/360035692513-Guide-to-Slack-Workflow-Builder):
  who builds and uses workflows, and who manages them.
- [Edit and manage your workflows](https://slack.com/help/articles/360054495774-Edit-and-manage-your-workflows):
  workflow managers, and who may use and copy a workflow.

Slack's developer documentation:

- [Tokens](https://docs.slack.dev/authentication/tokens/): bot tokens of an
  app installed in a workspace, user and workflow tokens, the 15 minutes,
  borrowed visibility from the channel a workflow was tripped from or a
  channel picked in its OpenForm channel picker.
- [`chat:write`](https://docs.slack.dev/reference/scopes/chat.write/) and
  [`chat:write.public`](https://docs.slack.dev/reference/scopes/chat.write.public/):
  posting, and posting in public channels a bot is not in.
- [`channels:history`](https://docs.slack.dev/reference/scopes/channels.history/):
  reading public channels a bot has been added to.
- [`chat.postMessage`](https://docs.slack.dev/reference/methods/chat.postMessage/):
  a new app posting only where it is a member, and the `@channel` markup a
  bot sends.
- [`chat.delete`](https://docs.slack.dev/reference/methods/chat.delete/):
  a bot token deleting only its own messages, a user token what the user
  may delete.
- [`conversations.history`](https://docs.slack.dev/reference/methods/conversations.history/):
  the scopes for reading each kind of channel.

Read on 7 December 2026.

## The facts

| Key | From | Means |
| --- | ---- | ----- |
| `cmd` | context | `load`, `create`, `remove`, `update`, or a named action such as `archive`, `mention` or `run` |
| `kind` | context | the kind of entity: `channel`, `message`, `membership`, `account`, `invitation`, `app`, `channelApp`, `workflow`, `connection`, `connectInvitation`, `setting`, `workspace` |
| `enterprise` | context | whether the workspace is part of an Enterprise organisation |
| `newRole`, `newOrgRole` | context | the workspace role, or the organisation role, a change of role gives |
| `mention` | context | the part of a message asked about: `channel` (for `@channel` and `@here`) or `everyone` |
| `inviteApproval` | context | the setting: whether invitations need admin approval |
| `appApproval` | context | the setting: whether app approval is on |
| `<setting>.<type>` | context | one box of a "who may" setting: `yes` when it is ticked for the role type, absent when not. The settings: `createPublic`, `createPrivate`, `archive`, `unarchive`, `convertToPrivate`, `convertToPublic`, `deleteChannel`, `rename`, `removeFromPublic`, `removeFromPrivate`, `setPosting`, `mentionChannel`, `mentionEveryone`, `deleteOwn`, `connectInvite`. The types: `owner`, `admin`, `member`, `multiGuest`, `singleGuest`, `orgAdmin` |
| `orgMentionChannelLocked` | context | `yes` when the organisation has set a policy for `@channel` and not let workspaces edit it, `no` otherwise |
| `orgMentionChannel.<type>` | context | one box of that organisation policy |
| `app`, `appWhere`, `appAllowed.<channel>`, `appBlocked.<channel>` | context, for `addApp`, stored on the app | the app added to the channel; where it may be added: `all`, `only` or `except`; one fact for each channel listed |
| `invitationLive` | context, computed | whether the invitation is within its 30 days |
| `largeChannel` | context, computed | whether the channel has 10,000 members or more |
| `editWindowOpen` | context, computed | whether the editing window of the message is open |
| `tokenLive` | context, computed | whether the workflow token is within its 15 minutes |
| `actor` | actor | the person's id |
| `expired` | actor, computed | for a guest, or a workflow token a guest ran, whether the guest's deactivation date has passed |
| `channel`, `visibility`, `general`, `archived`, `postingBy`, `ownerOrg`, `multiWorkspace` | entity, or the channel a message, membership or app placement is in | the channel; `public`, `private`, `dm` or `groupDm`; the general channel; archived; who posts (`everyone`, `admins`, `listed`); the organisation that owns it; whether it is in several workspaces |
| `workspace.<workspace>` | entity, as above | one fact for each workspace the channel is in |
| `invitesRestricted`, `archiveRestricted`, `externalInvitesRestricted` | entity, as above | the channel's restrictions on adding people, on archiving by members, and on inviting external people |
| `allowChannelMentions`, `allowEveryoneMentions` | entity, as above | whether the channel's posting permission allows `@channel` and `@here`, and `@everyone` |
| `author`, `authorKind` | entity | who sent the message, and whether a `person` or a `bot` |
| `memberRole` | the account a membership is for | the role of the person added or removed |
| `guestChannel` | the account a membership is for | for a Single-Channel Guest, the channel they are already in, absent when there is none |
| `account`, `role`, `orgRole`, `workspace`, `ownerOrg` | entity | the account acted on, its workspace role, its organisation role, its workspace and organisation |
| `personIn.<workspace>` | entity, the accounts of the person | for an account whose role changes, one fact for each workspace of the organisation the person has an account in |
| `peer`, `peerRole`, `peerOrg` | entity | for a new direct or group direct message, the person written to, their role and their organisation |
| `peerIn.<channel>`, `peerWorkspace.<workspace>` | entity | one fact for each channel and each workspace the person written to is in |
| `groupSize` | entity, computed | for a new group direct message as a whole, the number of other people, a count from 1 to 8 |
| `p<n>.org`, `p<n>.in.<channel>` | entity | for a new group direct message as a whole, the organisation of the `n`-th other person in the conversation's stored order, and one fact for each channel they are in |
| `invitation`, `invitationRole` | entity | the invitation, and the role it invites to |
| `request`, `fromOrg` | entity | a Slack Connect invitation request, and the organisation it was sent from |
| `channel`, `ownerOrg`, `connectedOrg` | entity | an organisation's connection to a shared channel: the channel, its owner, and the organisation connected |
| `app`, `addedBy` | entity | an app's placement in a channel, and the organisation that added it |
| `app`, `workspace`, `ownerOrg`, `approval`, `orgResolution` | entity | the app; its workspace and organisation; `approved`, `restricted` or `none` in the workspace; the organisation's resolution, absent when it has none |
| `appUse`, `appUser.<person>` | entity | who may use the app: `everyone`, `listed` or `none`; one fact for each person listed |
| `workflow`, `workflowUse`, `workflowCopy` | entity | the workflow, and who may use and who may copy it: `everyone` or `listed` |
| `workflowUser.<person>`, `workflowCopier.<person>` | entity | one fact for each person listed |
| `setting` | entity | the setting changed |

The application always passes `general`, `archived` and `visibility` for a
channel, and for a message, membership or app placement in one,
`workspace.<workspace>` for each workspace a channel is in,
`personIn.<workspace>` for each workspace the person whose role changes is
in, `guestChannel` when a Single-Channel Guest has a channel,
`orgResolution` when the organisation has resolved an app, and
`appBlocked.<channel>` for each channel an app is kept out of. Exclusions
test them, and an exclusion fails open when its fact is missing. It also
always passes `orgMentionChannelLocked`; the grants ask for its value,
`yes` or `no`, so that one fails closed.

A list is passed as one fact for each member, with the list's name and the
member joined in the key: the list's name, a dot, and the member's id
(`peerIn.c-eng: yes`). The builder joins the same key from the actor's own
record, with the id the record holds (`listKey`). Values written into
patterns from records are ids: of people, workspaces, organisations,
channels and workflows. None is `*`, which a pattern would read as the
star (`Policy.no_policy_asks_for_star`).

## The policy of an actor

`policyOf` builds the policy of a holder: a person, a bot, a user token or
a workflow token. It goes record by record, and puts the whole inside the
exclusions that hold for everyone (`globalExclusions`). A person holds one
account record for each workspace they are in, and the policies of those
records are merged (`Policy.ofRoles`), so each workspace's role holds only
in that workspace.

| Record | Gives |
| ------ | ----- |
| account role | the role's fixed table, with the account's workspace, organisation or id written in: changing roles and deactivating or removing by the role of the account acted on, inviting, joining and reading public channels of the workspace, creating channels under the boxes of the role's types, for owners and admins adding people to its public channels, removing people from them, and deleting, renaming and converting them to private, `@everyone`, editing and deleting own messages, direct and group direct messages by the organisation, role and workspace of the person written to, a group as a whole all of the account's organisation, removing organisations and approving Slack Connect requests, installing, using and building |
| account status | a deactivated account gives nothing; an invited one only accepting its invitations |
| guest role | everything else only with `expired: no`, by `Policy.both` |
| channel membership | reading the channel, posting under `postingBy: everyone` (and `admins` for owners and admins), leaving, naming a group direct message, adding and removing people, archiving, unarchiving, deleting, renaming, converting and setting the posting permission by the boxes, restricting and assigning managers and deleting others' messages for owners and admins, deleting bot messages and removing apps the account's organisation added for members, Slack Connect invitations, adding apps, a guest's direct messages with people in that channel, and a group as a whole all in that channel |
| Channel Manager assignment | archiving, renaming, assigning managers, adding and removing people, setting the posting permission, restricting adding people, archiving and external invitations, Slack Connect invitations, and converting to private together with the role's own box to create a private channel (`Permission.both`) |
| posting grant | posting where `postingBy: listed`, put with the person's memberships by `Permission.both` |
| delegation | app manager: installing apps not yet reviewed and resolving apps; Slack Connect approver: approving requests |
| managed workflow | editing it and changing its permissions |
| contact | direct messages with that person of another organisation |
| invitation | accepting it while `invitationLive: yes` |
| organisation, followed to its connections | for an account that is not a guest, `inviteTeammate` in each channel where the organisation may post and invite; direct and group direct messages with each organisation it shares a channel with |
| organisation, followed to its workspaces | exclusions, one set for each other workspace of the organisation. Around the account's own grants (`otherWorkspaces`): creating a channel that is in it, and changing a member to a guest or a guest to a member for a person who has an account in it. Around the organisation role's grants (`orgOtherWorkspaces`): changing a member to a guest for a person who has an account in a second workspace |
| organisation role | deactivating at the organisation level by the target's organisation role, changing workspace roles across the organisation, changing organisation roles by the organisation role of the account, approving and restricting apps for the organisation, creating channels in several workspaces, and setting the organisation's policy |
| the mention setting | `@channel` under the organisation's policy with `orgMentionChannelLocked: yes`, or under the workspace's with `orgMentionChannelLocked: no`; changing the workspace setting with `orgMentionChannelLocked: no` |
| bot | `Permission.both` of its scopes and its reach: the channels it is in, and with `chat:write.public` every public channel of its workspace; and deleting its own messages |
| user token | `Policy.both` of the person's policy and the token's scopes |
| workflow token | `Policy.both` of `tokenLive: yes` with the bot's scopes, put by `Permission.both` with the bot's reach and with reading the channels it was tripped from or that were picked in its form, when the person who ran it is in them, and for a guest who ran it, while `expired: no` |

A posting grant is taken as a record the person holds, as a membership is,
though the list is kept on the channel. Following an account to its
organisation, and the organisation to its Slack Connect channels and the
organisations in them, follows stored links.

Where an action bears on several records, the application asks once for
each and goes ahead only when every answer is yes. Starting a group direct
message asks once for each other person (rules 40 to 42) and once for the
group as a whole (rule 43). Running a workflow asks once for the run and
once for each step, as the step's own question (rule 65).

The records are taken as Slack keeps them. A guest holds no organisation
role. An account lists channels of its own workspace, and of Slack Connect
channels its organisation is connected to. The workspaces a channel lists
are workspaces of the organisation that owns it, and `multiWorkspace` says
whether there are several.

Seven properties of `policyOf` are proved for every input, not only in the
examples: `deactivated_allows_nothing`, `expired_guest_allows_nothing`,
`primary_owner_never_deactivated`, `general_never_archived`,
`archived_never_posted`, `org_restricted_never_installed` and
`direct_message_outside_channels`. One theorem is about every policy:
`no_policy_sees_deadline`, for the failings below.

## Rules

### Accounts, roles and invitations

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 1 | Only the Primary Owner deletes the workspace or transfers its ownership. | Covered | a grant of the Primary Owner's role |
| 2 | An admin promotes members to admin and manages guest roles; an owner also promotes to owner and demotes admins; only the Primary Owner demotes owners; a guest becomes an owner or admin only by first becoming a member. All in the admin's own workspace. | Covered | the role's table of `role` and `newRole` pairs, with `workspace` |
| 3 | Admins deactivate members and guests, owners also admins, the Primary Owner also owners; in an Enterprise organisation the same table removes them from a workspace instead. | Covered | the role's table of the target's `role`, on `enterprise` |
| 4 | A deactivated account may do nothing. | Covered | the account's status gives no grant |
| 5 | A person invited and not yet joined only accepts the invitation. | Covered | the account's status gives only the invitation's grant |
| 6 | A guest whose deactivation date has passed may do nothing. | Computed fact | `expired`, put with every grant by `Policy.both` |
| 7 | Owners and admins add guests to the public channels of their workspace and to the channels they are in; a member adds only a Multi-Channel Guest, and only to a private channel they are in. | Covered | grants on `memberRole`, from the role and the membership |
| 8 | A Single-Channel Guest is added to a channel only while in no other. | Covered | an exclusion of `guestChannel: *` around the whole policy |
| 9 | A workspace changes a guest to a member, or a member to a guest, only if the person is in one workspace; Org Owners and Org Admins make a guest a member whatever the workspaces, and a member a guest by a change of role only if the person is in one. | Covered | the organisation's record followed to its workspaces; one exclusion for each other workspace, on `personIn.<workspace>` |
| 10 | Members invite new members, unless invitations need admin approval; owners and admins always may; guests never. | Covered | `inviteApproval: off` in the member's grant |
| 11 | Only owners and admins invite guests. | Covered | grants on `invitationRole` for owners and admins |
| 12 | An invitation is accepted only within 30 days of being sent or resent. | Computed fact | `invitationLive`, a time |

### Channels

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 13 | Members see and join any public channel of their workspace; guests do not. | Covered | grants on `visibility: public` and `workspace.<workspace>` for non-guest roles |
| 14 | Org Owners and Org Admins create channels in several workspaces of the organisation; members of each of those workspaces see and join them. | Covered | the organisation role's grant on `multiWorkspace: yes`; the list `workspace.<workspace>`; around every other grant, an exclusion of creating in each other workspace of the organisation |
| 15 | A private channel, a direct message and a group direct message are reached only by their members. | Covered | each membership names its `channel` |
| 16 | Who creates a public or a private channel is a setting of role types; by default owners, admins and members. | Covered | one pattern for each of the actor's role types, on `createPublic.<type>` and `createPrivate.<type>` |
| 17 | A member of a channel adds people to it, unless the channel restricts invitations; then only owners, admins and its managers. Only people of the owning organisation. | Covered | `invitesRestricted: no` and `ownerOrg` in the membership's grant |
| 18 | Owners, admins and Channel Managers restrict who adds people to a channel. | Covered | the membership's grant for owners and admins; the assignment's |
| 19 | Who removes people from public and from private channels is a setting of role types; by default owners and admins from public channels, and members from private ones; a channel's managers from theirs. | Covered | `removeFromPublic.<type>`, `removeFromPrivate.<type>`; the assignment's grant |
| 20 | Members archive and unarchive channels they are in, if a setting ticks their role type. | Covered | `archive.<type>` and `unarchive.<type>` in the membership's grant |
| 21 | In an Enterprise organisation, a Channel Manager may keep members from archiving the channel; owners, admins and managers still may. | Covered | `archiveRestricted: no` in the plain types' grant |
| 22 | Who deletes and who renames a channel are settings of role types, by default owners and admins: across the public channels of their workspace, and otherwise the channels they are in. | Covered | `deleteChannel.<type>` and `rename.<type>`, with `workspace.<workspace>` and `visibility: public`, or with the membership's `channel` and `ownerOrg` |
| 23 | A Channel Manager archives and renames the channels assigned to them, whatever the settings. | Covered | the assignment names its `channel` |
| 24 | Who converts a public channel to private is a setting of role types, by default owners and admins; a Channel Manager may, if their role may create a private channel. | Covered | `convertToPrivate.<type>`; `Permission.both` of the assignment and `createPrivate.<type>` |
| 25 | Who converts a private channel to public is a setting of role types, by default Workspace Owners, and Org Owners and Org Admins. | Covered | `convertToPublic.<type>`, the organisation types with `ownerOrg` |
| 26 | The general channel is not archived, deleted, made private or left, no one is removed from it, and no external people are invited to it. | Covered | an exclusion around the whole policy |
| 27 | Owners, admins and Channel Managers assign Channel Managers for channels they are in. | Covered | the membership's grant for owners and admins; the assignment's |

### Messages

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 28 | A member of a channel posts in it, in their own name, under its posting permission: everyone, owners and admins, or the people listed, who must also be in the channel. | Covered | `postingBy` and `author` in the membership's grant; the posting grant put with the memberships by `Permission.both` |
| 29 | Who sets a channel's posting permission is a setting of role types, by default owners, admins and members, and the channel's managers; in a Slack Connect channel only people of the owning organisation. | Covered | `setPosting.<type>` and `ownerOrg` in the membership's grant |
| 30 | An archived channel is closed to new activity: no posting, editing, deleting messages, mentions, adding or removing people, joining or leaving, renaming, converting, restricting, setting posting, invitations or apps. It is still read, unarchived and deleted by those who may. | Covered | an exclusion of each such action with `archived: yes` around the whole policy |
| 31 | `@channel` and `@here` follow a setting of role types, by default owners, admins and members; a bot or token with `chat:write` uses them where it may post. | Covered | `mentionChannel.<type>`; the scope's grant |
| 32 | A channel's posting permission may turn off `@channel` and `@here`, and in the general channel `@everyone`. | Covered | `allowChannelMentions: yes` and `allowEveryoneMentions: yes` in every grant |
| 33 | In an Enterprise organisation, in a channel of 10,000 members or more, only owners and admins use `@channel` and `@here`. | Computed fact | `largeChannel`, a count |
| 34 | `@everyone` is used only in the general channel, under a setting of role types. | Covered | grants on `general: yes` and `mentionEveryone.<type>` |
| 35 | A person edits their own message any time, never, or within the time the workspace sets. | Computed fact | `editWindowOpen`, a time |
| 36 | A person deletes their own message if a setting ticks their role type. | Covered | `author` and `deleteOwn.<type>` |
| 37 | Owners and admins delete other people's messages in public and private channels and group direct messages of their organisation that they are in, and not in a direct message; only where they hold that role. | Covered | the membership's grant on `visibility` and `ownerOrg`, from the record of that workspace |
| 38 | Members delete bot messages in channels they are in; guests do not. | Covered | `authorKind: bot` in the membership's grant for non-guests |

### Direct messages

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 39 | A guest starts a direct message only with someone who shares a channel with them. | Covered | each membership of the guest names its channel in `peerIn.<channel>` |
| 40 | A member starts a direct or group direct message with anyone of their organisation, even with no channel in common; in an Enterprise organisation, with a guest only if they share a workspace. | Covered | `peerOrg`, `peerRole`, and the account's workspace in `peerWorkspace.<workspace>` |
| 41 | A Multi-Channel Guest starts a group direct message only with people who each share a channel with them; a Single-Channel Guest starts none. | Covered | the patterns of rule 39, asked once for each other person |
| 42 | A person starts a direct message with someone of another organisation only if the organisations share a Slack Connect channel, or one of the two accepted the other's invitation; a group direct message needs the shared channel. | Covered | `peerOrg` for each organisation followed from the stored connections; `peer` for each contact the account holds |
| 43 | In a group direct message across organisations, everyone must be in at least one channel together. | Computed fact | `groupSize`, a count; slots `p<n>.in.<channel>`, one pattern for each channel of the actor and each size |
| 70 | A direct message or group direct message is outside channels: it is not archived, deleted or managed, it has no posting permission, and no one is added to it or removed from it. Anyone in a group direct message names it. | Covered | an exclusion of each such action with `visibility: dm` or `groupDm` around the whole policy; the membership's grant of `rename` with `visibility: groupDm` |

Rule 70 was added after the others had their numbers, and keeps its own.

### Slack Connect

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 44 | Only the organisation that owns a Slack Connect channel removes other organisations from it. | Covered | `ownerOrg` with the account's organisation written in |
| 45 | An organisation's owners and admins remove their own organisation from a shared channel. | Covered | `connectedOrg` with the account's organisation written in |
| 46 | A member sends a Slack Connect invitation to a channel of their organisation that they are in, if a setting ticks their role type; guests never. | Covered | `ownerOrg` and `connectInvite.<type>` in the membership's grant |
| 47 | A Channel Manager may keep members from inviting external people; owners, admins and managers still may. | Covered | `externalInvitesRestricted: no` in the plain types' grant |
| 48 | Owners, admins and those they name approve Slack Connect invitation requests sent from their organisation. | Covered | `fromOrg` in the role's and the delegation's grant |
| 49 | People of an external organisation invite their teammates to a channel only where their organisation may post and invite; its guests do not. | Covered | the organisation's connection, followed, for accounts that are not guests |
| 50 | Only people of the organisation that added an app remove it from a Slack Connect channel. | Covered | `addedBy` with the account's organisation written in, in the membership's grant |

### Apps and tokens

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 51 | Members install apps; with app approval on, only approved apps, and owners, admins and app managers also apps not yet reviewed; no one an app restricted in the workspace or by the organisation; guests none. | Covered | grants on `appApproval` and `approval`; exclusions of `approval: restricted` and `orgResolution: restricted` around the whole |
| 52 | Workspace Owners and app managers approve or restrict an app that the organisation has not resolved. | Covered | an exclusion of `orgResolution: *` on that grant |
| 53 | Org Owners and Org Admins approve or restrict an app for the organisation. | Covered | the organisation role's grant with `ownerOrg` |
| 54 | The organisation chooses who uses an app: everyone, no one, or the people listed. | Covered | `appUse`, and the account's id in `appUser.<person>` |
| 55 | The organisation chooses where an app is added: all channels, some, or all but some; a person adds it to a channel they are in. | Covered | `appWhere`, and each membership's channel in `appAllowed.<channel>`, or excluded in `appBlocked.<channel>` |
| 56 | A bot reads and posts within its scopes, in the channels it is in, and with `chat:write.public` posts in any public channel of its workspace; it posts only where anyone may post. | Covered | `Permission.both` of scopes and reach, with `workspace.<workspace>` and `postingBy: everyone` |
| 57 | A bot deletes only the messages it posted. | Covered | `author` with the bot's id written in |
| 58 | A user token does what both its person and its scopes allow. | Covered | `Policy.both` |
| 59 | A workflow token works for 15 minutes after it is issued. | Computed fact | `tokenLive`, a time |
| 60 | A workflow token reads a private channel its bot is not in, as though the bot were a member, when the person who ran it is in it and ran it from there; the bot's scopes still apply, and a guest who ran it lends nothing once expired. | Covered | `Permission.both` of the scopes, the runner's memberships and the channel it was run from, with `expired: no` for a guest runner |
| 61 | A channel picked in the workflow's form's channel picker is borrowed as the channel it was run from is. | Covered | the token's sources, put with the runner's memberships |

### Workflows

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 62 | Full members build workflows; guests do not. | Covered | a grant of the non-guest roles |
| 63 | The creator and the workflow managers edit a workflow, and change who manages, uses and copies it. | Covered | each managed workflow names its `workflow` |
| 64 | Who uses and who copies a workflow is each its own permission: everyone, or the people listed. | Covered | `workflowUse` and `workflowCopy`, and the account's id in `workflowUser.<person>` and `workflowCopier.<person>` |
| 65 | A guest runs a workflow only if they may use it and may do each of its steps. | Covered | the run and each step asked as its own question |

### The Enterprise organisation

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 66 | An organisation's policy, set by Org Owners, overrides the workspace's setting, unless it lets workspaces edit the setting. | Covered | `orgMentionChannelLocked: yes` in the organisation's grant, `no` in the workspace's |
| 67 | Workspace Owners change the setting only while the organisation has not locked it. | Covered | `orgMentionChannelLocked: no` in the change's grant |
| 68 | Org Admins and Org Owners deactivate accounts up to Workspace Owners; only the Org Primary Owner deactivates Org Owners and Org Admins; no one a Primary Owner. | Covered | grants on `role` and `orgRole`; an exclusion around the whole |
| 69 | Org Admins promote people to Org Admin; Org Owners also promote to Org Owner and demote Org Admins; the Org Primary Owner also demotes Org Owners. Org Owners and Org Admins change workspace roles in every workspace of the organisation. | Covered | the organisation role's table of `orgRole` and `newOrgRole` pairs, and of `role` and `newRole`, with `ownerOrg` |

## Failings

**A time.** Rules 6, 12, 35 and 59. Each asks whether now is before a
deadline: a guest's deactivation date, the end of an invitation's 30 days,
the end of the editing window, the end of a workflow token's 15 minutes.
The rule tests a value for equality and puts no two values in order
(`Policy.no_policy_orders_two_keys`, applied in `no_policy_sees_deadline`).
The way round: the application works out the comparison and passes a fact
(`expired`, `invitationLive`, `editWindowOpen`, `tokenLive`).

**A count.** Rule 33 asks whether a channel has 10,000 members or more: a
count against a threshold, and no policy puts two numbers in order
(`Policy.no_policy_orders_two_keys`). The way round: the application counts
and passes `largeChannel`. Rule 8 is not of this kind: a Single-Channel
Guest has at most one channel, stored on the account, and an exclusion of
`guestChannel: *` refuses the addition while there is one.

**Another workspace.** Rules 9 and 14. A guest becomes a member only if the
person is in no workspace other than this one, and a member's new channel
is in no workspace other than their own. The workspaces can be passed one
fact each, but a pattern names the workspaces it asks about. Saying "a
workspace other than this one" in one pattern relates the listed
workspaces to this one, and no policy relates two facts
(`Policy.no_policy_relates_two_keys`). Both rules are covered all the same,
one workspace at a time: the organisation's record lists its workspaces,
the builder follows it, and writes an exclusion for each one other than
the account's own. The policy grows with the number of workspaces, and the
application must pass every workspace of the person or of the channel,
since an exclusion fails open when its fact is missing.

**One channel common to all.** Rule 43. In a group direct message across
organisations, everyone must be in one channel together. The rule cannot
say that one channel holds every member of a list whose length it does not
know: a pattern asks only for the facts it names, and a further person in
the list is a further fact that does not stop it matching
(`Permission.no_exception`). So the application lays the other people out
in slots, in the conversation's stored order, with each one's channels one
fact each (`p2.in.c-ag: yes`), and passes their number, `groupSize`, as a
count. A group direct message holds at most nine people, so the sizes are a
fixed table: each membership of the actor gives one pattern for each size
from one to eight, asking that every other person is in that channel. One
question for each other person does not decide the rule: the Lean shows
three people of three organisations who share a channel two by two, and
then all three in one, where every such question gets the same answer in
both and Slack's does not.

**What an edit changes.** Rule 35, beside its time. An edit is two checks,
of the message as stored and as written, and the rule does not relate them
(`Policy.AllowsOperation.update_mix`). The grant holds `author` to the
person on both sides, and nothing else: an edit that moves a message into
another channel, even a private one the person is not in, passes, as an
example in the Lean shows. Slack's edit changes the text alone. The way
round: the application checks that only the text changes, a computed fact
on which fields an update changes.

**A message with a mention is two checks.** Rules 28 and 31. Posting a
message with `@channel` asks whether the person may post it, and whether
they may use the mention. The mention check alone does not ask that the
person is in the channel: the Lean shows `ben` allowed the mention in
`c-plans`, which he is not in, and refused the post. The application asks
both, and goes ahead only when both answer yes.

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1 to 5, 7 to 11, 13 to 32, 34, 36 to 42, 44 to 58, 60 to 70 | 64 |
| Computed fact | 6, 12, 33, 35, 43, 59 | 6 |
| Not covered | none | 0 |

Covered: 5 + 5 + 20 + 1 + 7 + 15 + 11 = 64. 64 of 70 rules are covered:
64 / 70 = 0.914, 91%. With computed facts, 64 + 6 = 70 of 70:
70 / 70 = 1.00, 100%.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.Slack
```

The Lean is [`SenecaAccess/Coverage/Slack.lean`](../../SenecaAccess/Coverage/Slack.lean).
