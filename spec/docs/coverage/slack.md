# Coverage: the permission model of Slack

The permission model of one Slack workspace, with its guests, Slack Connect
channels, apps, workflows and the Enterprise organisation above it, built
with the access rule as it stands. Of 71 rules, 63 are covered: 89%. With
computed facts, all 71 are decided: 100%.

The classes, and what the application may do before the rule is asked, are set out in [the method](README.md).

This analysis was made on [the earlier method](README.md#the-earlier-method),
before a key said which source it reads, and is to be redone. Until it is,
the keys of its facts have no marks, a list is passed as one fact for each
member with the member named in the key, and what the method now calls a
derived value is called a computed fact here.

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
  group direct message names it. Adding people starts a new group direct
  message, and a group direct message may be made a private channel.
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
  workspace; deactivation at the organisation level; Slack Connect managed
  by the organisation's roles. A person holds a role in each workspace of
  the organisation they are in, and holds each only there.

Each "who may" setting of a workspace is a set of boxes, one for each role
type: Workspace Owners, Workspace Admins, Full Members, Multi-Channel
Guests, Single-Channel Guests, and Org Owners and Org Admins together. A
setting is passed as one fact for each role type, as its boxes are. The
organisation's setting of who creates a channel for several workspaces is
passed the same way. Where a table marks a box "Available only if a
Workspace Owner chooses", the box is read as not ticked by default, in
every table.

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
- **Channel management tools** of the Business+ and Enterprise plans.
  [Use channel management tools](https://slack.com/help/articles/360047512554-Use-channel-management-tools)
  and
  [Manage permissions for channel management tools](https://slack.com/help/articles/360052445454-Manage-permissions-for-channel-management-tools)
  give owners and admins a dashboard, from which they act on channels they
  are not in: Workspace Owners and Admins on the public channels of their
  workspace, and the Primary Owner and those given the permission on
  private channels too. The actions are adding members, the posting
  permission, renaming, converting, archiving, unarchiving, deleting and
  assigning Channel Managers. Each would be a grant by role, workspace and
  visibility, as the grants of rules 7, 22 and 24 across a workspace are.
  Without the dashboard an owner or admin archives or unarchives a channel,
  sets its posting permission and assigns its managers only as someone in
  it, and that is what rules 20, 27 and 29 decide.
- **System roles and custom roles** of Business+ and Enterprise plans
  (Channels Admin, Security Admin, Users Admin and others), and **Frontline
  Members**. Each is a role with a table of its own, built as the roles here
  are.
- **Unsending a message within 15 seconds.** It is an undo in the desktop
  app. Who may unsend is who may delete their own message (rule 36).
- **What is not access:** the warning shown before a mention in a channel of
  six or more, notifications, retention, exports, legal holds, huddles,
  canvases, profile fields, and what a screen shows.
- **The settings of Slack Connect direct messages.**
  [Manage settings and permissions for Slack Connect direct messages](https://slack.com/help/articles/360060326994-Manage-settings-and-permissions-for-Slack-Connect-direct-messages)
  has four: whether such direct messages are on, who sends and accepts
  invitations to them, invitations from organisations that are not
  verified, and whether a group direct message with people of another
  organisation may be made a channel. Each is a setting of the workspace or
  the organisation, passed as a fact as the settings here are. Rule 42
  takes an accepted invitation as given.
- **Workflows used by another organisation.**
  [Guide to Slack Workflow Builder](https://slack.com/help/articles/360035692513-Guide-to-Slack-Workflow-Builder)
  has admins "Allow or prevent external organizations from using workflows
  built by members of your workspace or org in Slack Connect
  conversations". It is a setting of the workspace or the organisation,
  passed as a fact as the settings here are. Rule 64 gives a workflow to
  people of the organisation it belongs to.

### Where the pages are silent

Each point the pages read do not settle, and the answer the Lean gives.

- **A Channel Manager who is not in the channel.** The assignment holds all
  the same: they archive and rename the channel, add people to it and
  remove them. Reading and posting in a private channel still take being
  in it. So does assigning managers, which the page gives "for channels
  they're a member of" (rule 27).
- **Adding people to a channel one is not in.** Owners and admins add
  people to any public channel of their workspace. Anyone else adds people
  only to a channel they are in or manage, and so does an owner or admin
  where the channel is private.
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
- **The organisation's roles and a guest in one workspace.**
  [Change a member's role](https://slack.com/help/articles/218124397-Change-a-members-role)
  says "If a guest belongs to multiple workspaces, Org Owners and Admins
  can change them to a regular member", and gives the workspace's owners
  and admins the same change for a guest in one. The Lean lets the
  organisation's roles make any guest a member. It gives them no other
  change of a guest role: the page has them make a member a guest "by
  deactivating their account, then reactivating them as a guest", which is
  not a change of role (rule 9).
- **An Org Admin and a Workspace Owner.** The page on changing roles says
  "Org Owners and Admins can manage workspace-level administrative roles".
  Its note on what they may not do names Org Owners alone: "Org Owners can
  only demote Workspace Owners, not a Workspace Primary Owner". Read: an
  Org Admin demotes a Workspace Owner as an Org Owner does (rule 69).
- **Making a group direct message a private channel, and creating private
  channels.**
  [Convert a group direct message to a private channel](https://slack.com/help/articles/217555437-Convert-a-group-direct-message-to-a-private-channel)
  says "Owners and admins can restrict permissions for creating private
  channels and converting DMs with external people", and does not say that
  the first stops the conversion.
  [Adjust channel management permissions](https://slack.com/help/articles/115004988303-Adjust-channel-management-permissions)
  lists "Convert group direct messages to private channels" as a permission
  of its own. Read: that permission decides it, and the permission to
  create private channels is not asked for as well (rule 71).
- **A group direct message with people of another organisation, made a
  channel.** Owners and admins can restrict it, by a setting left out of
  scope above. Rule 71 decides it as it does any other group direct
  message.
- **The workspaces of a channel made for several.** The pages do not say
  which they may be. Where the organisation's setting names a workspace
  role, the Lean asks that the person's own workspace is among those the
  channel lists; the organisation's roles make one in any workspaces of
  the organisation (rule 14).
- **A message of one's own in a channel one is no longer in.** The pages do
  not say whether a person still edits or deletes it. The Lean lets them,
  in a channel of their workspace; in a Slack Connect channel of another
  organisation, only while they are in it (rules 35 and 36). The mention
  check reaches as far (rule 31).
- **A Slack Connect channel: whose role, settings and plan.** The pages do
  not say which decide `@channel`, or deleting one's own message, for a
  person of another organisation. The Lean takes the person's own: the
  role they hold in their own workspace, its settings, and their
  organisation's plan (rules 31, 33 and 36).
- **An Org Owner or Org Admin, and `@channel`.** The settings tick role
  types of the workspace and, in one box, the organisation's roles. The
  page on notifying says "only owners and admins can use @channel and
  @here" in a channel of 10,000 or more, and does not say whether an Org
  Owner who is a member of the workspace is one of them. The Lean goes by
  the workspace role, unless the setting ticks the box of the
  organisation's roles (rules 31 and 33).
- **A bot and a channel of 10,000 or more.** The pages speak of owners and
  admins, and say nothing of a bot. The Lean does not hold a bot to the
  limit; a user token is held to its person's (rules 31 and 33).
- **A guest and a workflow.** The workflow guide says "members and guests
  can use them", and does not say whether a guest uses a workflow built in
  a workspace they are not in, or copies one. The Lean lets a guest run a
  workflow of their organisation as a member does, and copy none: a copy
  is a new workflow, and "all Full Members can create workflows" (rules 62
  and 64).
- **The "members with permission" who remove an organisation.**
  [Remove organizations from a Slack Connect channel](https://slack.com/help/articles/360026489273-Remove-organizations-from-a-Slack-Connect-channel)
  gives removing to "members with permission", and does not name the
  permission. The approval settings have one setting for both: "Who can
  approve requests and manage Slack Connect channels". Read: the people
  named to approve requests also remove organisations (rules 45 and 48).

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
  notify opens with "owners and admins can adjust" it, and says, at the
  workspace level, "If an org policy hasn't been set, Workspace Owners and
  Workspace Admins can adjust messaging permissions". Under "Available
  permissions" it says "Owners can choose who can use @channel and @here",
  and at its foot "Workspace Owners and Org Owners can set permissions for
  this feature. Workspace Admins have limited access." The same list gives
  admins one thing, "Owners and admins can choose if a warning message will
  display", which is what limited access would be. Its tip, that "owners
  and admins can change who can use @here or @channel to notify members in
  any channel other than the general channel", links to the page on one
  channel's posting permission, and is about that (rules 29 and 32).
  [Adjust channel management permissions](https://slack.com/help/articles/115004988303-Adjust-channel-management-permissions)
  lists "Notify a channel or workspace" among what "Workspace Owners and
  Org Owners can adjust". Read: Workspace Owners only (rule 67).
- **Changing a member to a guest.** The guest roles page says "Workspace
  Owners and Admins can switch any member to a guest role".
  [Change a member's role](https://slack.com/help/articles/218124397-Change-a-members-role)
  says they can "if the member only belongs to one workspace". Read: the
  page on changing roles (rule 9).
- **Who makes a channel for several workspaces.**
  [Manage multi-workspace channels](https://slack.com/help/articles/115004485887-Manage-multi-workspace-channels)
  has Org Owners and Org Admins "Choose who can create new multi-workspace
  channels", and names no default. The organisation table of Permissions by
  role ticks "Create a multi-workspace channel" for Org Owners and Org
  Admins. For Workspace Owners, Workspace Admins and members it has a mark
  that its key gives as "Only if an Org Owner/Admin is also a member of the
  workspace", which does not fit those columns. Read: a setting of role
  types, with only the box of the organisation's roles ticked by default
  (rule 14).
- **Removing people from a channel one is not in.**
  [Remove someone from a channel](https://slack.com/help/articles/201898668-Remove-someone-from-a-channel)
  says "Workspace Owners and Admins can remove people from public
  channels". The settings are named "Remove other members from public
  channels they're a member of", and the same for private channels. Read:
  the settings' names, so removing takes being in the channel (rule 19).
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
- [Manage multi-workspace channels](https://slack.com/help/articles/115004485887-Manage-multi-workspace-channels):
  the organisation's setting of who creates a channel for several
  workspaces.
- [Use channel management tools](https://slack.com/help/articles/360047512554-Use-channel-management-tools)
  and
  [Manage permissions for channel management tools](https://slack.com/help/articles/360052445454-Manage-permissions-for-channel-management-tools):
  the dashboard left out of scope above, what it does and who uses it.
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
- [Add people to a direct message](https://slack.com/help/articles/1500002969782-Add-people-to-a-direct-message):
  adding people, which makes "a new group DM that includes the new
  members".
- [Convert a group direct message to a private channel](https://slack.com/help/articles/217555437-Convert-a-group-direct-message-to-a-private-channel):
  who makes a group direct message a private channel: "By default, all
  members and Multi-Channel Guests".
- [Manage settings and permissions for Slack Connect direct messages](https://slack.com/help/articles/360060326994-Manage-settings-and-permissions-for-Slack-Connect-direct-messages):
  the settings left out of scope above.
- [Slack Connect guide](https://slack.com/help/articles/115004151203-Slack-Connect-guide--Work-with-external-organizations):
  channel ownership, what only the owning organisation does, direct
  messages across organisations by a shared channel or an invitation, group
  direct messages across organisations, and removing an app another
  organisation added.
- [Use Slack Connect to work with other companies in channels](https://slack.com/help/articles/360035092414-Use-Slack-Connect-to-work-with-other-companies-in-channels):
  inviting, "Can post & invite" and "Can only post", and people who "can
  only access the channels they've been invited to join".
- [Manage Slack Connect channel approval settings and invitation requests](https://slack.com/help/articles/115005912706-Manage-Slack-Connect-channel-approval-settings-and-invitation-requests):
  who approves invitation requests: on the Pro and Business+ plans
  "Workspace Owners and Admins (and anyone else they've granted permission
  to)", on the Enterprise plans "Org Owners and Org Admins (and anyone else
  they've granted permission to)".
- [Remove organizations from a Slack Connect channel](https://slack.com/help/articles/360026489273-Remove-organizations-from-a-Slack-Connect-channel):
  removing other organisations, leaving as an organisation, who does so on
  each plan, and direct messages that go on while another channel is
  shared.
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
  organisation, who may use an app, "all members and guests in the
  workspace where they're installed" by default, and where it may be added.
- [Guide to Slack Workflow Builder](https://slack.com/help/articles/360035692513-Guide-to-Slack-Workflow-Builder):
  who builds and uses workflows, "anyone in your workspace or Enterprise
  organization", and who manages them.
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

Read on 7 December 2026. Quotations are word for word, with Slack's curly
apostrophes written plain.

## The facts

| Key | From | Means |
| --- | ---- | ----- |
| `cmd` | context | `load`, `create`, `remove`, `update`, or a named action such as `archive`, `mention` or `run` |
| `kind` | context | the kind of entity: `channel`, `message`, `membership`, `account`, `invitation`, `app`, `channelApp`, `workflow`, `connection`, `connectInvitation`, `setting`, `workspace` |
| `enterprise` | context | whether the actor's own workspace is part of an Enterprise organisation |
| `newRole`, `newOrgRole` | context | the workspace role, or the organisation role, a change of role gives |
| `mention` | context | the part of a message asked about: `channel` (for `@channel` and `@here`) or `everyone` |
| `inviteApproval` | context | the setting: whether invitations need admin approval |
| `appApproval` | context | the setting: whether app approval is on |
| `<setting>.<type>` | context | one box of a "who may" setting: `yes` when it is ticked for the role type, absent when not. The settings: `createPublic`, `createPrivate`, `archive`, `unarchive`, `convertToPrivate`, `convertToPublic`, `deleteChannel`, `rename`, `removeFromPublic`, `removeFromPrivate`, `setPosting`, `mentionChannel`, `mentionEveryone`, `deleteOwn`, `connectInvite`, `convertGroupDm`, and the organisation's `createMultiWorkspace`. The types: `owner`, `admin`, `member`, `multiGuest`, `singleGuest`, `orgAdmin` |
| `orgMentionChannelLocked` | context | `yes` when the organisation has set a policy for `@channel` and not let workspaces edit it, `no` otherwise |
| `orgMentionChannel.<type>` | context | one box of that organisation policy |
| `app`, `appWhere`, `appAllowed.<channel>`, `appBlocked.<channel>` | context, for `addApp`, stored on the app | the app added to the channel; where it may be added: `all`, `only` or `except`; one fact for each channel listed |
| `invitationLive` | context, computed | whether the invitation is within its 30 days |
| `largeChannel` | context, computed | whether the channel has 10,000 members or more |
| `editWindowOpen` | context, computed | whether the editing window of the message is open |
| `tokenLive` | context, computed | whether the workflow token is within its 15 minutes |
| `actor` | actor | the person's id |
| `expired` | actor, computed | for a guest, or a workflow token a guest ran, whether the guest's deactivation date has passed |
| `channel`, `visibility`, `general`, `archived`, `postingBy`, `ownerOrg` | entity, or the channel a message, membership or app placement is in | the channel; `public`, `private`, `dm` or `groupDm`; the general channel; archived; who posts (`everyone`, `admins`, `listed`); the organisation that owns it |
| `workspace.<workspace>` | entity, as above | one fact for each workspace the channel is in |
| `multiWorkspace` | entity, computed | for a new channel, whether it lists more than one workspace, a count |
| `invitesRestricted`, `archiveRestricted`, `externalInvitesRestricted` | entity, as above | the channel's restrictions on adding people, on archiving by members, and on inviting external people |
| `allowChannelMentions`, `allowEveryoneMentions` | entity, as above | whether the channel's posting permission allows `@channel` and `@here`, and `@everyone` |
| `author`, `authorKind` | entity | who sent the message, and whether a `person` or a `bot` |
| `memberRole` | the account a membership is for | the role of the person added or removed |
| `guestChannel` | the account a membership is for | for a Single-Channel Guest, the channel they are already in, absent when there is none |
| `account`, `role`, `orgRole`, `workspace`, `ownerOrg` | entity | the account acted on, its workspace role, its organisation role, its workspace and organisation |
| `oneWorkspace` | entity, computed | for an account whose role changes, whether its person has an account in one workspace only, a count |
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
| `workflow`, `workspace`, `ownerOrg`, `workflowUse`, `workflowCopy` | entity | the workflow, its workspace and organisation, and who may use and who may copy it: `everyone` or `listed` |
| `workflowUser.<person>`, `workflowCopier.<person>` | entity | one fact for each person listed |
| `setting` | entity | the setting changed |

The application always passes `general`, `archived` and `visibility` for a
channel, and for a message, membership or app placement in one,
`guestChannel` when a Single-Channel Guest has a channel, `orgResolution`
when the organisation has resolved an app, and `appBlocked.<channel>` for
each channel an app is kept out of. Exclusions test them, and an exclusion
fails open when its fact is missing. It also always passes `enterprise`,
`orgMentionChannelLocked`, `oneWorkspace` and `multiWorkspace`; the grants
ask for their values, `yes` or `no`, so those fail closed.

`enterprise` is the plan of the actor's own organisation, whoever owns the
channel. In a Slack Connect channel that an Enterprise organisation owns, a
person of an organisation on another plan is asked under their own (rules
33, 45 and 48).

A list is passed as one fact for each member, with the list's name and the
member joined in the key: the list's name, a dot, and the member's id
(`peerIn.c-eng: yes`). The builder joins the same key from the actor's own
record, with the id the record holds (`listKey`). Values written into
patterns from records are ids: of people, workspaces, organisations,
channels and workflows. None is `*`, which a pattern would read as the
star (`Policy.no_policy_asks_for_star`). Keeping it so is the
application's part: see
[Escaping the star](../../README.md#escaping-the-star).

## The policy of an actor

`policyOf` builds the policy of a holder: a person, a bot, a user token or
a workflow token. It goes record by record, and puts the whole inside the
exclusions that hold for everyone (`globalExclusions`). A person holds one
account record for each workspace they are in, and the policies of those
records are merged (`Policy.ofRoles`), so each workspace's role holds only
in that workspace. The grants of a record are written with its workspace,
its organisation or one that shares a channel with it, a channel the
account is in, or another record the account holds. What Slack gives across
an organisation is written with the organisation: direct messages (rules 40
to 43), workflows (rule 64), and Slack Connect where the organisation is
one workspace (rules 44, 45 and 48). Everything else a workspace role
decides is held to its workspace or to a channel the account is in. The
Lean shows it for a person with a different role in each of two workspaces
(rules 33, 36 and 37).

| Record | Gives |
| ------ | ----- |
| account role | the role's fixed table, with the account's workspace, organisation or id written in: changing roles and deactivating or removing by the role of the account acted on, inviting, joining and reading public channels of the workspace, creating channels under the boxes of the role's types, and a channel in several workspaces, its own among them, under the organisation's box, for owners and admins adding people to its public channels, and deleting, renaming and converting them to private, `@everyone`, editing and deleting own messages in a channel of the workspace or one the account is in (`Permission.both`), direct and group direct messages by the organisation, role and workspace of the person written to, a group as a whole all of the account's organisation, for owners and admins with `enterprise: no` removing organisations and approving Slack Connect requests, installing apps and using those of the workspace, building workflows, running those of the organisation, and for an account that is not a guest copying them |
| account status | a deactivated account gives nothing; an invited one only accepting its invitations |
| guest role | everything else only with `expired: no`, by `Policy.both` |
| channel membership | reading the channel, posting under `postingBy: everyone` (and `admins` for owners and admins), leaving, naming a group direct message and making it a private channel by the box, adding and removing people, archiving, unarchiving, deleting, renaming, converting and setting the posting permission by the boxes, restricting and assigning managers and deleting others' messages for owners and admins, assigning managers for the organisation's roles, deleting bot messages and removing apps the account's organisation added for members, Slack Connect invitations, adding apps, a guest's direct messages with people in that channel, and a group as a whole all in that channel |
| Channel Manager assignment | archiving, renaming, adding and removing people, setting the posting permission, restricting adding people, archiving and external invitations, Slack Connect invitations, converting to private together with the role's own box to create a private channel (`Permission.both`), and assigning managers, put with the person's memberships by `Permission.both` |
| posting grant | posting where `postingBy: listed`, put with the person's memberships by `Permission.both` |
| delegation | for an account that is not a guest. App manager: installing apps not yet reviewed and resolving apps; Slack Connect approver: approving requests and removing organisations |
| managed workflow | editing it and changing its permissions |
| contact | direct messages with that person of another organisation |
| invitation | accepting it while `invitationLive: yes` |
| organisation, followed to its connections | for an account that is not a guest, `inviteTeammate` in each channel where the organisation may post and invite, put with the account's memberships by `Permission.both`; direct and group direct messages with each organisation it shares a channel with |
| organisation role | deactivating at the organisation level by the target's organisation role, changing the administrative workspace roles across the organisation and making a guest a member, changing organisation roles by the organisation role of the account, approving and restricting apps for the organisation, removing organisations and approving Slack Connect requests, creating public and private channels in several workspaces under the organisation's box, and setting the organisation's policy |
| the mention setting | `@channel` under the organisation's policy with `orgMentionChannelLocked: yes`, or under the workspace's with `orgMentionChannelLocked: no`, in a channel of the account's workspace or one the account is in (`Permission.both`); changing the workspace setting with `orgMentionChannelLocked: no` |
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
role, and no duty: Slack names members to those, and the builder gives a
guest nothing from a delegation. A person's organisation role is on each of
their account records. An account lists channels of its own workspace, and
of Slack Connect channels its organisation is connected to. The workspaces a channel lists
are workspaces of the organisation that owns it.

The builder compares no two values. So it does not leave an account's own
workspace out of a list of the organisation's workspaces, and rules 9 and
14, which ask for no workspace other than this one, take a computed fact.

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
| 9 | The owners and admins of a workspace change a guest to a member, or a member to a guest, only if the person is in one workspace; Org Owners and Org Admins make a guest a member whatever the workspaces, and make no one a guest by a change of role. | Computed fact | `oneWorkspace`, a count of the person's accounts; the organisation role's grant of `newRole: member` |
| 10 | Members invite new members, unless invitations need admin approval; owners and admins always may; guests never. | Covered | `inviteApproval: off` in the member's grant |
| 11 | Only owners and admins invite guests. | Covered | grants on `invitationRole` for owners and admins |
| 12 | An invitation is accepted only within 30 days of being sent or resent. | Computed fact | `invitationLive`, a time |

### Channels

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 13 | Members see and join any public channel of their workspace; guests do not. | Covered | grants on `visibility: public` and `workspace.<workspace>` for non-guest roles |
| 14 | Who creates a channel in several workspaces of the organisation is a setting of role types, by default Org Owners and Org Admins; members of each of those workspaces see and join it. Anyone else creates a channel in their own workspace and in no other. | Computed fact | `multiWorkspace`, a count of the workspaces a new channel lists; `createMultiWorkspace.<type>` in the grants on `multiWorkspace: yes`; the list `workspace.<workspace>` |
| 15 | A private channel, a direct message and a group direct message are reached only by their members. | Covered | each membership names its `channel` |
| 16 | Who creates a public or a private channel is a setting of role types; by default owners, admins and members. | Covered | one pattern for each of the actor's role types, on `createPublic.<type>` and `createPrivate.<type>` |
| 17 | A member of a channel adds people to it, unless the channel restricts invitations; then only owners, admins and its managers. Only people of the owning organisation. | Covered | `invitesRestricted: no` and `ownerOrg` in the membership's grant |
| 18 | Owners, admins and Channel Managers restrict who adds people to a channel. | Covered | the membership's grant for owners and admins; the assignment's |
| 19 | Who removes people from public and from private channels they are in is a setting of role types; by default owners and admins from public channels, and members from private ones; a channel's managers from theirs. | Covered | `removeFromPublic.<type>`, `removeFromPrivate.<type>` in the membership's grant; the assignment's grant |
| 20 | Members archive and unarchive channels they are in, if a setting ticks their role type. | Covered | `archive.<type>` and `unarchive.<type>` in the membership's grant |
| 21 | In an Enterprise organisation, a Channel Manager may keep members from archiving the channel; owners, admins and managers still may. | Covered | `archiveRestricted: no` in the plain types' grant |
| 22 | Who deletes and who renames a channel are settings of role types, by default owners and admins: across the public channels of their workspace, and otherwise the channels they are in. | Covered | `deleteChannel.<type>` and `rename.<type>`, with `workspace.<workspace>` and `visibility: public`, or with the membership's `channel` and `ownerOrg` |
| 23 | A Channel Manager archives and renames the channels assigned to them, whatever the settings. | Covered | the assignment names its `channel` |
| 24 | Who converts a public channel to private is a setting of role types, by default owners and admins; a Channel Manager may, if their role may create a private channel. | Covered | `convertToPrivate.<type>`; `Permission.both` of the assignment and `createPrivate.<type>` |
| 25 | Who converts a private channel to public is a setting of role types, by default Workspace Owners, and Org Owners and Org Admins. | Covered | `convertToPublic.<type>`, the organisation types with `ownerOrg` |
| 26 | The general channel is not archived, deleted, made private or left, no one is removed from it, and no external people are invited to it. | Covered | an exclusion around the whole policy |
| 27 | Workspace Owners and Admins, Org Owners and Org Admins, and Channel Managers assign Channel Managers for channels they are in. | Covered | the membership's grant for owners, admins and the organisation's roles; the assignment's, put with the memberships by `Permission.both` |

### Messages

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 28 | A member of a channel posts in it, in their own name, under its posting permission: everyone, owners and admins, or the people listed, who must also be in the channel. | Covered | `postingBy` and `author` in the membership's grant; the posting grant put with the memberships by `Permission.both` |
| 29 | Who sets a channel's posting permission is a setting of role types, by default owners, admins and members, and the channel's managers; in a Slack Connect channel only people of the owning organisation. | Covered | `setPosting.<type>` and `ownerOrg` in the membership's grant |
| 30 | An archived channel is closed to new activity: no posting, editing, deleting messages, mentions, adding or removing people, joining or leaving, renaming, converting, restricting, setting posting, invitations or apps. It is still read, unarchived and deleted by those who may. | Covered | an exclusion of each such action with `archived: yes` around the whole policy |
| 31 | `@channel` and `@here` follow a setting of role types, by default owners, admins and members, by the role a person holds in the channel's workspace, or in their own for a Slack Connect channel they are in; a bot or token with `chat:write` uses them where it may post. | Covered | `mentionChannel.<type>`, in a channel of the account's workspace or one the account is in; the scope's grant |
| 32 | A channel's posting permission may turn off `@channel` and `@here`, and in the general channel `@everyone`. | Covered | `allowChannelMentions: yes` and `allowEveryoneMentions: yes` in every grant |
| 33 | In an Enterprise organisation, in a channel of 10,000 members or more, only owners and admins use `@channel` and `@here`, each where their role holds (rule 31). | Computed fact | `largeChannel`, a count, or `enterprise: no` |
| 34 | `@everyone` is used only in the general channel, under a setting of role types. | Covered | grants on `general: yes` and `mentionEveryone.<type>` |
| 35 | A person edits their own message any time, never, or within the time the workspace sets. | Computed fact | `editWindowOpen`, a time; `author`, in a channel of the account's workspace or one the account is in |
| 36 | A person deletes their own message if a setting ticks their role type: the role they hold in the channel's workspace, or in their own for a Slack Connect channel they are in. | Covered | `author` and `deleteOwn.<type>`, in a channel of the account's workspace or one the account is in |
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
| 70 | A direct message or group direct message is outside channels: it is not archived, deleted or managed, it has no posting permission, and no one is removed from it. Adding people makes a new group direct message, and is asked as starting one (rules 40 to 43). Anyone in a group direct message names it. | Covered | an exclusion of each such action with `visibility: dm` or `groupDm` around the whole policy; the membership's grant of `rename` with `visibility: groupDm` |
| 71 | Who makes a group direct message a private channel is a setting of role types, by default owners, admins, members and Multi-Channel Guests; it takes being in the group direct message. | Covered | `convertGroupDm.<type>` and `visibility: groupDm` in the membership's grant |

Rules 70 and 71 were added after the others had their numbers, and keep
their own.

### Slack Connect

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 44 | Only the organisation that owns a Slack Connect channel removes other organisations from it. | Covered | `ownerOrg` with the account's organisation written in |
| 45 | Those who manage Slack Connect for an organisation remove it from a shared channel, and other organisations under rule 44: a workspace's owners and admins, in an Enterprise organisation Org Owners and Org Admins instead, and in both the members they name. | Covered | `connectedOrg` with the account's organisation written in, in the workspace role's grant with `enterprise: no`, the organisation role's grant, and the delegation's |
| 46 | A member sends a Slack Connect invitation to a channel of their organisation that they are in, if a setting ticks their role type; guests never. | Covered | `ownerOrg` and `connectInvite.<type>` in the membership's grant |
| 47 | A Channel Manager may keep members from inviting external people; owners, admins and managers still may. | Covered | `externalInvitesRestricted: no` in the plain types' grant |
| 48 | The people of rule 45 approve Slack Connect invitation requests sent from their organisation. | Covered | `fromOrg` in the same three grants |
| 49 | People of an external organisation invite their teammates to a channel they are in, only where their organisation may post and invite; its guests do not. | Covered | the organisation's connection, followed, for accounts that are not guests, put with the memberships by `Permission.both` |
| 50 | Only people of the organisation that added an app remove it from a Slack Connect channel. | Covered | `addedBy` with the account's organisation written in, in the membership's grant |

### Apps and tokens

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 51 | Members install apps; with app approval on, only approved apps, and owners, admins and app managers also apps not yet reviewed; no one an app restricted in the workspace or by the organisation; guests none. | Covered | grants on `appApproval` and `approval`; exclusions of `approval: restricted` and `orgResolution: restricted` around the whole |
| 52 | Workspace Owners and app managers approve or restrict an app that the organisation has not resolved. | Covered | an exclusion of `orgResolution: *` on that grant |
| 53 | Org Owners and Org Admins approve or restrict an app for the organisation. | Covered | the organisation role's grant with `ownerOrg` |
| 54 | An app is used in the workspace it is installed in, by those the organisation chooses: everyone, no one, or the people listed. | Covered | `workspace` with the account's workspace written in, `appUse`, and the account's id in `appUser.<person>` |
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
| 64 | Who uses and who copies a workflow is each its own permission: everyone of the organisation it belongs to, or the people of it listed. A guest copies none. | Covered | `ownerOrg` with the account's organisation written in, `workflowUse` and `workflowCopy`, and the account's id in `workflowUser.<person>` and `workflowCopier.<person>`; the copy's grant for the non-guest roles |
| 65 | A guest runs a workflow only if they may use it and may do each of its steps. | Covered | the run and each step asked as its own question |

### The Enterprise organisation

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 66 | An organisation's policy, set by Org Owners, overrides the workspace's setting, unless it lets workspaces edit the setting. | Covered | `orgMentionChannelLocked: yes` in the organisation's grant, `no` in the workspace's |
| 67 | Workspace Owners change the setting only while the organisation has not locked it. | Covered | `orgMentionChannelLocked: no` in the change's grant |
| 68 | Org Admins and Org Owners deactivate accounts up to Workspace Owners; only the Org Primary Owner deactivates Org Owners and Org Admins; no one a Primary Owner. | Covered | grants on `role` and `orgRole`; an exclusion around the whole |
| 69 | Org Admins promote people to Org Admin; Org Owners also promote to Org Owner and demote Org Admins; the Org Primary Owner also demotes Org Owners. Org Owners and Org Admins change the administrative workspace roles, owner, admin and member, in every workspace of the organisation, and demote no Workspace Primary Owner. | Covered | the organisation role's table of `orgRole` and `newOrgRole` pairs, and of `role` and `newRole`, with `ownerOrg` |

## Failings

**A time.** Rules 6, 12, 35 and 59. Each asks whether now is before a
deadline: a guest's deactivation date, the end of an invitation's 30 days,
the end of the editing window, the end of a workflow token's 15 minutes.
The rule tests a value for equality and puts no two values in order
(`Policy.no_policy_orders_two_numbers`, applied in `no_policy_sees_deadline`).
The way round: the application works out the comparison and passes a fact
(`expired`, `invitationLive`, `editWindowOpen`, `tokenLive`).

**A count.** Rule 33 asks whether a channel has 10,000 members or more: a
count against a threshold, and no policy puts two numbers in order
(`Policy.no_policy_orders_two_keys`). The way round: the application counts
and passes `largeChannel`. Rule 8 is not of this kind: a Single-Channel
Guest has at most one channel, stored on the account, and an exclusion of
`guestChannel: *` refuses the addition while there is one.

**No other workspace.** Rules 9 and 14. A workspace's owners and admins
make a guest a member only if the person is in no workspace other than
this one, and a member's new channel is in no workspace other than their
own. The workspaces can be passed one fact each, but a pattern asks only
for the facts it names, so a grant on this workspace does not stop at a
second one. An exclusion would have to name each other workspace. Saying
which are other relates the listed workspaces to this one, and no policy
relates two facts (`Policy.no_policy_relates_two_keys`). The builder
compares no two values either, so it cannot write the organisation's
workspaces in with this one left out. The way round: the application
counts, and passes `oneWorkspace` for the person and `multiWorkspace` for
the channel. The Lean shows the policy resting on the count: a channel in
two workspaces, passed as in one, is allowed to a member.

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
person on both sides, and each side's channel to one in a workspace the
person has an account in, or one they are in, and nothing else: an edit
that moves a message into another such channel, even a private one the
person is not in, passes, as an example in the Lean shows. Slack's edit
changes the text alone. The way round: the application checks that only the
text changes, a computed fact on which fields an update changes.

**A message with a mention is two checks.** Rules 28 and 31. Posting a
message with `@channel` asks whether the person may post it, and whether
they may use the mention. The mention check alone asks that the channel
is in a workspace the person has an account in, or is one they are in, and
not that the person is in it: the Lean shows `ben` allowed the mention in
`c-plans`, which he is not in, and refused the post. The application asks
both, and goes ahead only when both answer yes.

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1 to 5, 7, 8, 10, 11, 13, 15 to 32, 34, 36 to 42, 44 to 58, 60 to 71 | 63 |
| Computed fact | 6, 9, 12, 14, 33, 35, 43, 59 | 8 |
| Not covered | none | 0 |

Covered: 5 + 2 + 2 + 1 + 18 + 1 + 7 + 15 + 12 = 63. 63 of 71 rules are
covered: 63 / 71 = 0.887, 89%. With computed facts, 63 + 8 = 71 of 71:
71 / 71 = 1.00, 100%.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.Slack
```

The Lean is [`SenecaAccess/Coverage/Slack.lean`](../../SenecaAccess/Coverage/Slack.lean).
