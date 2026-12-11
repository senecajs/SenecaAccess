# Coverage: the permission model of Slack

The permission model of one Slack workspace, with its guests, Slack Connect
channels, apps, workflows and the Enterprise organisation above it, built
with the entity check as it stands. Of 71 rules, 51 are covered: 72%. With
derived values, all 71 are decided: 100%.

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
Guests, Single-Channel Guests, and Org Owners and Org Admins together. Each
box is a field of its own, stored on the record of the workspace
(`@workspace.archive_member`). The organisation's setting of who creates a
channel for several workspaces is stored the same way, on the record of the
organisation. Where a table marks a box "Available only if a
Workspace Owner chooses", the box is read as not ticked by default, in
every table.

Left out, and why:

- **Billing and plan limits.** Not about access: which plan has guests, the
  number of Single-Channel Guests a paid member allows, invitation limits,
  the Billing page.
- **Limits on the size of a thing.** An invite link used by up to 400
  people, up to 100 Channel Managers, up to 250 organisations in a channel,
  up to 100 people named in a posting permission. Each is a count, decided
  as rule 33 is, with a derived value. They are capacities, and are not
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
- **Whose setting decides for an Org Owner or Org Admin.** The pages do not
  say which workspace's setting holds when an Org Owner or Org Admin acts
  on a channel, as in converting a private channel to public. The Lean
  takes the workspace the message names, which the channel must lie in and
  the person must hold an account in (rule 25).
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
  table marks it "only if a Workspace Owner chooses". Read as that note is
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
  Admins. For Workspace Owners, Workspace Admins and members it has a sign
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

Each key is under its mark: none for a key of the message, `@` for a field
stored on a record, `%` for a value the application derives, and `$` for a
system value, a fact about the request that the core fills. The message is
what the sender writes. The record `actor` holds the fields stored about
the person who acts; here that is the person's id alone. No pattern tests
a fact about the request that the system establishes, such as how the
person signed in or with a second factor, so the analysis takes the core to
fill no system value, and no pattern has a `$` key. Two facts of that kind
bear on an answer without being a key. Which kind of holder acts, a person,
a bot, a user token or a workflow token, decides whose policy is checked:
each is an actor with records of its own, and the policy is built from
those (`policyOf`). And the channels a workflow token borrows from, the one
its workflow was run from among them, are on the token's record and are
written into its policy (rules 60 and 61). The workspace a person acts in
is not such a fact here: the message names it, and every grant of an
account asks for that account's own. Stored fields and derived values are
passed with the entity's facts.

| Key | From | Means |
| --- | ---- | ----- |
| `cmd` | message | `load`, `create`, `remove`, `update`, or a named action such as `archive`, `mention` or `run` |
| `name` | message | the kind of entity: `channel`, `message`, `membership`, `account`, `invitation`, `app`, `channelApp`, `workflow`, `connection`, `connectInvitation`, `setting`, `workspace` |
| `workspace` | message | the workspace the sender acts in, which the sender names; every grant of an account asks for that account's own |
| `new_role`, `new_org_role` | message | the workspace role, or the organisation role, a change of role asks for |
| `mention` | message | the part of a message asked about: `channel` (for `@channel` and `@here`) or `everyone`. The application asks the mention question once for each mention in the text posted, with the mention it found, so a post is never checked for a mention it does not hold and never escapes the check for one it does |
| `shared_channel` | message | for a new direct or group direct message, the channel the sender names as shared |
| `app` | message | for `addApp`, the app added to the channel |
| `@actor.id` | stored on `actor` | the id of the person who acts |
| `@workspace.enterprise` | stored on `workspace` | whether the workspace the message names is part of an Enterprise organisation |
| `@workspace.invite_approval` | stored on `workspace` | whether invitations need admin approval |
| `@workspace.app_approval` | stored on `workspace` | whether app approval is on |
| `@workspace.<setting>_<type>` | stored on `workspace` | one box of a "who may" setting, `true` when ticked. The settings: `create_public`, `create_private`, `archive`, `unarchive`, `convert_to_private`, `convert_to_public`, `delete_channel`, `rename`, `remove_from_public`, `remove_from_private`, `set_posting`, `mention_channel`, `mention_everyone`, `delete_own`, `connect_invite`, `convert_group_dm`. The types: `owner`, `admin`, `member`, `multi_guest`, `single_guest`, `org_admin` |
| `@org.mention_channel_locked` | stored on `org` | `true` when the organisation has set a policy for `@channel` and not let workspaces edit it |
| `@org.mention_channel_<type>` | stored on `org` | one box of that organisation policy |
| `@org.create_multi_workspace_<type>` | stored on `org` | one box of the organisation's setting of who creates a channel for several workspaces |
| `@id` | stored on a workspace | for deleting a workspace or transferring it, the workspace |
| `@id`, `@visibility`, `@general`, `@archived`, `@posting_by`, `@owner_org` | stored on the channel checked | the channel; `public`, `private`, `dm` or `groupDm`; the general channel; archived; who posts (`everyone`, `admins`, `listed`); the organisation that owns it |
| `@invites_restricted`, `@archive_restricted`, `@external_invites_restricted` | stored on the channel checked | its restrictions on adding people, on archiving by members, and on inviting external people |
| `@allow_channel_mentions`, `@allow_everyone_mentions` | stored on the channel checked | whether its posting permission allows `@channel` and `@here`, and `@everyone` |
| `@channel` | stored on a message, membership, app placement or connection | the channel it is in |
| `@channel.visibility`, `@channel.general`, `@channel.archived`, `@channel.posting_by`, `@channel.owner_org`, `@channel.invites_restricted`, `@channel.allow_channel_mentions`, `@channel.allow_everyone_mentions` | stored on `channel` | the same fields, of the channel the entity is in |
| `@author`, `@author_kind` | stored on a message | who sent it, and whether a `person` or a `bot` |
| `@member.role`, `@member.guest_channel` | stored on `member` | for a membership, the role of the person added or removed, and for a Single-Channel Guest the channel they are already in, `none` when there is none |
| `@id`, `@role`, `@org_role`, `@workspace`, `@owner_org` | stored on an account | the account acted on, its workspace role, its organisation role, its workspace and organisation |
| `@peer.id`, `@peer.role`, `@peer.org` | stored on `peer` | for a new direct or group direct message, the person written to, their role and their organisation |
| `@id`, `@role`, `@workspace` | stored on an invitation | the invitation, the role it invites to, and its workspace |
| `@id`, `@workspace`, `@owner_org`, `@approval`, `@org_resolution`, `@use` | stored on an app | the app; its workspace and organisation; `approved`, `restricted` or `none` in the workspace; the organisation's resolution, `none` when it has none; who may use it: `everyone`, `listed` or `none` |
| `@app.where` | stored on `app` | for `addApp`, where the app may be added: `all`, `only` or `except` |
| `@id`, `@added_by` | stored on an app placement | the app, and the organisation that added it to the channel |
| `@owner_org`, `@connected_org` | stored on a connection | the owner of the shared channel, and the organisation connected |
| `@id`, `@from_org` | stored on a Slack Connect invitation request | the request, and the organisation it was sent from |
| `@id`, `@workspace`, `@owner_org`, `@use`, `@copy` | stored on a workflow | the workflow, its workspace and organisation, and who may use and who may copy it: `everyone` or `listed` |
| `@id`, `@owner_org` or `@workspace` | stored on a setting | the setting changed (`orgMentionChannel`, `mentionChannel`), and the organisation or workspace it belongs to |
| `%in_workspace` | derived | whether the channel lies in the workspace the message names, from the list of workspaces the channel lies in |
| `%multi_workspace` | derived | whether the channel lies in more than one workspace, a count of that list |
| `%large_channel` | derived | whether the channel has 10,000 members or more, a count of its members |
| `%one_workspace` | derived | for an account whose role changes, whether its person has an account in one workspace only, a count of their accounts |
| `%expired` | derived | whether the account the person holds in the workspace the message names is a guest account whose deactivation date has passed, and likewise the account of the person who ran a workflow token, from that account's date and the clock; `false` for an account that is not a guest's. A guest in two workspaces with two dates has one value for each |
| `%invitation_live` | derived | whether the invitation is within its 30 days, from when it was sent or last resent and the clock |
| `%edit_window_open` | derived | whether the message's editing window is open, from the workspace's setting, when the message was sent and the clock |
| `%token_live` | derived | whether the workflow token is within its 15 minutes, from when it was issued, whether its step has ended, and the clock |
| `%peer_in_workspace` | derived | whether the person written to has an account in the workspace the message names, from their accounts |
| `%peer_in_channel` | derived | whether the person written to is in the channel the message names as shared, from their channels |
| `%all_in_org` | derived | for a new group direct message as a whole, whether every other person is of the organisation of the workspace the message names |
| `%all_in_channel` | derived | for a new group direct message as a whole, whether every other person is in the channel the message names as shared |
| `%app_listed` | derived | for `addApp`, whether the channel is among those the app's setting lists |

Named records: `actor`, the person who acts; `workspace` and `org`, the
settings of the workspace the message names and of its organisation;
`channel`, the channel the entity is in; `member`, the account a membership
is for; `peer`, the person a direct message is written to; and `app`, the
app added to a channel. A record reached by a link is passed under a flat
name of its own. For each record passed with the entity, the core writes
the key that says it was passed, as `@channel.: true`, and the Lean writes
it with the record. `workspace` and `org` are passed with every entity,
`member` with a membership, and `peer` with a new direct message, or a new
group direct message, that is checked for one person written to. A group
direct message checked as a whole is passed no `peer`: what it asks of the
others is derived (`%all_in_org`, `%all_in_channel`).

The names meet the seven conditions that the check tests (`WellNamed`),
which cover every name the calling code passes: each field of the actor's
record, of an entity and of each record has a field name, each record is
passed under a field name, no two records are passed under one name, no
record passed with the entity is named `actor`, and each derived value's
name is a name by the grammar. Where a name breaks one, an implementation
gives an error that names it, and no answer (`Policy.check`,
`NameError`). The check does not test the names of the system values,
which the core fills. The Lean checks the seven conditions for every name
the analysis passes, taken together: the fields of the actor's record, the
fields of an entity, each record with its fields, and the derived values.
It shows `ben` reading a message from what the application passes, and an
error where a record passed with the message is named `actor`.

The exclusions test the fields `@general`, `@archived` and `@visibility` of
a channel checked, the same fields of the record `channel`, `@role` and
`@org_role` of an account, `@approval` and `@org_resolution` of an app, and
`@app.where` of the record `app`. So the records an exclusion tests are
`channel` and `app` (`testedRecords`), and every check passes both, with no
fields where the entity has none: a channel checked is in no channel, and
an account, an app or a workflow is passed both empty.
`excludedRecords_mem_testedRecords` checks, for the policy of every holder
of the world and of each the rules build from them, that every record of
`Policy.excludedRecords` is one of the two. The application passes each
record with a value for each field tested: a yes or no field as `true` or
`false`, and `@org_resolution` as `none` when the organisation has not
resolved the app.

A record that is not passed counts as left out: a pair of an exclusion that
tests one of its fields counts as met, and the exclusion applies wherever
the rest of its pattern matches. The Lean shows a post of `ben`'s in
`c-eng`, allowed with the record `channel` passed whole. With the record
not passed, the exclusion of a post in an archived channel applies. Passed
with no fields, the record keeps that exclusion from applying. His own
grants refuse the post in both cases, as the next paragraphs say, so the
Lean also puts a grant of everything under the same exclusions: there the
post is refused with the record not passed, and allowed with it passed with
no fields. With the record `app` not passed and `%app_listed` left out, the
exclusion of rule 55 applies to adding any app, and the Lean shows that
exclusion alone in the same way.

A field missing from the entity checked or from a record that was passed is
absent, and not left out: it does not meet an exclusion, so the exclusion
lets the request through. Without a guard, each would let through the
following: without `@general`, the general channel archived or left;
without `general` in the record `channel`, someone removed from it; without
`@archived`, an archived channel's posting permission set; without
`archived` in the record `channel`, a post in an archived channel; without
`@visibility`, a group direct message archived; without `visibility` in the
record `channel`, someone added to a group direct message; without
`@org_resolution`, an app the organisation restricted installed; without
`@approval`, with approval off, an app the workspace restricted installed;
without `@org_role`, outside an Enterprise organisation, the Org Primary
Owner deactivated by `@role` alone. The Lean shows each case, as facts the
application must never pass, and each is refused.

The policy shuts each of these. Every grant of an action that an exclusion
guards asks that the field tested has a value, with the star
(`@channel.archived: *`), unless it already asks for a value of it
(`guardKeys`, written into `acting`). The install grants ask for the safe
values, `@approval` of `none` or `approved` and `@org_resolution` of `none`
or `approved`, as rule 52 asks for `@org_resolution: none`. What rests on
the application is that each value passed is true: a field passed as
`false` when it is `true` is believed.

Three fields are safe missing without a guard, because every grant that
could be guarded asks for them: `@role` (every grant of a change of role, a
deactivation or a removal), `@app.where` (every grant of `addApp`) and
`@member.guest_channel` (the grant that adds a Single-Channel Guest asks for
`none`). `@org_role` missing mattered only under
`@workspace.enterprise: false`, where the workspace's grants decide by
`@role`; the guard shuts it there too. The grants ask for the boxes of
`workspace` and `org`, `@workspace.enterprise` and
`@org.mention_channel_locked` by their values, so a record that is not
passed, or is passed without the field, refuses. No exclusion tests
`workspace`, `org`, `member` or `peer`.

Where an exclusion tests a derived value, the value left out counts as met:
the exclusion of an app for all but the channels listed refuses when
`%app_listed` is missing. A grant that asks for a derived value, or for a
field of a record that is not passed, gives nothing when it is missing.

A list the actor holds is the actor's records: one pattern for each channel
a person is in, each channel they manage, each contact, each managed
workflow. A listing that names the actor is read the same way throughout,
as a record the person holds, wherever Slack shows the list: being listed
to post in a channel, to use an app, or to use or to copy a workflow. So the
maintainer ruled on 2026-12-09, and rules 28, 54, 63 and 64 are covered on
that ground. A
list that relates the entity to something other than the actor is a list
the entity holds, and is met by a derived value: the workspaces a channel
lies in (`%in_workspace`, `%multi_workspace`), the accounts of a person
(`%one_workspace`, `%peer_in_workspace`), the channels of the person
written to (`%peer_in_channel`), the people of a group (`%all_in_org`,
`%all_in_channel`), and the channels an app may be added to
(`%app_listed`). Where the actor's list meets the entity's, the message
names the one acted under (`workspace: w-two`, `shared_channel: c-eng`), and
the derived value answers about that one.

Values written into patterns from records are ids: of people, workspaces,
organisations, channels and workflows. None is `*`, which a pattern would
read as the star (`Policy.no_policy_asks_for_star`). Keeping it so is the
application's part: see
[Escaping the star](../../README.md#escaping-the-star).

## The policy of an actor

`policyOf` builds the policy of a holder: a person, a bot, a user token or
a workflow token. It goes record by record, and puts the whole inside the
exclusions that hold for everyone (`globalExclusions`). A person holds one
account record for each workspace they are in, and the policies of those
records are merged (`Policy.ofRoles`). Every pattern an account gives asks
the message for the account's own workspace (`workspace`), so each
workspace's role holds only under that workspace's account. The grants of a
record are written with its workspace, its organisation or one that shares
a channel with it, a channel the account is in, or another record the
account holds. What a workspace role gives across its workspace asks for
`%in_workspace: true`. What Slack gives across an organisation asks for
`@owner_org` or `@peer.org`: direct messages (rules 40 to 43), workflows
(rule 64), and Slack Connect (rules 44, 45 and 48). The Lean shows it for a
person with a different role in each of two workspaces (rules 22, 33, 36
and 37).

A "who may" setting is a choice of role types: one field for each box
(`@workspace.archive_member`), and the builder writes one pattern for each
role type the actor holds, asking for `true` in that box (`bySetting`,
`settingKey`, `orgMentionKey`).

| Record | Gives |
| ------ | ----- |
| account role | the role's fixed table, with the account's workspace, organisation or id written in: changing roles by `@role` and `new_role`, with `%one_workspace: true` between member and guest; deactivating or removing by `@role` on `@workspace.enterprise`; inviting by `@role` on `@workspace.invite_approval`; joining and reading public channels with `%in_workspace: true`; creating channels with `%in_workspace: true` and `%multi_workspace: false` under the boxes of the role's types, and with `%multi_workspace: true` under the organisation's box; for owners and admins adding people to public channels with `%in_workspace: true`, and deleting, renaming and converting them to private; `@everyone`, editing own messages with `@author_kind: person` and `%edit_window_open: true` and deleting them under the box, where the role holds (`messageReach`, by `Permission.both`); direct and group direct messages by `@peer.org`, `@peer.role` and `%peer_in_workspace`; a group as a whole with `%all_in_org: true`; for owners and admins with `@workspace.enterprise: false` removing organisations and approving Slack Connect requests; installing apps by `@workspace.app_approval` and `@approval`, with `@org_resolution` of `none` or `approved`; using an app of the workspace with `@use: everyone`; building workflows; running those of the organisation with `@use: everyone`, and for an account that is not a guest copying them with `@copy: everyone` |
| account status | a deactivated account gives nothing; an invited one only accepting its invitations |
| guest role | everything else only with `%expired: false`, by `Policy.both` |
| channel membership | reading the channel, posting under `@channel.posting_by: everyone` (and `admins` for owners and admins), leaving, naming a group direct message and making it a private channel by the box, adding people by `@member.role` and `@channel.invites_restricted`, removing them, archiving, unarchiving, deleting, renaming, converting and setting the posting permission by the boxes, restricting and assigning managers and deleting others' messages for owners and admins, assigning managers for the organisation's roles, deleting bot messages and removing apps the account's organisation added for members, Slack Connect invitations, a guest's direct messages with `shared_channel` naming this channel and `%peer_in_channel: true`, and a group as a whole with `shared_channel` naming this channel and `%all_in_channel: true` |
| Channel Manager assignment | archiving, renaming, adding and removing people, setting the posting permission, restricting adding people, archiving and external invitations, Slack Connect invitations, converting to private together with the role's own box to create a private channel (`Permission.both`), and assigning managers, put with the person's memberships by `Permission.both` |
| posting grant | posting where `@channel.posting_by: listed`, put with the person's memberships by `Permission.both` |
| delegation | for an account that is not a guest. App manager: installing apps not yet reviewed, and approving and restricting apps with `@org_resolution: none`; Slack Connect approver: approving requests and removing organisations |
| managed workflow | editing it and changing its permissions, with `@owner_org` the account's organisation |
| listing | for each app the account is listed to use, using it with `@id`, `@workspace` the account's workspace and `@use: listed`; for each workflow it is listed to use, running it with `@id`, `@owner_org` the account's organisation and `@use: listed`; for each it is listed to copy, for an account that is not a guest, copying it with `@copy: listed` |
| contact | direct messages with that person of another organisation, by `@peer.id` |
| invitation | accepting it while `%invitation_live: true` |
| organisation, followed to its connections | for an account that is not a guest, `inviteTeammate` in each channel where the organisation may post and invite, put with the account's memberships by `Permission.both`; direct and group direct messages with each organisation it shares a channel with |
| organisation role | deactivating at the organisation level by `@role` and `@org_role`, changing the administrative workspace roles across the organisation and making a guest a member, changing organisation roles by `@org_role` and `new_org_role`, approving and restricting apps for the organisation, removing organisations and approving Slack Connect requests, creating public and private channels with `%multi_workspace: true` under the organisation's box, and for Org Owners setting the organisation's policy |
| the mention setting | `@channel` under the organisation's policy with `@org.mention_channel_locked: true`, or under the workspace's with `false`; for a type that is not an owner or admin type, with `%large_channel: false` or `@workspace.enterprise: false`; where the role holds (`messageReach`); for owners, changing the workspace setting with `@org.mention_channel_locked: false` |
| app placement | adding an app to a channel the account is in by `@app.where`: `all`, `only` with `%app_listed: true`, or `except`, inside an exclusion of `except` with `%app_listed: true` |
| bot | `Permission.both` of its scopes and its reach: the channels it is in, and with `chat:write.public` every public channel with `%in_workspace: true`; and deleting its own messages |
| user token | `Policy.both` of the person's policy and the token's scopes |
| workflow token | `Policy.both` of `%token_live: true` with the bot's scopes, put by `Permission.both` with the bot's reach and with reading the channels it was tripped from or that were picked in its form, when the person who ran it is in them, and for a guest who ran it, while `%expired: false` |

`messageReach` is where a role holds for a message: a channel with
`%in_workspace: true`, or a channel the account is in, which may be a
Slack Connect channel of another organisation.

A listing that names the person, a posting grant or a listing to use an app
or to use or copy a workflow, is taken as a record the person holds, as a
membership is, though the list is kept on the channel, the app or the
workflow. Following an account to its
organisation, and the organisation to its Slack Connect channels and the
organisations in them, follows stored links.

A list the store returns is checked one entity at a time, each as the load
of that entity: with the message that asks to load one, and not with the
message that asked for the list (`Policy.visible`). A list of messages is
checked with the load of a message under the workspace named, and shows
those of the channels the person is in (rule 15).

Where an action bears on several records, the application asks once for
each and goes ahead only when every answer is yes. Starting a group direct
message asks once for each other person (rules 40 to 42) and once for the
group as a whole (rule 43). Running a workflow asks once for the run and
once for each step, as the step's own question (rule 65).

The records are taken as Slack keeps them. A guest holds no organisation
role, and no duty: Slack names members to those, and the builder gives a
guest nothing from a delegation. A person's organisation role is on each of
their account records. An account lists channels of its own workspace, and
of Slack Connect channels its organisation is connected to. The workspaces
a channel lists are workspaces of the organisation that owns it.

Every grant an account gives is written by `acting`, which also asks that
each field an exclusion tests for the action has a value (`guardKeys`).

No plain `update` is granted on a channel, an account, an app or a
setting: archiving, renaming, converting, the posting permission and a
change of role are each made by their own message alone. The Lean shows a
plain update of a channel and of an account refused.

The builder never looks at the entity being checked, never compares two
values of the data, never counts, and never reads a clock.

Seven properties of `policyOf` are proved for every input, not only in the
examples: `deactivated_allows_nothing`, `expired_guest_allows_nothing`,
`primary_owner_never_deactivated`, `general_never_archived`,
`archived_never_posted`, `org_restricted_never_installed` and
`direct_message_outside_channels`. One theorem is about every policy:
`no_policy_sees_deadline`, for the failings below. The policy of every
actor of the world, and of each holder the rules build from them, is proved
to be one that can be defined (`Policy.Definable`); the kernel checks
each. For the same holders, `excludedRecords_mem_testedRecords` checks that
every record an exclusion tests is one that every check passes.

## Rules

### Accounts, roles and invitations

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 1 | Only the Primary Owner deletes the workspace or transfers its ownership. | Covered | a grant of the Primary Owner's role on `@id` |
| 2 | An admin promotes members to admin and manages guest roles; an owner also promotes to owner and demotes admins; only the Primary Owner demotes owners; a guest becomes an owner or admin only by first becoming a member. All in the admin's own workspace. | Covered | the role's table of `@role` and `new_role` pairs, with `@workspace` |
| 3 | Admins deactivate members and guests, owners also admins, the Primary Owner also owners; in an Enterprise organisation the same table removes them from a workspace instead. | Covered | the role's table of the target's `@role`, on `@workspace.enterprise` |
| 4 | A deactivated account may do nothing. | Covered | the account's status gives no grant |
| 5 | A person invited and not yet joined only accepts the invitation. | Covered | the account's status gives only the invitation's grant |
| 6 | A guest whose deactivation date has passed may do nothing. | Derived value | `%expired: false`, put with every grant by `Policy.both` |
| 7 | Owners and admins add guests to the public channels of their workspace and to the channels they are in; a member adds only a Multi-Channel Guest, and only to a private channel they are in. | Derived value | grants on `@member.role`, from the role with `%in_workspace: true`, and from the membership |
| 8 | A Single-Channel Guest is added to a channel only while in no other. | Covered | the grant that adds one asks for `@member.guest_channel: none` |
| 9 | The owners and admins of a workspace change a guest to a member, or a member to a guest, only if the person is in one workspace; Org Owners and Org Admins make a guest a member whatever the workspaces, and make no one a guest by a change of role. | Derived value | `%one_workspace`, a count of the person's accounts; the organisation role's grant of `new_role: member` |
| 10 | Members invite new members, unless invitations need admin approval; owners and admins always may; guests never. | Covered | `@workspace.invite_approval: false` in the member's grant |
| 11 | Only owners and admins invite guests. | Covered | grants on the invitation's `@role` for owners and admins |
| 12 | An invitation is accepted only within 30 days of being sent or resent. | Derived value | `%invitation_live`, a time |

### Channels

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 13 | Members see and join any public channel of their workspace; guests do not. | Derived value | grants on `@visibility: public` and `%in_workspace: true` for non-guest roles |
| 14 | Who creates a channel in several workspaces of the organisation is a setting of role types, by default Org Owners and Org Admins; members of each of those workspaces see and join it. Anyone else creates a channel in their own workspace and in no other. | Derived value | `%in_workspace` and `%multi_workspace`, a count of the workspaces a new channel lists; `@org.create_multi_workspace_<type>` in the grants on `%multi_workspace: true` |
| 15 | A private channel, a direct message and a group direct message are reached only by their members. | Covered | each membership names its channel in `@id` or `@channel` |
| 16 | Who creates a public or a private channel is a setting of role types; by default owners, admins and members. | Covered | one pattern for each of the actor's role types, on `@workspace.create_public_<type>` and `@workspace.create_private_<type>` |
| 17 | A member of a channel adds people to it, unless the channel restricts invitations; then only owners, admins and its managers. Only people of the owning organisation. | Covered | `@channel.invites_restricted: false` and `@channel.owner_org` in the membership's grant |
| 18 | Owners, admins and Channel Managers restrict who adds people to a channel. | Covered | the membership's grant for owners and admins; the assignment's |
| 19 | Who removes people from public and from private channels they are in is a setting of role types; by default owners and admins from public channels, and members from private ones; a channel's managers from theirs. | Covered | `@workspace.remove_from_public_<type>`, `@workspace.remove_from_private_<type>` in the membership's grant; the assignment's grant |
| 20 | Members archive and unarchive channels they are in, if a setting ticks their role type. | Covered | `@workspace.archive_<type>` and `@workspace.unarchive_<type>` in the membership's grant |
| 21 | In an Enterprise organisation, a Channel Manager may keep members from archiving the channel; owners, admins and managers still may. | Covered | `@archive_restricted: false` in the plain types' grant |
| 22 | Who deletes and who renames a channel are settings of role types, by default owners and admins: across the public channels of their workspace, and otherwise the channels they are in. | Derived value | `@workspace.delete_channel_<type>` and `@workspace.rename_<type>`, with `%in_workspace: true` and `@visibility: public`, or with the membership's `@id` and `@owner_org` |
| 23 | A Channel Manager archives and renames the channels assigned to them, whatever the settings. | Covered | the assignment names its channel in `@id` |
| 24 | Who converts a public channel to private is a setting of role types, by default owners and admins; a Channel Manager may, if their role may create a private channel. | Covered | `@workspace.convert_to_private_<type>`; `Permission.both` of the assignment and `@workspace.create_private_<type>` |
| 25 | Who converts a private channel to public is a setting of role types, by default Workspace Owners, and Org Owners and Org Admins. | Derived value | `@workspace.convert_to_public_<type>`; for the organisation types with `@owner_org` and `%in_workspace: true`, so the box read is that of a workspace the channel lies in and the person holds an account in |
| 26 | The general channel is not archived, deleted, made private or left, no one is removed from it, and no external people are invited to it. | Covered | an exclusion on `@general: true` or `@channel.general: true` around the whole policy |
| 27 | Workspace Owners and Admins, Org Owners and Org Admins, and Channel Managers assign Channel Managers for channels they are in. | Covered | the membership's grant for owners, admins and the organisation's roles; the assignment's, put with the memberships by `Permission.both` |

### Messages

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 28 | A member of a channel posts in it, in their own name, under its posting permission: everyone, owners and admins, or the people listed, who must also be in the channel. | Covered | `@channel.posting_by` and `@author` in the membership's grant; the posting grant put with the memberships by `Permission.both` |
| 29 | Who sets a channel's posting permission is a setting of role types, by default owners, admins and members, and the channel's managers; in a Slack Connect channel only people of the owning organisation. | Covered | `@workspace.set_posting_<type>` and `@owner_org` in the membership's grant |
| 30 | An archived channel is closed to new activity: no posting, editing, deleting messages, mentions, adding or removing people, joining or leaving, renaming, converting, restricting, setting posting, invitations or apps. It is still read, unarchived and deleted by those who may. | Covered | an exclusion of each such action with `@archived: true` or `@channel.archived: true` around the whole policy |
| 31 | `@channel` and `@here` follow a setting of role types, by default owners, admins and members, by the role a person holds in the channel's workspace, or in their own for a Slack Connect channel they are in; a bot or token with `chat:write` uses them where it may post. | Derived value | `@workspace.mention_channel_<type>`, where the role holds: `%in_workspace: true`, or a channel the account is in; the scope's grant |
| 32 | A channel's posting permission may turn off `@channel` and `@here`, and in the general channel `@everyone`. | Covered | `@channel.allow_channel_mentions: true` and `@channel.allow_everyone_mentions: true` in every grant |
| 33 | In an Enterprise organisation, in a channel of 10,000 members or more, only owners and admins use `@channel` and `@here`, each where their role holds (rule 31). | Derived value | `%large_channel`, a count, or `@workspace.enterprise: false` |
| 34 | `@everyone` is used only in the general channel, under a setting of role types. | Covered | grants on `@channel.general: true` and `@workspace.mention_everyone_<type>` |
| 35 | A person edits their own message any time, never, or within the time the workspace sets. | Derived value | `%edit_window_open`, a time; `@author` and `@author_kind: person`, where the role holds |
| 36 | A person deletes their own message if a setting ticks their role type: the role they hold in the channel's workspace, or in their own for a Slack Connect channel they are in. | Derived value | `@author` and `@workspace.delete_own_<type>`, where the role holds: `%in_workspace: true`, or a channel the account is in |
| 37 | Owners and admins delete other people's messages in public and private channels and group direct messages of their organisation that they are in, and not in a direct message; only where they hold that role. | Covered | the membership's grant on `@channel.visibility` and `@channel.owner_org`, from the record of that workspace |
| 38 | Members delete bot messages in channels they are in; guests do not. | Covered | `@author_kind: bot` in the membership's grant for non-guests |

### Direct messages

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 39 | A guest starts a direct message only with someone who shares a channel with them. | Derived value | each membership of the guest names its channel in `shared_channel`, with `%peer_in_channel: true` |
| 40 | A member starts a direct or group direct message with anyone of their organisation, even with no channel in common; in an Enterprise organisation, with a guest only if they share a workspace. | Derived value | `@peer.org`, `@peer.role`, and `%peer_in_workspace: true` for a guest, on `@workspace.enterprise` |
| 41 | A Multi-Channel Guest starts a group direct message only with people who each share a channel with them; a Single-Channel Guest starts none. | Derived value | the patterns of rule 39, asked once for each other person |
| 42 | A person starts a direct message with someone of another organisation only if the organisations share a Slack Connect channel, or one of the two accepted the other's invitation; a group direct message needs the shared channel. | Covered | `@peer.org` for each organisation followed from the stored connections; `@peer.id` for each contact the account holds |
| 43 | In a group direct message across organisations, everyone must be in at least one channel together. | Derived value | `%all_in_channel`, with `shared_channel` naming one of the actor's channels; `%all_in_org` within one organisation |
| 70 | A direct message or group direct message is outside channels: it is not archived, deleted or managed, it has no posting permission, and no one is removed from it. Adding people makes a new group direct message, and is asked as starting one (rules 40 to 43). Anyone in a group direct message names it. | Covered | an exclusion of each such action with `@visibility` or `@channel.visibility` `dm` or `groupDm` around the whole policy; the membership's grant of `rename` with `@visibility: groupDm` |
| 71 | Who makes a group direct message a private channel is a setting of role types, by default owners, admins, members and Multi-Channel Guests; it takes being in the group direct message. | Covered | `@workspace.convert_group_dm_<type>` and `@visibility: groupDm` in the membership's grant |

Rules 70 and 71 were added after the others had their numbers, and keep
their own.

### Slack Connect

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 44 | Only the organisation that owns a Slack Connect channel removes other organisations from it. | Covered | `@owner_org` with the account's organisation written in |
| 45 | Those who manage Slack Connect for an organisation remove it from a shared channel, and other organisations under rule 44: a workspace's owners and admins, in an Enterprise organisation Org Owners and Org Admins instead, and in both the members they name. | Covered | `@connected_org` with the account's organisation written in, in the workspace role's grant with `@workspace.enterprise: false`, the organisation role's grant, and the delegation's |
| 46 | A member sends a Slack Connect invitation to a channel of their organisation that they are in, if a setting ticks their role type; guests never. | Covered | `@owner_org` and `@workspace.connect_invite_<type>` in the membership's grant |
| 47 | A Channel Manager may keep members from inviting external people; owners, admins and managers still may. | Covered | `@external_invites_restricted: false` in the plain types' grant |
| 48 | The people of rule 45 approve Slack Connect invitation requests sent from their organisation. | Covered | `@from_org` in the same three grants |
| 49 | People of an external organisation invite their teammates to a channel they are in, only where their organisation may post and invite; its guests do not. | Covered | the organisation's connection, followed, for accounts that are not guests, put with the memberships by `Permission.both` |
| 50 | Only people of the organisation that added an app remove it from a Slack Connect channel. | Covered | `@added_by` with the account's organisation written in, in the membership's grant |

### Apps and tokens

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 51 | Members install apps; with app approval on, only approved apps, and owners, admins and app managers also apps not yet reviewed; no one an app restricted in the workspace or by the organisation; guests none. | Covered | grants on `@workspace.app_approval`, `@approval` of `none` or `approved`, and `@org_resolution` of `none` or `approved`; exclusions of `@approval: restricted` and `@org_resolution: restricted` around the whole |
| 52 | Workspace Owners and app managers approve or restrict an app that the organisation has not resolved. | Covered | a grant on `@org_resolution: none` |
| 53 | Org Owners and Org Admins approve or restrict an app for the organisation. | Covered | the organisation role's grant with `@owner_org` |
| 54 | An app is used in the workspace it is installed in, by those the organisation chooses: everyone, no one, or the people listed. | Covered | `@workspace` with the account's workspace written in, and `@use: everyone`; or, for each app the person is listed to use, a listing they hold that names the app's `@id` with `@use: listed` |
| 55 | The organisation chooses where an app is added: all channels, some, or all but some; a person adds it to a channel they are in. | Derived value | `@app.where`, with `%app_listed: true` in the grant for `only`, and in an exclusion for `except` |
| 56 | A bot reads and posts within its scopes, in the channels it is in, and with `chat:write.public` posts in any public channel of its workspace; it posts only where anyone may post. | Derived value | `Permission.both` of scopes and reach, with `%in_workspace: true` and `@channel.posting_by: everyone` |
| 57 | A bot deletes only the messages it posted. | Covered | `@author` with the bot's id written in |
| 58 | A user token does what both its person and its scopes allow. | Covered | `Policy.both` |
| 59 | A workflow token works for 15 minutes after it is issued. | Derived value | `%token_live`, a time |
| 60 | A workflow token reads a private channel its bot is not in, as though the bot were a member, when the person who ran it is in it and ran it from there; the bot's scopes still apply, and a guest who ran it lends nothing once expired. | Derived value | `Permission.both` of the scopes, the runner's memberships and the channel it was run from, with `%expired: false` for a guest runner |
| 61 | A channel picked in the workflow's form's channel picker is borrowed as the channel it was run from is. | Covered | the token's sources, put with the runner's memberships |

### Workflows

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 62 | Full members build workflows; guests do not. | Covered | a grant of the non-guest roles |
| 63 | The creator and the workflow managers edit a workflow, and change who manages, uses and copies it. | Covered | each managed workflow names its `@id`, with `@owner_org` the account's organisation |
| 64 | Who uses and who copies a workflow is each its own permission: everyone of the organisation it belongs to, or the people of it listed. A guest copies none. | Covered | `@owner_org` with the account's organisation written in, and `@use: everyone` or `@copy: everyone`; or, for each workflow the person is listed to use or to copy, a listing they hold that names its `@id` with `@use: listed` or `@copy: listed`; the copy's grants for the non-guest roles |
| 65 | A guest runs a workflow only if they may use it and may do each of its steps. | Covered | the run and each step asked as its own question |

### The Enterprise organisation

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 66 | An organisation's policy, set by Org Owners, overrides the workspace's setting, unless it lets workspaces edit the setting. | Covered | `@org.mention_channel_locked: true` in the organisation's grant, `false` in the workspace's |
| 67 | Workspace Owners change the setting only while the organisation has not locked it. | Covered | `@org.mention_channel_locked: false` in the change's grant |
| 68 | Org Admins and Org Owners deactivate accounts up to Workspace Owners; only the Org Primary Owner deactivates Org Owners and Org Admins; no one a Primary Owner. | Covered | grants on `@role` and `@org_role`; an exclusion around the whole |
| 69 | Org Admins promote people to Org Admin; Org Owners also promote to Org Owner and demote Org Admins; the Org Primary Owner also demotes Org Owners. Org Owners and Org Admins change the administrative workspace roles, owner, admin and member, in every workspace of the organisation, and demote no Workspace Primary Owner. | Covered | the organisation role's table of `@org_role` and `new_org_role` pairs, and of `@role` and `new_role`, with `@owner_org` |

## Failings

**A time.** Rules 6, 12, 35, 59 and 60. Each asks whether now is before a
deadline: a guest's deactivation date, the end of an invitation's 30 days,
the end of the editing window, the end of a workflow token's 15 minutes.
The rule tests a value for equality and puts no two values in order
(`Policy.no_policy_orders_two_numbers`, applied in
`no_policy_sees_deadline`). The way round: the application works out the
comparison and passes a derived value (`%expired`, `%invitation_live`,
`%edit_window_open`, `%token_live`). A rule is classed by its own
condition, as the maintainer ruled on 2026-12-09, and rule 60 stays as it
is: a guest who ran the token lends nothing once expired, which is its own
condition and a time.

**A count.** Rule 33 asks whether a channel has 10,000 members or more: a
count against a threshold, and no policy puts two numbers in order
(`Policy.no_policy_orders_two_numbers`). The way round: the application
counts and passes `%large_channel`. Rule 8 is not of this kind: a
Single-Channel Guest has at most one channel, stored on the account, and
the grant asks for `@member.guest_channel: none`.

**No other workspace.** Rules 9 and 14. A workspace's owners and admins
make a guest a member only if the person is in no workspace other than
this one, and a member's new channel is in no workspace other than their
own. A pattern asks only for the facts it names, so a grant on this
workspace does not stop at a second one. An exclusion would have to name
each other workspace. Saying which are other relates the listed workspaces
to this one, and no policy relates two facts
(`Policy.no_policy_relates_two_keys`). The builder compares no two values
either. The way round: the application counts, and passes `%one_workspace`
for the person and `%multi_workspace` for the channel. The Lean shows the
policy resting on the count: a channel in two workspaces, passed with
`%multi_workspace: false`, is allowed to a member.

**A list the entity holds.** Rules 7, 13, 14, 22, 25, 31, 36, 39, 40, 41,
43, 55 and 56. A key holds one value, and the entity holds a list that
relates it to something other than the actor: the workspaces a channel lies
in, the channels and workspaces of the person written to, the people of a
group, the channels an app may be added to. A pattern cannot ask whether a
value is among a list's members. The way round: the message names the one
acted under (`workspace`, `shared_channel`), and the application derives
whether it is among them (`%in_workspace`, `%peer_in_workspace`,
`%peer_in_channel`, `%all_in_channel`, `%all_in_org`, `%app_listed`). A
list that names the actor is not of this kind: it is a record the actor
holds, as the maintainer ruled on 2026-12-09, so rules 28, 54, 63 and 64
stay covered. The Lean shows one case: `adam`, an
admin of `w-acme` and a member of `w-two`, renames no channel that lies
only in `w-two`, under either account.

**One channel common to all.** Rule 43. In a group direct message across
organisations, everyone must be in one channel together. The rule cannot
be said over the list of people: a pattern asks only for the facts it
names, and a further person is a further fact that does not stop it
matching (`Permission.no_exception`). The way round: the message names the
channel, one the actor is in (`shared_channel`), and the application derives
whether every other person is in it (`%all_in_channel`). One question for
each other person does not decide the rule: the Lean shows three people of
three organisations who share a channel two by two, and then all three in
one, where every such question gets the same answer in both and Slack's
does not.

**What an edit changes.** Rule 35, beside its time. An edit is two checks,
of the message as stored and as written, and the rule does not relate them
(`Policy.AllowsOperation.update_mix`). The grant holds `@author` to the
person on both sides, and each side's channel to one where the person's
role holds, and nothing else: an edit that moves a message into another
such channel, even a private one the person is not in, passes, as an
example in the Lean shows. Slack's edit changes the text alone. The way
round: the application checks that only the text changes, a derived value
on which fields an update changes. Two fields are held on both sides by the
grant: `@author_kind: person`, so an edit does not mark the message a bot's,
which rule 38 lets any member delete; and for a workflow manager's update,
`@owner_org` the account's organisation, so the update does not move the
workflow to another organisation. No plain `update` is granted on a
channel, an account, an app or a setting.

**A message with a mention is two checks.** Rules 28 and 31. Posting a
message with `@channel` asks whether the person may post it, and whether
they may use the mention. The mention check alone asks that the channel
lies in the workspace named, or is one the person is in, and not that the
person is in it: the Lean shows `ben` allowed the mention in `c-plans`,
which he is not in, and refused the post. The application asks both, and
goes ahead only when both answer yes.

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1 to 5, 8, 10, 11, 15 to 21, 23, 24, 26 to 30, 32, 34, 37, 38, 42, 44 to 54, 57, 58, 61 to 71 | 51 |
| Derived value | 6, 7, 9, 12, 13, 14, 22, 25, 31, 33, 35, 36, 39, 40, 41, 43, 55, 56, 59, 60 | 20 |
| Not covered | none | 0 |

Covered: 5 + 1 + 2 + 7 + 2 + 5 + 1 + 1 + 2 + 1 + 11 + 2 + 11 = 51. 51 of
71 rules are covered: 51 / 71 = 0.718, 72%. With derived values, 51 + 20 =
71 of 71: 71 / 71 = 1.00, 100%.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.Slack
```

The Lean is [`SenecaAccess/Coverage/Slack.lean`](../../SenecaAccess/Coverage/Slack.lean).
