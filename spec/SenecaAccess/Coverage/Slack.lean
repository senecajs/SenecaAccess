import SenecaAccess.Coverage.Basic


/-!
# Coverage: the permission model of Slack

The permission model of Slack, as its public documentation states it, read
on 7 December 2026, tried on the entity check as it stands. Of 71 rules, 51
are covered (72%), and with derived values all 71 are decided (100%).
`docs/coverage/slack.md` lists the pages, the rules, and the share.

## The world

The workspace `w-acme` of the organisation `acme`, part of an Enterprise
organisation that also has the workspaces `w-two` and `w-other`, with the
organisations `globex` (workspace `w-globex`) and `initech` (workspace
`w-initech`) in a Slack Connect channel that `acme` owns, and `zeta`, which
shares no channel with `acme`. The workspace's record says
`@workspace.enterprise: true`. Rules 3, 33, 40, 44, 45 and 48 also try
`false`, a workspace that is not part of one.

* People: `paula` the Primary Owner, `olga` a Workspace Owner, `adam` a
  Workspace Admin, who is also a member of `w-two`, `mia` and `ben` members
  (`mia` manages `c-eng`, app requests and the workflow `wf-1`), `gina` a
  Multi-Channel Guest, `sam` a Single-Channel Guest, `dora` a deactivated
  member, `nina` invited and not yet joined, `oscar` an Org Owner, `oona` an
  Org Admin, `opal` the Org Primary Owner, `wes` a member of `w-two`,
  `gail` a Multi-Channel Guest of `w-other`, `xena` of `globex`, `gus` an
  admin of `globex`, `gwen` a guest of `globex`, `ivan` of `initech`, and
  `zed` of `zeta`.
* Channels: `c-general` the general channel, `c-eng` and `c-design`
  public, `c-plans` private, `c-board` private with invitations restricted,
  `c-deal` public and shared with `globex` and `initech`, `c-theirs` owned
  by `globex`, `c-old` archived, `c-notices` and `c-news` with posting
  limited, `c-x` of `w-two`, `c-all` in both `w-acme` and `w-two`, `d-mb` a
  direct message and `g-mbg` a group direct message.
* Apps: the bot `helper`, in `c-eng`, with `chat:write` and
  `channels:history`; the bot `herald`, in no channel, with `chat:write`
  and `chat:write.public`; the bot `relay`, in `c-eng`, which also has
  `groups:history`; user tokens; and workflow tokens run from a channel.

## The keys

The message holds `cmd`, `name`, and `workspace`, the workspace the sender
acts in. The sender names it, and every grant of an account asks for that
account's own, so naming a workspace gains nothing the person does not hold
there. Beyond those, the message holds what the sender asks for: `new_role`
and `new_org_role`, the role asked for; `mention`, which of `@channel` and
`@everyone`; `shared_channel`, the channel a direct message's sender names
as shared; and `app`, the app added to a channel.

The actor query holds the record `actor` and nothing else: `@actor.id`, the
id of the person who acts. No pattern tests a fact about the request that
the system establishes, such as how the person signed in, so the analysis
takes the core to fill no system value, and no `$` key is used. Two such
facts bear on an answer without being a key. Which kind of holder acts
decides whose policy is checked: a person, a bot, a user token and a
workflow token are each an actor with records of its own (`Holder`,
`policyOf`). And the channels a workflow token borrows from, the one its
workflow was run from among them, are on the token's record and are written
into its policy (`borrowed`).

The entity's facts are its stored fields (`@visibility`, `@role`), the
records passed with it (`@channel.`, `@member.`, `@peer.`, `@app.`, and
`@workspace.` and `@org.`, the settings of the workspace the message
names), and the values the application derives (`%in_workspace`,
`%expired`). For each record passed, the facts hold the key that says it
was passed, as `@channel.: true`. Every check passes the records that an
exclusion tests, `channel` and `app` (`testedRecords`), with no fields
where the entity has none: a channel is in no channel, and an account is
added to none. `excludedRecords_mem_testedRecords` checks that list against
the policy of every holder the analysis builds (`holders`). Each box of a "who may" setting is
a field of its own: `@workspace.archive_member` (`settingKey`,
`orgMentionKey`).

## The policy of an actor

`policyOf` builds the policy of a holder. It goes record by record. A
person holds one account record for each workspace they are in, and every
pattern an account gives asks the message for that workspace, so a person
has each workspace's role only in that workspace. An account gives the
patterns of its role, with its own workspace, organisation or id written
in. Each channel membership, Channel Manager assignment, posting grant,
delegation, managed workflow, contact, listing to use an app or to use or
copy a workflow, and Slack Connect connection of the account's organisation
gives patterns with its own channel, workflow,
person or organisation written in. A token gives what its scopes allow, put
with `Permission.both` or `Policy.both` with what the bot or the person may
reach. The whole is put inside the exclusions that hold for everyone
(`globalExclusions`).

A list the actor holds, such as the channels a person is in, is the actor's
records: one pattern for each. A listing that names the actor, such as the
people a channel's posting permission or an app's setting lists, is read the
same way, as a record the person holds. A list that relates the entity to
something other than the actor, such as the workspaces a channel lies in or
the channels an app may be added to, is met by a value the application
derives: whether the one named is among them. The builder never looks at
the entity being checked, never compares two values of the data, never
counts, and never reads a clock. Every grant an account gives is written by
`acting`, which also asks that each field an exclusion tests for the action
has a value (`guardKeys`), so a check made without it is refused.

## How to read the file

One section for each rule, in the numbering of the page, with its class.
Each has a case allowed and a near miss refused, proved by `decide`. Where a
derived value is left out, or a record an exclusion tests is not passed, an
exclusion that tests it still refuses and a grant that asks for it gives
nothing. A field missing from a record that was passed is absent, and an
exclusion that tests it does not apply. Where an action bears on several
records, it is asked once for each, and goes ahead only when every answer is
yes (rules 41, 43 and 65). A list checks each entity it returns as the load
of that entity (rule 15). After the rules, a section shows records left out
and the check of the names, and the last sections check the records every
check passes and prove that each actor's policy can be defined.
-/
namespace SenecaAccess.Coverage.Slack

open Patrun

set_option maxRecDepth 8192

/-! ## Records -/

/-- The roles of a workspace. -/
inductive Role where
  /-- The Workspace Primary Owner. There is one. -/
  | primaryOwner
  /-- A Workspace Owner. -/
  | owner
  /-- A Workspace Admin. -/
  | admin
  /-- A full member. -/
  | member
  /-- A Multi-Channel Guest. -/
  | multiGuest
  /-- A Single-Channel Guest. -/
  | singleGuest
  deriving DecidableEq

/-- The roles of an Enterprise organisation. -/
inductive OrgRole where
  /-- No organisation role. -/
  | none
  /-- An Org Admin. -/
  | orgAdmin
  /-- An Org Owner. -/
  | orgOwner
  /-- The Org Primary Owner. -/
  | orgPrimaryOwner
  deriving DecidableEq

/-- Where an account stands. -/
inductive Status where
  /-- The account is active. -/
  | active
  /-- The person has been invited and has not yet joined. -/
  | invited
  /-- The account has been deactivated. -/
  | deactivated
  deriving DecidableEq

/-- The role types a "who may" setting offers a box for. -/
inductive RoleType where
  /-- Workspace Owners, the Primary Owner among them. -/
  | owner
  /-- Workspace Admins. -/
  | admin
  /-- Full members. -/
  | member
  /-- Multi-Channel Guests. -/
  | multiGuest
  /-- Single-Channel Guests. -/
  | singleGuest
  /-- Org Owners and Org Admins. -/
  | orgAdmin
  deriving DecidableEq

/-- The "who may" settings of a workspace, and one of the organisation, each a
choice of role types. -/
inductive Setting where
  /-- Create public channels. -/
  | createPublic
  /-- Create private channels. -/
  | createPrivate
  /-- Archive channels. -/
  | archive
  /-- Unarchive channels. -/
  | unarchive
  /-- Convert public channels to private. -/
  | convertToPrivate
  /-- Convert private channels to public. -/
  | convertToPublic
  /-- Delete channels. -/
  | deleteChannel
  /-- Rename channels. -/
  | rename
  /-- Remove other members from public channels. -/
  | removeFromPublic
  /-- Remove other members from private channels. -/
  | removeFromPrivate
  /-- Edit channel posting permissions. -/
  | setPosting
  /-- Use `@channel` and `@here`. -/
  | mentionChannel
  /-- Use `@everyone`. -/
  | mentionEveryone
  /-- Delete their own messages. -/
  | deleteOwn
  /-- Send Slack Connect invitations. -/
  | connectInvite
  /-- Convert group direct messages to private channels. -/
  | convertGroupDm
  /-- Create new multi-workspace channels, a setting of the organisation. -/
  | createMultiWorkspace

/-- A duty that an owner or admin has given to a member. -/
inductive Delegation where
  /-- An app manager, who reviews app requests. -/
  | appManager
  /-- One named to approve Slack Connect invitation requests and manage Slack
  Connect channels. -/
  | connectApprover
  deriving DecidableEq

/-- What an organisation is in a Slack Connect channel. -/
inductive Level where
  /-- It owns the channel. -/
  | owner
  /-- Can only post. -/
  | postOnly
  /-- Can post and invite. -/
  | postAndInvite

/-- A Slack Connect channel an organisation is in, with its level, and the
other organisations in it (a stored link from the channel, followed). -/
structure Connection where
  /-- The channel. -/
  channel : Value
  /-- What the organisation is there. -/
  level : Level
  /-- The other organisations in the channel. -/
  organisations : List Value

/-- An organisation, and the Slack Connect channels it is in. -/
structure Organisation where
  /-- The organisation's id. -/
  id : Value
  /-- The Slack Connect channels it owns or has joined. -/
  connections : List Connection

/-- What a person holds in one workspace. A person in several workspaces of
an organisation holds one such record for each. -/
structure Account where
  /-- The person's id. -/
  id : Value
  /-- The workspace role. -/
  role : Role
  /-- The organisation role, the same on each of the person's records. -/
  orgRole : OrgRole
  /-- Where the account stands. -/
  status : Status
  /-- The organisation the account belongs to (a stored link, followed). -/
  organisation : Organisation
  /-- The workspace of this record. -/
  workspace : Value
  /-- The channels, direct messages and group direct messages they are in. -/
  channels : List Value
  /-- The channels they are a Channel Manager of. -/
  managed : List Value
  /-- The channels whose posting permission lists them. -/
  posting : List Value
  /-- The duties given to them. -/
  delegations : List Delegation
  /-- The workspace invitations sent to them. -/
  invitations : List Value
  /-- The workflows they built or are a workflow manager of. -/
  workflows : List Value
  /-- The people of other organisations with whom a direct message
  invitation was accepted, either way. -/
  contacts : List Value
  /-- The apps whose setting lists them among the people who may use it. -/
  appsToUse : List Value
  /-- The workflows whose permission lists them among the people who may use it. -/
  workflowsToUse : List Value
  /-- The workflows whose permission lists them among the people who may copy it. -/
  workflowsToCopy : List Value

/-- The scopes an app may be granted. -/
inductive Scope where
  /-- `chat:write`: send messages. -/
  | chatWrite
  /-- `chat:write.public`: send messages to public channels the app is not in. -/
  | chatWritePublic
  /-- `channels:history`: read messages in public channels. -/
  | channelsHistory
  /-- `groups:history`: read messages in private channels. -/
  | groupsHistory

/-- A bot user of an app installed in a workspace. -/
structure Bot where
  /-- The bot's id. -/
  id : Value
  /-- The workspace the app is installed in. -/
  workspace : Value
  /-- The scopes the app was granted. -/
  scopes : List Scope
  /-- The channels the bot has been added to. -/
  channels : List Value

/-- Whoever a policy is built for. -/
inductive Holder where
  /-- A person, signed in, with one account record for each workspace. -/
  | person (accounts : List Account)
  /-- A bot token. -/
  | bot (bot : Bot)
  /-- A user token of one workspace: the person's access, within the scopes. -/
  | userToken (account : Account) (scopes : List Scope)
  /-- A workflow token of a bot, for a workflow a person ran: the channel it
  was tripped from and the channels picked in its form's channel picker. -/
  | workflowToken (bot : Bot) (runner : Account) (sources : List Value)

/-! ## The fixed tables of the model -/

/-- Whether a role is a guest role. -/
def Role.isGuest : Role → Bool
  | .multiGuest => true
  | .singleGuest => true
  | _ => false

/-- Whether a role is an owner or admin role. -/
def Role.isAdmin : Role → Bool
  | .primaryOwner => true
  | .owner => true
  | .admin => true
  | _ => false

/-- Whether a role is an owner role. -/
def Role.isOwner : Role → Bool
  | .primaryOwner => true
  | .owner => true
  | _ => false

/-- The role type of a workspace role. -/
def Role.roleType : Role → RoleType
  | .primaryOwner => .owner
  | .owner => .owner
  | .admin => .admin
  | .member => .member
  | .multiGuest => .multiGuest
  | .singleGuest => .singleGuest

/-- The role type an organisation role adds. -/
def OrgRole.roleTypes : OrgRole → List RoleType
  | .none => []
  | _ => [.orgAdmin]

/-- Whether a role type is an owner or admin type. -/
def RoleType.isAdmin : RoleType → Bool
  | .owner => true
  | .admin => true
  | .orgAdmin => true
  | _ => false

/-- The role types an account holds. -/
def roleTypes (account : Account) : List RoleType :=
  account.role.roleType :: account.orgRole.roleTypes

/-- The duties an account holds. Slack names members to them, so a guest holds none. -/
def duties (account : Account) : List Delegation :=
  if account.role.isGuest then [] else account.delegations

/-- The owner and admin role types among some. -/
def adminTypes (types : List RoleType) : List RoleType := types.filter RoleType.isAdmin

/-- The other role types among some. -/
def plainTypes (types : List RoleType) : List RoleType :=
  types.filter fun roleType => !roleType.isAdmin

/-- The key of one box of a "who may" setting: whether the setting lets a role type
act. Each box is a yes or no field of the record of the workspace the message names,
or, for the setting of the organisation, of the record of its organisation. The role
types are fixed by the model, so each key is fixed, and holds no data. -/
def settingKey : Setting → RoleType → Key
  | .createPublic, .owner => "@workspace.create_public_owner"
  | .createPublic, .admin => "@workspace.create_public_admin"
  | .createPublic, .member => "@workspace.create_public_member"
  | .createPublic, .multiGuest => "@workspace.create_public_multi_guest"
  | .createPublic, .singleGuest => "@workspace.create_public_single_guest"
  | .createPublic, .orgAdmin => "@workspace.create_public_org_admin"
  | .createPrivate, .owner => "@workspace.create_private_owner"
  | .createPrivate, .admin => "@workspace.create_private_admin"
  | .createPrivate, .member => "@workspace.create_private_member"
  | .createPrivate, .multiGuest => "@workspace.create_private_multi_guest"
  | .createPrivate, .singleGuest => "@workspace.create_private_single_guest"
  | .createPrivate, .orgAdmin => "@workspace.create_private_org_admin"
  | .archive, .owner => "@workspace.archive_owner"
  | .archive, .admin => "@workspace.archive_admin"
  | .archive, .member => "@workspace.archive_member"
  | .archive, .multiGuest => "@workspace.archive_multi_guest"
  | .archive, .singleGuest => "@workspace.archive_single_guest"
  | .archive, .orgAdmin => "@workspace.archive_org_admin"
  | .unarchive, .owner => "@workspace.unarchive_owner"
  | .unarchive, .admin => "@workspace.unarchive_admin"
  | .unarchive, .member => "@workspace.unarchive_member"
  | .unarchive, .multiGuest => "@workspace.unarchive_multi_guest"
  | .unarchive, .singleGuest => "@workspace.unarchive_single_guest"
  | .unarchive, .orgAdmin => "@workspace.unarchive_org_admin"
  | .convertToPrivate, .owner => "@workspace.convert_to_private_owner"
  | .convertToPrivate, .admin => "@workspace.convert_to_private_admin"
  | .convertToPrivate, .member => "@workspace.convert_to_private_member"
  | .convertToPrivate, .multiGuest => "@workspace.convert_to_private_multi_guest"
  | .convertToPrivate, .singleGuest => "@workspace.convert_to_private_single_guest"
  | .convertToPrivate, .orgAdmin => "@workspace.convert_to_private_org_admin"
  | .convertToPublic, .owner => "@workspace.convert_to_public_owner"
  | .convertToPublic, .admin => "@workspace.convert_to_public_admin"
  | .convertToPublic, .member => "@workspace.convert_to_public_member"
  | .convertToPublic, .multiGuest => "@workspace.convert_to_public_multi_guest"
  | .convertToPublic, .singleGuest => "@workspace.convert_to_public_single_guest"
  | .convertToPublic, .orgAdmin => "@workspace.convert_to_public_org_admin"
  | .deleteChannel, .owner => "@workspace.delete_channel_owner"
  | .deleteChannel, .admin => "@workspace.delete_channel_admin"
  | .deleteChannel, .member => "@workspace.delete_channel_member"
  | .deleteChannel, .multiGuest => "@workspace.delete_channel_multi_guest"
  | .deleteChannel, .singleGuest => "@workspace.delete_channel_single_guest"
  | .deleteChannel, .orgAdmin => "@workspace.delete_channel_org_admin"
  | .rename, .owner => "@workspace.rename_owner"
  | .rename, .admin => "@workspace.rename_admin"
  | .rename, .member => "@workspace.rename_member"
  | .rename, .multiGuest => "@workspace.rename_multi_guest"
  | .rename, .singleGuest => "@workspace.rename_single_guest"
  | .rename, .orgAdmin => "@workspace.rename_org_admin"
  | .removeFromPublic, .owner => "@workspace.remove_from_public_owner"
  | .removeFromPublic, .admin => "@workspace.remove_from_public_admin"
  | .removeFromPublic, .member => "@workspace.remove_from_public_member"
  | .removeFromPublic, .multiGuest => "@workspace.remove_from_public_multi_guest"
  | .removeFromPublic, .singleGuest => "@workspace.remove_from_public_single_guest"
  | .removeFromPublic, .orgAdmin => "@workspace.remove_from_public_org_admin"
  | .removeFromPrivate, .owner => "@workspace.remove_from_private_owner"
  | .removeFromPrivate, .admin => "@workspace.remove_from_private_admin"
  | .removeFromPrivate, .member => "@workspace.remove_from_private_member"
  | .removeFromPrivate, .multiGuest => "@workspace.remove_from_private_multi_guest"
  | .removeFromPrivate, .singleGuest => "@workspace.remove_from_private_single_guest"
  | .removeFromPrivate, .orgAdmin => "@workspace.remove_from_private_org_admin"
  | .setPosting, .owner => "@workspace.set_posting_owner"
  | .setPosting, .admin => "@workspace.set_posting_admin"
  | .setPosting, .member => "@workspace.set_posting_member"
  | .setPosting, .multiGuest => "@workspace.set_posting_multi_guest"
  | .setPosting, .singleGuest => "@workspace.set_posting_single_guest"
  | .setPosting, .orgAdmin => "@workspace.set_posting_org_admin"
  | .mentionChannel, .owner => "@workspace.mention_channel_owner"
  | .mentionChannel, .admin => "@workspace.mention_channel_admin"
  | .mentionChannel, .member => "@workspace.mention_channel_member"
  | .mentionChannel, .multiGuest => "@workspace.mention_channel_multi_guest"
  | .mentionChannel, .singleGuest => "@workspace.mention_channel_single_guest"
  | .mentionChannel, .orgAdmin => "@workspace.mention_channel_org_admin"
  | .mentionEveryone, .owner => "@workspace.mention_everyone_owner"
  | .mentionEveryone, .admin => "@workspace.mention_everyone_admin"
  | .mentionEveryone, .member => "@workspace.mention_everyone_member"
  | .mentionEveryone, .multiGuest => "@workspace.mention_everyone_multi_guest"
  | .mentionEveryone, .singleGuest => "@workspace.mention_everyone_single_guest"
  | .mentionEveryone, .orgAdmin => "@workspace.mention_everyone_org_admin"
  | .deleteOwn, .owner => "@workspace.delete_own_owner"
  | .deleteOwn, .admin => "@workspace.delete_own_admin"
  | .deleteOwn, .member => "@workspace.delete_own_member"
  | .deleteOwn, .multiGuest => "@workspace.delete_own_multi_guest"
  | .deleteOwn, .singleGuest => "@workspace.delete_own_single_guest"
  | .deleteOwn, .orgAdmin => "@workspace.delete_own_org_admin"
  | .connectInvite, .owner => "@workspace.connect_invite_owner"
  | .connectInvite, .admin => "@workspace.connect_invite_admin"
  | .connectInvite, .member => "@workspace.connect_invite_member"
  | .connectInvite, .multiGuest => "@workspace.connect_invite_multi_guest"
  | .connectInvite, .singleGuest => "@workspace.connect_invite_single_guest"
  | .connectInvite, .orgAdmin => "@workspace.connect_invite_org_admin"
  | .convertGroupDm, .owner => "@workspace.convert_group_dm_owner"
  | .convertGroupDm, .admin => "@workspace.convert_group_dm_admin"
  | .convertGroupDm, .member => "@workspace.convert_group_dm_member"
  | .convertGroupDm, .multiGuest => "@workspace.convert_group_dm_multi_guest"
  | .convertGroupDm, .singleGuest => "@workspace.convert_group_dm_single_guest"
  | .convertGroupDm, .orgAdmin => "@workspace.convert_group_dm_org_admin"
  | .createMultiWorkspace, .owner => "@org.create_multi_workspace_owner"
  | .createMultiWorkspace, .admin => "@org.create_multi_workspace_admin"
  | .createMultiWorkspace, .member => "@org.create_multi_workspace_member"
  | .createMultiWorkspace, .multiGuest => "@org.create_multi_workspace_multi_guest"
  | .createMultiWorkspace, .singleGuest => "@org.create_multi_workspace_single_guest"
  | .createMultiWorkspace, .orgAdmin => "@org.create_multi_workspace_org_admin"

/-- The key of one box of the organisation's policy for `@channel`: whether it lets a
role type use it. A yes or no field of the record of the organisation. -/
def orgMentionKey : RoleType → Key
  | .owner => "@org.mention_channel_owner"
  | .admin => "@org.mention_channel_admin"
  | .member => "@org.mention_channel_member"
  | .multiGuest => "@org.mention_channel_multi_guest"
  | .singleGuest => "@org.mention_channel_single_guest"
  | .orgAdmin => "@org.mention_channel_org_admin"

/-- Every box of every "who may" setting of a workspace as Slack has them by
default, `true` where the documentation ticks it and `false` where it does not. A
box the guest table marks "only if a Workspace Owner chooses" is not ticked. -/
def workspaceBoxes : List (Key × Bool) :=
  [ ("@workspace.create_public_owner", true), ("@workspace.create_public_admin", true),
    ("@workspace.create_public_member", true), ("@workspace.create_public_multi_guest", false),
    ("@workspace.create_public_single_guest", false),
    ("@workspace.create_public_org_admin", false), ("@workspace.create_private_owner", true),
    ("@workspace.create_private_admin", true), ("@workspace.create_private_member", true),
    ("@workspace.create_private_multi_guest", false),
    ("@workspace.create_private_single_guest", false),
    ("@workspace.create_private_org_admin", false), ("@workspace.archive_owner", true),
    ("@workspace.archive_admin", true), ("@workspace.archive_member", true),
    ("@workspace.archive_multi_guest", false), ("@workspace.archive_single_guest", false),
    ("@workspace.archive_org_admin", false), ("@workspace.unarchive_owner", true),
    ("@workspace.unarchive_admin", true), ("@workspace.unarchive_member", true),
    ("@workspace.unarchive_multi_guest", false), ("@workspace.unarchive_single_guest", false),
    ("@workspace.unarchive_org_admin", false), ("@workspace.convert_to_private_owner", true),
    ("@workspace.convert_to_private_admin", true), ("@workspace.convert_to_private_member", false),
    ("@workspace.convert_to_private_multi_guest", false),
    ("@workspace.convert_to_private_single_guest", false),
    ("@workspace.convert_to_private_org_admin", false),
    ("@workspace.convert_to_public_owner", true), ("@workspace.convert_to_public_admin", false),
    ("@workspace.convert_to_public_member", false),
    ("@workspace.convert_to_public_multi_guest", false),
    ("@workspace.convert_to_public_single_guest", false),
    ("@workspace.convert_to_public_org_admin", true), ("@workspace.delete_channel_owner", true),
    ("@workspace.delete_channel_admin", true), ("@workspace.delete_channel_member", false),
    ("@workspace.delete_channel_multi_guest", false),
    ("@workspace.delete_channel_single_guest", false),
    ("@workspace.delete_channel_org_admin", false), ("@workspace.rename_owner", true),
    ("@workspace.rename_admin", true), ("@workspace.rename_member", false),
    ("@workspace.rename_multi_guest", false), ("@workspace.rename_single_guest", false),
    ("@workspace.rename_org_admin", false), ("@workspace.remove_from_public_owner", true),
    ("@workspace.remove_from_public_admin", true), ("@workspace.remove_from_public_member", false),
    ("@workspace.remove_from_public_multi_guest", false),
    ("@workspace.remove_from_public_single_guest", false),
    ("@workspace.remove_from_public_org_admin", false),
    ("@workspace.remove_from_private_owner", true), ("@workspace.remove_from_private_admin", true),
    ("@workspace.remove_from_private_member", true),
    ("@workspace.remove_from_private_multi_guest", false),
    ("@workspace.remove_from_private_single_guest", false),
    ("@workspace.remove_from_private_org_admin", false), ("@workspace.set_posting_owner", true),
    ("@workspace.set_posting_admin", true), ("@workspace.set_posting_member", true),
    ("@workspace.set_posting_multi_guest", false), ("@workspace.set_posting_single_guest", false),
    ("@workspace.set_posting_org_admin", false), ("@workspace.mention_channel_owner", true),
    ("@workspace.mention_channel_admin", true), ("@workspace.mention_channel_member", true),
    ("@workspace.mention_channel_multi_guest", false),
    ("@workspace.mention_channel_single_guest", false),
    ("@workspace.mention_channel_org_admin", false), ("@workspace.mention_everyone_owner", true),
    ("@workspace.mention_everyone_admin", true), ("@workspace.mention_everyone_member", true),
    ("@workspace.mention_everyone_multi_guest", false),
    ("@workspace.mention_everyone_single_guest", false),
    ("@workspace.mention_everyone_org_admin", false), ("@workspace.delete_own_owner", true),
    ("@workspace.delete_own_admin", true), ("@workspace.delete_own_member", true),
    ("@workspace.delete_own_multi_guest", true), ("@workspace.delete_own_single_guest", true),
    ("@workspace.delete_own_org_admin", false), ("@workspace.connect_invite_owner", true),
    ("@workspace.connect_invite_admin", true), ("@workspace.connect_invite_member", true),
    ("@workspace.connect_invite_multi_guest", false),
    ("@workspace.connect_invite_single_guest", false),
    ("@workspace.connect_invite_org_admin", false), ("@workspace.convert_group_dm_owner", true),
    ("@workspace.convert_group_dm_admin", true), ("@workspace.convert_group_dm_member", true),
    ("@workspace.convert_group_dm_multi_guest", true),
    ("@workspace.convert_group_dm_single_guest", false),
    ("@workspace.convert_group_dm_org_admin", false) ]

/-- The settings of a workspace as Slack has them by default, as the fields of its
record: it is part of an Enterprise organisation, invitations and apps need no
approval, and its boxes are as `workspaceBoxes` gives them. -/
def workspaceDefaults : List (Key × Value) :=
  ([("@workspace.enterprise", true), ("@workspace.invite_approval", false),
    ("@workspace.app_approval", false)] : List (Key × Value)) ++
  workspaceBoxes.map fun box => (box.1, Value.boolean box.2)

/-- The settings of the organisation by default, as the fields of its record: its
policy for `@channel` is not locked against the workspaces' edits, and none of its
boxes is ticked; for creating a channel in several workspaces only the box of the
organisation's roles is ticked. -/
def orgBoxes : List (Key × Bool) :=
  [ ("@org.mention_channel_locked", false), ("@org.mention_channel_owner", false),
    ("@org.mention_channel_admin", false), ("@org.mention_channel_member", false),
    ("@org.mention_channel_multi_guest", false), ("@org.mention_channel_single_guest", false),
    ("@org.mention_channel_org_admin", false),
    ("@org.create_multi_workspace_owner", false), ("@org.create_multi_workspace_admin", false),
    ("@org.create_multi_workspace_member", false),
    ("@org.create_multi_workspace_multi_guest", false),
    ("@org.create_multi_workspace_single_guest", false),
    ("@org.create_multi_workspace_org_admin", true) ]

/-- The record of the organisation, by default. -/
def orgDefaults : List (Key × Value) :=
  orgBoxes.map fun box => (box.1, Value.boolean box.2)

/-- The non-guest roles, as stored values. -/
def fullRoles : List Value := ["primaryOwner", "owner", "admin", "member"]

/-- The changes of role each role may make: the role the account acted on has
(`@role`), the role asked for (`new_role`, a key of the message), and, between a
member and a guest, that the person has an account in one workspace only, which the
application derives (`%one_workspace`, rule 9). -/
def roleChanges : Role → List (List (Key × Value))
  | .admin => adminChanges
  | .owner => ownerChanges
  | .primaryOwner => primaryChanges
  | _ => []
where
  /-- What an admin may change: promote a member to admin, and the guest
  roles. -/
  adminChanges : List (List (Key × Value)) :=
    [[("@role", "member"), ("new_role", "admin")],
      [("@role", "member"), ("new_role", "multiGuest"), ("%one_workspace", true)],
      [("@role", "member"), ("new_role", "singleGuest"), ("%one_workspace", true)],
      [("@role", "multiGuest"), ("new_role", "member"), ("%one_workspace", true)],
      [("@role", "singleGuest"), ("new_role", "member"), ("%one_workspace", true)],
      [("@role", "multiGuest"), ("new_role", "singleGuest")],
      [("@role", "singleGuest"), ("new_role", "multiGuest")]]
  /-- What an owner may change: also promote to owner, and demote an admin. -/
  ownerChanges : List (List (Key × Value)) :=
    adminChanges ++ ([[("@role", "member"), ("new_role", "owner")],
      [("@role", "admin"), ("new_role", "owner")], [("@role", "admin"), ("new_role", "member")]] :
        List (List (Key × Value)))
  /-- What the Primary Owner may change: also demote an owner. -/
  primaryChanges : List (List (Key × Value)) :=
    ownerChanges ++ ([[("@role", "owner"), ("new_role", "admin")],
      [("@role", "owner"), ("new_role", "member")]] : List (List (Key × Value)))

/-- The changes among the administrative roles of a workspace, which Org
Owners and Org Admins make in every workspace of the organisation (rule
69). They change no guest role, but to make a guest a member (rule 9). -/
def administrativeChanges : List (List (Key × Value)) :=
  [[("@role", "member"), ("new_role", "admin")], [("@role", "member"), ("new_role", "owner")],
    [("@role", "admin"), ("new_role", "owner")], [("@role", "admin"), ("new_role", "member")],
    [("@role", "owner"), ("new_role", "admin")], [("@role", "owner"), ("new_role", "member")]]

/-- The changes of organisation role each organisation role may make: the
organisation role the account has (`@org_role`), and the one asked for
(`new_org_role`). -/
def orgRoleChanges : OrgRole → List (List (Key × Value))
  | .none => []
  | .orgAdmin => adminChanges
  | .orgOwner => ownerChanges
  | .orgPrimaryOwner =>
    ownerChanges ++ ([[("@org_role", "orgOwner"), ("new_org_role", "orgAdmin")],
      [("@org_role", "orgOwner"), ("new_org_role", "none")]] : List (List (Key × Value)))
where
  /-- An Org Admin promotes to Org Admin. -/
  adminChanges : List (List (Key × Value)) :=
    [[("@org_role", "none"), ("new_org_role", "orgAdmin")]]
  /-- An Org Owner also promotes to Org Owner and demotes Org Admins. -/
  ownerChanges : List (List (Key × Value)) :=
    adminChanges ++ ([[("@org_role", "none"), ("new_org_role", "orgOwner")],
      [("@org_role", "orgAdmin"), ("new_org_role", "orgOwner")],
      [("@org_role", "orgAdmin"), ("new_org_role", "none")]] : List (List (Key × Value)))

/-- The roles whose accounts each role may deactivate, or remove from a
workspace. -/
def deactivatable : Role → List Value
  | .admin => ["member", "multiGuest", "singleGuest"]
  | .owner => ["member", "multiGuest", "singleGuest", "admin"]
  | .primaryOwner => ["member", "multiGuest", "singleGuest", "admin", "owner"]
  | _ => []

/-- The workspace roles whose accounts an Org Admin or Org Owner may
deactivate. -/
def orgDeactivatable : List Value :=
  ["member", "multiGuest", "singleGuest", "admin", "owner"]

/-- The actions that are new activity in a channel, closed once it is
archived (rule 30), each with the key of the channel's field `archived` for
that kind of entity: `@archived` where the channel is the entity, and
`@channel.archived` where the entity is in a channel. -/
def newActivity : List (Value × Value × Key) :=
  [("create", "message", "@channel.archived"), ("update", "message", "@channel.archived"),
    ("remove", "message", "@channel.archived"), ("mention", "message", "@channel.archived"),
    ("create", "membership", "@channel.archived"), ("remove", "membership", "@channel.archived"),
    ("join", "channel", "@archived"), ("leave", "channel", "@archived"),
    ("rename", "channel", "@archived"), ("archive", "channel", "@archived"),
    ("convertToPrivate", "channel", "@archived"), ("convertToPublic", "channel", "@archived"),
    ("setPosting", "channel", "@archived"), ("assignManager", "channel", "@archived"),
    ("restrictInvites", "channel", "@archived"), ("restrictArchiving", "channel", "@archived"),
    ("restrictExternalInvites", "channel", "@archived"),
    ("connectInvite", "channel", "@archived"), ("inviteTeammate", "channel", "@archived"),
    ("addApp", "channel", "@archived"), ("remove", "channelApp", "@channel.archived")]

/-! ## Patterns -/

/-- A pattern for an action on a kind of entity, with more pairs. `cmd` and
`name` are keys of the message. -/
def act (cmd name : Value) (rest : List (Key × Value)) : Pattern :=
  ("cmd", cmd) :: ("name", name) :: rest

/-- The fields an exclusion tests for an action, which every grant of that
action asks to have a value (`*`), so an entity passed without one is
refused: the general, archived and visibility fields of the channel checked
or of the record `channel`, and the organisation role of an account
deactivated or removed. A case table on the action's names. -/
def guardKeys : Value → Value → List Key
  | .text "create", .text "message" => ["@channel.archived"]
  | .text "update", .text "message" => ["@channel.archived"]
  | .text "remove", .text "message" => ["@channel.archived"]
  | .text "mention", .text "message" => ["@channel.archived"]
  | .text "create", .text "membership" => ["@channel.archived", "@channel.visibility"]
  | .text "remove", .text "membership" =>
    ["@channel.archived", "@channel.visibility", "@channel.general"]
  | .text "remove", .text "channelApp" => ["@channel.archived"]
  | .text "join", .text "channel" => ["@archived"]
  | .text "leave", .text "channel" => ["@archived", "@general"]
  | .text "rename", .text "channel" => ["@archived", "@visibility"]
  | .text "archive", .text "channel" => ["@archived", "@visibility", "@general"]
  | .text "unarchive", .text "channel" => ["@visibility"]
  | .text "remove", .text "channel" => ["@visibility", "@general"]
  | .text "convertToPrivate", .text "channel" => ["@archived", "@general"]
  | .text "convertToPublic", .text "channel" => ["@archived"]
  | .text "setPosting", .text "channel" => ["@archived", "@visibility"]
  | .text "assignManager", .text "channel" => ["@archived", "@visibility"]
  | .text "restrictInvites", .text "channel" => ["@archived", "@visibility"]
  | .text "restrictArchiving", .text "channel" => ["@archived", "@visibility"]
  | .text "restrictExternalInvites", .text "channel" => ["@archived", "@visibility"]
  | .text "connectInvite", .text "channel" => ["@archived", "@visibility", "@general"]
  | .text "inviteTeammate", .text "channel" => ["@archived", "@visibility"]
  | .text "addApp", .text "channel" => ["@archived"]
  | .text "deactivate", .text "account" => ["@org_role"]
  | .text "removeFromWorkspace", .text "account" => ["@org_role"]
  | _, _ => []

/-- A pattern for an action taken under the account of a workspace: the
message names that workspace (`workspace`, a key of the message). Every
pattern an account gives asks for its own workspace this way, so a role
in one workspace decides nothing under another. It also asks that each field
an exclusion tests for the action has a value (`guardKeys`), unless it
already asks for one. -/
def acting (workspace cmd name : Value) (rest : List (Key × Value)) : Pattern :=
  ("cmd", cmd) :: ("name", name) :: ("workspace", workspace) :: rest ++
    ((guardKeys cmd name).filter fun key => !rest.any (·.1 == key)).map fun key => (key, star)

/-- The actions on a channel that do not reach a direct message or a group
direct message, which are conversations outside channels (rule 70), each
with the key of the channel's field `visibility` for that kind of entity. -/
def channelOnly : List (Value × Value × Key) :=
  [("archive", "channel", "@visibility"), ("unarchive", "channel", "@visibility"),
    ("remove", "channel", "@visibility"), ("setPosting", "channel", "@visibility"),
    ("assignManager", "channel", "@visibility"), ("restrictInvites", "channel", "@visibility"),
    ("restrictArchiving", "channel", "@visibility"),
    ("restrictExternalInvites", "channel", "@visibility"),
    ("connectInvite", "channel", "@visibility"), ("inviteTeammate", "channel", "@visibility"),
    ("create", "membership", "@channel.visibility"),
    ("remove", "membership", "@channel.visibility")]

/-- The exclusions that keep the rules for channels from a direct message
(rule 70). A group direct message may be named, and a direct message may
not. -/
def directExclusions : Permission :=
  act "rename" "channel" [("@visibility", "dm")] ::
    (["dm", "groupDm"] : List Value).flatMap fun visibility =>
      channelOnly.map fun action => act action.1 action.2.1 [(action.2.2, visibility)]

/-- The exclusions that hold for every holder. Each tests a stored field: of
the entity checked, of the channel it is in, or of the account it is for. -/
def globalExclusions : Permission :=
  [ act "archive" "channel" [("@general", true)],
    act "remove" "channel" [("@general", true)],
    act "convertToPrivate" "channel" [("@general", true)],
    act "leave" "channel" [("@general", true)],
    act "remove" "membership" [("@channel.general", true)],
    act "connectInvite" "channel" [("@general", true)],
    act "install" "app" [("@org_resolution", "restricted")],
    act "install" "app" [("@approval", "restricted")],
    act "deactivate" "account" [("@role", "primaryOwner")],
    act "removeFromWorkspace" "account" [("@role", "primaryOwner")],
    act "deactivate" "account" [("@org_role", "orgPrimaryOwner")] ] ++
  (newActivity.map fun action => act action.1 action.2.1 [(action.2.2, true)]) ++
  directExclusions

/-- Whom owners and admins add to a channel (rules 7 and 8): the record
`member` of the account added, its role, and for a Single-Channel Guest the
channel they are already in, which must be `none`. -/
def addable : List (List (Key × Value)) :=
  ((fullRoles ++ (["multiGuest"] : List Value)).map fun added => [("@member.role", added)]) ++
    ([[("@member.role", "singleGuest"), ("@member.guest_channel", "none")]] :
      List (List (Key × Value)))

/-- Installing an app of the workspace (rule 51) under the approval given:
one pattern for each resolution of the organisation that lets it be
installed, `none` or `approved`, so an app passed without the field is
refused. -/
def installing (workspace : Value) (approval : List (Key × Value)) : Permission :=
  (["none", "approved"] : List Value).map fun resolution =>
    acting workspace "install" "app"
      ([("@workspace", workspace)] ++ approval ++ [("@org_resolution", resolution)])

/-- A pattern for each role type, each asking that the setting's box for that
type is ticked. -/
def bySetting (setting : Setting) (types : List RoleType) (pattern : Pattern) : Permission :=
  types.map fun roleType => pattern ++ ([(settingKey setting roleType, true)] : Pattern)

/-! ## What each record gives -/

/-- The organisations the account's organisation shares a Slack Connect
channel with, by its stored connections. -/
def connectedOrgs (account : Account) : List Value :=
  account.organisation.connections.flatMap (·.organisations)

/-- The channels an account is in, as the entity a check is about: a
channel, under its field `@id`. -/
def channelsAsEntity (channels : List Value) : Permission :=
  channels.map fun channel => [("@id", channel)]

/-- The channels an account is in, as the channel an entity is in: a
message, under its field `@channel`. -/
def channelsAsLink (channels : List Value) : Permission :=
  channels.map fun channel => [("@channel", channel)]

/-- Where an account's role holds for a message: in a channel that lies in
the workspace the message names (`%in_workspace`, derived), or in a channel
the account is in, which may be a Slack Connect channel of another
organisation. A role in one workspace decides nothing in another. -/
def messageReach (account : Account) : Permission :=
  [("%in_workspace", true)] :: channelsAsLink account.channels

/-- Rules 44, 45 and 48: managing Slack Connect for an organisation: removing
another organisation from a channel the organisation owns, removing the
organisation itself from a channel, and approving an invitation request sent
from it. -/
def connectManagement (workspace organisation : Value) (more : List (Key × Value) := []) :
    Permission :=
  [acting workspace "remove" "connection" (("@owner_org", organisation) :: more),
    acting workspace "remove" "connection" (("@connected_org", organisation) :: more),
    acting workspace "approve" "connectInvitation" (("@from_org", organisation) :: more)]

/-- What the role of an account gives, with the account's workspace,
organisation or id written in. -/
def rolePatterns (account : Account) : Permission :=
  let role := account.role
  let own := account.id
  let types := roleTypes account
  let organisation := account.organisation.id
  let ws := account.workspace
  let inWs : Key × Value := ("%in_workspace", true)
  -- rule 1
  (if role = .primaryOwner then
    [acting ws "deleteWorkspace" "workspace" [("@id", ws)],
      acting ws "transferOwnership" "workspace" [("@id", ws)]]
  else []) ++
  -- rules 2 and 9
  (roleChanges role).map (fun change =>
    acting ws "changeRole" "account" (("@workspace", ws) :: change)) ++
  -- rule 3
  (deactivatable role).flatMap (fun target =>
    [acting ws "deactivate" "account"
        [("@workspace", ws), ("@workspace.enterprise", false), ("@role", target)],
      acting ws "removeFromWorkspace" "account"
        [("@workspace", ws), ("@workspace.enterprise", true), ("@role", target)]]) ++
  -- rules 7 and 8: owners and admins add anyone to a public channel of the workspace
  (if role.isAdmin then
    (addable.map fun added =>
      acting ws "create" "membership"
        ([inWs, ("@channel.visibility", "public")] ++ added))
  else []) ++
  -- rules 10 and 11
  (if role.isAdmin then
    [acting ws "create" "invitation" [("@workspace", ws), ("@role", "member")],
      acting ws "create" "invitation" [("@workspace", ws), ("@role", "multiGuest")],
      acting ws "create" "invitation" [("@workspace", ws), ("@role", "singleGuest")]]
  else if role = .member then
    [acting ws "create" "invitation"
      [("@workspace", ws), ("@role", "member"), ("@workspace.invite_approval", false)]]
  else []) ++
  -- rule 13
  (if role.isGuest then [] else
    [acting ws "join" "channel" [inWs, ("@visibility", "public")],
      acting ws "load" "channel" [inWs, ("@visibility", "public")],
      acting ws "load" "message" [inWs, ("@channel.visibility", "public")]]) ++
  -- rule 16, in the workspace named and no other (rule 14)
  bySetting .createPublic types
    (acting ws "create" "channel"
      [inWs, ("@visibility", "public"), ("%multi_workspace", false)]) ++
  bySetting .createPrivate types
    (acting ws "create" "channel"
      [inWs, ("@visibility", "private"), ("%multi_workspace", false)]) ++
  -- rule 14: a channel in several workspaces, the one named among them, where the
  -- organisation's setting names the account's role type
  (if role.isGuest then [] else
    (["public", "private"] : List Value).flatMap fun visibility =>
      bySetting .createMultiWorkspace [role.roleType]
        (acting ws "create" "channel"
          [inWs, ("@owner_org", organisation), ("@visibility", visibility),
            ("%multi_workspace", true)])) ++
  -- rules 22 and 24: owners and admins, across the public channels of the workspace
  bySetting .deleteChannel (adminTypes types)
    (acting ws "remove" "channel" [inWs, ("@visibility", "public")]) ++
  bySetting .rename (adminTypes types)
    (acting ws "rename" "channel" [inWs, ("@visibility", "public")]) ++
  bySetting .convertToPrivate (adminTypes types)
    (acting ws "convertToPrivate" "channel" [inWs, ("@visibility", "public")]) ++
  -- rule 25: Org Owners and Org Admins, across their organisation
  bySetting .convertToPublic account.orgRole.roleTypes
    (acting ws "convertToPublic" "channel"
      [inWs, ("@owner_org", organisation), ("@visibility", "private")]) ++
  -- rules 34 to 36: where the account's role holds
  Permission.both
    (bySetting .mentionEveryone types (acting ws "mention" "message"
      [("mention", "everyone"), ("@channel.general", true),
        ("@channel.allow_everyone_mentions", true)]) ++
      [acting ws "update" "message"
        [("@author", own), ("@author_kind", "person"), ("%edit_window_open", true)]] ++
      bySetting .deleteOwn types (acting ws "remove" "message" [("@author", own)]))
    (messageReach account) ++
  -- rules 40 to 42: direct and group direct messages of full members
  (if role.isGuest then [] else
    ((["dm", "groupDm"] : List Value).flatMap fun visibility =>
      [acting ws "create" "channel"
        [("@visibility", visibility), ("@workspace.enterprise", false),
          ("@peer.org", organisation)]] ++
      (fullRoles.map fun peer =>
        acting ws "create" "channel"
          [("@visibility", visibility), ("@workspace.enterprise", true),
            ("@peer.org", organisation), ("@peer.role", peer)]) ++
      ((["multiGuest", "singleGuest"] : List Value).map fun peer =>
        acting ws "create" "channel"
          [("@visibility", visibility), ("@workspace.enterprise", true),
            ("@peer.org", organisation), ("@peer.role", peer), ("%peer_in_workspace", true)]) ++
      (connectedOrgs account).map fun other =>
        acting ws "create" "channel" [("@visibility", visibility), ("@peer.org", other)])) ++
  -- rule 43: a group whose other people are all of the organisation
  (if role = .singleGuest then [] else
    [acting ws "create" "channel" [("@visibility", "groupDm"), ("%all_in_org", true)]]) ++
  -- rules 44, 45 and 48: a workspace's owners and admins, where the workspace is not
  -- part of an Enterprise organisation
  (if role.isAdmin then connectManagement ws organisation [("@workspace.enterprise", false)]
  else []) ++
  -- rule 51
  (if role.isGuest then [] else
    installing ws [("@workspace.app_approval", false), ("@approval", "none")] ++
    installing ws [("@workspace.app_approval", false), ("@approval", "approved")] ++
    installing ws [("@workspace.app_approval", true), ("@approval", "approved")]) ++
  (if role.isAdmin then
    installing ws [("@workspace.app_approval", true), ("@approval", "none")]
  else []) ++
  -- rule 54: an app installed in the workspace, open to everyone
  [acting ws "use" "app" [("@workspace", ws), ("@use", "everyone")]] ++
  -- rule 62
  (if role.isGuest then [] else [acting ws "create" "workflow" [("@workspace", ws)]]) ++
  -- rule 64: a workflow of the account's organisation, open to everyone; a copy is a
  -- new workflow, and a guest builds none (rule 62)
  [acting ws "run" "workflow" [("@owner_org", organisation), ("@use", "everyone")]] ++
  (if role.isGuest then [] else
    [acting ws "copy" "workflow" [("@owner_org", organisation), ("@copy", "everyone")]])

/-- What the listings that name an account give (rules 54 and 64): using each
app it is listed to use, of its workspace, and running each workflow it is
listed to use and, for an account that is not a guest, copying each it is
listed to copy, of its organisation. A listing is a record the person holds,
as a posting grant is. -/
def listingPatterns (account : Account) : Permission :=
  let ws := account.workspace
  let organisation := account.organisation.id
  (account.appsToUse.map fun app =>
    acting ws "use" "app" [("@id", app), ("@workspace", ws), ("@use", "listed")]) ++
  (account.workflowsToUse.map fun workflow =>
    acting ws "run" "workflow"
      [("@id", workflow), ("@owner_org", organisation), ("@use", "listed")]) ++
  (if account.role.isGuest then [] else
    account.workflowsToCopy.map fun workflow =>
      acting ws "copy" "workflow"
        [("@id", workflow), ("@owner_org", organisation), ("@copy", "listed")])

/-- What a membership of a channel gives, by the role of the account. -/
def membershipPatterns (account : Account) (channel : Value) : Permission :=
  let role := account.role
  let own := account.id
  let types := roleTypes account
  let ws := account.workspace
  let organisation := account.organisation.id
  let id : Key × Value := ("@id", channel)
  let link : Key × Value := ("@channel", channel)
  let owned : Key × Value := ("@owner_org", organisation)
  let linkOwned : Key × Value := ("@channel.owner_org", organisation)
  -- rule 15
  [acting ws "load" "channel" [id], acting ws "load" "message" [link],
    -- rule 28
    acting ws "create" "message" [link, ("@author", own), ("@channel.posting_by", "everyone")],
    -- rule 70: anyone in a group direct message names it
    acting ws "rename" "channel" [id, ("@visibility", "groupDm")]] ++
  -- rule 71: making a group direct message a private channel
  bySetting .convertGroupDm types
    (acting ws "convertToPrivate" "channel" [id, ("@visibility", "groupDm")]) ++
  (if role.isAdmin then
    [acting ws "create" "message" [link, ("@author", own), ("@channel.posting_by", "admins")]]
  else []) ++
  -- leaving, which rule 26 refuses in the general channel
  (if role.isGuest then
    (if role = .multiGuest then [acting ws "leave" "channel" [id, ("@visibility", "private")]]
    else [])
  else [acting ws "leave" "channel" [id]]) ++
  -- rules 7, 8 and 17: adding people
  (if role.isAdmin then
    (addable.map fun added => acting ws "create" "membership" ([link, linkOwned] ++ added))
  else if role = .member then
    (fullRoles.map fun added =>
      acting ws "create" "membership"
        [link, linkOwned, ("@channel.invites_restricted", false), ("@member.role", added)]) ++
    [acting ws "create" "membership"
      [link, linkOwned, ("@channel.visibility", "private"),
        ("@channel.invites_restricted", false), ("@member.role", "multiGuest")]]
  else if role = .multiGuest then
    ((fullRoles ++ (["multiGuest"] : List Value)).map fun added =>
      acting ws "create" "membership"
        [link, linkOwned, ("@channel.visibility", "private"),
          ("@channel.invites_restricted", false), ("@member.role", added)])
  else []) ++
  -- rule 19
  bySetting .removeFromPrivate types
    (acting ws "remove" "membership" [link, linkOwned, ("@channel.visibility", "private")]) ++
  bySetting .removeFromPublic types
    (acting ws "remove" "membership" [link, linkOwned, ("@channel.visibility", "public")]) ++
  -- rules 20 and 21
  bySetting .archive (adminTypes types) (acting ws "archive" "channel" [id, owned]) ++
  bySetting .archive (plainTypes types)
    (acting ws "archive" "channel" [id, owned, ("@archive_restricted", false)]) ++
  bySetting .unarchive types (acting ws "unarchive" "channel" [id, owned]) ++
  -- rules 22, 24 and 25
  bySetting .deleteChannel types (acting ws "remove" "channel" [id, owned]) ++
  bySetting .rename types (acting ws "rename" "channel" [id, owned]) ++
  bySetting .convertToPrivate types
    (acting ws "convertToPrivate" "channel" [id, owned, ("@visibility", "public")]) ++
  bySetting .convertToPublic types
    (acting ws "convertToPublic" "channel" [id, owned, ("@visibility", "private")]) ++
  -- rule 29
  bySetting .setPosting types (acting ws "setPosting" "channel" [id, owned]) ++
  -- rules 18, 27, 37 and 47: owners and admins
  (if role.isAdmin then
    [acting ws "assignManager" "channel" [id, owned],
      acting ws "restrictInvites" "channel" [id, owned],
      acting ws "restrictExternalInvites" "channel" [id, owned]] ++
    ((["public", "private", "groupDm"] : List Value).map fun visibility =>
      acting ws "remove" "message" [link, linkOwned, ("@channel.visibility", visibility)])
  else []) ++
  -- rule 27: Org Owners and Org Admins assign managers too
  (account.orgRole.roleTypes.map fun _ => acting ws "assignManager" "channel" [id, owned]) ++
  -- rules 38 and 50
  (if role.isGuest then [] else
    ((["public", "private"] : List Value).map fun visibility =>
      acting ws "remove" "message"
        [link, ("@channel.visibility", visibility), ("@author_kind", "bot")]) ++
    [acting ws "remove" "channelApp" [link, ("@added_by", organisation)]]) ++
  -- rules 46 and 47
  bySetting .connectInvite (adminTypes types) (acting ws "connectInvite" "channel" [id, owned]) ++
  bySetting .connectInvite (plainTypes types)
    (acting ws "connectInvite" "channel" [id, owned, ("@external_invites_restricted", false)]) ++
  -- rules 39 and 41: a guest writes to someone in this channel, which the message names
  (if role = .multiGuest then
    [acting ws "create" "channel"
        [("@visibility", "dm"), ("shared_channel", channel), ("%peer_in_channel", true)],
      acting ws "create" "channel"
        [("@visibility", "groupDm"), ("shared_channel", channel), ("%peer_in_channel", true)]]
  else if role = .singleGuest then
    [acting ws "create" "channel"
      [("@visibility", "dm"), ("shared_channel", channel), ("%peer_in_channel", true)]]
  else []) ++
  -- rule 43: everyone else of the group in this channel, which the message names
  (if role = .singleGuest then [] else
    [acting ws "create" "channel"
      [("@visibility", "groupDm"), ("shared_channel", channel), ("%all_in_channel", true)]])

/-- What a Channel Manager assignment gives (rules 17 to 19, 21, 23, 24, 29
and 47). Assigning managers is apart (`managerAssigning`). -/
def managerPatterns (account : Account) (channel : Value) : Permission :=
  let types := roleTypes account
  let ws := account.workspace
  let id : Key × Value := ("@id", channel)
  let link : Key × Value := ("@channel", channel)
  let owned : Key × Value := ("@owner_org", account.organisation.id)
  [acting ws "archive" "channel" [id], acting ws "rename" "channel" [id],
    acting ws "remove" "membership" [link],
    acting ws "setPosting" "channel" [id, owned], acting ws "restrictArchiving" "channel" [id],
    acting ws "restrictInvites" "channel" [id],
    acting ws "restrictExternalInvites" "channel" [id]] ++
  (fullRoles.map fun added => acting ws "create" "membership" [link, ("@member.role", added)]) ++
  -- rule 24: convert to private, only with a role that may create a private channel
  Permission.both [acting ws "convertToPrivate" "channel" [id, ("@visibility", "public")]]
    (bySetting .createPrivate types []) ++
  bySetting .connectInvite types (acting ws "connectInvite" "channel" [id, owned])

/-- What a Channel Manager assignment gives for assigning managers (rule
27). It is put with the memberships by `Permission.both`, so it holds only
in a channel the manager is in. -/
def managerAssigning (workspace channel : Value) : Permission :=
  [acting workspace "assignManager" "channel" [("@id", channel)]]

/-- What a posting grant on a channel gives (rule 28). It is put with the
memberships by `Permission.both`, so it holds only in a channel the person
is in. -/
def postingPatterns (workspace own channel : Value) : Permission :=
  [acting workspace "create" "message"
    [("@channel", channel), ("@author", own), ("@channel.posting_by", "listed")]]

/-- What a delegation gives (rules 44, 45, 48, 51 and 52). -/
def delegationPatterns (account : Account) : Delegation → Permission
  | .appManager =>
    installing account.workspace [("@workspace.app_approval", true), ("@approval", "none")]
  | .connectApprover => connectManagement account.workspace account.organisation.id

/-- What a Slack Connect connection of the account's organisation gives an
account that is not a guest (rule 49). It is put with the memberships by
`Permission.both`, so it holds only in a channel the account is in. A guest
gets nothing from it: a guest adds people only as the guest table allows. -/
def connectionPatterns (workspace : Value) (connection : Connection) : Permission :=
  match connection.level with
  | .postAndInvite =>
    [acting workspace "inviteTeammate" "channel" [("@id", connection.channel)]]
  | _ => []

/-- What a managed workflow gives (rule 63), for a workflow of the account's
organisation. -/
def workflowPatterns (workspace organisation workflow : Value) : Permission :=
  [acting workspace "update" "workflow" [("@id", workflow), ("@owner_org", organisation)],
    acting workspace "changePermissions" "workflow"
      [("@id", workflow), ("@owner_org", organisation)]]

/-- What a contact gives: direct messages with that person (rule 42). -/
def contactPatterns (workspace person : Value) : Permission :=
  [acting workspace "create" "channel" [("@visibility", "dm"), ("@peer.id", person)]]

/-- What an organisation role gives (rules 9, 14, 44, 45, 48, 53, 66, 68 and
69), with the organisation written in, under the account of a workspace. -/
def orgRolePatterns (workspace organisation : Value) (orgRole : OrgRole) : Permission :=
  let org : Key × Value := ("@owner_org", organisation)
  match orgRole with
  | .none => []
  | .orgAdmin => orgPatterns org
  | .orgOwner => orgPatterns org ++ setting org
  | .orgPrimaryOwner =>
    orgPatterns org ++ setting org ++
    ((orgDeactivatable ++ (["owner"] : List Value)).flatMap fun target =>
      (["orgAdmin", "orgOwner"] : List Value).map fun targetOrgRole =>
        acting workspace "deactivate" "account"
          [("@workspace.enterprise", true), org, ("@role", target),
            ("@org_role", targetOrgRole)])
where
  /-- What every Org Admin and Org Owner may do. -/
  orgPatterns (org : Key × Value) : Permission :=
    (orgDeactivatable.map fun target =>
      acting workspace "deactivate" "account"
        [("@workspace.enterprise", true), org, ("@role", target), ("@org_role", "none")]) ++
    ((["multiGuest", "singleGuest"] : List Value).map fun guest =>
      acting workspace "changeRole" "account" [org, ("@role", guest), ("new_role", "member")]) ++
    (administrativeChanges.map fun change =>
      acting workspace "changeRole" "account" (org :: change)) ++
    (orgRoleChanges orgRole).map (fun change =>
      acting workspace "changeOrgRole" "account" (org :: change)) ++
    [acting workspace "orgApprove" "app" [org], acting workspace "orgRestrict" "app" [org]] ++
    -- rules 44, 45 and 48: Slack Connect, in an Enterprise organisation
    connectManagement workspace org.2 ++
    -- rule 14: a channel in several workspaces, under the organisation's setting
    ((["public", "private"] : List Value).flatMap fun visibility =>
      bySetting .createMultiWorkspace [.orgAdmin]
        (acting workspace "create" "channel"
          [org, ("%multi_workspace", true), ("@visibility", visibility)]))
  /-- Setting the organisation's policy for `@channel`. -/
  setting (org : Key × Value) : Permission :=
    [acting workspace "changeSetting" "setting" [("@id", "orgMentionChannel"), org]]

/--
Rules 31, 32, 33, 66 and 67: `@channel` and `@here` under the setting in
force, and the change of that setting. The organisation's policy is used
when it is locked against the workspaces' edits
(`@org.mention_channel_locked: true`); the workspace's setting only when it
is not (`@org.mention_channel_locked: false`), so an organisation record
left out allows neither. In an Enterprise organisation a role type that is
not an owner or admin type uses the mention only in a channel that is not
large: its grant asks for `%large_channel: false` or for
`@workspace.enterprise: false`. The grants hold where the account's role
does (`messageReach`), so a role in one workspace decides no mention in
another.
-/
def mentionPolicy (account : Account) : Policy :=
  let types := roleTypes account
  let ws := account.workspace
  let sizes (roleType : RoleType) : List (List (Key × Value)) :=
    if roleType.isAdmin then [[]]
    else [[("%large_channel", false)], [("@workspace.enterprise", false)]]
  let grants (roleType : RoleType) (setting : List (Key × Value)) : Permission :=
    (sizes roleType).map fun size =>
      acting ws "mention" "message"
        (([("mention", "channel"), ("@channel.allow_channel_mentions", true)] : Pattern) ++
          size ++ setting)
  let underOrg := types.flatMap fun roleType =>
    grants roleType [("@org.mention_channel_locked", true), (orgMentionKey roleType, true)]
  let underWorkspace := types.flatMap fun roleType =>
    grants roleType
      [("@org.mention_channel_locked", false), (settingKey .mentionChannel roleType, true)]
  let changing : Permission :=
    if account.role.isOwner then
      [acting ws "changeSetting" "setting"
        [("@id", "mentionChannel"), ("@workspace", ws), ("@org.mention_channel_locked", false)]]
    else []
  .grant (Permission.both (underOrg ++ underWorkspace) (messageReach account) ++ changing)

/-- Rule 52: approving and restricting apps, by owners and by each app manager
delegation, for an app of their workspace that the organisation has not
resolved: a grant on `@org_resolution: none`, so an app passed without its
organisation's resolution is not resolved. -/
def appApprovalPatterns (account : Account) : Permission :=
  let ws := account.workspace
  let resolving : Permission :=
    [acting ws "approve" "app" [("@workspace", ws), ("@org_resolution", "none")],
      acting ws "restrict" "app" [("@workspace", ws), ("@org_resolution", "none")]]
  let byDelegation : Delegation → Permission
    | .appManager => resolving
    | .connectApprover => []
  (if account.role.isOwner then resolving else []) ++ (duties account).flatMap byDelegation

/-- Rule 55: adding an app to a channel the person is in, where the app may
be used: all channels, the channels listed, or all but those listed. The
message names the app, and the app's record is passed with the channel
under the name `app`. Whether the channel is among those the app's setting
lists is derived (`%app_listed`). An app for all but the channels listed is
excluded where it is listed, and where that value is left out. A pair whose
fact was left out counts as met: `%app_listed` not derived, or `@app.where`
when the record `app` was not passed. -/
def appPlacementPolicy (account : Account) : Policy :=
  let ws := account.workspace
  (Policy.grant (account.channels.flatMap fun channel =>
    [acting ws "addApp" "channel" [("@id", channel), ("@app.where", "all")],
      acting ws "addApp" "channel"
        [("@id", channel), ("@app.where", "only"), ("%app_listed", true)],
      acting ws "addApp" "channel" [("@id", channel), ("@app.where", "except")]])).excluding
    [[("cmd", "addApp"), ("@app.where", "except"), ("%app_listed", true)]]

/-- What an active account gives. What holds only in a channel the account
is in is put with its memberships by `Permission.both`: assigning managers,
a posting grant, and inviting teammates to a shared channel. -/
def activePolicy (account : Account) : Policy :=
  let ws := account.workspace
  let grants : Permission :=
    rolePatterns account ++
    account.channels.flatMap (membershipPatterns account) ++
    account.managed.flatMap (managerPatterns account) ++
    Permission.both (account.managed.flatMap (managerAssigning ws))
      (channelsAsEntity account.channels) ++
    Permission.both (account.posting.flatMap (postingPatterns ws account.id))
      (channelsAsLink account.channels) ++
    (duties account).flatMap (delegationPatterns account) ++
    (if account.role.isGuest then []
      else Permission.both (account.organisation.connections.flatMap (connectionPatterns ws))
        (channelsAsEntity account.channels)) ++
    account.workflows.flatMap (workflowPatterns ws account.organisation.id) ++
    listingPatterns account ++
    account.contacts.flatMap (contactPatterns ws) ++
    appApprovalPatterns account ++
    orgRolePatterns ws account.organisation.id account.orgRole
  Policy.merge [.grant grants, mentionPolicy account, appPlacementPolicy account]

/-- What one account record gives a person who is signed in, before the
exclusions that hold for everyone. -/
def accountPolicy (account : Account) : Policy :=
  let base : Policy :=
    match account.status with
    | .deactivated => .grant []
    -- rules 5 and 12: an invited person only accepts an invitation
    | .invited => .grant (account.invitations.map fun invitation =>
        acting account.workspace "accept" "invitation"
          [("@id", invitation), ("%invitation_live", true)])
    | .active => activePolicy account
  -- rule 6: a guest whose account has not expired
  if account.role.isGuest then Policy.both base (.grant [[("%expired", false)]]) else base

/-- What a scope lets a bot do, where it may reach (rules 31, 34, 56 and
57), under the workspace its app is installed in. -/
def scopePatterns (workspace bot : Value) : Scope → Permission
  | .chatWrite =>
    [acting workspace "create" "message"
        [("@author", bot), ("@channel.posting_by", "everyone")],
      acting workspace "mention" "message"
        [("mention", "channel"), ("@channel.allow_channel_mentions", true)],
      acting workspace "mention" "message"
        [("mention", "everyone"), ("@channel.general", true),
          ("@channel.allow_everyone_mentions", true)]]
  | .chatWritePublic => []
  | .channelsHistory => [acting workspace "load" "message" [("@channel.visibility", "public")]]
  | .groupsHistory => [acting workspace "load" "message" [("@channel.visibility", "private")]]

/-- Where a scope lets a bot reach beyond the channels it is in: the public
channels that lie in the workspace the message names (rule 56). -/
def scopeReach : Scope → Permission
  | .chatWritePublic =>
    [[("cmd", "create"), ("@channel.visibility", "public"), ("%in_workspace", true)],
      [("cmd", "mention"), ("@channel.visibility", "public"), ("%in_workspace", true)]]
  | _ => []

/-- What a scope lets a bot do outside the channels it is in (rule 57). -/
def scopeOwn (workspace bot : Value) : Scope → Permission
  | .chatWrite => [acting workspace "remove" "message" [("@author", bot)]]
  | _ => []

/-- What a scope lets a user token do, within what its person may do (rule
58). -/
def userScopePatterns : Scope → Permission
  | .chatWrite =>
    [act "create" "message" [], act "remove" "message" [], act "update" "message" [],
      act "mention" "message" []]
  | .chatWritePublic => []
  | .channelsHistory => [act "load" "message" [("@channel.visibility", "public")]]
  | .groupsHistory => [act "load" "message" [("@channel.visibility", "private")]]

/-- Where a bot reaches: the channels it is in, and what its scopes add. -/
def botReach (bot : Bot) : Permission :=
  channelsAsLink bot.channels ++ bot.scopes.flatMap scopeReach

/-- What a bot may do: what its scopes allow, where it may reach. -/
def botPolicy (bot : Bot) : Policy :=
  .union
    (.grant (Permission.both (bot.scopes.flatMap (scopePatterns bot.workspace bot.id))
      (botReach bot)))
    (.grant (bot.scopes.flatMap (scopeOwn bot.workspace bot.id)))

/-- The channels of an account that is in use. -/
def activeChannels (account : Account) : List Value :=
  match account.status with
  | .active => account.channels
  | _ => []

/-- Where a workflow token borrows its runner's visibility (rules 60 and
61): reading a channel it was tripped from or that was picked in its form,
when the runner is in it, and for a guest runner, while the guest has not
expired (`%expired: false`). -/
def borrowed (runner : Account) (sources : List Value) : Permission :=
  let reach := Permission.both (channelsAsLink (activeChannels runner))
    (sources.map fun source => [("cmd", "load"), ("@channel", source)])
  if runner.role.isGuest then Permission.both reach [[("%expired", false)]] else reach

/-- The policy of a holder, before the exclusions that hold for everyone. -/
def corePolicy : Holder → Policy
  | .person accounts => Policy.ofRoles accounts accountPolicy
  | .bot bot => botPolicy bot
  | .userToken account scopes =>
    Policy.both (accountPolicy account) (.grant (scopes.flatMap userScopePatterns))
  | .workflowToken bot runner sources =>
    -- rules 59 to 61: while the token lives, the bot's scopes, where the bot
    -- reaches or where it borrows its runner's visibility
    Policy.both
      (.grant (Permission.both (bot.scopes.flatMap (scopePatterns bot.workspace bot.id))
        (botReach bot ++ borrowed runner sources)))
      (.grant [[("%token_live", true)]])

/-- **The policy of a holder.** What its records give, inside the exclusions
that hold for everyone. -/
def policyOf (holder : Holder) : Policy :=
  (corePolicy holder).excluding globalExclusions

/-! ## Properties for every holder -/

/-- A pattern matches a query that has each of its pairs. -/
theorem matches_of_values {pattern : Pattern} {query : Query}
    (h : ∀ pair ∈ pattern, query pair.1 = some pair.2) : Matches pattern query :=
  fun pair hmem => ⟨pair.2, h pair hmem, .inr rfl⟩

/-- **A person whose accounts are all deactivated may do nothing**, whatever
else they hold, whatever the message and the facts. -/
theorem deactivated_allows_nothing (accounts : List Account)
    (hstatus : ∀ account ∈ accounts, account.status = .deactivated)
    (message actor entity : Query) :
    ¬ (policyOf (.person accounts)).AllowsEntity message actor entity := by
  intro h
  obtain ⟨account, hmem, hcore⟩ := Policy.ofRoles_allows_iff.mp h.allows.1
  simp only [accountPolicy, hstatus account hmem] at hcore
  split at hcore
  · exact Permission.not_permits_nil (Policy.allows_both_iff.mp hcore).1
  · exact Permission.not_permits_nil hcore

/-- **No one deactivates the Workspace Primary Owner**, whatever records they
hold: person, bot or token. -/
theorem primary_owner_never_deactivated (holder : Holder) (message actor entity : Query)
    (hcmd : message "cmd" = some "deactivate") (hname : message "name" = some "account")
    (hrole : gather message actor entity "@role" = some "primaryOwner") :
    ¬ (policyOf holder).AllowsEntity message actor entity := by
  apply Policy.not_allowsEntity_of_excluded
  refine ⟨act "deactivate" "account" [("@role", "primaryOwner")], by decide, ?_⟩
  apply matches_of_values
  intro pair hmem
  simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (gather_of_message (key := "cmd") (by decide)).trans hcmd
  · exact (gather_of_message (key := "name") (by decide)).trans hname
  · exact hrole

/-- **The general channel is never archived**, whoever asks. -/
theorem general_never_archived (holder : Holder) (message actor entity : Query)
    (hcmd : message "cmd" = some "archive") (hname : message "name" = some "channel")
    (hgeneral : gather message actor entity "@general" = some true) :
    ¬ (policyOf holder).AllowsEntity message actor entity := by
  apply Policy.not_allowsEntity_of_excluded
  refine ⟨act "archive" "channel" [("@general", true)], by decide, ?_⟩
  apply matches_of_values
  intro pair hmem
  simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (gather_of_message (key := "cmd") (by decide)).trans hcmd
  · exact (gather_of_message (key := "name") (by decide)).trans hname
  · exact hgeneral

/-- **No one posts in an archived channel**, whoever asks. -/
theorem archived_never_posted (holder : Holder) (message actor entity : Query)
    (hcmd : message "cmd" = some "create") (hname : message "name" = some "message")
    (harchived : gather message actor entity "@channel.archived" = some true) :
    ¬ (policyOf holder).AllowsEntity message actor entity := by
  apply Policy.not_allowsEntity_of_excluded
  refine ⟨act "create" "message" [("@channel.archived", true)], by decide, ?_⟩
  apply matches_of_values
  intro pair hmem
  simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (gather_of_message (key := "cmd") (by decide)).trans hcmd
  · exact (gather_of_message (key := "name") (by decide)).trans hname
  · exact harchived

/-- **An app the organisation has restricted is never installed**, whoever
asks. -/
theorem org_restricted_never_installed (holder : Holder) (message actor entity : Query)
    (hcmd : message "cmd" = some "install") (hname : message "name" = some "app")
    (hrestricted : gather message actor entity "@org_resolution" = some "restricted") :
    ¬ (policyOf holder).AllowsEntity message actor entity := by
  apply Policy.not_allowsEntity_of_excluded
  refine ⟨act "install" "app" [("@org_resolution", "restricted")], by decide, ?_⟩
  apply matches_of_values
  intro pair hmem
  simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (gather_of_message (key := "cmd") (by decide)).trans hcmd
  · exact (gather_of_message (key := "name") (by decide)).trans hname
  · exact hrestricted

/-- **No rule for channels reaches a direct message**, whoever asks: one is
not archived, deleted or managed, and no one is added to it or removed from
it. The key of the visibility is the channel's own where the channel is the
entity, and that of the channel the entity is in otherwise. -/
theorem direct_message_outside_channels (holder : Holder) (message actor entity : Query)
    {action : Value × Value × Key} (haction : action ∈ channelOnly) {visibility : Value}
    (hdirect : visibility ∈ (["dm", "groupDm"] : List Value))
    (hcmd : message "cmd" = some action.1) (hname : message "name" = some action.2.1)
    (hvisibility : gather message actor entity action.2.2 = some visibility) :
    ¬ (policyOf holder).AllowsEntity message actor entity := by
  apply Policy.not_allowsEntity_of_excluded
  refine ⟨act action.1 action.2.1 [(action.2.2, visibility)], ?_, ?_⟩
  · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr
        ⟨visibility, hdirect, List.mem_map.mpr ⟨action, haction, rfl⟩⟩)))
  · apply matches_of_values
    intro pair hmem
    simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (gather_of_message (key := "cmd") (by decide)).trans hcmd
    · exact (gather_of_message (key := "name") (by decide)).trans hname
    · exact hvisibility

/-- **A guest whose account has expired may do nothing**, whatever channels
and records they hold. The application derives `%expired`; a guest is
refused when it is `true`, and when it is left out. -/
theorem expired_guest_allows_nothing (accounts : List Account)
    (hguest : ∀ account ∈ accounts, account.role.isGuest = true)
    (message actor entity : Query) (hexpired : entity "%expired" ≠ some (.boolean false)) :
    ¬ (policyOf (.person accounts)).AllowsEntity message actor entity := by
  intro h
  obtain ⟨account, hmem, hcore⟩ := Policy.ofRoles_allows_iff.mp h.allows.1
  simp only [accountPolicy, hguest account hmem, ↓reduceIte] at hcore
  obtain ⟨_, hlive⟩ := Policy.allows_both_iff.mp hcore
  obtain ⟨pattern, hpattern, hmatch⟩ := hlive
  rw [List.mem_singleton.mp hpattern] at hmatch
  obtain ⟨found, hget, hor⟩ := hmatch ("%expired", false) (List.mem_singleton.mpr rfl)
  rw [gather_of_derived (by decide)] at hget
  rcases hor with hstar | hsame
  · exact absurd hstar (by decide)
  · rw [← hsame] at hget
    exact hexpired hget

/-! ## Derived values: what a policy cannot work out -/

/-- **No policy says a time has passed.** No policy allows exactly the queries
in which `now` is before `deadline`, each a number: the deactivation date of
a guest (rule 6), the end of an invitation's 30 days (rule 12), the end of
the editing window (rule 35), the 15 minutes of a workflow token (rule 59). -/
theorem no_policy_sees_deadline :
    ¬ ∃ policy : Policy, ∀ now deadline : Nat,
        policy.Allows (queryOf [("now", .number now), ("deadline", .number deadline)]) ↔
          now < deadline :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ## The world -/

/-- A role as the value stored on an account. -/
def Role.value : Role → Value
  | .primaryOwner => "primaryOwner"
  | .owner => "owner"
  | .admin => "admin"
  | .member => "member"
  | .multiGuest => "multiGuest"
  | .singleGuest => "singleGuest"

/-- The organisation of the workspace. It owns `c-deal`, shared with
`globex` and `initech`. -/
def acme : Organisation := ⟨"acme", [⟨"c-deal", .owner, ["globex", "initech"]⟩]⟩

/-- An organisation that may post and invite in `c-deal`. -/
def globex : Organisation :=
  ⟨"globex", [⟨"c-deal", .postAndInvite, ["acme", "initech"]⟩]⟩

/-- An organisation that may only post in `c-deal`. -/
def initech : Organisation := ⟨"initech", [⟨"c-deal", .postOnly, ["acme", "globex"]⟩]⟩

/-- An organisation that shares no channel with `acme`. -/
def zeta : Organisation := ⟨"zeta", []⟩

/-- An active account of `acme` in `w-acme` with no records beyond its role. -/
def plain (id : Value) (role : Role) : Account :=
  ⟨id, role, .none, .active, acme, "w-acme", [], [], [], [], [], [], [], [], [], []⟩

/-- The Workspace Primary Owner. -/
def paula : Account := { plain "paula" .primaryOwner with channels := ["c-general"] }

/-- A Workspace Owner. -/
def olga : Account := { plain "olga" .owner with channels := ["c-general", "c-plans"] }

/-- A Workspace Admin. -/
def adam : Account := { plain "adam" .admin with channels := ["c-general", "c-eng", "g-mbg"] }

/-- `adam`'s own record in `w-two`, where he is a member. -/
def adamInTwo : Account := { plain "adam" .member with workspace := "w-two", channels := ["c-x"] }

/-- A member who manages `c-eng`, is listed to post in `c-news` (which she is
not in), manages app requests, manages the workflow `wf-1`, and is listed to
use the app `a1`. -/
def mia : Account :=
  { plain "mia" .member with
    channels := ["c-general", "c-eng", "c-plans", "c-deal", "d-mb", "g-mbg"]
    managed := ["c-eng"]
    posting := ["c-news"]
    delegations := [.appManager]
    workflows := ["wf-1"]
    appsToUse := ["a1"] }

/-- A member with no other duty, listed to use the workflows `wf-1` and `wf-4`
and to copy `wf-2` and `wf-4`. -/
def ben : Account :=
  { plain "ben" .member with
    channels := ["c-general", "c-eng", "d-mb", "g-mbg"]
    workflowsToUse := ["wf-1", "wf-4"]
    workflowsToCopy := ["wf-2", "wf-4"] }

/-- `ben`, named to approve Slack Connect requests and manage its channels. -/
def benApprover : Account := { ben with delegations := [.connectApprover] }

/-- A Multi-Channel Guest. -/
def gina : Account := { plain "gina" .multiGuest with channels := ["c-eng", "c-plans"] }

/-- A Single-Channel Guest. -/
def sam : Account := { plain "sam" .singleGuest with channels := ["c-eng"] }

/-- A Multi-Channel Guest of another workspace of the organisation. -/
def gail : Account :=
  { plain "gail" .multiGuest with workspace := "w-other", channels := ["c-other"] }

/-- A deactivated member, who was in every channel. -/
def dora : Account :=
  { plain "dora" .member with
    status := .deactivated, channels := ["c-general", "c-eng", "c-plans"] }

/-- Someone invited to the workspace, not yet joined. -/
def nina : Account := { plain "nina" .member with status := .invited, invitations := ["inv-7"] }

/-- An Org Owner, who is a member of the workspace. -/
def oscar : Account := { plain "oscar" .member with orgRole := .orgOwner }

/-- An Org Admin, who is a member of the workspace. -/
def oona : Account := { plain "oona" .member with orgRole := .orgAdmin }

/-- The Org Primary Owner. -/
def opal : Account := { plain "opal" .member with orgRole := .orgPrimaryOwner }

/-- A member of `globex` in `c-deal`. -/
def xena : Account :=
  { plain "xena" .member with
    organisation := globex, workspace := "w-globex", channels := ["c-deal"] }

/-- An admin of `globex` in `c-deal`. -/
def gus : Account :=
  { plain "gus" .admin with
    organisation := globex, workspace := "w-globex", channels := ["c-deal"] }

/-- A member of `initech` in `c-deal`. -/
def ivan : Account :=
  { plain "ivan" .member with
    organisation := initech, workspace := "w-initech", channels := ["c-deal"] }

/-- A Multi-Channel Guest of `globex` in `c-deal`. -/
def gwen : Account :=
  { plain "gwen" .multiGuest with
    organisation := globex, workspace := "w-globex", channels := ["c-deal"] }

/-- A member of `zeta`. -/
def zed : Account :=
  { plain "zed" .member with organisation := zeta, workspace := "w-zeta", channels := ["c-z"] }

/-- A member of the workspace `w-two`. -/
def wes : Account := { plain "wes" .member with workspace := "w-two" }

/-- A bot of `w-acme` that reads and posts in the channel it is in. -/
def helper : Bot := ⟨"helper", "w-acme", [.chatWrite, .channelsHistory], ["c-eng"]⟩

/-- A bot of `w-acme` that may post in any public channel of it, and is in none. -/
def herald : Bot := ⟨"herald", "w-acme", [.chatWrite, .chatWritePublic], []⟩

/-- A bot of `w-acme` that may also read private channels. -/
def relay : Bot :=
  ⟨"relay", "w-acme", [.chatWrite, .channelsHistory, .groupsHistory], ["c-eng"]⟩

/-! ### Channels -/

/-- What is stored on a channel, and the two values the application derives
about it: its members counted against 10,000, and the workspaces it lies in,
a list, from which `%in_workspace` and `%multi_workspace` are worked out. -/
structure Channel where
  /-- The channel's id. -/
  id : Value
  /-- `public`, `private`, `dm` or `groupDm`. -/
  visibility : Value
  /-- Whether it is the general channel. -/
  general : Bool := false
  /-- Whether it is archived. -/
  archived : Bool := false
  /-- Who posts in it: `everyone`, `admins` or `listed`. -/
  postingBy : Value := "everyone"
  /-- The organisation that owns it. -/
  ownerOrg : Value := "acme"
  /-- Whether its members are kept from adding people. -/
  invitesRestricted : Bool := false
  /-- Whether its members are kept from archiving it. -/
  archiveRestricted : Bool := false
  /-- Whether its members are kept from inviting external people. -/
  externalInvitesRestricted : Bool := false
  /-- Whether its posting permission allows `@channel` and `@here`. -/
  allowChannelMentions : Bool := true
  /-- Whether its posting permission allows `@everyone`. -/
  allowEveryoneMentions : Bool := true
  /-- The workspaces it lies in. A list, so never a fact: only derived from. -/
  workspaces : List Value := ["w-acme"]
  /-- Whether it has 10,000 members or more, as the application counts them. -/
  large : Bool := false

/-- A channel's stored fields, when it is the entity checked: each under
its own name. -/
def Channel.fields (channel : Channel) : List (Key × Value) :=
  [("@id", channel.id), ("@visibility", channel.visibility),
    ("@general", .boolean channel.general), ("@archived", .boolean channel.archived),
    ("@posting_by", channel.postingBy), ("@owner_org", channel.ownerOrg),
    ("@invites_restricted", .boolean channel.invitesRestricted),
    ("@archive_restricted", .boolean channel.archiveRestricted),
    ("@external_invites_restricted", .boolean channel.externalInvitesRestricted),
    ("@allow_channel_mentions", .boolean channel.allowChannelMentions),
    ("@allow_everyone_mentions", .boolean channel.allowEveryoneMentions)]

/-- A channel's stored fields, when the entity checked is in it: the record
named `channel`. -/
def Channel.record (channel : Channel) : List (Key × Value) :=
  [("@channel.visibility", channel.visibility),
    ("@channel.general", .boolean channel.general),
    ("@channel.archived", .boolean channel.archived),
    ("@channel.posting_by", channel.postingBy), ("@channel.owner_org", channel.ownerOrg),
    ("@channel.invites_restricted", .boolean channel.invitesRestricted),
    ("@channel.allow_channel_mentions", .boolean channel.allowChannelMentions),
    ("@channel.allow_everyone_mentions", .boolean channel.allowEveryoneMentions)]

/-- The values the application derives about a channel for a check under the
workspace the message names: whether the channel lies in that workspace,
whether it lies in more than one (a count), and whether it has 10,000 members
or more (a count). -/
def Channel.derived (channel : Channel) (workspace : Value) : List (Key × Value) :=
  [("%in_workspace", .boolean (channel.workspaces.contains workspace)),
    ("%multi_workspace", .boolean (decide (channel.workspaces.length > 1))),
    ("%large_channel", .boolean channel.large)]

/-- The general channel. -/
def general : Channel := { id := "c-general", visibility := "public", general := true }
/-- A public channel. -/
def eng : Channel := { id := "c-eng", visibility := "public" }
/-- `c-eng`, with members kept from archiving it. -/
def engLocked : Channel := { eng with archiveRestricted := true }
/-- `c-eng`, with `@channel` and `@here` not allowed. -/
def engQuiet : Channel := { eng with allowChannelMentions := false }
/-- `c-eng`, with 10,000 members or more. -/
def engLarge : Channel := { eng with large := true }
/-- The general channel, with `@everyone` not allowed. -/
def generalQuiet : Channel := { general with allowEveryoneMentions := false }
/-- A public channel few are in. -/
def design : Channel := { id := "c-design", visibility := "public" }
/-- A private channel. -/
def plans : Channel := { id := "c-plans", visibility := "private" }
/-- A private channel whose members may not add people. -/
def board : Channel := { id := "c-board", visibility := "private", invitesRestricted := true }
/-- A public channel shared with `globex` and `initech`. -/
def deal : Channel := { id := "c-deal", visibility := "public" }
/-- `c-deal`, with members kept from inviting external people. -/
def dealLocked : Channel := { deal with externalInvitesRestricted := true }
/-- A public channel of `globex`. -/
def theirs : Channel :=
  { id := "c-theirs", visibility := "public", ownerOrg := "globex", workspaces := ["w-globex"] }
/-- An archived channel. -/
def old : Channel := { id := "c-old", visibility := "public", archived := true }
/-- A channel where only the people listed post. -/
def news : Channel := { id := "c-news", visibility := "public", postingBy := "listed" }
/-- A private channel where only the people listed post. -/
def secretNews : Channel := { id := "c-snews", visibility := "private", postingBy := "listed" }
/-- A channel where only owners and admins post. -/
def notices : Channel := { id := "c-notices", visibility := "public", postingBy := "admins" }
/-- A public channel of the workspace `w-two` of the organisation. -/
def cx : Channel := { id := "c-x", visibility := "public", workspaces := ["w-two"] }
/-- `c-x`, with 10,000 members or more. -/
def cxLarge : Channel := { cx with large := true }
/-- A public channel shared to both workspaces of the organisation. -/
def everywhere : Channel :=
  { id := "c-all", visibility := "public", workspaces := ["w-acme", "w-two"] }
/-- A direct message between `mia` and `ben`. -/
def dmMiaBen : Channel := { id := "d-mb", visibility := "dm" }
/-- A group direct message. -/
def groupDm : Channel := { id := "g-mbg", visibility := "groupDm" }
/-- A new public channel. -/
def newPublic : Channel := { id := "c-new", visibility := "public" }
/-- A new private channel. -/
def newPrivate : Channel := { id := "c-new", visibility := "private" }

/-! ### Messages and actors -/

/-- A message: an action on a kind of entity, under the account of a
workspace, `w-acme` unless another is named, with more keys. -/
def ask (cmd name : Value) (more : List (Key × Value) := []) (workspace : Value := "w-acme") :
    Query :=
  queryOf ([("cmd", cmd), ("name", name), ("workspace", workspace)] ++ more)

/-- The actor query of a person: the record named `actor`, and nothing else. -/
def personActor (account : Account) : Query := queryOf [("@actor.id", account.id)]

/-- The actor query of a bot or a workflow token, which has no record of a person. -/
def noActor : Query := queryOf []

/-! ### Facts -/

/-- **The records every check passes.** These are the records that an
exclusion of some policy of the analysis tests: `channel`, the channel the
entity is in, whose `general`, `archived` and `visibility` the exclusions
around the whole test, and `app`, the app added to a channel, whose `where`
the exclusion of rule 55 tests. A record that is not passed counts as left
out, and an exclusion that tests one of its fields applies wherever the rest
of its pattern matches. So each check passes both, with no fields where the
entity has none. `excludedRecords_mem_testedRecords` checks that no policy of
the analysis tests another. -/
def testedRecords : List String := ["channel", "app"]

/-- The keys that say the records of `testedRecords` were passed, which the
core writes for each, with no fields too. -/
def testedMarks : List (Key × Value) := [("@channel.", true), ("@app.", true)]

-- They are the keys the core writes for those records (`markRecord`).
example :
    testedMarks = testedRecords.map fun record => (markRecord record, Value.boolean true) := by
  decide

/-- The keys that say the records `workspace` and `org` were passed, and
those of `testedRecords`. -/
def recordMarks : List (Key × Value) :=
  ([("@workspace.", true), ("@org.", true)] : List (Key × Value)) ++ testedMarks

/-- What is passed with every entity: the records `workspace` and `org` of the
workspace the message names, as Slack has them by default; the records
`channel` and `app`, with no fields unless the entity's own facts give them
some; the key that says each of these was passed; and the derived value
`%expired`: whether the account the person holds in the workspace the
message names, or the account of the person who ran a workflow token, is a
guest account whose deactivation date has passed. -/
def standing : List (Key × Value) :=
  workspaceDefaults ++ orgDefaults ++ recordMarks ++ ([("%expired", false)] : List (Key × Value))

/-- What is passed with every entity, with one key that says a record was
passed taken out: the facts of a check made without that record. -/
def standingWithout (mark : Key) : List (Key × Value) :=
  standing.filter fun pair => pair.1 != mark

/-- The facts about an entity: the changes first, which a lookup reads before
the rest, then the entity's own facts, then what is passed with every entity. -/
def facts (own : List (Key × Value)) (changes : List (Key × Value) := []) : Query :=
  queryOf (changes ++ own ++ standing)

/-- A channel as the entity checked, under the workspace the message names. -/
def channel (c : Channel) (changes : List (Key × Value) := []) (workspace : Value := "w-acme") :
    Query :=
  facts (c.fields ++ c.derived workspace) changes

/-- A message in a channel, by an author: a person, or a bot. The channel is a
field of the message, and its record is passed under the name `channel`. -/
def message (c : Channel) (author : Value) (authorKind : Value := "person")
    (changes : List (Key × Value) := []) (workspace : Value := "w-acme") : Query :=
  facts ([("@author", author), ("@author_kind", authorKind), ("@channel", c.id)] ++ c.record ++
    c.derived workspace) changes

/-- A membership of a channel for someone of a role. The account it is for is
passed as the record `member`: its role, and the channel a Single-Channel
Guest is already in, `none` when there is none (`guest_channel`). -/
def membership (c : Channel) (role : Value) (guestChannel : Value := "none")
    (changes : List (Key × Value) := []) (workspace : Value := "w-acme") : Query :=
  facts ([("@channel", c.id)] ++ c.record ++
    [("@member.", Value.boolean true), ("@member.role", role),
      ("@member.guest_channel", guestChannel)] ++ c.derived workspace)
    changes

/-- An account of `w-acme` as the entity checked, with its workspace and
organisation roles, and whether its person has an account in one workspace
only, which the application derives by counting them (`%one_workspace`). -/
def account (role : Value) (orgRole : Value := "none") (personIn : List Value := ["w-acme"])
    (changes : List (Key × Value) := []) : Query :=
  facts [("@id", "someone"), ("@role", role), ("@org_role", orgRole), ("@workspace", "w-acme"),
    ("@owner_org", "acme"), ("%one_workspace", .boolean (decide (personIn.length = 1)))] changes

/-- The message that starts a direct or group direct message, naming the
channel the two share, if any (`shared_channel`). -/
def writing (shared : Option Value) (workspace : Value := "w-acme") : Query :=
  ask "create" "channel" (shared.toList.map fun named => ("shared_channel", named)) workspace

/-- A new direct or group direct message with one person, passed with the
record of that person under the name `peer`: their id, role and organisation.
The application derives whether the person has an account in the workspace the
message names (`%peer_in_workspace`), and, where the message names a channel,
whether they are in it (`%peer_in_channel`). -/
def dmWith (visibility : Value) (peer : Account) (shared : Option Value := none)
    (changes : List (Key × Value) := []) (workspace : Value := "w-acme") : Query :=
  facts (({ id := "d-new", visibility := visibility } : Channel).fields ++
    [("@peer.", Value.boolean true), ("@peer.id", peer.id), ("@peer.role", peer.role.value),
      ("@peer.org", peer.organisation.id),
      ("%peer_in_workspace", .boolean (peer.workspace == workspace))] ++
    shared.toList.map fun named => ("%peer_in_channel", .boolean (peer.channels.contains named)))
    changes

/-- A new group direct message as a whole. The application derives whether
every other person in it is of the organisation the message's workspace
belongs to (`%all_in_org`), and, where the message names a channel, whether
every other person is in it (`%all_in_channel`). -/
def groupWith (others : List Account) (organisation : Value) (shared : Option Value := none) :
    Query :=
  facts (({ id := "g-new", visibility := "groupDm" } : Channel).fields ++
    [("%all_in_org", .boolean (others.all fun other => other.organisation.id == organisation))] ++
    shared.toList.map fun named =>
      ("%all_in_channel", .boolean (others.all fun other => other.channels.contains named)))

/-- Whether a person, signed in with one account, may start a group direct
message with some people: one question for each of them, and one for the group
as a whole, all of which must be answered yes. The sender may name any channel
as shared; only a channel the asker is in can meet a pattern, so each question
is tried with no channel named and with each of those. -/
def startsGroup (asker : Account) (others : List Account) : Bool :=
  let names : List (Option Value) := none :: asker.channels.map some
  let allowed (shared : Option Value) (entity : Query) : Bool :=
    decide ((policyOf (.person [asker])).AllowsOperation (writing shared asker.workspace)
      (personActor asker) (.create entity))
  (others.all fun other => names.any fun shared =>
    allowed shared (dmWith "groupDm" other shared (workspace := asker.workspace))) &&
  names.any fun shared => allowed shared (groupWith others asker.organisation.id shared)

/-- An invitation to the workspace, to a role. -/
def invitation (id role : Value) (changes : List (Key × Value) := []) : Query :=
  facts [("@id", id), ("@role", role), ("@workspace", "w-acme")] changes

/-- An app installed in `w-acme`: its approval in the workspace, the
organisation's resolution of it (`none` where it has none), and who may use
it: `everyone`, `listed` or `none`. The people it lists are records they
hold (`appsToUse`). -/
def app (approval : Value) (resolution : Value := "none") (use : Value := "everyone")
    (changes : List (Key × Value) := []) (id : Value := "a1") : Query :=
  facts [("@id", id), ("@workspace", "w-acme"), ("@owner_org", "acme"),
    ("@approval", approval), ("@org_resolution", resolution), ("@use", use)] changes

/-- A workflow of `acme`, with who may use and copy it: `everyone` or `listed`.
The people each list names are records they hold (`workflowsToUse`,
`workflowsToCopy`). -/
def workflowEntity (id use copy : Value) : Query :=
  facts [("@id", id), ("@workspace", "w-acme"), ("@owner_org", "acme"), ("@use", use),
    ("@copy", copy)]

/-- Whether a person may run a workflow: the run itself, and one question
for each of its steps, all of which must be answered yes. -/
def runs (holder : Holder) (actor workflow : Query) (steps : List (Query × Query)) : Bool :=
  decide ((policyOf holder).AllowsEntity (ask "run" "workflow") actor workflow) &&
    steps.all fun step => decide ((policyOf holder).AllowsOperation step.1 actor (.create step.2))

/-! ## Rules -/

/-! ### Rule 1: Only the Primary Owner deletes or transfers the workspace (Covered) -/

/-- The workspace `w-acme`, as the entity checked. -/
def acmeWorkspace : Query := facts [("@id", "w-acme")]

example : (policyOf (.person [paula])).AllowsEntity (ask "deleteWorkspace" "workspace")
    (personActor paula) acmeWorkspace := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "deleteWorkspace" "workspace")
    (personActor olga) acmeWorkspace := by decide
-- Paula acting under a workspace she holds no account in deletes nothing.
example : ¬ (policyOf (.person [paula])).AllowsEntity
    (ask "deleteWorkspace" "workspace" [] "w-two")
    (personActor paula) acmeWorkspace := by decide

/-! ### Rule 2: Who changes a role depends on their role and the account's role (Covered)

An admin promotes a member to admin and manages guest roles; an owner also
promotes to owner and demotes admins; only the Primary Owner demotes owners.
A guest becomes an admin only by first becoming a member. All in the
admin's own workspace. The role asked for is a key of the message
(`new_role`), and the role the account has is its stored field (`@role`).
-/

example : (policyOf (.person [paula])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "admin")]) (personActor paula) (account "owner") := by
  decide
example : ¬ (policyOf (.person [olga])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "admin")]) (personActor olga) (account "owner") := by
  decide
example : (policyOf (.person [adam])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "admin")]) (personActor adam) (account "member") := by
  decide
example : ¬ (policyOf (.person [adam])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "member")]) (personActor adam) (account "owner") := by
  decide
example : ¬ (policyOf (.person [olga])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "admin")]) (personActor olga)
    (account "multiGuest") := by decide
-- No plain update of an account is granted: a change of role is made by its own message.
example : ¬ (policyOf (.person [paula])).AllowsOperation (ask "update" "account")
    (personActor paula)
    (.update (account "member") (account "member" (changes := [("@role", "owner")]))) := by
  decide
-- An admin of another organisation makes no one of `acme` an admin.
example : ¬ (policyOf (.person [gus])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "admin")] "w-globex") (personActor gus)
    (account "member") := by decide

/-! ### Rule 3: Who deactivates or removes an account depends on its role (Covered)

Outside an Enterprise organisation an account is deactivated; in one, it is
removed from a workspace. The table is the same: admins act on members and
guests, owners also on admins, the Primary Owner also on owners, and no one
on the Primary Owner. Whether the workspace is part of an Enterprise
organisation is a field of its record (`@workspace.enterprise`).
-/

/-- The settings of a workspace that is not part of an Enterprise organisation. -/
def standalone : List (Key × Value) := [("@workspace.enterprise", false)]

example : (policyOf (.person [adam])).AllowsEntity (ask "deactivate" "account")
    (personActor adam) (account "member" (changes := standalone)) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "deactivate" "account")
    (personActor adam) (account "admin" (changes := standalone)) := by decide
example : (policyOf (.person [paula])).AllowsEntity (ask "deactivate" "account")
    (personActor paula) (account "owner" (changes := standalone)) := by decide
example : ¬ (policyOf (.person [paula])).AllowsEntity (ask "deactivate" "account")
    (personActor paula) (account "primaryOwner" (changes := standalone)) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ask "removeFromWorkspace" "account")
    (personActor adam) (account "member") := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "removeFromWorkspace" "account")
    (personActor adam) (account "admin") := by decide
-- In an Enterprise organisation an admin does not deactivate.
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "deactivate" "account")
    (personActor adam) (account "member") := by decide

/-! ### Rule 4: A deactivated account may do nothing (Covered)

`deactivated_allows_nothing` proves it for every person.
-/

example : (policyOf (.person [ben])).AllowsEntity (ask "load" "message") (personActor ben)
    (message eng "mia") := by decide
example : ¬ (policyOf (.person [dora])).AllowsEntity (ask "load" "message") (personActor dora)
    (message eng "mia") := by decide

/-! ### Rule 5: A person invited and not yet joined only accepts the invitation (Covered) -/

/-- The invitation sent to `nina`, with whether it is within its 30 days, as the
application derives it (rule 12). -/
def ninaInvitation (live : Bool) : Query := facts [("@id", "inv-7"), ("%invitation_live", live)]

example : (policyOf (.person [nina])).AllowsEntity (ask "accept" "invitation")
    (personActor nina) (ninaInvitation true) := by decide
example : ¬ (policyOf (.person [nina])).AllowsEntity (ask "join" "channel") (personActor nina)
    (channel design) := by decide
example : ¬ (policyOf (.person [nina])).AllowsOperation (ask "create" "invitation")
    (personActor nina) (.create (invitation "inv-1" "member")) := by decide
example : ¬ (policyOf (.person [nina])).AllowsEntity (ask "install" "app") (personActor nina)
    (app "none") := by decide

/-! ### Rule 6: A guest whose deactivation date has passed may do nothing (Derived value)

The application derives `%expired`: whether the account the person holds in
the workspace the message names is a guest account whose deactivation date
has passed, from that date and the clock (`no_policy_sees_deadline`). It
passes it with the entity's facts. A
guest's policy is put with a grant of `%expired: false` by `Policy.both`.
`expired_guest_allows_nothing` proves the rule for every guest, with the
value `true` or left out.
-/

/-- A message of `c-eng`, with `%expired` left out. -/
def engMessageUndated : Query :=
  queryOf (([("@author", "mia"), ("@author_kind", "person"), ("@channel", "c-eng")] :
      List (Key × Value)) ++
    eng.record ++ eng.derived "w-acme" ++ workspaceDefaults ++ orgDefaults ++ recordMarks)

example : (policyOf (.person [gina])).AllowsEntity (ask "load" "message")
    (personActor gina) (message eng "mia") := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ask "load" "message")
    (personActor gina) (message eng "mia" (changes := [("%expired", true)])) := by decide
-- With the value left out, the grant gives nothing.
example : ¬ (policyOf (.person [gina])).AllowsEntity (ask "load" "message")
    (personActor gina) engMessageUndated := by decide
-- A member's policy does not test it.
example : (policyOf (.person [ben])).AllowsEntity (ask "load" "message")
    (personActor ben) engMessageUndated := by decide

/-! ### Rule 7: Members add only Multi-Channel Guests, to private channels (Derived value)

Owners and admins add guests to any public channel that lies in their
workspace, and to the channels they are in. Whether a channel lies in the
workspace the message names is derived (`%in_workspace`), from the
workspaces the channel lies in, a list. A member adds a Multi-Channel Guest
only to a private channel they are in. The account added is passed as the
record `member`.
-/

example : (policyOf (.person [mia])).AllowsOperation (ask "create" "membership")
    (personActor mia) (.create (membership plans "multiGuest")) := by decide
example : ¬ (policyOf (.person [mia])).AllowsOperation (ask "create" "membership")
    (personActor mia) (.create (membership eng "multiGuest")) := by decide
example : (policyOf (.person [adam])).AllowsOperation (ask "create" "membership")
    (personActor adam) (.create (membership design "multiGuest")) := by decide
-- Adam is not in the private `c-plans`, and adds no one to it.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "create" "membership")
    (personActor adam) (.create (membership plans "multiGuest")) := by decide
-- `c-x` lies in `w-two`, where Adam holds no admin role.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "create" "membership")
    (personActor adam) (.create (membership cx "multiGuest")) := by decide

/-! ### Rule 8: A Single-Channel Guest is added to a channel only while in no other (Covered)

A limit of one. The channel the guest is in is stored on the account, the
field `guest_channel` of the record `member`, `none` when there is none. The
grant that adds a Single-Channel Guest asks for `@member.guest_channel:
none`, so a guest already in a channel, or a record passed without the
field, is refused. Every grant of an addition asks for `@member.role`, so a
membership passed without the record `member` is refused.
-/

example : (policyOf (.person [adam])).AllowsOperation (ask "create" "membership")
    (personActor adam) (.create (membership eng "singleGuest")) := by decide
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "create" "membership")
    (personActor adam) (.create (membership eng "singleGuest" "c-design")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "membership")
    (personActor ben) (.create (membership eng "singleGuest")) := by decide
-- With the field missing from the record `member` that was passed, the grant gives nothing.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "create" "membership")
    (personActor adam)
    (.create (facts (([("@channel", "c-eng"), ("@member.", true), ("@member.role", "singleGuest")] :
      List (Key × Value)) ++ eng.record ++ eng.derived "w-acme"))) := by decide
-- With the record of the account added not passed, no grant applies. No exclusion tests
-- the record `member`, so nothing else turns on it.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "create" "membership")
    (personActor adam) (.create (facts (([("@channel", "c-eng")] : List (Key × Value)) ++
      eng.record ++
      eng.derived "w-acme"))) := by decide

/-! ### Rule 9: A guest becomes a member only if in one workspace (Derived value)

The owners and admins of a workspace change a guest to a member, or a
member to a guest, only if the person is in one workspace. Org Owners and
Org Admins make a guest a member whatever the workspaces, and make no one a
guest by a change of role.

That the person is in no workspace other than this one relates each of
their workspaces to this one, and no policy relates two facts
(`Policy.no_policy_relates_two_keys`). The builder compares no two values
either, so it cannot leave this workspace out of a list. The application
counts the person's accounts and passes `%one_workspace`.
-/

/-- An account of `w-acme` whose person is in `w-two` as well. -/
def inTwo (role : Value) : Query := account role (personIn := ["w-acme", "w-two"])

example : (policyOf (.person [adam])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "member")])
    (personActor adam) (account "multiGuest") := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "member")])
    (personActor adam) (inTwo "multiGuest") := by decide
example : (policyOf (.person [adam])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "singleGuest")])
    (personActor adam) (account "member") := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "singleGuest")])
    (personActor adam) (inTwo "member") := by decide
-- Oscar, an Org Owner, makes a guest a member whatever workspaces the person is in. He
-- makes no one a guest by a change of role, in one workspace or in several.
example : (policyOf (.person [oscar])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "member")])
    (personActor oscar) (inTwo "multiGuest") := by decide
example : (policyOf (.person [oscar])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "member")])
    (personActor oscar) (account "singleGuest") := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "multiGuest")])
    (personActor oscar) (account "member") := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "multiGuest")])
    (personActor oscar) (inTwo "member") := by decide
-- With the value left out, an admin changes no one between member and guest.
example : ¬ (policyOf (.person [adam])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "member")]) (personActor adam)
    (facts [("@id", "someone"), ("@role", "multiGuest"), ("@org_role", "none"),
      ("@workspace", "w-acme"), ("@owner_org", "acme")]) := by decide
-- The change between the two guest roles asks for no such thing.
example : (policyOf (.person [adam])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "singleGuest")])
    (personActor adam) (inTwo "multiGuest") := by decide

/-! ### Rule 10: Members invite new members unless invitations need admin approval (Covered)

Whether invitations need approval is a field of the workspace's record
(`@workspace.invite_approval`).
-/

/-- An invitation to join as a member, under the settings given. -/
def memberInvitation (changes : List (Key × Value) := []) : Query :=
  invitation "inv-9" "member" changes

/-- An invitation to join as a guest. -/
def guestInvitation : Query := invitation "inv-8" "multiGuest"

/-- The settings of a workspace whose invitations need admin approval. -/
def approvalOn : List (Key × Value) := [("@workspace.invite_approval", true)]

example : (policyOf (.person [ben])).AllowsOperation (ask "create" "invitation")
    (personActor ben) (.create (memberInvitation)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "invitation")
    (personActor ben) (.create (memberInvitation approvalOn)) := by decide
example : (policyOf (.person [adam])).AllowsOperation (ask "create" "invitation")
    (personActor adam) (.create (memberInvitation approvalOn)) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ask "create" "invitation")
    (personActor gina) (.create (memberInvitation)) := by decide

/-! ### Rule 11: Only owners and admins invite guests (Covered) -/

example : (policyOf (.person [adam])).AllowsOperation (ask "create" "invitation")
    (personActor adam) (.create guestInvitation) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "invitation")
    (personActor ben) (.create guestInvitation) := by decide

/-! ### Rule 12: An invitation is accepted only within 30 days of being sent (Derived value)

The application derives `%invitation_live` from when the invitation was sent
or last resent, and the clock (`no_policy_sees_deadline`).
-/

example : (policyOf (.person [nina])).AllowsEntity (ask "accept" "invitation")
    (personActor nina) (ninaInvitation true) := by decide
example : ¬ (policyOf (.person [nina])).AllowsEntity (ask "accept" "invitation")
    (personActor nina) (ninaInvitation false) := by decide
-- With the value left out, the grant gives nothing.
example : ¬ (policyOf (.person [nina])).AllowsEntity (ask "accept" "invitation")
    (personActor nina) (facts [("@id", "inv-7")]) := by decide

/-! ### Rule 13: Members see and join public channels of their workspace (Derived value)

The channel lies in the workspace the message names: `%in_workspace`, derived
from the workspaces the channel lies in, a list.
-/

/-- `c-design`, with `%in_workspace` left out. -/
def designUnplaced : Query :=
  queryOf (design.fields ++
    ([("%multi_workspace", false), ("%large_channel", false)] : List (Key × Value)) ++ standing)

example : (policyOf (.person [ben])).AllowsEntity (ask "join" "channel") (personActor ben)
    (channel design) := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ask "join" "channel")
    (personActor gina) (channel design) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "join" "channel") (personActor ben)
    (channel theirs) := by decide
example : (policyOf (.person [ben])).AllowsEntity (ask "load" "message") (personActor ben)
    (message design "mia") := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ask "load" "message")
    (personActor gina) (message design "mia") := by decide
-- With the value left out, the grant gives nothing.
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "join" "channel") (personActor ben)
    designUnplaced := by decide
-- Ben, naming a workspace he holds no account in, joins nothing there.
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "join" "channel" [] "w-two")
    (personActor ben) (channel everywhere (workspace := "w-two")) := by decide

/-! ### Rule 14: A setting says who makes a channel for several workspaces (Derived value)

A channel of an Enterprise organisation may lie in several of its
workspaces, a list. The organisation's setting says which role types
create such a channel: by default Org Owners and Org Admins, a box of the
organisation's record (`@org.create_multi_workspace_org_admin`). The
members of each of its workspaces see and join it. Anyone else creates a
channel in the workspace the message names and in no other.

A member's grant names their own workspace. It cannot say that the channel
lists no workspace other than that one: a pattern asks only for the facts
it names, an exclusion would have to name each other workspace, and the
builder compares no two values to tell which those are
(`Policy.no_policy_relates_two_keys`). The application derives whether the
channel lies in the workspace the message names (`%in_workspace`), and
whether it lies in more than one (`%multi_workspace`, a count).
-/

/-- A new public channel in `w-acme` and `w-two`. -/
def newShared : Channel := { newPublic with workspaces := ["w-acme", "w-two"] }

example : (policyOf (.person [ben])).AllowsEntity (ask "join" "channel") (personActor ben)
    (channel everywhere) := by decide
example : (policyOf (.person [wes])).AllowsEntity (ask "join" "channel" [] "w-two")
    (personActor wes) (channel everywhere (workspace := "w-two")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "join" "channel") (personActor ben)
    (channel cx) := by decide
example : (policyOf (.person [oscar])).AllowsOperation (ask "create" "channel")
    (personActor oscar) (.create (channel everywhere)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "channel")
    (personActor ben) (.create (channel everywhere)) := by decide
example : (policyOf (.person [ben])).AllowsOperation (ask "create" "channel")
    (personActor ben) (.create (channel newPublic)) := by decide
-- Ben names two workspaces: the application counts them, and he is refused.
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "channel")
    (personActor ben) (.create (channel newShared)) := by decide
-- The policy rests on that count. Were the same channel passed with
-- `%multi_workspace: false`, Ben's grant on his own workspace would allow it.
example : (policyOf (.person [ben])).AllowsOperation (ask "create" "channel")
    (personActor ben) (.create (channel newShared [("%multi_workspace", false)])) := by decide
-- Wes, of `w-two`, creates no channel of `w-acme` alone.
example : ¬ (policyOf (.person [wes])).AllowsOperation (ask "create" "channel" [] "w-two")
    (personActor wes) (.create (channel newPublic (workspace := "w-two"))) := by decide
-- An organisation role makes channels for several workspaces, and no direct message.
example : ¬ (policyOf (.person [oscar])).AllowsOperation (ask "create" "channel")
    (personActor oscar)
    (.create (channel
      { id := "d-all", visibility := "dm", workspaces := ["w-acme", "w-two"] })) := by
  decide
-- The setting is a choice of role types. With the box of the organisation's roles
-- unticked, Oscar is refused; with the members' box ticked, Ben creates the channel.
example : ¬ (policyOf (.person [oscar])).AllowsOperation (ask "create" "channel")
    (personActor oscar)
    (.create (channel everywhere [("@org.create_multi_workspace_org_admin", false)])) := by
  decide
example : (policyOf (.person [ben])).AllowsOperation (ask "create" "channel")
    (personActor ben)
    (.create (channel everywhere [("@org.create_multi_workspace_member", true)])) := by decide
-- The workspace named is among those the channel lists. Wes, of `w-two`, creates no
-- channel of `w-acme` and `w-other`, and a guest none under any box.
example : ¬ (policyOf (.person [wes])).AllowsOperation (ask "create" "channel" [] "w-two")
    (personActor wes)
    (.create (channel { newPublic with workspaces := ["w-acme", "w-other"] }
      [("@org.create_multi_workspace_member", true)] "w-two")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ask "create" "channel")
    (personActor gina)
    (.create (channel { newPrivate with workspaces := ["w-acme", "w-two"] }
      [("@org.create_multi_workspace_multi_guest", true),
        ("@workspace.create_private_multi_guest", true)])) := by decide

/-! ### Rule 15: Private channels and direct messages are reached by their members (Covered)

A private channel, a direct message and a group direct message are reached
only by their members.
-/

example : (policyOf (.person [mia])).AllowsEntity (ask "load" "message") (personActor mia)
    (message plans "olga") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "load" "message") (personActor ben)
    (message plans "olga") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "load" "message") (personActor olga)
    (message dmMiaBen "mia") := by decide
example : (policyOf (.person [gina])).AllowsEntity (ask "load" "message")
    (personActor gina) (message plans "olga") := by decide
-- A list of messages shows those of the channels the actor is in. Each message is checked
-- as the load of that message, with `ask "load" "message"`, the message that asks to load
-- one, and not with the message that asked for the list (`Policy.visible`).
example : ((policyOf (.person [ben])).visible (ask "load" "message") (personActor ben)
      [message plans "olga", message dmMiaBen "mia", message groupDm "adam"]).map
        (· "@channel") = ([some "d-mb", some "g-mbg"] : List (Option Value)) := by decide

/-! ### Rule 16: Who creates a channel is a setting of role types (Covered)

By default owners, admins and members create both kinds. The guest table
marks private channels for Multi-Channel Guests "only if a Workspace Owner
chooses", so that box is not ticked by default. Each box is a field of the
workspace's record, such as `@workspace.create_public_member`.
-/

example : (policyOf (.person [ben])).AllowsOperation (ask "create" "channel") (personActor ben)
    (.create (channel newPublic)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "channel")
    (personActor ben)
    (.create (channel newPublic [("@workspace.create_public_member", false)])) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ask "create" "channel")
    (personActor gina) (.create (channel newPrivate)) := by decide
example : (policyOf (.person [gina])).AllowsOperation (ask "create" "channel")
    (personActor gina)
    (.create (channel newPrivate [("@workspace.create_private_multi_guest", true)])) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ask "create" "channel")
    (personActor gina)
    (.create (channel newPublic [("@workspace.create_private_multi_guest", true)])) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "channel")
    (personActor ben)
    (.create (channel newPrivate [("@workspace.create_private_member", false)])) := by decide

/-! ### Rule 17: A member adds people to a channel unless it restricts invitations (Covered)

Then only owners, admins and the channel's managers may. Only people of the
organisation that owns the channel add people this way.
-/

/-- `mia` in the restricted channel, as its manager. -/
def miaOnBoard : Account := { mia with channels := ["c-board"], managed := ["c-board"] }

/-- `ben` in the restricted channel. -/
def benOnBoard : Account := { ben with channels := ["c-board"] }

example : (policyOf (.person [ben])).AllowsOperation (ask "create" "membership")
    (personActor ben) (.create (membership eng "member")) := by decide
example : ¬ (policyOf (.person [benOnBoard])).AllowsOperation (ask "create" "membership")
    (personActor ben) (.create (membership board "member")) := by decide
example : (policyOf (.person [miaOnBoard])).AllowsOperation (ask "create" "membership")
    (personActor mia) (.create (membership board "member")) := by decide
example : ¬ (policyOf (.person [xena])).AllowsOperation (ask "create" "membership" [] "w-globex")
    (personActor xena) (.create (membership deal "member" (workspace := "w-globex"))) := by
  decide

/-! ### Rule 18: Owners, admins and Channel Managers restrict who adds people (Covered)

They do so for the channels they are in, and managers for the channels
assigned to them.
-/

example : (policyOf (.person [mia])).AllowsEntity (ask "restrictInvites" "channel")
    (personActor mia) (channel eng) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ask "restrictInvites" "channel")
    (personActor adam) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "restrictInvites" "channel")
    (personActor ben) (channel eng) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "restrictInvites" "channel")
    (personActor mia) (channel plans) := by decide

/-! ### Rule 19: Who removes people depends on the channel's type, settings and managers (Covered)

Two settings, for public and for private channels, tick role types, each
for the channels a person is in; by default owners and admins remove people
from public channels, and members of a private channel from it. A Channel
Manager removes people from the channels assigned to them.
-/

example : (policyOf (.person [adam])).AllowsOperation (ask "remove" "membership")
    (personActor adam) (.remove (membership eng "member")) := by decide
-- Adam is not in `c-design`: the setting is for "public channels they're a member of".
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "remove" "membership")
    (personActor adam) (.remove (membership design "member")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "remove" "membership")
    (personActor ben) (.remove (membership eng "member")) := by decide
example : (policyOf (.person [ben])).AllowsOperation (ask "remove" "membership")
    (personActor ben)
    (.remove (membership eng "member"
      (changes := [("@workspace.remove_from_public_member", true)]))) := by
  decide
example : (policyOf (.person [mia])).AllowsOperation (ask "remove" "membership")
    (personActor mia) (.remove (membership eng "member")) := by decide
example : (policyOf (.person [mia])).AllowsOperation (ask "remove" "membership")
    (personActor mia) (.remove (membership plans "member")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ask "remove" "membership")
    (personActor gina) (.remove (membership plans "member")) := by decide

/-! ### Rule 20: Members archive and unarchive channels they are in, by a setting (Covered)

Two settings tick role types, one for archiving and one for unarchiving;
by default owners, admins and members.
-/

/-- `ben`, who was in the archived channel. -/
def benInOld : Account := { ben with channels := ["c-old"] }

example : (policyOf (.person [ben])).AllowsEntity (ask "archive" "channel") (personActor ben)
    (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "archive" "channel") (personActor ben)
    (channel eng [("@workspace.archive_member", false)]) := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ask "archive" "channel")
    (personActor gina) (channel eng) := by decide
example : (policyOf (.person [benInOld])).AllowsEntity (ask "unarchive" "channel")
    (personActor ben) (channel old) := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsEntity (ask "unarchive" "channel")
    (personActor ben) (channel old [("@workspace.unarchive_member", false)]) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "unarchive" "channel")
    (personActor ben) (channel old) := by decide

/-! ### Rule 21: A Channel Manager may keep members from archiving their channel (Covered)

In an Enterprise organisation. Then owners, admins and the managers still
may.
-/

example : (policyOf (.person [mia])).AllowsEntity (ask "restrictArchiving" "channel")
    (personActor mia) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "restrictArchiving" "channel")
    (personActor ben) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "archive" "channel") (personActor ben)
    (channel engLocked) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ask "archive" "channel") (personActor adam)
    (channel engLocked) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ask "archive" "channel") (personActor mia)
    (channel engLocked) := by decide

/-! ### Rule 22: Who deletes and who renames a channel are settings of role types (Derived value)

By default owners and admins, across the public channels of their
workspace, and anyone whose box is ticked in the channels they are in. A
private channel is deleted or renamed only by someone in it: an owner or
admin who is not in it does not read it either (rule 15).

"Their workspace" is a list the channel holds: the workspaces it lies in.
The message names the workspace acted under, and the application derives
whether the channel lies in it (`%in_workspace`).
-/

example : (policyOf (.person [adam])).AllowsOperation (ask "remove" "channel")
    (personActor adam) (.remove (channel eng)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "remove" "channel")
    (personActor ben) (.remove (channel eng)) := by decide
example : (policyOf (.person [ben])).AllowsOperation (ask "remove" "channel")
    (personActor ben) (.remove (channel eng [("@workspace.delete_channel_member", true)])) := by
  decide
example : (policyOf (.person [adam])).AllowsEntity (ask "rename" "channel") (personActor adam)
    (channel design) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "rename" "channel") (personActor ben)
    (channel eng) := by decide
example : (policyOf (.person [ben])).AllowsEntity (ask "rename" "channel") (personActor ben)
    (channel eng [("@workspace.rename_member", true)]) := by decide
-- Adam, an admin, is not in the private `c-plans`: he neither deletes nor renames it.
-- Olga, an owner who is in it, does both.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "remove" "channel")
    (personActor adam) (.remove (channel plans)) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "rename" "channel") (personActor adam)
    (channel plans) := by decide
example : (policyOf (.person [olga])).AllowsOperation (ask "remove" "channel")
    (personActor olga) (.remove (channel plans)) := by decide
example : (policyOf (.person [olga])).AllowsEntity (ask "rename" "channel") (personActor olga)
    (channel plans) := by decide
-- An admin of another organisation deletes or renames no channel of `acme`.
example : ¬ (policyOf (.person [gus])).AllowsOperation (ask "remove" "channel" [] "w-globex")
    (personActor gus) (.remove (channel deal (workspace := "w-globex"))) := by decide
example : ¬ (policyOf (.person [gus])).AllowsOperation (ask "remove" "channel" [] "w-globex")
    (personActor gus) (.remove (channel design (workspace := "w-globex"))) := by decide
example : ¬ (policyOf (.person [gus])).AllowsEntity (ask "rename" "channel" [] "w-globex")
    (personActor gus) (channel deal (workspace := "w-globex")) := by decide
-- Adam, an admin of `w-acme` and a member of `w-two`, renames no channel that lies only
-- in `w-two`, under either account.
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsEntity (ask "rename" "channel")
    (personActor adam) (channel cx) := by decide
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsEntity
    (ask "rename" "channel" [] "w-two") (personActor adam) (channel cx (workspace := "w-two")) := by
  decide
-- Where `c-x` lay in `w-acme` too, his admin role would reach it.
example : (policyOf (.person [adam, adamInTwo])).AllowsEntity (ask "rename" "channel")
    (personActor adam) (channel { cx with workspaces := ["w-acme", "w-two"] }) := by decide
-- With the value left out, an admin's grant across the workspace gives nothing.
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "rename" "channel") (personActor adam)
    (facts design.fields) := by decide

/-! ### Rule 23: A Channel Manager archives and renames the channels assigned to them (Covered)

Whatever the settings tick.
-/

example : (policyOf (.person [mia])).AllowsEntity (ask "archive" "channel") (personActor mia)
    (channel eng [("@workspace.archive_member", false)]) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ask "rename" "channel") (personActor mia)
    (channel eng) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "rename" "channel") (personActor mia)
    (channel plans) := by decide

/-! ### Rule 24: Managers make a channel private if their role may create one (Covered)

Who else converts a public channel to private is a setting of role types, by
default owners and admins. The manager's grant is put with the role's by
`Permission.both`.
-/

example : (policyOf (.person [mia])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor mia) (channel eng) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor mia) (channel eng [("@workspace.create_private_member", false)]) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor adam) (channel design) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor ben) (channel eng) := by decide

/-! ### Rule 25: Who converts a private channel to public is a setting of role types (Derived value)

By default Workspace Owners, in the channels they are in, and Org Owners
and Org Admins, across their organisation. The box read is that of the
workspace the message names. For the organisation's roles the grant asks
that the channel lies in that workspace (`%in_workspace`), and the account
acted under is of that workspace, so the sender does not choose whose
setting applies.
-/

/-- `oscar`, an Org Owner, with an account in `w-two` as well. -/
def oscarOfTwo : Account := { oscar with workspace := "w-two" }

/-- A private channel that lies in `w-two` only. -/
def privateOfTwo : Channel := { plans with id := "c-p2", workspaces := ["w-two"] }

/-- `adam` in the private channel. -/
def adamInPlans : Account := { adam with channels := ["c-plans"] }

example : (policyOf (.person [olga])).AllowsEntity (ask "convertToPublic" "channel")
    (personActor olga) (channel plans) := by decide
example : ¬ (policyOf (.person [adamInPlans])).AllowsEntity (ask "convertToPublic" "channel")
    (personActor adam) (channel plans) := by decide
example : (policyOf (.person [oscar])).AllowsEntity (ask "convertToPublic" "channel")
    (personActor oscar) (channel plans) := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity (ask "convertToPublic" "channel")
    (personActor oscar) (channel plans [("@workspace.convert_to_public_org_admin", false)]) := by
  decide
-- Under `w-two`, whose box of the organisation's roles is not ticked: refused.
example : ¬ (policyOf (.person [oscar, oscarOfTwo])).AllowsEntity
    (ask "convertToPublic" "channel" [] "w-two") (personActor oscar)
    (channel privateOfTwo [("@workspace.convert_to_public_org_admin", false)] "w-two") := by
  decide
-- Naming `w-acme`, whose box is ticked, for the channel of `w-two`: refused, with an
-- account in `w-two` or without one.
example : ¬ (policyOf (.person [oscar, oscarOfTwo])).AllowsEntity
    (ask "convertToPublic" "channel") (personActor oscar) (channel privateOfTwo) := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ask "convertToPublic" "channel") (personActor oscar) (channel privateOfTwo) := by decide
-- Under `w-two` with its box ticked, and an account there: allowed.
example : (policyOf (.person [oscar, oscarOfTwo])).AllowsEntity
    (ask "convertToPublic" "channel" [] "w-two") (personActor oscar)
    (channel privateOfTwo [("@workspace.convert_to_public_org_admin", true)] "w-two") := by
  decide

/-! ### Rule 26: The general channel is kept whole, whoever asks (Covered)

It is not archived, deleted, made private or left, no one is removed from it,
and no external people are invited to it. An exclusion around the whole
policy. `general_never_archived` proves the first for every holder.
-/

example : (policyOf (.person [paula])).AllowsOperation (ask "remove" "channel")
    (personActor paula) (.remove (channel eng)) := by decide
example : ¬ (policyOf (.person [paula])).AllowsOperation (ask "remove" "channel")
    (personActor paula) (.remove (channel general)) := by decide
example : (policyOf (.person [ben])).AllowsEntity (ask "leave" "channel") (personActor ben)
    (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "leave" "channel") (personActor ben)
    (channel general) := by decide
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "remove" "membership")
    (personActor adam) (.remove (membership general "member")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "connectInvite" "channel")
    (personActor ben) (channel general) := by decide
-- Facts as the application must never pass them: the general channel without `@general`,
-- and a membership of it whose record `channel` is passed without `general`. Each field is
-- absent, not left out, so the exclusion does not apply. Every grant of these actions asks
-- that the field has a value, so each is refused.
example : ¬ (policyOf (.person [paula])).AllowsEntity (ask "archive" "channel")
    (personActor paula) (facts (general.fields.erase ("@general", true) ++
      general.derived "w-acme")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "leave" "channel") (personActor ben)
    (facts (general.fields.erase ("@general", true) ++ general.derived "w-acme")) := by decide
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "remove" "membership")
    (personActor adam)
    (.remove (facts (([("@channel", "c-general")] : List (Key × Value)) ++
      general.record.erase ("@channel.general", true) ++
      ([("@member.", true), ("@member.role", "member"), ("@member.guest_channel", "none")] :
        List (Key × Value)) ++ general.derived "w-acme"))) := by decide

/-! ### Rule 27: Owners, admins and managers assign managers in their channels (Covered) -/

example : (policyOf (.person [adam])).AllowsEntity (ask "assignManager" "channel")
    (personActor adam) (channel eng) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "assignManager" "channel")
    (personActor adam) (channel plans) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ask "assignManager" "channel")
    (personActor mia) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "assignManager" "channel")
    (personActor ben) (channel eng) := by decide
-- A Channel Manager of `c-board` who is not in it assigns no manager there, and still
-- renames it.
example : ¬ (policyOf (.person [{ ben with managed := ["c-board"] }])).AllowsEntity
    (ask "assignManager" "channel") (personActor ben) (channel board) := by decide
example : (policyOf (.person [{ ben with managed := ["c-board"] }])).AllowsEntity
    (ask "rename" "channel") (personActor ben) (channel board) := by decide
-- An Org Owner or Org Admin assigns managers in a channel they are in, and in no other.
example : (policyOf (.person [{ oscar with channels := ["c-eng"] }])).AllowsEntity
    (ask "assignManager" "channel") (personActor oscar) (channel eng) := by decide
example : (policyOf (.person [{ oona with channels := ["c-eng"] }])).AllowsEntity
    (ask "assignManager" "channel") (personActor oona) (channel eng) := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ask "assignManager" "channel") (personActor oscar) (channel eng) := by decide

/-! ### Rule 28: A member of a channel posts in it, under the channel's posting permission (Covered)

The permission is `everyone`, `admins` (owners and admins), or `listed`
(the people named, each a posting grant of the person, which holds only in a
channel they are in). A message is posted in the person's own name.
-/

/-- `ben` in the channels where posting is limited. -/
def benInNotices : Account := { ben with channels := ["c-notices", "c-news"] }

/-- `adam` in the channels where posting is limited. -/
def adamInNotices : Account := { adam with channels := ["c-notices", "c-news"] }

/-- `mia` in the channel where she is listed. -/
def miaInNews : Account := { mia with channels := ["c-news"] }

/-- `mia`, listed in a private channel she is not in. -/
def miaListedSecret : Account := { mia with posting := ["c-snews"] }

example : (policyOf (.person [ben])).AllowsOperation (ask "create" "message") (personActor ben)
    (.create (message eng "ben")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "message")
    (personActor ben) (.create (message eng "mia")) := by decide
example : ¬ (policyOf (.person [benInNotices])).AllowsOperation (ask "create" "message")
    (personActor ben) (.create (message notices "ben")) := by decide
example : (policyOf (.person [adamInNotices])).AllowsOperation (ask "create" "message")
    (personActor adam) (.create (message notices "adam")) := by decide
example : (policyOf (.person [miaInNews])).AllowsOperation (ask "create" "message")
    (personActor mia) (.create (message news "mia")) := by decide
example : ¬ (policyOf (.person [benInNotices])).AllowsOperation (ask "create" "message")
    (personActor ben) (.create (message news "ben")) := by decide
-- Listed, but not in the channel.
example : ¬ (policyOf (.person [mia])).AllowsOperation (ask "create" "message")
    (personActor mia) (.create (message news "mia")) := by decide
example : ¬ (policyOf (.person [miaListedSecret])).AllowsOperation (ask "create" "message")
    (personActor mia) (.create (message secretNews "mia")) := by decide

/-! ### Rule 29: Who sets a channel's posting permission (Covered)

A setting of role types, by default owners, admins and members, in a
channel they are in, and the channel's managers. In a Slack Connect channel
only people of the organisation that owns it.
-/

example : (policyOf (.person [ben])).AllowsEntity (ask "setPosting" "channel")
    (personActor ben) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "setPosting" "channel")
    (personActor ben) (channel eng [("@workspace.set_posting_member", false)]) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ask "setPosting" "channel")
    (personActor mia) (channel eng [("@workspace.set_posting_member", false)]) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ask "setPosting" "channel")
    (personActor mia) (channel deal) := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ask "setPosting" "channel" [] "w-globex")
    (personActor xena) (channel deal (workspace := "w-globex")) := by decide

/-! ### Rule 30: An archived channel is closed to new activity (Covered)

No one posts in it, edits or deletes its messages, mentions, adds, removes,
joins or leaves, renames, converts, sets its posting permission, restricts,
invites, or adds or removes an app, whoever asks. An exclusion around the
whole policy. It is still read, unarchived by those who may (rule 20), and
deleted by those who may (rule 22). `archived_never_posted` proves the
first for every holder.
-/

/-- `paula` in the archived channel. -/
def paulaInOld : Account := { paula with channels := ["c-old", "c-eng"] }

/-- `adam` in the archived channel. -/
def adamInOld : Account := { adam with channels := ["c-old"] }

example : (policyOf (.person [paulaInOld])).AllowsOperation (ask "create" "message")
    (personActor paula) (.create (message eng "paula")) := by decide
example : ¬ (policyOf (.person [paulaInOld])).AllowsOperation (ask "create" "message")
    (personActor paula) (.create (message old "paula")) := by decide
example : (policyOf (.person [paulaInOld])).AllowsEntity (ask "load" "message")
    (personActor paula) (message old "ben") := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsOperation (ask "create" "membership")
    (personActor ben) (.create (membership old "member")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "join" "channel") (personActor ben)
    (channel old) := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsEntity (ask "setPosting" "channel")
    (personActor ben) (channel old) := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsEntity (ask "connectInvite" "channel")
    (personActor ben) (channel old) := by decide
example : ¬ (policyOf (.person [adamInOld])).AllowsEntity (ask "rename" "channel")
    (personActor adam) (channel old) := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsEntity (ask "addApp" "channel" [("app", "a1")])
    (personActor ben) (channel old [("@app.where", "all")]) := by decide
example : (policyOf (.person [adamInOld])).AllowsOperation (ask "remove" "channel")
    (personActor adam) (.remove (channel old)) := by decide
-- Facts as the application must never pass them: the archived channel without
-- `@archived`, and a post in it whose record `channel` is passed without `archived`. Each
-- field is absent, not left out, so the exclusion does not apply. Every grant of these
-- actions asks that the field has a value, so each is refused.
example : ¬ (policyOf (.person [benInOld])).AllowsEntity (ask "setPosting" "channel")
    (personActor ben) (facts (old.fields.erase ("@archived", true) ++ old.derived "w-acme")) := by
  decide
example : ¬ (policyOf (.person [paulaInOld])).AllowsOperation (ask "create" "message")
    (personActor paula)
    (.create (facts (([("@author", "paula"), ("@author_kind", "person"), ("@channel", "c-old")] :
      List (Key × Value)) ++ old.record.erase ("@channel.archived", true) ++
      old.derived "w-acme"))) := by decide
example : leftOut (gather (ask "create" "message") (personActor paula)
    (facts (([("@author", "paula"), ("@author_kind", "person"), ("@channel", "c-old")] :
      List (Key × Value)) ++ old.record.erase ("@channel.archived", true) ++
      old.derived "w-acme"))) "@channel.archived" = false := by decide
-- No plain update of a channel is granted: archiving, renaming, converting and the
-- posting permission are each made by their own message.
example : ¬ (policyOf (.person [paula])).AllowsOperation (ask "update" "channel")
    (personActor paula) (.update (channel eng) (channel eng [("@archived", true)])) := by decide

/-! ### Rule 31: `@channel` and `@here` follow a setting of role types (Derived value)

By default owners, admins and members, and not guests. A bot or a token with
`chat:write` uses them where it may post. The role is the one the person
holds in the channel's workspace, or in their own for a Slack Connect
channel they are in. "The channel's workspace" is a list the channel holds,
met by `%in_workspace`. A message with a mention is two checks, the post and
the mention: the mention check alone does not ask that the person is in the
channel.
-/

/-- The message of `@channel` or `@here`, under the workspace named. -/
def mentioning (workspace : Value := "w-acme") : Query :=
  ask "mention" "message" [("mention", "channel")] workspace

example : (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message eng "ben") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message eng "ben" (changes := [("@workspace.mention_channel_member", false)])) := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity mentioning (personActor gina)
    (message eng "gina") := by decide
example : (policyOf (.person [gina])).AllowsEntity mentioning (personActor gina)
    (message eng "gina" (changes := [("@workspace.mention_channel_multi_guest", true)])) := by
  decide
example : (policyOf (.bot herald)).AllowsEntity mentioning noActor (message design "herald") := by
  decide
example : (policyOf (.bot helper)).AllowsEntity mentioning noActor (message eng "helper") := by
  decide
example : ¬ (policyOf (.bot helper)).AllowsEntity mentioning noActor
    (message design "helper") := by decide
example : (policyOf (.userToken ben [.chatWrite])).AllowsEntity mentioning (personActor ben)
    (message eng "ben") := by decide
example : ¬ (policyOf (.userToken ben [.channelsHistory])).AllowsEntity mentioning
    (personActor ben) (message eng "ben") := by decide
-- The two checks: the mention alone passes in a channel ben is not in; the post does not.
example : (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message plans "ben") := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "message")
    (personActor ben) (.create (message plans "ben")) := by decide
-- Ben's role holds in no channel that lies outside his workspace and that he is not in.
example : ¬ (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message cx "ben") := by decide
-- With `%in_workspace` left out, his role holds only in the channels he is in.
example : ¬ (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (facts (([("@author", "ben"), ("@author_kind", "person"), ("@channel", "c-design")] :
      List (Key × Value)) ++
      design.record ++ ([("%large_channel", false)] : List (Key × Value)))) := by decide

/-! ### Rule 32: A channel's posting permission may turn its mentions off (Covered)

`@channel` and `@here` in any channel, `@everyone` in the general channel.
-/

example : ¬ (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message engQuiet "ben") := by decide
example : ¬ (policyOf (.bot helper)).AllowsEntity mentioning noActor
    (message engQuiet "helper") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ask "mention" "message" [("mention", "everyone")]) (personActor ben)
    (message generalQuiet "ben") := by decide
example : (policyOf (.person [ben])).AllowsEntity
    (ask "mention" "message" [("mention", "everyone")]) (personActor ben)
    (message general "ben") := by decide

/-! ### Rule 33: In channels of 10,000 or more only admins use `@channel` (Derived value)

In an Enterprise organisation, in a channel of 10,000 members or more, only
owners and admins use `@channel` and `@here`, each where their role holds
(rule 31). The application counts the channel's members and passes
`%large_channel`: a count against a threshold, and no policy puts two
numbers in order (`Policy.no_policy_orders_two_numbers`).
-/

example : (policyOf (.person [adam])).AllowsEntity mentioning (personActor adam)
    (message engLarge "adam") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message engLarge "ben") := by decide
-- Where the workspace is not part of an Enterprise organisation, a member uses it in a
-- large channel too.
example : (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message engLarge "ben" (changes := [("@workspace.enterprise", false)])) := by decide
-- A role holds in its own workspace. Adam is an admin in `w-acme` and a member in `w-two`:
-- in a large channel of `w-two` he may post, and may not use `@channel`, under either
-- account.
example : (policyOf (.person [adam, adamInTwo])).AllowsOperation (ask "create" "message" [] "w-two")
    (personActor adam) (.create (message cxLarge "adam" (workspace := "w-two"))) := by decide
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsEntity (mentioning "w-two")
    (personActor adam) (message cxLarge "adam" (workspace := "w-two")) := by decide
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsEntity mentioning
    (personActor adam) (message cxLarge "adam") := by decide
example : (policyOf (.person [adam, adamInTwo])).AllowsEntity mentioning
    (personActor adam) (message engLarge "adam") := by decide
-- With the count left out, a member's grant in an Enterprise organisation gives nothing.
example : ¬ (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (facts (([("@author", "ben"), ("@author_kind", "person"), ("@channel", "c-eng")] :
      List (Key × Value)) ++
      eng.record ++ ([("%in_workspace", true)] : List (Key × Value)))) := by decide

/-! ### Rule 34: `@everyone` is only for the general channel, by a setting (Covered)

The setting ticks role types; by default owners, admins and members. The
grant holds where the person's role holds (`messageReach`): in a channel
they are in, or one that lies in the workspace named. In the general
channel, which they are in, the first decides.
-/

/-- The message of `@everyone`. -/
def everyoneMention : Query := ask "mention" "message" [("mention", "everyone")]

example : (policyOf (.person [ben])).AllowsEntity everyoneMention (personActor ben)
    (message general "ben") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity everyoneMention (personActor ben)
    (message eng "ben") := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity everyoneMention (personActor gina)
    (message general "gina") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity everyoneMention (personActor ben)
    (message general "ben" (changes := [("@workspace.mention_everyone_member", false)])) := by
  decide

/-! ### Rule 35: A person edits their own message within the window a setting sets (Derived value)

The setting is any time, never, or up to a time. The application works out
`%edit_window_open` from the setting, the time the message was sent, and the
clock (`no_policy_sees_deadline`). Which fields an edit changes is not
checked: the update is two checks (`Policy.AllowsOperation.update_mix`).
-/

/-- A message of `ben`'s in a channel, with whether its edit window is open. -/
def benEdit (c : Channel) (author : Value := "ben") (open_ : Bool := true)
    (workspace : Value := "w-acme") : Query :=
  message c author (changes := [("%edit_window_open", .boolean open_)]) (workspace := workspace)

example : (policyOf (.person [ben])).AllowsOperation (ask "update" "message") (personActor ben)
    (.update (benEdit eng) (benEdit eng)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "update" "message")
    (personActor ben) (.update (benEdit eng (open_ := false)) (benEdit eng (open_ := false))) := by
  decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "update" "message")
    (personActor ben) (.update (benEdit eng "mia") (benEdit eng "mia")) := by decide
-- With the value left out, the grant gives nothing.
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "update" "message")
    (personActor ben) (.update (message eng "ben") (message eng "ben")) := by decide
-- The grant asks for `@author_kind: person` on both sides: an edit that marks the message
-- a bot's, which rule 38 lets any member delete, is refused.
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "update" "message")
    (personActor ben)
    (.update (benEdit eng) (message eng "ben" "bot" [("%edit_window_open", true)])) := by
  decide
-- The failing: an edit that moves ben's message into a private channel he is not in passes.
example : (policyOf (.person [ben])).AllowsOperation (ask "update" "message") (personActor ben)
    (.update (benEdit eng) (benEdit plans)) := by decide
-- Ben holds no account in `w-two`, and edits no message there, even one that names him.
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "update" "message" [] "w-two")
    (personActor ben) (.update (benEdit cx (workspace := "w-two"))
      (benEdit cx (workspace := "w-two"))) := by decide

/-! ### Rule 36: A person deletes their own message by a setting (Derived value)

The role is the one the person holds in the channel's workspace, met by
`%in_workspace`, or in their own for a Slack Connect channel they are in.
-/

example : (policyOf (.person [gina])).AllowsOperation (ask "remove" "message")
    (personActor gina) (.remove (message eng "gina")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ask "remove" "message")
    (personActor gina)
    (.remove (message eng "gina" (changes := [("@workspace.delete_own_multi_guest", false)]))) := by
  decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ask "remove" "message")
    (personActor gina) (.remove (message eng "ben")) := by decide
-- A role holds in its own workspace. With the members' box unticked, Adam, an admin in
-- `w-acme` and a member in `w-two`, deletes his own message in `c-eng` and not in `c-x`.
example : (policyOf (.person [adam, adamInTwo])).AllowsOperation (ask "remove" "message")
    (personActor adam)
    (.remove (message eng "adam" (changes := [("@workspace.delete_own_member", false)]))) := by
  decide
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsOperation
    (ask "remove" "message" [] "w-two") (personActor adam)
    (.remove (message cx "adam" (changes := [("@workspace.delete_own_member", false)])
      (workspace := "w-two"))) := by decide
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsOperation (ask "remove" "message")
    (personActor adam)
    (.remove (message cx "adam" (changes := [("@workspace.delete_own_member", false)]))) := by
  decide
-- Xena, of another organisation, deletes her own message in the shared channel she is in.
example : (policyOf (.person [xena])).AllowsOperation (ask "remove" "message" [] "w-globex")
    (personActor xena) (.remove (message deal "xena" (workspace := "w-globex"))) := by decide

/-! ### Rule 37: Owners and admins delete others' messages, but not in a DM (Covered)

They do so in public and private channels and group direct messages they
are in, of their own organisation, and only in a workspace where they hold
that role: a person holds one account record for each workspace.
-/

/-- `adam` in a direct message. -/
def adamInDm : Account := { adam with channels := ["c-eng", "g-mbg", "d-mb"] }

/-- `adam`, admin of `w-acme`, as if one record held his channel in `w-two`. -/
def adamOneRecord : Account := { adam with channels := ["c-eng", "c-x"] }

example : (policyOf (.person [adam])).AllowsOperation (ask "remove" "message")
    (personActor adam) (.remove (message groupDm "ben")) := by decide
example : ¬ (policyOf (.person [adamInDm])).AllowsOperation (ask "remove" "message")
    (personActor adam) (.remove (message dmMiaBen "ben")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "remove" "message")
    (personActor ben) (.remove (message groupDm "mia")) := by decide
example : ¬ (policyOf (.person [gus])).AllowsOperation (ask "remove" "message" [] "w-globex")
    (personActor gus) (.remove (message deal "mia" (workspace := "w-globex"))) := by decide
-- One record for both workspaces would carry the admin role into `w-two`.
example : (policyOf (.person [adamOneRecord])).AllowsOperation (ask "remove" "message")
    (personActor adam) (.remove (message cx "ben")) := by decide
-- One record for each workspace does not, under either.
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsOperation (ask "remove" "message")
    (personActor adam) (.remove (message cx "ben")) := by decide
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsOperation
    (ask "remove" "message" [] "w-two") (personActor adam)
    (.remove (message cx "ben" (workspace := "w-two"))) := by decide
example : (policyOf (.person [adam, adamInTwo])).AllowsOperation (ask "remove" "message")
    (personActor adam) (.remove (message groupDm "ben")) := by decide

/-! ### Rule 38: Members delete bot messages in the channels they are in; guests do not (Covered) -/

example : (policyOf (.person [ben])).AllowsOperation (ask "remove" "message")
    (personActor ben) (.remove (message eng "helper" "bot")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "remove" "message")
    (personActor ben) (.remove (message eng "mia")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ask "remove" "message")
    (personActor gina) (.remove (message eng "helper" "bot")) := by decide

/-! ### Rule 39: A guest starts a DM only with someone who shares a channel (Derived value)

The channels of the person written to are a list. The message names the
channel the two share (`shared_channel`), and the application derives
whether the person written to is in it (`%peer_in_channel`). Each
membership of the guest gives a pattern that names its channel in the
message.
-/

example : (policyOf (.person [gina])).AllowsOperation (writing "c-eng") (personActor gina)
    (.create (dmWith "dm" ben "c-eng")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (writing "c-eng") (personActor gina)
    (.create (dmWith "dm" paula "c-eng")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (writing none) (personActor gina)
    (.create (dmWith "dm" ben)) := by decide
example : ¬ (policyOf (.person [sam])).AllowsOperation (writing "c-eng") (personActor sam)
    (.create (dmWith "dm" olga "c-eng")) := by decide
example : (policyOf (.person [sam])).AllowsOperation (writing "c-eng") (personActor sam)
    (.create (dmWith "dm" ben "c-eng")) := by decide
-- Naming a channel the guest is not in gives nothing, whoever is in it.
example : ¬ (policyOf (.person [gina])).AllowsOperation (writing "c-general")
    (personActor gina) (.create (dmWith "dm" ben "c-general")) := by decide
-- With the value left out, the grant gives nothing.
example : ¬ (policyOf (.person [gina])).AllowsOperation (writing "c-eng") (personActor gina)
    (.create (dmWith "dm" ben)) := by decide

/-! ### Rule 40: A member writes to a guest only in a shared workspace (Derived value)

A member starts a direct or group direct message with anyone of their
organisation, a guest included, even with no channel in common. In an
Enterprise organisation, with a guest only if they share a workspace: the
guest's workspaces are a list, and the application derives whether the guest
has an account in the workspace the message names (`%peer_in_workspace`).
The group direct message is held to the same condition, one question for each
person.
-/

example : (policyOf (.person [ben])).AllowsOperation (writing none) (personActor ben)
    (.create (dmWith "dm" gina)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (writing none) (personActor ben)
    (.create (dmWith "dm" gail)) := by decide
example : (policyOf (.person [ben])).AllowsOperation (writing none) (personActor ben)
    (.create (dmWith "dm" gail (changes := [("@workspace.enterprise", false)]))) := by decide
example : startsGroup ben [gina, olga] = true := by decide
example : startsGroup ben [gail] = false := by decide

/-! ### Rule 41: Who starts a group DM, and with whom (Derived value)

Members start group DMs with anyone of their organisation (rule 40); a
Multi-Channel Guest only with people who each share a channel with them,
met by `%peer_in_channel` as in rule 39. A Single-Channel Guest starts none.
Starting one is asked once for each other person, and once for the group
(rule 43), and goes ahead only when every answer is yes.
-/

example : startsGroup ben [paula, gina] = true := by decide
example : startsGroup gina [ben, olga] = true := by decide
example : startsGroup gina [ben, paula] = false := by decide
example : startsGroup sam [ben] = false := by decide

/-! ### Rule 42: A DM with another organisation needs a shared channel or an invitation (Covered)

A person starts a direct message with someone of another organisation when
the two organisations are in a Slack Connect channel together, followed by
the stored connections of the person's organisation, or when one of the two
accepted the other's invitation, a record the person holds. A group direct
message with someone of another organisation needs the shared channel.
-/

/-- `ben`, who accepted a direct message invitation from `zed`. -/
def benWithZed : Account := { ben with contacts := ["zed"] }

example : (policyOf (.person [ben])).AllowsOperation (writing none) (personActor ben)
    (.create (dmWith "dm" xena)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (writing none) (personActor ben)
    (.create (dmWith "dm" zed)) := by decide
example : (policyOf (.person [benWithZed])).AllowsOperation (writing none) (personActor ben)
    (.create (dmWith "dm" zed)) := by decide
example : startsGroup ben [zed] = false := by decide
example : startsGroup benWithZed [zed] = false := by decide

/-! ### Rule 43: In a group DM across organisations, all must share one channel (Derived value)

Everyone in the conversation must be in at least one channel together. The
people of the group are a list, and each one's channels a list. The message
names the channel the group shares (`shared_channel`), and the application
derives whether every other person is in it (`%all_in_channel`), or whether
every other person is of the organisation (`%all_in_org`). The rule cannot
be said over the list itself: a pattern asks only for the facts it names,
and a further person is a further fact (`Permission.no_exception`).

One question for each other person does not decide the rule: here three
people of three organisations share a channel two by two, and then all
three share one. Every such question gets the same answer in both worlds,
and Slack's do not.
-/

/-- `mia` in two channels, one shared with `globex`, one with `initech`. -/
def miaPairs : Account := { mia with channels := ["c-ag", "c-ai"] }

/-- `xena` in the channel with `acme` and one with `initech`. -/
def xenaPairs : Account := { xena with channels := ["c-ag", "c-gi"] }

/-- `ivan` sharing a channel with each, and none with both. -/
def ivanPairs : Account := { ivan with channels := ["c-ai", "c-gi"] }

/-- `ivan`, also in the channel of `acme` and `globex`. -/
def ivanAll : Account := { ivan with channels := ["c-ag", "c-ai", "c-gi"] }

example : startsGroup miaPairs [xenaPairs, ivanPairs] = false := by decide
example : startsGroup miaPairs [xenaPairs, ivanAll] = true := by decide
example : startsGroup ivanAll [miaPairs, xenaPairs] = true := by decide
example : startsGroup ivanPairs [miaPairs, xenaPairs] = false := by decide
-- Within one organisation, no channel in common is needed.
example : startsGroup mia [ben, olga, paula] = true := by decide
-- With the values left out, the grants on the group give nothing.
example : ¬ (policyOf (.person [mia])).AllowsOperation (writing "c-general") (personActor mia)
    (.create (facts ({ id := "g-new", visibility := "groupDm" } : Channel).fields)) := by decide

/-- Every question one person can ask about another, one at a time. -/
def answers : List Account → List Bool
  | [first, second, third] =>
    [first, second, third].flatMap fun asker =>
      [first, second, third].map fun peer =>
        decide ((policyOf (.person [asker])).AllowsOperation (writing none asker.workspace)
          (personActor asker) (.create (dmWith "groupDm" peer (workspace := asker.workspace))))
  | _ => []

/-- Whether one channel holds everyone: what Slack asks. -/
def commonChannel : List Account → Bool
  | [] => true
  | first :: rest => first.channels.any fun channel =>
    rest.all fun person => person.channels.contains channel

example : answers [miaPairs, xenaPairs, ivanPairs] = answers [miaPairs, xenaPairs, ivanAll] ∧
    commonChannel [miaPairs, xenaPairs, ivanPairs] = false ∧
    commonChannel [miaPairs, xenaPairs, ivanAll] = true := by decide

/-! ### Rule 44: Only the owning organisation removes others from a channel (Covered)

Those who manage Slack Connect for it do so (rule 45).
-/

/-- The connection of an organisation to `c-deal`, under the settings given. -/
def connection (organisation : Value) (changes : List (Key × Value) := []) : Query :=
  facts [("@channel", "c-deal"), ("@owner_org", "acme"), ("@connected_org", organisation)]
    changes

example : (policyOf (.person [oona])).AllowsOperation (ask "remove" "connection")
    (personActor oona) (.remove (connection "globex")) := by decide
example : (policyOf (.person [adam])).AllowsOperation (ask "remove" "connection")
    (personActor adam) (.remove (connection "globex" standalone)) := by decide
example : ¬ (policyOf (.person [gus])).AllowsOperation (ask "remove" "connection" [] "w-globex")
    (personActor gus) (.remove (connection "initech" standalone)) := by decide

/-! ### Rule 45: Who manages Slack Connect for an organisation, by its plan (Covered)

A workspace's owners and admins, where the workspace is not part of an
Enterprise organisation; Org Owners and Org Admins in one; and in both the
people they name. They remove their own organisation from a shared channel,
and other organisations under rule 44.
-/

example : (policyOf (.person [gus])).AllowsOperation (ask "remove" "connection" [] "w-globex")
    (personActor gus) (.remove (connection "globex" standalone)) := by decide
example : ¬ (policyOf (.person [xena])).AllowsOperation (ask "remove" "connection" [] "w-globex")
    (personActor xena) (.remove (connection "globex" standalone)) := by decide
-- In an Enterprise organisation a workspace's admin does not, and an Org Admin does.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "remove" "connection")
    (personActor adam) (.remove (connection "globex")) := by decide
example : ¬ (policyOf (.person [olga])).AllowsOperation (ask "remove" "connection")
    (personActor olga) (.remove (connection "globex")) := by decide
example : (policyOf (.person [oscar])).AllowsOperation (ask "remove" "connection")
    (personActor oscar) (.remove (connection "initech")) := by decide
-- Someone named to manage Slack Connect does, in either.
example : (policyOf (.person [benApprover])).AllowsOperation (ask "remove" "connection")
    (personActor ben) (.remove (connection "globex")) := by decide
example : (policyOf (.person [benApprover])).AllowsOperation (ask "remove" "connection")
    (personActor ben) (.remove (connection "globex" standalone)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "remove" "connection")
    (personActor ben) (.remove (connection "globex" standalone)) := by decide
-- Slack names members: a guest holds no such duty, even with the record.
example : ¬ (policyOf (.person [{ gina with delegations := [.connectApprover] }])).AllowsOperation
    (ask "remove" "connection") (personActor gina)
    (.remove (connection "globex" standalone)) := by decide

/-! ### Rule 46: A member invites another organisation, if a setting ticks their role type (Covered)

Only to a channel of their own organisation that they are in.
-/

example : (policyOf (.person [mia])).AllowsEntity (ask "connectInvite" "channel")
    (personActor mia) (channel deal) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "connectInvite" "channel")
    (personActor mia) (channel deal [("@workspace.connect_invite_member", false)]) := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ask "connectInvite" "channel")
    (personActor gina) (channel eng) := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ask "connectInvite" "channel" [] "w-globex")
    (personActor xena) (channel deal (workspace := "w-globex")) := by decide

/-! ### Rule 47: A channel may keep its members from inviting external people (Covered)

Owners, admins and Channel Managers set it, and still invite.
-/

/-- `adam` in the shared channel. -/
def adamInDeal : Account := { adam with channels := ["c-deal"] }

/-- `ben`, managing the shared channel. -/
def benManagesDeal : Account := { ben with channels := ["c-deal"], managed := ["c-deal"] }

example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "connectInvite" "channel")
    (personActor mia) (channel dealLocked) := by decide
example : (policyOf (.person [adamInDeal])).AllowsEntity (ask "connectInvite" "channel")
    (personActor adam) (channel dealLocked) := by decide
example : (policyOf (.person [benManagesDeal])).AllowsEntity (ask "connectInvite" "channel")
    (personActor ben) (channel dealLocked) := by decide
example : (policyOf (.person [adamInDeal])).AllowsEntity
    (ask "restrictExternalInvites" "channel") (personActor adam) (channel deal) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "restrictExternalInvites" "channel")
    (personActor mia) (channel deal) := by decide

/-! ### Rule 48: Those who manage Slack Connect approve its invitation requests (Covered)

The people of rule 45, and only requests sent from their own organisation.
-/

/-- An invitation request sent from an organisation, under the settings given. -/
def request (id organisation : Value) (changes : List (Key × Value) := []) : Query :=
  facts [("@id", id), ("@from_org", organisation)] changes

/-- The message of approving a request. -/
def approving : Query := ask "approve" "connectInvitation"

example : (policyOf (.person [benApprover])).AllowsEntity approving (personActor ben)
    (request "r1" "acme") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity approving (personActor ben)
    (request "r1" "acme") := by decide
example : (policyOf (.person [adam])).AllowsEntity approving (personActor adam)
    (request "r1" "acme" standalone) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity approving (personActor adam)
    (request "r2" "globex" standalone) := by decide
-- In an Enterprise organisation its roles approve, and a workspace's admin does not.
example : (policyOf (.person [oona])).AllowsEntity approving (personActor oona)
    (request "r1" "acme") := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity approving (personActor adam)
    (request "r1" "acme") := by decide
example : ¬ (policyOf (.person [oona])).AllowsEntity approving (personActor oona)
    (request "r2" "globex") := by decide

/-! ### Rule 49: An external organisation invites teammates only if it may invite (Covered)

The connection gives this to the accounts of the organisation that are not
guests, each in a channel it is in: "people can only access the channels
they've been invited to join". A guest adds people only as the guest table
allows.
-/

/-- The message of inviting a teammate, under a workspace of `globex` or `initech`. -/
def invitingTeammate (workspace : Value) : Query := ask "inviteTeammate" "channel" [] workspace

example : (policyOf (.person [xena])).AllowsEntity (invitingTeammate "w-globex")
    (personActor xena) (channel deal (workspace := "w-globex")) := by decide
example : ¬ (policyOf (.person [ivan])).AllowsEntity (invitingTeammate "w-initech")
    (personActor ivan) (channel deal (workspace := "w-initech")) := by decide
-- Xena's teammate who is not in `c-deal` invites no one to it.
example : ¬ (policyOf (.person [{ xena with channels := [] }])).AllowsEntity
    (invitingTeammate "w-globex") (personActor xena)
    (channel deal (workspace := "w-globex")) := by decide
-- Gwen is a guest of `globex`, which may post and invite: she invites no teammate.
example : ¬ (policyOf (.person [gwen])).AllowsEntity (invitingTeammate "w-globex")
    (personActor gwen) (channel deal (workspace := "w-globex")) := by decide

/-! ### Rule 50: Only the organisation that added an app removes it from a shared channel (Covered)

The app's placement in a channel stores the organisation that added it
(`@added_by`), and each membership names the account's organisation.
-/

/-- An app's placement in `c-deal`, added by an organisation, under the workspace named. -/
def placement (organisation : Value) (workspace : Value := "w-acme") : Query :=
  facts (([("@id", "a2"), ("@channel", "c-deal"), ("@added_by", organisation)] :
    List (Key × Value)) ++ deal.record ++
    deal.derived workspace)

example : (policyOf (.person [xena])).AllowsOperation (ask "remove" "channelApp" [] "w-globex")
    (personActor xena) (.remove (placement "globex" "w-globex")) := by decide
example : ¬ (policyOf (.person [xena])).AllowsOperation (ask "remove" "channelApp" [] "w-globex")
    (personActor xena) (.remove (placement "acme" "w-globex")) := by decide
example : (policyOf (.person [mia])).AllowsOperation (ask "remove" "channelApp")
    (personActor mia) (.remove (placement "acme")) := by decide

/-! ### Rule 51: Who installs an app depends on approval and the app (Covered)

Members install any app while app approval is off. With it on, members
install approved apps, and owners, admins and app managers also apps not yet
reviewed. No one installs an app restricted in the workspace or by the
organisation (`org_restricted_never_installed`), and guests install none.
Whether approval is on is a field of the workspace's record
(`@workspace.app_approval`).
-/

/-- The settings of a workspace with app approval on. -/
def approvalOfApps : List (Key × Value) := [("@workspace.app_approval", true)]

/-- An app the organisation has restricted, under the settings given. -/
def orgRestricted (changes : List (Key × Value) := []) : Query :=
  app "none" "restricted" (changes := changes)

example : (policyOf (.person [ben])).AllowsEntity (ask "install" "app") (personActor ben)
    (app "none") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "install" "app") (personActor ben)
    (app "none" (changes := approvalOfApps)) := by decide
example : (policyOf (.person [ben])).AllowsEntity (ask "install" "app") (personActor ben)
    (app "approved" (changes := approvalOfApps)) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ask "install" "app") (personActor mia)
    (app "none" (changes := approvalOfApps)) := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "install" "app") (personActor olga)
    (app "restricted" (changes := approvalOfApps)) := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ask "install" "app") (personActor gina)
    (app "none") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "install" "app") (personActor olga)
    (orgRestricted approvalOfApps) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "install" "app") (personActor mia)
    (orgRestricted approvalOfApps) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "install" "app") (personActor ben)
    (orgRestricted) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "install" "app") (personActor ben)
    (app "restricted") := by decide
-- Facts as the application must never pass them: an app without `@org_resolution`, and
-- one without `@approval`. Every grant asks for a safe value of each (`none` or
-- `approved`), so each is refused.
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "install" "app") (personActor ben)
    (facts [("@id", "a1"), ("@workspace", "w-acme"), ("@owner_org", "acme"),
      ("@approval", "none"), ("@use", "everyone")]) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "install" "app") (personActor ben)
    (facts [("@id", "a1"), ("@workspace", "w-acme"), ("@owner_org", "acme"),
      ("@org_resolution", "none"), ("@use", "everyone")]) := by decide
-- The organisation's approval lets it be installed as `none` does.
example : (policyOf (.person [ben])).AllowsEntity (ask "install" "app") (personActor ben)
    (app "none" "approved") := by decide

/-! ### Rule 52: Owners and app managers resolve an app the organisation has not (Covered)

The grant asks for `@org_resolution: none`, so an app passed without its
organisation's resolution is not resolved.
-/

/-- An app the organisation has approved. -/
def orgApproved : Query := app "approved" "approved"

example : (policyOf (.person [mia])).AllowsEntity (ask "approve" "app") (personActor mia)
    (app "none") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "approve" "app") (personActor ben)
    (app "none") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "restrict" "app") (personActor olga)
    orgApproved := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "restrict" "app") (personActor olga)
    (facts [("@id", "a1"), ("@workspace", "w-acme"), ("@approval", "none")]) := by decide
-- App managers are members: a guest holds no such duty, even with the record.
example : ¬ (policyOf (.person [{ gina with delegations := [.appManager] }])).AllowsEntity
    (ask "approve" "app") (personActor gina) (app "none") := by decide

/-! ### Rule 53: Org Owners and Org Admins resolve an app for the organisation (Covered) -/

example : (policyOf (.person [oona])).AllowsEntity (ask "orgRestrict" "app") (personActor oona)
    (app "none") := by decide
example : (policyOf (.person [oscar])).AllowsEntity (ask "orgApprove" "app")
    (personActor oscar) (app "none") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "orgApprove" "app")
    (personActor olga) (app "none") := by decide

/-! ### Rule 54: An app is used in its workspace, by those the organisation chooses (Covered)

Everyone, no one, or the people listed. A listing that names a person is a
record the person holds, as a posting grant is (rule 28): `mia` is listed to
use `a1` (`appsToUse`), and her listing gives one pattern that names the app.
The app is one installed in the person's workspace.
-/

/-- An approved app used by those its setting names. -/
def usedApp (use : Value) (id : Value := "a1") : Query := app "approved" (use := use) (id := id)

example : (policyOf (.person [ben])).AllowsEntity (ask "use" "app") (personActor ben)
    (usedApp "everyone") := by decide
example : (policyOf (.person [mia])).AllowsEntity (ask "use" "app") (personActor mia)
    (usedApp "listed") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "use" "app") (personActor ben)
    (usedApp "listed") := by decide
-- Mia is listed for `a1` and not for `a2`; and while `a1` is open to no one, her listing
-- gives nothing.
example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "use" "app") (personActor mia)
    (usedApp "listed" "a2") := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "use" "app") (personActor mia)
    (usedApp "none") := by decide
-- The app is installed in `w-acme`: a guest of it uses it, and no one of another workspace
-- or organisation does.
example : (policyOf (.person [gina])).AllowsEntity (ask "use" "app") (personActor gina)
    (usedApp "everyone") := by decide
example : ¬ (policyOf (.person [adamInTwo])).AllowsEntity (ask "use" "app" [] "w-two")
    (personActor adam) (usedApp "everyone") := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ask "use" "app" [] "w-globex")
    (personActor xena) (usedApp "everyone") := by decide

/-! ### Rule 55: The organisation chooses where an app is added (Derived value)

All channels, only some, or all but some: the channels are a list the app
holds. A person adds an app to a channel they are in: the channel is the
entity, the message names the app, and the app's record is passed with the
channel under the name `app`. The application derives whether the channel
is among those the app lists (`%app_listed`). An exclusion refuses an app for
all but the channels listed where the channel is listed, and where that
value is left out.
-/

/-- Adding app `a1`. -/
def addingApp : Query := ask "addApp" "channel" [("app", "a1")]

/-- A channel, with the record of the app added to it and whether it is listed. -/
def appIn (c : Channel) (where_ : Value) (listed : Bool) : Query :=
  channel c [("@app.where", where_), ("%app_listed", .boolean listed)]

example : (policyOf (.person [mia])).AllowsEntity addingApp (personActor mia)
    (appIn eng "except" false) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity addingApp (personActor mia)
    (appIn plans "except" true) := by decide
example : (policyOf (.person [mia])).AllowsEntity addingApp (personActor mia)
    (appIn eng "only" true) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity addingApp (personActor mia)
    (appIn plans "only" false) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity addingApp (personActor ben)
    (appIn design "all" false) := by decide
-- With the value left out, the exclusion still refuses, and the grant for the channels
-- listed gives nothing.
example : ¬ (policyOf (.person [mia])).AllowsEntity addingApp (personActor mia)
    (channel eng [("@app.where", "except")]) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity addingApp (personActor mia)
    (channel eng [("@app.where", "only")]) := by decide
example : (policyOf (.person [mia])).AllowsEntity addingApp (personActor mia)
    (channel eng [("@app.where", "all")]) := by decide

/-! ### Rule 56: A bot reads and posts within its scopes and its channels (Derived value)

It reaches the channels it is in, and with `chat:write.public` it posts in
any public channel of the workspace its app is installed in: the channel's
workspaces are a list, met by `%in_workspace`. It posts only where anyone may
post.
-/

example : (policyOf (.bot helper)).AllowsEntity (ask "load" "message") noActor
    (message eng "ben") := by decide
example : ¬ (policyOf (.bot helper)).AllowsEntity (ask "load" "message") noActor
    (message design "ben") := by decide
example : (policyOf (.bot helper)).AllowsOperation (ask "create" "message") noActor
    (.create (message eng "helper" "bot")) := by decide
example : ¬ (policyOf (.bot helper)).AllowsOperation (ask "create" "message") noActor
    (.create (message design "helper" "bot")) := by decide
example : (policyOf (.bot herald)).AllowsOperation (ask "create" "message") noActor
    (.create (message design "herald" "bot")) := by decide
example : ¬ (policyOf (.bot herald)).AllowsOperation (ask "create" "message") noActor
    (.create (message plans "herald" "bot")) := by decide
example : ¬ (policyOf (.bot herald)).AllowsEntity (ask "load" "message") noActor
    (message design "ben") := by decide
example : ¬ (policyOf (.bot herald)).AllowsOperation (ask "create" "message") noActor
    (.create (message notices "herald" "bot")) := by decide
example : ¬ (policyOf (.bot herald)).AllowsOperation (ask "create" "message") noActor
    (.create (message news "herald" "bot")) := by decide
-- Not in another workspace or another organisation's.
example : ¬ (policyOf (.bot herald)).AllowsOperation (ask "create" "message") noActor
    (.create (message theirs "herald" "bot")) := by decide
example : ¬ (policyOf (.bot herald)).AllowsOperation (ask "create" "message") noActor
    (.create (message cx "herald" "bot")) := by decide
example : ¬ (policyOf (.bot herald)).AllowsEntity
    (ask "mention" "message" [("mention", "channel")]) noActor (message theirs "herald") := by
  decide

/-! ### Rule 57: A bot deletes only the messages it posted (Covered) -/

example : (policyOf (.bot helper)).AllowsOperation (ask "remove" "message") noActor
    (.remove (message eng "helper" "bot")) := by decide
example : ¬ (policyOf (.bot helper)).AllowsOperation (ask "remove" "message") noActor
    (.remove (message eng "ben")) := by decide

/-! ### Rule 58: A user token does what both its person and its scopes allow (Covered)

`Policy.both` of the person's policy and the scopes.
-/

example : (policyOf (.userToken ben [.channelsHistory])).AllowsEntity (ask "load" "message")
    (personActor ben) (message design "mia") := by decide
example : ¬ (policyOf (.userToken ben [.channelsHistory])).AllowsEntity (ask "load" "message")
    (personActor ben) (message plans "mia") := by decide
example : ¬ (policyOf (.userToken mia [.channelsHistory])).AllowsEntity (ask "load" "message")
    (personActor mia) (message plans "olga") := by decide
example : ¬ (policyOf (.userToken ben [.channelsHistory])).AllowsOperation
    (ask "create" "message") (personActor ben) (.create (message eng "ben")) := by decide

/-! ### Rule 59: A workflow token works for 15 minutes after it is issued (Derived value)

The application works out `%token_live` from when the token was issued,
whether its step has ended, and the clock (`no_policy_sees_deadline`).
-/

/-- The workflow token of `relay`, run by `mia` from `c-plans`. -/
def workflow : Holder := .workflowToken relay mia ["c-plans"]

/-- A message read by a workflow token, with whether the token lives, and whether
its runner, if a guest, has expired. -/
def tokenRead (c : Channel) (author : Value) (live : Bool := true) (expired : Bool := false) :
    Query :=
  message c author (changes := [("%token_live", .boolean live), ("%expired", .boolean expired)])

example : (policyOf workflow).AllowsEntity (ask "load" "message") noActor
    (tokenRead eng "ben") := by decide
example : ¬ (policyOf workflow).AllowsEntity (ask "load" "message") noActor
    (tokenRead eng "ben" false) := by decide
-- With the value left out, the token does nothing.
example : ¬ (policyOf workflow).AllowsEntity (ask "load" "message") noActor
    (message eng "ben") := by decide

/-! ### Rule 60: A workflow token borrows the channel of the person who ran it (Derived value)

It reads a private channel its bot is not in, as though the bot were in it,
when the person who ran it is in the channel and ran it from there. The
bot's scopes still apply, and the borrowing gives reading only. A guest who
ran it lends nothing once their account has expired: the application passes
`%expired` about the runner with the entity's facts.
-/

example : (policyOf workflow).AllowsEntity (ask "load" "message") noActor
    (tokenRead plans "olga") := by decide
example : ¬ (policyOf (.workflowToken relay ben ["c-plans"])).AllowsEntity
    (ask "load" "message") noActor (tokenRead plans "olga") := by decide
example : ¬ (policyOf (.workflowToken relay mia ["c-eng"])).AllowsEntity
    (ask "load" "message") noActor (tokenRead plans "olga") := by decide
example : ¬ (policyOf (.workflowToken helper mia ["c-plans"])).AllowsEntity
    (ask "load" "message") noActor (tokenRead plans "olga") := by decide
example : ¬ (policyOf workflow).AllowsOperation (ask "create" "message") noActor
    (.create (message plans "relay" "bot" [("%token_live", true)])) := by decide
example : (policyOf (.workflowToken relay gina ["c-plans"])).AllowsEntity
    (ask "load" "message") noActor (tokenRead plans "olga") := by decide
example : ¬ (policyOf (.workflowToken relay gina ["c-plans"])).AllowsEntity
    (ask "load" "message") noActor (tokenRead plans "olga" (expired := true)) := by decide
-- With `%expired` left out, a guest runner lends nothing.
example : ¬ (policyOf (.workflowToken relay gina ["c-plans"])).AllowsEntity
    (ask "load" "message") noActor
    (queryOf (([("%token_live", true), ("@author", "olga"), ("@author_kind", "person"),
      ("@channel", "c-plans")] : List (Key × Value)) ++ plans.record ++
      plans.derived "w-acme" ++ testedMarks)) := by decide

/-! ### Rule 61: A workflow token also borrows a channel picked in its form (Covered)

A channel chosen in the workflow's OpenForm channel picker is a source of
borrowed visibility as the channel it was run from is, when the person who
ran it is in it. The token holds both.
-/

/-- `relay`, run by `mia` from `c-eng`, with `c-plans` picked in its form. -/
def picked : Holder := .workflowToken relay mia ["c-eng", "c-plans"]

/-- The same, with `c-board`, which `mia` is not in, picked. -/
def pickedBoard : Holder := .workflowToken relay mia ["c-eng", "c-board"]

example : (policyOf picked).AllowsEntity (ask "load" "message") noActor
    (tokenRead plans "olga") := by decide
example : ¬ (policyOf pickedBoard).AllowsEntity (ask "load" "message") noActor
    (tokenRead board "olga") := by decide

/-! ### Rule 62: Full members build workflows; guests do not (Covered) -/

/-- A new workflow. The actor is not part of it. -/
def newWorkflow (_actor : Value) : Query := workflowEntity "wf-9" "everyone" "everyone"

example : (policyOf (.person [ben])).AllowsOperation (ask "create" "workflow")
    (personActor ben) (.create (newWorkflow "ben")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ask "create" "workflow")
    (personActor gina) (.create (newWorkflow "gina")) := by decide

/-! ### Rule 63: The workflow managers edit a workflow and its permissions (Covered)

The creator of a workflow is one of its managers. The grant names the
workflow and asks for the account's organisation (`@owner_org`) on both
sides of an update.
-/

/-- The workflow `mia` manages, which lists `ben` to use it (rule 64). The actor is
not part of it: the listing is a record of the person listed. -/
def wfOne (_actor : Value) : Query := workflowEntity "wf-1" "listed" "everyone"

example : (policyOf (.person [mia])).AllowsOperation (ask "update" "workflow")
    (personActor mia) (.update (wfOne "mia") (wfOne "mia")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "update" "workflow")
    (personActor ben) (.update (wfOne "ben") (wfOne "ben")) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ask "changePermissions" "workflow")
    (personActor mia) (wfOne "mia") := by decide
-- An update that moves the workflow to another organisation is refused.
example : ¬ (policyOf (.person [mia])).AllowsOperation (ask "update" "workflow")
    (personActor mia)
    (.update (wfOne "mia") (facts [("@id", "wf-1"), ("@owner_org", "globex"),
      ("@use", "everyone"), ("@copy", "everyone")])) := by decide

/-! ### Rule 64: Who uses and who copies a workflow, each by its own permission (Covered)

Everyone, or the people listed. Each listing that names a person is a record
the person holds, as a posting grant is (rule 28), one for using and one for
copying, so the same person may be in both: `ben` is listed to use `wf-1`
and `wf-4`, and to copy `wf-2` and `wf-4`. The workflow is one of the
person's organisation.
-/

/-- A workflow that lists `ben` both to use and to copy. The actor is not part of it. -/
def wfBoth (_actor : Value) : Query := workflowEntity "wf-4" "listed" "listed"

/-- A workflow of `acme` open to everyone. The actor is not part of it. -/
def wfOpen (_actor : Value) : Query := workflowEntity "wf-5" "everyone" "everyone"

/-- `gina`, a guest, listed to copy `wf-4`. -/
def ginaCopier : Account := { gina with workflowsToCopy := ["wf-4"] }

example : (policyOf (.person [ben])).AllowsEntity (ask "run" "workflow") (personActor ben)
    (wfOne "ben") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "run" "workflow") (personActor olga)
    (wfOne "olga") := by decide
example : (policyOf (.person [olga])).AllowsEntity (ask "copy" "workflow") (personActor olga)
    (wfOne "olga") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "copy" "workflow")
    (personActor olga) (workflowEntity "wf-2" "everyone" "listed") := by decide
example : (policyOf (.person [ben])).AllowsEntity (ask "copy" "workflow") (personActor ben)
    (workflowEntity "wf-2" "everyone" "listed") := by decide
-- Ben is listed to use `wf-1` and not to copy it, nor anything for `wf-6`.
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "copy" "workflow") (personActor ben)
    (workflowEntity "wf-1" "listed" "listed") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "run" "workflow") (personActor ben)
    (workflowEntity "wf-6" "listed" "listed") := by decide
-- A guest listed to copy copies none: a copy is a new workflow.
example : ¬ (policyOf (.person [ginaCopier])).AllowsEntity (ask "copy" "workflow")
    (personActor gina) (wfBoth "gina") := by decide
example : (policyOf (.person [ben])).AllowsEntity (ask "copy" "workflow") (personActor ben)
    (wfBoth "ben") := by decide
example : (policyOf (.person [ben])).AllowsEntity (ask "run" "workflow") (personActor ben)
    (wfBoth "ben") := by decide
-- A member of another workspace of the organisation runs it. With Slack's setting on
-- other organisations left out, a member of another organisation neither runs nor copies it.
example : (policyOf (.person [adamInTwo])).AllowsEntity (ask "run" "workflow" [] "w-two")
    (personActor adam) (wfOpen "adam") := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ask "run" "workflow" [] "w-globex")
    (personActor xena) (wfOpen "xena") := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ask "copy" "workflow" [] "w-globex")
    (personActor xena) (wfOpen "xena") := by decide
-- A guest runs it and does not copy it: a copy is a new workflow.
example : (policyOf (.person [gina])).AllowsEntity (ask "run" "workflow") (personActor gina)
    (wfOpen "gina") := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ask "copy" "workflow")
    (personActor gina) (wfOpen "gina") := by decide

/-! ### Rule 65: A guest runs a workflow only if they may do each of its steps (Covered)

Running is asked once for the workflow and once for each step, as the
step's own question, and goes ahead only when every answer is yes.
-/

/-- The steps of a workflow with a step that creates a public channel, as the questions
they ask. -/
def channelMakerSteps : List (Query × Query) := [(ask "create" "channel", channel newPublic)]

example : runs (.person [ben]) (personActor ben) (wfOpen "ben") channelMakerSteps = true := by
  decide
example : runs (.person [gina]) (personActor gina) (wfOpen "gina") channelMakerSteps = false := by
  decide
example : runs (.person [gina]) (personActor gina) (wfOpen "gina") [] = true := by decide

/-! ### Rule 66: A locked organisation policy overrides the workspace setting (Covered)

The setting of `@channel` is the example. When the organisation lets
workspaces edit it, the workspace's setting holds; when it does not, the
organisation's does. The stored field `@org.mention_channel_locked` says
which, and each grant asks for its value, so an entity without it gets
neither. Org Owners set the policy.
-/

/-- The organisation's setting of `@channel`. -/
def orgMentionSetting : Query := facts [("@id", "orgMentionChannel"), ("@owner_org", "acme")]

example : (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message eng "ben" (changes := [("@org.mention_channel_locked", true),
      ("@org.mention_channel_member", true), ("@workspace.mention_channel_member", false)])) := by
  decide
example : ¬ (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message eng "ben" (changes := [("@org.mention_channel_locked", true),
      ("@workspace.mention_channel_member", true)])) := by decide
example : (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message eng "ben" (changes := [("@org.mention_channel_locked", false),
      ("@workspace.mention_channel_member", true)])) := by decide
example : (policyOf (.person [oscar])).AllowsEntity (ask "changeSetting" "setting")
    (personActor oscar) orgMentionSetting := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "changeSetting" "setting")
    (personActor olga) orgMentionSetting := by decide
-- Without the organisation's record, neither setting is used: each grant asks for
-- `@org.mention_channel_locked`, and gives nothing when it has no value. No exclusion
-- tests the record `org`.
example : ¬ (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (queryOf (([("@author", "ben"), ("@author_kind", "person"), ("@channel", "c-eng")] :
      List (Key × Value)) ++ eng.record ++ eng.derived "w-acme" ++ workspaceDefaults ++
      ([("@workspace.", true)] : List (Key × Value)) ++ testedMarks)) := by decide

/-! ### Rule 67: A Workspace Owner changes the setting unless it is locked (Covered) -/

/-- The workspace's setting of `@channel`, under the settings given. -/
def mentionSetting (changes : List (Key × Value) := []) : Query :=
  facts [("@id", "mentionChannel"), ("@workspace", "w-acme")] changes

example : (policyOf (.person [olga])).AllowsEntity (ask "changeSetting" "setting")
    (personActor olga) mentionSetting := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "changeSetting" "setting")
    (personActor olga) (mentionSetting [("@org.mention_channel_locked", true)]) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "changeSetting" "setting")
    (personActor ben) mentionSetting := by decide

/-! ### Rule 68: Org owners and admins deactivate by the account's org role (Covered)

In an Enterprise organisation, Org Admins and Org Owners deactivate accounts
of their organisation up to Workspace Owners. Only the Org Primary Owner
deactivates Org Owners and Org Admins.
-/

example : (policyOf (.person [oscar])).AllowsEntity (ask "deactivate" "account")
    (personActor oscar) (account "owner") := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity (ask "deactivate" "account")
    (personActor oscar) (account "member" "orgAdmin") := by decide
example : (policyOf (.person [opal])).AllowsEntity (ask "deactivate" "account")
    (personActor opal) (account "member" "orgAdmin") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "deactivate" "account")
    (personActor olga) (account "member") := by decide
example : ¬ (policyOf (.person [opal])).AllowsEntity (ask "deactivate" "account")
    (personActor opal) (account "primaryOwner") := by decide
-- Facts as the application must never pass them: an account without `@org_role`. The
-- exclusion of the Org Primary Owner tests it, and every grant asks that it has a
-- value, so Paula deactivates no one by `@role` alone outside an Enterprise organisation.
example : ¬ (policyOf (.person [paula])).AllowsEntity (ask "deactivate" "account")
    (personActor paula)
    (facts [("@id", "x"), ("@role", "member"), ("@workspace", "w-acme")] standalone) := by
  decide

/-! ### Rule 69: Who changes an organisation role depends on their own (Covered)

Org Admins promote people to Org Admin; Org Owners also promote to Org
Owner and demote Org Admins; the Org Primary Owner also demotes Org
Owners. Org Owners and Org Admins also change the administrative roles of
a workspace, owner, admin and member, in every workspace of the
organisation, and demote no Workspace Primary Owner. The role asked for is
a key of the message (`new_org_role`, `new_role`).
-/

example : (policyOf (.person [oona])).AllowsEntity
    (ask "changeOrgRole" "account" [("new_org_role", "orgAdmin")]) (personActor oona)
    (account "member") := by decide
example : ¬ (policyOf (.person [oona])).AllowsEntity
    (ask "changeOrgRole" "account" [("new_org_role", "orgOwner")]) (personActor oona)
    (account "member") := by decide
example : (policyOf (.person [oscar])).AllowsEntity
    (ask "changeOrgRole" "account" [("new_org_role", "none")]) (personActor oscar)
    (account "member" "orgAdmin") := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ask "changeOrgRole" "account" [("new_org_role", "orgAdmin")]) (personActor oscar)
    (account "member" "orgOwner") := by decide
example : (policyOf (.person [opal])).AllowsEntity
    (ask "changeOrgRole" "account" [("new_org_role", "orgAdmin")]) (personActor opal)
    (account "member" "orgOwner") := by decide
example : (policyOf (.person [oona])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "admin")]) (personActor oona)
    (account "member") := by decide
example : (policyOf (.person [oona])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "member")]) (personActor oona)
    (account "owner") := by decide
example : ¬ (policyOf (.person [oona])).AllowsEntity
    (ask "changeRole" "account" [("new_role", "admin")]) (personActor oona)
    (account "primaryOwner") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ask "changeOrgRole" "account" [("new_org_role", "orgAdmin")]) (personActor ben)
    (account "member") := by decide

/-! ### Rule 70: A direct message is outside channels (Covered)

It belongs with rules 39 to 43. A direct message and a group direct message
are conversations outside channels. One is not archived, deleted or managed,
it has no posting permission, and no one is removed from it
(`direct_message_outside_channels`). Adding people makes "a new group DM
that includes the new members", so it is asked as starting that group
direct message (rules 40 to 43), and never as adding to this one. Anyone in
a group direct message names it, guests included. A direct message has no
name.
-/

/-- `gina` in a group direct message. -/
def ginaInGroup : Account := { gina with channels := ["c-eng", "g-mbg"] }

-- Adam, an admin in the group direct message `g-mbg`, does to it none of what he does to
-- a channel he is in.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "remove" "channel")
    (personActor adam) (.remove (channel groupDm)) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "archive" "channel")
    (personActor adam) (channel groupDm) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "setPosting" "channel")
    (personActor adam) (channel groupDm) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "assignManager" "channel")
    (personActor adam) (channel groupDm) := by decide
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "create" "membership")
    (personActor adam) (.create (membership groupDm "member")) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ask "archive" "channel")
    (personActor adam) (channel eng) := by decide
-- Facts as the application must never pass them: the group direct message without
-- `@visibility`, and a membership of it whose record `channel` is passed without
-- `visibility`. Each field is absent, not left out, so the exclusion does not apply.
-- Every grant of these actions asks that the field has a value, so each is refused.
example : ¬ (policyOf (.person [adam])).AllowsEntity (ask "archive" "channel")
    (personActor adam)
    (facts (groupDm.fields.erase ("@visibility", "groupDm") ++ groupDm.derived "w-acme")) := by
  decide
example : ¬ (policyOf (.person [adam])).AllowsOperation (ask "create" "membership")
    (personActor adam)
    (.create (facts (([("@channel", "g-mbg")] : List (Key × Value)) ++
      groupDm.record.erase ("@channel.visibility", "groupDm") ++
      ([("@member.", true), ("@member.role", "member"), ("@member.guest_channel", "none")] :
        List (Key × Value)) ++ groupDm.derived "w-acme"))) := by decide
-- Mia archives no direct message she is in, and adds no one to it.
example : ¬ (policyOf (.person [mia])).AllowsEntity (ask "archive" "channel") (personActor mia)
    (channel dmMiaBen) := by decide
example : ¬ (policyOf (.person [mia])).AllowsOperation (ask "create" "membership")
    (personActor mia) (.create (membership dmMiaBen "member")) := by decide
-- Ben, a member in `g-mbg`, names it, whatever the setting for renaming channels says.
-- Olga, an owner who is not in it, does not. No one names a direct message.
example : (policyOf (.person [ben])).AllowsEntity (ask "rename" "channel") (personActor ben)
    (channel groupDm) := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "rename" "channel") (personActor olga)
    (channel groupDm) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "rename" "channel") (personActor ben)
    (channel dmMiaBen) := by decide
-- A guest in a group direct message names it too.
example : (policyOf (.person [ginaInGroup])).AllowsEntity (ask "rename" "channel")
    (personActor gina) (channel groupDm) := by decide

/-! ### Rule 71: Who makes a group direct message a private channel is a setting (Covered)

It belongs with rules 39 to 43 and 70. A setting ticks the role types that
may make a group direct message a private channel: by default owners,
admins, members and Multi-Channel Guests. It takes being in the group
direct message. A direct message of two is not made a channel.
-/

example : (policyOf (.person [ben])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor ben) (channel groupDm) := by decide
-- Olga, an owner who is not in it, does not.
example : ¬ (policyOf (.person [olga])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor olga) (channel groupDm) := by decide
-- A Multi-Channel Guest in it does by default, and a Single-Channel Guest does not.
example : (policyOf (.person [ginaInGroup])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor gina) (channel groupDm) := by decide
example : ¬ (policyOf (.person [{ sam with channels := ["c-eng", "g-mbg"] }])).AllowsEntity
    (ask "convertToPrivate" "channel") (personActor sam) (channel groupDm) := by decide
-- With the box for members unticked, Ben does not, and Adam, an admin in it, still does.
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor ben) (channel groupDm [("@workspace.convert_group_dm_member", false)]) := by
  decide
example : (policyOf (.person [adam])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor adam) (channel groupDm [("@workspace.convert_group_dm_member", false)]) := by
  decide
-- No one makes a direct message of two a channel.
example : ¬ (policyOf (.person [ben])).AllowsEntity (ask "convertToPrivate" "channel")
    (personActor ben) (channel dmMiaBen) := by decide

/-! ## Records left out

A record that is not passed counts as left out. In an exclusion, a pair that
tests one of its fields counts as met, so the exclusion applies wherever the
rest of its pattern matches. A record passed with no fields is passed: a
field it lacks is absent, and a pair that tests it is not met. So every
check passes the records of `testedRecords`, with no fields where the
entity has none.

A post of `ben`'s in `c-eng` is allowed with the record `channel` passed
whole (rule 28). With the record not passed, `@channel.archived` is left
out, so the exclusion of a post in an archived channel counts it as met and
applies. With the record passed with no fields, the exclusion does not
apply. His own policy refuses the post in both cases, since every grant of
a post asks that `@channel.archived` and `@channel.posting_by` each have a
value. So the cases also put a grant of everything under the same
exclusions, where the exclusion decides alone: the post is refused with the
record not passed, and allowed with it passed with no fields.
-/

/-- Whether an exclusion around the whole policy applies to a check, with a
pair whose fact was left out counted as met (`answerable`). -/
abbrev excludedAround (message actor entity : Query) : Prop :=
  Permission.Permits (globalExclusions.map (answerable (gather message actor entity)))
    (gather message actor entity)

/-- A post of `ben`'s in `c-eng`, with the record `channel` not passed: no
field of it, and no key that says it was passed. -/
def benPostUnpassed : Query :=
  queryOf (([("@author", "ben"), ("@author_kind", "person"), ("@channel", "c-eng")] :
    List (Key × Value)) ++ eng.derived "w-acme" ++ standingWithout "@channel.")

/-- The same post, with the record `channel` passed with no fields. -/
def benPostEmpty : Query :=
  facts (([("@author", "ben"), ("@author_kind", "person"), ("@channel", "c-eng")] :
    List (Key × Value)) ++ eng.derived "w-acme")

-- Passed whole, the record lets the post through.
example : (policyOf (.person [ben])).AllowsOperation (ask "create" "message") (personActor ben)
    (.create (message eng "ben")) := by decide

-- Not passed, the record is left out, the exclusion applies, and the post is refused.
example : leftOut (gather (ask "create" "message") (personActor ben) benPostUnpassed)
    "@channel.archived" = true := by decide
example : excludedAround (ask "create" "message") (personActor ben) benPostUnpassed := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "message") (personActor ben)
    (.create benPostUnpassed) := by decide

-- Passed with no fields, the record is not left out and the exclusion does not apply. The
-- grant asks for the channel's fields, so the post is refused.
example : leftOut (gather (ask "create" "message") (personActor ben) benPostEmpty)
    "@channel.archived" = false := by decide
example : ¬ excludedAround (ask "create" "message") (personActor ben) benPostEmpty := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ask "create" "message") (personActor ben)
    (.create benPostEmpty) := by decide

-- The exclusion decides on its own under a grant of everything: the post is refused with
-- the record not passed, and allowed with it passed with no fields.
example : ¬ ((Policy.grant [[]]).excluding globalExclusions).AllowsEntity
    (ask "create" "message") (personActor ben) benPostUnpassed := by decide
example : ((Policy.grant [[]]).excluding globalExclusions).AllowsEntity
    (ask "create" "message") (personActor ben) benPostEmpty := by decide

-- The record `app` is tested by the exclusion of rule 55. Not passed, with `%app_listed`
-- left out too, both pairs count as met: the exclusion applies to adding any app to the
-- channel, and Mia adds none. Passed with `where` of `all`, the same app is added.
example : leftOut (gather addingApp (personActor mia)
    (queryOf (eng.fields ++ eng.derived "w-acme" ++ standingWithout "@app."))) "@app.where" =
      true := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity addingApp (personActor mia)
    (queryOf (eng.fields ++ eng.derived "w-acme" ++ standingWithout "@app.")) := by decide
example : (policyOf (.person [mia])).AllowsEntity addingApp (personActor mia)
    (channel eng [("@app.where", "all")]) := by decide

-- Her grants ask for `@app.where` too, so the exclusion of rule 55 is also put alone,
-- under a grant of everything. It refuses with the record not passed, and lets the app
-- through with the record passed with no fields.
example : ¬ ((Policy.grant [[]]).excluding
    [[("cmd", "addApp"), ("@app.where", "except"), ("%app_listed", true)]]).AllowsEntity
    addingApp (personActor mia)
    (queryOf (eng.fields ++ eng.derived "w-acme" ++ standingWithout "@app.")) := by decide
example : ((Policy.grant [[]]).excluding
    [[("cmd", "addApp"), ("@app.where", "except"), ("%app_listed", true)]]).AllowsEntity
    addingApp (personActor mia) (queryOf (eng.fields ++ eng.derived "w-acme" ++ standing)) := by
  decide

-- The two policies written for these cases can be defined, as those the analysis builds
-- can.
example : ((Policy.grant [[]]).excluding globalExclusions).Definable := by decide +kernel
example : ((Policy.grant [[]]).excluding
    [[("cmd", "addApp"), ("@app.where", "except"), ("%app_listed", true)]]).Definable := by
  decide +kernel

-- A field of the entity is never left out, nor is a field of the actor's record.
example : leftOut (gather (ask "create" "message") (personActor ben) benPostUnpassed)
    "@author" = false := by decide
example : leftOut (gather (ask "create" "message") (personActor ben) benPostUnpassed)
    "@actor.id" = false := by decide

/-! ## The names

The check tests every name the analysis passes, on seven conditions
(`WellNamed`), and the names meet them: each field of the actor's record,
of an entity and of each record has a field name, each record has a field
name for its name, no record is passed twice, none passed with the entity
is named `actor`, and each derived value's name is a name. The check is
made on those names before the facts are gathered. Where one breaks a
condition, it gives an error that names it, and no answer (`Policy.check`,
`NameError`). The check does not test the names of the system values,
which the core fills.
-/

/-- Names, each with a value, for a check of the names alone: the values are not
read. -/
def named (names : List String) : List (String × Value) :=
  names.map fun name => (name, .boolean true)

-- The seven conditions hold of every name the analysis passes, taken together: the
-- fields of the actor's record, the fields of an entity, each record with its fields,
-- and the derived values.
example : WellNamed (named ["id"])
    (named ["added_by", "allow_channel_mentions", "allow_everyone_mentions", "approval",
      "archive_restricted", "archived", "author", "author_kind", "channel", "connected_org",
      "copy", "external_invites_restricted", "from_org", "general", "id", "invites_restricted",
      "org_resolution", "org_role", "owner_org", "posting_by", "role", "use", "visibility",
      "workspace"])
    [("workspace", named ["app_approval", "archive_admin", "archive_member",
        "archive_multi_guest", "archive_org_admin", "archive_owner", "archive_single_guest",
        "connect_invite_admin", "connect_invite_member", "connect_invite_multi_guest",
        "connect_invite_org_admin", "connect_invite_owner", "connect_invite_single_guest",
        "convert_group_dm_admin", "convert_group_dm_member", "convert_group_dm_multi_guest",
        "convert_group_dm_org_admin", "convert_group_dm_owner", "convert_group_dm_single_guest",
        "convert_to_private_admin", "convert_to_private_member",
        "convert_to_private_multi_guest", "convert_to_private_org_admin",
        "convert_to_private_owner", "convert_to_private_single_guest",
        "convert_to_public_admin", "convert_to_public_member", "convert_to_public_multi_guest",
        "convert_to_public_org_admin", "convert_to_public_owner",
        "convert_to_public_single_guest", "create_private_admin", "create_private_member",
        "create_private_multi_guest", "create_private_org_admin", "create_private_owner",
        "create_private_single_guest", "create_public_admin", "create_public_member",
        "create_public_multi_guest", "create_public_org_admin", "create_public_owner",
        "create_public_single_guest", "delete_channel_admin", "delete_channel_member",
        "delete_channel_multi_guest", "delete_channel_org_admin", "delete_channel_owner",
        "delete_channel_single_guest", "delete_own_admin", "delete_own_member",
        "delete_own_multi_guest", "delete_own_org_admin", "delete_own_owner",
        "delete_own_single_guest", "enterprise", "invite_approval", "mention_channel_admin",
        "mention_channel_member", "mention_channel_multi_guest", "mention_channel_org_admin",
        "mention_channel_owner", "mention_channel_single_guest", "mention_everyone_admin",
        "mention_everyone_member", "mention_everyone_multi_guest", "mention_everyone_org_admin",
        "mention_everyone_owner", "mention_everyone_single_guest", "remove_from_private_admin",
        "remove_from_private_member", "remove_from_private_multi_guest",
        "remove_from_private_org_admin", "remove_from_private_owner",
        "remove_from_private_single_guest", "remove_from_public_admin",
        "remove_from_public_member", "remove_from_public_multi_guest",
        "remove_from_public_org_admin", "remove_from_public_owner",
        "remove_from_public_single_guest", "rename_admin", "rename_member",
        "rename_multi_guest", "rename_org_admin", "rename_owner", "rename_single_guest",
        "set_posting_admin", "set_posting_member", "set_posting_multi_guest",
        "set_posting_org_admin", "set_posting_owner", "set_posting_single_guest",
        "unarchive_admin", "unarchive_member", "unarchive_multi_guest", "unarchive_org_admin",
        "unarchive_owner", "unarchive_single_guest"]),
      ("org", named ["create_multi_workspace_admin", "create_multi_workspace_member",
        "create_multi_workspace_multi_guest", "create_multi_workspace_org_admin",
        "create_multi_workspace_owner", "create_multi_workspace_single_guest",
        "mention_channel_admin", "mention_channel_locked", "mention_channel_member",
        "mention_channel_multi_guest", "mention_channel_org_admin", "mention_channel_owner",
        "mention_channel_single_guest"]),
      ("channel", named ["allow_channel_mentions", "allow_everyone_mentions", "archived",
        "general", "invites_restricted", "owner_org", "posting_by", "visibility"]),
      ("app", named ["where"]),
      ("member", named ["guest_channel", "role"]),
      ("peer", named ["id", "org", "role"])]
    (named ["all_in_channel", "all_in_org", "app_listed", "edit_window_open", "expired",
      "in_workspace", "invitation_live", "large_channel", "multi_workspace", "one_workspace",
      "peer_in_channel", "peer_in_workspace", "token_live"]) := by decide

example : checkNames [("id", "ben")]
    [("author", "mia"), ("author_kind", "person"), ("channel", "c-eng")]
    ((["workspace", "org", "channel", "app", "member", "peer"] : List String).map
      fun record => (record, ([] : List (String × Value)))) [] = .ok () := by decide

-- Ben reads a message of `c-eng`, from what the application passes. The settings of the
-- workspace and of the organisation are passed here with no fields, as the read tests none.
example : (policyOf (.person [ben])).check (ask "load" "message") [] [("id", "ben")]
    [("author", "mia"), ("author_kind", "person"), ("channel", "c-eng")]
    [("workspace", []), ("org", []),
      ("channel", [("visibility", "public"), ("general", false), ("archived", false)]),
      ("app", [])] [] = .ok true := by decide

-- A record passed with the message under the name `actor` gives an error, and no answer.
example : (policyOf (.person [ben])).check (ask "load" "message") [] [("id", "ben")]
    [("author", "mia"), ("author_kind", "person"), ("channel", "c-eng")]
    [("channel", [("visibility", "public"), ("general", false), ("archived", false)]),
      ("actor", [("id", "mia")])] [] = .error .actor := by decide

/-! ## The records every check passes

`testedRecords` is all of them. For the policy of every holder of the world,
and of each holder the rules build from them, each record that an exclusion
tests (`Policy.excludedRecords`) is in it. The kernel checks each.
-/

/-- Every holder whose policy the analysis builds: each member, role, guest,
bot and token of the world, and each the rules build from them. -/
def holders : List Holder :=
  [.person [paula], .person [olga], .person [adam], .person [adam, adamInTwo], .person [mia],
    .person [ben], .person [benApprover], .person [gina], .person [sam], .person [gail],
    .person [dora], .person [nina], .person [oscar], .person [oona], .person [opal],
    .person [xena], .person [gus], .person [ivan], .person [gwen], .person [zed], .person [wes],
    .person [miaOnBoard], .person [benOnBoard], .person [benInOld], .person [adamInPlans],
    .person [benInNotices], .person [adamInNotices], .person [miaInNews],
    .person [miaListedSecret], .person [paulaInOld], .person [adamInOld], .person [adamInDm],
    .person [adamOneRecord], .person [benWithZed], .person [miaPairs], .person [xenaPairs],
    .person [ivanPairs], .person [ivanAll], .person [adamInDeal], .person [benManagesDeal],
    .person [ginaInGroup], .person [adamInTwo], .person [ginaCopier],
    .person [oscar, oscarOfTwo], .person [{ ben with managed := ["c-board"] }],
    .person [{ oscar with channels := ["c-eng"] }], .person [{ oona with channels := ["c-eng"] }],
    .person [{ gina with delegations := [.connectApprover] }],
    .person [{ gina with delegations := [.appManager] }], .person [{ xena with channels := [] }],
    .person [{ sam with channels := ["c-eng", "g-mbg"] }],
    .bot helper, .bot herald, .bot relay,
    .userToken ben [.chatWrite], .userToken ben [.channelsHistory],
    .userToken mia [.channelsHistory],
    workflow, picked, pickedBoard, .workflowToken relay gina ["c-plans"],
    .workflowToken relay ben ["c-plans"], .workflowToken helper mia ["c-plans"],
    .workflowToken relay mia ["c-eng"]]

/-- **Every check passes every record an exclusion tests.** For each holder
the analysis builds, each record of `Policy.excludedRecords` of its policy is
one of `testedRecords`. -/
theorem excludedRecords_mem_testedRecords :
    ∀ holder ∈ holders, ∀ record ∈ (policyOf holder).excludedRecords,
      record ∈ testedRecords := by
  decide +kernel

/-! ## Policies that can be defined

Each actor's policy can be defined (`Policy.Definable`). It is well formed
(`Policy.WellFormed`): every key it names, in its grants and in its
exclusions, is one a policy may name (`isPolicyKey`). And each pattern of
it gives each key once (`Policy.KeyedOnce`). So an implementation is given
it back when it defines it (`Policy.define`). The kernel checks each
policy, by `decide +kernel`. The holders are those of the world and those
the rules build from them.
-/

example : (policyOf (.person [paula])).Definable := by decide +kernel
example : (policyOf (.person [olga])).Definable := by decide +kernel
example : (policyOf (.person [adam])).Definable := by decide +kernel
example : (policyOf (.person [adam, adamInTwo])).Definable := by decide +kernel
example : (policyOf (.person [mia])).Definable := by decide +kernel
example : (policyOf (.person [ben])).Definable := by decide +kernel
example : (policyOf (.person [benApprover])).Definable := by decide +kernel
example : (policyOf (.person [gina])).Definable := by decide +kernel
example : (policyOf (.person [sam])).Definable := by decide +kernel
example : (policyOf (.person [gail])).Definable := by decide +kernel
example : (policyOf (.person [dora])).Definable := by decide +kernel
example : (policyOf (.person [nina])).Definable := by decide +kernel
example : (policyOf (.person [oscar])).Definable := by decide +kernel
example : (policyOf (.person [oona])).Definable := by decide +kernel
example : (policyOf (.person [opal])).Definable := by decide +kernel
example : (policyOf (.person [xena])).Definable := by decide +kernel
example : (policyOf (.person [gus])).Definable := by decide +kernel
example : (policyOf (.person [ivan])).Definable := by decide +kernel
example : (policyOf (.person [gwen])).Definable := by decide +kernel
example : (policyOf (.person [zed])).Definable := by decide +kernel
example : (policyOf (.person [wes])).Definable := by decide +kernel
example : (policyOf (.bot helper)).Definable := by decide +kernel
example : (policyOf (.bot herald)).Definable := by decide +kernel
example : (policyOf (.bot relay)).Definable := by decide +kernel
example : (policyOf (.userToken ben [.chatWrite])).Definable := by decide +kernel
example : (policyOf (.userToken ben [.channelsHistory])).Definable := by decide +kernel
example : (policyOf (.userToken mia [.channelsHistory])).Definable := by decide +kernel
example : (policyOf workflow).Definable := by decide +kernel
example : (policyOf picked).Definable := by decide +kernel
example : (policyOf pickedBoard).Definable := by decide +kernel
example : (policyOf (.workflowToken relay gina ["c-plans"])).Definable := by decide +kernel
example : (policyOf (.workflowToken relay ben ["c-plans"])).Definable := by decide +kernel
example : (policyOf (.workflowToken helper mia ["c-plans"])).Definable := by decide +kernel
example : (policyOf (.person [miaOnBoard])).Definable := by decide +kernel
example : (policyOf (.person [benOnBoard])).Definable := by decide +kernel
example : (policyOf (.person [benInOld])).Definable := by decide +kernel
example : (policyOf (.person [adamInPlans])).Definable := by decide +kernel
example : (policyOf (.person [benInNotices])).Definable := by decide +kernel
example : (policyOf (.person [adamInNotices])).Definable := by decide +kernel
example : (policyOf (.person [miaInNews])).Definable := by decide +kernel
example : (policyOf (.person [miaListedSecret])).Definable := by decide +kernel
example : (policyOf (.person [paulaInOld])).Definable := by decide +kernel
example : (policyOf (.person [adamInOld])).Definable := by decide +kernel
example : (policyOf (.person [adamInDm])).Definable := by decide +kernel
example : (policyOf (.person [adamOneRecord])).Definable := by decide +kernel
example : (policyOf (.person [benWithZed])).Definable := by decide +kernel
example : (policyOf (.person [miaPairs])).Definable := by decide +kernel
example : (policyOf (.person [xenaPairs])).Definable := by decide +kernel
example : (policyOf (.person [ivanPairs])).Definable := by decide +kernel
example : (policyOf (.person [ivanAll])).Definable := by decide +kernel
example : (policyOf (.person [adamInDeal])).Definable := by decide +kernel
example : (policyOf (.person [benManagesDeal])).Definable := by decide +kernel
example : (policyOf (.person [ginaInGroup])).Definable := by decide +kernel
example : (policyOf (.person [adamInTwo])).Definable := by decide +kernel
example : (policyOf (.person [ginaCopier])).Definable := by decide +kernel
example : (policyOf (.person [oscar, oscarOfTwo])).Definable := by decide +kernel

-- The holders that a section writes in place, each varying one record of the world, and
-- the last workflow token of `holders`.
example : (policyOf (.person [{ ben with managed := ["c-board"] }])).Definable := by
  decide +kernel
example : (policyOf (.person [{ oscar with channels := ["c-eng"] }])).Definable := by
  decide +kernel
example : (policyOf (.person [{ oona with channels := ["c-eng"] }])).Definable := by
  decide +kernel
example : (policyOf (.person [{ gina with delegations := [.connectApprover] }])).Definable := by
  decide +kernel
example : (policyOf (.person [{ gina with delegations := [.appManager] }])).Definable := by
  decide +kernel
example : (policyOf (.person [{ xena with channels := [] }])).Definable := by decide +kernel
example : (policyOf (.person [{ sam with channels := ["c-eng", "g-mbg"] }])).Definable := by
  decide +kernel
example : (policyOf (.workflowToken relay mia ["c-eng"])).Definable := by decide +kernel

end SenecaAccess.Coverage.Slack
