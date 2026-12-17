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
  Policy.matches_of_values h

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

private abbrev may (h : Holder) (m a e : Query) : Prop :=
  (policyOf h).AllowsEntity m a e

private abbrev mayOp (h : Holder) (m a : Query) (op : EntityOperation) : Prop :=
  (policyOf h).AllowsOperation m a op

private abbrev mayP (acc : Account) (m e : Query) : Prop :=
  (policyOf (.person [acc])).AllowsEntity m (personActor acc) e

private abbrev mayPOp (acc : Account) (m : Query) (op : EntityOperation) : Prop :=
  (policyOf (.person [acc])).AllowsOperation m (personActor acc) op

/-! ## Rules -/

/-! ### Rules 1–6: Workspace ownership, roles, deactivation, and guest expiry -/

/-- The workspace `w-acme`, as the entity checked. -/
def acmeWorkspace : Query := facts [("@id", "w-acme")]

/-- The settings of a workspace that is not part of an Enterprise organisation. -/
def standalone : List (Key × Value) := [("@workspace.enterprise", false)]

/-- The invitation sent to `nina`, with whether it is within its 30 days, as the
application derives it (rule 12). -/
def ninaInvitation (live : Bool) : Query := facts [("@id", "inv-7"), ("%invitation_live", live)]

/-- A message of `c-eng`, with `%expired` left out. -/
def engMessageUndated : Query :=
  queryOf (([("@author", "mia"), ("@author_kind", "person"), ("@channel", "c-eng")] :
      List (Key × Value)) ++
    eng.record ++ eng.derived "w-acme" ++ workspaceDefaults ++ orgDefaults ++ recordMarks)

example :
    mayP paula (ask "deleteWorkspace" "workspace") acmeWorkspace ∧
    ¬ mayP olga (ask "deleteWorkspace" "workspace") acmeWorkspace ∧
    ¬ mayP paula (ask "deleteWorkspace" "workspace" [] "w-two") acmeWorkspace ∧
    mayP paula (ask "changeRole" "account" [("new_role", "admin")]) (account "owner") ∧
    ¬ mayP olga (ask "changeRole" "account" [("new_role", "admin")]) (account "owner") ∧
    mayP adam (ask "changeRole" "account" [("new_role", "admin")]) (account "member") ∧
    ¬ mayP adam (ask "changeRole" "account" [("new_role", "member")]) (account "owner") ∧
    ¬ mayP olga (ask "changeRole" "account" [("new_role", "admin")]) (account "multiGuest") ∧
    ¬ mayPOp paula (ask "update" "account")
      (.update (account "member") (account "member" (changes := [("@role", "owner")]))) ∧
    ¬ mayP gus (ask "changeRole" "account" [("new_role", "admin")] "w-globex") (account "member") :=
  by decide +kernel

example :
    mayP adam (ask "deactivate" "account") (account "member" (changes := standalone)) ∧
    ¬ mayP adam (ask "deactivate" "account") (account "admin" (changes := standalone)) ∧
    mayP paula (ask "deactivate" "account") (account "owner" (changes := standalone)) ∧
    ¬ mayP paula (ask "deactivate" "account") (account "primaryOwner" (changes := standalone)) ∧
    mayP adam (ask "removeFromWorkspace" "account") (account "member") ∧
    ¬ mayP adam (ask "removeFromWorkspace" "account") (account "admin") ∧
    ¬ mayP adam (ask "deactivate" "account") (account "member") ∧
    mayP ben (ask "load" "message") (message eng "mia") ∧
    ¬ mayP dora (ask "load" "message") (message eng "mia") := by decide +kernel

example :
    mayP nina (ask "accept" "invitation") (ninaInvitation true) ∧
    ¬ mayP nina (ask "join" "channel") (channel design) ∧
    ¬ mayPOp nina (ask "create" "invitation") (.create (invitation "inv-1" "member")) ∧
    ¬ mayP nina (ask "install" "app") (app "none") ∧
    mayP gina (ask "load" "message") (message eng "mia") ∧
    ¬ mayP gina (ask "load" "message") (message eng "mia" (changes := [("%expired", true)])) ∧
    ¬ mayP gina (ask "load" "message") engMessageUndated ∧
    mayP ben (ask "load" "message") engMessageUndated := by decide +kernel

/-! ### Rules 7–9: Guest channel limits and guest-to-member conversions -/

/-- An account of `w-acme` whose person is in `w-two` as well. -/
def inTwo (role : Value) : Query := account role (personIn := ["w-acme", "w-two"])

example :
    mayPOp mia (ask "create" "membership") (.create (membership plans "multiGuest")) ∧
    ¬ mayPOp mia (ask "create" "membership") (.create (membership eng "multiGuest")) ∧
    mayPOp adam (ask "create" "membership") (.create (membership design "multiGuest")) ∧
    ¬ mayPOp adam (ask "create" "membership") (.create (membership plans "multiGuest")) ∧
    ¬ mayPOp adam (ask "create" "membership") (.create (membership cx "multiGuest")) ∧
    mayPOp adam (ask "create" "membership") (.create (membership eng "singleGuest")) ∧
    ¬ mayPOp adam (ask "create" "membership") (.create (membership eng "singleGuest" "c-design")) ∧
    ¬ mayPOp ben (ask "create" "membership") (.create (membership eng "singleGuest")) ∧
    ¬ mayPOp adam (ask "create" "membership")
      (.create (facts (([("@channel", "c-eng"), ("@member.", true),
        ("@member.role", "singleGuest")] : List (Key × Value)) ++
        eng.record ++ eng.derived "w-acme"))) ∧
    ¬ mayPOp adam (ask "create" "membership")
      (.create (facts (([("@channel", "c-eng")] : List (Key × Value)) ++
        eng.record ++ eng.derived "w-acme"))) := by decide +kernel

example :
    mayP adam (ask "changeRole" "account" [("new_role", "member")]) (account "multiGuest") ∧
    ¬ mayP adam (ask "changeRole" "account" [("new_role", "member")]) (inTwo "multiGuest") ∧
    mayP adam (ask "changeRole" "account" [("new_role", "singleGuest")]) (account "member") ∧
    ¬ mayP adam (ask "changeRole" "account" [("new_role", "singleGuest")]) (inTwo "member") ∧
    mayP oscar (ask "changeRole" "account" [("new_role", "member")]) (inTwo "multiGuest") ∧
    mayP oscar (ask "changeRole" "account" [("new_role", "member")]) (account "singleGuest") ∧
    ¬ mayP oscar (ask "changeRole" "account" [("new_role", "multiGuest")]) (account "member") ∧
    ¬ mayP oscar (ask "changeRole" "account" [("new_role", "multiGuest")]) (inTwo "member") ∧
    ¬ mayP adam (ask "changeRole" "account" [("new_role", "member")])
      (facts [("@id", "someone"), ("@role", "multiGuest"), ("@org_role", "none"),
        ("@workspace", "w-acme"), ("@owner_org", "acme")]) ∧
    mayP adam (ask "changeRole" "account" [("new_role", "singleGuest")]) (inTwo "multiGuest") := by
  decide +kernel

/-! ### Rules 10–14: Invitations, public channels, and multi-workspace channels -/

/-- An invitation to join as a member, under the settings given. -/
def memberInvitation (changes : List (Key × Value) := []) : Query :=
  invitation "inv-9" "member" changes

/-- An invitation to join as a guest. -/
def guestInvitation : Query := invitation "inv-8" "multiGuest"

/-- The settings of a workspace whose invitations need admin approval. -/
def approvalOn : List (Key × Value) := [("@workspace.invite_approval", true)]

/-- `c-design`, with `%in_workspace` left out. -/
def designUnplaced : Query :=
  queryOf (design.fields ++
    ([("%multi_workspace", false), ("%large_channel", false)] : List (Key × Value)) ++ standing)

/-- A new public channel in `w-acme` and `w-two`. -/
def newShared : Channel := { newPublic with workspaces := ["w-acme", "w-two"] }

example :
    mayPOp ben (ask "create" "invitation") (.create memberInvitation) ∧
    ¬ mayPOp ben (ask "create" "invitation") (.create (memberInvitation approvalOn)) ∧
    mayPOp adam (ask "create" "invitation") (.create (memberInvitation approvalOn)) ∧
    ¬ mayPOp gina (ask "create" "invitation") (.create memberInvitation) ∧
    mayPOp adam (ask "create" "invitation") (.create guestInvitation) ∧
    ¬ mayPOp ben (ask "create" "invitation") (.create guestInvitation) ∧
    mayP nina (ask "accept" "invitation") (ninaInvitation true) ∧
    ¬ mayP nina (ask "accept" "invitation") (ninaInvitation false) ∧
    ¬ mayP nina (ask "accept" "invitation") (facts [("@id", "inv-7")]) := by decide +kernel

example :
    mayP ben (ask "join" "channel") (channel design) ∧
    ¬ mayP gina (ask "join" "channel") (channel design) ∧
    ¬ mayP ben (ask "join" "channel") (channel theirs) ∧
    mayP ben (ask "load" "message") (message design "mia") ∧
    ¬ mayP gina (ask "load" "message") (message design "mia") ∧
    ¬ mayP ben (ask "join" "channel") designUnplaced ∧
    ¬ mayP ben (ask "join" "channel" [] "w-two") (channel everywhere (workspace := "w-two")) ∧
    mayP ben (ask "join" "channel") (channel everywhere) ∧
    mayP wes (ask "join" "channel" [] "w-two") (channel everywhere (workspace := "w-two")) ∧
    ¬ mayP ben (ask "join" "channel") (channel cx) := by decide +kernel

example :
    mayPOp oscar (ask "create" "channel") (.create (channel everywhere)) ∧
    ¬ mayPOp ben (ask "create" "channel") (.create (channel everywhere)) ∧
    mayPOp ben (ask "create" "channel") (.create (channel newPublic)) ∧
    ¬ mayPOp ben (ask "create" "channel") (.create (channel newShared)) ∧
    mayPOp ben (ask "create" "channel") (.create (channel newShared [("%multi_workspace", false)])) ∧
    ¬ mayPOp wes (ask "create" "channel" [] "w-two")
      (.create (channel newPublic (workspace := "w-two"))) ∧
    ¬ mayPOp oscar (ask "create" "channel")
      (.create (channel
        { id := "d-all", visibility := "dm", workspaces := ["w-acme", "w-two"] })) ∧
    ¬ mayPOp oscar (ask "create" "channel")
      (.create (channel everywhere [("@org.create_multi_workspace_org_admin", false)])) ∧
    mayPOp ben (ask "create" "channel")
      (.create (channel everywhere [("@org.create_multi_workspace_member", true)])) ∧
    ¬ mayPOp wes (ask "create" "channel" [] "w-two")
      (.create (channel { newPublic with workspaces := ["w-acme", "w-other"] }
        [("@org.create_multi_workspace_member", true)] "w-two")) ∧
    ¬ mayPOp gina (ask "create" "channel")
      (.create (channel { newPrivate with workspaces := ["w-acme", "w-two"] }
        [("@org.create_multi_workspace_multi_guest", true),
          ("@workspace.create_private_multi_guest", true)])) := by decide +kernel

/-! ### Rules 15–19: Private channels, creation, adding/removing members, and restrictions -/

/-- `mia` in the restricted channel, as its manager. -/
def miaOnBoard : Account := { mia with channels := ["c-board"], managed := ["c-board"] }

/-- `ben` in the restricted channel. -/
def benOnBoard : Account := { ben with channels := ["c-board"] }

example :
    mayP mia (ask "load" "message") (message plans "olga") ∧
    ¬ mayP ben (ask "load" "message") (message plans "olga") ∧
    ¬ mayP olga (ask "load" "message") (message dmMiaBen "mia") ∧
    mayP gina (ask "load" "message") (message plans "olga") ∧
    ((policyOf (.person [ben])).visible (ask "load" "message") (personActor ben)
      [message plans "olga", message dmMiaBen "mia", message groupDm "adam"]).map (· "@channel") =
      ([some "d-mb", some "g-mbg"] : List (Option Value)) ∧
    mayPOp ben (ask "create" "channel") (.create (channel newPublic)) ∧
    ¬ mayPOp ben (ask "create" "channel")
      (.create (channel newPublic [("@workspace.create_public_member", false)])) ∧
    ¬ mayPOp gina (ask "create" "channel") (.create (channel newPrivate)) ∧
    mayPOp gina (ask "create" "channel")
      (.create (channel newPrivate [("@workspace.create_private_multi_guest", true)])) ∧
    ¬ mayPOp gina (ask "create" "channel")
      (.create (channel newPublic [("@workspace.create_private_multi_guest", true)])) ∧
    ¬ mayPOp ben (ask "create" "channel")
      (.create (channel newPrivate [("@workspace.create_private_member", false)])) := by decide +kernel

example :
    mayPOp ben (ask "create" "membership") (.create (membership eng "member")) ∧
    ¬ mayPOp benOnBoard (ask "create" "membership") (.create (membership board "member")) ∧
    mayPOp miaOnBoard (ask "create" "membership") (.create (membership board "member")) ∧
    ¬ mayPOp xena (ask "create" "membership" [] "w-globex")
      (.create (membership deal "member" (workspace := "w-globex"))) ∧
    mayP mia (ask "restrictInvites" "channel") (channel eng) ∧
    mayP adam (ask "restrictInvites" "channel") (channel eng) ∧
    ¬ mayP ben (ask "restrictInvites" "channel") (channel eng) ∧
    ¬ mayP mia (ask "restrictInvites" "channel") (channel plans) := by decide +kernel

example :
    mayPOp adam (ask "remove" "membership") (.remove (membership eng "member")) ∧
    ¬ mayPOp adam (ask "remove" "membership") (.remove (membership design "member")) ∧
    ¬ mayPOp ben (ask "remove" "membership") (.remove (membership eng "member")) ∧
    mayPOp ben (ask "remove" "membership")
      (.remove (membership eng "member"
        (changes := [("@workspace.remove_from_public_member", true)]))) ∧
    mayPOp mia (ask "remove" "membership") (.remove (membership eng "member")) ∧
    mayPOp mia (ask "remove" "membership") (.remove (membership plans "member")) ∧
    ¬ mayPOp gina (ask "remove" "membership") (.remove (membership plans "member")) := by decide +kernel

/-! ### Rules 20–24: Archiving, deleting, renaming, and converting to private -/

/-- `ben`, who was in the archived channel. -/
def benInOld : Account := { ben with channels := ["c-old"] }

example :
    mayP ben (ask "archive" "channel") (channel eng) ∧
    ¬ mayP ben (ask "archive" "channel") (channel eng [("@workspace.archive_member", false)]) ∧
    ¬ mayP gina (ask "archive" "channel") (channel eng) ∧
    mayP benInOld (ask "unarchive" "channel") (channel old) ∧
    ¬ mayP benInOld (ask "unarchive" "channel")
      (channel old [("@workspace.unarchive_member", false)]) ∧
    ¬ mayP ben (ask "unarchive" "channel") (channel old) ∧
    mayP mia (ask "restrictArchiving" "channel") (channel eng) ∧
    ¬ mayP ben (ask "restrictArchiving" "channel") (channel eng) ∧
    ¬ mayP ben (ask "archive" "channel") (channel engLocked) ∧
    mayP adam (ask "archive" "channel") (channel engLocked) ∧
    mayP mia (ask "archive" "channel") (channel engLocked) := by decide +kernel

example :
    mayPOp adam (ask "remove" "channel") (.remove (channel eng)) ∧
    ¬ mayPOp ben (ask "remove" "channel") (.remove (channel eng)) ∧
    mayPOp ben (ask "remove" "channel")
      (.remove (channel eng [("@workspace.delete_channel_member", true)])) ∧
    mayP adam (ask "rename" "channel") (channel design) ∧
    ¬ mayP ben (ask "rename" "channel") (channel eng) ∧
    mayP ben (ask "rename" "channel") (channel eng [("@workspace.rename_member", true)]) ∧
    ¬ mayPOp adam (ask "remove" "channel") (.remove (channel plans)) ∧
    ¬ mayP adam (ask "rename" "channel") (channel plans) ∧
    mayPOp olga (ask "remove" "channel") (.remove (channel plans)) ∧
    mayP olga (ask "rename" "channel") (channel plans) := by decide +kernel

example :
    ¬ mayPOp gus (ask "remove" "channel" [] "w-globex")
      (.remove (channel deal (workspace := "w-globex"))) ∧
    ¬ mayPOp gus (ask "remove" "channel" [] "w-globex")
      (.remove (channel design (workspace := "w-globex"))) ∧
    ¬ mayP gus (ask "rename" "channel" [] "w-globex") (channel deal (workspace := "w-globex")) ∧
    ¬ may (.person [adam, adamInTwo]) (ask "rename" "channel") (personActor adam) (channel cx) ∧
    ¬ may (.person [adam, adamInTwo]) (ask "rename" "channel" [] "w-two") (personActor adam)
      (channel cx (workspace := "w-two")) ∧
    may (.person [adam, adamInTwo]) (ask "rename" "channel") (personActor adam)
      (channel { cx with workspaces := ["w-acme", "w-two"] }) ∧
    ¬ mayP adam (ask "rename" "channel") (facts design.fields) ∧
    mayP mia (ask "archive" "channel") (channel eng [("@workspace.archive_member", false)]) ∧
    mayP mia (ask "rename" "channel") (channel eng) ∧
    ¬ mayP mia (ask "rename" "channel") (channel plans) ∧
    mayP mia (ask "convertToPrivate" "channel") (channel eng) ∧
    ¬ mayP mia (ask "convertToPrivate" "channel")
      (channel eng [("@workspace.create_private_member", false)]) ∧
    mayP adam (ask "convertToPrivate" "channel") (channel design) ∧
    ¬ mayP ben (ask "convertToPrivate" "channel") (channel eng) := by decide +kernel

/-! ### Rules 25–27: Converting to public, the general channel, and assigning managers -/

/-- `oscar`, an Org Owner, with an account in `w-two` as well. -/
def oscarOfTwo : Account := { oscar with workspace := "w-two" }

/-- A private channel that lies in `w-two` only. -/
def privateOfTwo : Channel := { plans with id := "c-p2", workspaces := ["w-two"] }

/-- `adam` in the private channel. -/
def adamInPlans : Account := { adam with channels := ["c-plans"] }

example :
    mayP olga (ask "convertToPublic" "channel") (channel plans) ∧
    ¬ mayP adamInPlans (ask "convertToPublic" "channel") (channel plans) ∧
    mayP oscar (ask "convertToPublic" "channel") (channel plans) ∧
    ¬ mayP oscar (ask "convertToPublic" "channel")
      (channel plans [("@workspace.convert_to_public_org_admin", false)]) ∧
    ¬ may (.person [oscar, oscarOfTwo]) (ask "convertToPublic" "channel" [] "w-two")
      (personActor oscar)
      (channel privateOfTwo [("@workspace.convert_to_public_org_admin", false)] "w-two") ∧
    ¬ may (.person [oscar, oscarOfTwo]) (ask "convertToPublic" "channel") (personActor oscar)
      (channel privateOfTwo) ∧
    ¬ mayP oscar (ask "convertToPublic" "channel") (channel privateOfTwo) ∧
    may (.person [oscar, oscarOfTwo]) (ask "convertToPublic" "channel" [] "w-two")
      (personActor oscar)
      (channel privateOfTwo [("@workspace.convert_to_public_org_admin", true)] "w-two") := by
  decide +kernel

example :
    mayPOp paula (ask "remove" "channel") (.remove (channel eng)) ∧
    ¬ mayPOp paula (ask "remove" "channel") (.remove (channel general)) ∧
    mayP ben (ask "leave" "channel") (channel eng) ∧
    ¬ mayP ben (ask "leave" "channel") (channel general) ∧
    ¬ mayPOp adam (ask "remove" "membership") (.remove (membership general "member")) ∧
    ¬ mayP ben (ask "connectInvite" "channel") (channel general) ∧
    ¬ mayP paula (ask "archive" "channel")
      (facts (general.fields.erase ("@general", true) ++ general.derived "w-acme")) ∧
    ¬ mayP ben (ask "leave" "channel")
      (facts (general.fields.erase ("@general", true) ++ general.derived "w-acme")) ∧
    ¬ mayPOp adam (ask "remove" "membership")
      (.remove (facts (([("@channel", "c-general")] : List (Key × Value)) ++
        general.record.erase ("@channel.general", true) ++
        ([("@member.", true), ("@member.role", "member"), ("@member.guest_channel", "none")] :
          List (Key × Value)) ++ general.derived "w-acme"))) := by decide +kernel

example :
    mayP adam (ask "assignManager" "channel") (channel eng) ∧
    ¬ mayP adam (ask "assignManager" "channel") (channel plans) ∧
    mayP mia (ask "assignManager" "channel") (channel eng) ∧
    ¬ mayP ben (ask "assignManager" "channel") (channel eng) ∧
    ¬ mayP { ben with managed := ["c-board"] } (ask "assignManager" "channel") (channel board) ∧
    mayP { ben with managed := ["c-board"] } (ask "rename" "channel") (channel board) ∧
    mayP { oscar with channels := ["c-eng"] } (ask "assignManager" "channel") (channel eng) ∧
    mayP { oona with channels := ["c-eng"] } (ask "assignManager" "channel") (channel eng) ∧
    ¬ mayP oscar (ask "assignManager" "channel") (channel eng) := by decide +kernel

/-! ### Rules 28–30: Posting permissions and archived channels (Covered) -/

/-- `ben` in the channels where posting is limited. -/
def benInNotices : Account := { ben with channels := ["c-notices", "c-news"] }

/-- `adam` in the channels where posting is limited. -/
def adamInNotices : Account := { adam with channels := ["c-notices", "c-news"] }

/-- `mia` in the channel where she is listed. -/
def miaInNews : Account := { mia with channels := ["c-news"] }

/-- `mia`, listed in a private channel she is not in. -/
def miaListedSecret : Account := { mia with posting := ["c-snews"] }

/-- `paula` in the archived channel. -/
def paulaInOld : Account := { paula with channels := ["c-old", "c-eng"] }

/-- `adam` in the archived channel. -/
def adamInOld : Account := { adam with channels := ["c-old"] }

example :
    mayPOp ben (ask "create" "message") (.create (message eng "ben")) ∧
    ¬ mayPOp ben (ask "create" "message") (.create (message eng "mia")) ∧
    ¬ mayPOp benInNotices (ask "create" "message") (.create (message notices "ben")) ∧
    mayPOp adamInNotices (ask "create" "message") (.create (message notices "adam")) ∧
    mayPOp miaInNews (ask "create" "message") (.create (message news "mia")) ∧
    ¬ mayPOp benInNotices (ask "create" "message") (.create (message news "ben")) ∧
    ¬ mayPOp mia (ask "create" "message") (.create (message news "mia")) ∧
    ¬ mayPOp miaListedSecret (ask "create" "message") (.create (message secretNews "mia")) ∧
    mayP ben (ask "setPosting" "channel") (channel eng) ∧
    ¬ mayP ben (ask "setPosting" "channel")
      (channel eng [("@workspace.set_posting_member", false)]) ∧
    mayP mia (ask "setPosting" "channel")
      (channel eng [("@workspace.set_posting_member", false)]) ∧
    mayP mia (ask "setPosting" "channel") (channel deal) ∧
    ¬ mayP xena (ask "setPosting" "channel" [] "w-globex")
      (channel deal (workspace := "w-globex")) := by decide +kernel

example :
    mayPOp paulaInOld (ask "create" "message") (.create (message eng "paula")) ∧
    ¬ mayPOp paulaInOld (ask "create" "message") (.create (message old "paula")) ∧
    mayP paulaInOld (ask "load" "message") (message old "ben") ∧
    ¬ mayPOp benInOld (ask "create" "membership") (.create (membership old "member")) ∧
    ¬ mayP ben (ask "join" "channel") (channel old) ∧
    ¬ mayP benInOld (ask "setPosting" "channel") (channel old) ∧
    ¬ mayP benInOld (ask "connectInvite" "channel") (channel old) ∧
    ¬ mayP adamInOld (ask "rename" "channel") (channel old) ∧
    ¬ mayP benInOld (ask "addApp" "channel" [("app", "a1")])
      (channel old [("@app.where", "all")]) ∧
    mayPOp adamInOld (ask "remove" "channel") (.remove (channel old)) ∧
    ¬ mayP benInOld (ask "setPosting" "channel")
      (facts (old.fields.erase ("@archived", true) ++ old.derived "w-acme")) ∧
    ¬ mayPOp paulaInOld (ask "create" "message")
      (.create (facts (([("@author", "paula"), ("@author_kind", "person"),
        ("@channel", "c-old")] : List (Key × Value)) ++
        old.record.erase ("@channel.archived", true) ++ old.derived "w-acme"))) ∧
    leftOut (gather (ask "create" "message") (personActor paula)
      (facts (([("@author", "paula"), ("@author_kind", "person"), ("@channel", "c-old")] :
        List (Key × Value)) ++ old.record.erase ("@channel.archived", true) ++
        old.derived "w-acme"))) "@channel.archived" = false ∧
    ¬ mayPOp paula (ask "update" "channel")
      (.update (channel eng) (channel eng [("@archived", true)])) := by decide +kernel

/-! ### Rules 31–34: Channel mentions (`@channel`, `@here`, `@everyone`) -/

/-- The message of `@channel` or `@here`, under the workspace named. -/
def mentioning (workspace : Value := "w-acme") : Query :=
  ask "mention" "message" [("mention", "channel")] workspace

/-- The message of `@everyone`. -/
def everyoneMention : Query := ask "mention" "message" [("mention", "everyone")]

example :
    mayP ben mentioning (message eng "ben") ∧
    ¬ mayP ben mentioning
      (message eng "ben" (changes := [("@workspace.mention_channel_member", false)])) ∧
    ¬ mayP gina mentioning (message eng "gina") ∧
    mayP gina mentioning
      (message eng "gina" (changes := [("@workspace.mention_channel_multi_guest", true)])) ∧
    may (.bot herald) mentioning noActor (message design "herald") ∧
    may (.bot helper) mentioning noActor (message eng "helper") ∧
    ¬ may (.bot helper) mentioning noActor (message design "helper") ∧
    may (.userToken ben [.chatWrite]) mentioning (personActor ben) (message eng "ben") ∧
    ¬ may (.userToken ben [.channelsHistory]) mentioning (personActor ben) (message eng "ben") ∧
    mayP ben mentioning (message plans "ben") ∧
    ¬ mayPOp ben (ask "create" "message") (.create (message plans "ben")) ∧
    ¬ mayP ben mentioning (message cx "ben") ∧
    ¬ mayP ben mentioning
      (facts (([("@author", "ben"), ("@author_kind", "person"), ("@channel", "c-design")] :
        List (Key × Value)) ++
        design.record ++ ([("%large_channel", false)] : List (Key × Value)))) := by decide +kernel

example :
    ¬ mayP ben mentioning (message engQuiet "ben") ∧
    ¬ may (.bot helper) mentioning noActor (message engQuiet "helper") ∧
    ¬ mayP ben everyoneMention (message generalQuiet "ben") ∧
    mayP ben everyoneMention (message general "ben") ∧
    mayP adam mentioning (message engLarge "adam") ∧
    ¬ mayP ben mentioning (message engLarge "ben") ∧
    mayP ben mentioning (message engLarge "ben" (changes := [("@workspace.enterprise", false)])) ∧
    mayOp (.person [adam, adamInTwo]) (ask "create" "message" [] "w-two") (personActor adam)
      (.create (message cxLarge "adam" (workspace := "w-two"))) ∧
    ¬ may (.person [adam, adamInTwo]) (mentioning "w-two") (personActor adam)
      (message cxLarge "adam" (workspace := "w-two")) ∧
    ¬ may (.person [adam, adamInTwo]) mentioning (personActor adam) (message cxLarge "adam") ∧
    may (.person [adam, adamInTwo]) mentioning (personActor adam) (message engLarge "adam") := by
  decide +kernel

example :
    ¬ mayP ben mentioning
      (facts (([("@author", "ben"), ("@author_kind", "person"), ("@channel", "c-eng")] :
        List (Key × Value)) ++
        eng.record ++ ([("%in_workspace", true)] : List (Key × Value)))) ∧
    ¬ mayP ben everyoneMention (message eng "ben") ∧
    ¬ mayP gina everyoneMention (message general "gina") ∧
    ¬ mayP ben everyoneMention
      (message general "ben" (changes := [("@workspace.mention_everyone_member", false)])) := by
  decide +kernel

/-! ### Rules 35–38: Editing and deleting messages -/

/-- A message of `ben`'s in a channel, with whether its edit window is open. -/
def benEdit (c : Channel) (author : Value := "ben") (open_ : Bool := true)
    (workspace : Value := "w-acme") : Query :=
  message c author (changes := [("%edit_window_open", .boolean open_)]) (workspace := workspace)

/-- `adam` in a direct message. -/
def adamInDm : Account := { adam with channels := ["c-eng", "g-mbg", "d-mb"] }

/-- `adam`, admin of `w-acme`, as if one record held his channel in `w-two`. -/
def adamOneRecord : Account := { adam with channels := ["c-eng", "c-x"] }

example :
    mayPOp ben (ask "update" "message") (.update (benEdit eng) (benEdit eng)) ∧
    ¬ mayPOp ben (ask "update" "message")
      (.update (benEdit eng (open_ := false)) (benEdit eng (open_ := false))) ∧
    ¬ mayPOp ben (ask "update" "message") (.update (benEdit eng "mia") (benEdit eng "mia")) ∧
    ¬ mayPOp ben (ask "update" "message") (.update (message eng "ben") (message eng "ben")) ∧
    ¬ mayPOp ben (ask "update" "message")
      (.update (benEdit eng) (message eng "ben" "bot" [("%edit_window_open", true)])) ∧
    mayPOp ben (ask "update" "message") (.update (benEdit eng) (benEdit plans)) ∧
    ¬ mayPOp ben (ask "update" "message" [] "w-two")
      (.update (benEdit cx (workspace := "w-two")) (benEdit cx (workspace := "w-two"))) ∧
    mayPOp gina (ask "remove" "message") (.remove (message eng "gina")) ∧
    ¬ mayPOp gina (ask "remove" "message")
      (.remove (message eng "gina" (changes := [("@workspace.delete_own_multi_guest", false)]))) ∧
    ¬ mayPOp gina (ask "remove" "message") (.remove (message eng "ben")) := by decide +kernel

example :
    mayOp (.person [adam, adamInTwo]) (ask "remove" "message") (personActor adam)
      (.remove (message eng "adam" (changes := [("@workspace.delete_own_member", false)]))) ∧
    ¬ mayOp (.person [adam, adamInTwo]) (ask "remove" "message" [] "w-two") (personActor adam)
      (.remove (message cx "adam" (changes := [("@workspace.delete_own_member", false)])
        (workspace := "w-two"))) ∧
    ¬ mayOp (.person [adam, adamInTwo]) (ask "remove" "message") (personActor adam)
      (.remove (message cx "adam" (changes := [("@workspace.delete_own_member", false)]))) ∧
    mayPOp xena (ask "remove" "message" [] "w-globex")
      (.remove (message deal "xena" (workspace := "w-globex"))) ∧
    mayPOp adam (ask "remove" "message") (.remove (message groupDm "ben")) ∧
    ¬ mayPOp adamInDm (ask "remove" "message") (.remove (message dmMiaBen "ben")) ∧
    ¬ mayPOp ben (ask "remove" "message") (.remove (message groupDm "mia")) ∧
    ¬ mayPOp gus (ask "remove" "message" [] "w-globex")
      (.remove (message deal "mia" (workspace := "w-globex"))) ∧
    mayPOp adamOneRecord (ask "remove" "message") (.remove (message cx "ben")) ∧
    ¬ mayOp (.person [adam, adamInTwo]) (ask "remove" "message") (personActor adam)
      (.remove (message cx "ben")) ∧
    ¬ mayOp (.person [adam, adamInTwo]) (ask "remove" "message" [] "w-two") (personActor adam)
      (.remove (message cx "ben" (workspace := "w-two"))) ∧
    mayOp (.person [adam, adamInTwo]) (ask "remove" "message") (personActor adam)
      (.remove (message groupDm "ben")) := by decide +kernel

example :
    mayPOp ben (ask "remove" "message") (.remove (message eng "helper" "bot")) ∧
    ¬ mayPOp ben (ask "remove" "message") (.remove (message eng "mia")) ∧
    ¬ mayPOp gina (ask "remove" "message") (.remove (message eng "helper" "bot")) := by decide +kernel

/-! ### Rules 39–43: Direct messages and group direct messages -/

/-- `ben`, who accepted a direct message invitation from `zed`. -/
def benWithZed : Account := { ben with contacts := ["zed"] }

/-- `mia` in two channels, one shared with `globex`, one with `initech`. -/
def miaPairs : Account := { mia with channels := ["c-ag", "c-ai"] }

/-- `xena` in the channel with `acme` and one with `initech`. -/
def xenaPairs : Account := { xena with channels := ["c-ag", "c-gi"] }

/-- `ivan` sharing a channel with each, and none with both. -/
def ivanPairs : Account := { ivan with channels := ["c-ai", "c-gi"] }

/-- `ivan`, also in the channel of `acme` and `globex`. -/
def ivanAll : Account := { ivan with channels := ["c-ag", "c-ai", "c-gi"] }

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

example :
    mayPOp gina (writing "c-eng") (.create (dmWith "dm" ben "c-eng")) ∧
    ¬ mayPOp gina (writing "c-eng") (.create (dmWith "dm" paula "c-eng")) ∧
    ¬ mayPOp gina (writing none) (.create (dmWith "dm" ben)) ∧
    ¬ mayPOp sam (writing "c-eng") (.create (dmWith "dm" olga "c-eng")) ∧
    mayPOp sam (writing "c-eng") (.create (dmWith "dm" ben "c-eng")) ∧
    ¬ mayPOp gina (writing "c-general") (.create (dmWith "dm" ben "c-general")) ∧
    ¬ mayPOp gina (writing "c-eng") (.create (dmWith "dm" ben)) ∧
    mayPOp ben (writing none) (.create (dmWith "dm" gina)) ∧
    ¬ mayPOp ben (writing none) (.create (dmWith "dm" gail)) ∧
    mayPOp ben (writing none)
      (.create (dmWith "dm" gail (changes := [("@workspace.enterprise", false)]))) := by decide +kernel

example :
    startsGroup ben [gina, olga] = true ∧
    startsGroup ben [gail] = false ∧
    startsGroup ben [paula, gina] = true ∧
    startsGroup gina [ben, olga] = true ∧
    startsGroup gina [ben, paula] = false ∧
    startsGroup sam [ben] = false ∧
    mayPOp ben (writing none) (.create (dmWith "dm" xena)) ∧
    ¬ mayPOp ben (writing none) (.create (dmWith "dm" zed)) ∧
    mayPOp benWithZed (writing none) (.create (dmWith "dm" zed)) ∧
    startsGroup ben [zed] = false ∧
    startsGroup benWithZed [zed] = false := by decide +kernel

example :
    startsGroup miaPairs [xenaPairs, ivanPairs] = false ∧
    startsGroup miaPairs [xenaPairs, ivanAll] = true ∧
    startsGroup ivanAll [miaPairs, xenaPairs] = true ∧
    startsGroup ivanPairs [miaPairs, xenaPairs] = false ∧
    startsGroup mia [ben, olga, paula] = true ∧
    ¬ mayPOp mia (writing "c-general")
      (.create (facts ({ id := "g-new", visibility := "groupDm" } : Channel).fields)) ∧
    answers [miaPairs, xenaPairs, ivanPairs] = answers [miaPairs, xenaPairs, ivanAll] ∧
    commonChannel [miaPairs, xenaPairs, ivanPairs] = false ∧
    commonChannel [miaPairs, xenaPairs, ivanAll] = true := by decide +kernel

/-! ### Rules 44–50: Slack Connect channels, invitations, and shared-channel apps (Covered) -/

/-- The connection of an organisation to `c-deal`, under the settings given. -/
def connection (organisation : Value) (changes : List (Key × Value) := []) : Query :=
  facts [("@channel", "c-deal"), ("@owner_org", "acme"), ("@connected_org", organisation)]
    changes

/-- `adam` in the shared channel. -/
def adamInDeal : Account := { adam with channels := ["c-deal"] }

/-- `ben`, managing the shared channel. -/
def benManagesDeal : Account := { ben with channels := ["c-deal"], managed := ["c-deal"] }

/-- An invitation request sent from an organisation, under the settings given. -/
def request (id organisation : Value) (changes : List (Key × Value) := []) : Query :=
  facts [("@id", id), ("@from_org", organisation)] changes

/-- The message of approving a request. -/
def approving : Query := ask "approve" "connectInvitation"

/-- The message of inviting a teammate, under a workspace of `globex` or `initech`. -/
def invitingTeammate (workspace : Value) : Query := ask "inviteTeammate" "channel" [] workspace

/-- An app's placement in `c-deal`, added by an organisation, under the workspace named. -/
def placement (organisation : Value) (workspace : Value := "w-acme") : Query :=
  facts (([("@id", "a2"), ("@channel", "c-deal"), ("@added_by", organisation)] :
    List (Key × Value)) ++ deal.record ++ deal.derived workspace)

example :
    mayPOp oona (ask "remove" "connection") (.remove (connection "globex")) ∧
    mayPOp adam (ask "remove" "connection") (.remove (connection "globex" standalone)) ∧
    ¬ mayPOp gus (ask "remove" "connection" [] "w-globex")
      (.remove (connection "initech" standalone)) ∧
    mayPOp gus (ask "remove" "connection" [] "w-globex")
      (.remove (connection "globex" standalone)) ∧
    ¬ mayPOp xena (ask "remove" "connection" [] "w-globex")
      (.remove (connection "globex" standalone)) ∧
    ¬ mayPOp adam (ask "remove" "connection") (.remove (connection "globex")) ∧
    ¬ mayPOp olga (ask "remove" "connection") (.remove (connection "globex")) ∧
    mayPOp oscar (ask "remove" "connection") (.remove (connection "initech")) ∧
    mayPOp benApprover (ask "remove" "connection") (.remove (connection "globex")) ∧
    mayPOp benApprover (ask "remove" "connection") (.remove (connection "globex" standalone)) ∧
    ¬ mayPOp ben (ask "remove" "connection") (.remove (connection "globex" standalone)) ∧
    ¬ mayPOp { gina with delegations := [.connectApprover] } (ask "remove" "connection")
      (.remove (connection "globex" standalone)) := by decide +kernel

example :
    mayP mia (ask "connectInvite" "channel") (channel deal) ∧
    ¬ mayP mia (ask "connectInvite" "channel")
      (channel deal [("@workspace.connect_invite_member", false)]) ∧
    ¬ mayP gina (ask "connectInvite" "channel") (channel eng) ∧
    ¬ mayP xena (ask "connectInvite" "channel" [] "w-globex")
      (channel deal (workspace := "w-globex")) ∧
    ¬ mayP mia (ask "connectInvite" "channel") (channel dealLocked) ∧
    mayP adamInDeal (ask "connectInvite" "channel") (channel dealLocked) ∧
    mayP benManagesDeal (ask "connectInvite" "channel") (channel dealLocked) ∧
    mayP adamInDeal (ask "restrictExternalInvites" "channel") (channel deal) ∧
    ¬ mayP mia (ask "restrictExternalInvites" "channel") (channel deal) := by decide +kernel

example :
    mayP benApprover approving (request "r1" "acme") ∧
    ¬ mayP ben approving (request "r1" "acme") ∧
    mayP adam approving (request "r1" "acme" standalone) ∧
    ¬ mayP adam approving (request "r2" "globex" standalone) ∧
    mayP oona approving (request "r1" "acme") ∧
    ¬ mayP adam approving (request "r1" "acme") ∧
    ¬ mayP oona approving (request "r2" "globex") ∧
    mayP xena (invitingTeammate "w-globex") (channel deal (workspace := "w-globex")) ∧
    ¬ mayP ivan (invitingTeammate "w-initech") (channel deal (workspace := "w-initech")) ∧
    ¬ mayP { xena with channels := [] } (invitingTeammate "w-globex")
      (channel deal (workspace := "w-globex")) ∧
    ¬ mayP gwen (invitingTeammate "w-globex") (channel deal (workspace := "w-globex")) ∧
    mayPOp xena (ask "remove" "channelApp" [] "w-globex")
      (.remove (placement "globex" "w-globex")) ∧
    ¬ mayPOp xena (ask "remove" "channelApp" [] "w-globex")
      (.remove (placement "acme" "w-globex")) ∧
    mayPOp mia (ask "remove" "channelApp") (.remove (placement "acme")) := by decide +kernel

/-! ### Rules 51–54: Installing, resolving, and using apps (Covered) -/

/-- The settings of a workspace with app approval on. -/
def approvalOfApps : List (Key × Value) := [("@workspace.app_approval", true)]

/-- An app the organisation has restricted, under the settings given. -/
def orgRestricted (changes : List (Key × Value) := []) : Query :=
  app "none" "restricted" (changes := changes)

/-- An app the organisation has approved. -/
def orgApproved : Query := app "approved" "approved"

/-- An approved app used by those its setting names. -/
def usedApp (use : Value) (id : Value := "a1") : Query := app "approved" (use := use) (id := id)

example :
    mayP ben (ask "install" "app") (app "none") ∧
    ¬ mayP ben (ask "install" "app") (app "none" (changes := approvalOfApps)) ∧
    mayP ben (ask "install" "app") (app "approved" (changes := approvalOfApps)) ∧
    mayP mia (ask "install" "app") (app "none" (changes := approvalOfApps)) ∧
    ¬ mayP olga (ask "install" "app") (app "restricted" (changes := approvalOfApps)) ∧
    ¬ mayP gina (ask "install" "app") (app "none") ∧
    ¬ mayP olga (ask "install" "app") (orgRestricted approvalOfApps) ∧
    ¬ mayP mia (ask "install" "app") (orgRestricted approvalOfApps) ∧
    ¬ mayP ben (ask "install" "app") orgRestricted ∧
    ¬ mayP ben (ask "install" "app") (app "restricted") ∧
    ¬ mayP ben (ask "install" "app")
      (facts [("@id", "a1"), ("@workspace", "w-acme"), ("@owner_org", "acme"),
        ("@approval", "none"), ("@use", "everyone")]) ∧
    ¬ mayP ben (ask "install" "app")
      (facts [("@id", "a1"), ("@workspace", "w-acme"), ("@owner_org", "acme"),
        ("@org_resolution", "none"), ("@use", "everyone")]) ∧
    mayP ben (ask "install" "app") (app "none" "approved") := by decide +kernel

example :
    mayP mia (ask "approve" "app") (app "none") ∧
    ¬ mayP ben (ask "approve" "app") (app "none") ∧
    ¬ mayP olga (ask "restrict" "app") orgApproved ∧
    ¬ mayP olga (ask "restrict" "app")
      (facts [("@id", "a1"), ("@workspace", "w-acme"), ("@approval", "none")]) ∧
    ¬ mayP { gina with delegations := [.appManager] } (ask "approve" "app") (app "none") ∧
    mayP oona (ask "orgRestrict" "app") (app "none") ∧
    mayP oscar (ask "orgApprove" "app") (app "none") ∧
    ¬ mayP olga (ask "orgApprove" "app") (app "none") := by decide +kernel

example :
    mayP ben (ask "use" "app") (usedApp "everyone") ∧
    mayP mia (ask "use" "app") (usedApp "listed") ∧
    ¬ mayP ben (ask "use" "app") (usedApp "listed") ∧
    ¬ mayP mia (ask "use" "app") (usedApp "listed" "a2") ∧
    ¬ mayP mia (ask "use" "app") (usedApp "none") ∧
    mayP gina (ask "use" "app") (usedApp "everyone") ∧
    ¬ mayP adamInTwo (ask "use" "app" [] "w-two") (usedApp "everyone") ∧
    ¬ mayP xena (ask "use" "app" [] "w-globex") (usedApp "everyone") := by decide +kernel

/-! ### Rules 55–58: Adding apps, bots, and user tokens -/

/-- Adding app `a1`. -/
def addingApp : Query := ask "addApp" "channel" [("app", "a1")]

/-- A channel, with the record of the app added to it and whether it is listed. -/
def appIn (c : Channel) (where_ : Value) (listed : Bool) : Query :=
  channel c [("@app.where", where_), ("%app_listed", .boolean listed)]

example :
    mayP mia addingApp (appIn eng "except" false) ∧
    ¬ mayP mia addingApp (appIn plans "except" true) ∧
    mayP mia addingApp (appIn eng "only" true) ∧
    ¬ mayP mia addingApp (appIn plans "only" false) ∧
    ¬ mayP ben addingApp (appIn design "all" false) ∧
    ¬ mayP mia addingApp (channel eng [("@app.where", "except")]) ∧
    ¬ mayP mia addingApp (channel eng [("@app.where", "only")]) ∧
    mayP mia addingApp (channel eng [("@app.where", "all")]) := by decide +kernel

example :
    may (.bot helper) (ask "load" "message") noActor (message eng "ben") ∧
    ¬ may (.bot helper) (ask "load" "message") noActor (message design "ben") ∧
    mayOp (.bot helper) (ask "create" "message") noActor (.create (message eng "helper" "bot")) ∧
    ¬ mayOp (.bot helper) (ask "create" "message") noActor
      (.create (message design "helper" "bot")) ∧
    mayOp (.bot herald) (ask "create" "message") noActor (.create (message design "herald" "bot")) ∧
    ¬ mayOp (.bot herald) (ask "create" "message") noActor
      (.create (message plans "herald" "bot")) ∧
    ¬ may (.bot herald) (ask "load" "message") noActor (message design "ben") ∧
    ¬ mayOp (.bot herald) (ask "create" "message") noActor
      (.create (message notices "herald" "bot")) ∧
    ¬ mayOp (.bot herald) (ask "create" "message") noActor
      (.create (message news "herald" "bot")) ∧
    ¬ mayOp (.bot herald) (ask "create" "message") noActor
      (.create (message theirs "herald" "bot")) ∧
    ¬ mayOp (.bot herald) (ask "create" "message") noActor (.create (message cx "herald" "bot")) ∧
    ¬ may (.bot herald) (ask "mention" "message" [("mention", "channel")]) noActor
      (message theirs "herald") := by decide +kernel

example :
    mayOp (.bot helper) (ask "remove" "message") noActor (.remove (message eng "helper" "bot")) ∧
    ¬ mayOp (.bot helper) (ask "remove" "message") noActor (.remove (message eng "ben")) ∧
    may (.userToken ben [.channelsHistory]) (ask "load" "message") (personActor ben)
      (message design "mia") ∧
    ¬ may (.userToken ben [.channelsHistory]) (ask "load" "message") (personActor ben)
      (message plans "mia") ∧
    ¬ may (.userToken mia [.channelsHistory]) (ask "load" "message") (personActor mia)
      (message plans "olga") ∧
    ¬ mayOp (.userToken ben [.channelsHistory]) (ask "create" "message") (personActor ben)
      (.create (message eng "ben")) := by decide +kernel

/-! ### Rules 59–65: Workflow tokens and workflows -/

/-- The workflow token of `relay`, run by `mia` from `c-plans`. -/
def workflow : Holder := .workflowToken relay mia ["c-plans"]

/-- A message read by a workflow token, with whether the token lives, and whether
its runner, if a guest, has expired. -/
def tokenRead (c : Channel) (author : Value) (live : Bool := true) (expired : Bool := false) :
    Query :=
  message c author (changes := [("%token_live", .boolean live), ("%expired", .boolean expired)])

/-- `relay`, run by `mia` from `c-eng`, with `c-plans` picked in its form. -/
def picked : Holder := .workflowToken relay mia ["c-eng", "c-plans"]

/-- The same, with `c-board`, which `mia` is not in, picked. -/
def pickedBoard : Holder := .workflowToken relay mia ["c-eng", "c-board"]

/-- A new workflow. The actor is not part of it. -/
def newWorkflow (_actor : Value) : Query := workflowEntity "wf-9" "everyone" "everyone"

/-- The workflow `mia` manages, which lists `ben` to use it (rule 64). The actor is
not part of it: the listing is a record of the person listed. -/
def wfOne (_actor : Value) : Query := workflowEntity "wf-1" "listed" "everyone"

/-- A workflow that lists `ben` both to use and to copy. The actor is not part of it. -/
def wfBoth (_actor : Value) : Query := workflowEntity "wf-4" "listed" "listed"

/-- A workflow of `acme` open to everyone. The actor is not part of it. -/
def wfOpen (_actor : Value) : Query := workflowEntity "wf-5" "everyone" "everyone"

/-- `gina`, a guest, listed to copy `wf-4`. -/
def ginaCopier : Account := { gina with workflowsToCopy := ["wf-4"] }

/-- The steps of a workflow with a step that creates a public channel, as the questions
they ask. -/
def channelMakerSteps : List (Query × Query) := [(ask "create" "channel", channel newPublic)]

example :
    may workflow (ask "load" "message") noActor (tokenRead eng "ben") ∧
    ¬ may workflow (ask "load" "message") noActor (tokenRead eng "ben" false) ∧
    ¬ may workflow (ask "load" "message") noActor (message eng "ben") ∧
    may workflow (ask "load" "message") noActor (tokenRead plans "olga") ∧
    ¬ may (.workflowToken relay ben ["c-plans"]) (ask "load" "message") noActor
      (tokenRead plans "olga") ∧
    ¬ may (.workflowToken relay mia ["c-eng"]) (ask "load" "message") noActor
      (tokenRead plans "olga") ∧
    ¬ may (.workflowToken helper mia ["c-plans"]) (ask "load" "message") noActor
      (tokenRead plans "olga") ∧
    ¬ mayOp workflow (ask "create" "message") noActor
      (.create (message plans "relay" "bot" [("%token_live", true)])) ∧
    may (.workflowToken relay gina ["c-plans"]) (ask "load" "message") noActor
      (tokenRead plans "olga") ∧
    ¬ may (.workflowToken relay gina ["c-plans"]) (ask "load" "message") noActor
      (tokenRead plans "olga" (expired := true)) ∧
    ¬ may (.workflowToken relay gina ["c-plans"]) (ask "load" "message") noActor
      (queryOf (([("%token_live", true), ("@author", "olga"), ("@author_kind", "person"),
        ("@channel", "c-plans")] : List (Key × Value)) ++ plans.record ++
        plans.derived "w-acme" ++ testedMarks)) ∧
    may picked (ask "load" "message") noActor (tokenRead plans "olga") ∧
    ¬ may pickedBoard (ask "load" "message") noActor (tokenRead board "olga") := by decide +kernel

example :
    mayPOp ben (ask "create" "workflow") (.create (newWorkflow "ben")) ∧
    ¬ mayPOp gina (ask "create" "workflow") (.create (newWorkflow "gina")) ∧
    mayPOp mia (ask "update" "workflow") (.update (wfOne "mia") (wfOne "mia")) ∧
    ¬ mayPOp ben (ask "update" "workflow") (.update (wfOne "ben") (wfOne "ben")) ∧
    mayP mia (ask "changePermissions" "workflow") (wfOne "mia") ∧
    ¬ mayPOp mia (ask "update" "workflow")
      (.update (wfOne "mia") (facts [("@id", "wf-1"), ("@owner_org", "globex"),
        ("@use", "everyone"), ("@copy", "everyone")])) ∧
    mayP ben (ask "run" "workflow") (wfOne "ben") ∧
    ¬ mayP olga (ask "run" "workflow") (wfOne "olga") ∧
    mayP olga (ask "copy" "workflow") (wfOne "olga") ∧
    ¬ mayP olga (ask "copy" "workflow") (workflowEntity "wf-2" "everyone" "listed") ∧
    mayP ben (ask "copy" "workflow") (workflowEntity "wf-2" "everyone" "listed") := by decide +kernel

example :
    ¬ mayP ben (ask "copy" "workflow") (workflowEntity "wf-1" "listed" "listed") ∧
    ¬ mayP ben (ask "run" "workflow") (workflowEntity "wf-6" "listed" "listed") ∧
    ¬ mayP ginaCopier (ask "copy" "workflow") (wfBoth "gina") ∧
    mayP ben (ask "copy" "workflow") (wfBoth "ben") ∧
    mayP ben (ask "run" "workflow") (wfBoth "ben") ∧
    mayP adamInTwo (ask "run" "workflow" [] "w-two") (wfOpen "adam") ∧
    ¬ mayP xena (ask "run" "workflow" [] "w-globex") (wfOpen "xena") ∧
    ¬ mayP xena (ask "copy" "workflow" [] "w-globex") (wfOpen "xena") ∧
    mayP gina (ask "run" "workflow") (wfOpen "gina") ∧
    ¬ mayP gina (ask "copy" "workflow") (wfOpen "gina") ∧
    runs (.person [ben]) (personActor ben) (wfOpen "ben") channelMakerSteps = true ∧
    runs (.person [gina]) (personActor gina) (wfOpen "gina") channelMakerSteps = false ∧
    runs (.person [gina]) (personActor gina) (wfOpen "gina") [] = true := by decide +kernel

/-! ### Rules 66–69: Organisation policy locks, org deactivation, and org roles (Covered) -/

/-- The organisation's setting of `@channel`. -/
def orgMentionSetting : Query := facts [("@id", "orgMentionChannel"), ("@owner_org", "acme")]

/-- The workspace's setting of `@channel`, under the settings given. -/
def mentionSetting (changes : List (Key × Value) := []) : Query :=
  facts [("@id", "mentionChannel"), ("@workspace", "w-acme")] changes

example :
    mayP ben mentioning (message eng "ben" (changes := [("@org.mention_channel_locked", true),
      ("@org.mention_channel_member", true), ("@workspace.mention_channel_member", false)])) ∧
    ¬ mayP ben mentioning (message eng "ben" (changes := [("@org.mention_channel_locked", true),
      ("@workspace.mention_channel_member", true)])) ∧
    mayP ben mentioning (message eng "ben" (changes := [("@org.mention_channel_locked", false),
      ("@workspace.mention_channel_member", true)])) ∧
    mayP oscar (ask "changeSetting" "setting") orgMentionSetting ∧
    ¬ mayP olga (ask "changeSetting" "setting") orgMentionSetting ∧
    ¬ mayP ben mentioning
      (queryOf (([("@author", "ben"), ("@author_kind", "person"), ("@channel", "c-eng")] :
        List (Key × Value)) ++ eng.record ++ eng.derived "w-acme" ++ workspaceDefaults ++
        ([("@workspace.", true)] : List (Key × Value)) ++ testedMarks)) ∧
    mayP olga (ask "changeSetting" "setting") mentionSetting ∧
    ¬ mayP olga (ask "changeSetting" "setting")
      (mentionSetting [("@org.mention_channel_locked", true)]) ∧
    ¬ mayP ben (ask "changeSetting" "setting") mentionSetting := by decide +kernel

example :
    mayP oscar (ask "deactivate" "account") (account "owner") ∧
    ¬ mayP oscar (ask "deactivate" "account") (account "member" "orgAdmin") ∧
    mayP opal (ask "deactivate" "account") (account "member" "orgAdmin") ∧
    ¬ mayP olga (ask "deactivate" "account") (account "member") ∧
    ¬ mayP opal (ask "deactivate" "account") (account "primaryOwner") ∧
    ¬ mayP paula (ask "deactivate" "account")
      (facts [("@id", "x"), ("@role", "member"), ("@workspace", "w-acme")] standalone) := by decide +kernel

example :
    mayP oona (ask "changeOrgRole" "account" [("new_org_role", "orgAdmin")]) (account "member") ∧
    ¬ mayP oona (ask "changeOrgRole" "account" [("new_org_role", "orgOwner")]) (account "member") ∧
    mayP oscar (ask "changeOrgRole" "account" [("new_org_role", "none")])
      (account "member" "orgAdmin") ∧
    ¬ mayP oscar (ask "changeOrgRole" "account" [("new_org_role", "orgAdmin")])
      (account "member" "orgOwner") ∧
    mayP opal (ask "changeOrgRole" "account" [("new_org_role", "orgAdmin")])
      (account "member" "orgOwner") ∧
    mayP oona (ask "changeRole" "account" [("new_role", "admin")]) (account "member") ∧
    mayP oona (ask "changeRole" "account" [("new_role", "member")]) (account "owner") ∧
    ¬ mayP oona (ask "changeRole" "account" [("new_role", "admin")]) (account "primaryOwner") ∧
    ¬ mayP ben (ask "changeOrgRole" "account" [("new_org_role", "orgAdmin")]) (account "member") :=
  by decide +kernel

/-! ### Rules 70–71: Direct messages outside channels and converting group DMs (Covered) -/

/-- `gina` in a group direct message. -/
def ginaInGroup : Account := { gina with channels := ["c-eng", "g-mbg"] }

example :
    ¬ mayPOp adam (ask "remove" "channel") (.remove (channel groupDm)) ∧
    ¬ mayP adam (ask "archive" "channel") (channel groupDm) ∧
    ¬ mayP adam (ask "setPosting" "channel") (channel groupDm) ∧
    ¬ mayP adam (ask "assignManager" "channel") (channel groupDm) ∧
    ¬ mayPOp adam (ask "create" "membership") (.create (membership groupDm "member")) ∧
    mayP adam (ask "archive" "channel") (channel eng) ∧
    ¬ mayP adam (ask "archive" "channel")
      (facts (groupDm.fields.erase ("@visibility", "groupDm") ++ groupDm.derived "w-acme")) ∧
    ¬ mayPOp adam (ask "create" "membership")
      (.create (facts (([("@channel", "g-mbg")] : List (Key × Value)) ++
        groupDm.record.erase ("@channel.visibility", "groupDm") ++
        ([("@member.", true), ("@member.role", "member"), ("@member.guest_channel", "none")] :
          List (Key × Value)) ++ groupDm.derived "w-acme"))) ∧
    ¬ mayP mia (ask "archive" "channel") (channel dmMiaBen) ∧
    ¬ mayPOp mia (ask "create" "membership") (.create (membership dmMiaBen "member")) := by decide +kernel

example :
    mayP ben (ask "rename" "channel") (channel groupDm) ∧
    ¬ mayP olga (ask "rename" "channel") (channel groupDm) ∧
    ¬ mayP ben (ask "rename" "channel") (channel dmMiaBen) ∧
    mayP ginaInGroup (ask "rename" "channel") (channel groupDm) ∧
    mayP ben (ask "convertToPrivate" "channel") (channel groupDm) ∧
    ¬ mayP olga (ask "convertToPrivate" "channel") (channel groupDm) ∧
    mayP ginaInGroup (ask "convertToPrivate" "channel") (channel groupDm) ∧
    ¬ mayP { sam with channels := ["c-eng", "g-mbg"] } (ask "convertToPrivate" "channel")
      (channel groupDm) ∧
    ¬ mayP ben (ask "convertToPrivate" "channel")
      (channel groupDm [("@workspace.convert_group_dm_member", false)]) ∧
    mayP adam (ask "convertToPrivate" "channel")
      (channel groupDm [("@workspace.convert_group_dm_member", false)]) ∧
    ¬ mayP ben (ask "convertToPrivate" "channel") (channel dmMiaBen) := by decide +kernel

/-! ## Records left out -/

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

example :
    mayPOp ben (ask "create" "message") (.create (message eng "ben")) ∧
    leftOut (gather (ask "create" "message") (personActor ben) benPostUnpassed)
      "@channel.archived" = true ∧
    excludedAround (ask "create" "message") (personActor ben) benPostUnpassed ∧
    ¬ mayPOp ben (ask "create" "message") (.create benPostUnpassed) ∧
    leftOut (gather (ask "create" "message") (personActor ben) benPostEmpty)
      "@channel.archived" = false ∧
    ¬ excludedAround (ask "create" "message") (personActor ben) benPostEmpty ∧
    ¬ mayPOp ben (ask "create" "message") (.create benPostEmpty) ∧
    ¬ ((Policy.grant [[]]).excluding globalExclusions).AllowsEntity
      (ask "create" "message") (personActor ben) benPostUnpassed ∧
    ((Policy.grant [[]]).excluding globalExclusions).AllowsEntity
      (ask "create" "message") (personActor ben) benPostEmpty := by decide +kernel

example :
    leftOut (gather addingApp (personActor mia)
      (queryOf (eng.fields ++ eng.derived "w-acme" ++ standingWithout "@app."))) "@app.where" =
        true ∧
    ¬ mayP mia addingApp
      (queryOf (eng.fields ++ eng.derived "w-acme" ++ standingWithout "@app.")) ∧
    mayP mia addingApp (channel eng [("@app.where", "all")]) ∧
    ¬ ((Policy.grant [[]]).excluding
      [[("cmd", "addApp"), ("@app.where", "except"), ("%app_listed", true)]]).AllowsEntity
      addingApp (personActor mia)
      (queryOf (eng.fields ++ eng.derived "w-acme" ++ standingWithout "@app.")) ∧
    ((Policy.grant [[]]).excluding
      [[("cmd", "addApp"), ("@app.where", "except"), ("%app_listed", true)]]).AllowsEntity
      addingApp (personActor mia) (queryOf (eng.fields ++ eng.derived "w-acme" ++ standing)) ∧
    leftOut (gather (ask "create" "message") (personActor ben) benPostUnpassed)
      "@author" = false ∧
    leftOut (gather (ask "create" "message") (personActor ben) benPostUnpassed)
      "@actor.id" = false := by decide +kernel

example : ((Policy.grant [[]]).excluding globalExclusions).Definable ∧
    ((Policy.grant [[]]).excluding
      [[("cmd", "addApp"), ("@app.where", "except"), ("%app_listed", true)]]).Definable := by
  decide +kernel

/-! ## The names -/

/-- Names, each with a value, for a check of the names alone: the values are not read. -/
def named (names : List String) : List (String × Value) :=
  names.map fun name => (name, .boolean true)

-- The seven `WellNamed` conditions hold of every name the analysis passes, taken together.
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
      "peer_in_channel", "peer_in_workspace", "token_live"]) := by decide +kernel

example :
    checkNames [("id", "ben")]
      [("author", "mia"), ("author_kind", "person"), ("channel", "c-eng")]
      ((["workspace", "org", "channel", "app", "member", "peer"] : List String).map
        fun record => (record, ([] : List (String × Value)))) [] = .ok () ∧
    (policyOf (.person [ben])).check (ask "load" "message") [] [("id", "ben")]
      [("author", "mia"), ("author_kind", "person"), ("channel", "c-eng")]
      [("workspace", []), ("org", []),
        ("channel", [("visibility", "public"), ("general", false), ("archived", false)]),
        ("app", [])] [] = .ok true ∧
    (policyOf (.person [ben])).check (ask "load" "message") [] [("id", "ben")]
      [("author", "mia"), ("author_kind", "person"), ("channel", "c-eng")]
      [("channel", [("visibility", "public"), ("general", false), ("archived", false)]),
        ("actor", [("id", "mia")])] [] = .error .actor := by decide +kernel

/-! ## The records every check passes and definable policies -/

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

private theorem mem_exclusions_of_mem_clauses {policy : Policy} {clause : Permission × Permission}
    {pattern : Pattern} (hc : clause ∈ policy.clauses) (hp : pattern ∈ clause.2) :
    pattern ∈ policy.exclusions := by
  induction policy generalizing clause with
  | grant _ =>
    simp [Policy.clauses] at hc
    rcases hc with rfl
    exact nomatch hp
  | union first second ih1 ih2 =>
    simp only [Policy.clauses, List.mem_append] at hc
    simp only [Policy.exclusions, List.mem_append]
    rcases hc with h | h
    · exact .inl (ih1 h hp)
    · exact .inr (ih2 h hp)
  | excluding base excluded ih =>
    simp only [Policy.clauses, List.mem_map] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    simp only [List.mem_append] at hp
    simp only [Policy.exclusions, List.mem_append]
    rcases hp with h | h
    · exact .inl (ih hc h)
    · exact .inr h

private theorem mem_exclusions_merge {policies : List Policy} {pattern : Pattern}
    (hp : pattern ∈ (Policy.merge policies).exclusions) :
    ∃ p ∈ policies, pattern ∈ p.exclusions := by
  induction policies with
  | nil => simp [Policy.merge, Policy.exclusions] at hp
  | cons head tail ih =>
    simp only [Policy.merge, List.foldr_cons, Policy.exclusions, List.mem_append] at hp
    rcases hp with h | h
    · exact ⟨head, List.mem_cons_self, h⟩
    · obtain ⟨p, hp, hex⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hex⟩

private theorem mem_exclusions_both {first second : Policy} {pattern : Pattern}
    (hp : pattern ∈ (Policy.both first second).exclusions) :
    pattern ∈ first.exclusions ∨ pattern ∈ second.exclusions := by
  obtain ⟨part, hpart, hex⟩ := mem_exclusions_merge hp
  obtain ⟨left, hleft, hmem⟩ := List.mem_flatMap.mp hpart
  obtain ⟨right, hright, hsome⟩ := List.mem_filterMap.mp hmem
  obtain ⟨_, rfl⟩ := Policy.bothClause_eq_some_iff.mp hsome
  simp only [Policy.exclusions, List.nil_append, List.mem_append] at hex
  rcases hex with h | h
  · exact .inl (mem_exclusions_of_mem_clauses hleft h)
  · exact .inr (mem_exclusions_of_mem_clauses hright h)

private abbrev appExceptPattern : Pattern :=
  [("cmd", "addApp"), ("@app.where", "except"), ("%app_listed", true)]

private theorem mem_exclusions_accountPolicy {a : Account} {pattern : Pattern}
    (hp : pattern ∈ (accountPolicy a).exclusions) :
    pattern = appExceptPattern := by
  unfold accountPolicy at hp
  have hbase : ∀ pat ∈ (match a.status with
      | .deactivated => Policy.grant []
      | .invited => Policy.grant (a.invitations.map fun invitation =>
          acting a.workspace "accept" "invitation"
            [("@id", invitation), ("%invitation_live", true)])
      | .active => activePolicy a).exclusions,
      pat = appExceptPattern := by
    intro pat hpat
    cases hst : a.status <;> simp [hst, Policy.exclusions] at hpat
    unfold activePolicy at hpat
    dsimp only at hpat
    obtain ⟨p, hp, hex⟩ := mem_exclusions_merge hpat
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [Policy.exclusions] at hex
    · rcases List.mem_cons.mp hp with rfl | hp
      · simp [mentionPolicy, Policy.exclusions] at hex
      · rcases List.mem_singleton.mp hp with rfl
        simp [appPlacementPolicy, Policy.exclusions] at hex
        exact hex
  dsimp only at hp
  split at hp
  · rcases mem_exclusions_both hp with h | h
    · exact hbase _ h
    · simp [Policy.exclusions] at h
  · exact hbase _ hp

private theorem mem_exclusions_corePolicy {holder : Holder} {pattern : Pattern}
    (hp : pattern ∈ (corePolicy holder).exclusions) :
    pattern = appExceptPattern := by
  cases holder with
  | person accounts =>
    unfold corePolicy Policy.ofRoles at hp
    obtain ⟨p, hp, hex⟩ := mem_exclusions_merge hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    exact mem_exclusions_accountPolicy hex
  | bot _ => simp [corePolicy, botPolicy, Policy.exclusions] at hp
  | userToken a scopes =>
    unfold corePolicy at hp
    rcases mem_exclusions_both hp with h | h
    · exact mem_exclusions_accountPolicy h
    · simp [Policy.exclusions] at h
  | workflowToken _ _ _ =>
    unfold corePolicy at hp
    rcases mem_exclusions_both hp with h | h <;> simp [Policy.exclusions] at h

/-- **Every check passes every record an exclusion tests**, for every holder. -/
theorem excludedRecords_mem_testedRecords_all (holder : Holder) :
    ∀ record ∈ (policyOf holder).excludedRecords, record ∈ testedRecords := by
  have hglobal : ∀ record ∈ ((Policy.grant []).excluding globalExclusions).excludedRecords,
      record ∈ testedRecords := by
    decide +kernel
  have hcmd : recordOf "cmd" = none := by decide
  have happ : recordOf "@app.where" = some "app" := by decide
  have hder : recordOf "%app_listed" = none := by decide
  intro record hrec
  simp only [Policy.excludedRecords, List.mem_filter, List.mem_flatMap, List.mem_filterMap,
    bne_iff_ne, ne_eq] at hrec
  obtain ⟨⟨pattern, hpat, pair, hpair, hro⟩, hne⟩ := hrec
  simp only [policyOf, Policy.exclusions, List.mem_append] at hpat
  rcases hpat with hcore | hglob
  · have hpat := mem_exclusions_corePolicy hcore
    subst hpat
    simp only [appExceptPattern, List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · rw [hcmd] at hro; cases hro
    · rw [happ] at hro; cases hro; decide
    · rw [hder] at hro; cases hro
  · apply hglobal record
    simp only [Policy.excludedRecords, Policy.exclusions, List.nil_append, List.mem_filter,
      List.mem_flatMap, List.mem_filterMap, bne_iff_ne, ne_eq]
    exact ⟨⟨pattern, hglob, pair, hpair, hro⟩, hne⟩

/-- **Every check passes every record an exclusion tests.** For each holder
the analysis builds, each record of `Policy.excludedRecords` of its policy is
one of `testedRecords`. -/
theorem excludedRecords_mem_testedRecords :
    ∀ holder ∈ holders, ∀ record ∈ (policyOf holder).excludedRecords,
      record ∈ testedRecords :=
  fun holder _ => excludedRecords_mem_testedRecords_all holder

private def KeysOk (ks : List Key) : Prop :=
  (∀ k ∈ ks, isPolicyKey k = true) ∧ ks.Nodup

private instance (ks : List Key) : Decidable (KeysOk ks) :=
  inferInstanceAs (Decidable ((∀ k ∈ ks, isPolicyKey k = true) ∧ ks.Nodup))

private def PermOk (perm : Permission) : Prop :=
  ∀ p ∈ perm, KeysOk (Pattern.keys p)

private theorem keys_acting (ws cmd name : Value) (rest : Pattern) :
    Pattern.keys (acting ws cmd name rest) =
      "cmd" :: "name" :: "workspace" :: rest.map Prod.fst ++
        ((guardKeys cmd name).filter fun key => !(rest.map Prod.fst).any (· == key)) := by
  simp [acting, Pattern.keys, List.any_map, Function.comp_def]

local macro "ok_keys" : tactic =>
  `(tactic| (
    try simp only [keys_acting]
    simp only [Pattern.keys, List.map_cons, List.map_nil, List.map_append,
      List.append_assoc, List.cons_append, List.nil_append]
    decide +kernel))

private theorem definable_grant_iff {perm : Permission} :
    (Policy.grant perm).Definable ↔ PermOk perm := by
  constructor
  · intro ⟨hwf, hnd⟩ p hp
    exact ⟨fun k hk => hwf k (List.mem_flatMap.mpr ⟨p, hp, hk⟩), hnd p hp⟩
  · intro h
    refine ⟨fun k hk => ?_, fun p hp => (h p hp).2⟩
    obtain ⟨p, hp, hk⟩ := List.mem_flatMap.mp hk
    exact (h p hp).1 k hk

private theorem definable_union {a b : Policy} (ha : a.Definable) (hb : b.Definable) :
    (a.union b).Definable := by
  refine ⟨fun k hk => ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, hk⟩ := List.mem_flatMap.mp hk
    rcases List.mem_append.mp hp with hp | hp
    · exact ha.1 k (List.mem_flatMap.mpr ⟨p, hp, hk⟩)
    · exact hb.1 k (List.mem_flatMap.mpr ⟨p, hp, hk⟩)
  · rcases List.mem_append.mp hp with hp | hp
    · exact ha.2 p hp
    · exact hb.2 p hp

private theorem definable_excluding {base : Policy} {excl : Permission}
    (hb : base.Definable) (he : PermOk excl) : (base.excluding excl).Definable := by
  refine ⟨fun k hk => ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, hk⟩ := List.mem_flatMap.mp hk
    rcases List.mem_append.mp hp with hp | hp
    · exact hb.1 k (List.mem_flatMap.mpr ⟨p, hp, hk⟩)
    · exact (he p hp).1 k hk
  · rcases List.mem_append.mp hp with hp | hp
    · exact hb.2 p hp
    · exact (he p hp).2

private theorem permOk_nil : PermOk [] := fun _ h => nomatch h

private theorem permOk_cons {p : Pattern} {ps : Permission}
    (hp : KeysOk (Pattern.keys p)) (hps : PermOk ps) : PermOk (p :: ps) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact hps q hq

private theorem permOk_append {a b : Permission} (ha : PermOk a) (hb : PermOk b) :
    PermOk (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ha p hp
  · exact hb p hp

private theorem permOk_map {α : Type} {xs : List α} {f : α → Pattern}
    (h : ∀ x ∈ xs, KeysOk (Pattern.keys (f x))) : PermOk (xs.map f) := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact h x hx

private theorem permOk_flatMap {α : Type} {xs : List α} {f : α → Permission}
    (h : ∀ x ∈ xs, PermOk (f x)) : PermOk (xs.flatMap f) := by
  intro p hp
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hp
  exact h x hx p hp

private theorem permOk_both {a b : Permission} (ha : PermOk a) (hb : PermOk b) :
    PermOk (Permission.both a b) := by
  intro p hp
  refine ⟨fun k hk => ?_, Permission.nodup_keys_both (fun q hq => (ha q hq).2) p hp⟩
  rcases Permission.keys_both_subset (List.mem_flatMap.mpr ⟨p, hp, hk⟩) with hin | hin
  · obtain ⟨q, hq, hk⟩ := List.mem_flatMap.mp hin
    exact (ha q hq).1 k hk
  · obtain ⟨q, hq, hk⟩ := List.mem_flatMap.mp hin
    exact (hb q hq).1 k hk

private theorem permOk_ite {c : Prop} [Decidable c] {a b : Permission}
    (ha : c → PermOk a) (hb : ¬ c → PermOk b) : PermOk (if c then a else b) := by
  by_cases hc : c
  · simp [hc, ha hc]
  · simp [hc, hb hc]

private theorem isPolicyKey_settingKey (s : Setting) (rt : RoleType) :
    isPolicyKey (settingKey s rt) = true := by
  cases s <;> cases rt <;> decide +kernel

private theorem recordOf_settingKey (s : Setting) (rt : RoleType) :
    recordOf (settingKey s rt) = some "workspace" ∨ recordOf (settingKey s rt) = some "org" := by
  cases s <;> cases rt <;> decide +kernel

private theorem settingKey_not_mem_of_forall {s : Setting} {rt : RoleType} {ks : List Key}
    (h : ∀ k ∈ ks, recordOf k ≠ some "workspace" ∧ recordOf k ≠ some "org") :
    settingKey s rt ∉ ks := by
  intro hmem
  have ⟨h1, h2⟩ := h _ hmem
  rcases recordOf_settingKey s rt with hr | hr
  · exact h1 hr
  · exact h2 hr

private theorem permOk_bySetting {s : Setting} {types : List RoleType} {p : Pattern}
    (hp : KeysOk (Pattern.keys p))
    (hno : ∀ k ∈ Pattern.keys p, recordOf k ≠ some "workspace" ∧ recordOf k ≠ some "org") :
    PermOk (bySetting s types p) := by
  apply permOk_map
  intro rt _
  simp only [Pattern.keys, List.map_append, List.map_cons, List.map_nil]
  refine ⟨fun k hkm => ?_,
    List.nodup_append.mpr ⟨hp.2, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun k hkm k' hkm' heq => ?_⟩⟩
  · rcases List.mem_append.mp hkm with hkm | hkm
    · exact hp.1 k hkm
    · rcases List.mem_singleton.mp hkm with rfl
      exact isPolicyKey_settingKey s rt
  · rcases List.mem_singleton.mp hkm' with rfl
    subst heq
    exact settingKey_not_mem_of_forall hno hkm

private theorem permOk_installing (ws : Value) (approval : List (Key × Value))
    (h : ∀ res : Value, KeysOk (Pattern.keys (acting ws "install" "app"
          ([("@workspace", ws)] ++ approval ++ [("@org_resolution", res)])))) :
    PermOk (installing ws approval) :=
  permOk_map fun res _ => h res

private theorem permOk_connectManagement (ws org : Value) (more : List (Key × Value))
    (h1 : KeysOk (Pattern.keys (acting ws "remove" "connection" (("@owner_org", org) :: more))))
    (h2 : KeysOk (Pattern.keys (acting ws "remove" "connection" (("@connected_org", org) :: more))))
    (h3 : KeysOk (Pattern.keys (acting ws "approve" "connectInvitation" (("@from_org", org) :: more)))) :
    PermOk (connectManagement ws org more) :=
  permOk_cons h1 (permOk_cons h2 (permOk_cons h3 permOk_nil))

private theorem permOk_channelsAsEntity (cs : List Value) : PermOk (channelsAsEntity cs) :=
  permOk_map fun _ _ => by ok_keys

private theorem permOk_channelsAsLink (cs : List Value) : PermOk (channelsAsLink cs) :=
  permOk_map fun _ _ => by ok_keys

private theorem permOk_messageReach (a : Account) : PermOk (messageReach a) :=
  permOk_cons (by ok_keys) (permOk_channelsAsLink _)

private theorem permOk_rolePatterns (a : Account) : PermOk (rolePatterns a) := by
  unfold rolePatterns
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ => permOk_cons (by ok_keys) permOk_nil)
  refine permOk_append ?_ (permOk_cons (by ok_keys) permOk_nil)
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ => permOk_cons (by ok_keys) permOk_nil)
  refine permOk_append ?_ (permOk_cons (by ok_keys) permOk_nil)
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_installing _ _ fun _ => by ok_keys) fun _ => permOk_nil)
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ =>
    permOk_append (permOk_append (permOk_installing _ _ fun _ => by ok_keys)
      (permOk_installing _ _ fun _ => by ok_keys)) (permOk_installing _ _ fun _ => by ok_keys))
  refine permOk_append ?_ (permOk_ite
    (fun _ => permOk_connectManagement _ _ _ (by ok_keys) (by ok_keys) (by ok_keys))
    fun _ => permOk_nil)
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ => permOk_cons (by ok_keys) permOk_nil)
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ => permOk_flatMap fun _ _ =>
    permOk_append (permOk_append (permOk_append
      (permOk_cons (by ok_keys) permOk_nil)
      (permOk_map fun _ _ => by ok_keys))
      (permOk_map fun _ _ => by ok_keys))
      (permOk_map fun _ _ => by ok_keys))
  refine permOk_append ?_ (permOk_both (permOk_append (permOk_append
      (permOk_bySetting (by ok_keys) (by ok_keys))
      (permOk_cons (by ok_keys) permOk_nil))
      (permOk_bySetting (by ok_keys) (by ok_keys)))
    (permOk_messageReach a))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ =>
    permOk_flatMap fun _ _ => permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ =>
    permOk_cons (by ok_keys) (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil)))
  refine permOk_append ?_ (permOk_ite
    (fun _ => permOk_cons (by ok_keys) (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil)))
    fun _ => permOk_ite (fun _ => permOk_cons (by ok_keys) permOk_nil) fun _ => permOk_nil)
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_map fun added hadded => by
      simp [addable, fullRoles] at hadded
      rcases hadded with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals ok_keys)
    fun _ => permOk_nil)
  refine permOk_append ?_ (permOk_flatMap fun _ _ =>
    permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil))
  refine permOk_append ?_ (permOk_map fun c hc => by
    cases hrole : a.role <;> simp [roleChanges, roleChanges.primaryChanges,
      roleChanges.ownerChanges, roleChanges.adminChanges, hrole] at hc
    all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals ok_keys)
  exact permOk_ite (fun _ => permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil))
    fun _ => permOk_nil

private theorem permOk_membershipPatterns (a : Account) (c : Value) :
    PermOk (membershipPatterns a c) := by
  unfold membershipPatterns
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ => permOk_cons (by ok_keys) permOk_nil)
  refine permOk_append ?_ (permOk_ite
    (fun _ => permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil))
    fun _ => permOk_ite (fun _ => permOk_cons (by ok_keys) permOk_nil) fun _ => permOk_nil)
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ =>
    permOk_append (permOk_map fun _ _ => by ok_keys) (permOk_cons (by ok_keys) permOk_nil))
  refine permOk_append ?_ (permOk_map fun _ _ => by ok_keys)
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_append
      (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil)))
      (permOk_map fun _ _ => by ok_keys))
    fun _ => permOk_nil)
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_map fun added hadded => by
      simp [addable, fullRoles] at hadded
      rcases hadded with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals ok_keys)
    fun _ => permOk_ite (fun _ => permOk_append (permOk_map fun _ _ => by ok_keys)
      (permOk_cons (by ok_keys) permOk_nil))
      fun _ => permOk_ite (fun _ => permOk_map fun _ _ => by ok_keys) fun _ => permOk_nil)
  refine permOk_append ?_ (permOk_ite
    (fun _ => permOk_ite (fun _ => permOk_cons (by ok_keys) permOk_nil) fun _ => permOk_nil)
    fun _ => permOk_cons (by ok_keys) permOk_nil)
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_cons (by ok_keys) permOk_nil) fun _ => permOk_nil)
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  exact permOk_cons (by ok_keys) (permOk_cons (by ok_keys)
    (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil)))

private theorem permOk_managerPatterns (a : Account) (c : Value) :
    PermOk (managerPatterns a c) := by
  unfold managerPatterns
  refine permOk_append ?_ (permOk_bySetting (by ok_keys) (by ok_keys))
  refine permOk_append ?_ (permOk_both (permOk_cons (by ok_keys) permOk_nil)
    (permOk_bySetting (by ok_keys) (by ok_keys)))
  refine permOk_append ?_ (permOk_map fun _ _ => by ok_keys)
  exact permOk_cons (by ok_keys) (permOk_cons (by ok_keys) (permOk_cons (by ok_keys)
    (permOk_cons (by ok_keys) (permOk_cons (by ok_keys)
      (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil))))))

private theorem permOk_listingPatterns (a : Account) : PermOk (listingPatterns a) := by
  unfold listingPatterns
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ => permOk_map fun _ _ => by ok_keys)
  exact permOk_append (permOk_map fun _ _ => by ok_keys) (permOk_map fun _ _ => by ok_keys)

private theorem permOk_orgRolePatterns (ws org : Value) (r : OrgRole) :
    PermOk (orgRolePatterns ws org r) := by
  have horg : PermOk (orgRolePatterns.orgPatterns ws r ("@owner_org", org)) := by
    unfold orgRolePatterns.orgPatterns
    refine permOk_append ?_ (permOk_flatMap fun _ _ => permOk_bySetting (by ok_keys) (by ok_keys))
    refine permOk_append ?_ (permOk_connectManagement _ _ _ (by ok_keys) (by ok_keys) (by ok_keys))
    refine permOk_append ?_ (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil))
    refine permOk_append ?_ (permOk_map fun c hc => by
      cases r <;> simp [orgRoleChanges, orgRoleChanges.ownerChanges,
        orgRoleChanges.adminChanges] at hc
      all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals ok_keys)
    refine permOk_append ?_ (permOk_map fun c hc => by
      simp [administrativeChanges] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals ok_keys)
    exact permOk_append (permOk_map fun _ _ => by ok_keys) (permOk_map fun _ _ => by ok_keys)
  have hset : PermOk (orgRolePatterns.setting ws ("@owner_org", org)) :=
    permOk_cons (by ok_keys) permOk_nil
  cases r with
  | none => exact permOk_nil
  | orgAdmin => exact horg
  | orgOwner => exact permOk_append horg hset
  | orgPrimaryOwner =>
    exact permOk_append (permOk_append horg hset)
      (permOk_flatMap fun _ _ => permOk_map fun _ _ => by ok_keys)

private theorem definable_mentionPolicy (a : Account) : (mentionPolicy a).Definable := by
  unfold mentionPolicy
  apply definable_grant_iff.mpr
  refine permOk_append ?_ (permOk_ite (fun _ => permOk_cons (by ok_keys) permOk_nil) fun _ => permOk_nil)
  apply permOk_both _ (permOk_messageReach a)
  apply permOk_append
  · apply permOk_flatMap; intro rt _
    apply permOk_map; intro sz hsz
    cases rt <;> simp [RoleType.isAdmin] at hsz
    all_goals (first | subst hsz | rcases hsz with rfl | rfl)
    all_goals ok_keys
  · apply permOk_flatMap; intro rt _
    apply permOk_map; intro sz hsz
    cases rt <;> simp [RoleType.isAdmin] at hsz
    all_goals (first | subst hsz | rcases hsz with rfl | rfl)
    all_goals ok_keys

private theorem definable_appPlacementPolicy (a : Account) : (appPlacementPolicy a).Definable := by
  unfold appPlacementPolicy
  apply definable_excluding
  · apply definable_grant_iff.mpr
    apply permOk_flatMap; intro _ _
    exact permOk_cons (by ok_keys) (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil))
  · exact permOk_cons (by ok_keys) permOk_nil

private theorem definable_activePolicy (a : Account) : (activePolicy a).Definable := by
  unfold activePolicy
  apply Policy.Definable.merge
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · apply definable_grant_iff.mpr
    refine permOk_append ?_ (permOk_orgRolePatterns _ _ _)
    refine permOk_append ?_ (by
      unfold appApprovalPatterns
      have hres : PermOk [acting a.workspace "approve" "app"
          [("@workspace", a.workspace), ("@org_resolution", "none")],
        acting a.workspace "restrict" "app"
          [("@workspace", a.workspace), ("@org_resolution", "none")]] :=
        permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil)
      exact permOk_append (permOk_ite (fun _ => hres) fun _ => permOk_nil)
        (permOk_flatMap fun d _ => by cases d; exact hres; exact permOk_nil))
    refine permOk_append ?_ (permOk_flatMap fun _ _ => permOk_cons (by ok_keys) permOk_nil)
    refine permOk_append ?_ (permOk_listingPatterns a)
    refine permOk_append ?_ (permOk_flatMap fun _ _ =>
      permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil))
    refine permOk_append ?_ (permOk_ite (fun _ => permOk_nil) fun _ =>
      permOk_both (permOk_flatMap fun conn _ => by
        unfold connectionPatterns
        cases conn.level
        · exact permOk_nil
        · exact permOk_nil
        · exact permOk_cons (by ok_keys) permOk_nil)
      (permOk_channelsAsEntity _))
    refine permOk_append ?_ (permOk_flatMap fun d _ => by
      cases d
      · exact permOk_installing _ _ fun _ => by ok_keys
      · exact permOk_connectManagement _ _ _ (by ok_keys) (by ok_keys) (by ok_keys))
    refine permOk_append ?_ (permOk_both
      (permOk_flatMap fun _ _ => permOk_cons (by ok_keys) permOk_nil) (permOk_channelsAsLink _))
    refine permOk_append ?_ (permOk_both
      (permOk_flatMap fun _ _ => permOk_cons (by ok_keys) permOk_nil) (permOk_channelsAsEntity _))
    refine permOk_append ?_ (permOk_flatMap fun c _ => permOk_managerPatterns a c)
    refine permOk_append ?_ (permOk_flatMap fun c _ => permOk_membershipPatterns a c)
    exact permOk_rolePatterns a
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact definable_mentionPolicy a
    · rcases List.mem_singleton.mp hp with rfl
      exact definable_appPlacementPolicy a

private theorem definable_accountPolicy (a : Account) : (accountPolicy a).Definable := by
  unfold accountPolicy
  have hbase : (match a.status with
      | .deactivated => Policy.grant []
      | .invited => Policy.grant (a.invitations.map fun invitation =>
          acting a.workspace "accept" "invitation"
            [("@id", invitation), ("%invitation_live", true)])
      | .active => activePolicy a).Definable := by
    cases a.status with
    | deactivated => exact definable_grant_iff.mpr permOk_nil
    | invited => exact definable_grant_iff.mpr (permOk_map fun _ _ => by ok_keys)
    | active => exact definable_activePolicy a
  dsimp only
  split
  · exact Policy.Definable.both hbase (definable_grant_iff.mpr (permOk_cons (by ok_keys) permOk_nil))
  · exact hbase

private theorem permOk_scopePatterns (ws bot : Value) (s : Scope) :
    PermOk (scopePatterns ws bot s) := by
  cases s with
  | chatWrite => exact permOk_cons (by ok_keys) (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil))
  | chatWritePublic => exact permOk_nil
  | channelsHistory => exact permOk_cons (by ok_keys) permOk_nil
  | groupsHistory => exact permOk_cons (by ok_keys) permOk_nil

private theorem permOk_botReach (bot : Bot) : PermOk (botReach bot) := by
  apply permOk_append (permOk_channelsAsLink _)
  apply permOk_flatMap; intro s _
  cases s
  · exact permOk_nil
  · exact permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil)
  · exact permOk_nil
  · exact permOk_nil

private theorem permOk_globalExclusions : PermOk globalExclusions :=
  definable_grant_iff.mp (by decide +kernel)

/-- **Every holder's policy can be defined** (`Policy.Definable`). -/
theorem definable_policyOf (holder : Holder) : (policyOf holder).Definable := by
  unfold policyOf
  apply definable_excluding _ permOk_globalExclusions
  cases holder with
  | person accounts =>
    unfold corePolicy Policy.ofRoles
    exact Policy.Definable.merge fun p hp => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact definable_accountPolicy a
  | bot b =>
    unfold corePolicy botPolicy
    apply definable_union
    · exact definable_grant_iff.mpr
        (permOk_both (permOk_flatMap fun s _ => permOk_scopePatterns _ _ s) (permOk_botReach b))
    · exact definable_grant_iff.mpr (permOk_flatMap fun s _ => by
        cases s
        · exact permOk_cons (by ok_keys) permOk_nil
        · exact permOk_nil
        · exact permOk_nil
        · exact permOk_nil)
  | userToken a scopes =>
    unfold corePolicy
    apply Policy.Definable.both (definable_accountPolicy a)
    exact definable_grant_iff.mpr (permOk_flatMap fun s _ => by
      cases s
      · exact permOk_cons (by ok_keys) (permOk_cons (by ok_keys)
          (permOk_cons (by ok_keys) (permOk_cons (by ok_keys) permOk_nil)))
      · exact permOk_nil
      · exact permOk_cons (by ok_keys) permOk_nil
      · exact permOk_cons (by ok_keys) permOk_nil)
  | workflowToken b runner sources =>
    unfold corePolicy
    apply Policy.Definable.both _ (definable_grant_iff.mpr (permOk_cons (by ok_keys) permOk_nil))
    apply definable_grant_iff.mpr
    apply permOk_both (permOk_flatMap fun s _ => permOk_scopePatterns _ _ s)
    apply permOk_append (permOk_botReach b)
    unfold borrowed
    have hreach : PermOk (Permission.both (channelsAsLink (activeChannels runner))
        (sources.map fun source => [("cmd", "load"), ("@channel", source)])) :=
      permOk_both (permOk_channelsAsLink _) (permOk_map fun _ _ => by ok_keys)
    dsimp only
    split
    · exact permOk_both hreach (permOk_cons (by ok_keys) permOk_nil)
    · exact hreach

example : ∀ holder ∈ holders, (policyOf holder).Definable :=
  fun holder _ => definable_policyOf holder

end SenecaAccess.Coverage.Slack
