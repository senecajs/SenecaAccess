import SenecaAccess.Coverage.Basic

/-!
# Coverage: the permission model of Slack

The permission model of Slack, as its public documentation states it, read
on 7 December 2026, tried on the access rule as it stands. Of 71 rules, 63
are covered (89%), and with computed facts all 71 are decided (100%).
`docs/coverage/slack.md` lists the pages, the rules, and the share.

## The world

The workspace `w-acme` of the organisation `acme`, part of an Enterprise
organisation that also has the workspaces `w-two` and `w-other`, with the
organisations
`globex` (workspace `w-globex`) and `initech` (workspace `w-initech`) in a
Slack Connect channel that `acme` owns, and `zeta`, which shares no channel
with `acme`. The context says `enterprise: yes`. Rules 3, 33, 40, 44, 45 and
48 also try `enterprise: no`, a workspace that is not part of one.

* People: `paula` the Primary Owner, `olga` a Workspace Owner, `adam` a
  Workspace Admin, `mia` and `ben` members (`mia` manages `c-eng`, app
  requests and the workflow `wf-1`), `gina` a Multi-Channel Guest, `sam` a
  Single-Channel Guest, `dora` a deactivated member, `nina` invited and not
  yet joined, `oscar` an Org Owner, `oona` an Org Admin, `opal` the Org
  Primary Owner, `wes` a member of `w-two`, `gail` a Multi-Channel Guest of
  `w-other`, `xena` of `globex`, `gus` an admin of `globex`, `gwen` a guest
  of `globex`, `ivan` of `initech`, and `zed` of `zeta`.
* Channels: `c-general` the general channel, `c-eng` and `c-design` public,
  `c-plans` private, `c-board` private with invitations restricted, `c-deal`
  public and shared with `globex` and `initech`, `c-theirs` owned by
  `globex`, `c-old` archived, `c-notices` and `c-news` with posting limited,
  `c-x` of `w-two`, `d-mb` a direct message and `g-mbg` a group direct
  message.
* Apps: the bot `helper`, in `c-eng`, with `chat:write` and
  `channels:history`; the bot `herald`, in no channel, with `chat:write` and
  `chat:write.public`; the bot `relay`, in `c-eng`, which also has
  `groups:history`; user tokens; and workflow tokens run from a channel.

## The policy of an actor

`policyOf` builds the policy of a holder: a person, a bot, a user token or a
workflow token. It goes record by record. A person holds one account record
for each workspace they are in, and the policies of those records are
merged, so a person has each workspace's role only in that workspace. An
account gives the patterns of its role, written out in the tables below,
with its own workspace, organisation or id written in. Each channel
membership, Channel Manager assignment, posting grant, delegation, managed
workflow, contact, and Slack Connect connection of the account's
organisation gives patterns with its own channel, workflow, person or
organisation written in. A token gives what its scopes allow, put with
`Permission.both` or `Policy.both` with what the bot or the person may
reach. The whole is put inside the exclusions that hold for everyone
(`globalExclusions`).

A "who may" setting is a choice of role types, as the documentation's boxes
are: one fact for each role type (`archive.member: yes`), and the policy
writes one pattern for each role type the actor holds (`settingKey`). A
list stored on an entity is passed as one fact for each member, with the
list's name and the member in the key (`listKey`): `peerIn.c-eng: yes` for
each channel the person written to is in, `appUser.ben: yes` for each
person an app is open to. The builder joins the same key from the actor's
own record: the name of a list, a dot, and an id the record holds.

The builder never looks at the entity being checked, never compares two
values, never counts, and never reads a clock.

## How to read the file

One section for each rule, in the numbering of the page. Each has a case
allowed and a near miss refused, proved by `decide`. Where an action bears
on several records, it is asked once for each, and goes ahead only when
every answer is yes (rules 41, 43 and 65).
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

/-- The key of the fact that says whether a setting lets a role type act: one fact for each
role type, as the documentation's boxes are. -/
def settingKey : Setting → RoleType → Key
  | .createPublic, .owner => "createPublic.owner"
  | .createPublic, .admin => "createPublic.admin"
  | .createPublic, .member => "createPublic.member"
  | .createPublic, .multiGuest => "createPublic.multiGuest"
  | .createPublic, .singleGuest => "createPublic.singleGuest"
  | .createPublic, .orgAdmin => "createPublic.orgAdmin"
  | .createPrivate, .owner => "createPrivate.owner"
  | .createPrivate, .admin => "createPrivate.admin"
  | .createPrivate, .member => "createPrivate.member"
  | .createPrivate, .multiGuest => "createPrivate.multiGuest"
  | .createPrivate, .singleGuest => "createPrivate.singleGuest"
  | .createPrivate, .orgAdmin => "createPrivate.orgAdmin"
  | .archive, .owner => "archive.owner"
  | .archive, .admin => "archive.admin"
  | .archive, .member => "archive.member"
  | .archive, .multiGuest => "archive.multiGuest"
  | .archive, .singleGuest => "archive.singleGuest"
  | .archive, .orgAdmin => "archive.orgAdmin"
  | .unarchive, .owner => "unarchive.owner"
  | .unarchive, .admin => "unarchive.admin"
  | .unarchive, .member => "unarchive.member"
  | .unarchive, .multiGuest => "unarchive.multiGuest"
  | .unarchive, .singleGuest => "unarchive.singleGuest"
  | .unarchive, .orgAdmin => "unarchive.orgAdmin"
  | .convertToPrivate, .owner => "convertToPrivate.owner"
  | .convertToPrivate, .admin => "convertToPrivate.admin"
  | .convertToPrivate, .member => "convertToPrivate.member"
  | .convertToPrivate, .multiGuest => "convertToPrivate.multiGuest"
  | .convertToPrivate, .singleGuest => "convertToPrivate.singleGuest"
  | .convertToPrivate, .orgAdmin => "convertToPrivate.orgAdmin"
  | .convertToPublic, .owner => "convertToPublic.owner"
  | .convertToPublic, .admin => "convertToPublic.admin"
  | .convertToPublic, .member => "convertToPublic.member"
  | .convertToPublic, .multiGuest => "convertToPublic.multiGuest"
  | .convertToPublic, .singleGuest => "convertToPublic.singleGuest"
  | .convertToPublic, .orgAdmin => "convertToPublic.orgAdmin"
  | .deleteChannel, .owner => "deleteChannel.owner"
  | .deleteChannel, .admin => "deleteChannel.admin"
  | .deleteChannel, .member => "deleteChannel.member"
  | .deleteChannel, .multiGuest => "deleteChannel.multiGuest"
  | .deleteChannel, .singleGuest => "deleteChannel.singleGuest"
  | .deleteChannel, .orgAdmin => "deleteChannel.orgAdmin"
  | .rename, .owner => "rename.owner"
  | .rename, .admin => "rename.admin"
  | .rename, .member => "rename.member"
  | .rename, .multiGuest => "rename.multiGuest"
  | .rename, .singleGuest => "rename.singleGuest"
  | .rename, .orgAdmin => "rename.orgAdmin"
  | .removeFromPublic, .owner => "removeFromPublic.owner"
  | .removeFromPublic, .admin => "removeFromPublic.admin"
  | .removeFromPublic, .member => "removeFromPublic.member"
  | .removeFromPublic, .multiGuest => "removeFromPublic.multiGuest"
  | .removeFromPublic, .singleGuest => "removeFromPublic.singleGuest"
  | .removeFromPublic, .orgAdmin => "removeFromPublic.orgAdmin"
  | .removeFromPrivate, .owner => "removeFromPrivate.owner"
  | .removeFromPrivate, .admin => "removeFromPrivate.admin"
  | .removeFromPrivate, .member => "removeFromPrivate.member"
  | .removeFromPrivate, .multiGuest => "removeFromPrivate.multiGuest"
  | .removeFromPrivate, .singleGuest => "removeFromPrivate.singleGuest"
  | .removeFromPrivate, .orgAdmin => "removeFromPrivate.orgAdmin"
  | .setPosting, .owner => "setPosting.owner"
  | .setPosting, .admin => "setPosting.admin"
  | .setPosting, .member => "setPosting.member"
  | .setPosting, .multiGuest => "setPosting.multiGuest"
  | .setPosting, .singleGuest => "setPosting.singleGuest"
  | .setPosting, .orgAdmin => "setPosting.orgAdmin"
  | .mentionChannel, .owner => "mentionChannel.owner"
  | .mentionChannel, .admin => "mentionChannel.admin"
  | .mentionChannel, .member => "mentionChannel.member"
  | .mentionChannel, .multiGuest => "mentionChannel.multiGuest"
  | .mentionChannel, .singleGuest => "mentionChannel.singleGuest"
  | .mentionChannel, .orgAdmin => "mentionChannel.orgAdmin"
  | .mentionEveryone, .owner => "mentionEveryone.owner"
  | .mentionEveryone, .admin => "mentionEveryone.admin"
  | .mentionEveryone, .member => "mentionEveryone.member"
  | .mentionEveryone, .multiGuest => "mentionEveryone.multiGuest"
  | .mentionEveryone, .singleGuest => "mentionEveryone.singleGuest"
  | .mentionEveryone, .orgAdmin => "mentionEveryone.orgAdmin"
  | .deleteOwn, .owner => "deleteOwn.owner"
  | .deleteOwn, .admin => "deleteOwn.admin"
  | .deleteOwn, .member => "deleteOwn.member"
  | .deleteOwn, .multiGuest => "deleteOwn.multiGuest"
  | .deleteOwn, .singleGuest => "deleteOwn.singleGuest"
  | .deleteOwn, .orgAdmin => "deleteOwn.orgAdmin"
  | .connectInvite, .owner => "connectInvite.owner"
  | .connectInvite, .admin => "connectInvite.admin"
  | .connectInvite, .member => "connectInvite.member"
  | .connectInvite, .multiGuest => "connectInvite.multiGuest"
  | .connectInvite, .singleGuest => "connectInvite.singleGuest"
  | .connectInvite, .orgAdmin => "connectInvite.orgAdmin"
  | .convertGroupDm, .owner => "convertGroupDm.owner"
  | .convertGroupDm, .admin => "convertGroupDm.admin"
  | .convertGroupDm, .member => "convertGroupDm.member"
  | .convertGroupDm, .multiGuest => "convertGroupDm.multiGuest"
  | .convertGroupDm, .singleGuest => "convertGroupDm.singleGuest"
  | .convertGroupDm, .orgAdmin => "convertGroupDm.orgAdmin"
  | .createMultiWorkspace, .owner => "createMultiWorkspace.owner"
  | .createMultiWorkspace, .admin => "createMultiWorkspace.admin"
  | .createMultiWorkspace, .member => "createMultiWorkspace.member"
  | .createMultiWorkspace, .multiGuest => "createMultiWorkspace.multiGuest"
  | .createMultiWorkspace, .singleGuest => "createMultiWorkspace.singleGuest"
  | .createMultiWorkspace, .orgAdmin => "createMultiWorkspace.orgAdmin"

/-- The key of the fact that says whether the organisation's policy for `@channel` lets a
role type use it. -/
def orgMentionKey : RoleType → Key
  | .owner => "orgMentionChannel.owner"
  | .admin => "orgMentionChannel.admin"
  | .member => "orgMentionChannel.member"
  | .multiGuest => "orgMentionChannel.multiGuest"
  | .singleGuest => "orgMentionChannel.singleGuest"
  | .orgAdmin => "orgMentionChannel.orgAdmin"

/-- The role types each setting lets act by default, as the documentation gives them, one
fact for each. A box the guest table marks "only if a Workspace Owner chooses" is not ticked. -/
def settingDefaults : List (Key × Value) :=
  [("createPublic.owner", "yes"), ("createPublic.admin", "yes"),
    ("createPublic.member", "yes"), ("createPrivate.owner", "yes"),
    ("createPrivate.admin", "yes"), ("createPrivate.member", ("yes" : Value)),
    ("archive.owner", "yes"), ("archive.admin", "yes"),
    ("archive.member", "yes"), ("unarchive.owner", "yes"), ("unarchive.admin", "yes"),
    ("unarchive.member", ("yes" : Value)), ("convertToPrivate.owner", "yes"),
    ("convertToPrivate.admin", "yes"), ("convertToPublic.owner", "yes"),
    ("convertToPublic.orgAdmin", "yes"), ("deleteChannel.owner", "yes"),
    ("deleteChannel.admin", ("yes" : Value)), ("rename.owner", "yes"), ("rename.admin", "yes"),
    ("removeFromPublic.owner", "yes"), ("removeFromPublic.admin", "yes"),
    ("removeFromPrivate.owner", "yes"), ("removeFromPrivate.admin", ("yes" : Value)),
    ("removeFromPrivate.member", "yes"), ("setPosting.owner", "yes"),
    ("setPosting.admin", "yes"), ("setPosting.member", "yes"), ("mentionChannel.owner", "yes"),
    ("mentionChannel.admin", ("yes" : Value)), ("mentionChannel.member", "yes"),
    ("mentionEveryone.owner", "yes"), ("mentionEveryone.admin", "yes"),
    ("mentionEveryone.member", "yes"), ("deleteOwn.owner", "yes"),
    ("deleteOwn.admin", ("yes" : Value)), ("deleteOwn.member", "yes"),
    ("deleteOwn.multiGuest", "yes"),
    ("deleteOwn.singleGuest", "yes"), ("connectInvite.owner", "yes"),
    ("connectInvite.admin", "yes"), ("connectInvite.member", ("yes" : Value)),
    ("convertGroupDm.owner", "yes"), ("convertGroupDm.admin", "yes"),
    ("convertGroupDm.member", "yes"), ("convertGroupDm.multiGuest", "yes"),
    ("createMultiWorkspace.orgAdmin", "yes")]

/-- The key of one member of a list: the list's name, a dot, and the member.
The application passes a list stored on an entity as one fact for each
member under this key, and the builder joins the same key from the actor's
own record. -/
def listKey (list member : Value) : Key := text list ++ "." ++ text member
where
  /-- The string that a text value holds. A list's name and its members are
  texts here. A number or a boolean, which this example never passes, gives
  the empty string. -/
  text : Value → String
    | .text s => s
    | _ => ""

/-- A pattern for each role type, each asking that the setting lets that type act. -/
def bySetting (setting : Setting) (types : List RoleType) (pattern : Pattern) : Permission :=
  types.map fun roleType => pattern ++ ([(settingKey setting roleType, "yes")] : Pattern)

/-- The non-guest roles, as stored values. -/
def fullRoles : List Value := ["primaryOwner", "owner", "admin", "member"]

/-- The changes of role each role may make: the role the account has, the
role it is given, and, between a member and a guest, that the person is in
one workspace only, which the application works out (rule 9). -/
def roleChanges : Role → List (List (Key × Value))
  | .admin => adminChanges
  | .owner => ownerChanges
  | .primaryOwner => primaryChanges
  | _ => []
where
  /-- What an admin may change: promote a member to admin, and the guest
  roles. -/
  adminChanges : List (List (Key × Value)) :=
    [[("role", "member"), ("newRole", "admin")],
      [("role", "member"), ("newRole", "multiGuest"), ("oneWorkspace", "yes")],
      [("role", "member"), ("newRole", "singleGuest"), ("oneWorkspace", "yes")],
      [("role", "multiGuest"), ("newRole", "member"), ("oneWorkspace", "yes")],
      [("role", "singleGuest"), ("newRole", "member"), ("oneWorkspace", "yes")],
      [("role", "multiGuest"), ("newRole", "singleGuest")],
      [("role", "singleGuest"), ("newRole", "multiGuest")]]
  /-- What an owner may change: also promote to owner, and demote an admin. -/
  ownerChanges : List (List (Key × Value)) :=
    adminChanges ++ ([[("role", "member"), ("newRole", "owner")],
      [("role", "admin"), ("newRole", "owner")], [("role", "admin"), ("newRole", "member")]] :
        List (List (Key × Value)))
  /-- What the Primary Owner may change: also demote an owner. -/
  primaryChanges : List (List (Key × Value)) :=
    ownerChanges ++ ([[("role", "owner"), ("newRole", "admin")],
      [("role", "owner"), ("newRole", "member")]] : List (List (Key × Value)))

/-- The changes among the administrative roles of a workspace, which Org
Owners and Org Admins make in every workspace of the organisation (rule
69). They change no guest role, but to make a guest a member (rule 9). -/
def administrativeChanges : List (List (Key × Value)) :=
  [[("role", "member"), ("newRole", "admin")], [("role", "member"), ("newRole", "owner")],
    [("role", "admin"), ("newRole", "owner")], [("role", "admin"), ("newRole", "member")],
    [("role", "owner"), ("newRole", "admin")], [("role", "owner"), ("newRole", "member")]]

/-- The changes of organisation role each organisation role may make: the
organisation role the account has, and the one it is given. -/
def orgRoleChanges : OrgRole → List (List (Key × Value))
  | .none => []
  | .orgAdmin => adminChanges
  | .orgOwner => ownerChanges
  | .orgPrimaryOwner =>
    ownerChanges ++ ([[("orgRole", "orgOwner"), ("newOrgRole", "orgAdmin")],
      [("orgRole", "orgOwner"), ("newOrgRole", "none")]] : List (List (Key × Value)))
where
  /-- An Org Admin promotes to Org Admin. -/
  adminChanges : List (List (Key × Value)) := [[("orgRole", "none"), ("newOrgRole", "orgAdmin")]]
  /-- An Org Owner also promotes to Org Owner and demotes Org Admins. -/
  ownerChanges : List (List (Key × Value)) :=
    adminChanges ++ ([[("orgRole", "none"), ("newOrgRole", "orgOwner")],
      [("orgRole", "orgAdmin"), ("newOrgRole", "orgOwner")],
      [("orgRole", "orgAdmin"), ("newOrgRole", "none")]] : List (List (Key × Value)))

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

/-- The slots of the other people in a group direct message, for each
number of them: at most eight, since a group direct message holds at most
nine people. A fixed table. -/
def groupSlots : List (Value × List Value) :=
  [("1", ["p1"]), ("2", ["p1", "p2"]), ("3", ["p1", "p2", "p3"]),
    ("4", ["p1", "p2", "p3", "p4"]), ("5", ["p1", "p2", "p3", "p4", "p5"]),
    ("6", ["p1", "p2", "p3", "p4", "p5", "p6"]),
    ("7", ["p1", "p2", "p3", "p4", "p5", "p6", "p7"]),
    ("8", ["p1", "p2", "p3", "p4", "p5", "p6", "p7", "p8"])]

/-- The actions that are new activity in a channel, closed once it is
archived (rule 30). -/
def newActivity : List (Value × Value) :=
  [("create", "message"), ("update", "message"), ("remove", "message"),
    ("mention", "message"), ("create", "membership"), ("remove", "membership"),
    ("join", "channel"), ("leave", "channel"), ("rename", "channel"), ("archive", "channel"),
    ("convertToPrivate", "channel"), ("convertToPublic", "channel"),
    ("setPosting", "channel"), ("assignManager", "channel"), ("restrictInvites", "channel"),
    ("restrictArchiving", "channel"), ("restrictExternalInvites", "channel"),
    ("connectInvite", "channel"), ("inviteTeammate", "channel"), ("addApp", "channel"),
    ("remove", "channelApp")]

/-! ## Patterns -/

/-- A pattern for an action on a kind of entity, with more pairs. -/
def act (cmd kind : Value) (rest : List (Key × Value)) : Pattern :=
  ("cmd", cmd) :: ("kind", kind) :: rest

/-- The actions on a channel that do not reach a direct message or a group
direct message, which are conversations outside channels (rule 70). -/
def channelOnly : List (Value × Value) :=
  [("archive", "channel"), ("unarchive", "channel"), ("remove", "channel"),
    ("setPosting", "channel"), ("assignManager", "channel"), ("restrictInvites", "channel"),
    ("restrictArchiving", "channel"), ("restrictExternalInvites", "channel"),
    ("connectInvite", "channel"), ("inviteTeammate", "channel"), ("create", "membership"),
    ("remove", "membership")]

/-- The exclusions that keep the rules for channels from a direct message
(rule 70). A group direct message may be named, and a direct message may
not. -/
def directExclusions : Permission :=
  act "rename" "channel" [("visibility", "dm")] ::
    (["dm", "groupDm"] : List Value).flatMap fun visibility =>
      channelOnly.map fun action => act action.1 action.2 [("visibility", visibility)]

/-- The exclusions that hold for every holder. -/
def globalExclusions : Permission :=
  [ act "archive" "channel" [("general", "yes")],
    act "remove" "channel" [("general", "yes")],
    act "convertToPrivate" "channel" [("general", "yes")],
    act "leave" "channel" [("general", "yes")],
    act "remove" "membership" [("general", "yes")],
    act "connectInvite" "channel" [("general", "yes")],
    act "create" "membership" [("memberRole", "singleGuest"), ("guestChannel", star)],
    act "install" "app" [("orgResolution", "restricted")],
    act "install" "app" [("approval", "restricted")],
    act "deactivate" "account" [("role", "primaryOwner")],
    act "removeFromWorkspace" "account" [("role", "primaryOwner")],
    act "deactivate" "account" [("orgRole", "orgPrimaryOwner")] ] ++
  (newActivity.map fun action => act action.1 action.2 [("archived", "yes")]) ++
  directExclusions

/-! ## What each record gives -/

/-- The organisations the account's organisation shares a Slack Connect
channel with, by its stored connections. -/
def connectedOrgs (account : Account) : List Value :=
  account.organisation.connections.flatMap (·.organisations)

/-- Where an account's role holds for a message: in a channel of the account's
workspace, or in a channel the account is in, which may be a Slack Connect
channel of another organisation. A role in one workspace decides nothing in
another. -/
def messageReach (account : Account) : Permission :=
  [(listKey "workspace" account.workspace, "yes")] ::
    account.channels.map fun channel => [("channel", channel)]

/-- Rules 44, 45 and 48: managing Slack Connect for an organisation: removing
another organisation from a channel the organisation owns, removing the
organisation itself from a channel, and approving an invitation request sent
from it. -/
def connectManagement (organisation : Value) (more : List (Key × Value) := []) : Permission :=
  [act "remove" "connection" (("ownerOrg", organisation) :: more),
    act "remove" "connection" (("connectedOrg", organisation) :: more),
    act "approve" "connectInvitation" (("fromOrg", organisation) :: more)]

/-- What the role of an account gives, with the account's workspace,
organisation or id written in. -/
def rolePatterns (account : Account) : Permission :=
  let role := account.role
  let own := account.id
  let types := roleTypes account
  let organisation := account.organisation.id
  let ws : Key × Value := ("workspace", account.workspace)
  let inWs : Key × Value := (listKey "workspace" account.workspace, "yes")
  let ownOrg : Key × Value := ("peerOrg", organisation)
  let org : Key × Value := ("ownerOrg", organisation)
  -- rule 1
  (if role = .primaryOwner then
    [act "deleteWorkspace" "workspace" [ws], act "transferOwnership" "workspace" [ws]]
  else []) ++
  -- rules 2 and 9
  (roleChanges role).map (fun change => act "changeRole" "account" (ws :: change)) ++
  -- rule 3
  (deactivatable role).flatMap (fun target =>
    [act "deactivate" "account" [ws, ("enterprise", "no"), ("role", target)],
      act "removeFromWorkspace" "account" [ws, ("enterprise", "yes"), ("role", target)]]) ++
  -- rules 7 and 8: owners and admins add anyone to a public channel
  (if role.isAdmin then
    ((fullRoles ++ (["multiGuest", "singleGuest"] : List Value)).map fun added =>
      act "create" "membership" [inWs, ("visibility", "public"), ("memberRole", added)])
  else []) ++
  -- rules 10 and 11
  (if role.isAdmin then
    [act "create" "invitation" [ws, ("invitationRole", "member")],
      act "create" "invitation" [ws, ("invitationRole", "multiGuest")],
      act "create" "invitation" [ws, ("invitationRole", "singleGuest")]]
  else if role = .member then
    [act "create" "invitation" [ws, ("invitationRole", "member"), ("inviteApproval", "off")]]
  else []) ++
  -- rules 13 and 14
  (if role.isGuest then [] else
    [act "join" "channel" [inWs, ("visibility", "public")],
      act "load" "channel" [inWs, ("visibility", "public")],
      act "load" "message" [inWs, ("visibility", "public")]]) ++
  -- rule 16
  bySetting .createPublic types
    (act "create" "channel" [inWs, ("visibility", "public"), ("multiWorkspace", "no")]) ++
  bySetting .createPrivate types
    (act "create" "channel" [inWs, ("visibility", "private"), ("multiWorkspace", "no")]) ++
  -- rule 14: a channel in several workspaces, the account's own among them, where the
  -- organisation's setting names the account's role type
  (if role.isGuest then [] else
    (["public", "private"] : List Value).flatMap fun visibility =>
      bySetting .createMultiWorkspace [role.roleType]
        (act "create" "channel"
          [inWs, ("ownerOrg", organisation), ("visibility", visibility),
            ("multiWorkspace", "yes")])) ++
  -- rules 22 and 24: owners and admins, across their workspace
  bySetting .deleteChannel (adminTypes types)
    (act "remove" "channel" [inWs, ("visibility", "public")]) ++
  bySetting .rename (adminTypes types)
    (act "rename" "channel" [inWs, ("visibility", "public")]) ++
  bySetting .convertToPrivate (adminTypes types)
    (act "convertToPrivate" "channel" [inWs, ("visibility", "public")]) ++
  -- rule 25: Org Owners and Org Admins, across their organisation
  bySetting .convertToPublic account.orgRole.roleTypes
    (act "convertToPublic" "channel" [("ownerOrg", organisation), ("visibility", "private")]) ++
  -- rule 34
  bySetting .mentionEveryone types (act "mention" "message"
    [inWs, ("mention", "everyone"), ("general", "yes"), ("allowEveryoneMentions", "yes")]) ++
  -- rules 35 and 36: the account's own messages, where its role holds
  Permission.both
    ([act "update" "message" [("author", own), ("editWindowOpen", "yes")]] ++
      bySetting .deleteOwn types (act "remove" "message" [("author", own)]))
    (messageReach account) ++
  -- rules 40 to 42: direct and group direct messages of full members
  (if role.isGuest then [] else
    ((["dm", "groupDm"] : List Value).flatMap fun visibility =>
      [act "create" "channel" [("visibility", visibility), ("enterprise", "no"), ownOrg]] ++
      (fullRoles.map fun peer =>
        act "create" "channel"
          [("visibility", visibility), ("enterprise", "yes"), ownOrg, ("peerRole", peer)]) ++
      ((["multiGuest", "singleGuest"] : List Value).map fun peer =>
        act "create" "channel"
          [("visibility", visibility), ("enterprise", "yes"), ownOrg, ("peerRole", peer),
            (listKey "peerWorkspace" account.workspace, "yes")]) ++
      (connectedOrgs account).map fun other =>
        act "create" "channel" [("visibility", visibility), ("peerOrg", other)])) ++
  -- rule 43: a group whose people are all of the actor's organisation
  (if role = .singleGuest then [] else
    groupSlots.map fun slots =>
      act "create" "channel" (([("visibility", "groupDm"), ("groupSize", slots.1)] : Pattern) ++
        slots.2.map fun slot => (listKey slot "org", organisation))) ++
  -- rules 44, 45 and 48: a workspace's owners and admins, where the workspace is not
  -- part of an Enterprise organisation
  (if role.isAdmin then connectManagement organisation [("enterprise", "no")] else []) ++
  -- rule 51
  (if role.isGuest then [] else
    [act "install" "app" [ws, ("appApproval", "off")],
      act "install" "app" [ws, ("appApproval", "on"), ("approval", "approved")]]) ++
  (if role.isAdmin then [act "install" "app" [ws, ("appApproval", "on"), ("approval", "none")]]
  else []) ++
  -- rule 54: an app installed in the account's workspace
  [act "use" "app" [ws, ("appUse", "everyone")],
    act "use" "app" [ws, ("appUse", "listed"), (listKey "appUser" own, "yes")]] ++
  -- rule 62
  (if role.isGuest then [] else [act "create" "workflow" [ws]]) ++
  -- rule 64: a workflow of the account's organisation; a copy is a new workflow, and a
  -- guest builds none (rule 62)
  [act "run" "workflow" [org, ("workflowUse", "everyone")],
    act "run" "workflow" [org, ("workflowUse", "listed"), (listKey "workflowUser" own, "yes")]] ++
  (if role.isGuest then [] else
    [act "copy" "workflow" [org, ("workflowCopy", "everyone")],
      act "copy" "workflow"
        [org, ("workflowCopy", "listed"), (listKey "workflowCopier" own, "yes")]])

/-- What a membership of a channel gives, by the role of the account. -/
def membershipPatterns (account : Account) (channel : Value) : Permission :=
  let role := account.role
  let own := account.id
  let types := roleTypes account
  let ch : Key × Value := ("channel", channel)
  let org : Key × Value := ("ownerOrg", account.organisation.id)
  -- rule 15
  [act "load" "channel" [ch], act "load" "message" [ch],
    -- rule 28
    act "create" "message" [ch, ("author", own), ("postingBy", "everyone")],
    -- rule 70: anyone in a group direct message names it
    act "rename" "channel" [ch, ("visibility", "groupDm")]] ++
  -- rule 71: making a group direct message a private channel
  bySetting .convertGroupDm types
    (act "convertToPrivate" "channel" [ch, ("visibility", "groupDm")]) ++
  (if role.isAdmin then [act "create" "message" [ch, ("author", own), ("postingBy", "admins")]]
  else []) ++
  -- leaving, which rule 26 refuses in the general channel
  (if role.isGuest then
    (if role = .multiGuest then [act "leave" "channel" [ch, ("visibility", "private")]] else [])
  else [act "leave" "channel" [ch]]) ++
  -- rules 7, 8 and 17: adding people
  (if role.isAdmin then
    ((fullRoles ++ (["multiGuest", "singleGuest"] : List Value)).map fun added =>
      act "create" "membership" [ch, org, ("memberRole", added)])
  else if role = .member then
    (fullRoles.map fun added =>
      act "create" "membership" [ch, org, ("invitesRestricted", "no"), ("memberRole", added)]) ++
    [act "create" "membership"
      [ch, org, ("visibility", "private"), ("invitesRestricted", "no"),
        ("memberRole", "multiGuest")]]
  else if role = .multiGuest then
    ((fullRoles ++ (["multiGuest"] : List Value)).map fun added =>
      act "create" "membership"
        [ch, org, ("visibility", "private"), ("invitesRestricted", "no"), ("memberRole", added)])
  else []) ++
  -- rule 19
  bySetting .removeFromPrivate types
    (act "remove" "membership" [ch, org, ("visibility", "private")]) ++
  bySetting .removeFromPublic types
    (act "remove" "membership" [ch, org, ("visibility", "public")]) ++
  -- rules 20 and 21
  bySetting .archive (adminTypes types) (act "archive" "channel" [ch, org]) ++
  bySetting .archive (plainTypes types)
    (act "archive" "channel" [ch, org, ("archiveRestricted", "no")]) ++
  bySetting .unarchive types (act "unarchive" "channel" [ch, org]) ++
  -- rules 22, 24 and 25
  bySetting .deleteChannel types (act "remove" "channel" [ch, org]) ++
  bySetting .rename types (act "rename" "channel" [ch, org]) ++
  bySetting .convertToPrivate types
    (act "convertToPrivate" "channel" [ch, org, ("visibility", "public")]) ++
  bySetting .convertToPublic types
    (act "convertToPublic" "channel" [ch, org, ("visibility", "private")]) ++
  -- rule 29
  bySetting .setPosting types (act "setPosting" "channel" [ch, org]) ++
  -- rules 18, 27, 37 and 47: owners and admins
  (if role.isAdmin then
    [act "assignManager" "channel" [ch, org], act "restrictInvites" "channel" [ch, org],
      act "restrictExternalInvites" "channel" [ch, org]] ++
    ((["public", "private", "groupDm"] : List Value).map fun visibility =>
      act "remove" "message" [ch, org, ("visibility", visibility)])
  else []) ++
  -- rule 27: Org Owners and Org Admins assign managers too
  (account.orgRole.roleTypes.map fun _ => act "assignManager" "channel" [ch, org]) ++
  -- rules 38 and 50
  (if role.isGuest then [] else
    ((["public", "private"] : List Value).map fun visibility =>
      act "remove" "message" [ch, ("visibility", visibility), ("authorKind", "bot")]) ++
    [act "remove" "channelApp" [ch, ("addedBy", account.organisation.id)]]) ++
  -- rules 46 and 47
  bySetting .connectInvite (adminTypes types) (act "connectInvite" "channel" [ch, org]) ++
  bySetting .connectInvite (plainTypes types)
    (act "connectInvite" "channel" [ch, org, ("externalInvitesRestricted", "no")]) ++
  -- rules 39 and 41: a guest writes to those who share this channel
  (if role = .multiGuest then
    [act "create" "channel" [("visibility", "dm"), (listKey "peerIn" channel, "yes")],
      act "create" "channel" [("visibility", "groupDm"), (listKey "peerIn" channel, "yes")]]
  else if role = .singleGuest then
    [act "create" "channel" [("visibility", "dm"), (listKey "peerIn" channel, "yes")]]
  else []) ++
  -- rule 43: everyone of the group in this channel
  (if role = .singleGuest then [] else
    groupSlots.map fun slots =>
      act "create" "channel" (([("visibility", "groupDm"), ("groupSize", slots.1)] : Pattern) ++
        slots.2.map fun slot => ((listKey slot (listKey "in" channel), "yes") : Key × Value)))

/-- What a Channel Manager assignment gives (rules 17 to 19, 21, 23, 24, 29
and 47). Assigning managers is apart (`managerAssigning`). -/
def managerPatterns (account : Account) (channel : Value) : Permission :=
  let types := roleTypes account
  let ch : Key × Value := ("channel", channel)
  let org : Key × Value := ("ownerOrg", account.organisation.id)
  [act "archive" "channel" [ch], act "rename" "channel" [ch],
    act "remove" "membership" [ch],
    act "setPosting" "channel" [ch, org], act "restrictArchiving" "channel" [ch],
    act "restrictInvites" "channel" [ch], act "restrictExternalInvites" "channel" [ch]] ++
  (fullRoles.map fun added => act "create" "membership" [ch, ("memberRole", added)]) ++
  -- rule 24: convert to private, only with a role that may create a private channel
  Permission.both [act "convertToPrivate" "channel" [ch, ("visibility", "public")]]
    (bySetting .createPrivate types []) ++
  bySetting .connectInvite types (act "connectInvite" "channel" [ch, org])

/-- What a Channel Manager assignment gives for assigning managers (rule
27). It is put with the memberships by `Permission.both`, so it holds only
in a channel the manager is in. -/
def managerAssigning (channel : Value) : Permission :=
  [act "assignManager" "channel" [("channel", channel)]]

/-- What a posting grant on a channel gives (rule 28). It is put with the
memberships by `Permission.both`, so it holds only in a channel the person
is in. -/
def postingPatterns (own channel : Value) : Permission :=
  [act "create" "message" [("channel", channel), ("author", own), ("postingBy", "listed")]]

/-- What a delegation gives (rules 44, 45, 48, 51 and 52). -/
def delegationPatterns (account : Account) : Delegation → Permission
  | .appManager =>
    [act "install" "app" [("workspace", account.workspace), ("appApproval", "on"),
      ("approval", "none")]]
  | .connectApprover => connectManagement account.organisation.id

/-- What a Slack Connect connection of the account's organisation gives an
account that is not a guest (rule 49). It is put with the memberships by
`Permission.both`, so it holds only in a channel the account is in. A guest
gets nothing from it: a guest adds people only as the guest table allows. -/
def connectionPatterns (connection : Connection) : Permission :=
  match connection.level with
  | .postAndInvite => [act "inviteTeammate" "channel" [("channel", connection.channel)]]
  | _ => []

/-- What a managed workflow gives (rule 63). -/
def workflowPatterns (workflow : Value) : Permission :=
  [act "update" "workflow" [("workflow", workflow)],
    act "changePermissions" "workflow" [("workflow", workflow)]]

/-- What a contact gives: direct messages with that person (rule 42). -/
def contactPatterns (person : Value) : Permission :=
  [act "create" "channel" [("visibility", "dm"), ("peer", person)]]

/-- What an organisation role gives (rules 9, 14, 44, 45, 48, 53, 66, 68 and
69), with the organisation written in. -/
def orgRolePatterns (organisation : Value) (orgRole : OrgRole) : Permission :=
  let org : Key × Value := ("ownerOrg", organisation)
  match orgRole with
  | .none => []
  | .orgAdmin => orgPatterns org
  | .orgOwner => orgPatterns org ++ setting org
  | .orgPrimaryOwner =>
    orgPatterns org ++ setting org ++
    ((orgDeactivatable ++ (["owner"] : List Value)).flatMap fun target =>
      (["orgAdmin", "orgOwner"] : List Value).map fun targetOrgRole =>
        act "deactivate" "account"
          [("enterprise", "yes"), org, ("role", target), ("orgRole", targetOrgRole)])
where
  /-- What every Org Admin and Org Owner may do. -/
  orgPatterns (org : Key × Value) : Permission :=
    (orgDeactivatable.map fun target =>
      act "deactivate" "account"
        [("enterprise", "yes"), org, ("role", target), ("orgRole", "none")]) ++
    ((["multiGuest", "singleGuest"] : List Value).map fun guest =>
      act "changeRole" "account" [org, ("role", guest), ("newRole", "member")]) ++
    (administrativeChanges.map fun change => act "changeRole" "account" (org :: change)) ++
    (orgRoleChanges orgRole).map (fun change => act "changeOrgRole" "account" (org :: change)) ++
    [act "orgApprove" "app" [org], act "orgRestrict" "app" [org]] ++
    -- rules 44, 45 and 48: Slack Connect, in an Enterprise organisation
    connectManagement org.2 ++
    -- rule 14: a channel in several workspaces, under the organisation's setting
    ((["public", "private"] : List Value).flatMap fun visibility =>
      bySetting .createMultiWorkspace [.orgAdmin]
        (act "create" "channel" [org, ("multiWorkspace", "yes"), ("visibility", visibility)]))
  /-- Setting the organisation's policy for `@channel`. -/
  setting (org : Key × Value) : Permission :=
    [act "changeSetting" "setting" [("setting", "orgMentionChannel"), org]]

/--
Rules 31, 32, 33, 66 and 67: `@channel` and `@here` under the setting in
force, and the change of that setting. The organisation's policy is used
when it is locked against the workspaces' edits
(`orgMentionChannelLocked: yes`); the workspace's setting only when it is
not (`orgMentionChannelLocked: no`), so a missing fact allows neither. In an
Enterprise organisation a role type that is not an owner or admin type uses
the mention only in a channel that is not large: its grant asks for
`largeChannel: no` or for `enterprise: no`. The grants hold where the
account's role does (`messageReach`), so a role in one workspace decides no
mention in another.
-/
def mentionPolicy (account : Account) : Policy :=
  let types := roleTypes account
  let sizes (roleType : RoleType) : List (List (Key × Value)) :=
    if roleType.isAdmin then [[]] else [[("largeChannel", "no")], [("enterprise", "no")]]
  let grants (roleType : RoleType) (setting : List (Key × Value)) : Permission :=
    (sizes roleType).map fun size =>
      act "mention" "message"
        (([("mention", "channel"), ("allowChannelMentions", "yes")] : Pattern) ++ size ++ setting)
  let underOrg := types.flatMap fun roleType =>
    grants roleType [("orgMentionChannelLocked", "yes"), (orgMentionKey roleType, "yes")]
  let underWorkspace := types.flatMap fun roleType =>
    grants roleType
      [("orgMentionChannelLocked", "no"), (settingKey .mentionChannel roleType, "yes")]
  let changing : Permission :=
    if account.role.isOwner then
      [act "changeSetting" "setting"
        [("setting", "mentionChannel"), ("workspace", account.workspace),
          ("orgMentionChannelLocked", "no")]]
    else []
  .grant (Permission.both (underOrg ++ underWorkspace) (messageReach account) ++ changing)

/-- Rule 52: approving and restricting apps, by owners and by each app manager
delegation, for an app of their workspace that the organisation has not
resolved. -/
def appApprovalPolicy (account : Account) : Policy :=
  let ws : Key × Value := ("workspace", account.workspace)
  let resolving : Permission := [act "approve" "app" [ws], act "restrict" "app" [ws]]
  let byDelegation : Delegation → Permission
    | .appManager => resolving
    | .connectApprover => []
  (Policy.grant ((if account.role.isOwner then resolving else []) ++
      (duties account).flatMap byDelegation)).excluding [[("orgResolution", star)]]

/-- Rule 55: adding an app to a channel the person is in, where the app may
be used: all channels, the channels listed, or all but those listed. The
app's facts come in the context; the entity is the channel. The exclusion
is each channel's own. -/
def appPlacementPolicy (account : Account) : Policy :=
  Policy.merge (account.channels.map fun channel =>
    let ch : Key × Value := ("channel", channel)
    (Policy.grant
      [act "addApp" "channel" [ch, ("appWhere", "all")],
        act "addApp" "channel" [ch, ("appWhere", "only"), (listKey "appAllowed" channel, "yes")],
        act "addApp" "channel" [ch, ("appWhere", "except")]]).excluding
      [[("appWhere", "except"), (listKey "appBlocked" channel, "yes")]])

/-- What an active account gives. What holds only in a channel the account
is in is put with its memberships by `Permission.both`: assigning managers,
a posting grant, and inviting teammates to a shared channel. -/
def activePolicy (account : Account) : Policy :=
  let inChannels : Permission := account.channels.map fun channel => [("channel", channel)]
  let grants : Permission :=
    rolePatterns account ++
    account.channels.flatMap (membershipPatterns account) ++
    account.managed.flatMap (managerPatterns account) ++
    Permission.both (account.managed.flatMap managerAssigning) inChannels ++
    Permission.both (account.posting.flatMap (postingPatterns account.id)) inChannels ++
    (duties account).flatMap (delegationPatterns account) ++
    (if account.role.isGuest then []
      else Permission.both (account.organisation.connections.flatMap connectionPatterns)
        inChannels) ++
    account.workflows.flatMap workflowPatterns ++
    account.contacts.flatMap contactPatterns ++
    orgRolePatterns account.organisation.id account.orgRole
  Policy.merge [.grant grants, mentionPolicy account, appApprovalPolicy account,
    appPlacementPolicy account]

/-- What one account record gives a person who is signed in, before the
exclusions that hold for everyone. -/
def accountPolicy (account : Account) : Policy :=
  let base : Policy :=
    match account.status with
    | .deactivated => .grant []
    -- rules 5 and 12: an invited person only accepts an invitation
    | .invited => .grant (account.invitations.map fun invitation =>
        act "accept" "invitation" [("invitation", invitation), ("invitationLive", "yes")])
    | .active => activePolicy account
  -- rule 6: a guest whose account has not expired
  if account.role.isGuest then Policy.both base (.grant [[("expired", "no")]]) else base

/-- What a scope lets a token do, where it may reach (rules 31, 34 and 56 to
58). -/
def scopePatterns (bot : Value) : Scope → Permission
  | .chatWrite =>
    [act "create" "message" [("author", bot), ("postingBy", "everyone")],
      act "mention" "message" [("mention", "channel"), ("allowChannelMentions", "yes")],
      act "mention" "message"
        [("mention", "everyone"), ("general", "yes"), ("allowEveryoneMentions", "yes")]]
  | .chatWritePublic => []
  | .channelsHistory => [act "load" "message" [("visibility", "public")]]
  | .groupsHistory => [act "load" "message" [("visibility", "private")]]

/-- Where a scope lets a bot reach beyond the channels it is in: the public
channels of its workspace (rule 56). -/
def scopeReach (workspace : Value) : Scope → Permission
  | .chatWritePublic =>
    [[("cmd", "create"), ("visibility", "public"), (listKey "workspace" workspace, "yes")],
      [("cmd", "mention"), ("visibility", "public"), (listKey "workspace" workspace, "yes")]]
  | _ => []

/-- What a scope lets a bot do outside the channels it is in (rule 57). -/
def scopeOwn (bot : Value) : Scope → Permission
  | .chatWrite => [act "remove" "message" [("author", bot)]]
  | _ => []

/-- What a scope lets a user token do, within what its person may do (rule
58). -/
def userScopePatterns : Scope → Permission
  | .chatWrite =>
    [[("cmd", "create"), ("kind", "message")], [("cmd", "remove"), ("kind", "message")],
      [("cmd", "update"), ("kind", "message")], [("cmd", "mention"), ("kind", "message")]]
  | .chatWritePublic => []
  | .channelsHistory => [act "load" "message" [("visibility", "public")]]
  | .groupsHistory => [act "load" "message" [("visibility", "private")]]

/-- Where a bot reaches: the channels it is in, and what its scopes add. -/
def botReach (bot : Bot) : Permission :=
  bot.channels.map (fun channel => [("channel", channel)]) ++
    bot.scopes.flatMap (scopeReach bot.workspace)

/-- What a bot may do: what its scopes allow, where it may reach. -/
def botPolicy (bot : Bot) : Policy :=
  .union (.grant (Permission.both (bot.scopes.flatMap (scopePatterns bot.id)) (botReach bot)))
    (.grant (bot.scopes.flatMap (scopeOwn bot.id)))

/-- The channels of an account that is in use. -/
def activeChannels (account : Account) : List Value :=
  match account.status with
  | .active => account.channels
  | _ => []

/-- Where a workflow token borrows its runner's visibility (rules 60 and
61): reading a channel it was tripped from or that was picked in its form,
when the runner is in it, and for a guest runner, while the guest has not
expired. -/
def borrowed (runner : Account) (sources : List Value) : Permission :=
  let reach := Permission.both ((activeChannels runner).map fun channel => [("channel", channel)])
    (sources.map fun source => [("cmd", "load"), ("channel", source)])
  if runner.role.isGuest then Permission.both reach [[("expired", "no")]] else reach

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
      (.grant (Permission.both (bot.scopes.flatMap (scopePatterns bot.id))
        (botReach bot ++ borrowed runner sources)))
      (.grant [[("tokenLive", "yes")]])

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
else they hold. -/
theorem deactivated_allows_nothing (accounts : List Account)
    (hstatus : ∀ account ∈ accounts, account.status = .deactivated)
    (query : Query) : ¬ (policyOf (.person accounts)).Allows query := by
  intro h
  obtain ⟨account, hmem, hcore⟩ := Policy.ofRoles_allows_iff.mp h.1
  simp only [accountPolicy, hstatus account hmem] at hcore
  split at hcore
  · exact Permission.not_permits_nil (Policy.allows_both_iff.mp hcore).1
  · exact Permission.not_permits_nil hcore

/-- **No one deactivates the Workspace Primary Owner**, whatever records they
hold: person, bot or token. -/
theorem primary_owner_never_deactivated (holder : Holder) (query : Query)
    (hcmd : query "cmd" = some "deactivate") (hkind : query "kind" = some "account")
    (hrole : query "role" = some "primaryOwner") : ¬ (policyOf holder).Allows query := by
  apply Policy.not_allows_excluding_of_permits
  refine ⟨act "deactivate" "account" [("role", "primaryOwner")], by decide, ?_⟩
  apply matches_of_values
  intro pair hmem
  simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> assumption

/-- **The general channel is never archived**, whoever asks. -/
theorem general_never_archived (holder : Holder) (query : Query)
    (hcmd : query "cmd" = some "archive") (hkind : query "kind" = some "channel")
    (hgeneral : query "general" = some "yes") : ¬ (policyOf holder).Allows query := by
  apply Policy.not_allows_excluding_of_permits
  refine ⟨act "archive" "channel" [("general", "yes")], by decide, ?_⟩
  apply matches_of_values
  intro pair hmem
  simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> assumption

/-- **No one posts in an archived channel**, whoever asks. -/
theorem archived_never_posted (holder : Holder) (query : Query)
    (hcmd : query "cmd" = some "create") (hkind : query "kind" = some "message")
    (harchived : query "archived" = some "yes") : ¬ (policyOf holder).Allows query := by
  apply Policy.not_allows_excluding_of_permits
  refine ⟨act "create" "message" [("archived", "yes")], by decide, ?_⟩
  apply matches_of_values
  intro pair hmem
  simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> assumption

/-- **An app the organisation has restricted is never installed**, whoever
asks. -/
theorem org_restricted_never_installed (holder : Holder) (query : Query)
    (hcmd : query "cmd" = some "install") (hkind : query "kind" = some "app")
    (hrestricted : query "orgResolution" = some "restricted") :
    ¬ (policyOf holder).Allows query := by
  apply Policy.not_allows_excluding_of_permits
  refine ⟨act "install" "app" [("orgResolution", "restricted")], by decide, ?_⟩
  apply matches_of_values
  intro pair hmem
  simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> assumption

/-- **No rule for channels reaches a direct message**, whoever asks: one is
not archived, deleted or managed, and no one is added to it or removed from
it. -/
theorem direct_message_outside_channels (holder : Holder) (query : Query)
    {action : Value × Value} (haction : action ∈ channelOnly) {visibility : Value}
    (hdirect : visibility ∈ (["dm", "groupDm"] : List Value)) (hcmd : query "cmd" = some action.1)
    (hkind : query "kind" = some action.2)
    (hvisibility : query "visibility" = some visibility) :
    ¬ (policyOf holder).Allows query := by
  apply Policy.not_allows_excluding_of_permits
  refine ⟨act action.1 action.2 [("visibility", visibility)], ?_, ?_⟩
  · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨visibility, hdirect, List.mem_map.mpr ⟨action, haction, rfl⟩⟩)))
  · apply matches_of_values
    intro pair hmem
    simp only [act, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> assumption

/-- **A guest whose account has expired may do nothing**, whatever channels
and records they hold. -/
theorem expired_guest_allows_nothing (accounts : List Account)
    (hguest : ∀ account ∈ accounts, account.role.isGuest = true)
    (query : Query) (hexpired : query "expired" = some "yes") :
    ¬ (policyOf (.person accounts)).Allows query := by
  intro h
  obtain ⟨account, hmem, hcore⟩ := Policy.ofRoles_allows_iff.mp h.1
  simp only [accountPolicy, hguest account hmem, ↓reduceIte] at hcore
  obtain ⟨_, hlive⟩ := Policy.allows_both_iff.mp hcore
  obtain ⟨pattern, hpattern, hmatch⟩ := hlive
  rw [List.mem_singleton.mp hpattern] at hmatch
  obtain ⟨found, hget, hor⟩ := hmatch ("expired", "no") (List.mem_singleton.mpr rfl)
  rw [hexpired] at hget
  cases hget
  rcases hor with hstar | hsame
  · exact absurd hstar (by decide)
  · exact absurd hsame (by decide)

/-! ## Computed facts: what a policy cannot work out -/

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
  ⟨id, role, .none, .active, acme, "w-acme", [], [], [], [], [], [], []⟩

/-- The Workspace Primary Owner. -/
def paula : Account := { plain "paula" .primaryOwner with channels := ["c-general"] }

/-- A Workspace Owner. -/
def olga : Account := { plain "olga" .owner with channels := ["c-general", "c-plans"] }

/-- A Workspace Admin. -/
def adam : Account := { plain "adam" .admin with channels := ["c-general", "c-eng", "g-mbg"] }

/-- `adam`'s own record in `w-two`, where he is a member. -/
def adamInTwo : Account := { plain "adam" .member with workspace := "w-two", channels := ["c-x"] }

/-- A member who manages `c-eng`, is listed to post in `c-news` (which she is
not in), manages app requests, and manages the workflow `wf-1`. -/
def mia : Account :=
  { plain "mia" .member with
    channels := ["c-general", "c-eng", "c-plans", "c-deal", "d-mb", "g-mbg"]
    managed := ["c-eng"]
    posting := ["c-news"]
    delegations := [.appManager]
    workflows := ["wf-1"] }

/-- A member with no other duty. -/
def ben : Account :=
  { plain "ben" .member with channels := ["c-general", "c-eng", "d-mb", "g-mbg"] }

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

/-- A bot of `w-acme` that reads and posts in the channel it is in. -/
def helper : Bot := ⟨"helper", "w-acme", [.chatWrite, .channelsHistory], ["c-eng"]⟩

/-- A bot of `w-acme` that may post in any public channel of it, and is in none. -/
def herald : Bot := ⟨"herald", "w-acme", [.chatWrite, .chatWritePublic], []⟩

/-- A bot of `w-acme` that may also read private channels. -/
def relay : Bot :=
  ⟨"relay", "w-acme", [.chatWrite, .channelsHistory, .groupsHistory], ["c-eng"]⟩

/-! ### Actors -/

/-- The actor query of a person. -/
def personActor (account : Account) : Query := queryOf [("actor", account.id)]

/-- The actor query of a guest, with whether the account has expired, worked
out by the application from its deactivation date. -/
def guestActor (account : Account) (expired : Value) : Query :=
  queryOf [("actor", account.id), ("expired", expired)]

/-- The actor query of a bot or a workflow token. -/
def noActor : Query := queryOf []

/-! ### Contexts -/

/-- The workspace settings, as Slack has them by default. A role type a
setting leaves out has no fact, which a pattern reads as `no`. -/
def defaults : List (Key × Value) :=
  ([("inviteApproval", "off"), ("appApproval", "off"), ("enterprise", "yes"),
    ("orgMentionChannelLocked", "no")] : List (Key × Value)) ++ settingDefaults

/-- A context: an action on a kind of entity, with facts that come first,
then the default settings. -/
def ctx (cmd kind : Value) (extra : List (Key × Value) := []) : Query :=
  queryOf ([("cmd", cmd), ("kind", kind)] ++ extra ++ defaults)

/-! ### Entities -/

/-- Whether a list has more than one member, as the application counts it. -/
def several (list : List Value) : Value := if list.length > 1 then "yes" else "no"

/-- The facts of a channel. The workspaces it is in are a list, one fact
for each, and `multiWorkspace` says whether there is more than one, which
the application counts. -/
def channelFacts (channel visibility : Value) (general archived : Value := "no")
    (postingBy : Value := "everyone")
    (invitesRestricted archiveRestricted externalInvitesRestricted : Value := "no")
    (allowChannelMentions allowEveryoneMentions : Value := "yes")
    (workspaces : List Value := ["w-acme"]) (multiWorkspace : Value := several workspaces)
    (ownerOrg : Value := "acme") : List (Key × Value) :=
  [("channel", channel), ("visibility", visibility), ("general", general),
    ("archived", archived), ("postingBy", postingBy), ("multiWorkspace", multiWorkspace),
    ("ownerOrg", ownerOrg), ("invitesRestricted", invitesRestricted),
    ("archiveRestricted", archiveRestricted),
    ("externalInvitesRestricted", externalInvitesRestricted),
    ("allowChannelMentions", allowChannelMentions),
    ("allowEveryoneMentions", allowEveryoneMentions)] ++
    workspaces.map fun workspace => ((listKey "workspace" workspace, "yes") : Key × Value)

/-- The general channel. -/
def general := channelFacts "c-general" "public" (general := "yes")
/-- A public channel. -/
def eng := channelFacts "c-eng" "public"
/-- `c-eng`, with members kept from archiving it. -/
def engLocked := channelFacts "c-eng" "public" (archiveRestricted := "yes")
/-- `c-eng`, with `@channel` and `@here` not allowed. -/
def engQuiet := channelFacts "c-eng" "public" (allowChannelMentions := "no")
/-- The general channel, with `@everyone` not allowed. -/
def generalQuiet := channelFacts "c-general" "public" (general := "yes")
  (allowEveryoneMentions := "no")
/-- A public channel few are in. -/
def design := channelFacts "c-design" "public"
/-- A private channel. -/
def plans := channelFacts "c-plans" "private"
/-- A private channel whose members may not add people. -/
def board := channelFacts "c-board" "private" (invitesRestricted := "yes")
/-- A public channel shared with `globex` and `initech`. -/
def deal := channelFacts "c-deal" "public"
/-- `c-deal`, with members kept from inviting external people. -/
def dealLocked := channelFacts "c-deal" "public" (externalInvitesRestricted := "yes")
/-- A public channel of `globex`. -/
def theirs := channelFacts "c-theirs" "public" (workspaces := ["w-globex"]) (ownerOrg := "globex")
/-- An archived channel. -/
def old := channelFacts "c-old" "public" (archived := "yes")
/-- A channel where only the people listed post. -/
def news := channelFacts "c-news" "public" (postingBy := "listed")
/-- A private channel where only the people listed post. -/
def secretNews := channelFacts "c-snews" "private" (postingBy := "listed")
/-- A channel where only owners and admins post. -/
def notices := channelFacts "c-notices" "public" (postingBy := "admins")
/-- A public channel of the workspace `w-two` of the organisation. -/
def cx := channelFacts "c-x" "public" (workspaces := ["w-two"])
/-- A public channel shared to both workspaces of the organisation. -/
def everywhere := channelFacts "c-all" "public" (workspaces := ["w-acme", "w-two"])
/-- A direct message between `mia` and `ben`. -/
def dmMiaBen := channelFacts "d-mb" "dm"
/-- A group direct message. -/
def groupDm := channelFacts "g-mbg" "groupDm"

/-- A channel as an entity. -/
def channel (facts : List (Key × Value)) : Query := queryOf facts

/-- A message in a channel, by an author: a person, or a bot. -/
def message (facts : List (Key × Value)) (author : Value) (authorKind : Value := "person") :
    Query :=
  queryOf (("author", author) :: ("authorKind", authorKind) :: facts)

/-- A membership of a channel for someone of a role. For a Single-Channel
Guest, the channel they are already in, if any, is stored on the account. -/
def membership (facts : List (Key × Value)) (role : Value) (guestChannel : List Value := []) :
    Query :=
  queryOf (("memberRole", role) :: (guestChannel.map fun c => ("guestChannel", c)) ++ facts)

/-- An account of `w-acme`, with its workspace and organisation roles, and
whether its person is in one workspace only. The application works that
out by counting the workspaces the person has an account in. -/
def account (role : Value) (orgRole : Value := "none") (personIn : List Value := ["w-acme"]) :
    Query :=
  queryOf [("account", "someone"), ("role", role), ("orgRole", orgRole),
    ("workspace", "w-acme"), ("ownerOrg", "acme"),
    ("oneWorkspace", if several personIn = "yes" then "no" else "yes")]

/-- A new direct or group direct message with one person: their id, role and
organisation, and their workspaces and channels, one fact each. -/
def dmWith (visibility : Value) (peer : Account) : Query :=
  queryOf (channelFacts "d-new" visibility ++
    [("peer", peer.id), ("peerRole", peer.role.value), ("peerOrg", peer.organisation.id),
      (listKey "peerWorkspace" peer.workspace, "yes")] ++
    peer.channels.map fun channel => ((listKey "peerIn" channel, "yes") : Key × Value))

/-- The slot of the `n`-th other person in a group, as the application names it. -/
def slot (number : Nat) : Value := "p" ++ toString number

/-- A new group direct message as a whole: the number of other people, which
the application counts, and for each of them in the stored order, their
organisation and their channels, one fact each. -/
def groupWith (others : List Account) : Query :=
  queryOf (channelFacts "g-new" "groupDm" ++
    ([("groupSize", toString others.length)] : List (Key × Value)) ++
    (others.zipIdx.flatMap fun (other, index) =>
      (listKey (slot (index + 1)) "org", other.organisation.id) ::
        other.channels.map fun channel =>
          (listKey (slot (index + 1)) (listKey "in" channel), "yes")))

/-- Whether a holder may start a group direct message with some people: one
question for each of them, and one for the group as a whole, all of which
must be answered yes. -/
def startsGroup (holder : Holder) (actor : Query) (others : List Account) : Bool :=
  (others.all fun other => decide ((policyOf holder).AllowsOperation (ctx "create" "channel")
    actor (.create (dmWith "groupDm" other)))) &&
  decide ((policyOf holder).AllowsOperation (ctx "create" "channel") actor
    (.create (groupWith others)))

/-- An app, with its approval in the workspace and more facts. -/
def app (approval : Value) (more : List (Key × Value) := []) : Query :=
  queryOf (([("app", "a1"), ("workspace", "w-acme"), ("ownerOrg", "acme"),
    ("approval", approval)] : List (Key × Value)) ++ more)

/-- A workflow of `acme`, with who may use and copy it, the people listed one fact each. -/
def workflowEntity (id use copy : Value) (users copiers : List Value := []) : Query :=
  queryOf ([("workflow", id), ("workspace", "w-acme"), ("ownerOrg", "acme"),
    ("workflowUse", use), ("workflowCopy", copy)] ++
    users.map (fun user => ((listKey "workflowUser" user, "yes") : Key × Value)) ++
    copiers.map fun copier => ((listKey "workflowCopier" copier, "yes") : Key × Value))

/-- Whether a person may run a workflow: the run itself, and one question
for each of its steps, all of which must be answered yes. -/
def runs (holder : Holder) (actor workflow : Query) (steps : List (Query × Query)) : Bool :=
  decide ((policyOf holder).AllowsEntity (ctx "run" "workflow") actor workflow) &&
    steps.all fun step => decide ((policyOf holder).AllowsOperation step.1 actor (.create step.2))

/-! ## Rules -/

/-! ### Rule 1: Only the Primary Owner deletes or transfers the workspace (Covered) -/

/-- The workspace. -/
def workspace : Query := queryOf [("workspace", "w-acme")]

example : (policyOf (.person [paula])).AllowsEntity (ctx "deleteWorkspace" "workspace")
    (personActor paula) workspace := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "deleteWorkspace" "workspace")
    (personActor olga) workspace := by decide

/-! ### Rule 2: Who changes a role depends on their role and the account's role (Covered)

An admin promotes a member to admin and manages guest roles; an owner also
promotes to owner and demotes admins; only the Primary Owner demotes owners.
A guest becomes an admin only by first becoming a member. All in the
admin's own workspace.
-/

example : (policyOf (.person [paula])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "admin")]) (personActor paula) (account "owner") := by
  decide
example : ¬ (policyOf (.person [olga])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "admin")]) (personActor olga) (account "owner") := by
  decide
example : (policyOf (.person [adam])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "admin")]) (personActor adam) (account "member") := by
  decide
example : ¬ (policyOf (.person [adam])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "member")]) (personActor adam) (account "owner") := by
  decide
example : ¬ (policyOf (.person [olga])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "admin")]) (personActor olga)
    (account "multiGuest") := by decide
-- An admin of another organisation makes no one of `acme` an admin.
example : ¬ (policyOf (.person [gus])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "admin")]) (personActor gus) (account "member") := by
  decide

/-! ### Rule 3: Who deactivates or removes an account depends on its role (Covered)

Outside an Enterprise organisation an account is deactivated; in one, it is
removed from a workspace. The table is the same: admins act on members and
guests, owners also on admins, the Primary Owner also on owners, and no one
on the Primary Owner.
-/

example : (policyOf (.person [adam])).AllowsEntity
    (ctx "deactivate" "account" [("enterprise", "no")]) (personActor adam) (account "member") := by
  decide
example : ¬ (policyOf (.person [adam])).AllowsEntity
    (ctx "deactivate" "account" [("enterprise", "no")]) (personActor adam) (account "admin") := by
  decide
example : (policyOf (.person [paula])).AllowsEntity
    (ctx "deactivate" "account" [("enterprise", "no")]) (personActor paula) (account "owner") := by
  decide
example : ¬ (policyOf (.person [paula])).AllowsEntity
    (ctx "deactivate" "account" [("enterprise", "no")]) (personActor paula)
    (account "primaryOwner") := by decide
example : (policyOf (.person [adam])).AllowsEntity (ctx "removeFromWorkspace" "account")
    (personActor adam) (account "member") := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ctx "removeFromWorkspace" "account")
    (personActor adam) (account "admin") := by decide
-- In an Enterprise organisation an admin does not deactivate.
example : ¬ (policyOf (.person [adam])).AllowsEntity (ctx "deactivate" "account")
    (personActor adam) (account "member") := by decide

/-! ### Rule 4: A deactivated account may do nothing (Covered)

`deactivated_allows_nothing` proves it for every person.
-/

example : (policyOf (.person [ben])).AllowsEntity (ctx "load" "message") (personActor ben)
    (message eng "mia") := by decide
example : ¬ (policyOf (.person [dora])).AllowsEntity (ctx "load" "message") (personActor dora)
    (message eng "mia") := by decide

/-! ### Rule 5: A person invited and not yet joined only accepts the invitation (Covered) -/

example : (policyOf (.person [nina])).AllowsEntity
    (ctx "accept" "invitation" [("invitationLive", "yes")]) (personActor nina)
    (queryOf [("invitation", "inv-7")]) := by decide
example : ¬ (policyOf (.person [nina])).AllowsEntity (ctx "join" "channel") (personActor nina)
    (channel design) := by decide
example : ¬ (policyOf (.person [nina])).AllowsOperation (ctx "create" "invitation")
    (personActor nina)
    (.create (queryOf [("invitation", "inv-1"), ("invitationRole", "member"),
      ("workspace", "w-acme")])) := by decide
example : ¬ (policyOf (.person [nina])).AllowsEntity (ctx "install" "app") (personActor nina)
    (app "none") := by decide

/-! ### Rule 6: A guest whose deactivation date has passed may do nothing (Computed fact)

The application works out `expired` (`yes` or `no`) on the guest's actor
query, from the date set on the account and the clock
(`no_policy_sees_deadline`). `expired_guest_allows_nothing` proves the rule
for every guest.
-/

example : (policyOf (.person [gina])).AllowsEntity (ctx "load" "message")
    (guestActor gina "no") (message eng "mia") := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ctx "load" "message")
    (guestActor gina "yes") (message eng "mia") := by decide

/-! ### Rule 7: Members add only Multi-Channel Guests, to private channels (Covered)

Owners and admins add guests to any public channel of their workspace, and
to the channels they are in. A member adds a Multi-Channel Guest only to a
private channel they are in.
-/

example : (policyOf (.person [mia])).AllowsOperation (ctx "create" "membership")
    (personActor mia) (.create (membership plans "multiGuest")) := by decide
example : ¬ (policyOf (.person [mia])).AllowsOperation (ctx "create" "membership")
    (personActor mia) (.create (membership eng "multiGuest")) := by decide
example : (policyOf (.person [adam])).AllowsOperation (ctx "create" "membership")
    (personActor adam) (.create (membership design "multiGuest")) := by decide
-- Adam is not in the private `c-plans`, and adds no one to it.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ctx "create" "membership")
    (personActor adam) (.create (membership plans "multiGuest")) := by decide

/-! ### Rule 8: A Single-Channel Guest is added to a channel only while in no other (Covered)

A limit of one. The channel the guest is in is stored on the account and
passed as `guestChannel`, and an exclusion of `guestChannel: *` around the
whole policy refuses the addition while there is one.
-/

example : (policyOf (.person [adam])).AllowsOperation (ctx "create" "membership")
    (personActor adam) (.create (membership eng "singleGuest")) := by decide
example : ¬ (policyOf (.person [adam])).AllowsOperation (ctx "create" "membership")
    (personActor adam) (.create (membership eng "singleGuest" ["c-design"])) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "create" "membership")
    (personActor ben) (.create (membership eng "singleGuest")) := by decide

/-! ### Rule 9: A guest becomes a member only if in one workspace (Computed fact)

The owners and admins of a workspace change a guest to a member, or a
member to a guest, only if the person is in one workspace. Org Owners and
Org Admins make a guest a member whatever the workspaces, and make no one a
guest by a change of role.

That the person is in no workspace other than this one relates each of
their workspaces to this one, and no policy relates two facts
(`Policy.no_policy_relates_two_keys`). The builder compares no two values
either, so it cannot leave this workspace out of a list. The application
counts the person's accounts and passes `oneWorkspace`.
-/

/-- An account of `w-acme` whose person is in `w-two` as well. -/
def inTwo (role : Value) : Query := account role (personIn := ["w-acme", "w-two"])

example : (policyOf (.person [adam])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "member")])
    (personActor adam) (account "multiGuest") := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "member")])
    (personActor adam) (inTwo "multiGuest") := by decide
example : (policyOf (.person [adam])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "singleGuest")])
    (personActor adam) (account "member") := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "singleGuest")])
    (personActor adam) (inTwo "member") := by decide
-- Oscar, an Org Owner, makes a guest a member whatever workspaces the person is in. He
-- makes no one a guest by a change of role, in one workspace or in several.
example : (policyOf (.person [oscar])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "member")])
    (personActor oscar) (inTwo "multiGuest") := by decide
example : (policyOf (.person [oscar])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "member")])
    (personActor oscar) (account "singleGuest") := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "multiGuest")])
    (personActor oscar) (account "member") := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "multiGuest")])
    (personActor oscar) (inTwo "member") := by decide
-- With the fact missing, an admin changes no one between member and guest.
example : ¬ (policyOf (.person [adam])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "member")]) (personActor adam)
    (queryOf [("account", "someone"), ("role", "multiGuest"), ("orgRole", "none"),
      ("workspace", "w-acme"), ("ownerOrg", "acme")]) := by decide
-- The change between the two guest roles asks for no such thing.
example : (policyOf (.person [adam])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "singleGuest")])
    (personActor adam) (inTwo "multiGuest") := by decide

/-! ### Rule 10: Members invite new members unless invitations need admin approval (Covered) -/

/-- An invitation to join as a member. -/
def memberInvitation : Query :=
  queryOf [("invitation", "inv-9"), ("invitationRole", "member"), ("workspace", "w-acme")]

/-- An invitation to join as a guest. -/
def guestInvitation : Query :=
  queryOf [("invitation", "inv-8"), ("invitationRole", "multiGuest"), ("workspace", "w-acme")]

example : (policyOf (.person [ben])).AllowsOperation (ctx "create" "invitation")
    (personActor ben) (.create memberInvitation) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation
    (ctx "create" "invitation" [("inviteApproval", "on")]) (personActor ben)
    (.create memberInvitation) := by decide
example : (policyOf (.person [adam])).AllowsOperation
    (ctx "create" "invitation" [("inviteApproval", "on")]) (personActor adam)
    (.create memberInvitation) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ctx "create" "invitation")
    (guestActor gina "no") (.create memberInvitation) := by decide

/-! ### Rule 11: Only owners and admins invite guests (Covered) -/

example : (policyOf (.person [adam])).AllowsOperation (ctx "create" "invitation")
    (personActor adam) (.create guestInvitation) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "create" "invitation")
    (personActor ben) (.create guestInvitation) := by decide

/-! ### Rule 12: An invitation is accepted only within 30 days of being sent (Computed fact)

The application works out `invitationLive` (`yes` or `no`) from when the
invitation was sent or last resent, and the clock (`no_policy_sees_deadline`).
-/

example : (policyOf (.person [nina])).AllowsEntity
    (ctx "accept" "invitation" [("invitationLive", "yes")]) (personActor nina)
    (queryOf [("invitation", "inv-7")]) := by decide
example : ¬ (policyOf (.person [nina])).AllowsEntity
    (ctx "accept" "invitation" [("invitationLive", "no")]) (personActor nina)
    (queryOf [("invitation", "inv-7")]) := by decide

/-! ### Rule 13: Members see and join public channels of their workspace (Covered) -/

example : (policyOf (.person [ben])).AllowsEntity (ctx "join" "channel") (personActor ben)
    (channel design) := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ctx "join" "channel")
    (guestActor gina "no") (channel design) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "join" "channel") (personActor ben)
    (channel theirs) := by decide
example : (policyOf (.person [ben])).AllowsEntity (ctx "load" "message") (personActor ben)
    (message design "mia") := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ctx "load" "message")
    (guestActor gina "no") (message design "mia") := by decide

/-! ### Rule 14: A setting says who makes a channel for several workspaces (Computed fact)

A channel of an Enterprise organisation may be in several of its
workspaces, a list passed one fact each (`workspace.w-two: yes`). The
organisation's setting says which role types create such a channel: by
default Org Owners and Org Admins. The members of each of its workspaces
see and join it. Anyone else creates a channel in their own workspace and
in no other.

A member's grant names their own workspace. It cannot say that the channel
lists no workspace other than that one: a pattern asks only for the facts
it names, an exclusion would have to name each other workspace, and the
builder compares no two values to tell which those are
(`Policy.no_policy_relates_two_keys`). The application counts the
workspaces a new channel lists and passes `multiWorkspace`.
-/

/-- A member of the workspace `w-two`. -/
def wes : Account := { plain "wes" .member with workspace := "w-two" }

example : (policyOf (.person [ben])).AllowsEntity (ctx "join" "channel") (personActor ben)
    (channel everywhere) := by decide
example : (policyOf (.person [wes])).AllowsEntity (ctx "join" "channel") (personActor wes)
    (channel everywhere) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "join" "channel") (personActor ben)
    (channel cx) := by decide
example : (policyOf (.person [oscar])).AllowsOperation (ctx "create" "channel")
    (personActor oscar) (.create (channel everywhere)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "create" "channel")
    (personActor ben) (.create (channel everywhere)) := by decide
example : (policyOf (.person [ben])).AllowsOperation (ctx "create" "channel")
    (personActor ben) (.create (channel (channelFacts "c-new" "public"))) := by decide
-- Ben names two workspaces: the application counts them, and he is refused.
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "create" "channel")
    (personActor ben)
    (.create (channel (channelFacts "c-new" "public" (workspaces := ["w-acme", "w-two"])))) := by
  decide
-- The policy rests on that count. Were the same channel passed with `multiWorkspace: no`,
-- Ben's grant on his own workspace would allow it.
example : (policyOf (.person [ben])).AllowsOperation (ctx "create" "channel")
    (personActor ben)
    (.create (channel (channelFacts "c-new" "public" (workspaces := ["w-acme", "w-two"])
      (multiWorkspace := "no")))) := by decide
-- Wes, of `w-two`, creates no channel of `w-acme` alone.
example : ¬ (policyOf (.person [wes])).AllowsOperation (ctx "create" "channel")
    (personActor wes) (.create (channel (channelFacts "c-new" "public"))) := by decide
-- An organisation role makes channels for several workspaces, and no direct message.
example : ¬ (policyOf (.person [oscar])).AllowsOperation (ctx "create" "channel")
    (personActor oscar)
    (.create (channel (channelFacts "d-all" "dm" (workspaces := ["w-acme", "w-two"])))) := by
  decide
-- The setting is a choice of role types. With the box of the organisation's roles
-- unticked, Oscar is refused; with the members' box ticked, Ben creates the channel.
example : ¬ (policyOf (.person [oscar])).AllowsOperation
    (ctx "create" "channel" [("createMultiWorkspace.orgAdmin", "no")])
    (personActor oscar) (.create (channel everywhere)) := by decide
example : (policyOf (.person [ben])).AllowsOperation
    (ctx "create" "channel" [("createMultiWorkspace.member", "yes")])
    (personActor ben) (.create (channel everywhere)) := by decide
-- Ben's own workspace is among those the channel lists. Wes, of `w-two`, creates no
-- channel of `w-acme` and `w-other`, and a guest none under any box.
example : ¬ (policyOf (.person [wes])).AllowsOperation
    (ctx "create" "channel" [("createMultiWorkspace.member", "yes")])
    (personActor wes)
    (.create (channel (channelFacts "c-new" "public" (workspaces := ["w-acme", "w-other"])))) := by
  decide
example : ¬ (policyOf (.person [gina])).AllowsOperation
    (ctx "create" "channel"
      [("createMultiWorkspace.multiGuest", "yes"), ("createPrivate.multiGuest", "yes")])
    (guestActor gina "no")
    (.create (channel (channelFacts "c-new" "private" (workspaces := ["w-acme", "w-two"])))) := by
  decide

/-! ### Rule 15: Private channels and direct messages are reached by their members (Covered)

A private channel, a direct message and a group direct message are reached
only by their members.
-/

example : (policyOf (.person [mia])).AllowsEntity (ctx "load" "message") (personActor mia)
    (message plans "olga") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "load" "message") (personActor ben)
    (message plans "olga") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "load" "message") (personActor olga)
    (message dmMiaBen "mia") := by decide
example : (policyOf (.person [gina])).AllowsEntity (ctx "load" "message")
    (guestActor gina "no") (message plans "olga") := by decide
-- A list of messages shows those of the channels the actor is in.
example : ((policyOf (.person [ben])).visible (ctx "load" "message") (personActor ben)
      [message plans "olga", message dmMiaBen "mia", message groupDm "adam"]).map
        (· "channel") = ([some "d-mb", some "g-mbg"] : List (Option Value)) := by decide

/-! ### Rule 16: Who creates a channel is a setting of role types (Covered)

By default owners, admins and members create both kinds. The guest table
marks private channels for Multi-Channel Guests "only if a Workspace Owner
chooses", so that box is not ticked by default.
-/

/-- A new public channel. -/
def newPublic : Query := channel (channelFacts "c-new" "public")
/-- A new private channel. -/
def newPrivate : Query := channel (channelFacts "c-new" "private")

example : (policyOf (.person [ben])).AllowsOperation (ctx "create" "channel") (personActor ben)
    (.create newPublic) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation
    (ctx "create" "channel" [("createPublic.member", "no")]) (personActor ben)
    (.create newPublic) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ctx "create" "channel")
    (guestActor gina "no") (.create newPrivate) := by decide
example : (policyOf (.person [gina])).AllowsOperation
    (ctx "create" "channel" [("createPrivate.multiGuest", "yes")]) (guestActor gina "no")
    (.create newPrivate) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation
    (ctx "create" "channel" [("createPrivate.multiGuest", "yes")]) (guestActor gina "no")
    (.create newPublic) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation
    (ctx "create" "channel" [("createPrivate.member", "no")]) (personActor ben)
    (.create newPrivate) := by decide

/-! ### Rule 17: A member adds people to a channel unless it restricts invitations (Covered)

Then only owners, admins and the channel's managers may. Only people of the
organisation that owns the channel add people this way.
-/

/-- `mia` in the restricted channel, as its manager. -/
def miaOnBoard : Account := { mia with channels := ["c-board"], managed := ["c-board"] }

/-- `ben` in the restricted channel. -/
def benOnBoard : Account := { ben with channels := ["c-board"] }

example : (policyOf (.person [ben])).AllowsOperation (ctx "create" "membership")
    (personActor ben) (.create (membership eng "member")) := by decide
example : ¬ (policyOf (.person [benOnBoard])).AllowsOperation (ctx "create" "membership")
    (personActor ben) (.create (membership board "member")) := by decide
example : (policyOf (.person [miaOnBoard])).AllowsOperation (ctx "create" "membership")
    (personActor mia) (.create (membership board "member")) := by decide
example : ¬ (policyOf (.person [xena])).AllowsOperation (ctx "create" "membership")
    (personActor xena) (.create (membership deal "member")) := by decide

/-! ### Rule 18: Owners, admins and Channel Managers restrict who adds people (Covered)

They do so for the channels they are in, and managers for the channels
assigned to them.
-/

example : (policyOf (.person [mia])).AllowsEntity (ctx "restrictInvites" "channel")
    (personActor mia) (channel eng) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ctx "restrictInvites" "channel")
    (personActor adam) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "restrictInvites" "channel")
    (personActor ben) (channel eng) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ctx "restrictInvites" "channel")
    (personActor mia) (channel plans) := by decide

/-! ### Rule 19: Who removes people depends on the channel's type, settings and managers (Covered)

Two settings, for public and for private channels, tick role types, each
for the channels a person is in; by default owners and admins remove people
from public channels, and members of a private channel from it. A Channel
Manager removes people from the channels assigned to them.
-/

example : (policyOf (.person [adam])).AllowsOperation (ctx "remove" "membership")
    (personActor adam) (.remove (membership eng "member")) := by decide
-- Adam is not in `c-design`: the setting is for "public channels they're a member of".
example : ¬ (policyOf (.person [adam])).AllowsOperation (ctx "remove" "membership")
    (personActor adam) (.remove (membership design "member")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "remove" "membership")
    (personActor ben) (.remove (membership eng "member")) := by decide
example : (policyOf (.person [ben])).AllowsOperation
    (ctx "remove" "membership" [("removeFromPublic.member", "yes")])
    (personActor ben) (.remove (membership eng "member")) := by decide
example : (policyOf (.person [mia])).AllowsOperation (ctx "remove" "membership")
    (personActor mia) (.remove (membership eng "member")) := by decide
example : (policyOf (.person [mia])).AllowsOperation (ctx "remove" "membership")
    (personActor mia) (.remove (membership plans "member")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ctx "remove" "membership")
    (guestActor gina "no") (.remove (membership plans "member")) := by decide

/-! ### Rule 20: Members archive and unarchive channels they are in, by a setting (Covered)

Two settings tick role types, one for archiving and one for unarchiving;
by default owners, admins and members.
-/

/-- `ben`, who was in the archived channel. -/
def benInOld : Account := { ben with channels := ["c-old"] }

example : (policyOf (.person [ben])).AllowsEntity (ctx "archive" "channel") (personActor ben)
    (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "archive" "channel" [("archive.member", "no")]) (personActor ben) (channel eng) := by
  decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ctx "archive" "channel")
    (guestActor gina "no") (channel eng) := by decide
example : (policyOf (.person [benInOld])).AllowsEntity (ctx "unarchive" "channel")
    (personActor ben) (channel old) := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsEntity
    (ctx "unarchive" "channel" [("unarchive.member", "no")]) (personActor ben)
    (channel old) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "unarchive" "channel")
    (personActor ben) (channel old) := by decide

/-! ### Rule 21: A Channel Manager may keep members from archiving their channel (Covered)

In an Enterprise organisation. Then owners, admins and the managers still
may.
-/

example : (policyOf (.person [mia])).AllowsEntity (ctx "restrictArchiving" "channel")
    (personActor mia) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "restrictArchiving" "channel")
    (personActor ben) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "archive" "channel") (personActor ben)
    (channel engLocked) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ctx "archive" "channel") (personActor adam)
    (channel engLocked) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ctx "archive" "channel") (personActor mia)
    (channel engLocked) := by decide

/-! ### Rule 22: Who deletes and who renames a channel are settings of role types (Covered)

By default owners and admins, across the public channels of their
workspace, and anyone whose box is ticked in the channels they are in. A
private channel is deleted or renamed only by someone in it: an owner or
admin who is not in it does not read it either (rule 15).
-/

example : (policyOf (.person [adam])).AllowsOperation (ctx "remove" "channel")
    (personActor adam) (.remove (channel eng)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "remove" "channel")
    (personActor ben) (.remove (channel eng)) := by decide
example : (policyOf (.person [ben])).AllowsOperation
    (ctx "remove" "channel" [("deleteChannel.member", "yes")]) (personActor ben)
    (.remove (channel eng)) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ctx "rename" "channel") (personActor adam)
    (channel design) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "rename" "channel") (personActor ben)
    (channel eng) := by decide
example : (policyOf (.person [ben])).AllowsEntity
    (ctx "rename" "channel" [("rename.member", "yes")]) (personActor ben) (channel eng) := by
  decide
-- Adam, an admin, is not in the private `c-plans`: he neither deletes nor renames it.
-- Olga, an owner who is in it, does both.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ctx "remove" "channel")
    (personActor adam) (.remove (channel plans)) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ctx "rename" "channel") (personActor adam)
    (channel plans) := by decide
example : (policyOf (.person [olga])).AllowsOperation (ctx "remove" "channel")
    (personActor olga) (.remove (channel plans)) := by decide
example : (policyOf (.person [olga])).AllowsEntity (ctx "rename" "channel") (personActor olga)
    (channel plans) := by decide
-- An admin of another organisation deletes or renames no channel of `acme`.
example : ¬ (policyOf (.person [gus])).AllowsOperation (ctx "remove" "channel")
    (personActor gus) (.remove (channel deal)) := by decide
example : ¬ (policyOf (.person [gus])).AllowsOperation (ctx "remove" "channel")
    (personActor gus) (.remove (channel design)) := by decide
example : ¬ (policyOf (.person [gus])).AllowsEntity (ctx "rename" "channel") (personActor gus)
    (channel deal) := by decide

/-! ### Rule 23: A Channel Manager archives and renames the channels assigned to them (Covered)

Whatever the settings tick.
-/

example : (policyOf (.person [mia])).AllowsEntity
    (ctx "archive" "channel" [("archive.member", "no")]) (personActor mia) (channel eng) := by
  decide
example : (policyOf (.person [mia])).AllowsEntity (ctx "rename" "channel") (personActor mia)
    (channel eng) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ctx "rename" "channel") (personActor mia)
    (channel plans) := by decide

/-! ### Rule 24: Managers make a channel private if their role may create one (Covered)

Who else converts a public channel to private is a setting of role types, by
default owners and admins. The manager's grant is put with the role's by
`Permission.both`.
-/

example : (policyOf (.person [mia])).AllowsEntity (ctx "convertToPrivate" "channel")
    (personActor mia) (channel eng) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity
    (ctx "convertToPrivate" "channel" [("createPrivate.member", "no")]) (personActor mia)
    (channel eng) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ctx "convertToPrivate" "channel")
    (personActor adam) (channel design) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "convertToPrivate" "channel")
    (personActor ben) (channel eng) := by decide

/-! ### Rule 25: Who converts a private channel to public is a setting of role types (Covered)

By default Workspace Owners, in the channels they are in, and Org Owners
and Org Admins, across their organisation.
-/

/-- `adam` in the private channel. -/
def adamInPlans : Account := { adam with channels := ["c-plans"] }

example : (policyOf (.person [olga])).AllowsEntity (ctx "convertToPublic" "channel")
    (personActor olga) (channel plans) := by decide
example : ¬ (policyOf (.person [adamInPlans])).AllowsEntity (ctx "convertToPublic" "channel")
    (personActor adam) (channel plans) := by decide
example : (policyOf (.person [oscar])).AllowsEntity (ctx "convertToPublic" "channel")
    (personActor oscar) (channel plans) := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ctx "convertToPublic" "channel" [("convertToPublic.orgAdmin", "no")])
    (personActor oscar) (channel plans) := by decide

/-! ### Rule 26: The general channel is kept whole, whoever asks (Covered)

It is not archived, deleted, made private or left, no one is removed from it,
and no external people are invited to it. An exclusion around the whole
policy. `general_never_archived` proves the first for every holder.
-/

example : (policyOf (.person [paula])).AllowsOperation (ctx "remove" "channel")
    (personActor paula) (.remove (channel eng)) := by decide
example : ¬ (policyOf (.person [paula])).AllowsOperation (ctx "remove" "channel")
    (personActor paula) (.remove (channel general)) := by decide
example : (policyOf (.person [ben])).AllowsEntity (ctx "leave" "channel") (personActor ben)
    (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "leave" "channel") (personActor ben)
    (channel general) := by decide
example : ¬ (policyOf (.person [adam])).AllowsOperation (ctx "remove" "membership")
    (personActor adam) (.remove (membership general "member")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "connectInvite" "channel")
    (personActor ben) (channel general) := by decide

/-! ### Rule 27: Owners, admins and managers assign managers in their channels (Covered) -/

example : (policyOf (.person [adam])).AllowsEntity (ctx "assignManager" "channel")
    (personActor adam) (channel eng) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ctx "assignManager" "channel")
    (personActor adam) (channel plans) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ctx "assignManager" "channel")
    (personActor mia) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "assignManager" "channel")
    (personActor ben) (channel eng) := by decide
-- A Channel Manager of `c-board` who is not in it assigns no manager there, and still
-- renames it.
example : ¬ (policyOf (.person [{ ben with managed := ["c-board"] }])).AllowsEntity
    (ctx "assignManager" "channel") (personActor ben) (channel board) := by decide
example : (policyOf (.person [{ ben with managed := ["c-board"] }])).AllowsEntity
    (ctx "rename" "channel") (personActor ben) (channel board) := by decide
-- An Org Owner or Org Admin assigns managers in a channel they are in, and in no other.
example : (policyOf (.person [{ oscar with channels := ["c-eng"] }])).AllowsEntity
    (ctx "assignManager" "channel") (personActor oscar) (channel eng) := by decide
example : (policyOf (.person [{ oona with channels := ["c-eng"] }])).AllowsEntity
    (ctx "assignManager" "channel") (personActor oona) (channel eng) := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ctx "assignManager" "channel") (personActor oscar) (channel eng) := by decide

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

example : (policyOf (.person [ben])).AllowsOperation (ctx "create" "message") (personActor ben)
    (.create (message eng "ben")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "create" "message")
    (personActor ben) (.create (message eng "mia")) := by decide
example : ¬ (policyOf (.person [benInNotices])).AllowsOperation (ctx "create" "message")
    (personActor ben) (.create (message notices "ben")) := by decide
example : (policyOf (.person [adamInNotices])).AllowsOperation (ctx "create" "message")
    (personActor adam) (.create (message notices "adam")) := by decide
example : (policyOf (.person [miaInNews])).AllowsOperation (ctx "create" "message")
    (personActor mia) (.create (message news "mia")) := by decide
example : ¬ (policyOf (.person [benInNotices])).AllowsOperation (ctx "create" "message")
    (personActor ben) (.create (message news "ben")) := by decide
-- Listed, but not in the channel.
example : ¬ (policyOf (.person [mia])).AllowsOperation (ctx "create" "message")
    (personActor mia) (.create (message news "mia")) := by decide
example : ¬ (policyOf (.person [miaListedSecret])).AllowsOperation (ctx "create" "message")
    (personActor mia) (.create (message secretNews "mia")) := by decide

/-! ### Rule 29: Who sets a channel's posting permission (Covered)

A setting of role types, by default owners, admins and members, in a
channel they are in, and the channel's managers. In a Slack Connect channel
only people of the organisation that owns it.
-/

example : (policyOf (.person [ben])).AllowsEntity (ctx "setPosting" "channel")
    (personActor ben) (channel eng) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "setPosting" "channel" [("setPosting.member", "no")]) (personActor ben)
    (channel eng) := by decide
example : (policyOf (.person [mia])).AllowsEntity
    (ctx "setPosting" "channel" [("setPosting.member", "no")]) (personActor mia)
    (channel eng) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ctx "setPosting" "channel")
    (personActor mia) (channel deal) := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ctx "setPosting" "channel")
    (personActor xena) (channel deal) := by decide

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

example : (policyOf (.person [paulaInOld])).AllowsOperation (ctx "create" "message")
    (personActor paula) (.create (message eng "paula")) := by decide
example : ¬ (policyOf (.person [paulaInOld])).AllowsOperation (ctx "create" "message")
    (personActor paula) (.create (message old "paula")) := by decide
example : (policyOf (.person [paulaInOld])).AllowsEntity (ctx "load" "message")
    (personActor paula) (message old "ben") := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsOperation (ctx "create" "membership")
    (personActor ben) (.create (membership old "member")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "join" "channel") (personActor ben)
    (channel old) := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsEntity (ctx "setPosting" "channel")
    (personActor ben) (channel old) := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsEntity (ctx "connectInvite" "channel")
    (personActor ben) (channel old) := by decide
example : ¬ (policyOf (.person [adamInOld])).AllowsEntity (ctx "rename" "channel")
    (personActor adam) (channel old) := by decide
example : ¬ (policyOf (.person [benInOld])).AllowsEntity
    (ctx "addApp" "channel" [("app", "a1"), ("appWhere", "all")]) (personActor ben)
    (channel old) := by decide
example : (policyOf (.person [adamInOld])).AllowsOperation (ctx "remove" "channel")
    (personActor adam) (.remove (channel old)) := by decide

/-! ### Rule 31: `@channel` and `@here` follow a setting of role types (Covered)

By default owners, admins and members, and not guests. A bot or a token with
`chat:write` uses them where it may post. The role is the one the person
holds in the channel's workspace, or in their own for a Slack Connect
channel they are in. A message with a mention is two checks, the post and
the mention: the mention check alone does not ask that the person is in the
channel.
-/

/-- The context of `@channel` in a channel of fewer than 10,000. -/
def mentioning (more : List (Key × Value) := []) : Query :=
  ctx "mention" "message" (([("mention", "channel"), ("largeChannel", "no")] : Pattern) ++ more)

example : (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message eng "ben") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (mentioning [("mentionChannel.member", "no")])
    (personActor ben) (message eng "ben") := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity mentioning (guestActor gina "no")
    (message eng "gina") := by decide
example : (policyOf (.person [gina])).AllowsEntity
    (mentioning [("mentionChannel.multiGuest", "yes")]) (guestActor gina "no")
    (message eng "gina") := by decide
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
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "create" "message")
    (personActor ben) (.create (message plans "ben")) := by decide

/-! ### Rule 32: A channel's posting permission may turn its mentions off (Covered)

`@channel` and `@here` in any channel, `@everyone` in the general channel.
-/

example : ¬ (policyOf (.person [ben])).AllowsEntity mentioning (personActor ben)
    (message engQuiet "ben") := by decide
example : ¬ (policyOf (.bot helper)).AllowsEntity mentioning noActor
    (message engQuiet "helper") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "mention" "message" [("mention", "everyone")]) (personActor ben)
    (message generalQuiet "ben") := by decide
example : (policyOf (.person [ben])).AllowsEntity
    (ctx "mention" "message" [("mention", "everyone")]) (personActor ben)
    (message general "ben") := by decide

/-! ### Rule 33: In channels of 10,000 or more only admins use `@channel` (Computed fact)

In an Enterprise organisation, in a channel of 10,000 members or more, only
owners and admins use `@channel` and `@here`, each where their role holds
(rule 31). The application counts the channel's members and passes
`largeChannel`: a count against a threshold, and no policy puts two numbers
in order (`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf (.person [adam])).AllowsEntity
    (ctx "mention" "message" [("mention", "channel"), ("largeChannel", "yes")])
    (personActor adam) (message eng "adam") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "mention" "message" [("mention", "channel"), ("largeChannel", "yes")])
    (personActor ben) (message eng "ben") := by decide
-- Where the workspace is not part of an Enterprise organisation, a member uses it in a
-- large channel too.
example : (policyOf (.person [ben])).AllowsEntity
    (ctx "mention" "message"
      [("mention", "channel"), ("largeChannel", "yes"), ("enterprise", "no")])
    (personActor ben) (message eng "ben") := by decide
-- A role holds in its own workspace. Adam is an admin in `w-acme` and a member in `w-two`:
-- in a large channel of `w-two` he may post, and may not use `@channel`.
example : (policyOf (.person [adam, adamInTwo])).AllowsOperation (ctx "create" "message")
    (personActor adam) (.create (message cx "adam")) := by decide
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsEntity
    (ctx "mention" "message" [("mention", "channel"), ("largeChannel", "yes")])
    (personActor adam) (message cx "adam") := by decide
example : (policyOf (.person [adam, adamInTwo])).AllowsEntity
    (ctx "mention" "message" [("mention", "channel"), ("largeChannel", "yes")])
    (personActor adam) (message eng "adam") := by decide
-- Nor does his admin role there decide the setting of `w-two`: with the members' box
-- unticked he is refused in `c-x`.
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsEntity
    (mentioning [("mentionChannel.member", "no")]) (personActor adam) (message cx "adam") := by
  decide

/-! ### Rule 34: `@everyone` is only for the general channel, by a setting (Covered)

The setting ticks role types; by default owners, admins and members.
-/

example : (policyOf (.person [ben])).AllowsEntity
    (ctx "mention" "message" [("mention", "everyone")]) (personActor ben)
    (message general "ben") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "mention" "message" [("mention", "everyone")]) (personActor ben)
    (message eng "ben") := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity
    (ctx "mention" "message" [("mention", "everyone")]) (guestActor gina "no")
    (message general "gina") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "mention" "message" [("mention", "everyone"), ("mentionEveryone.member", "no")])
    (personActor ben) (message general "ben") := by decide

/-! ### Rule 35: A person edits their own message within the window a setting sets (Computed fact)

The setting is any time, never, or up to a time. The application works out
`editWindowOpen` from the setting, the time the message was sent, and the
clock (`no_policy_sees_deadline`). Which fields an edit changes is not
checked: the update is two checks (`Policy.AllowsOperation.update_mix`).
-/

example : (policyOf (.person [ben])).AllowsOperation
    (ctx "update" "message" [("editWindowOpen", "yes")]) (personActor ben)
    (.update (message eng "ben") (message eng "ben")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation
    (ctx "update" "message" [("editWindowOpen", "no")]) (personActor ben)
    (.update (message eng "ben") (message eng "ben")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation
    (ctx "update" "message" [("editWindowOpen", "yes")]) (personActor ben)
    (.update (message eng "mia") (message eng "mia")) := by decide
-- The failing: an edit that moves ben's message into a private channel he is not in passes.
example : (policyOf (.person [ben])).AllowsOperation
    (ctx "update" "message" [("editWindowOpen", "yes")]) (personActor ben)
    (.update (message eng "ben") (message plans "ben")) := by decide
-- Ben holds no account in `w-two`, and edits no message there, even one that names him.
example : ¬ (policyOf (.person [ben])).AllowsOperation
    (ctx "update" "message" [("editWindowOpen", "yes")]) (personActor ben)
    (.update (message cx "ben") (message cx "ben")) := by decide

/-! ### Rule 36: A person deletes their own message if a setting ticks their role type (Covered)

The role is the one the person holds in the channel's workspace, or in their
own for a Slack Connect channel they are in.
-/

example : (policyOf (.person [gina])).AllowsOperation (ctx "remove" "message")
    (guestActor gina "no") (.remove (message eng "gina")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation
    (ctx "remove" "message" [("deleteOwn.multiGuest", "no")]) (guestActor gina "no")
    (.remove (message eng "gina")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ctx "remove" "message")
    (guestActor gina "no") (.remove (message eng "ben")) := by decide
-- A role holds in its own workspace. With the members' box unticked, Adam, an admin in
-- `w-acme` and a member in `w-two`, deletes his own message in `c-eng` and not in `c-x`.
example : (policyOf (.person [adam, adamInTwo])).AllowsOperation
    (ctx "remove" "message" [("deleteOwn.member", "no")]) (personActor adam)
    (.remove (message eng "adam")) := by decide
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsOperation
    (ctx "remove" "message" [("deleteOwn.member", "no")]) (personActor adam)
    (.remove (message cx "adam")) := by decide
-- Xena, of another organisation, deletes her own message in the shared channel she is in.
example : (policyOf (.person [xena])).AllowsOperation (ctx "remove" "message")
    (personActor xena) (.remove (message deal "xena")) := by decide

/-! ### Rule 37: Owners and admins delete others' messages, but not in a DM (Covered)

They do so in public and private channels and group direct messages they
are in, of their own organisation, and only in a workspace where they hold
that role: a person holds one account record for each workspace.
-/

/-- `adam` in a direct message. -/
def adamInDm : Account := { adam with channels := ["c-eng", "g-mbg", "d-mb"] }

/-- `adam`, admin of `w-acme`, as if one record held his channel in `w-two`. -/
def adamOneRecord : Account := { adam with channels := ["c-eng", "c-x"] }

example : (policyOf (.person [adam])).AllowsOperation (ctx "remove" "message")
    (personActor adam) (.remove (message groupDm "ben")) := by decide
example : ¬ (policyOf (.person [adamInDm])).AllowsOperation (ctx "remove" "message")
    (personActor adam) (.remove (message dmMiaBen "ben")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "remove" "message")
    (personActor ben) (.remove (message groupDm "mia")) := by decide
example : ¬ (policyOf (.person [gus])).AllowsOperation (ctx "remove" "message")
    (personActor gus) (.remove (message deal "mia")) := by decide
-- One record for both workspaces would carry the admin role into `w-two`.
example : (policyOf (.person [adamOneRecord])).AllowsOperation (ctx "remove" "message")
    (personActor adam) (.remove (message cx "ben")) := by decide
-- One record for each workspace does not.
example : ¬ (policyOf (.person [adam, adamInTwo])).AllowsOperation (ctx "remove" "message")
    (personActor adam) (.remove (message cx "ben")) := by decide
example : (policyOf (.person [adam, adamInTwo])).AllowsOperation (ctx "remove" "message")
    (personActor adam) (.remove (message groupDm "ben")) := by decide

/-! ### Rule 38: Members delete bot messages in the channels they are in; guests do not (Covered) -/

example : (policyOf (.person [ben])).AllowsOperation (ctx "remove" "message")
    (personActor ben) (.remove (message eng "helper" "bot")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "remove" "message")
    (personActor ben) (.remove (message eng "mia")) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ctx "remove" "message")
    (guestActor gina "no") (.remove (message eng "helper" "bot")) := by decide

/-! ### Rule 39: A guest starts a DM only with someone who shares a channel (Covered)

The person written to has their channels passed one fact each
(`peerIn.c-eng: yes`), and each membership of the guest gives a pattern
that names its channel.
-/

example : (policyOf (.person [gina])).AllowsOperation (ctx "create" "channel")
    (guestActor gina "no") (.create (dmWith "dm" ben)) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ctx "create" "channel")
    (guestActor gina "no") (.create (dmWith "dm" paula)) := by decide
example : ¬ (policyOf (.person [sam])).AllowsOperation (ctx "create" "channel")
    (guestActor sam "no") (.create (dmWith "dm" olga)) := by decide
example : (policyOf (.person [sam])).AllowsOperation (ctx "create" "channel")
    (guestActor sam "no") (.create (dmWith "dm" ben)) := by decide

/-! ### Rule 40: A member writes to a guest only in a shared workspace (Covered)

A member starts a direct or group direct message with anyone of their
organisation, a guest included, even with no channel in common. In an
Enterprise organisation, with a guest only if they share a workspace. The
group direct message is held to the same condition, one question for each
person.
-/

example : (policyOf (.person [ben])).AllowsOperation (ctx "create" "channel")
    (personActor ben) (.create (dmWith "dm" gina)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "create" "channel")
    (personActor ben) (.create (dmWith "dm" gail)) := by decide
example : (policyOf (.person [ben])).AllowsOperation
    (ctx "create" "channel" [("enterprise", "no")]) (personActor ben)
    (.create (dmWith "dm" gail)) := by decide
example : startsGroup (.person [ben]) (personActor ben) [gina, olga] = true := by decide
example : startsGroup (.person [ben]) (personActor ben) [gail] = false := by decide

/-! ### Rule 41: Who starts a group DM, and with whom (Covered)

Members start group DMs with anyone of their organisation (rule 40); a
Multi-Channel Guest only with people who each share a channel with them. A
Single-Channel Guest starts none. Starting one is asked once for each other
person, and once for the group (rule 43), and goes ahead only when every
answer is yes.
-/

example : startsGroup (.person [ben]) (personActor ben) [paula, gina] = true := by decide
example : startsGroup (.person [gina]) (guestActor gina "no") [ben, olga] = true := by decide
example : startsGroup (.person [gina]) (guestActor gina "no") [ben, paula] = false := by decide
example : startsGroup (.person [sam]) (guestActor sam "no") [ben] = false := by decide

/-! ### Rule 42: A DM with another organisation needs a shared channel or an invitation (Covered)

A person starts a direct message with someone of another organisation when
the two organisations are in a Slack Connect channel together, followed by
the stored connections of the person's organisation, or when one of the two
accepted the other's invitation, a record the person holds. A group direct
message with someone of another organisation needs the shared channel.
-/

/-- `ben`, who accepted a direct message invitation from `zed`. -/
def benWithZed : Account := { ben with contacts := ["zed"] }

example : (policyOf (.person [ben])).AllowsOperation (ctx "create" "channel")
    (personActor ben) (.create (dmWith "dm" xena)) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "create" "channel")
    (personActor ben) (.create (dmWith "dm" zed)) := by decide
example : (policyOf (.person [benWithZed])).AllowsOperation (ctx "create" "channel")
    (personActor ben) (.create (dmWith "dm" zed)) := by decide
example : startsGroup (.person [ben]) (personActor ben) [zed] = false := by decide
example : startsGroup (.person [benWithZed]) (personActor ben) [zed] = false := by decide

/-! ### Rule 43: In a group DM across organisations, all must share one channel (Computed fact)

Everyone in the conversation must be in at least one channel together. The
application lays the other people out in slots, in the stored order of the
conversation, with each one's organisation and channels one fact each
(`p2.in.c-ag: yes`), and passes their number, `groupSize`, a count. Each
membership of the actor gives, for each size up to eight (a group direct
message holds at most nine), a pattern asking that every other person is in
that channel; the actor's organisation gives one asking that every other
person is of it. The rule cannot say that one channel holds every member of
a list whose length it does not know: a pattern asks only for the facts it
names, and a further person is a further fact (`Permission.no_exception`).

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

example : startsGroup (.person [miaPairs]) (personActor mia) [xenaPairs, ivanPairs] = false := by
  decide
example : startsGroup (.person [miaPairs]) (personActor mia) [xenaPairs, ivanAll] = true := by
  decide
example : startsGroup (.person [ivanAll]) (personActor ivan) [miaPairs, xenaPairs] = true := by
  decide
example : startsGroup (.person [ivanPairs]) (personActor ivan) [miaPairs, xenaPairs] = false := by
  decide
-- Within one organisation, no channel in common is needed.
example : startsGroup (.person [mia]) (personActor mia) [ben, olga, paula] = true := by decide

/-- Every question one person can ask about another, one at a time. -/
def answers : List Account → List Bool
  | [first, second, third] =>
    [first, second, third].flatMap fun asker =>
      [first, second, third].map fun peer =>
        decide ((policyOf (.person [asker])).AllowsOperation (ctx "create" "channel")
          (personActor asker) (.create (dmWith "groupDm" peer)))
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

/-- The connection of an organisation to `c-deal`. -/
def connection (organisation : Value) : Query :=
  queryOf [("channel", "c-deal"), ("ownerOrg", "acme"), ("connectedOrg", organisation)]

/-- The context of removing an organisation, for a workspace that is not part of an
Enterprise organisation. -/
def removing : Query := ctx "remove" "connection" [("enterprise", "no")]

example : (policyOf (.person [oona])).AllowsOperation (ctx "remove" "connection")
    (personActor oona) (.remove (connection "globex")) := by decide
example : (policyOf (.person [adam])).AllowsOperation removing
    (personActor adam) (.remove (connection "globex")) := by decide
example : ¬ (policyOf (.person [gus])).AllowsOperation removing
    (personActor gus) (.remove (connection "initech")) := by decide

/-! ### Rule 45: Who manages Slack Connect for an organisation, by its plan (Covered)

A workspace's owners and admins, where the workspace is not part of an
Enterprise organisation; Org Owners and Org Admins in one; and in both the
people they name. They remove their own organisation from a shared channel,
and other organisations under rule 44.
-/

example : (policyOf (.person [gus])).AllowsOperation removing
    (personActor gus) (.remove (connection "globex")) := by decide
example : ¬ (policyOf (.person [xena])).AllowsOperation removing
    (personActor xena) (.remove (connection "globex")) := by decide
-- In an Enterprise organisation a workspace's admin does not, and an Org Admin does.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ctx "remove" "connection")
    (personActor adam) (.remove (connection "globex")) := by decide
example : ¬ (policyOf (.person [olga])).AllowsOperation (ctx "remove" "connection")
    (personActor olga) (.remove (connection "globex")) := by decide
example : (policyOf (.person [oscar])).AllowsOperation (ctx "remove" "connection")
    (personActor oscar) (.remove (connection "initech")) := by decide
-- Someone named to manage Slack Connect does, in either.
example : (policyOf (.person [benApprover])).AllowsOperation (ctx "remove" "connection")
    (personActor ben) (.remove (connection "globex")) := by decide
example : (policyOf (.person [benApprover])).AllowsOperation removing
    (personActor ben) (.remove (connection "globex")) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation removing
    (personActor ben) (.remove (connection "globex")) := by decide
-- Slack names members: a guest holds no such duty, even with the record.
example : ¬ (policyOf (.person [{ gina with delegations := [.connectApprover] }])).AllowsOperation
    removing (guestActor gina "no") (.remove (connection "globex")) := by decide

/-! ### Rule 46: A member invites another organisation, if a setting ticks their role type (Covered)

Only to a channel of their own organisation that they are in.
-/

example : (policyOf (.person [mia])).AllowsEntity (ctx "connectInvite" "channel")
    (personActor mia) (channel deal) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity
    (ctx "connectInvite" "channel" [("connectInvite.member", "no")]) (personActor mia)
    (channel deal) := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ctx "connectInvite" "channel")
    (guestActor gina "no") (channel eng) := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ctx "connectInvite" "channel")
    (personActor xena) (channel deal) := by decide

/-! ### Rule 47: A channel may keep its members from inviting external people (Covered)

Owners, admins and Channel Managers set it, and still invite.
-/

/-- `adam` in the shared channel. -/
def adamInDeal : Account := { adam with channels := ["c-deal"] }

/-- `ben`, managing the shared channel. -/
def benManagesDeal : Account := { ben with channels := ["c-deal"], managed := ["c-deal"] }

example : ¬ (policyOf (.person [mia])).AllowsEntity (ctx "connectInvite" "channel")
    (personActor mia) (channel dealLocked) := by decide
example : (policyOf (.person [adamInDeal])).AllowsEntity (ctx "connectInvite" "channel")
    (personActor adam) (channel dealLocked) := by decide
example : (policyOf (.person [benManagesDeal])).AllowsEntity (ctx "connectInvite" "channel")
    (personActor ben) (channel dealLocked) := by decide
example : (policyOf (.person [adamInDeal])).AllowsEntity
    (ctx "restrictExternalInvites" "channel") (personActor adam) (channel deal) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity (ctx "restrictExternalInvites" "channel")
    (personActor mia) (channel deal) := by decide

/-! ### Rule 48: Those who manage Slack Connect approve its invitation requests (Covered)

The people of rule 45, and only requests sent from their own organisation.
-/

/-- An invitation request sent by a member of `acme`. -/
def request : Query := queryOf [("request", "r1"), ("fromOrg", "acme")]

/-- An invitation request sent by a member of `globex`. -/
def theirRequest : Query := queryOf [("request", "r2"), ("fromOrg", "globex")]

/-- The context of approving a request, for a workspace that is not part of an
Enterprise organisation. -/
def approving : Query := ctx "approve" "connectInvitation" [("enterprise", "no")]

example : (policyOf (.person [benApprover])).AllowsEntity (ctx "approve" "connectInvitation")
    (personActor ben) request := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "approve" "connectInvitation")
    (personActor ben) request := by decide
example : (policyOf (.person [adam])).AllowsEntity approving (personActor adam) request := by
  decide
example : ¬ (policyOf (.person [adam])).AllowsEntity approving (personActor adam)
    theirRequest := by decide
-- In an Enterprise organisation its roles approve, and a workspace's admin does not.
example : (policyOf (.person [oona])).AllowsEntity (ctx "approve" "connectInvitation")
    (personActor oona) request := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ctx "approve" "connectInvitation")
    (personActor adam) request := by decide
example : ¬ (policyOf (.person [oona])).AllowsEntity (ctx "approve" "connectInvitation")
    (personActor oona) theirRequest := by decide

/-! ### Rule 49: An external organisation invites teammates only if it may invite (Covered)

The connection gives this to the accounts of the organisation that are not
guests, each in a channel it is in: "people can only access the channels
they've been invited to join". A guest adds people only as the guest table
allows.
-/

example : (policyOf (.person [xena])).AllowsEntity (ctx "inviteTeammate" "channel")
    (personActor xena) (channel deal) := by decide
example : ¬ (policyOf (.person [ivan])).AllowsEntity (ctx "inviteTeammate" "channel")
    (personActor ivan) (channel deal) := by decide
-- Xena's teammate who is not in `c-deal` invites no one to it.
example : ¬ (policyOf (.person [{ xena with channels := [] }])).AllowsEntity
    (ctx "inviteTeammate" "channel") (personActor xena) (channel deal) := by decide
-- Gwen is a guest of `globex`, which may post and invite: she invites no teammate.
example : ¬ (policyOf (.person [gwen])).AllowsEntity (ctx "inviteTeammate" "channel")
    (guestActor gwen "no") (channel deal) := by decide

/-! ### Rule 50: Only the organisation that added an app removes it from a shared channel (Covered)

The app's placement in a channel stores the organisation that added it
(`addedBy`), and each membership names the account's organisation.
-/

/-- An app's placement in `c-deal`, added by an organisation. -/
def placement (organisation : Value) : Query :=
  queryOf (([("app", "a2"), ("addedBy", organisation)] : List (Key × Value)) ++ deal)

example : (policyOf (.person [xena])).AllowsOperation (ctx "remove" "channelApp")
    (personActor xena) (.remove (placement "globex")) := by decide
example : ¬ (policyOf (.person [xena])).AllowsOperation (ctx "remove" "channelApp")
    (personActor xena) (.remove (placement "acme")) := by decide
example : (policyOf (.person [mia])).AllowsOperation (ctx "remove" "channelApp")
    (personActor mia) (.remove (placement "acme")) := by decide

/-! ### Rule 51: Who installs an app depends on approval and the app (Covered)

Members install any app while app approval is off. With it on, members
install approved apps, and owners, admins and app managers also apps not yet
reviewed. No one installs an app restricted in the workspace or by the
organisation (`org_restricted_never_installed`), and guests install none.
-/

/-- An app the organisation has restricted. -/
def orgRestricted : Query := app "none" [("orgResolution", "restricted")]

example : (policyOf (.person [ben])).AllowsEntity (ctx "install" "app") (personActor ben)
    (app "none") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "install" "app" [("appApproval", "on")]) (personActor ben) (app "none") := by decide
example : (policyOf (.person [ben])).AllowsEntity (ctx "install" "app" [("appApproval", "on")])
    (personActor ben) (app "approved") := by decide
example : (policyOf (.person [mia])).AllowsEntity (ctx "install" "app" [("appApproval", "on")])
    (personActor mia) (app "none") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity
    (ctx "install" "app" [("appApproval", "on")]) (personActor olga) (app "restricted") := by
  decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ctx "install" "app")
    (guestActor gina "no") (app "none") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity
    (ctx "install" "app" [("appApproval", "on")]) (personActor olga) orgRestricted := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity
    (ctx "install" "app" [("appApproval", "on")]) (personActor mia) orgRestricted := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "install" "app") (personActor ben)
    orgRestricted := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "install" "app") (personActor ben)
    (app "restricted") := by decide

/-! ### Rule 52: Owners and app managers resolve an app the organisation has not (Covered) -/

/-- An app the organisation has approved. -/
def orgApproved : Query := app "approved" [("orgResolution", "approved")]

example : (policyOf (.person [mia])).AllowsEntity (ctx "approve" "app") (personActor mia)
    (app "none") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "approve" "app") (personActor ben)
    (app "none") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "restrict" "app") (personActor olga)
    orgApproved := by decide
-- App managers are members: a guest holds no such duty, even with the record.
example : ¬ (policyOf (.person [{ gina with delegations := [.appManager] }])).AllowsEntity
    (ctx "approve" "app") (guestActor gina "no") (app "none") := by decide

/-! ### Rule 53: Org Owners and Org Admins resolve an app for the organisation (Covered) -/

example : (policyOf (.person [oona])).AllowsEntity (ctx "orgRestrict" "app") (personActor oona)
    (app "none") := by decide
example : (policyOf (.person [oscar])).AllowsEntity (ctx "orgApprove" "app")
    (personActor oscar) (app "none") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "orgApprove" "app")
    (personActor olga) (app "none") := by decide

/-! ### Rule 54: An app is used in its workspace, by those the organisation chooses (Covered)

Everyone, no one, or the people listed, passed one fact each
(`appUser.mia: yes`). The app is one installed in the person's workspace.
-/

example : (policyOf (.person [ben])).AllowsEntity (ctx "use" "app") (personActor ben)
    (app "approved" [("appUse", "everyone")]) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ctx "use" "app") (personActor mia)
    (app "approved" [("appUse", "listed"), ("appUser.mia", "yes")]) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "use" "app") (personActor ben)
    (app "approved" [("appUse", "listed"), ("appUser.mia", "yes")]) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "use" "app") (personActor ben)
    (app "approved" [("appUse", "none")]) := by decide
-- The app is installed in `w-acme`: a guest of it uses it, and no one of another workspace
-- or organisation does.
example : (policyOf (.person [gina])).AllowsEntity (ctx "use" "app") (guestActor gina "no")
    (app "approved" [("appUse", "everyone")]) := by decide
example : ¬ (policyOf (.person [adamInTwo])).AllowsEntity (ctx "use" "app") (personActor adam)
    (app "approved" [("appUse", "everyone")]) := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ctx "use" "app") (personActor xena)
    (app "approved" [("appUse", "everyone")]) := by decide

/-! ### Rule 55: The organisation chooses where an app is added (Covered)

All channels, only some, or all but some. A person adds an app to a
channel they are in: the channel is the entity, and the app's stored facts
come in the context, the channels listed one fact each
(`appBlocked.c-plans: yes`). Each membership's grant has its own exclusion.
-/

/-- The context of adding an app kept out of `c-plans`. -/
def addNotInPlans : Query :=
  ctx "addApp" "channel" [("app", "a1"), ("appWhere", "except"), ("appBlocked.c-plans", "yes")]

/-- The context of adding an app allowed only in `c-eng`. -/
def addOnlyEng : Query :=
  ctx "addApp" "channel" [("app", "a1"), ("appWhere", "only"), ("appAllowed.c-eng", "yes")]

example : (policyOf (.person [mia])).AllowsEntity addNotInPlans (personActor mia)
    (channel eng) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity addNotInPlans (personActor mia)
    (channel plans) := by decide
example : (policyOf (.person [mia])).AllowsEntity addOnlyEng (personActor mia)
    (channel eng) := by decide
example : ¬ (policyOf (.person [mia])).AllowsEntity addOnlyEng (personActor mia)
    (channel plans) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "addApp" "channel" [("app", "a1"), ("appWhere", "all")]) (personActor ben)
    (channel design) := by decide

/-! ### Rule 56: A bot reads and posts within its scopes and its channels (Covered)

It reaches the channels it is in, and with `chat:write.public` it posts in
any public channel of the workspace its app is installed in. It posts only
where anyone may post.
-/

example : (policyOf (.bot helper)).AllowsEntity (ctx "load" "message") noActor
    (message eng "ben") := by decide
example : ¬ (policyOf (.bot helper)).AllowsEntity (ctx "load" "message") noActor
    (message design "ben") := by decide
example : (policyOf (.bot helper)).AllowsOperation (ctx "create" "message") noActor
    (.create (message eng "helper" "bot")) := by decide
example : ¬ (policyOf (.bot helper)).AllowsOperation (ctx "create" "message") noActor
    (.create (message design "helper" "bot")) := by decide
example : (policyOf (.bot herald)).AllowsOperation (ctx "create" "message") noActor
    (.create (message design "herald" "bot")) := by decide
example : ¬ (policyOf (.bot herald)).AllowsOperation (ctx "create" "message") noActor
    (.create (message plans "herald" "bot")) := by decide
example : ¬ (policyOf (.bot herald)).AllowsEntity (ctx "load" "message") noActor
    (message design "ben") := by decide
example : ¬ (policyOf (.bot herald)).AllowsOperation (ctx "create" "message") noActor
    (.create (message notices "herald" "bot")) := by decide
example : ¬ (policyOf (.bot herald)).AllowsOperation (ctx "create" "message") noActor
    (.create (message news "herald" "bot")) := by decide
-- Not in another organisation's workspace.
example : ¬ (policyOf (.bot herald)).AllowsOperation (ctx "create" "message") noActor
    (.create (message theirs "herald" "bot")) := by decide
example : ¬ (policyOf (.bot herald)).AllowsEntity mentioning noActor
    (message theirs "herald") := by decide

/-! ### Rule 57: A bot deletes only the messages it posted (Covered) -/

example : (policyOf (.bot helper)).AllowsOperation (ctx "remove" "message") noActor
    (.remove (message eng "helper" "bot")) := by decide
example : ¬ (policyOf (.bot helper)).AllowsOperation (ctx "remove" "message") noActor
    (.remove (message eng "ben")) := by decide

/-! ### Rule 58: A user token does what both its person and its scopes allow (Covered)

`Policy.both` of the person's policy and the scopes.
-/

example : (policyOf (.userToken ben [.channelsHistory])).AllowsEntity (ctx "load" "message")
    (personActor ben) (message design "mia") := by decide
example : ¬ (policyOf (.userToken ben [.channelsHistory])).AllowsEntity (ctx "load" "message")
    (personActor ben) (message plans "mia") := by decide
example : ¬ (policyOf (.userToken mia [.channelsHistory])).AllowsEntity (ctx "load" "message")
    (personActor mia) (message plans "olga") := by decide
example : ¬ (policyOf (.userToken ben [.channelsHistory])).AllowsOperation
    (ctx "create" "message") (personActor ben) (.create (message eng "ben")) := by decide

/-! ### Rule 59: A workflow token works for 15 minutes after it is issued (Computed fact)

The application works out `tokenLive` (`yes` or `no`) from when the token was
issued, whether its step has ended, and the clock (`no_policy_sees_deadline`).
-/

/-- The workflow token of `relay`, run by `mia` from `c-plans`. -/
def workflow : Holder := .workflowToken relay mia ["c-plans"]

example : (policyOf workflow).AllowsEntity (ctx "load" "message" [("tokenLive", "yes")])
    noActor (message eng "ben") := by decide
example : ¬ (policyOf workflow).AllowsEntity (ctx "load" "message" [("tokenLive", "no")])
    noActor (message eng "ben") := by decide

/-! ### Rule 60: A workflow token borrows the channel of the person who ran it (Covered)

It reads a private channel its bot is not in, as though the bot were in it,
when the person who ran it is in the channel and ran it from there. The
bot's scopes still apply, and the borrowing gives reading only. A guest who
ran it lends nothing once their account has expired: the token's actor
query carries the guest's `expired`.
-/

example : (policyOf workflow).AllowsEntity (ctx "load" "message" [("tokenLive", "yes")])
    noActor (message plans "olga") := by decide
example : ¬ (policyOf (.workflowToken relay ben ["c-plans"])).AllowsEntity
    (ctx "load" "message" [("tokenLive", "yes")]) noActor (message plans "olga") := by decide
example : ¬ (policyOf (.workflowToken relay mia ["c-eng"])).AllowsEntity
    (ctx "load" "message" [("tokenLive", "yes")]) noActor (message plans "olga") := by decide
example : ¬ (policyOf (.workflowToken helper mia ["c-plans"])).AllowsEntity
    (ctx "load" "message" [("tokenLive", "yes")]) noActor (message plans "olga") := by decide
example : ¬ (policyOf workflow).AllowsOperation (ctx "create" "message" [("tokenLive", "yes")])
    noActor (.create (message plans "relay" "bot")) := by decide
example : (policyOf (.workflowToken relay gina ["c-plans"])).AllowsEntity
    (ctx "load" "message" [("tokenLive", "yes")]) (guestActor gina "no")
    (message plans "olga") := by decide
example : ¬ (policyOf (.workflowToken relay gina ["c-plans"])).AllowsEntity
    (ctx "load" "message" [("tokenLive", "yes")]) (guestActor gina "yes")
    (message plans "olga") := by decide

/-! ### Rule 61: A workflow token also borrows a channel picked in its form (Covered)

A channel chosen in the workflow's OpenForm channel picker is a source of
borrowed visibility as the channel it was run from is, when the person who
ran it is in it. The token holds both.
-/

/-- `relay`, run by `mia` from `c-eng`, with `c-plans` picked in its form. -/
def picked : Holder := .workflowToken relay mia ["c-eng", "c-plans"]

/-- The same, with `c-board`, which `mia` is not in, picked. -/
def pickedBoard : Holder := .workflowToken relay mia ["c-eng", "c-board"]

example : (policyOf picked).AllowsEntity (ctx "load" "message" [("tokenLive", "yes")])
    noActor (message plans "olga") := by decide
example : ¬ (policyOf pickedBoard).AllowsEntity (ctx "load" "message" [("tokenLive", "yes")])
    noActor (message board "olga") := by decide

/-! ### Rule 62: Full members build workflows; guests do not (Covered) -/

/-- A new workflow. -/
def newWorkflow : Query := workflowEntity "wf-9" "everyone" "everyone"

example : (policyOf (.person [ben])).AllowsOperation (ctx "create" "workflow")
    (personActor ben) (.create newWorkflow) := by decide
example : ¬ (policyOf (.person [gina])).AllowsOperation (ctx "create" "workflow")
    (guestActor gina "no") (.create newWorkflow) := by decide

/-! ### Rule 63: The workflow managers edit a workflow and its permissions (Covered)

The creator of a workflow is one of its managers.
-/

/-- The workflow `mia` manages. -/
def wfOne : Query := workflowEntity "wf-1" "listed" "everyone" ["ben"]

example : (policyOf (.person [mia])).AllowsOperation (ctx "update" "workflow")
    (personActor mia) (.update wfOne wfOne) := by decide
example : ¬ (policyOf (.person [ben])).AllowsOperation (ctx "update" "workflow")
    (personActor ben) (.update wfOne wfOne) := by decide
example : (policyOf (.person [mia])).AllowsEntity (ctx "changePermissions" "workflow")
    (personActor mia) wfOne := by decide

/-! ### Rule 64: Who uses and who copies a workflow, each by its own permission (Covered)

Everyone, or the people listed, passed one fact each, the list named in the
key, so the same person may be in both lists. The workflow is one of the
person's organisation.
-/

/-- A workflow that lists `ben` both to use and to copy. -/
def wfBoth : Query := workflowEntity "wf-4" "listed" "listed" ["ben"] ["ben"]

example : (policyOf (.person [ben])).AllowsEntity (ctx "run" "workflow") (personActor ben)
    wfOne := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "run" "workflow") (personActor olga)
    wfOne := by decide
example : (policyOf (.person [olga])).AllowsEntity (ctx "copy" "workflow") (personActor olga)
    wfOne := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "copy" "workflow")
    (personActor olga) (workflowEntity "wf-2" "everyone" "listed" [] ["ben"]) := by decide
example : (policyOf (.person [ben])).AllowsEntity (ctx "copy" "workflow") (personActor ben)
    wfBoth := by decide
example : (policyOf (.person [ben])).AllowsEntity (ctx "run" "workflow") (personActor ben)
    wfBoth := by decide
-- A workflow of `acme` open to everyone: a member of another workspace of the organisation
-- runs it. With Slack's setting on other organisations left out, a member of another
-- organisation neither runs nor copies it.
example : (policyOf (.person [adamInTwo])).AllowsEntity (ctx "run" "workflow")
    (personActor adam) (workflowEntity "wf-5" "everyone" "everyone") := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ctx "run" "workflow") (personActor xena)
    (workflowEntity "wf-5" "everyone" "everyone") := by decide
example : ¬ (policyOf (.person [xena])).AllowsEntity (ctx "copy" "workflow") (personActor xena)
    (workflowEntity "wf-5" "everyone" "everyone") := by decide
-- A guest runs it and does not copy it: a copy is a new workflow.
example : (policyOf (.person [gina])).AllowsEntity (ctx "run" "workflow") (guestActor gina "no")
    (workflowEntity "wf-5" "everyone" "everyone") := by decide
example : ¬ (policyOf (.person [gina])).AllowsEntity (ctx "copy" "workflow")
    (guestActor gina "no") (workflowEntity "wf-5" "everyone" "everyone") := by decide

/-! ### Rule 65: A guest runs a workflow only if they may do each of its steps (Covered)

Running is asked once for the workflow and once for each step, as the
step's own question, and goes ahead only when every answer is yes.
-/

/-- A workflow that anyone may use, with a step that creates a public channel. -/
def channelMaker : Query := workflowEntity "wf-3" "everyone" "everyone"

/-- The steps of that workflow, as the questions they ask. -/
def channelMakerSteps : List (Query × Query) := [(ctx "create" "channel", newPublic)]

example : runs (.person [ben]) (personActor ben) channelMaker channelMakerSteps = true := by
  decide
example : runs (.person [gina]) (guestActor gina "no") channelMaker channelMakerSteps =
    false := by decide
example : runs (.person [gina]) (guestActor gina "no") channelMaker [] = true := by decide

/-! ### Rule 66: A locked organisation policy overrides the workspace setting (Covered)

The setting of `@channel` is the example. When the organisation lets
workspaces edit it, the workspace's setting holds; when it does not, the
organisation's does. The stored flag `orgMentionChannelLocked` says which,
and each grant asks for its value, so a query without it gets neither. Org
Owners set the policy.
-/

example : (policyOf (.person [ben])).AllowsEntity
    (mentioning [("orgMentionChannelLocked", "yes"), ("orgMentionChannel.member", "yes"),
      ("mentionChannel.member", "no")])
    (personActor ben) (message eng "ben") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (mentioning [("orgMentionChannelLocked", "yes"), ("mentionChannel.member", "yes")])
    (personActor ben) (message eng "ben") := by decide
example : (policyOf (.person [ben])).AllowsEntity
    (mentioning [("orgMentionChannelLocked", "no"), ("mentionChannel.member", "yes")])
    (personActor ben) (message eng "ben") := by decide
example : (policyOf (.person [oscar])).AllowsEntity (ctx "changeSetting" "setting")
    (personActor oscar) (queryOf [("setting", "orgMentionChannel"), ("ownerOrg", "acme")]) := by
  decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "changeSetting" "setting")
    (personActor olga) (queryOf [("setting", "orgMentionChannel"), ("ownerOrg", "acme")]) := by
  decide
-- Without the flag, neither setting is used.
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (queryOf [("cmd", "mention"), ("kind", "message"), ("mention", "channel"),
      ("largeChannel", "no"), ("mentionChannel.member", "yes")])
    (personActor ben) (message eng "ben") := by decide

/-! ### Rule 67: A Workspace Owner changes the setting unless it is locked (Covered) -/

/-- The workspace's setting of `@channel`. -/
def mentionSetting : Query := queryOf [("setting", "mentionChannel"), ("workspace", "w-acme")]

example : (policyOf (.person [olga])).AllowsEntity (ctx "changeSetting" "setting")
    (personActor olga) mentionSetting := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity
    (ctx "changeSetting" "setting" [("orgMentionChannelLocked", "yes")])
    (personActor olga) mentionSetting := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "changeSetting" "setting")
    (personActor ben) mentionSetting := by decide

/-! ### Rule 68: Org owners and admins deactivate by the account's org role (Covered)

In an Enterprise organisation, Org Admins and Org Owners deactivate accounts
of their organisation up to Workspace Owners. Only the Org Primary Owner
deactivates Org Owners and Org Admins.
-/

example : (policyOf (.person [oscar])).AllowsEntity (ctx "deactivate" "account")
    (personActor oscar) (account "owner") := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity (ctx "deactivate" "account")
    (personActor oscar) (account "member" "orgAdmin") := by decide
example : (policyOf (.person [opal])).AllowsEntity (ctx "deactivate" "account")
    (personActor opal) (account "member" "orgAdmin") := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "deactivate" "account")
    (personActor olga) (account "member") := by decide
example : ¬ (policyOf (.person [opal])).AllowsEntity (ctx "deactivate" "account")
    (personActor opal) (account "primaryOwner") := by decide

/-! ### Rule 69: Who changes an organisation role depends on their own (Covered)

Org Admins promote people to Org Admin; Org Owners also promote to Org
Owner and demote Org Admins; the Org Primary Owner also demotes Org
Owners. Org Owners and Org Admins also change the administrative roles of
a workspace, owner, admin and member, in every workspace of the
organisation, and demote no Workspace Primary Owner.
-/

example : (policyOf (.person [oona])).AllowsEntity
    (ctx "changeOrgRole" "account" [("newOrgRole", "orgAdmin")]) (personActor oona)
    (account "member") := by decide
example : ¬ (policyOf (.person [oona])).AllowsEntity
    (ctx "changeOrgRole" "account" [("newOrgRole", "orgOwner")]) (personActor oona)
    (account "member") := by decide
example : (policyOf (.person [oscar])).AllowsEntity
    (ctx "changeOrgRole" "account" [("newOrgRole", "none")]) (personActor oscar)
    (account "member" "orgAdmin") := by decide
example : ¬ (policyOf (.person [oscar])).AllowsEntity
    (ctx "changeOrgRole" "account" [("newOrgRole", "orgAdmin")]) (personActor oscar)
    (account "member" "orgOwner") := by decide
example : (policyOf (.person [opal])).AllowsEntity
    (ctx "changeOrgRole" "account" [("newOrgRole", "orgAdmin")]) (personActor opal)
    (account "member" "orgOwner") := by decide
example : (policyOf (.person [oona])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "admin")]) (personActor oona)
    (account "member") := by decide
example : (policyOf (.person [oona])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "member")]) (personActor oona)
    (account "owner") := by decide
example : ¬ (policyOf (.person [oona])).AllowsEntity
    (ctx "changeRole" "account" [("newRole", "admin")]) (personActor oona)
    (account "primaryOwner") := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "changeOrgRole" "account" [("newOrgRole", "orgAdmin")]) (personActor ben)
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

-- Adam, an admin in the group direct message `g-mbg`, does to it none of what he does to
-- a channel he is in.
example : ¬ (policyOf (.person [adam])).AllowsOperation (ctx "remove" "channel")
    (personActor adam) (.remove (channel groupDm)) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ctx "archive" "channel")
    (personActor adam) (channel groupDm) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ctx "setPosting" "channel")
    (personActor adam) (channel groupDm) := by decide
example : ¬ (policyOf (.person [adam])).AllowsEntity (ctx "assignManager" "channel")
    (personActor adam) (channel groupDm) := by decide
example : ¬ (policyOf (.person [adam])).AllowsOperation (ctx "create" "membership")
    (personActor adam) (.create (membership groupDm "member")) := by decide
example : (policyOf (.person [adam])).AllowsEntity (ctx "archive" "channel")
    (personActor adam) (channel eng) := by decide
-- Mia archives no direct message she is in, and adds no one to it.
example : ¬ (policyOf (.person [mia])).AllowsEntity (ctx "archive" "channel") (personActor mia)
    (channel dmMiaBen) := by decide
example : ¬ (policyOf (.person [mia])).AllowsOperation (ctx "create" "membership")
    (personActor mia) (.create (membership dmMiaBen "member")) := by decide
-- Ben, a member in `g-mbg`, names it, whatever the setting for renaming channels says.
-- Olga, an owner who is not in it, does not. No one names a direct message.
example : (policyOf (.person [ben])).AllowsEntity (ctx "rename" "channel") (personActor ben)
    (channel groupDm) := by decide
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "rename" "channel") (personActor olga)
    (channel groupDm) := by decide
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "rename" "channel") (personActor ben)
    (channel dmMiaBen) := by decide
-- A guest in a group direct message names it too.
example : (policyOf (.person [{ gina with channels := ["c-eng", "g-mbg"] }])).AllowsEntity
    (ctx "rename" "channel") (guestActor gina "no") (channel groupDm) := by decide

/-! ### Rule 71: Who makes a group direct message a private channel is a setting (Covered)

It belongs with rules 39 to 43 and 70. A setting ticks the role types that
may make a group direct message a private channel: by default owners,
admins, members and Multi-Channel Guests. It takes being in the group
direct message. A direct message of two is not made a channel.
-/

example : (policyOf (.person [ben])).AllowsEntity (ctx "convertToPrivate" "channel")
    (personActor ben) (channel groupDm) := by decide
-- Olga, an owner who is not in it, does not.
example : ¬ (policyOf (.person [olga])).AllowsEntity (ctx "convertToPrivate" "channel")
    (personActor olga) (channel groupDm) := by decide
-- A Multi-Channel Guest in it does by default, and a Single-Channel Guest does not.
example : (policyOf (.person [{ gina with channels := ["c-eng", "g-mbg"] }])).AllowsEntity
    (ctx "convertToPrivate" "channel") (guestActor gina "no") (channel groupDm) := by decide
example : ¬ (policyOf (.person [{ sam with channels := ["c-eng", "g-mbg"] }])).AllowsEntity
    (ctx "convertToPrivate" "channel") (guestActor sam "no") (channel groupDm) := by decide
-- With the box for members unticked, Ben does not, and Adam, an admin in it, still does.
example : ¬ (policyOf (.person [ben])).AllowsEntity
    (ctx "convertToPrivate" "channel" [("convertGroupDm.member", "no")])
    (personActor ben) (channel groupDm) := by decide
example : (policyOf (.person [adam])).AllowsEntity
    (ctx "convertToPrivate" "channel" [("convertGroupDm.member", "no")])
    (personActor adam) (channel groupDm) := by decide
-- No one makes a direct message of two a channel.
example : ¬ (policyOf (.person [ben])).AllowsEntity (ctx "convertToPrivate" "channel")
    (personActor ben) (channel dmMiaBen) := by decide

end SenecaAccess.Coverage.Slack
