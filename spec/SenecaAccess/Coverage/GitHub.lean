import SenecaAccess.Coverage.Basic

/-!
# Coverage: the permission model of GitHub

GitHub decides who may do what to repositories, organisations and teams.
This module tries the access rule on that model, read from GitHub's public
documentation. `docs/coverage/github.md` lists the 57 rules, the pages they
were taken from, and the share of them that the rule decides.

**The world.** One enterprise, `globex`, owns two organisations: `acme` and
`zeta`. A second enterprise, `umbrella`, owns `ion`. A fourth organisation,
`omega`, belongs to no enterprise. `acme` has the repositories `acme/api`
and `acme/hr` (private), `acme/site` (public), `acme/tools` (internal) and
`acme/legacy` (private and archived). `zeta` has `zeta/core` (internal),
`zeta/vault` (private) and a private repository of its own named `api`,
`zeta/api`. `omega` has `omega/lab`, `ion` has `ion/box` and a fifth
organisation, `delta`, has `delta/x`, all private.
`paul` owns the personal repository `paul/notes`, and `tara` owns
`tara/apiFork`, a private fork of `acme/api`. Repositories and teams are
named in full, account first, as names are unique only within an account.
A ruleset is named by its repository and its name, and a branch protection
rule by its stored id, not by its branch name pattern, which may be `*`.
The people, tokens, keys and apps are listed under "The world".

**The policy of an actor.** `policyOf` builds it from the records the
actor holds, one record at a time.

* A person holds memberships of organisations, each with a role, grants of
  a repository role, outside collaborations, collaborations on personal
  repositories, teams, the teams they maintain, allowances to push or force
  push to protected branches by a rule's id, and the blocks that
  organisations have put on them. Each record gives patterns with its own values written in. A team
  record follows the stored link to its parent and to its organisation,
  and a membership follows the link from the organisation to its
  enterprise.
* A record may take away as well as give. A membership that lets its
  holder block users gives an exclusion for members of the organisation,
  and a block gives an exclusion for the person blocked.
* A token, a key or an app installation holds its own grants. A token that
  acts for a person may do only what its own grants and its owner's policy
  both allow (`Policy.both`). A bypass of a ruleset that a team gives, and
  an allowance to push, are likewise held to the repositories their holder
  may write to, for an app with contents write and a live token.
* Around every policy is an exclusion that no grant escapes: an archived
  repository is not changed, a private or internal repository is not
  forked where the organisation forbids it, a deploy key does nothing where
  the organisation disables deploy keys, nothing passes an IP allow list from an address
  outside it, and an interaction limit holds.

The builder never looks at the entity being checked. It never compares two
values, counts, does arithmetic, matches part of a text or reads a clock.
The tables of the model (what each role may do) are written out.

**The facts.** A context gives the action (`cmd`), the kind of entity, and
any fact the application works out (`ipAllowed`, `ssoActive`, `tokenLive`,
`lifetimeOk`, `approvals`, `lastPush`, `codeOwners`, `adminChanges`,
`blockLive`, `interactionLimited`), or that the message names
(`targetAccount`, the target's settings, `trigger`, the team or
organisation an action on a person is for, and the stored settings of the
organisation a repository is created in). The actor gives `user`, `twoFactor` and, for a token,
`tokenApproval`. The entity gives the repository's own fields, the
settings of the organisation it belongs to, and, for an action on a branch
or pull request, the fields of one protection rule or one ruleset and of
the pull request. A person as the entity gives their name and one fact for
each organisation they are a member of, the organisation in the key
(`inOrg_acme: yes`).

**It asks more than once.** A branch is asked about once for each ruleset
that targets it and for the one protection rule of highest priority, or
once as unprotected (`eachSays`), and the action goes ahead only when every
answer is yes.

**Reading the file.** The definitions come first, then the world, then one
section for each rule in the order of the page. Each section has a case
allowed and a case refused, each proved `by decide`. A rule that needs a
computed fact names it.
-/

set_option maxRecDepth 8192

namespace SenecaAccess.Coverage.GitHub

open Patrun

/-! ## The model's own tables -/

/-- The roles of a repository owned by an organisation, from least access
to most. -/
inductive BaseRole where
  /-- Read. -/
  | read
  /-- Triage. -/
  | triage
  /-- Moderate. -/
  | moderate
  /-- Write. -/
  | write
  /-- Maintain. -/
  | maintain
  /-- Admin. -/
  | admin

/-- The base permission an organisation or an enterprise can set for
members: no permission, read, write or admin. -/
inductive BaseLevel where
  /-- No permission. -/
  | noAccess
  /-- Read. -/
  | read
  /-- Write. -/
  | write
  /-- Admin. -/
  | admin

/-- A custom repository role: the role it inherits, and the permissions it
adds, each named by its action. -/
structure CustomRole where
  /-- The role's name. -/
  name : Value
  /-- The role it starts from. -/
  inherited : BaseRole
  /-- The actions it adds. -/
  extra : List Value

/-- A repository role: one of the base roles, or a custom role. -/
inductive RepoRole where
  /-- A base role. -/
  | base (role : BaseRole)
  /-- A custom role. -/
  | custom (role : CustomRole)

/-- The patterns that allow each of a list of actions, within a scope: the
scope's pairs and the action. -/
def onScope (scope : Pattern) (actions : List Value) : List Pattern :=
  actions.map fun action => scope ++ [("cmd", action)]

/-- What the read role may do to a repository. -/
def readActions : List Value := ["read", "fork", "openIssue", "comment", "review"]

/-- What each role may do to a repository, apart from what happens on a
branch. The table is not a chain: triage may move a discussion and
moderate may not, and moderate may edit anyone's issue and triage may
not. -/
def plainActions : BaseRole → List Value
  | .read => readActions
  | .triage => readActions ++ (["label", "closeIssue", "moveDiscussion"] : List Value)
  | .moderate => readActions ++ (["label", "closeIssue", "editIssue"] : List Value)
  | .write => readActions ++ (["label", "closeIssue", "moveDiscussion", "editIssue",
      "createRelease"] : List Value)
  | .maintain => readActions ++ (["label", "closeIssue", "moveDiscussion", "editIssue",
      "createRelease", "manageTopics"] : List Value)
  | .admin => readActions ++ (["label", "closeIssue", "moveDiscussion", "editIssue",
      "createRelease", "manageTopics", "manageAccess", "archive", "unarchive",
      "manageProtection"] : List Value)

/-- The moves on a branch of a ruleset that the ruleset lets anyone with
write access make: where it does not restrict updates, a direct push where
it does not require a pull request, and a merge, once the computed fact
says the approvals it requires are met where it requires a pull request; a
force push where it does not block them; and a deletion where it does not
restrict deletions. A force push is a push too, and is asked about as both
(`forcePushSays`): its pattern here says only that the ruleset lets force
pushes through. -/
def rulesetOpen (scope : Pattern) : List Pattern :=
  [ scope ++ ([("cmd", "push"), ("protected", "ruleset"), ("restrictUpdates", "no"),
      ("requirePullRequest", "no")] : Pattern),
    scope ++ ([("cmd", "merge"), ("protected", "ruleset"), ("restrictUpdates", "no"),
      ("requirePullRequest", "no")] : Pattern),
    scope ++ ([("cmd", "merge"), ("protected", "ruleset"), ("restrictUpdates", "no"),
      ("requirePullRequest", "yes"), ("approvals", "met")] : Pattern),
    scope ++ ([("cmd", "forcePush"), ("protected", "ruleset"), ("blockForcePush", "no")] : Pattern),
    scope ++ ([("cmd", "deleteBranch"), ("protected", "ruleset"), ("restrictDeletions", "no")] :
      Pattern) ]

/-- The moves on a branch of a ruleset that a place on its bypass list
allows, whatever it restricts. The scope names the bypass. -/
def rulesetBypass (scope : Pattern) : List Pattern :=
  onScope (scope ++ ([("protected", "ruleset")] : Pattern))
    ["push", "merge", "forcePush", "deleteBranch"]

/--
The moves on a branch that need only write access to the repository. An
unprotected branch takes any of them. A branch protection rule decides the
rest from its fields: pushes and merges only where it does not restrict
who may push, a direct push only where it requires no reviews, a merge
with required reviews only once the computed facts say they are met
(approvals, the last push, code owners, and changes an admin requested), force
pushes and deletions only where the rule allows them for everyone with
write access, and nothing on a locked branch. A force push is a push too,
and is asked about as both (`forcePushSays`). A ruleset decides by
`rulesetOpen`.
-/
def openMoves (scope : Pattern) : List Pattern :=
  [ scope ++ ([("cmd", "push"), ("protected", "no")] : Pattern),
    scope ++ ([("cmd", "push"), ("protected", "rule"), ("restrictPush", "no"),
      ("reviews", "none"), ("locked", "no")] : Pattern),
    scope ++ ([("cmd", "merge"), ("protected", "no")] : Pattern),
    scope ++ ([("cmd", "merge"), ("protected", "rule"), ("restrictPush", "no"),
      ("reviews", "none"), ("locked", "no")] : Pattern),
    scope ++ ([("cmd", "merge"), ("protected", "rule"), ("restrictPush", "no"),
      ("reviews", "required"), ("locked", "no"), ("approvals", "met"), ("lastPush", "met"),
      ("codeOwners", "met"), ("adminChanges", "met")] : Pattern),
    scope ++ ([("cmd", "forcePush"), ("protected", "no")] : Pattern),
    scope ++ ([("cmd", "forcePush"), ("protected", "rule"), ("forcePushes", "everyone"),
      ("locked", "no")] : Pattern),
    scope ++ ([("cmd", "deleteBranch"), ("protected", "no")] : Pattern),
    scope ++ ([("cmd", "deleteBranch"), ("protected", "rule"), ("deletions", "allowed"),
      ("locked", "no")] : Pattern) ] ++ rulesetOpen scope

/-- What admin adds on a branch protected by a rule. Where the rule lets
admins bypass it, a push or a merge past it. Where it does not, admins are
still among those who may push to a branch whose rule restricts pushes,
under the rule's other conditions. -/
def adminRuleMoves (scope : Pattern) : List Pattern :=
  [ scope ++ ([("cmd", "push"), ("protected", "rule"), ("adminBypass", "yes")] : Pattern),
    scope ++ ([("cmd", "merge"), ("protected", "rule"), ("adminBypass", "yes")] : Pattern),
    scope ++ ([("cmd", "push"), ("protected", "rule"), ("restrictPush", "yes"),
      ("reviews", "none"), ("locked", "no")] : Pattern),
    scope ++ ([("cmd", "merge"), ("protected", "rule"), ("restrictPush", "yes"),
      ("reviews", "none"), ("locked", "no")] : Pattern),
    scope ++ ([("cmd", "merge"), ("protected", "rule"), ("restrictPush", "yes"),
      ("reviews", "required"), ("locked", "no"), ("approvals", "met"), ("lastPush", "met"),
      ("codeOwners", "met"), ("adminChanges", "met")] : Pattern) ]

/-- The moves on a branch of each role: write's own, and a place on a
ruleset's bypass list for each role the list can name. -/
def branchMoves (scope : Pattern) : BaseRole → List Pattern
  | .read | .triage | .moderate => []
  | .write => openMoves scope ++ rulesetBypass (scope ++ ([("bypassWrite", "yes")] : Pattern))
  | .maintain =>
    openMoves scope ++ rulesetBypass (scope ++ ([("bypassWrite", "yes")] : Pattern)) ++
      rulesetBypass (scope ++ ([("bypassMaintain", "yes")] : Pattern))
  | .admin =>
    openMoves scope ++ rulesetBypass (scope ++ ([("bypassWrite", "yes")] : Pattern)) ++
      rulesetBypass (scope ++ ([("bypassMaintain", "yes")] : Pattern)) ++
      rulesetBypass (scope ++ ([("bypassAdmin", "yes")] : Pattern)) ++ adminRuleMoves scope

/-- The branch patterns of each role: its moves, and approving a pull
request, for write and above. `approve` is the approval that counts toward
a merge, the roles table's "Approve or request changes to a pull request
with required reviews". Submitting a review is `review`, which read has:
the context says what the review decides (`decision`), and an approval
submitted with read access alone is recorded and does not count. -/
def branchFor (scope : Pattern) (role : BaseRole) : List Pattern :=
  match role with
  | .read | .triage | .moderate => []
  | _ => branchMoves scope role ++ [scope ++ ([("cmd", "approve")] : Pattern)]

/-- What a role allows within a scope. -/
def baseGrant (scope : Pattern) (role : BaseRole) : List Pattern :=
  onScope scope (plainActions role) ++ branchFor scope role

/-- What a repository role allows within a scope. A custom role follows the
stored link to the role it inherits, and adds its own actions. -/
def roleGrant (scope : Pattern) : RepoRole → List Pattern
  | .base role => baseGrant scope role
  | .custom role => baseGrant scope role.inherited ++ onScope scope role.extra

/-- The actions an admin who is a member but not an owner may take only
where the organisation's setting for each allows it. The settings are for
members, so an outside collaborator's grant does not give these. -/
def gatedFor (scope : Pattern) : RepoRole → List Pattern
  | .base .admin =>
    [ scope ++ ([("cmd", "delete"), ("adminsDelete", "admins")] : Pattern),
      scope ++ ([("cmd", "setVisibility"), ("adminsVisibility", "admins")] : Pattern),
      scope ++ ([("cmd", "inviteCollaborator"), ("adminsInvite", "admins")] : Pattern) ]
  | _ => []

/-- What a role given to a member allows: the role, and the actions the
organisation's settings give admins. -/
def memberRoleGrant (scope : Pattern) (role : RepoRole) : List Pattern :=
  roleGrant scope role ++ gatedFor scope role

/-- The scope a role reaches with write access or more, for the bypass of
a ruleset: the scope itself for write, maintain and admin. -/
def writesWith (scope : Pattern) : BaseRole → List Pattern
  | .write | .maintain | .admin => [scope]
  | _ => []

/-- The same for a repository role. A custom role follows the stored link
to the role it inherits. -/
def roleWrites (scope : Pattern) : RepoRole → List Pattern
  | .base role => writesWith scope role
  | .custom role => writesWith scope role.inherited

/-- The transfer out of an organisation that a repository role allows: an
admin's, where the organisation lets admins delete or transfer. -/
def transferOutFor (scope : Pattern) : RepoRole → List Pattern
  | .base .admin => [scope ++ ([("cmd", "transfer"), ("adminsDelete", "admins")] : Pattern)]
  | _ => []

/-- What the owner of an account may do to every repository of it: all
that admin may, hiding any comment, and the actions an organisation keeps
to its owners. -/
def accountOwnerGrant (account : Value) : List Pattern :=
  baseGrant [("account", account)] .admin ++
    onScope [("account", account)]
      (["delete", "setVisibility", "inviteCollaborator", "hideComment"] : List Value) ++
    ([ [("kind", "repository"), ("cmd", "create"), ("account", account)] ] : List Pattern)

/-! ## Organisations, teams and people -/

/-- An enterprise account, and the base permission it enforces on every
organisation it owns, if any. -/
structure Enterprise where
  /-- The enterprise's name. -/
  name : Value
  /-- The base permission it enforces, or none if each organisation sets
  its own. -/
  enforcedBase : Option BaseLevel

/-- An organisation: the key in which a person's membership of it is
passed, its enterprise, if any, and its own base permission. -/
structure Organisation where
  /-- The organisation's name. -/
  name : Value
  /-- The key that says a person is a member of it, such as `inOrg_acme`. -/
  memberKey : Key
  /-- The enterprise that owns it. -/
  enterprise : Option Enterprise
  /-- Its base permission. -/
  base : BaseLevel

/-- The predefined roles of an organisation. Moderator, security manager and
app manager are given to people who are members as well. -/
inductive OrgRole where
  /-- Organisation owner. -/
  | owner
  /-- Organisation member. -/
  | member
  /-- Billing manager. -/
  | billingManager
  /-- Moderator. -/
  | moderator
  /-- Security manager. -/
  | securityManager
  /-- GitHub App manager. -/
  | appManager
  /-- CI/CD admin. -/
  | ciCdAdmin

/-- A person's role in an organisation. -/
structure Membership where
  /-- The organisation. -/
  org : Organisation
  /-- The role. -/
  role : OrgRole

/-- A repository role given on one repository, named in full. -/
structure RepoGrant where
  /-- The repository. -/
  repo : Value
  /-- The role. -/
  role : RepoRole

/-- A team: its full name, its organisation, its repository roles, the
rulesets whose bypass list names it, and its parent team, if any. -/
inductive Team where
  /-- A team, with stored links to its organisation and its parent. -/
  | mk (name : Value) (org : Organisation) (grants : List RepoGrant) (bypass : List Value)
      (parent : Option Team)

/-- The team's full name. -/
def Team.name : Team → Value
  | .mk name _ _ _ _ => name

/-- The team's organisation. -/
def Team.org : Team → Organisation
  | .mk _ org _ _ _ => org

/-- The repository roles that reach a team's members: the team's own, and
those of every team above it, following the stored link to the parent. -/
def Team.inherited : Team → List RepoGrant
  | .mk _ _ grants _ none => grants
  | .mk _ _ grants _ (some parent) => grants ++ parent.inherited

/-- The rulesets whose bypass list names the team. -/
def Team.bypass : Team → List Value
  | .mk _ _ _ bypass _ => bypass

/-- A protected branch's rule, named by its repository and the rule's
stored id. A rule is not named by its branch name pattern, which may be
`*`. -/
structure Allowance where
  /-- The repository. -/
  repo : Value
  /-- The branch protection rule's id. -/
  rule : Value

/-- How long a block lasts. -/
inductive BlockTerm where
  /-- Until an owner or moderator lifts it. -/
  | indefinite
  /-- For a time chosen when it was made. -/
  | timed

/-- A block an organisation has put on a person. -/
structure Block where
  /-- The organisation's name. -/
  org : Value
  /-- How long it lasts. -/
  term : BlockTerm

/-- What a person holds. -/
structure Person where
  /-- The person's name, which is also the name of their personal account. -/
  name : Value
  /-- Whether they use two-factor authentication: `on` or `off`. -/
  twoFactor : Value
  /-- Their roles in organisations. -/
  memberships : List Membership
  /-- Repository roles given to them as a member. -/
  grants : List RepoGrant
  /-- Repository roles given to them as an outside collaborator. -/
  collaborations : List RepoGrant
  /-- Personal repositories they are a collaborator on. -/
  personalCollaborations : List Value
  /-- The teams they are on. -/
  teams : List Team
  /-- The teams they maintain. -/
  maintains : List Team
  /-- Protected branches whose rule lets them push. -/
  pushAllowances : List Allowance
  /-- Protected branches whose rule lets them force push. -/
  forcePushAllowances : List Allowance
  /-- The blocks organisations have put on them. -/
  blocks : List Block

/-! ## The patterns of each record -/

/-- The base permission in force in an organisation: the one its enterprise
enforces, if it enforces one, and the organisation's own otherwise. The
builder follows the stored link from the organisation to its enterprise. -/
def basePermission (org : Organisation) : BaseLevel :=
  match org.enterprise with
  | some enterprise =>
    match enterprise.enforcedBase with
    | some level => level
    | none => org.base
  | none => org.base

/-- What a base permission allows within a scope. -/
def levelGrant (scope : Pattern) : BaseLevel → List Pattern
  | .noAccess => []
  | .read => baseGrant scope .read
  | .write => baseGrant scope .write
  | .admin => memberRoleGrant scope (.base .admin)

/-- What a base permission reaches with write access or more. -/
def levelWrites (scope : Pattern) : BaseLevel → List Pattern
  | .write | .admin => [scope]
  | _ => []

/-- The transfer out a base permission allows: admin's, where the
organisation lets admins delete or transfer. -/
def levelTransfer (scope : Pattern) : BaseLevel → List Pattern
  | .admin => [scope ++ ([("cmd", "transfer"), ("adminsDelete", "admins")] : Pattern)]
  | _ => []

/-- What the base permission gives a member, on every repository of the
organisation. -/
def basePatterns (org : Organisation) : List Pattern :=
  levelGrant [("account", org.name)] (basePermission org)

/-- What a member of an organisation in an enterprise may do to every
internal repository of the enterprise: what read allows. -/
def internalPatterns (org : Organisation) : List Pattern :=
  match org.enterprise with
  | some enterprise =>
    onScope [("enterprise", enterprise.name), ("visibility", "internal")] readActions
  | none => []

/-- What an organisation owner may do to the organisation. -/
def ownerOrgActions : List Value :=
  ["inviteMember", "manageBilling", "manageForking", "manageSecurity", "manageApps",
    "manageActions", "installApp", "seeMembers", "createTeam", "limitInteractions"]

/-- Blocking and unblocking a user, for an organisation. -/
def blockPatterns (org : Value) : List Pattern :=
  onScope [("kind", "user"), ("account", org)] ["blockUser", "unblockUser"]

/-- The patterns of a membership, by its role. -/
def membershipPatterns (membership : Membership) : List Pattern :=
  let org := membership.org.name
  match membership.role with
  | .owner =>
    accountOwnerGrant org ++ internalPatterns membership.org ++
      onScope [("kind", "organisation"), ("account", org)] ownerOrgActions ++
      onScope [("kind", "team"), ("account", org)] ["editTeam", "removeMember", "addMember"] ++
      blockPatterns org
  | .member =>
    basePatterns membership.org ++ internalPatterns membership.org ++
      onScope [("kind", "organisation"), ("account", org)] ["seeMembers"] ++
      ([ [("kind", "organisation"), ("account", org), ("cmd", "createTeam"),
          ("membersCreateTeams", "yes")],
        [("kind", "repository"), ("cmd", "create"), ("account", org),
          ("visibility", "private"), ("createPrivate", "members")],
        [("kind", "repository"), ("cmd", "create"), ("account", org),
          ("visibility", "public"), ("createPublic", "members")],
        [("kind", "repository"), ("cmd", "create"), ("account", org),
          ("visibility", "internal"), ("createInternal", "members")] ] : List Pattern)
  | .billingManager => onScope [("kind", "organisation"), ("account", org)] ["manageBilling"]
  | .moderator =>
    blockPatterns org ++
      onScope [("kind", "organisation"), ("account", org)] ["limitInteractions"] ++
      onScope [("account", org)] ["hideComment"]
  | .securityManager =>
    onScope [("kind", "organisation"), ("account", org)] ["manageSecurity"] ++
      onScope [("account", org)] (readActions ++ (["hideComment"] : List Value))
  | .appManager => onScope [("kind", "organisation"), ("account", org)] ["manageApps"]
  | .ciCdAdmin => onScope [("kind", "organisation"), ("account", org)] ["manageActions"]

/-- What a membership takes away: an owner or a moderator may not block a
member of the organisation. The membership writes in the organisation's
own key for its members. -/
def membershipExclusions (membership : Membership) : Permission :=
  match membership.role with
  | .owner | .moderator =>
    [ [("kind", "user"), ("account", membership.org.name), ("cmd", "blockUser"),
        (membership.org.memberKey, "yes")] ]
  | _ => []

/-- What a membership takes away on a public repository of its
organisation where single sign-on is enforced: without a session, a member
may read and fork it, and do nothing else there. -/
def membershipPublicSso (membership : Membership) : Permission :=
  (["openIssue", "comment"] : List Value).map fun action =>
    [("account", membership.org.name), ("sso", "enforced"), ("ssoActive", "no"),
      ("cmd", action)]

/-- What a membership reaches with write access or more: every repository
of an organisation the person owns, or whose base permission is write or
admin. -/
def membershipWrites (membership : Membership) : List Pattern :=
  match membership.role with
  | .owner => [ [("account", membership.org.name)] ]
  | .member => levelWrites [("account", membership.org.name)] (basePermission membership.org)
  | _ => []

/-- The patterns of a repository role given to a member on one
repository. -/
def grantPatterns (grant : RepoGrant) : List Pattern :=
  memberRoleGrant [("repo", grant.repo)] grant.role

/-- The patterns of a repository role given to an outside collaborator. -/
def collaborationPatterns (grant : RepoGrant) : List Pattern :=
  roleGrant [("repo", grant.repo)] grant.role

/-- The patterns a team gives its members: each role that reaches the team,
on the repository, and on every private fork of it. -/
def teamPatterns (team : Team) : List Pattern :=
  team.inherited.flatMap fun grant =>
    memberRoleGrant [("repo", grant.repo)] grant.role ++
      roleGrant [("upstream", grant.repo), ("visibility", "private")] grant.role

/-- The moves past a ruleset that a team on its bypass list gives. -/
def teamBypassPatterns (team : Team) : List Pattern :=
  team.bypass.flatMap fun ruleset => rulesetBypass [("ruleset", ruleset)]

/-- What a team maintainer may do to their team. Adding someone asks that
they be a member of the team's organisation: the record follows the stored
link from the team to its organisation and writes that organisation's key
in. -/
def maintainerPatterns (team : Team) : List Pattern :=
  onScope [("kind", "team"), ("team", team.name)] ["editTeam", "removeMember"] ++
    ([ [("kind", "team"), ("team", team.name), ("cmd", "addMember"),
        (team.org.memberKey, "yes")] ] : List Pattern)

/-- What an allowance to push gives: a push or a merge to a branch whose
rule restricts who may push, under the rule's other conditions. -/
def pushAllowancePatterns (allowance : Allowance) : List Pattern :=
  let scope := [("repo", allowance.repo), ("rule", allowance.rule)]
  [ scope ++ ([("cmd", "push"), ("reviews", "none"), ("locked", "no")] : Pattern),
    scope ++ ([("cmd", "merge"), ("reviews", "none"), ("locked", "no")] : Pattern),
    scope ++ ([("cmd", "merge"), ("reviews", "required"), ("locked", "no"),
      ("approvals", "met"), ("lastPush", "met"), ("codeOwners", "met"),
      ("adminChanges", "met")] : Pattern) ]

/-- What an allowance to force push gives. -/
def forcePushAllowancePatterns (allowance : Allowance) : List Pattern :=
  [ [("repo", allowance.repo), ("rule", allowance.rule), ("cmd", "forcePush"),
      ("forcePushes", "named"), ("locked", "no")] ]

/-- What a collaborator on a personal repository may do: write. -/
def personalCollaboratorPatterns (repo : Value) : List Pattern :=
  baseGrant [("repo", repo)] .write

/-- Transfers out that a person's records allow: of their own account's
repositories, of any repository of an organisation they own, and of a
repository they are an admin of, through the base permission, directly or
through a team. -/
def transferOut (person : Person) : List Pattern :=
  ([("cmd", "transfer"), ("account", person.name)] : Pattern) ::
    (person.memberships.flatMap fun membership =>
      match membership.role with
      | .owner => [ [("cmd", "transfer"), ("account", membership.org.name)] ]
      | .member =>
        levelTransfer [("account", membership.org.name)] (basePermission membership.org)
      | _ => []) ++
    person.grants.flatMap (fun grant => transferOutFor [("repo", grant.repo)] grant.role) ++
    person.teams.flatMap fun team =>
      team.inherited.flatMap fun grant => transferOutFor [("repo", grant.repo)] grant.role

/-- Transfers in that a person's records allow: into their own account,
into an organisation they own, or into one whose members may create a
repository of the transferred repository's visibility. -/
def transferIn (person : Person) : List Pattern :=
  ([("cmd", "transfer"), ("targetAccount", person.name)] : Pattern) ::
  person.memberships.flatMap fun membership =>
    let target : Pattern := [("cmd", "transfer"), ("targetAccount", membership.org.name)]
    match membership.role with
    | .owner => [target]
    | .member =>
      [ target ++ ([("visibility", "private"), ("targetCreatePrivate", "members")] : Pattern),
        target ++ ([("visibility", "public"), ("targetCreatePublic", "members")] : Pattern),
        target ++ ([("visibility", "internal"), ("targetCreateInternal", "members")] : Pattern) ]
    | _ => []

/-- What anyone signed in may do to a public repository. A member of an
organisation that enforces single sign-on needs a session for all but
reading and forking (`membershipPublicSso`). -/
def publicPatterns : List Pattern :=
  onScope [("visibility", "public")] ["read", "fork", "openIssue", "comment"]

/-- A member without an active single sign-on session reaches nothing of an
organisation that enforces it. Outside collaborators are not asked. -/
def ssoExclusions : Permission :=
  [ [("sso", "enforced"), ("ssoActive", "no")] ]

/-- Where an organisation requires two-factor authentication, a person
without it reaches nothing of the organisation through a role in it. -/
def twoFactorExclusions : Permission :=
  [ [("twoFactorRule", "required"), ("twoFactor", "off")] ]

/-- The patterns of a person's records as a member of organisations. -/
def memberGrants (person : Person) : List Pattern :=
  person.memberships.flatMap membershipPatterns ++
    person.grants.flatMap grantPatterns ++
    person.teams.flatMap teamPatterns ++
    person.maintains.flatMap maintainerPatterns

/-- Every scope a person reaches with write access or more through their
own account, a membership, a role given to them as a member, a team, or a
personal collaboration. -/
def memberWriteReach (person : Person) : List Pattern :=
  [("account", person.name)] ::
    person.memberships.flatMap membershipWrites ++
    person.grants.flatMap (fun grant => roleWrites [("repo", grant.repo)] grant.role) ++
    person.personalCollaborations.map (fun repo => [("repo", repo)]) ++
    person.teams.flatMap fun team =>
      team.inherited.flatMap fun grant => roleWrites [("repo", grant.repo)] grant.role

/-- Every scope a person reaches with write access or more as an outside
collaborator. -/
def collaboratorWriteReach (person : Person) : List Pattern :=
  person.collaborations.flatMap fun grant => roleWrites [("repo", grant.repo)] grant.role

/-- The bypass of rulesets a person's teams give, and the person's
allowances to push and force push. -/
def bypassGrants (person : Person) : List Pattern :=
  person.teams.flatMap teamBypassPatterns ++
    person.pushAllowances.flatMap pushAllowancePatterns ++
    person.forcePushAllowances.flatMap forcePushAllowancePatterns

/-- A person's bypasses and allowances, held to the repositories they may
write to other than as an outside collaborator. -/
def bypassPolicy (person : Person) : Policy :=
  Policy.both (Policy.grant (memberWriteReach person)) (Policy.grant (bypassGrants person))

/-- A person's bypasses and allowances, held to the repositories they may
write to as an outside collaborator. Single sign-on does not ask for
these, as it does not ask for the collaboration itself. -/
def collaboratorBypassPolicy (person : Person) : Policy :=
  Policy.both (Policy.grant (collaboratorWriteReach person))
    (Policy.grant (bypassGrants person))

/-- The patterns of a person's own account and personal collaborations. -/
def personalGrants (person : Person) : List Pattern :=
  accountOwnerGrant person.name ++ person.personalCollaborations.flatMap
    personalCollaboratorPatterns

/--
The policy of a person, before the exclusions that hold for everyone.

* Their records as a member, the bypass their teams give, and a transfer,
  which needs both a transfer out and a transfer in to allow it
  (`Policy.both`). These are under the exclusions their memberships give,
  and, for a person signed in (`signedIn`), the single sign-on exclusion. A
  token is not asked for a session: single sign-on asks about it in its
  own way.
* Their outside collaborations, and the allowances held to the
  repositories those reach, which single sign-on does not ask for. A
  fine-grained token does not reach these, so its owner's policy is built
  without them (`withCollaborations` false).
* Their own account and personal collaborations.
* All of these under the two-factor exclusion.
* What anyone may do to a public repository, under the single sign-on
  exclusion each membership gives for public repositories, for a person
  signed in.
-/
def personPolicy (person : Person) (withCollaborations signedIn : Bool) : Policy :=
  Policy.merge
    [ (Policy.merge
        [ (Policy.merge
            [ Policy.grant (memberGrants person),
              bypassPolicy person,
              Policy.both (Policy.grant (transferOut person))
                (Policy.grant (transferIn person)) ]).excluding
            (person.memberships.flatMap membershipExclusions ++
              (if signedIn then ssoExclusions else [])),
          (if withCollaborations then
            Policy.merge
              [ Policy.grant (person.collaborations.flatMap collaborationPatterns),
                collaboratorBypassPolicy person ]
          else Policy.grant []),
          Policy.grant (personalGrants person) ]).excluding twoFactorExclusions,
      (Policy.grant publicPatterns).excluding
        (if signedIn then person.memberships.flatMap membershipPublicSso else []) ]

/-! ## Tokens, keys and apps -/

/-- The permissions a fine-grained token, an app or a workflow token can be
given, with their level. -/
inductive TokenPermission where
  /-- Contents, read. -/
  | contentsRead
  /-- Contents, write. -/
  | contentsWrite
  /-- Issues, write. -/
  | issuesWrite
  /-- Administration, write. -/
  | administrationWrite

/-- What each permission allows, as the pairs a pattern adds to its scope.
Contents write makes the moves on a branch that write access makes, and
the moves past each ruleset whose bypass list names the credential. -/
def permissionPatterns (bypass : List Value) : TokenPermission → List Pattern
  | .contentsRead => [ [("cmd", "read")] ]
  | .contentsWrite =>
    ([("cmd", "read")] : Pattern) :: openMoves [] ++
      bypass.flatMap fun ruleset => rulesetBypass [("ruleset", ruleset)]
  | .issuesWrite => [ [("cmd", "openIssue")], [("cmd", "closeIssue")], [("cmd", "label")] ]
  | .administrationWrite => [ [("cmd", "manageAccess")], [("cmd", "setVisibility")] ]

/-- The scope each permission reaches with write access to contents, for an
app's push allowance: everything, for contents write. -/
def permissionWrites : TokenPermission → List Pattern
  | .contentsWrite => [ [] ]
  | _ => []

/-- The repositories a list of permissions reaches with write access to
contents, for a credential that is live. -/
def credentialWrites (scope : Pattern) (repos : List Value)
    (permissions : List TokenPermission) : List Pattern :=
  repos.flatMap fun repo => permissions.flatMap fun permission =>
    (permissionWrites permission).map fun pairs =>
      scope ++ [("repo", repo)] ++ pairs ++ ([("tokenLive", "yes")] : Pattern)

/-- The patterns of a list of permissions on a list of repositories, for a
credential that is live. -/
def credentialPatterns (scope : Pattern) (repos : List Value)
    (permissions : List TokenPermission) (bypass : List Value) : List Pattern :=
  repos.flatMap fun repo => permissions.flatMap fun permission =>
    (permissionPatterns bypass permission).map fun pairs =>
      scope ++ [("repo", repo)] ++ pairs ++ ([("tokenLive", "yes")] : Pattern)

/-- What every token may read: every public repository, while it is live. -/
def publicTokenPatterns : List Pattern :=
  [ [("visibility", "public"), ("cmd", "read"), ("tokenLive", "yes")] ]

/-- The same for a personal access token, whose lifetime must also be
within the maximum of the organisation that owns the repository. -/
def patPublicPatterns : List Pattern :=
  [ [("visibility", "public"), ("cmd", "read"), ("tokenLive", "yes"), ("lifetimeOk", "yes")] ]

/-- A fine-grained personal access token. -/
structure FineToken where
  /-- The person who made it. -/
  owner : Person
  /-- Its one resource owner. -/
  resourceOwner : Value
  /-- The repositories chosen. -/
  repos : List Value
  /-- Its permissions. -/
  permissions : List TokenPermission
  /-- The organisation's approval: `approved` or `pending`. -/
  approval : Value

/-- The scopes of a classic personal access token. -/
inductive ClassicScope where
  /-- `repo`: full access to repositories, apart from deleting them. -/
  | repo
  /-- `public_repo`: the same, for public repositories only. -/
  | publicRepo
  /-- `delete_repo`: deleting repositories. -/
  | deleteRepo
  /-- `admin:org`: managing the organisation and its teams. -/
  | adminOrg

/-- What each scope allows, for a token that is live and whose lifetime is
within the maximum. -/
def scopePolicy : ClassicScope → Policy
  | .repo =>
    (Policy.grant [ [("kind", "repository"), ("tokenLive", "yes"), ("lifetimeOk", "yes")] ]
      ).excluding [ [("cmd", "delete")] ]
  | .publicRepo =>
    (Policy.grant [ [("kind", "repository"), ("visibility", "public"), ("tokenLive", "yes"),
      ("lifetimeOk", "yes")] ]).excluding [ [("cmd", "delete")] ]
  | .deleteRepo =>
    Policy.grant [ [("cmd", "delete"), ("tokenLive", "yes"), ("lifetimeOk", "yes")] ]
  | .adminOrg =>
    Policy.grant [ [("kind", "organisation"), ("tokenLive", "yes"), ("lifetimeOk", "yes")],
      [("kind", "team"), ("tokenLive", "yes"), ("lifetimeOk", "yes")] ]

/-- A personal access token (classic). -/
structure ClassicToken where
  /-- The person who made it. -/
  owner : Person
  /-- Its scopes. -/
  scopes : List ClassicScope
  /-- The organisations that use single sign-on that it is authorised for. -/
  ssoAuthorised : List Value

/-- Where a classic token may reach: an account without enforced single
sign-on, reading or forking a public repository, or an organisation it is
authorised for. The authorisation stands until it is revoked, so no
session is asked for. -/
def classicReach (token : ClassicToken) : Policy :=
  Policy.grant (([ [("sso", "off")], [("visibility", "public"), ("cmd", "read")],
    [("visibility", "public"), ("cmd", "fork")] ] : List Pattern) ++
    token.ssoAuthorised.map fun org => [("account", org)])

/-- An installation of a GitHub App on an account. -/
structure Installation where
  /-- The app. -/
  app : Value
  /-- The account it is installed on. -/
  account : Value
  /-- The repositories chosen. -/
  repos : List Value
  /-- The permissions granted. -/
  permissions : List TokenPermission
  /-- The rulesets whose bypass list names the app. -/
  bypass : List Value
  /-- Protected branches whose rule lets the app push. -/
  pushAllowances : List Allowance

/-- A deploy key, on one repository. -/
inductive DeployKey where
  /-- A read-only key. -/
  | readOnly (repo : Value)
  /-- A key with write access. -/
  | readWrite (repo : Value)

/-- The `GITHUB_TOKEN` of a workflow job: its repository and the
permissions the workflow's `permissions` key lists. -/
structure WorkflowToken where
  /-- The repository that holds the workflow. -/
  repo : Value
  /-- The permissions listed. Those not listed are none. -/
  permissions : List TokenPermission

/-- The actions a workflow token from a fork's pull request may not take,
unless a private repository sends write tokens to such workflows. -/
def writeActions : List Value :=
  ["push", "merge", "forcePush", "deleteBranch", "openIssue", "closeIssue", "label",
    "manageAccess", "setVisibility"]

/-- An organisation's policy for personal access tokens: a kind of token it
blocks reaches none of its private or internal resources. Approval and
lifetime are asked for by the token's grants. -/
def fineTokenExclusions : Permission :=
  [ [("fineTokens", "blocked"), ("visibility", "private")],
    [("fineTokens", "blocked"), ("visibility", "internal")] ]

/-- The same for classic tokens, which a block also keeps from the
organisation itself and its teams: neither is a public resource. -/
def classicTokenExclusions : Permission :=
  [ [("classicTokens", "blocked"), ("visibility", "private")],
    [("classicTokens", "blocked"), ("visibility", "internal")],
    [("classicTokens", "blocked"), ("kind", "organisation")],
    [("classicTokens", "blocked"), ("kind", "team")] ]

/-- The grants of a fine-grained token on its repositories: where the
organisation needs no approval, or the token is approved, and its lifetime
is within the maximum. -/
def fineGrants (token : FineToken) : List Pattern :=
  credentialPatterns [("account", token.resourceOwner), ("fineApproval", "off"),
      ("lifetimeOk", "yes")] token.repos token.permissions [] ++
    credentialPatterns [("account", token.resourceOwner), ("tokenApproval", "approved"),
      ("lifetimeOk", "yes")] token.repos token.permissions [] ++
    patPublicPatterns

/-! ## The policy of an actor -/

/-- Whoever or whatever asks. -/
inductive Actor where
  /-- A person, signed in. -/
  | person (person : Person)
  /-- A fine-grained personal access token. -/
  | fineToken (token : FineToken)
  /-- A personal access token (classic). -/
  | classicToken (token : ClassicToken)
  /-- An app's installation access token. -/
  | installation (installation : Installation)
  /-- An app's user access token, acting for a person. -/
  | appUser (installation : Installation) (user : Person)
  /-- A deploy key. -/
  | deployKey (key : DeployKey)
  /-- The `GITHUB_TOKEN` of a workflow job. -/
  | workflow (token : WorkflowToken)

/-- The grants of an installation, and its push allowances, held to the
repositories whose contents it may write, while it is live. -/
def installationPolicy (installation : Installation) : Policy :=
  Policy.merge
    [ Policy.grant (credentialPatterns [("account", installation.account)] installation.repos
        installation.permissions installation.bypass ++ publicTokenPatterns),
      Policy.both
        (Policy.grant (credentialWrites [("account", installation.account)]
          installation.repos installation.permissions))
        (Policy.grant (installation.pushAllowances.flatMap pushAllowancePatterns)) ]

/-- The policy of an actor, before the exclusions around it. -/
def innerOf : Actor → Policy
  | .person person => personPolicy person true true
  | .fineToken token =>
    (Policy.both (personPolicy token.owner false false)
      (Policy.grant (fineGrants token))).excluding fineTokenExclusions
  | .classicToken token =>
    (Policy.both (personPolicy token.owner true false)
      (Policy.both
        (Policy.merge (Policy.grant patPublicPatterns :: token.scopes.map scopePolicy))
        (classicReach token))).excluding classicTokenExclusions
  | .installation installation => installationPolicy installation
  | .appUser installation user =>
    Policy.both (personPolicy user true false) (installationPolicy installation)
  | .deployKey (.readOnly repo) => Policy.grant [ [("repo", repo), ("cmd", "read")] ]
  | .deployKey (.readWrite repo) =>
    Policy.grant ([("repo", repo), ("cmd", "read")] :: branchMoves [("repo", repo)] .admin)
  | .workflow token =>
    Policy.merge
      [ (Policy.grant (credentialPatterns [] [token.repo] token.permissions [])).excluding
          (writeActions.map fun action => [("trigger", "forkPullRequest"), ("cmd", action)]),
        Policy.grant (credentialPatterns [("trigger", "forkPullRequest"),
          ("visibility", "private"), ("forkWriteTokens", "on")] [token.repo]
          token.permissions []) ]

/-- The actions an archived repository refuses to everyone. -/
def archivedActions : List Value :=
  ["push", "forcePush", "deleteBranch", "merge", "approve", "openIssue", "comment", "review",
    "label", "closeIssue", "editIssue", "moveDiscussion", "createRelease", "manageTopics",
    "manageAccess", "inviteCollaborator", "manageProtection", "hideComment"]

/-- The actions an interaction limit refuses to those it covers. -/
def limitedActions : List Value := ["openIssue", "comment", "openPullRequest"]

/-- What no actor may do: change an archived repository, fork a private or
internal repository where the organisation forbids it, reach an organisation with
an IP allow list from an address outside it, or take an action an
interaction limit covers. -/
def everyoneExclusions : Permission :=
  ([ [("ipList", "on"), ("ipAllowed", "no")],
    [("cmd", "fork"), ("visibility", "private"), ("privateForking", "blocked")],
    [("cmd", "fork"), ("visibility", "internal"), ("privateForking", "blocked")] ] :
      List Pattern) ++
    archivedActions.map (fun action => ([("archived", "yes"), ("cmd", action)] : Pattern)) ++
    limitedActions.map fun action => ([("interactionLimited", "yes"), ("cmd", action)] : Pattern)

/-- The actions a block refuses in the organisation's repositories. -/
def blockedActions : List Value :=
  ["fork", "openIssue", "comment", "openPullRequest", "merge"]

/-- What a block takes away: the blocked actions, in every repository of
the organisation, public ones included. A timed block holds while the
computed fact `blockLive` says it has not run out. -/
def blockExclusions (block : Block) : Permission :=
  match block.term with
  | .indefinite => blockedActions.map fun action => [("account", block.org), ("cmd", action)]
  | .timed =>
    blockedActions.map fun action =>
      [("account", block.org), ("cmd", action), ("blockLive", "yes")]

/-- What a person may not do to a pull request they wrote: give an approval
that counts (`approve`), or submit a review that approves it (`review` with
the decision `approve`). And what the blocks on them refuse. -/
def personExclusions (person : Person) : Permission :=
  ([("cmd", "approve"), ("prAuthor", person.name)] : Pattern) ::
    ([("cmd", "review"), ("decision", "approve"), ("prAuthor", person.name)] : Pattern) ::
    person.blocks.flatMap blockExclusions

/-- An actor's own exclusions: those of the person it is or acts for, and
for a deploy key, every repository of an organisation that disables deploy
keys. -/
def ownExclusions : Actor → Permission
  | .person person => personExclusions person
  | .fineToken token => personExclusions token.owner
  | .classicToken token => personExclusions token.owner
  | .appUser _ user => personExclusions user
  | .deployKey _ => [ [("deployKeys", "disabled")] ]
  | _ => []

/-- **The policy of an actor**: what its records allow, apart from what the
exclusions around it refuse. -/
def policyOf (actor : Actor) : Policy :=
  (innerOf actor).excluding (everyoneExclusions ++ ownExclusions actor)

/-- What is known about a person who asks. -/
def personFacts (person : Person) : Query :=
  queryOf [("user", person.name), ("twoFactor", person.twoFactor)]

/-- What is known about an actor that asks: the person, and a token's
approval. -/
def actorFacts : Actor → Query
  | .person person => personFacts person
  | .fineToken token =>
    queryOf [("user", token.owner.name), ("twoFactor", token.owner.twoFactor),
      ("tokenApproval", token.approval)]
  | .classicToken token =>
    queryOf [("user", token.owner.name), ("twoFactor", token.owner.twoFactor)]
  | .appUser _ user => personFacts user
  | _ => queryOf []

/-- A person as the entity of an action: their name, and one fact for each
organisation they are a member of, its key naming it. These are records
that point to the person, passed as the application holds them. -/
def personEntity (person : Person) : List (Key × Value) :=
  ("person", person.name) :: person.memberships.map fun membership =>
    (membership.org.memberKey, "yes")

/-! ## Properties that hold for every actor -/

/-- A pattern of two pairs matches a query that has both values. -/
theorem matches_two {first second : Key} {one two : Value} {query : Query}
    (hfirst : query first = some one) (hsecond : query second = some two) :
    Matches [(first, one), (second, two)] query := by
  intro pair hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl
  · exact ⟨one, hfirst, .inr rfl⟩
  · exact ⟨two, hsecond, .inr rfl⟩

/-- A pattern of three pairs matches a query that has all three values. -/
theorem matches_three {first second third : Key} {one two three : Value} {query : Query}
    (hfirst : query first = some one) (hsecond : query second = some two)
    (hthird : query third = some three) :
    Matches [(first, one), (second, two), (third, three)] query := by
  intro pair hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl
  · exact ⟨one, hfirst, .inr rfl⟩
  · exact ⟨two, hsecond, .inr rfl⟩
  · exact ⟨three, hthird, .inr rfl⟩

/-- Whatever the exclusions around every policy refuse, no actor is
allowed. -/
theorem not_allows_of_everyone {actor : Actor} {query : Query}
    (h : everyoneExclusions.Permits query) : ¬ (policyOf actor).Allows query :=
  Policy.not_allows_excluding_of_permits
    (h.mono fun _ hmem => List.mem_append.mpr (.inl hmem))

/-- **No actor passes an IP allow list from outside it**, whatever its role
or its token, organisation owners included. -/
theorem ip_list_refuses_everyone (actor : Actor) (query : Query)
    (hlist : query "ipList" = some "on") (hout : query "ipAllowed" = some "no") :
    ¬ (policyOf actor).Allows query :=
  not_allows_of_everyone ⟨_, List.mem_cons_self, matches_two hlist hout⟩

/-- **No actor pushes to an archived repository**, organisation owners and
tokens included. -/
theorem archived_refuses_push (actor : Actor) (query : Query)
    (harchived : query "archived" = some "yes") (hpush : query "cmd" = some "push") :
    ¬ (policyOf actor).Allows query :=
  not_allows_of_everyone ⟨[("archived", "yes"), ("cmd", "push")], by decide,
    matches_two harchived hpush⟩

/-- **No person approves their own pull request**, whatever roles they hold.
Each token that acts for them carries the same exclusion (`ownExclusions`). -/
theorem author_never_approves (person : Person) (query : Query)
    (happrove : query "cmd" = some "approve") (hauthor : query "prAuthor" = some person.name) :
    ¬ (policyOf (.person person)).Allows query :=
  Policy.not_allows_excluding_of_permits
    ⟨_, List.mem_append.mpr (.inr List.mem_cons_self), matches_two happrove hauthor⟩

/-- **No person submits a review that approves their own pull request**,
whether or not their approval would count. -/
theorem author_never_reviews_approving (person : Person) (query : Query)
    (hreview : query "cmd" = some "review") (hdecision : query "decision" = some "approve")
    (hauthor : query "prAuthor" = some person.name) :
    ¬ (policyOf (.person person)).Allows query :=
  Policy.not_allows_excluding_of_permits
    ⟨_, List.mem_append.mpr (.inr (List.mem_cons_of_mem _ List.mem_cons_self)),
      matches_three hreview hdecision hauthor⟩

/-! ## The world -/

/-- The enterprise `globex`. It enforces the base permission read on every
organisation it owns. -/
def globex : Enterprise := ⟨"globex", some .read⟩

/-- The enterprise `umbrella`. It enforces no permission as the base. -/
def umbrella : Enterprise := ⟨"umbrella", some .noAccess⟩

/-- The organisation `acme`, owned by `globex`. Its own base permission is
read. -/
def acme : Organisation := ⟨"acme", "inOrg_acme", some globex, .read⟩

/-- The organisation `zeta`, owned by `globex`. Its own base permission is
write, which `globex` overrides. -/
def zeta : Organisation := ⟨"zeta", "inOrg_zeta", some globex, .write⟩

/-- The organisation `omega`, which no enterprise owns. Its base permission
is write. -/
def omega : Organisation := ⟨"omega", "inOrg_omega", none, .write⟩

/-- The organisation `ion`, owned by `umbrella`. Its own base permission is
read, which `umbrella` overrides. -/
def ion : Organisation := ⟨"ion", "inOrg_ion", some umbrella, .read⟩

/-- The settings of `acme`, as stored on it: members may create private
repositories and only owners public ones; only owners may delete or
transfer a repository; admins may change visibility and invite outside
collaborators; members may create internal repositories and teams;
forking private and internal repositories is blocked; two-factor
authentication is required, single sign-on is enforced, and there is an IP
allow list; fine-grained tokens need approval; deploy keys are enabled. -/
def acmeSettings : List (Key × Value) :=
  [ ("account", "acme"), ("enterprise", "globex"), ("privateForking", "blocked"),
    ("adminsDelete", "owners"), ("adminsVisibility", "admins"), ("adminsInvite", "admins"),
    ("createPrivate", "members"), ("createPublic", "owners"), ("createInternal", "members"),
    ("membersCreateTeams", "yes"), ("twoFactorRule", "required"), ("sso", "enforced"),
    ("ipList", "on"), ("classicTokens", "allowed"), ("fineTokens", "allowed"),
    ("fineApproval", "required"), ("deployKeys", "enabled") ]

/-- The settings of `zeta`: classic tokens and deploy keys are disabled,
forking private and internal repositories is allowed, members may not
create internal repositories or teams, and no two-factor, single sign-on or
IP rule. -/
def zetaSettings : List (Key × Value) :=
  [ ("account", "zeta"), ("enterprise", "globex"), ("privateForking", "allowed"),
    ("adminsDelete", "admins"), ("adminsVisibility", "owners"), ("adminsInvite", "owners"),
    ("createPrivate", "members"), ("createPublic", "members"), ("createInternal", "owners"),
    ("membersCreateTeams", "no"), ("twoFactorRule", "off"), ("sso", "off"), ("ipList", "off"),
    ("classicTokens", "blocked"), ("fineTokens", "allowed"), ("fineApproval", "off"),
    ("deployKeys", "disabled") ]

/-- The settings of `omega`. -/
def omegaSettings : List (Key × Value) :=
  [ ("account", "omega"), ("privateForking", "allowed"), ("adminsDelete", "admins"),
    ("adminsVisibility", "admins"), ("adminsInvite", "admins"), ("createPrivate", "members"),
    ("createPublic", "members"), ("createInternal", "members"), ("membersCreateTeams", "yes"),
    ("twoFactorRule", "off"), ("sso", "off"), ("ipList", "off"), ("classicTokens", "allowed"),
    ("fineTokens", "allowed"), ("fineApproval", "off"), ("deployKeys", "enabled") ]

/-- The settings of `ion`. -/
def ionSettings : List (Key × Value) :=
  ([ ("account", "ion"), ("enterprise", "umbrella") ] : Pattern) ++ omegaSettings.drop 1

/-- `acme/api`, private. Workflows from forks get no write token. -/
def api : List (Key × Value) :=
  ([ ("repo", "acme/api"), ("visibility", "private"), ("archived", "no"),
    ("forkWriteTokens", "off") ] : Pattern) ++ acmeSettings

/-- `acme/hr`, private. Workflows from forks get a write token. -/
def hr : List (Key × Value) :=
  ([ ("repo", "acme/hr"), ("visibility", "private"), ("archived", "no"),
    ("forkWriteTokens", "on") ] : Pattern) ++ acmeSettings

/-- `acme/site`, public. The setting for write tokens to workflows from forks
does not exist for a public repository. -/
def site : List (Key × Value) :=
  ([("repo", "acme/site"), ("visibility", "public"), ("archived", "no")] : Pattern) ++ acmeSettings

/-- `acme/tools`, internal. -/
def tools : List (Key × Value) :=
  ([("repo", "acme/tools"), ("visibility", "internal"), ("archived", "no")] : Pattern) ++
    acmeSettings

/-- `acme/legacy`, private and archived. -/
def legacy : List (Key × Value) :=
  ([("repo", "acme/legacy"), ("visibility", "private"), ("archived", "yes")] : Pattern) ++
    acmeSettings

/-- `zeta/core`, internal. -/
def core : List (Key × Value) :=
  ([("repo", "zeta/core"), ("visibility", "internal"), ("archived", "no")] : Pattern) ++
    zetaSettings

/-- `zeta/vault`, private. -/
def vault : List (Key × Value) :=
  ([("repo", "zeta/vault"), ("visibility", "private"), ("archived", "no")] : Pattern) ++
    zetaSettings

/-- `zeta/api`, private: a repository of `zeta` with the same short name as
`acme/api`. -/
def zetaApi : List (Key × Value) :=
  ([("repo", "zeta/api"), ("visibility", "private"), ("archived", "no")] : Pattern) ++ zetaSettings

/-- `omega/lab`, private. -/
def lab : List (Key × Value) :=
  ([("repo", "omega/lab"), ("visibility", "private"), ("archived", "no")] : Pattern) ++
    omegaSettings

/-- `ion/box`, private. -/
def box : List (Key × Value) :=
  ([("repo", "ion/box"), ("visibility", "private"), ("archived", "no")] : Pattern) ++ ionSettings

/-- `paul/notes`, a private repository of a personal account. -/
def notes : List (Key × Value) :=
  [ ("repo", "paul/notes"), ("visibility", "private"), ("archived", "no"),
    ("account", "paul"), ("sso", "off") ]

/-- `tara/apiFork`, tara's private fork of `acme/api`. -/
def apiFork : List (Key × Value) :=
  [ ("repo", "tara/apiFork"), ("visibility", "private"), ("archived", "no"),
    ("account", "tara"), ("upstream", "acme/api"), ("sso", "off") ]

/-! Each branch protection rule is named by its stored id (`rule`). The
branch name pattern it was made with is in its doc. -/

/-- An unprotected branch. -/
def unprotected : List (Key × Value) := [("protected", "no")]

/-- Rule 11, on `main`: reviews required, no force pushes or deletions,
admins may bypass. -/
def mainRule : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "11"), ("restrictPush", "no"), ("reviews", "required"),
    ("forcePushes", "blocked"), ("deletions", "blocked"), ("locked", "no"),
    ("adminBypass", "yes") ]

/-- Rule 12, on `dev`: force pushes and deletions allowed for everyone with
write access. -/
def devRule : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "12"), ("restrictPush", "no"), ("reviews", "none"),
    ("forcePushes", "everyone"), ("deletions", "allowed"), ("locked", "no"),
    ("adminBypass", "yes") ]

/-- Rule 13, on `frozen`: as `dev`, but locked. -/
def frozenRule : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "13"), ("restrictPush", "no"), ("reviews", "none"),
    ("forcePushes", "everyone"), ("deletions", "allowed"), ("locked", "yes"),
    ("adminBypass", "yes") ]

/-- Rule 14, on `hotfix`: force pushes allowed for named people. -/
def hotfixRule : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "14"), ("restrictPush", "no"), ("reviews", "none"),
    ("forcePushes", "named"), ("deletions", "blocked"), ("locked", "no"),
    ("adminBypass", "yes") ]

/-- Rule 15, on `stable`: only named people may push. -/
def stableRule : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "15"), ("restrictPush", "yes"), ("reviews", "none"),
    ("forcePushes", "blocked"), ("deletions", "blocked"), ("locked", "no"),
    ("adminBypass", "yes") ]

/-- Rule 16, on `pinned`: as `stable`, and admins may not bypass it. -/
def pinnedRule : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "16"), ("restrictPush", "yes"), ("reviews", "none"),
    ("forcePushes", "blocked"), ("deletions", "blocked"), ("locked", "no"),
    ("adminBypass", "no") ]

/-- Rule 17, on `strict`: reviews required, and admins may not bypass. -/
def strictRule : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "17"), ("restrictPush", "no"),
    ("reviews", "required"), ("forcePushes", "blocked"), ("deletions", "blocked"),
    ("locked", "no"), ("adminBypass", "no") ]

/-- Rule 18, with the name pattern `release/*`: only named people may push,
and nobody is named. -/
def releaseRule : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "18"), ("restrictPush", "yes"), ("reviews", "none"),
    ("forcePushes", "blocked"), ("deletions", "blocked"), ("locked", "no"),
    ("adminBypass", "yes") ]

/-- The ruleset `acme/api/rs1` on `deploy`: it restricts updates, blocks force
pushes and restricts deletions, and its bypass list has the admin role and
the team `acme/release`. -/
def rulesetOne : List (Key × Value) :=
  [ ("protected", "ruleset"), ("ruleset", "acme/api/rs1"), ("restrictUpdates", "yes"),
    ("blockForcePush", "yes"), ("restrictDeletions", "yes"), ("requirePullRequest", "no"),
    ("bypassWrite", "no"), ("bypassMaintain", "no"), ("bypassAdmin", "yes") ]

/-- The ruleset `acme/api/rs2`, which also targets `deploy`: it restricts the
same, and its bypass list is empty. -/
def rulesetTwo : List (Key × Value) :=
  [ ("protected", "ruleset"), ("ruleset", "acme/api/rs2"), ("restrictUpdates", "yes"),
    ("blockForcePush", "yes"), ("restrictDeletions", "yes"), ("requirePullRequest", "no"),
    ("bypassWrite", "no"), ("bypassMaintain", "no"), ("bypassAdmin", "no") ]

/-- `acme/api/rs2` with the admin role added to its bypass list. -/
def rulesetTwoAdmin : List (Key × Value) :=
  [ ("protected", "ruleset"), ("ruleset", "acme/api/rs2"), ("restrictUpdates", "yes"),
    ("blockForcePush", "yes"), ("restrictDeletions", "yes"), ("requirePullRequest", "no"),
    ("bypassWrite", "no"), ("bypassMaintain", "no"), ("bypassAdmin", "yes") ]

/-- The ruleset `acme/api/rs3`, which restricts nothing this file models. -/
def rsOpen : List (Key × Value) :=
  [ ("protected", "ruleset"), ("ruleset", "acme/api/rs3"), ("restrictUpdates", "no"),
    ("blockForcePush", "no"), ("restrictDeletions", "no"), ("requirePullRequest", "no"),
    ("bypassWrite", "no"), ("bypassMaintain", "no"), ("bypassAdmin", "no") ]

/-- The ruleset `acme/api/rs4`, which requires a pull request before
merging and restricts nothing else this file models. -/
def rsReview : List (Key × Value) :=
  [ ("protected", "ruleset"), ("ruleset", "acme/api/rs4"), ("restrictUpdates", "no"),
    ("blockForcePush", "no"), ("restrictDeletions", "no"), ("requirePullRequest", "yes"),
    ("bypassWrite", "no"), ("bypassMaintain", "no"), ("bypassAdmin", "no") ]

/-- Rule 19, with the name pattern `*`: it restricts pushes and force
pushes to the people it names, and admins may not bypass it. -/
def starRule : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "19"), ("restrictPush", "yes"), ("reviews", "none"),
    ("forcePushes", "named"), ("deletions", "blocked"), ("locked", "no"),
    ("adminBypass", "no") ]

/-- Rule 20: only named people may push, everyone with write access may
force push, and admins may not bypass it. -/
def forceRestricted : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "20"), ("restrictPush", "yes"), ("reviews", "none"),
    ("forcePushes", "everyone"), ("deletions", "blocked"), ("locked", "no"),
    ("adminBypass", "no") ]

/-- Rule 21: reviews required, everyone with write access may force push,
and admins may not bypass it. -/
def forceReviewed : List (Key × Value) :=
  [ ("protected", "rule"), ("rule", "21"), ("restrictPush", "no"),
    ("reviews", "required"), ("forcePushes", "everyone"), ("deletions", "blocked"),
    ("locked", "no"), ("adminBypass", "no") ]

/-- The ruleset `acme/api/rs5`, which restricts updates and does not block
force pushes. Its bypass list is empty. -/
def rsForceOnly : List (Key × Value) :=
  [ ("protected", "ruleset"), ("ruleset", "acme/api/rs5"), ("restrictUpdates", "yes"),
    ("blockForcePush", "no"), ("restrictDeletions", "no"), ("requirePullRequest", "no"),
    ("bypassWrite", "no"), ("bypassMaintain", "no"), ("bypassAdmin", "no") ]

/-- A pull request into `main` of `acme/api`, written by mia. -/
def miaPullRequest : List (Key × Value) := ([("prAuthor", "mia")] : Pattern) ++ mainRule ++ api

/-- A pull request into `main` of `acme/api`, written by oscar. -/
def oscarPullRequest : List (Key × Value) := ([("prAuthor", "oscar")] : Pattern) ++ mainRule ++ api

/-- The team `acme/engineering`, with write access to `acme/api`. -/
def engineering : Team := .mk "acme/engineering" acme [⟨"acme/api", .base .write⟩] [] none

/-- The team `acme/appeng`, a child of `engineering`, with no access of its
own. -/
def appeng : Team := .mk "acme/appeng" acme [] [] (some engineering)

/-- The team `acme/identity`, a child of `appeng`, with maintain on
`acme/tools`. -/
def identity : Team :=
  .mk "acme/identity" acme [⟨"acme/tools", .base .maintain⟩] [] (some appeng)

/-- The team `acme/release`, which the bypass list of `acme/api/rs1` names. -/
def releaseTeam : Team := .mk "acme/release" acme [] ["acme/api/rs1"] none

/-- The team `zeta/vaultAdmins`, with admin on `zeta/vault`. -/
def vaultTeam : Team := .mk "zeta/vaultAdmins" zeta [⟨"zeta/vault", .base .admin⟩] [] none

/-- The custom role `releaser`: write, and managing topics. -/
def releaser : CustomRole := ⟨"releaser", .write, ["manageTopics"]⟩

/-- A person who holds nothing, with two-factor authentication on. -/
def nobody (name : Value) : Person := ⟨name, "on", [], [], [], [], [], [], [], [], []⟩

/-- The owner of `acme`, and a member of `zeta`. -/
def olivia : Person :=
  { nobody "olivia" with memberships := [⟨acme, .owner⟩, ⟨zeta, .member⟩] }

/-- An owner of `acme` without two-factor authentication, and a member of
`zeta`. -/
def nico : Person :=
  { nobody "nico" with twoFactor := "off", memberships := [⟨acme, .owner⟩, ⟨zeta, .member⟩] }

/-- A member of `acme` with write on `acme/api`, allowed to push to `stable`
and to force push to `hotfix`. -/
def mia : Person :=
  { nobody "mia" with
    memberships := [⟨acme, .member⟩], grants := [⟨"acme/api", .base .write⟩],
    pushAllowances := [⟨"acme/api", "15"⟩],
    forcePushAllowances := [⟨"acme/api", "14"⟩] }

/-- A member of `acme` on the team `acme/identity`. -/
def eli : Person := { nobody "eli" with memberships := [⟨acme, .member⟩], teams := [identity] }

/-- A member of `acme` on the team `acme/identity`, and its maintainer. -/
def tara : Person :=
  { nobody "tara" with
    memberships := [⟨acme, .member⟩], teams := [identity], maintains := [identity] }

/-- A member of `acme` with the custom role `releaser` on `acme/api`, on the
team `acme/release`. -/
def kim : Person :=
  { nobody "kim" with
    memberships := [⟨acme, .member⟩], grants := [⟨"acme/api", .custom releaser⟩],
    teams := [releaseTeam] }

/-- A member of `acme` with admin on `acme/api`. -/
def ray : Person :=
  { nobody "ray" with
    memberships := [⟨acme, .member⟩], grants := [⟨"acme/api", .base .admin⟩] }

/-- A member of `acme` with triage on `acme/api`. -/
def tia : Person :=
  { nobody "tia" with
    memberships := [⟨acme, .member⟩], grants := [⟨"acme/api", .base .triage⟩] }

/-- A member of `acme` with moderate on `acme/api`. -/
def mona : Person :=
  { nobody "mona" with
    memberships := [⟨acme, .member⟩], grants := [⟨"acme/api", .base .moderate⟩] }

/-- An outside collaborator with read on `acme/api`. -/
def oscar : Person := { nobody "oscar" with collaborations := [⟨"acme/api", .base .read⟩] }

/-- An outside collaborator with write on `acme/api`, named in the push
allowance of `stable`. -/
def owen : Person :=
  { nobody "owen" with
    collaborations := [⟨"acme/api", .base .write⟩], pushAllowances := [⟨"acme/api", "15"⟩] }

/-- An outside collaborator with admin on `zeta/vault`. -/
def osa : Person := { nobody "osa" with collaborations := [⟨"zeta/vault", .base .admin⟩] }

/-- The billing manager of `acme`. -/
def ben : Person := { nobody "ben" with memberships := [⟨acme, .billingManager⟩] }

/-- A member of `acme` and its security manager. -/
def sam : Person :=
  { nobody "sam" with memberships := [⟨acme, .member⟩, ⟨acme, .securityManager⟩] }

/-- A member of `acme` and a moderator. -/
def mo : Person := { nobody "mo" with memberships := [⟨acme, .member⟩, ⟨acme, .moderator⟩] }

/-- A member of `acme` and a GitHub App manager. -/
def ada : Person :=
  { nobody "ada" with memberships := [⟨acme, .member⟩, ⟨acme, .appManager⟩] }

/-- A member of `acme` without two-factor authentication. -/
def nick : Person := { nobody "nick" with twoFactor := "off", memberships := [⟨acme, .member⟩] }

/-- A member of `zeta`. -/
def zed : Person := { nobody "zed" with memberships := [⟨zeta, .member⟩] }

/-- A member of `omega`. -/
def una : Person := { nobody "una" with memberships := [⟨omega, .member⟩] }

/-- A member of `ion`. -/
def ivy : Person := { nobody "ivy" with memberships := [⟨ion, .member⟩] }

/-- A member of `zeta` and `omega` on the team `zeta/vaultAdmins`. -/
def tom : Person :=
  { nobody "tom" with memberships := [⟨zeta, .member⟩, ⟨omega, .member⟩], teams := [vaultTeam] }

/-- A member of `zeta` and `omega` with admin on `zeta/vault` given
directly. -/
def tod : Person :=
  { nobody "tod" with
    memberships := [⟨zeta, .member⟩, ⟨omega, .member⟩],
    grants := [⟨"zeta/vault", .base .admin⟩] }

/-- A person `acme` has blocked indefinitely. -/
def bo : Person := { nobody "bo" with blocks := [⟨"acme", .indefinite⟩] }

/-- A person `acme` has blocked for a time. -/
def bea : Person := { nobody "bea" with blocks := [⟨"acme", .timed⟩] }

/-- A member of `acme` with write on `acme/api`, named in the push and
force push allowances of rule 19, whose pattern is `*`. -/
def wes : Person :=
  { nobody "wes" with
    memberships := [⟨acme, .member⟩], grants := [⟨"acme/api", .base .write⟩],
    pushAllowances := [⟨"acme/api", "19"⟩], forcePushAllowances := [⟨"acme/api", "19"⟩] }

/-- A member of `acme` with read only from the base permission, named in the
push allowance of `stable` and the force push allowance of `hotfix`. -/
def moe : Person :=
  { nobody "moe" with
    memberships := [⟨acme, .member⟩], pushAllowances := [⟨"acme/api", "15"⟩],
    forcePushAllowances := [⟨"acme/api", "14"⟩] }

/-- A member of `acme` and its CI/CD admin. -/
def cid : Person := { nobody "cid" with memberships := [⟨acme, .member⟩, ⟨acme, .ciCdAdmin⟩] }

/-- The organisation `delta`, which no enterprise owns. Its base permission
is admin. -/
def delta : Organisation := ⟨"delta", "inOrg_delta", none, .admin⟩

/-- `delta/x`, private. `delta` lets admins delete and transfer. -/
def deltaRepo : List (Key × Value) :=
  ([("repo", "delta/x"), ("visibility", "private"), ("archived", "no"), ("account", "delta")] :
    Pattern) ++ omegaSettings.drop 1

/-- A member of `delta`, an admin of its repositories through the base
permission, and a member of `omega`. -/
def dan : Person := { nobody "dan" with memberships := [⟨delta, .member⟩, ⟨omega, .member⟩] }

/-- The owner of the personal account `paul`. -/
def paul : Person := nobody "paul"

/-- A collaborator on `paul/notes`. -/
def cara : Person := { nobody "cara" with personalCollaborations := ["paul/notes"] }

/-- Mia's fine-grained token for `acme`: read the contents of `acme/api`. It
is approved. -/
def miaReadToken : FineToken := ⟨mia, "acme", ["acme/api"], [.contentsRead], "approved"⟩

/-- Mia's fine-grained token for `acme`, to write to `acme/api`, still
pending. -/
def miaPendingToken : FineToken := ⟨mia, "acme", ["acme/api"], [.contentsWrite], "pending"⟩

/-- Oscar's fine-grained token for `acme`: read `acme/api`. -/
def oscarToken : FineToken := ⟨oscar, "acme", ["acme/api"], [.contentsRead], "approved"⟩

/-- Mia's classic token with the scope `repo`, authorised for `acme`'s
single sign-on. -/
def miaClassic : ClassicToken := ⟨mia, [.repo], ["acme"]⟩

/-- Mia's classic token with the scope `repo`, not authorised for single
sign-on. -/
def miaUnauthorised : ClassicToken := ⟨mia, [.repo], []⟩

/-- Zed's classic token with the scope `repo`. -/
def zedClassic : ClassicToken := ⟨zed, [.repo], []⟩

/-- An owner of `zeta`. -/
def zoe : Person := { nobody "zoe" with memberships := [⟨zeta, .owner⟩] }

/-- Zoe's classic token with the scope `admin:org`. -/
def zoeClassic : ClassicToken := ⟨zoe, [.adminOrg], []⟩

/-- Olivia's classic token with the scope `admin:org`, authorised for
`acme`'s single sign-on. -/
def oliviaClassic : ClassicToken := ⟨olivia, [.adminOrg], ["acme"]⟩

/-- The app `ci` installed on `acme`, for `acme/api`, with contents and
issues write. -/
def ciApp : Installation :=
  ⟨"ci", "acme", ["acme/api"], [.contentsWrite, .issuesWrite], [], []⟩

/-- The app `ship` installed on `acme`, for `acme/api`, with contents write,
named on the bypass list of `acme/api/rs1` and allowed to push to `stable`. -/
def shipApp : Installation :=
  ⟨"ship", "acme", ["acme/api"], [.contentsWrite], ["acme/api/rs1"], [⟨"acme/api", "15"⟩]⟩

/-- The app `stray` installed on `acme`, for `acme/api` with issues write
only, named in the push allowance of `stable` on `acme/hr`. -/
def strayApp : Installation :=
  ⟨"stray", "acme", ["acme/api"], [.issuesWrite], [], [⟨"acme/hr", "15"⟩]⟩

/-- A workflow in `acme/api` whose `permissions` key lists contents
write. -/
def apiWorkflow : WorkflowToken := ⟨"acme/api", [.contentsWrite]⟩

/-- A workflow in `acme/hr` whose `permissions` key lists contents write. -/
def hrWorkflow : WorkflowToken := ⟨"acme/hr", [.contentsWrite]⟩

/-- A workflow in `acme/site` whose `permissions` key lists contents
write. -/
def siteWorkflow : WorkflowToken := ⟨"acme/site", [.contentsWrite]⟩


/-! ## Contexts -/

/-- The context of an action on a kind of entity. The application's computed
facts are as for a request that passes every check, unless `extra` gives
them: `extra` comes first, and a query takes the first value of a key. -/
def context (cmd kind : Value) (extra : List (Key × Value)) : Query :=
  queryOf (extra ++ [("cmd", cmd), ("kind", kind), ("ipAllowed", "yes"),
    ("ssoActive", "yes"), ("tokenLive", "yes"), ("lifetimeOk", "yes"),
    ("adminChanges", "met")])

/-- An action on a repository. -/
def onRepo (cmd : Value) : Query := context cmd "repository" []

/-- Submitting a review of a pull request, with what the review decides:
`comment`, `approve` or `requestChanges`. -/
def onReview (decision : Value) : Query :=
  context "review" "repository" [("decision", decision)]

/-- An action on a branch of a repository, the branch named. -/
def onBranch (cmd branch : Value) : Query := context cmd "repository" [("branch", branch)]

/-- A merge into `main`, with the computed facts of its reviews given. -/
def mergeMain (approvals lastPush codeOwners : Value) : Query :=
  context "merge" "repository" [("branch", "main"), ("approvals", approvals),
    ("lastPush", lastPush), ("codeOwners", codeOwners)]

/-- An action on an organisation. -/
def onOrg (cmd : Value) : Query := context cmd "organisation" []

/-- An action on a team. -/
def onTeam (cmd : Value) : Query := context cmd "team" []

/-- A team as an entity: its full name, and its organisation's settings. -/
def teamOf (name : Value) (settings : List (Key × Value)) : List (Key × Value) :=
  [("team", name)] ++ settings

/-- Adding a person to a team: the message names the team, and the
application passes its organisation's settings. The person is the
entity. -/
def addTo (team : Value) (settings : List (Key × Value)) : Query :=
  context "addMember" "team" ([("team", team)] ++ settings)

/-- Blocking or unblocking a person from an organisation, whose settings the
application passes. The person is the entity. -/
def userAction (cmd : Value) (settings : List (Key × Value)) : Query :=
  context cmd "user" settings

/-- Whether a person may take an action on an entity. -/
def may (person : Person) (context : Query) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsEntity context (personFacts person) (queryOf entity)

/-- `may` can be computed. -/
instance (person : Person) (context : Query) (entity : List (Key × Value)) :
    Decidable (may person context entity) :=
  inferInstanceAs (Decidable (Policy.AllowsEntity _ _ _ _))

/-- Whether an actor may take an action on an entity. -/
def actorMay (actor : Actor) (context : Query) (entity : List (Key × Value)) : Prop :=
  (policyOf actor).AllowsEntity context (actorFacts actor) (queryOf entity)

/-- `actorMay` can be computed. -/
instance (actor : Actor) (context : Query) (entity : List (Key × Value)) :
    Decidable (actorMay actor context entity) :=
  inferInstanceAs (Decidable (Policy.AllowsEntity _ _ _ _))

/-- Whether an actor may take an action on a branch: one question for each
set of rules the application passes, each set's fields with the
repository's, and the action goes ahead only when every answer is yes. The
sets are every ruleset that targets the branch and the one protection rule
of highest priority, or `unprotected` alone; there is always at least
one. -/
def eachSays (actor : Actor) (context : Query) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Prop :=
  sets ≠ [] ∧ ∀ rules ∈ sets, actorMay actor context (rules ++ repo)

/-- `eachSays` can be computed. -/
instance (actor : Actor) (context : Query) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Decidable (eachSays actor context sets repo) :=
  inferInstanceAs (Decidable (_ ∧ ∀ rules ∈ sets, _))

/-- Whether an actor may force push to a branch. A force push is a push
too, and allowing force pushes overrides no other rule: the application
asks about it as a push and as a force push, of every set of rules, and it
goes ahead only when every answer is yes. -/
def forcePushSays (actor : Actor) (branch : Value) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Prop :=
  eachSays actor (onBranch "push" branch) sets repo ∧
    eachSays actor (onBranch "forcePush" branch) sets repo

/-- `forcePushSays` can be computed. -/
instance (actor : Actor) (branch : Value) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Decidable (forcePushSays actor branch sets repo) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Whether a person may read a repository: the load check. -/
def mayRead (person : Person) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsOperation (onRepo "read") (personFacts person)
    (.load (queryOf entity))

/-- `mayRead` can be computed. -/
instance (person : Person) (entity : List (Key × Value)) :
    Decidable (mayRead person entity) :=
  inferInstanceAs (Decidable (Policy.AllowsOperation _ _ _ _))

/-! ## Personal accounts -/

/-! ### Rule 1: A personal repository's owner may do everything to it (Covered) -/

-- The account's own record names the account. Paul may change the visibility of `notes`,
-- and delete it.
example : may paul (onRepo "setVisibility") notes := by decide
example : (policyOf (.person paul)).AllowsOperation (onRepo "delete") (personFacts paul)
    (.remove (queryOf notes)) := by decide
-- Cara, a collaborator, may not.
example : ¬ may cara (onRepo "setVisibility") notes := by decide
example : ¬ (policyOf (.person cara)).AllowsOperation (onRepo "delete") (personFacts cara)
    (.remove (queryOf notes)) := by decide

/-! ### Rule 2: A personal repository's collaborator may read and write, no more (Covered) -/

example : may cara (onBranch "push" "main") (unprotected ++ notes) := by decide
example : mayRead cara notes := by decide
-- Not an owner's action.
example : ¬ may cara (onRepo "inviteCollaborator") notes := by decide
-- Someone who is not a collaborator may not read it.
example : ¬ mayRead zed notes := by decide

/-! ## Organisation roles -/

/-! ### Rule 3: An organisation owner administers it and all its repositories (Covered) -/

example : may olivia (onRepo "manageAccess") api := by decide
example : may olivia (onOrg "inviteMember") acmeSettings := by decide
-- A member may do neither.
example : ¬ may mia (onRepo "manageAccess") api := by decide
example : ¬ may mia (onOrg "inviteMember") acmeSettings := by decide
-- Owning `acme` reaches nothing of `zeta`'s repository of the same short name.
example : ¬ may olivia (onRepo "manageAccess") zetaApi := by decide

/-! ### Rule 4: A member creates private or public repositories where allowed (Covered)

The repository to be created is the entity, as the caller writes it. The
organisation's settings are stored on the organisation, and the application
passes them in the context, as for a transfer, so the caller's entity
cannot forge them or leave them out.
-/

/-- A new repository of `acme`, with a visibility, as the caller writes
it. -/
def newRepo (visibility : Value) : List (Key × Value) :=
  [("repo", "acme/new"), ("visibility", visibility), ("archived", "no"), ("account", "acme")]

/-- The context of creating a repository in an organisation, its stored
settings passed. -/
def createIn (settings : List (Key × Value)) (extra : List (Key × Value)) : Query :=
  context "create" "repository" (extra ++ settings)

/-- Whether a person may create a repository in an organisation. -/
def mayCreate (person : Person) (settings : List (Key × Value))
    (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsOperation (createIn settings []) (personFacts person)
    (.create (queryOf entity))

/-- `mayCreate` can be computed. -/
instance (person : Person) (settings entity : List (Key × Value)) :
    Decidable (mayCreate person settings entity) :=
  inferInstanceAs (Decidable (Policy.AllowsOperation _ _ _ _))

-- `acme` lets members create private repositories, and keeps public ones to owners.
example : mayCreate mia acmeSettings (newRepo "private") := by decide
example : ¬ mayCreate mia acmeSettings (newRepo "public") := by decide
example : mayCreate olivia acmeSettings (newRepo "public") := by decide
-- Writing the setting into the entity changes nothing.
example : ¬ mayCreate mia acmeSettings
    (newRepo "public" ++ ([("createPublic", "members")] : Pattern)) := by
  decide
-- Nor does leaving out the two-factor rule: nick, without it, may not create.
example : ¬ mayCreate nick acmeSettings
    (newRepo "private" ++ ([("createPrivate", "members")] : Pattern)) := by
  decide
-- Nor the single sign-on and IP settings.
example : ¬ (policyOf (.person mia)).AllowsOperation
    (createIn acmeSettings [("ssoActive", "no"), ("ipAllowed", "no")]) (personFacts mia)
    (.create (queryOf (newRepo "private"))) := by decide

/-! ### Rule 5: A member creates internal repositories only where allowed (Covered) -/

example : mayCreate mia acmeSettings (newRepo "internal") := by decide
-- `zeta` keeps internal repositories to owners.
example : ¬ mayCreate zed zetaSettings
    [("repo", "zeta/new"), ("visibility", "internal"), ("archived", "no"),
      ("account", "zeta")] := by decide

/-! ### Rule 6: A member creates a team only where the organisation allows it (Covered) -/

-- `acme` lets members create teams, and `zeta` does not.
example : may mia (onOrg "createTeam") acmeSettings := by decide
example : ¬ may zed (onOrg "createTeam") zetaSettings := by decide
-- An owner may, whatever the setting.
example : may olivia (onOrg "createTeam") acmeSettings := by decide

/-! ### Rule 7: Each other predefined organisation role allows what its column lists (Covered)

Billing manager, security manager, app manager, moderator and CI/CD admin.
Moderators and security managers hide comments in every repository, as
the table of predefined roles says; owners and moderators set interaction
limits.
-/

-- A billing manager may manage billing, and may not read a private repository.
example : may ben (onOrg "manageBilling") acmeSettings := by decide
example : ¬ mayRead ben hr := by decide
-- A security manager may read every repository, and may not push.
example : mayRead sam hr := by decide
example : ¬ may sam (onBranch "push" "feature/x") (unprotected ++ hr) := by decide
-- An app manager may manage app registrations, and may not install an app.
example : may ada (onOrg "manageApps") acmeSettings := by decide
example : ¬ may ada (onOrg "installApp") acmeSettings := by decide
-- A CI/CD admin manages Actions, and an app manager may not.
example : may cid (onOrg "manageActions") acmeSettings := by decide
example : ¬ may ada (onOrg "manageActions") acmeSettings := by decide
-- An owner has what each of these roles has.
example : may olivia (onOrg "manageActions") acmeSettings := by decide
example : may olivia (onOrg "manageSecurity") acmeSettings := by decide
-- Hiding comments, in a private repository too.
example : may mo (onRepo "hideComment") api := by decide
example : may sam (onRepo "hideComment") api := by decide
example : may olivia (onRepo "hideComment") api := by decide
example : ¬ may ben (onRepo "hideComment") site := by decide
example : ¬ may zed (onRepo "hideComment") site := by decide
-- Interaction limits.
example : may mo (onOrg "limitInteractions") acmeSettings := by decide
example : may olivia (onOrg "limitInteractions") acmeSettings := by decide
example : ¬ may mia (onOrg "limitInteractions") acmeSettings := by decide

/-! ### Rule 8: Owners and moderators block only people who are not members (Covered)

The person to be blocked is the entity, with one fact for each
organisation they are a member of. The membership that lets its holder
block gives an exclusion for its own organisation's key.
-/

-- Zed is not a member of `acme`: mo and olivia may block him, and unblock him.
example : may mo (userAction "blockUser" acmeSettings) (personEntity zed) := by decide
example : may olivia (userAction "unblockUser" acmeSettings) (personEntity zed) := by decide
-- Eli is a member: neither may block him.
example : ¬ may mo (userAction "blockUser" acmeSettings) (personEntity eli) := by decide
example : ¬ may olivia (userAction "blockUser" acmeSettings) (personEntity eli) := by decide
-- A member who is not a moderator may not block anyone.
example : ¬ may mia (userAction "blockUser" acmeSettings) (personEntity zed) := by decide

/-! ### Rule 9: An outside collaborator reaches only the repositories given (Covered) -/

example : mayRead oscar api := by decide
-- Base permission does not reach them: a member reads `hr`, oscar does not.
example : mayRead mo hr := by decide
example : ¬ mayRead oscar hr := by decide
-- Nor does internal visibility.
example : ¬ mayRead oscar tools := by decide
-- An admin who is an outside collaborator does not get what the settings give members.
example : may osa (onRepo "manageAccess") vault := by decide
example : ¬ (policyOf (.person osa)).AllowsOperation (onRepo "delete") (personFacts osa)
    (.remove (queryOf vault)) := by decide

/-- The ids of a list of entities. -/
def ids (entities : List Query) : List (Option Value) := entities.map (· "repo")

-- A list shows oscar the repository he is added to, and the public one.
example : ids ((policyOf (.person oscar)).visible (onRepo "read") (personFacts oscar)
      [queryOf api, queryOf hr, queryOf site, queryOf tools]) =
    ids [queryOf api, queryOf site] := by decide

/-! ## Repository roles and teams -/

/-! ### Rule 10: The base permission applies to every member on every repository (Covered) -/

-- `acme`'s base is read: a member with no other role reads `hr`, and may not push to it.
example : mayRead mo hr := by decide
example : ¬ may mo (onBranch "push" "feature/x") (unprotected ++ hr) := by decide

/-! ### Rule 11: Each repository role allows its column, and the roles are no chain (Covered) -/

-- Triage may move a discussion, and moderate may not.
example : may tia (onRepo "moveDiscussion") api := by decide
example : ¬ may mona (onRepo "moveDiscussion") api := by decide
-- Moderate may edit anyone's issue, and triage may not.
example : may mona (onRepo "editIssue") api := by decide
example : ¬ may tia (onRepo "editIssue") api := by decide
-- A grant on `acme/api` reaches nothing of `zeta/api`.
example : may mia (onBranch "push" "feature/x") (unprotected ++ api) := by decide
example : ¬ may mia (onBranch "push" "feature/x") (unprotected ++ zetaApi) := by decide
example : ¬ mayRead mia zetaApi := by decide

/-! ### Rule 12: Roles from several routes add up (Covered) -/

-- Eli has read on `api` from the base permission, and write through a team: he may push.
example : may eli (onBranch "push" "feature/x") (unprotected ++ api) := by decide
-- Mo has only the base permission, and may not.
example : ¬ may mo (onBranch "push" "feature/x") (unprotected ++ api) := by decide

/-! ### Rule 13: A team's access reaches its child teams, at every level (Covered) -/

-- `engineering` has write on `api`, two levels above `identity`, eli's team.
example : may eli (onBranch "push" "feature/x") (unprotected ++ api) := by decide
-- `identity`'s own maintain on `tools`.
example : may eli (onRepo "manageTopics") tools := by decide
-- No team of his reaches `hr`, nor `zeta/api`.
example : ¬ may eli (onBranch "push" "feature/x") (unprotected ++ hr) := by decide
example : ¬ may eli (onBranch "push" "feature/x") (unprotected ++ zetaApi) := by decide

/-! ### Rule 14: A team maintainer manages their own team (Covered) -/

example : may tara (onTeam "editTeam") (teamOf "acme/identity" acmeSettings) := by decide
-- Not another team, nor a team of `zeta` with the same short name.
example : ¬ may tara (onTeam "editTeam") (teamOf "acme/engineering" acmeSettings) := by decide
example : ¬ may tara (onTeam "editTeam") (teamOf "zeta/identity" zetaSettings) := by decide
-- A member of the team who is not its maintainer may not.
example : ¬ may eli (onTeam "editTeam") (teamOf "acme/identity" acmeSettings) := by decide

/-! ### Rule 15: A maintainer adds only members of the organisation; owners anyone (Covered)

The person to be added is the entity, with one fact for each organisation
they are a member of. The maintainer's record follows the stored link
from the team to its organisation and writes that organisation's key into
the pattern. No two values are compared. An owner may also invite someone
who is not a member, who joins the organisation and the team.
-/

-- Eli is a member of `acme`; zed is a member of `zeta` only.
example : may tara (addTo "acme/identity" acmeSettings) (personEntity eli) := by decide
example : ¬ may tara (addTo "acme/identity" acmeSettings) (personEntity zed) := by decide
-- Not to a team tara does not maintain.
example : ¬ may tara (addTo "acme/engineering" acmeSettings) (personEntity eli) := by decide
-- The owner may add zed, who is not a member.
example : may olivia (addTo "acme/identity" acmeSettings) (personEntity zed) := by decide

/-- **A person's organisation and a team's cannot be compared.** No policy
allows exactly the queries in which the organisation of the person to be
added, passed as a value, is the team's. This is why the membership is
passed with the organisation in the key (rule 15). -/
theorem no_policy_compares_person_and_team_org :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query "candidateOrg" = some value ∧ query "account" = some value :=
  Policy.no_policy_relates_two_keys (by decide)

/-! ### Rule 16: A custom role allows its inherited role and its added permissions (Covered) -/

-- Kim's `releaser` is write and managing topics.
example : may kim (onRepo "manageTopics") api := by decide
example : may kim (onRepo "createRelease") api := by decide
example : ¬ may kim (onRepo "manageAccess") api := by decide

/-! ## Visibility, forks and archiving -/

/-! ### Rule 17: Anyone may read and fork a public repository, none a private one (Covered) -/

example : mayRead zed site := by decide
example : may zed (onRepo "fork") site := by decide
example : ¬ mayRead zed api := by decide
example : ¬ may zed (onRepo "fork") api := by decide

/-! ### Rule 18: Every enterprise member may read every internal repository (Covered) -/

-- Zed is a member of `zeta`, not of `acme`, and reads `acme/tools`.
example : mayRead zed tools := by decide
-- An outside collaborator is not an enterprise member, nor is a member of `omega`.
example : ¬ mayRead oscar tools := by decide
example : ¬ mayRead una tools := by decide

/-! ### Rule 19: A private or internal repository is forked only where allowed (Covered) -/

-- `zeta` allows forking of private and internal repositories, and `acme` does not, even
-- for its owner.
example : may olivia (onRepo "fork") vault := by decide
example : may olivia (onRepo "fork") core := by decide
example : ¬ may olivia (onRepo "fork") api := by decide
example : ¬ may olivia (onRepo "fork") tools := by decide
example : ¬ may zed (onRepo "fork") tools := by decide

/-! ### Rule 20: A private fork inherits its upstream's team access only (Covered) -/

-- Eli writes to `api` through a team, and so to tara's private fork of it.
example : may eli (onBranch "push" "feature/x") (unprotected ++ apiFork) := by decide
-- Mia writes to `api` by a grant of her own, which the fork does not inherit.
example : may mia (onBranch "push" "feature/x") (unprotected ++ api) := by decide
example : ¬ may mia (onBranch "push" "feature/x") (unprotected ++ apiFork) := by decide

/-! ### Rule 21: An archived repository is read-only for everyone (Covered) -/

example : mayRead olivia legacy := by decide
example : may olivia (onRepo "unarchive") legacy := by decide
example : ¬ may olivia (onBranch "push" "feature/x") (unprotected ++ legacy) := by decide
example : ¬ may olivia (onRepo "openIssue") legacy := by decide
-- Its comments are read-only: no comment is hidden.
example : may olivia (onRepo "hideComment") api := by decide
example : ¬ may olivia (onRepo "hideComment") legacy := by decide

/-! ## Moderation -/

/-! ### Rule 22: A blocked person may not fork, open issues or comment there (Covered)

The block is a record naming the person, and it gives an exclusion for
the organisation's repositories, public ones included.
-/

-- Bo, blocked by `acme`, may still read `acme/site`, and may not fork it or comment.
example : mayRead bo site := by decide
example : ¬ may bo (onRepo "fork") site := by decide
example : ¬ may bo (onRepo "comment") site := by decide
example : ¬ may bo (onRepo "openIssue") site := by decide
-- Zed, not blocked, may.
example : may zed (onRepo "comment") site := by decide

/-! ### Rule 23: A block for a time ends when the time runs out (Computed fact)

The application works out `blockLive`, `yes` or `no`: whether the time
now is before the end of the block. That compares times
(`no_policy_reads_expiry`).
-/

example : ¬ may bea (context "fork" "repository" [("blockLive", "yes")]) site := by decide
example : may bea (context "fork" "repository" [("blockLive", "no")]) site := by decide

/-! ### Rule 24: An interaction limit refuses those it covers (Computed fact)

The application works out `interactionLimited`, `yes` or `no`: whether a
limit is in force on the public repository, and the actor falls under its
type. That reads the limit's duration, the account's age and the actor's
prior contributions (`no_policy_reads_expiry`,
`no_policy_checks_account_age`). Members of the organisation are never
covered, which the application's answer includes.
-/

example : may zed (context "comment" "repository" [("interactionLimited", "no")]) site := by
  decide
example : ¬ may zed (context "comment" "repository" [("interactionLimited", "yes")]) site := by
  decide

/-- **An account's age against a limit is not a fact a policy can see.** No
policy allows exactly the queries in which an account's age is below the
age a limit asks for, each a number (rule 24). -/
theorem no_policy_checks_account_age :
    ¬ ∃ policy : Policy, ∀ age limit : Nat,
        policy.Allows (queryOf [("accountAge", .number age), ("limitAge", .number limit)]) ↔
          age < limit :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ## Organisation settings -/

/-! ### Rule 25: An admin deletes, changes visibility or invites only with leave (Covered) -/

/-- Whether a person may delete a repository. -/
def mayDelete (person : Person) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsOperation (onRepo "delete") (personFacts person)
    (.remove (queryOf entity))

/-- `mayDelete` can be computed. -/
instance (person : Person) (entity : List (Key × Value)) :
    Decidable (mayDelete person entity) :=
  inferInstanceAs (Decidable (Policy.AllowsOperation _ _ _ _))

-- `acme` keeps deletion to owners, and lets admins change visibility and invite.
example : ¬ mayDelete ray api := by decide
example : mayDelete olivia api := by decide
example : may ray (onRepo "setVisibility") api := by decide
example : may ray (onRepo "inviteCollaborator") api := by decide
-- `zeta` lets admins delete: tom is an admin of `vault` through a team.
example : mayDelete tom vault := by decide
-- Dan is an admin of `delta/x` through the base permission.
example : mayDelete dan deltaRepo := by decide
example : may dan (onRepo "setVisibility") deltaRepo := by decide

/-! ### Rule 26: A transfer needs leave from the source and from the target (Covered)

The target is named by the message. The application passes the target's
settings for members creating private, public and internal repositories,
as they are stored. The policy asks for both sides with `Policy.both`,
under the same two-factor and single sign-on exclusions as the rest of the
person's records.
-/

/-- A transfer to an account, with that account's settings for members
creating private and public repositories. -/
def transferTo (account createPrivate createPublic : Value) : Query :=
  context "transfer" "repository" [("targetAccount", account),
    ("targetCreatePrivate", createPrivate), ("targetCreatePublic", createPublic)]

-- Olivia owns `acme` and is a member of `zeta`, whose members may create repositories.
example : may olivia (transferTo "zeta" "members" "members") api := by decide
-- She is not a member of `omega`.
example : ¬ may olivia (transferTo "omega" "members" "members") api := by decide
-- A private repository needs the target's setting for private ones.
example : ¬ may olivia (transferTo "zeta" "owners" "members") api := by decide
-- Ray is an admin of `api`, but `acme` keeps transfers to owners, and he is not in `zeta`.
example : ¬ may ray (transferTo "zeta" "members" "members") api := by decide
-- An admin through a team or through the base permission transfers as one given admin
-- directly.
example : may tom (transferTo "omega" "members" "members") vault := by decide
example : may tod (transferTo "omega" "members" "members") vault := by decide
example : may dan (transferTo "omega" "members" "members") deltaRepo := by decide
-- Nico owns `acme` without two-factor authentication: no transfer.
example : ¬ may nico (transferTo "zeta" "members" "members") api := by decide
-- Without a single sign-on session, olivia may not transfer.
example : ¬ may olivia (context "transfer" "repository" [("targetAccount", "zeta"),
    ("targetCreatePrivate", "members"), ("ssoActive", "no")]) api := by decide

/-! ### Rule 27: Under required two-factor, a person without it reaches nothing (Covered) -/

example : ¬ mayRead nick hr := by decide
example : mayRead mo hr := by decide
-- A public repository is still open to him.
example : mayRead nick site := by decide
-- An owner without it reaches nothing of the organisation either.
example : ¬ mayRead nico api := by decide

/-! ### Rule 28: Under enforced single sign-on, a member needs a live session (Computed fact)

The application works out `ssoActive`, `yes` or `no`: whether the person
has a single sign-on session for the entity's organisation that began less
than 24 hours ago, or the identity provider's own period. That compares
times (`no_policy_reads_expiry`). On a public repository of the
organisation, a member without a session may still read and fork.
-/

example : may mia (context "read" "repository" [("ssoActive", "yes")]) api := by decide
example : ¬ may mia (context "read" "repository" [("ssoActive", "no")]) api := by decide
example : ¬ may olivia (context "read" "repository" [("ssoActive", "no")]) api := by decide
example : may oscar (context "read" "repository" [("ssoActive", "no")]) api := by decide
-- A public repository: mia reads it without a session, and may not comment.
example : may mia (context "read" "repository" [("ssoActive", "no")]) site := by decide
example : ¬ may mia (context "comment" "repository" [("ssoActive", "no")]) site := by decide
example : may zed (context "comment" "repository" [("ssoActive", "no")]) site := by decide
-- An outside collaborator is not asked for a session, on a branch they are named to
-- push to either: owen pushes to `stable` without one. Wes, a member, is refused on
-- the branch he is named for.
example : may owen (context "push" "repository" [("branch", "stable"), ("ssoActive", "no")])
    (stableRule ++ api) := by decide
example : ¬ may wes (context "push" "repository" [("branch", "other"), ("ssoActive", "no")])
    (starRule ++ api) := by decide

/-- **Expiry is not a fact a policy can see.** No policy allows exactly the
queries in which the time now is before an expiry, each a number: a token's
(rule 50), the end of a single sign-on session (rule 28), of a block (rule
23), or of an interaction limit (rule 24). -/
theorem no_policy_reads_expiry :
    ¬ ∃ policy : Policy, ∀ now expiresAt : Nat,
        policy.Allows (queryOf [("now", .number now), ("expiresAt", .number expiresAt)]) ↔
          now < expiresAt :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ### Rule 29: Under an IP allow list, an address outside it is refused (Computed fact)

The application works out `ipAllowed`, `yes` or `no`: whether the
request's address is in one of the ranges of the list. That matches part
of an address (`no_policy_matches_address_range`). Once it is given, no
actor passes (`ip_list_refuses_everyone`).
-/

example : may olivia (context "read" "repository" [("ipAllowed", "yes")]) api := by decide
example : ¬ may olivia (context "read" "repository" [("ipAllowed", "no")]) api := by decide
-- A public repository too, for someone signed in.
example : ¬ may olivia (context "read" "repository" [("ipAllowed", "no")]) site := by decide

/-- **An IP range is not something a policy can ask for.** No policy allows
exactly the addresses, written as text, that start with `10.1.`, as those
of the range `10.1.0.0/16` do (rule 29). -/
theorem no_policy_matches_address_range :
    ¬ ∃ policy : Policy, ∀ address : String,
        policy.Allows (queryOf [("address", .text address)]) ↔
          "10.1.".toList <+: address.toList :=
  Policy.no_policy_tests_prefix "address" (by decide)

/-! ### Rule 30: An enterprise's enforced base permission overrides the organisation's (Covered)

The builder follows the link from an organisation to its enterprise, and
takes the base permission the enterprise enforces: none, read, write or
admin. `zeta` sets write for itself, and `globex` enforces read. `ion`
sets read, and `umbrella` enforces none.
-/

example : mayRead zed vault := by decide
example : ¬ may zed (onBranch "push" "feature/x") (unprotected ++ vault) := by decide
example : ¬ mayRead ivy box := by decide
-- `omega` belongs to no enterprise, and its own write holds.
example : may una (onBranch "push" "feature/x") (unprotected ++ lab) := by decide

/-! ### Rule 31: Where an organisation disables deploy keys, none works (Covered) -/

-- `acme` enables deploy keys, and `zeta` disables them.
example : actorMay (.deployKey (.readOnly "acme/api")) (onRepo "read") api := by decide
example : ¬ actorMay (.deployKey (.readOnly "zeta/vault")) (onRepo "read") vault := by decide

/-! ## Branch protection and rulesets -/

/-! ### Rule 32: A protected branch takes no force push or deletion, unless allowed (Covered) -/

example : may mia (onBranch "forcePush" "dev") (devRule ++ api) := by decide
example : ¬ may mia (onBranch "forcePush" "main") (mainRule ++ api) := by decide
example : may mia (onBranch "deleteBranch" "dev") (devRule ++ api) := by decide
example : ¬ may mia (onBranch "deleteBranch" "main") (mainRule ++ api) := by decide
-- On `hotfix` force pushes are for named people: mia is named, eli is not.
example : may mia (onBranch "forcePush" "hotfix") (hotfixRule ++ api) := by decide
example : ¬ may eli (onBranch "forcePush" "hotfix") (hotfixRule ++ api) := by decide
-- An allowance is held to write access: moe, with read only, is named and refused.
example : ¬ may moe (onBranch "forcePush" "hotfix") (hotfixRule ++ api) := by decide
-- A rule is named by its id: wes is named on rule 19, whose pattern is `*`, and not on
-- `hotfix`'s.
example : ¬ may wes (onBranch "forcePush" "hotfix") (hotfixRule ++ api) := by decide
example : may wes (onBranch "forcePush" "other") (starRule ++ api) := by decide
-- A force push is a push too, and is asked about as both (`forcePushSays`): allowing
-- force pushes overrides no other rule. Mia force pushes to `dev`. She is refused where
-- the rule also restricts pushes or requires reviews, and by a ruleset that restricts
-- updates or requires a pull request.
example : forcePushSays (.person mia) "dev" [devRule] api := by decide
example : ¬ forcePushSays (.person mia) "x" [forceRestricted] api := by decide
example : ¬ forcePushSays (.person mia) "x" [forceReviewed] api := by decide
example : forcePushSays (.person mia) "x" [rsOpen] api := by decide
example : ¬ forcePushSays (.person mia) "x" [rsForceOnly] api := by decide
example : ¬ forcePushSays (.person mia) "x" [rsReview] api := by decide
-- Ray, an admin, is among those a restriction on pushes lets push, and is held to
-- required reviews where he may not bypass them.
example : forcePushSays (.person ray) "x" [forceRestricted] api := by decide
example : ¬ forcePushSays (.person ray) "x" [forceReviewed] api := by decide
-- Wes is named to push and to force push on rule 19. Named to force push alone, he is
-- refused: the rule restricts pushes.
example : forcePushSays (.person wes) "other" [starRule] api := by decide
example : ¬ forcePushSays (.person { wes with pushAllowances := [] }) "other" [starRule]
    api := by decide

/-! ### Rule 33: A locked branch takes no push, force push or deletion (Covered)

The setting that stops admins bypassing a rule comes after the lock among
the rule's settings, and the page says the rule's restrictions do not
apply to admins unless it is set. So an admin pushes to a locked branch
whose rule lets admins bypass it.
-/

example : may mia (onBranch "push" "dev") (devRule ++ api) := by decide
example : ¬ may mia (onBranch "push" "frozen") (frozenRule ++ api) := by decide
example : ¬ may mia (onBranch "deleteBranch" "frozen") (frozenRule ++ api) := by decide
example : ¬ may mia (onBranch "forcePush" "frozen") (frozenRule ++ api) := by decide
example : may ray (onBranch "push" "frozen") (frozenRule ++ api) := by decide

/-! ### Rule 34: A rule restricting pushes lets only those it names, and admins, push (Covered)

Admins are always able to push to a branch whose rule restricts pushes,
under the rule's other conditions. Maintain is not named: the protected
branches page names admins and the bypass permission only. An allowance
names the rule by its id, and is held to write access, and for an app to
its repositories with contents write and a live token.
-/

example : may mia (onBranch "push" "stable") (stableRule ++ api) := by decide
example : ¬ may eli (onBranch "push" "stable") (stableRule ++ api) := by decide
-- Eli has maintain on `tools`, and is refused there too.
example : ¬ may eli (onBranch "push" "stable") (stableRule ++ tools) := by decide
-- Ray is an admin, and pushes to `pinned`, which admins may not bypass.
example : may ray (onBranch "push" "pinned") (pinnedRule ++ api) := by decide
-- Moe holds an allowance with read only, and is refused.
example : ¬ may moe (onBranch "push" "stable") (stableRule ++ api) := by decide
-- Wes is named on rule 19 only: he pushes there, and not to `stable` or `pinned`.
example : may wes (onBranch "push" "other") (starRule ++ api) := by decide
example : ¬ may wes (onBranch "push" "stable") (stableRule ++ api) := by decide
example : ¬ may wes (onBranch "push" "pinned") (pinnedRule ++ api) := by decide

/-- **A rule's pattern `*` is not something a pattern can ask for.** No
policy allows exactly the queries whose `rule` is the text `*`, which is
why an allowance names a rule by its id (rule 34). -/
theorem no_policy_asks_for_rule_star :
    ¬ ∃ policy : Policy, ∀ value : Value,
        policy.Allows (queryOf [("rule", value)]) ↔ value = star :=
  Policy.no_policy_asks_for_star "rule"

/-! ### Rule 35: With required reviews, changes come by an approved pull request (Computed fact)

The application works out `approvals`, `met` or `unmet`: whether the
approving reviews from people with write access, not dismissed as stale,
are at least the number the rule requires. That counts and compares
(`no_policy_counts_approvals`).
-/

example : ¬ may eli (onBranch "push" "main") (mainRule ++ api) := by decide
example : may eli (mergeMain "met" "met" "met") (mainRule ++ api) := by decide
example : ¬ may eli (mergeMain "unmet" "met" "met") (mainRule ++ api) := by decide

/-- **Too few approvals is not a fact a policy can see.** No policy allows
exactly the queries in which the approvals given are fewer than the
approvals required, each a number (rules 35 and 45). -/
theorem no_policy_counts_approvals :
    ¬ ∃ policy : Policy, ∀ given required : Nat,
        policy.Allows (queryOf [("approvalsGiven", .number given),
          ("approvalsRequired", .number required)]) ↔ given < required :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ### Rule 36: The author of a pull request may not approve it (Covered)

Each person's policy excludes approving a pull request whose author is that
person (`author_never_approves`), and submitting a review of it that
approves (`author_never_reviews_approving`).

`approve` is the approval that counts toward a merge, which the roles table
gives to write and above. Submitting a review is `review`, which read has,
with what the review decides in `decision`. An approval submitted with read
access alone is recorded and does not count.
-/

example : ¬ may mia (onRepo "approve") miaPullRequest := by decide
example : may eli (onRepo "approve") miaPullRequest := by decide
-- Oscar has read only. His review that approves is taken, and is no approval that
-- counts.
example : may oscar (onReview "approve") miaPullRequest := by decide
example : ¬ may oscar (onRepo "approve") miaPullRequest := by decide
-- On a pull request he wrote, oscar comments in a review, and may not approve in one.
example : may oscar (onReview "comment") oscarPullRequest := by decide
example : ¬ may oscar (onReview "approve") oscarPullRequest := by decide
-- Mia, who has write, comments on her own, and may not submit an approval of it.
example : may mia (onReview "comment") miaPullRequest := by decide
example : ¬ may mia (onReview "approve") miaPullRequest := by decide

/-! ### Rule 37: The last push needs approval from someone else, if asked (Computed fact)

The application works out `lastPush`, `met` or `unmet`: whether someone
other than the person who pushed last has approved since that push. The
check is made at the merge, whose actor is neither the pusher nor the
approver. It needs some approval, after the last push, by someone other
than the pusher: an "or" over other records, where the method joins
answers only with "and", and an order of two times. An exclusion at the
approval on the last pusher would refuse an approval GitHub allows: the
pusher may approve, and the approval does not count
(`no_policy_compares_pusher_and_approver`).
-/

example : may eli (mergeMain "met" "met" "met") (mainRule ++ api) := by decide
example : ¬ may eli (mergeMain "met" "unmet" "met") (mainRule ++ api) := by decide

/-- **The last pusher and the approver cannot be compared.** No policy
allows exactly the queries in which the person who approved is the person
who pushed last (rule 37). -/
theorem no_policy_compares_pusher_and_approver :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query "lastPusher" = some value ∧ query "approver" = some value :=
  Policy.no_policy_relates_two_keys (by decide)

/-! ### Rule 38: A code owner must approve a change to their files, if asked (Computed fact)

The application works out `codeOwners`, `met` or `unmet`: whether each
changed file whose path matches a line of the `CODEOWNERS` file of the base
branch, the last matching line winning, has an approval from one of that
line's owners. That matches paths against patterns
(`no_policy_matches_code_owner_path`).
-/

example : may eli (mergeMain "met" "met" "met") (mainRule ++ api) := by decide
example : ¬ may eli (mergeMain "met" "met" "unmet") (mainRule ++ api) := by decide

/-- **A code owners path is not something a policy can ask for.** No policy
allows exactly the changed paths under `docs/` (rule 38). -/
theorem no_policy_matches_code_owner_path :
    ¬ ∃ policy : Policy, ∀ path : String,
        policy.Allows (queryOf [("path", .text path)]) ↔ "docs/".toList <+: path.toList :=
  Policy.no_policy_tests_prefix "path" (by decide)

/-! ### Rule 39: An admin who requests changes must approve before a merge (Computed fact)

The application works out `adminChanges`, `met` or `unmet`: whether every
person with admin permissions whose latest review requests changes has
since approved. That relates each review to the later ones by time
(`no_policy_reads_expiry` for the order of two times).
-/

example : may eli (context "merge" "repository" [("branch", "main"), ("approvals", "met"),
    ("lastPush", "met"), ("codeOwners", "met"), ("adminChanges", "met")])
    (mainRule ++ api) := by decide
example : ¬ may eli (context "merge" "repository" [("branch", "main"), ("approvals", "met"),
    ("lastPush", "met"), ("codeOwners", "met"), ("adminChanges", "unmet")])
    (mainRule ++ api) := by decide

/-! ### Rule 40: An admin bypasses a branch rule unless the rule forbids it (Covered) -/

-- Ray, an admin, merges into `main` without approvals.
example : may ray (mergeMain "unmet" "unmet" "unmet") (mainRule ++ api) := by decide
-- `strict` does not let admins bypass it.
example : ¬ may ray (context "merge" "repository" [("branch", "strict"), ("approvals", "unmet"),
    ("lastPush", "met"), ("codeOwners", "met")]) (strictRule ++ api) := by decide
example : ¬ may ray (onBranch "push" "strict") (strictRule ++ api) := by decide
-- A writer has no bypass on `main`.
example : ¬ may eli (mergeMain "unmet" "met" "met") (mainRule ++ api) := by decide

/-! ### Rule 41: A rule or ruleset applies to each branch its pattern matches (Computed fact)

The application works out which rules and rulesets target the branch
named, by matching the name against each one's `fnmatch` pattern, and
passes their fields. `release/1.0` matches `release/*`, and `feature/x`
matches no rule. Matching part of a name is not something a policy can do
(`no_policy_matches_branch_pattern`).
-/

example : ¬ may eli (onBranch "push" "release/1.0") (releaseRule ++ api) := by decide
example : may eli (onBranch "push" "feature/x") (unprotected ++ api) := by decide

/-- **A branch name pattern is not something a policy can ask for.** No
policy allows exactly the branches whose name starts with `release/`
(rule 41). -/
theorem no_policy_matches_branch_pattern :
    ¬ ∃ policy : Policy, ∀ branch : String,
        policy.Allows (queryOf [("branch", .text branch)]) ↔
          "release/".toList <+: branch.toList :=
  Policy.no_policy_tests_prefix "branch" (by decide)

/-! ### Rule 42: Of a branch's protection rules, only the first in priority applies (Computed fact)

A rule that names the branch exactly comes first; among rules with special
characters, the one created first. The application chooses the rule and
passes it alone. That compares names and orders creation times
(`no_policy_orders_rules`).
-/

-- `dev` matches both the rule for `dev` and the rule for `*`: only `dev`'s is asked.
example : eachSays (.person mia) (onBranch "push" "dev") [devRule] api := by decide
-- Asking both would refuse a push GitHub allows.
example : ¬ eachSays (.person mia) (onBranch "push" "dev") [devRule, mainRule] api := by decide

/-- **The order rules were made in is not a fact a policy can see.** No
policy allows exactly the queries in which one rule was created before
another, each time a number (rule 42). -/
theorem no_policy_orders_rules :
    ¬ ∃ policy : Policy, ∀ first second : Nat,
        policy.Allows (queryOf [("ruleCreated", .number first),
          ("otherCreated", .number second)]) ↔ first < second :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ### Rule 43: A ruleset lets only its bypass list make the moves it restricts (Covered)

Updates (push and merge), force pushes and deletions. A team on the bypass
list gives its members a bypass held to the repositories they may write
to. A ruleset is named by its repository and name.
-/

-- Kim's team is on `rs1`'s bypass list, and so is the admin role.
example : may kim (onBranch "push" "deploy") (rulesetOne ++ api) := by decide
example : may kim (onBranch "merge" "deploy") (rulesetOne ++ api) := by decide
example : may ray (onBranch "push" "deploy") (rulesetOne ++ api) := by decide
-- The write role is not.
example : ¬ may mia (onBranch "push" "deploy") (rulesetOne ++ api) := by decide
example : ¬ may mia (onBranch "merge" "deploy") (rulesetOne ++ api) := by decide
-- Kim has read only on `hr`: the bypass gives no push there.
example : ¬ may kim (onBranch "push" "deploy") (rulesetOne ++ hr) := by decide
-- A ruleset that restricts nothing lets a writer push and merge.
example : may mia (onBranch "merge" "x") (rsOpen ++ api) := by decide
example : may mia (onBranch "push" "x") (rsOpen ++ api) := by decide
-- Force pushes and deletions.
example : may ray (onBranch "deleteBranch" "deploy") (rulesetOne ++ api) := by decide
example : may kim (onBranch "forcePush" "deploy") (rulesetOne ++ api) := by decide
example : ¬ may mia (onBranch "deleteBranch" "deploy") (rulesetOne ++ api) := by decide
example : ¬ may mia (onBranch "forcePush" "deploy") (rulesetOne ++ api) := by decide
example : may mia (onBranch "deleteBranch" "x") (rsOpen ++ api) := by decide

/-! ### Rule 44: A ruleset requiring a pull request refuses a direct push (Covered) -/

example : ¬ may mia (onBranch "push" "x") (rsReview ++ api) := by decide
example : may mia (onBranch "push" "x") (rsOpen ++ api) := by decide

/-! ### Rule 45: A ruleset requiring a pull request asks for its approvals (Computed fact)

As rule 35: the application works out `approvals` for the ruleset's
number (`no_policy_counts_approvals`).
-/

example : may mia (context "merge" "repository" [("branch", "x"), ("approvals", "met")])
    (rsReview ++ api) := by decide
example : ¬ may mia (context "merge" "repository" [("branch", "x"), ("approvals", "unmet")])
    (rsReview ++ api) := by decide

/-! ### Rule 46: Every ruleset that targets a branch applies, each asked alone (Covered)

`deploy` is targeted by `rs1`, whose bypass list names kim's team, and by
`rs2`, whose bypass list is empty. Each is asked about on its own, with
the one protection rule of rule 42, and the push goes ahead only when
every answer is yes. A branch nothing targets is asked about once, as
`unprotected`.
-/

-- Kim is refused, in either order: `rs2` binds her.
example : ¬ eachSays (.person kim) (onBranch "push" "deploy") [rulesetOne, rulesetTwo] api := by
  decide
example : ¬ eachSays (.person kim) (onBranch "push" "deploy") [rulesetTwo, rulesetOne] api := by
  decide
example : eachSays (.person kim) (onBranch "push" "deploy") [rulesetOne] api := by decide
-- Ray passes when both lists have the admin role.
example : eachSays (.person ray) (onBranch "push" "deploy") [rulesetOne, rulesetTwoAdmin] api := by
  decide
example : ¬ eachSays (.person ray) (onBranch "push" "deploy") [rulesetOne, rulesetTwo] api := by
  decide
-- A ruleset with a protection rule: `dev` and an open ruleset pass, `main` does not.
example : eachSays (.person mia) (onBranch "push" "deploy") [devRule, rsOpen] api := by decide
example : ¬ eachSays (.person mia) (onBranch "push" "deploy") [mainRule, rsOpen] api := by decide
-- No set is never asked: an untargeted branch is `unprotected`.
example : ¬ eachSays (.person zed) (onBranch "push" "x") [] api := by decide
example : ¬ eachSays (.person zed) (onBranch "push" "x") [unprotected] api := by decide
example : eachSays (.person mia) (onBranch "push" "x") [unprotected] api := by decide

/-! ## Tokens, keys and apps -/

/-! ### Rule 47: A token acting for a person is held to both it and the person (Covered) -/

-- Mia's classic token has `repo`, and mia may push to `api`.
example : actorMay (.classicToken miaClassic) (onBranch "push" "feature/x")
    (unprotected ++ api) := by decide
-- The scope covers managing access, but mia may not manage access.
example : ¬ actorMay (.classicToken miaClassic) (onRepo "manageAccess") api := by decide
-- The app `ci` may write to `api`. Acting for oscar, who may only read, it may only read.
example : actorMay (.appUser ciApp oscar) (onRepo "read") api := by decide
example : ¬ actorMay (.appUser ciApp oscar) (onBranch "push" "feature/x")
    (unprotected ++ api) := by decide

/-! ### Rule 48: A fine-grained token reaches its chosen repositories, and public ones (Covered) -/

example : actorMay (.fineToken miaReadToken) (onRepo "read") api := by decide
example : actorMay (.fineToken miaReadToken) (onRepo "read") site := by decide
-- Not a permission it lacks.
example : ¬ actorMay (.fineToken miaReadToken) (onBranch "push" "feature/x")
    (unprotected ++ api) := by decide
-- Not a repository it was not given, though mia may read it.
example : mayRead mia tools := by decide
example : ¬ actorMay (.fineToken miaReadToken) (onRepo "read") tools := by decide
-- Not through an outside collaboration: oscar reads `api`, his token does not.
example : ¬ actorMay (.fineToken oscarToken) (onRepo "read") api := by decide

/-! ### Rule 49: An organisation may block tokens or require their approval (Covered)

The approval is a positive condition of the token's grant: only an
approved token, or one of an organisation that needs no approval, passes.
-/

-- `acme` requires approval: mia's pending token may not read `api`, and may read `site`.
example : ¬ actorMay (.fineToken miaPendingToken) (onRepo "read") api := by decide
example : actorMay (.fineToken miaPendingToken) (onRepo "read") site := by decide
-- A denied request passes no more than a pending one.
example : ¬ actorMay (.fineToken { miaReadToken with approval := "denied" }) (onRepo "read")
    api := by decide
-- `zeta` blocks classic tokens: zed reads `vault`, his classic token does not.
example : mayRead zed vault := by decide
example : ¬ actorMay (.classicToken zedClassic) (onRepo "read") vault := by decide
-- The block reaches the organisation and its teams too. Zoe, an owner of `zeta`, invites
-- a member, and her classic token with `admin:org` does not. Olivia's does in `acme`,
-- which allows classic tokens.
example : may zoe (onOrg "inviteMember") zetaSettings := by decide
example : ¬ actorMay (.classicToken zoeClassic) (onOrg "inviteMember") zetaSettings := by
  decide
example : ¬ actorMay (.classicToken zoeClassic) (onTeam "editTeam")
    (teamOf "zeta/vaultAdmins" zetaSettings) := by decide
example : actorMay (.classicToken oliviaClassic) (onOrg "inviteMember") acmeSettings := by
  decide

/-! ### Rule 50: A token past its expiry is no longer used (Computed fact)

The application works out `tokenLive`, `yes` or `no`: whether the time now
is before the token's expiry date. For a `GITHUB_TOKEN` that is the end of
its job, or its maximum lifetime. That compares times
(`no_policy_reads_expiry`).
-/

example : actorMay (.fineToken miaReadToken) (context "read" "repository" [("tokenLive", "yes")])
    api := by decide
example : ¬ actorMay (.fineToken miaReadToken)
    (context "read" "repository" [("tokenLive", "no")]) api := by decide
example : ¬ actorMay (.workflow apiWorkflow)
    (context "push" "repository" [("tokenLive", "no"), ("branch", "feature/x")])
    (unprotected ++ api) := by decide

/-! ### Rule 51: A token whose lifetime breaks the maximum is blocked (Computed fact)

The application works out `lifetimeOk`, `yes` or `no`: whether the token's
lifetime is within the maximum the entity's organisation sets, and `yes`
for a token whose owner is not a member of it. That compares numbers
(`no_policy_checks_lifetime`). The token's grants ask for `yes`.
-/

example : actorMay (.fineToken miaReadToken) (context "read" "repository" [("lifetimeOk", "yes")])
    api := by decide
example : ¬ actorMay (.fineToken miaReadToken)
    (context "read" "repository" [("lifetimeOk", "no")]) api := by decide
-- Left out, it is not `yes`, and the grant does not match.
example : ¬ (policyOf (.fineToken miaReadToken)).AllowsEntity
    (queryOf [("cmd", "read"), ("kind", "repository"), ("tokenLive", "yes")])
    (actorFacts (.fineToken miaReadToken)) (queryOf api) := by decide

/-- **A lifetime within a limit is not a fact a policy can see.** No policy
allows exactly the queries in which the organisation's maximum lifetime is
below a token's lifetime, each a number (rule 51). -/
theorem no_policy_checks_lifetime :
    ¬ ∃ policy : Policy, ∀ maximum lifetime : Nat,
        policy.Allows (queryOf [("maxLifetime", .number maximum),
          ("lifetime", .number lifetime)]) ↔ maximum < lifetime :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ### Rule 52: A classic token reaches a single sign-on organisation once authorised (Covered)

The authorisation stays until it is revoked, so the token needs no web
session: its owner's policy is built without the single sign-on
exclusion. Without it, the token may only read and fork the
organisation's public repositories.
-/

example : actorMay (.classicToken miaClassic) (onRepo "read") api := by decide
example : actorMay (.classicToken miaClassic)
    (context "read" "repository" [("ssoActive", "no")]) api := by decide
example : ¬ actorMay (.classicToken miaUnauthorised) (onRepo "read") api := by decide
example : actorMay (.classicToken miaUnauthorised) (onRepo "read") site := by decide
-- Mia comments on `site` with her authorised token, and not with the other.
example : actorMay (.classicToken miaClassic) (onRepo "comment") site := by decide
example : ¬ actorMay (.classicToken miaUnauthorised) (onRepo "comment") site := by decide

/-! ### Rule 53: An installation token does what the app may, on its repositories (Covered) -/

example : actorMay (.installation ciApp) (onBranch "push" "feature/x") (unprotected ++ api) := by
  decide
example : actorMay (.installation ciApp) (onRepo "openIssue") api := by decide
example : ¬ actorMay (.installation ciApp) (onBranch "push" "feature/x") (unprotected ++ hr) := by
  decide

/-! ### Rule 54: A credential meets branch rules and rulesets as a person with write does (Covered)

Contents write makes the moves write access makes. An app can be named in
a rule's push allowance, held to its repositories with contents write and
to a live token, and on a ruleset's bypass list.
-/

-- `dev` lets anyone with write push: the app, the workflow and the key may.
example : actorMay (.installation ciApp) (onBranch "push" "dev") (devRule ++ api) := by decide
example : actorMay (.workflow apiWorkflow) (onBranch "push" "dev") (devRule ++ api) := by decide
example : actorMay (.deployKey (.readWrite "acme/api")) (onBranch "push" "dev")
    (devRule ++ api) := by decide
-- `stable` restricts pushes: `ship` is named and `ci` is not.
example : actorMay (.installation shipApp) (onBranch "push" "stable") (stableRule ++ api) := by
  decide
example : ¬ actorMay (.installation ciApp) (onBranch "push" "stable") (stableRule ++ api) := by
  decide
-- Not once `ship`'s token has expired.
example : ¬ actorMay (.installation shipApp)
    (context "push" "repository" [("tokenLive", "no"), ("branch", "stable")])
    (stableRule ++ api) := by decide
-- `stray` is named on `hr`'s `stable`, but has no contents write and is not installed there.
example : ¬ actorMay (.installation strayApp) (onBranch "push" "stable") (stableRule ++ hr) := by
  decide
-- `rs1` names `ship` on its bypass list, and not `ci`.
example : actorMay (.installation shipApp) (onBranch "push" "deploy") (rulesetOne ++ api) := by
  decide
example : ¬ actorMay (.installation ciApp) (onBranch "push" "deploy") (rulesetOne ++ api) := by
  decide

/-! ### Rule 55: A deploy key reads one repository, and with write acts as its admin (Covered) -/

example : actorMay (.deployKey (.readOnly "acme/api")) (onRepo "read") api := by decide
example : ¬ actorMay (.deployKey (.readOnly "acme/api")) (onBranch "push" "feature/x")
    (unprotected ++ api) := by decide
example : actorMay (.deployKey (.readWrite "acme/api")) (onBranch "forcePush" "feature/x")
    (unprotected ++ api) := by decide
example : actorMay (.deployKey (.readWrite "acme/api")) (onBranch "push" "main")
    (mainRule ++ api) := by decide
example : ¬ actorMay (.deployKey (.readWrite "acme/api")) (onRepo "read") hr := by decide
example : ¬ actorMay (.deployKey (.readWrite "acme/api")) (onRepo "read") zetaApi := by decide

/-! ### Rule 56: A `GITHUB_TOKEN` reaches its own repository, with listed permissions (Covered) -/

example : actorMay (.workflow apiWorkflow) (onBranch "push" "feature/x") (unprotected ++ api) := by
  decide
-- Issues are not listed, so they are none.
example : ¬ actorMay (.workflow apiWorkflow) (onRepo "openIssue") api := by decide
-- Another repository.
example : ¬ actorMay (.workflow apiWorkflow) (onBranch "push" "feature/x")
    (unprotected ++ hr) := by decide

/-! ### Rule 57: A workflow from a fork's pull request gets no write, unless allowed (Covered)

The setting that sends write tokens to such workflows is available to
private repositories only.
-/

/-- An action by a workflow that a pull request from a fork started. -/
def fromFork (cmd : Value) : Query :=
  context cmd "repository" [("trigger", "forkPullRequest"), ("branch", "feature/x")]

example : ¬ actorMay (.workflow apiWorkflow) (fromFork "push") (unprotected ++ api) := by decide
example : actorMay (.workflow apiWorkflow) (fromFork "read") api := by decide
-- `hr`, private, sends write tokens to workflows from forks.
example : actorMay (.workflow hrWorkflow) (fromFork "push") (unprotected ++ hr) := by decide
-- `site` is public, and its workflows from forks get no write.
example : ¬ actorMay (.workflow siteWorkflow) (fromFork "push") (unprotected ++ site) := by decide

end SenecaAccess.Coverage.GitHub
