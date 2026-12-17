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
  organisations have put on them. Each record gives patterns with its own
  values written in. A team record follows the stored link to its parent,
  and a membership follows the link from the organisation to its
  enterprise.
* A record may take away as well as give. A membership that lets its
  holder block users gives an exclusion for a person who is a member of
  the organisation, and a block gives an exclusion for the person blocked.
* A token, a key or an app installation holds its own grants. A token that
  acts for a person may do only what its own grants and its owner's policy
  both allow (`Policy.both`). A bypass of a ruleset that a team gives, and
  an allowance to push, are likewise held to the repositories their holder
  may write to, for an app with contents write and a live token. The
  `GITHUB_TOKEN` of a run that a pull request from a fork started holds
  write only where its repository allows it.
* Around every policy is an exclusion that no grant escapes: an archived
  repository is not changed, a private or internal repository is not
  forked where the organisation forbids it, a deploy key does nothing
  where the organisation disables deploy keys, nothing passes an IP allow
  list from an address outside it, and an interaction limit holds.

The builder never looks at the entity being checked. It never compares two
values, counts, does arithmetic, matches part of a text or reads a clock.
The tables of the model (what each role may do) are written out.

**The facts.** Each check has three queries, each key under its mark.

* The message: the action (`cmd`), the kind of entity (`kind`), and what
  the sender names: the branch (`branch`), what a review decides
  (`decision`), the account a transfer is to (`target_account`), and the
  organisation (`org`) or team (`team`) an action on a person is for.
  `kind` is the kind of entity, as Seneca's `name` is: the store loads or
  writes the entity of the kind the message names, so a message that
  names `organisation` is never checked against a repository. This is
  the one thing about the message the analysis rests on.
* The facts about the request: the actor's record, under `@actor.`:
  `@actor.user`, `@actor.two_factor` and, for a fine-grained token,
  `@actor.token_approval`. Each is stored: on the person's account, or on
  the token's record. The system values the core fills would sit beside
  them, under `$`, but no policy here tests one, so the analysis takes the
  core to fill none, and nothing else is in this query. Which kind of
  credential acts is not among the facts. It decides whose policy is
  checked: a person signed in, each kind of token, a deploy key and an
  app are each an actor with a policy of its own (`policyOf`).
* The entity's facts: the repository's own fields, bare, as `@repo` and
  `@visibility`; the settings of the organisation it belongs to, as the
  record `org`; for an action on a branch the fields of the protection
  rule or ruleset asked about, as the record `protection`; the pull
  request, as the record `pull_request`; the settings of the account a
  transfer is to, as the record `target`; and every derived value, under
  `%`: `%ip_allowed`, `%sso_active`, `%interaction_limited`,
  `%block_live`, `%token_live`, `%lifetime_ok`, `%approvals`,
  `%last_push`, `%code_owners`, `%admin_changes`, `%org_member` and
  `%applies`. An action on an organisation passes the organisation as
  the record `org`. An action on a team passes the team's own fields and its organisation.
  An action on a person passes the person's name, the organisation the
  action is for, and whether the person is a member of it.
* The keys that say which records were passed (`markRecord`): `@org.` and
  `@pull_request.`. The exclusions test the fields of these two records
  and of no other (`TestsPassed`). Every check is passed both, with no fields
  where the entity has none: a repository in a personal account is passed
  the record `org` empty, and a check about no pull request the record
  `pull_request` empty. A field that a passed record lacks is absent, and
  a pair of an exclusion that tests it is not met. A record that is not
  passed is left out, and a pair that tests one of its fields counts as
  met (see "A missing field, and a record left out" at the end).

**It asks more than once.** An action on a branch is asked about once for
each branch protection rule and each ruleset of the repository, or once
as unprotected where it has none (`eachSays`). Each question has its own
record `protection` and its own derived values, `%applies` among them:
whether the record's branch name pattern fits the branch and, for a
protection rule, whether it is the one of highest priority among those
that fit. The action goes ahead only when every answer is yes.

**Reading the file.** The definitions come first, then the world, then one
section for each rule in the order of the page. Each section has a case
allowed and a case refused, each proved `by decide`. A rule that needs a
derived value names it, and says what it is worked out from.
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

/-- What the read role may do to a repository, apart from submitting a
review. -/
def readActions : List Value := ["read", "fork", "openIssue", "comment"]

/-- Submitting a review of a pull request, within a scope, for each thing
a review can decide: `comment`, `requestChanges` or `approve`. The message
names what the review decides, and a review that names none is given
nothing. A review that approves asks that the record `pull_request` give
its author (`@pull_request.author: *`), so it is refused where the record
is passed without an author. A missing author is absent, and an exclusion
that tests it is not met, so without this the author's own exclusion
would have nothing to test. Where the record is not passed at all, the
author is left out, and each person's exclusion on it applies as well. -/
def reviewPatterns (scope : Pattern) : List Pattern :=
  [ scope ++ ([("cmd", "review"), ("decision", "comment")] : Pattern),
    scope ++ ([("cmd", "review"), ("decision", "requestChanges")] : Pattern),
    scope ++ ([("cmd", "review"), ("decision", "approve"), ("@pull_request.author", star)] :
      Pattern) ]

/-- What the read role allows within a scope. -/
def readGrant (scope : Pattern) : List Pattern :=
  onScope scope readActions ++ reviewPatterns scope

/-- What each role may do to a repository, apart from reviews and what
happens on a branch. The table is not a chain: triage may move a
discussion and moderate may not, and moderate may edit anyone's issue and
triage may not. -/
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

/-- Patterns that read a record `protection`, each asking for the derived
value `%applies: true`: a record's fields bind only where it applies. -/
def whenApplies (patterns : List Pattern) : List Pattern :=
  patterns.map fun pattern => pattern ++ ([("%applies", true)] : Pattern)

/-- The four moves on a branch. -/
def branchActions : List Value := ["push", "merge", "forcePush", "deleteBranch"]

/-- The moves on a branch of a ruleset that the ruleset lets anyone with
write access make: where it does not restrict updates, a direct push where
it does not require a pull request, and a merge, once the derived value
`%approvals` says the approvals it requires are met where it requires a
pull request; a force push where it does not block them; and a deletion
where it does not restrict deletions. A force push is a push too, and is
asked about as both (`forcePushSays`): its pattern here says only that the
ruleset lets force pushes through. -/
def rulesetOpen (scope : Pattern) : List Pattern :=
  [ scope ++ ([("cmd", "push"), ("@protection.protected", "ruleset"),
      ("@protection.restrict_updates", false),
      ("@protection.require_pull_request", false)] : Pattern),
    scope ++ ([("cmd", "merge"), ("@protection.protected", "ruleset"),
      ("@protection.restrict_updates", false),
      ("@protection.require_pull_request", false)] : Pattern),
    scope ++ ([("cmd", "merge"), ("@protection.protected", "ruleset"),
      ("@protection.restrict_updates", false), ("@protection.require_pull_request", true),
      ("%approvals", true)] : Pattern),
    scope ++ ([("cmd", "forcePush"), ("@protection.protected", "ruleset"),
      ("@protection.block_force_push", false)] : Pattern),
    scope ++ ([("cmd", "deleteBranch"), ("@protection.protected", "ruleset"),
      ("@protection.restrict_deletions", false)] : Pattern) ]

/-- The moves on a branch of a ruleset that a place on its bypass list
allows, whatever it restricts. The scope names the bypass. -/
def rulesetBypass (scope : Pattern) : List Pattern :=
  whenApplies (onScope (scope ++ ([("@protection.protected", "ruleset")] : Pattern))
    branchActions)

/-- The derived values a merge with required reviews asks for: the
approvals, the approval of the last push, the code owners, and changes an
admin requested, each met. -/
def reviewsMet : Pattern :=
  [("%approvals", true), ("%last_push", true), ("%code_owners", true),
    ("%admin_changes", true)]

/--
The moves on a branch that need only write access to the repository. A
repository with no rule or ruleset is asked about once, as unprotected,
and takes any of them. A record that does not apply to the branch
(`%applies: false`) restricts nothing, and takes any of them too. A
record that applies (`%applies: true`) decides the rest from its fields.
For a branch protection rule: pushes and merges only where it does not
restrict who may push, a direct push only where it requires no reviews, a
merge with required reviews only once the derived values say they are met
(`reviewsMet`), force pushes and deletions only where the rule allows them
for everyone with write access, and nothing on a locked branch. A force
push is a push too, and is asked about as both (`forcePushSays`). A
ruleset decides by `rulesetOpen`. Every pattern that reads a record asks
for `%applies` with a value, so a question whose `%applies` is left out
matches none of them.
-/
def openMoves (scope : Pattern) : List Pattern :=
  onScope (scope ++ ([("@protection.protected", "no")] : Pattern)) branchActions ++
    onScope (scope ++ ([("%applies", false)] : Pattern)) branchActions ++
    whenApplies
      ([ scope ++ ([("cmd", "push"), ("@protection.protected", "rule"),
          ("@protection.restrict_push", false), ("@protection.reviews", false),
          ("@protection.locked", false)] : Pattern),
        scope ++ ([("cmd", "merge"), ("@protection.protected", "rule"),
          ("@protection.restrict_push", false), ("@protection.reviews", false),
          ("@protection.locked", false)] : Pattern),
        scope ++ ([("cmd", "merge"), ("@protection.protected", "rule"),
          ("@protection.restrict_push", false), ("@protection.reviews", true),
          ("@protection.locked", false)] : Pattern) ++ reviewsMet,
        scope ++ ([("cmd", "forcePush"), ("@protection.protected", "rule"),
          ("@protection.force_pushes", "everyone"), ("@protection.locked", false)] : Pattern),
        scope ++ ([("cmd", "deleteBranch"), ("@protection.protected", "rule"),
          ("@protection.deletions", true), ("@protection.locked", false)] : Pattern) ] ++
        rulesetOpen scope)

/-- What admin adds on a branch protected by a rule. Where the rule lets
admins bypass it, a push or a merge past it. Where it does not, admins are
still among those who may push to a branch whose rule restricts pushes,
under the rule's other conditions. -/
def adminRuleMoves (scope : Pattern) : List Pattern := whenApplies
  [ scope ++ ([("cmd", "push"), ("@protection.protected", "rule"),
      ("@protection.admin_bypass", true)] : Pattern),
    scope ++ ([("cmd", "merge"), ("@protection.protected", "rule"),
      ("@protection.admin_bypass", true)] : Pattern),
    scope ++ ([("cmd", "push"), ("@protection.protected", "rule"),
      ("@protection.restrict_push", true), ("@protection.reviews", false),
      ("@protection.locked", false)] : Pattern),
    scope ++ ([("cmd", "merge"), ("@protection.protected", "rule"),
      ("@protection.restrict_push", true), ("@protection.reviews", false),
      ("@protection.locked", false)] : Pattern),
    scope ++ ([("cmd", "merge"), ("@protection.protected", "rule"),
      ("@protection.restrict_push", true), ("@protection.reviews", true),
      ("@protection.locked", false)] : Pattern) ++ reviewsMet ]

/-- The moves on a branch of each role: write's own, and a place on a
ruleset's bypass list for each role the list can name. -/
def branchMoves (scope : Pattern) : BaseRole → List Pattern
  | .read | .triage | .moderate => []
  | .write =>
    openMoves scope ++ rulesetBypass (scope ++ ([("@protection.bypass_write", true)] : Pattern))
  | .maintain =>
    openMoves scope ++ rulesetBypass (scope ++ ([("@protection.bypass_write", true)] : Pattern)) ++
      rulesetBypass (scope ++ ([("@protection.bypass_maintain", true)] : Pattern))
  | .admin =>
    openMoves scope ++ rulesetBypass (scope ++ ([("@protection.bypass_write", true)] : Pattern)) ++
      rulesetBypass (scope ++ ([("@protection.bypass_maintain", true)] : Pattern)) ++
      rulesetBypass (scope ++ ([("@protection.bypass_admin", true)] : Pattern)) ++
      adminRuleMoves scope

/-- The branch patterns of each role: its moves, and approving a pull
request, for write and above. `approve` is the approval that counts toward
a merge, the roles table's "Approve or request changes to a pull request
with required reviews". Submitting a review is `review`, which read has:
the message says what the review decides (`decision`), and an approval
submitted with read access alone is recorded and does not count. An
approval asks that the record `pull_request` give its author
(`@pull_request.author: *`). -/
def branchFor (scope : Pattern) (role : BaseRole) : List Pattern :=
  match role with
  | .read | .triage | .moderate => []
  | _ => branchMoves scope role ++
    [scope ++ ([("cmd", "approve"), ("@pull_request.author", star)] : Pattern)]

/-- What a role allows within a scope. -/
def baseGrant (scope : Pattern) (role : BaseRole) : List Pattern :=
  onScope scope (plainActions role) ++ reviewPatterns scope ++ branchFor scope role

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
    [ scope ++ ([("cmd", "delete"), ("@org.admins_delete", true)] : Pattern),
      scope ++ ([("cmd", "setVisibility"), ("@org.admins_visibility", true)] : Pattern),
      scope ++ ([("cmd", "inviteCollaborator"), ("@org.admins_invite", true)] : Pattern) ]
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
  | .base .admin =>
    [scope ++ ([("cmd", "transfer"), ("@org.admins_delete", true)] : Pattern)]
  | _ => []

/-- What the owner of an account may do to every repository of it, within
the scope that names the account: all that admin may, hiding any comment,
and the actions an organisation keeps to its owners. -/
def accountOwnerGrant (scope : Pattern) : List Pattern :=
  baseGrant scope .admin ++
    onScope scope (["delete", "setVisibility", "inviteCollaborator", "hideComment"] :
      List Value) ++
    ([ ([("kind", "repository"), ("cmd", "create")] : Pattern) ++ scope ] : List Pattern)

/-! ## Organisations, teams and people -/

/-- An enterprise account, and the base permission it enforces on every
organisation it owns, if any. -/
structure Enterprise where
  /-- The enterprise's name. -/
  name : Value
  /-- The base permission it enforces, or none if each organisation sets
  its own. -/
  enforcedBase : Option BaseLevel

/-- An organisation: its name, its enterprise, if any, and its own base
permission. -/
structure Organisation where
  /-- The organisation's name. -/
  name : Value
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
  /-- The branch protection rule's id, a number. -/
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
  /-- Whether they use two-factor authentication. -/
  twoFactor : Bool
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

/-- The scope of what a membership gives on every repository of an
organisation: the repository's account, and the record `org` of that
organisation, which the grant asks for by its account. A check whose
record `org` is passed without the account, or is not passed, gets nothing
from these grants. Where the record is not passed, the exclusions that
test its fields apply as well. -/
def orgRepos (org : Value) : Pattern := [("@account", org), ("@org.account", org)]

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
  | .admin => [scope ++ ([("cmd", "transfer"), ("@org.admins_delete", true)] : Pattern)]
  | _ => []

/-- What the base permission gives a member, on every repository of the
organisation. -/
def basePatterns (org : Organisation) : List Pattern :=
  levelGrant (orgRepos org.name) (basePermission org)

/-- What a member of an organisation in an enterprise may do to every
internal repository of the enterprise: what read allows. The enterprise is
a field of the record of the repository's organisation. -/
def internalPatterns (org : Organisation) : List Pattern :=
  match org.enterprise with
  | some enterprise =>
    readGrant [("@org.enterprise", enterprise.name), ("@visibility", "internal")]
  | none => []

/-- What an organisation owner may do to the organisation. -/
def ownerOrgActions : List Value :=
  ["inviteMember", "manageBilling", "manageForking", "manageSecurity", "manageApps",
    "manageActions", "installApp", "seeMembers", "createTeam", "limitInteractions"]

/-- The scope of an action on an organisation: the organisation is passed
as the record `org`. -/
def orgScope (org : Value) : Pattern :=
  [("kind", "organisation"), ("@org.account", org)]

/-- Blocking and unblocking a user, for the organisation the message
names. -/
def blockPatterns (org : Value) : List Pattern :=
  onScope [("kind", "user"), ("org", org)] ["blockUser", "unblockUser"]

/-- The patterns of a membership, by its role. -/
def membershipPatterns (membership : Membership) : List Pattern :=
  let org := membership.org.name
  match membership.role with
  | .owner =>
    accountOwnerGrant (orgRepos org) ++ internalPatterns membership.org ++
      onScope (orgScope org) ownerOrgActions ++
      onScope [("kind", "team"), ("@org.account", org)]
        ["editTeam", "removeMember", "addMember"] ++
      blockPatterns org
  | .member =>
    basePatterns membership.org ++ internalPatterns membership.org ++
      onScope (orgScope org) ["seeMembers"] ++
      ([ orgScope org ++ ([("cmd", "createTeam"), ("@org.members_create_teams", true)] :
          Pattern),
        [("kind", "repository"), ("cmd", "create"), ("@account", org),
          ("@visibility", "private"), ("@org.create_private", true)],
        [("kind", "repository"), ("cmd", "create"), ("@account", org),
          ("@visibility", "public"), ("@org.create_public", true)],
        [("kind", "repository"), ("cmd", "create"), ("@account", org),
          ("@visibility", "internal"), ("@org.create_internal", true)] ] : List Pattern)
  | .billingManager => onScope (orgScope org) ["manageBilling"]
  | .moderator =>
    blockPatterns org ++ onScope (orgScope org) ["limitInteractions"] ++
      onScope (orgRepos org) ["hideComment"]
  | .securityManager =>
    onScope (orgScope org) ["manageSecurity"] ++ readGrant (orgRepos org) ++
      onScope (orgRepos org) ["hideComment"]
  | .appManager => onScope (orgScope org) ["manageApps"]
  | .ciCdAdmin => onScope (orgScope org) ["manageActions"]

/-- What a membership takes away: an owner or a moderator may not block a
member of the organisation. The derived value `%org_member` says whether
the person to be blocked is a member of the organisation the message
names. Where it is left out, the exclusion still applies. -/
def membershipExclusions (membership : Membership) : Permission :=
  match membership.role with
  | .owner | .moderator =>
    [ [("kind", "user"), ("org", membership.org.name), ("cmd", "blockUser"),
        ("%org_member", true)] ]
  | _ => []

/-- What a membership takes away on a public repository of its
organisation where single sign-on is enforced: without a session, a member
may read and fork it, and do nothing else there. -/
def membershipPublicSso (membership : Membership) : Permission :=
  (["openIssue", "comment"] : List Value).map fun action =>
    [("@account", membership.org.name), ("@org.sso", true), ("%sso_active", false),
      ("cmd", action)]

/-- What a membership reaches with write access or more: every repository
of an organisation the person owns, or whose base permission is write or
admin. -/
def membershipWrites (membership : Membership) : List Pattern :=
  match membership.role with
  | .owner => [orgRepos membership.org.name]
  | .member => levelWrites (orgRepos membership.org.name) (basePermission membership.org)
  | _ => []

/-- The patterns of a repository role given to a member on one
repository. -/
def grantPatterns (grant : RepoGrant) : List Pattern :=
  memberRoleGrant [("@repo", grant.repo)] grant.role

/-- The patterns of a repository role given to an outside collaborator. -/
def collaborationPatterns (grant : RepoGrant) : List Pattern :=
  roleGrant [("@repo", grant.repo)] grant.role

/-- The patterns a team gives its members: each role that reaches the team,
on the repository, which is its organisation's and asks for the record
`org` by its account, and on every private fork of it, which may be in a
personal account and is then passed the record `org` with no fields. -/
def teamPatterns (team : Team) : List Pattern :=
  team.inherited.flatMap fun grant =>
    memberRoleGrant [("@repo", grant.repo), ("@org.account", team.org.name)] grant.role ++
      roleGrant [("@upstream", grant.repo), ("@visibility", "private")] grant.role

/-- The moves past a ruleset that a team on its bypass list gives. -/
def teamBypassPatterns (team : Team) : List Pattern :=
  team.bypass.flatMap fun ruleset => rulesetBypass [("@protection.ruleset", ruleset)]

/-- What a team maintainer may do to their team. Adding someone asks that
they be a member of the team's organisation: the message names the team,
and the derived value `%org_member` says whether the person to be added is
a member of that team's organisation. Where it is left out, the grant
gives nothing. -/
def maintainerPatterns (team : Team) : List Pattern :=
  onScope [("kind", "team"), ("@team", team.name)] ["editTeam", "removeMember"] ++
    ([ [("kind", "team"), ("team", team.name), ("cmd", "addMember"),
        ("%org_member", true)] ] : List Pattern)

/-- What an allowance to push gives: a push or a merge to a branch whose
rule restricts who may push, under the rule's other conditions. -/
def pushAllowancePatterns (allowance : Allowance) : List Pattern :=
  let scope : Pattern := [("@repo", allowance.repo), ("@protection.rule", allowance.rule)]
  whenApplies [ scope ++ ([("cmd", "push"), ("@protection.reviews", false),
      ("@protection.locked", false)] : Pattern),
    scope ++ ([("cmd", "merge"), ("@protection.reviews", false),
      ("@protection.locked", false)] : Pattern),
    scope ++ ([("cmd", "merge"), ("@protection.reviews", true),
      ("@protection.locked", false)] : Pattern) ++ reviewsMet ]

/-- What an allowance to force push gives. -/
def forcePushAllowancePatterns (allowance : Allowance) : List Pattern :=
  whenApplies [ [("@repo", allowance.repo), ("@protection.rule", allowance.rule),
      ("cmd", "forcePush"),
      ("@protection.force_pushes", "named"), ("@protection.locked", false)] ]

/-- What a collaborator on a personal repository may do: write. -/
def personalCollaboratorPatterns (repo : Value) : List Pattern :=
  baseGrant [("@repo", repo)] .write

/-- Transfers out that a person's records allow: of their own account's
repositories, of any repository of an organisation they own, and of a
repository they are an admin of, through the base permission, directly or
through a team. -/
def transferOut (person : Person) : List Pattern :=
  ([("cmd", "transfer"), ("@account", person.name)] : Pattern) ::
    (person.memberships.flatMap fun membership =>
      match membership.role with
      | .owner => [ ("cmd", "transfer") :: orgRepos membership.org.name ]
      | .member =>
        levelTransfer (orgRepos membership.org.name) (basePermission membership.org)
      | _ => []) ++
    person.grants.flatMap (fun grant => transferOutFor [("@repo", grant.repo)] grant.role) ++
    person.teams.flatMap fun team =>
      team.inherited.flatMap fun grant => transferOutFor [("@repo", grant.repo)] grant.role

/-- Transfers in that a person's records allow: into their own account,
into an organisation they own, or into one whose members may create a
repository of the transferred repository's visibility. The message names
the account a transfer is to (`target_account`), and the application
passes that account's settings as the record `target`. -/
def transferIn (person : Person) : List Pattern :=
  ([("cmd", "transfer"), ("target_account", person.name)] : Pattern) ::
  person.memberships.flatMap fun membership =>
    let target : Pattern := [("cmd", "transfer"), ("target_account", membership.org.name)]
    match membership.role with
    | .owner => [target]
    | .member =>
      [ target ++ ([("@visibility", "private"), ("@target.create_private", true)] :
          Pattern),
        target ++ ([("@visibility", "public"), ("@target.create_public", true)] :
          Pattern),
        target ++ ([("@visibility", "internal"), ("@target.create_internal", true)] :
          Pattern) ]
    | _ => []

/-- What anyone signed in may do to a public repository. A member of an
organisation that enforces single sign-on needs a session for all but
reading and forking (`membershipPublicSso`). -/
def publicPatterns : List Pattern :=
  onScope [("@visibility", "public")] ["read", "fork", "openIssue", "comment"]

/-- A member without an active single sign-on session reaches nothing of an
organisation that enforces it. Outside collaborators are not asked. Where
`%sso_active` is left out, the exclusion still applies. -/
def ssoExclusions : Permission :=
  [ [("@org.sso", true), ("%sso_active", false)] ]

/-- Where an organisation requires two-factor authentication, a person
without it reaches nothing of the organisation through a role in it. -/
def twoFactorExclusions : Permission :=
  [ [("@org.two_factor_rule", true), ("@actor.two_factor", false)] ]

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
  [("@account", person.name)] ::
    person.memberships.flatMap membershipWrites ++
    person.grants.flatMap (fun grant => roleWrites [("@repo", grant.repo)] grant.role) ++
    person.personalCollaborations.map (fun repo => [("@repo", repo)]) ++
    person.teams.flatMap fun team =>
      team.inherited.flatMap fun grant => roleWrites [("@repo", grant.repo)] grant.role

/-- Every scope a person reaches with write access or more as an outside
collaborator. -/
def collaboratorWriteReach (person : Person) : List Pattern :=
  person.collaborations.flatMap fun grant => roleWrites [("@repo", grant.repo)] grant.role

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
  accountOwnerGrant [("@account", person.name)] ++ person.personalCollaborations.flatMap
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
      bypass.flatMap fun ruleset => rulesetBypass [("@protection.ruleset", ruleset)]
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
      scope ++ [("@repo", repo)] ++ pairs ++ ([("%token_live", true)] : Pattern)

/-- The patterns of a list of permissions on a list of repositories, for a
credential that is live. -/
def credentialPatterns (scope : Pattern) (repos : List Value)
    (permissions : List TokenPermission) (bypass : List Value) : List Pattern :=
  repos.flatMap fun repo => permissions.flatMap fun permission =>
    (permissionPatterns bypass permission).map fun pairs =>
      scope ++ [("@repo", repo)] ++ pairs ++ ([("%token_live", true)] : Pattern)

/-- What every token may read: every public repository, while it is live. -/
def publicTokenPatterns : List Pattern :=
  [ [("@visibility", "public"), ("cmd", "read"), ("%token_live", true)] ]

/-- The same for a personal access token, whose lifetime must also be
within the maximum of the organisation that owns the repository. -/
def patPublicPatterns : List Pattern :=
  [ [("@visibility", "public"), ("cmd", "read"), ("%token_live", true),
      ("%lifetime_ok", true)] ]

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
  /-- The organisation's approval: `approved`, `pending` or `denied`. -/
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
within the maximum. Each scope names the kind of entity it reaches, and
`delete_repo` names its command too. `admin:org` is for managing the
organisation and its teams, so it reaches every command on them: `kind` is
the kind of entity the store loads or writes, so those are never checked
against a repository. -/
def scopePolicy : ClassicScope → Policy
  | .repo =>
    (Policy.grant [ [("kind", "repository"), ("%token_live", true), ("%lifetime_ok", true)] ]
      ).excluding [ [("cmd", "delete")] ]
  | .publicRepo =>
    (Policy.grant [ [("kind", "repository"), ("@visibility", "public"), ("%token_live", true),
      ("%lifetime_ok", true)] ]).excluding [ [("cmd", "delete")] ]
  | .deleteRepo =>
    Policy.grant [ [("kind", "repository"), ("cmd", "delete"), ("%token_live", true),
      ("%lifetime_ok", true)] ]
  | .adminOrg =>
    Policy.grant [ [("kind", "organisation"), ("%token_live", true), ("%lifetime_ok", true)],
      [("kind", "team"), ("%token_live", true), ("%lifetime_ok", true)] ]

/-- A personal access token (classic). -/
structure ClassicToken where
  /-- The person who made it. -/
  owner : Person
  /-- Its scopes. -/
  scopes : List ClassicScope
  /-- The organisations that use single sign-on that it is authorised for. -/
  ssoAuthorised : List Value

/-- Where a classic token may reach: anything but an organisation that
enforces single sign-on, reading or forking a public repository, or an
organisation it is authorised for. The authorisation stands until it is
revoked, so no session is asked for. -/
def classicReach (token : ClassicToken) : Policy :=
  ((Policy.grant [[]]).excluding [ [("@org.sso", true)] ]).union
    (Policy.grant (([ [("@visibility", "public"), ("cmd", "read")],
      [("@visibility", "public"), ("cmd", "fork")] ] : List Pattern) ++
      token.ssoAuthorised.map fun org => [("@org.account", org)]))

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

/-- The `GITHUB_TOKEN` of a workflow job: its repository, the permissions
the workflow's `permissions` key lists, and whether a pull request from a
fork started the run. That is stored on the run the token is made for. -/
structure WorkflowToken where
  /-- The repository that holds the workflow. -/
  repo : Value
  /-- The permissions listed. Those not listed are none. -/
  permissions : List TokenPermission
  /-- Whether a pull request from a fork started the run. -/
  fromFork : Bool

/-- The actions a workflow token from a fork's pull request may not take,
unless a private repository sends write tokens to such workflows. -/
def writeActions : List Value :=
  ["push", "merge", "forcePush", "deleteBranch", "openIssue", "closeIssue", "label",
    "manageAccess", "setVisibility"]

/-- An organisation's policy for personal access tokens: a kind of token it
blocks reaches none of its private or internal resources. Approval and
lifetime are asked for by the token's grants. -/
def fineTokenExclusions : Permission :=
  [ [("@org.fine_tokens", false), ("@visibility", "private")],
    [("@org.fine_tokens", false), ("@visibility", "internal")] ]

/-- The same for classic tokens, which a block also keeps from the
organisation itself and its teams: neither is a public resource. -/
def classicTokenExclusions : Permission :=
  [ [("@org.classic_tokens", false), ("@visibility", "private")],
    [("@org.classic_tokens", false), ("@visibility", "internal")],
    [("@org.classic_tokens", false), ("kind", "organisation")],
    [("@org.classic_tokens", false), ("kind", "team")] ]

/-- The grants of a fine-grained token on its repositories: where the
organisation needs no approval, or the token is approved, and its lifetime
is within the maximum. The approval is stored on the token's record, and
is passed as a field of the actor's record. It is not a system value: the
system does not establish it about the request. -/
def fineGrants (token : FineToken) : List Pattern :=
  credentialPatterns [("@account", token.resourceOwner), ("@org.fine_approval", false),
      ("%lifetime_ok", true)] token.repos token.permissions [] ++
    credentialPatterns [("@account", token.resourceOwner),
      ("@actor.token_approval", "approved"), ("%lifetime_ok", true)] token.repos
      token.permissions [] ++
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
    [ Policy.grant (credentialPatterns [("@account", installation.account)] installation.repos
        installation.permissions installation.bypass ++ publicTokenPatterns),
      Policy.both
        (Policy.grant (credentialWrites [("@account", installation.account)]
          installation.repos installation.permissions))
        (Policy.grant (installation.pushAllowances.flatMap pushAllowancePatterns)) ]

/-- The policy of a workflow token. A run that a pull request from a fork
started takes none of the write actions, unless its repository is private
and sends write tokens to such workflows. -/
def workflowPolicy (token : WorkflowToken) : Policy :=
  if token.fromFork then
    Policy.merge
      [ (Policy.grant (credentialPatterns [] [token.repo] token.permissions [])).excluding
          (writeActions.map fun action => [("cmd", action)]),
        Policy.grant (credentialPatterns [("@visibility", "private"),
          ("@fork_write_tokens", true)] [token.repo] token.permissions []) ]
  else Policy.grant (credentialPatterns [] [token.repo] token.permissions [])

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
  | .deployKey (.readOnly repo) => Policy.grant [ [("@repo", repo), ("cmd", "read")] ]
  | .deployKey (.readWrite repo) =>
    Policy.grant ([("@repo", repo), ("cmd", "read")] :: branchMoves [("@repo", repo)] .admin)
  | .workflow token => workflowPolicy token

/-- The actions an archived repository refuses to everyone. -/
def archivedActions : List Value :=
  ["push", "forcePush", "deleteBranch", "merge", "approve", "openIssue", "comment", "review",
    "label", "closeIssue", "editIssue", "moveDiscussion", "createRelease", "manageTopics",
    "manageAccess", "inviteCollaborator", "manageProtection", "hideComment"]

/-- The actions an interaction limit refuses to those it covers. -/
def limitedActions : List Value := ["openIssue", "comment", "openPullRequest"]

/-- What no actor may do: reach an organisation with an IP allow list from
an address outside it, fork a private or internal repository where the
organisation forbids it, change an archived repository, or take an action
an interaction limit covers. Where `%ip_allowed` or `%interaction_limited`
is left out, the exclusion that tests it still applies, and so does one
that tests a field of the record `org` where that record is not passed. -/
def everyoneExclusions : Permission :=
  ([ [("@org.ip_list", true), ("%ip_allowed", false)],
    [("cmd", "fork"), ("@visibility", "private"), ("@org.private_forking", false)],
    [("cmd", "fork"), ("@visibility", "internal"), ("@org.private_forking", false)] ] :
      List Pattern) ++
    archivedActions.map (fun action => ([("@archived", true), ("cmd", action)] : Pattern)) ++
    limitedActions.map fun action =>
      ([("%interaction_limited", true), ("cmd", action)] : Pattern)

/-- The actions a block refuses in the organisation's repositories. -/
def blockedActions : List Value :=
  ["fork", "openIssue", "comment", "openPullRequest", "merge"]

/-- What a block takes away: the blocked actions, in every repository of
the organisation, public ones included. A timed block holds while the
derived value `%block_live` says it has not run out, and holds where that
value is left out. -/
def blockExclusions (block : Block) : Permission :=
  match block.term with
  | .indefinite => blockedActions.map fun action => [("@account", block.org), ("cmd", action)]
  | .timed =>
    blockedActions.map fun action =>
      [("@account", block.org), ("cmd", action), ("%block_live", true)]

/-- What a person may not do to a pull request they wrote: give an approval
that counts (`approve`), or submit a review that approves it (`review` with
the decision `approve`). And what the blocks on them refuse. -/
def personExclusions (person : Person) : Permission :=
  ([("cmd", "approve"), ("@pull_request.author", person.name)] : Pattern) ::
    ([("cmd", "review"), ("decision", "approve"), ("@pull_request.author", person.name)] :
      Pattern) ::
    person.blocks.flatMap blockExclusions

/-- An actor's own exclusions: those of the person it is or acts for, and
for a deploy key, every repository of an organisation that disables deploy
keys. -/
def ownExclusions : Actor → Permission
  | .person person => personExclusions person
  | .fineToken token => personExclusions token.owner
  | .classicToken token => personExclusions token.owner
  | .appUser _ user => personExclusions user
  | .deployKey _ => [ [("@org.deploy_keys", false)] ]
  | _ => []

/-- **The policy of an actor**: what its records allow, apart from what the
exclusions around it refuse. -/
def policyOf (actor : Actor) : Policy :=
  (innerOf actor).excluding (everyoneExclusions ++ ownExclusions actor)

/-- The actor's record for a person who asks: their name, and whether they
use two-factor authentication. Both are stored on the person's account.
Whether they use two-factor authentication is not how this request was
signed in, which would be a system value. -/
def personQuery (person : Person) : Query :=
  queryOf [("@actor.user", person.name), ("@actor.two_factor", .boolean person.twoFactor)]

/-- The actor's record for an actor that asks: the person, and a
fine-grained token's approval. An app, a key and a workflow token pass no
field. The system values would sit in this query beside the `@actor.`
keys, but no policy of the analysis tests one, so it holds the `@actor.`
keys and nothing else. -/
def actorQuery : Actor → Query
  | .person person => personQuery person
  | .fineToken token =>
    queryOf [("@actor.user", token.owner.name),
      ("@actor.two_factor", .boolean token.owner.twoFactor),
      ("@actor.token_approval", token.approval)]
  | .classicToken token => personQuery token.owner
  | .appUser _ user => personQuery user
  | _ => queryOf []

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
allowed, whatever the message, the actor's record and the entity's facts. -/
theorem not_allows_of_everyone {actor : Actor} {message facts entity : Query}
    (h : everyoneExclusions.Permits (gather message facts entity)) :
    ¬ (policyOf actor).AllowsEntity message facts entity :=
  Policy.not_allowsEntity_of_excluded (h.mono fun _ hmem => List.mem_append.mpr (.inl hmem))

/-- **No actor passes an IP allow list from outside it**, whatever its role
or its token, organisation owners included. That holds when the derived
value `%ip_allowed` is `false`, and when the application leaves it out:
a missing derived value counts as met in an exclusion. -/
theorem ip_list_refuses_everyone (actor : Actor) (message facts entity : Query)
    (hlist : gather message facts entity "@org.ip_list" = some (.boolean true))
    (hout : gather message facts entity "%ip_allowed" = some (.boolean false) ∨
      gather message facts entity "%ip_allowed" = none) :
    ¬ (policyOf actor).AllowsEntity message facts entity := by
  apply Policy.not_allowsEntity_of_excluded_asked
  refine ⟨answerable (gather message facts entity)
      [("@org.ip_list", .boolean true), ("%ip_allowed", .boolean false)],
    List.mem_map.mpr ⟨_, List.mem_append.mpr (.inl (by decide)), rfl⟩, ?_⟩
  intro pair hmem
  obtain ⟨hpattern, hkeep⟩ := mem_answerable_iff.mp hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpattern
  rcases hpattern with rfl | rfl
  · exact ⟨_, hlist, .inr rfl⟩
  · rcases hout with hfalse | hnone
    · exact ⟨_, hfalse, .inr rfl⟩
    · exact absurd ((leftOut_of_derived (by decide) hnone).symm.trans hkeep) (by decide)

/-- **No actor pushes to an archived repository**, organisation owners and
tokens included. -/
theorem archived_refuses_push (actor : Actor) (message facts entity : Query)
    (harchived : gather message facts entity "@archived" = some (.boolean true))
    (hpush : gather message facts entity "cmd" = some "push") :
    ¬ (policyOf actor).AllowsEntity message facts entity :=
  not_allows_of_everyone ⟨[("@archived", .boolean true), ("cmd", "push")], by decide,
    matches_two harchived hpush⟩

/-- **No person approves their own pull request**, whatever roles they hold.
Each token that acts for them carries the same exclusion (`ownExclusions`). -/
theorem author_never_approves (person : Person) (message facts entity : Query)
    (happrove : gather message facts entity "cmd" = some "approve")
    (hauthor : gather message facts entity "@pull_request.author" = some person.name) :
    ¬ (policyOf (.person person)).AllowsEntity message facts entity :=
  Policy.not_allowsEntity_of_excluded
    ⟨_, List.mem_append.mpr (.inr List.mem_cons_self), matches_two happrove hauthor⟩

/-- **No person submits a review that approves their own pull request**,
whether or not their approval would count. -/
theorem author_never_reviews_approving (person : Person) (message facts entity : Query)
    (hreview : gather message facts entity "cmd" = some "review")
    (hdecision : gather message facts entity "decision" = some "approve")
    (hauthor : gather message facts entity "@pull_request.author" = some person.name) :
    ¬ (policyOf (.person person)).AllowsEntity message facts entity :=
  Policy.not_allowsEntity_of_excluded
    ⟨_, List.mem_append.mpr (.inr (List.mem_cons_of_mem _ List.mem_cons_self)),
      matches_three hreview hdecision hauthor⟩

/-- **A derived value left out leaves a refused request refused**, for
every actor. Take the facts of an entity with no value for a derived key.
If the actor's policy refuses the entity once that key is given a value,
whatever the value, it refuses the entity with the key left out. So the
application cannot let a request through by leaving out `%org_member`,
`%ip_allowed` or any other derived value (`Policy.AllowsEntity.supply_derived`). -/
theorem refused_with_derived_left_out (actor : Actor) (message facts : Query)
    (pairs : List (Key × Value)) (key : Key) (value : Value)
    (hderived : sourceOf key = .derived) (hnone : pairs.lookup key = none)
    (hrefused : ¬ (policyOf actor).AllowsEntity message facts
      (queryOf ((key, value) :: pairs))) :
    ¬ (policyOf actor).AllowsEntity message facts (queryOf pairs) := by
  intro hallowed
  apply hrefused
  refine hallowed.supply_derived ?_ ?_
  · intro name found hfound
    have hne : name ≠ key := by
      rintro rfl
      simp only [queryOf, hnone] at hfound
      cases hfound
    have hbeq : (name == key) = false := by simpa using hne
    simp only [queryOf, List.lookup_cons, hbeq] at hfound ⊢
    exact hfound
  · intro name hpart hwhole
    by_cases hname : name = key
    · rw [hname]
      exact hderived
    · exfalso
      have hbeq : (name == key) = false := by simpa using hname
      apply hwhole
      simp only [queryOf, List.lookup_cons, hbeq]
      exact hpart

/-! ## The world -/

/-- The enterprise `globex`. It enforces the base permission read on every
organisation it owns. -/
def globex : Enterprise := ⟨"globex", some .read⟩

/-- The enterprise `umbrella`. It enforces no permission as the base. -/
def umbrella : Enterprise := ⟨"umbrella", some .noAccess⟩

/-- The organisation `acme`, owned by `globex`. Its own base permission is
read. -/
def acme : Organisation := ⟨"acme", some globex, .read⟩

/-- The organisation `zeta`, owned by `globex`. Its own base permission is
write, which `globex` overrides. -/
def zeta : Organisation := ⟨"zeta", some globex, .write⟩

/-- The organisation `omega`, which no enterprise owns. Its base permission
is write. -/
def omega : Organisation := ⟨"omega", none, .write⟩

/-- The organisation `ion`, owned by `umbrella`. Its own base permission is
read, which `umbrella` overrides. -/
def ion : Organisation := ⟨"ion", some umbrella, .read⟩

/-- The organisation `delta`, which no enterprise owns. Its base permission
is admin. -/
def delta : Organisation := ⟨"delta", none, .admin⟩

/-- The record `org` of `acme`, as stored: members may create private
repositories and only owners public ones; only owners may delete or
transfer a repository; admins may change visibility and invite outside
collaborators; members may create internal repositories and teams;
forking private and internal repositories is blocked; two-factor
authentication is required, single sign-on is enforced, and there is an IP
allow list; fine-grained tokens need approval; deploy keys are enabled. -/
def acmeOrg : List (Key × Value) :=
  [ ("@org.account", "acme"), ("@org.enterprise", "globex"),
    ("@org.private_forking", false), ("@org.admins_delete", false),
    ("@org.admins_visibility", true), ("@org.admins_invite", true),
    ("@org.create_private", true), ("@org.create_public", false),
    ("@org.create_internal", true), ("@org.members_create_teams", true),
    ("@org.two_factor_rule", true), ("@org.sso", true), ("@org.ip_list", true),
    ("@org.classic_tokens", true), ("@org.fine_tokens", true),
    ("@org.fine_approval", true), ("@org.deploy_keys", true) ]

/-- The record `org` of `zeta`: classic tokens and deploy keys are
disabled, forking private and internal repositories is allowed, members
may not create internal repositories or teams, and no two-factor, single
sign-on or IP rule. -/
def zetaOrg : List (Key × Value) :=
  [ ("@org.account", "zeta"), ("@org.enterprise", "globex"),
    ("@org.private_forking", true), ("@org.admins_delete", true),
    ("@org.admins_visibility", false), ("@org.admins_invite", false),
    ("@org.create_private", true), ("@org.create_public", true),
    ("@org.create_internal", false), ("@org.members_create_teams", false),
    ("@org.two_factor_rule", false), ("@org.sso", false), ("@org.ip_list", false),
    ("@org.classic_tokens", false), ("@org.fine_tokens", true),
    ("@org.fine_approval", false), ("@org.deploy_keys", false) ]

/-- The settings that `omega`, `ion` and `delta` share, apart from the
account and the enterprise. -/
def openSettings : List (Key × Value) :=
  [ ("@org.private_forking", true), ("@org.admins_delete", true),
    ("@org.admins_visibility", true), ("@org.admins_invite", true),
    ("@org.create_private", true), ("@org.create_public", true),
    ("@org.create_internal", true), ("@org.members_create_teams", true),
    ("@org.two_factor_rule", false), ("@org.sso", false), ("@org.ip_list", false),
    ("@org.classic_tokens", true), ("@org.fine_tokens", true),
    ("@org.fine_approval", false), ("@org.deploy_keys", true) ]

/-- The record `org` of `omega`. -/
def omegaOrg : List (Key × Value) := ("@org.account", "omega") :: openSettings

/-- The record `org` of `ion`. -/
def ionOrg : List (Key × Value) :=
  ("@org.account", "ion") :: ("@org.enterprise", "umbrella") :: openSettings

/-- The record `org` of `delta`, which lets admins delete and transfer. -/
def deltaOrg : List (Key × Value) := ("@org.account", "delta") :: openSettings

/-- `acme/api`, private. Workflows from forks get no write token. -/
def api : List (Key × Value) :=
  ([ ("@repo", "acme/api"), ("@account", "acme"), ("@visibility", "private"),
    ("@archived", false), ("@fork_write_tokens", false) ] :
    List (Key × Value)) ++ acmeOrg

/-- `acme/hr`, private. Workflows from forks get a write token. -/
def hr : List (Key × Value) :=
  ([ ("@repo", "acme/hr"), ("@account", "acme"), ("@visibility", "private"),
    ("@archived", false), ("@fork_write_tokens", true) ] :
    List (Key × Value)) ++ acmeOrg

/-- `acme/site`, public. The setting for write tokens to workflows from forks
does not exist for a public repository. -/
def site : List (Key × Value) :=
  ([("@repo", "acme/site"), ("@account", "acme"), ("@visibility", "public"),
    ("@archived", false)] :
    List (Key × Value)) ++ acmeOrg

/-- `acme/tools`, internal. -/
def tools : List (Key × Value) :=
  ([("@repo", "acme/tools"), ("@account", "acme"), ("@visibility", "internal"),
    ("@archived", false)] :
    List (Key × Value)) ++ acmeOrg

/-- `acme/legacy`, private and archived. -/
def legacy : List (Key × Value) :=
  ([("@repo", "acme/legacy"), ("@account", "acme"), ("@visibility", "private"),
    ("@archived", true)] :
    List (Key × Value)) ++ acmeOrg

/-- `zeta/core`, internal. -/
def core : List (Key × Value) :=
  ([("@repo", "zeta/core"), ("@account", "zeta"), ("@visibility", "internal"),
    ("@archived", false)] :
    List (Key × Value)) ++ zetaOrg

/-- `zeta/vault`, private. -/
def vault : List (Key × Value) :=
  ([("@repo", "zeta/vault"), ("@account", "zeta"), ("@visibility", "private"),
    ("@archived", false)] :
    List (Key × Value)) ++ zetaOrg

/-- `zeta/api`, private: a repository of `zeta` with the same short name as
`acme/api`. -/
def zetaApi : List (Key × Value) :=
  ([("@repo", "zeta/api"), ("@account", "zeta"), ("@visibility", "private"),
    ("@archived", false)] :
    List (Key × Value)) ++ zetaOrg

/-- `omega/lab`, private. -/
def lab : List (Key × Value) :=
  ([("@repo", "omega/lab"), ("@account", "omega"), ("@visibility", "private"),
    ("@archived", false)] :
    List (Key × Value)) ++ omegaOrg

/-- `ion/box`, private. -/
def box : List (Key × Value) :=
  ([("@repo", "ion/box"), ("@account", "ion"), ("@visibility", "private"),
    ("@archived", false)] :
    List (Key × Value)) ++ ionOrg

/-- `delta/x`, private. -/
def deltaRepo : List (Key × Value) :=
  ([("@repo", "delta/x"), ("@account", "delta"), ("@visibility", "private"),
    ("@archived", false)] :
    List (Key × Value)) ++ deltaOrg

/-- `paul/notes`, a private repository of a personal account. A personal
account is no organisation, so the record `org` is passed with no fields
(`passed`). -/
def notes : List (Key × Value) :=
  [ ("@repo", "paul/notes"), ("@account", "paul"), ("@visibility", "private"),
    ("@archived", false) ]

/-- `tara/apiFork`, tara's private fork of `acme/api`, in her personal
account. It too is passed the record `org` with no fields. -/
def apiFork : List (Key × Value) :=
  [ ("@repo", "tara/apiFork"), ("@account", "tara"), ("@visibility", "private"),
    ("@archived", false), ("@upstream", "acme/api") ]

/-! Each branch protection rule and each ruleset of a repository is passed
as the record `protection`, in a question of its own, with the derived
value `%applies`. Each named question below is asked about a branch the
record applies to, unless its doc says otherwise. A branch protection
rule is named by its stored id (`@protection.rule`), a number. The branch
name pattern it was made with is in its doc. -/

/-- The question about a record that applies to the branch the message
names: the record, with the derived value `%applies` set to `true`. The
application works it out: the record's branch name pattern fits the
branch, and, for a branch protection rule, no other rule that fits comes
before it (rules 41 and 42). -/
def fits (record : List (Key × Value)) : List (Key × Value) := ("%applies", true) :: record

/-- The question about a record that does not apply to the branch the
message names: the record, with `%applies` set to `false`. -/
def misses (record : List (Key × Value)) : List (Key × Value) := ("%applies", false) :: record

/-- A branch of a repository that has no branch protection rule and no
ruleset: one question, with this record. -/
def unprotected : List (Key × Value) := [("@protection.protected", "no")]

/-- The fields of a branch protection rule: its id, whether it restricts
who may push, whether it requires reviews, who may force push, whether
deletions are allowed, whether the branch is locked, and whether admins
may bypass it. -/
def protectionRule (id : Value) (restrictPush reviews : Bool) (forcePushes : Value)
    (deletions locked adminBypass : Bool) : List (Key × Value) :=
  [ ("@protection.protected", "rule"), ("@protection.rule", id),
    ("@protection.restrict_push", .boolean restrictPush),
    ("@protection.reviews", .boolean reviews), ("@protection.force_pushes", forcePushes),
    ("@protection.deletions", .boolean deletions),
    ("@protection.locked", .boolean locked), ("@protection.admin_bypass", .boolean adminBypass) ]

/-- Rule 11, on `main`: reviews required, no force pushes or deletions,
admins may bypass. -/
def mainRule : List (Key × Value) :=
  fits (protectionRule 11 false true "blocked" false false true)

/-- The record of rule 12, on `dev`: force pushes and deletions allowed for everyone with
write access. -/
def devRecord : List (Key × Value) :=
  protectionRule 12 false false "everyone" true false true

/-- Rule 12 asked about a branch it applies to. -/
def devRule : List (Key × Value) := fits devRecord

/-- Rule 13, on `frozen`: as `dev`, but locked. -/
def frozenRule : List (Key × Value) :=
  fits (protectionRule 13 false false "everyone" true true true)

/-- Rule 14, on `hotfix`: force pushes allowed for named people. -/
def hotfixRule : List (Key × Value) :=
  fits (protectionRule 14 false false "named" false false true)

/-- Rule 15, on `stable`: only named people may push. -/
def stableRule : List (Key × Value) :=
  fits (protectionRule 15 true false "blocked" false false true)

/-- Rule 16, on `pinned`: as `stable`, and admins may not bypass it. -/
def pinnedRule : List (Key × Value) :=
  fits (protectionRule 16 true false "blocked" false false false)

/-- Rule 17, on `strict`: reviews required, and admins may not bypass. -/
def strictRule : List (Key × Value) :=
  fits (protectionRule 17 false true "blocked" false false false)

/-- The record of rule 18, with the name pattern `release/*`: only named
people may push, and nobody is named. -/
def releaseRecord : List (Key × Value) :=
  protectionRule 18 true false "blocked" false false true

/-- Rule 18 asked about a branch it applies to. -/
def releaseRule : List (Key × Value) := fits releaseRecord

/-- The record of rule 19, with the name pattern `*`: it restricts pushes
and force pushes to the people it names, and admins may not bypass it. -/
def starRecord : List (Key × Value) :=
  protectionRule 19 true false "named" false false false

/-- Rule 19 asked about a branch it applies to. -/
def starRule : List (Key × Value) := fits starRecord

/-- Rule 20: only named people may push, everyone with write access may
force push, and admins may not bypass it. -/
def forceRestricted : List (Key × Value) :=
  fits (protectionRule 20 true false "everyone" false false false)

/-- Rule 21: reviews required, everyone with write access may force push,
and admins may not bypass it. -/
def forceReviewed : List (Key × Value) :=
  fits (protectionRule 21 false true "everyone" false false false)

/-- The fields of a ruleset: its name with its repository, whether it
restricts updates, blocks force pushes, restricts deletions and requires a
pull request, and whether its bypass list has the write, maintain and
admin roles. -/
def ruleset (name : Value) (restrictUpdates blockForcePush restrictDeletions
    requirePullRequest bypassWrite bypassMaintain bypassAdmin : Bool) : List (Key × Value) :=
  [ ("@protection.protected", "ruleset"), ("@protection.ruleset", name),
    ("@protection.restrict_updates", .boolean restrictUpdates),
    ("@protection.block_force_push", .boolean blockForcePush),
    ("@protection.restrict_deletions", .boolean restrictDeletions),
    ("@protection.require_pull_request", .boolean requirePullRequest),
    ("@protection.bypass_write", .boolean bypassWrite),
    ("@protection.bypass_maintain", .boolean bypassMaintain),
    ("@protection.bypass_admin", .boolean bypassAdmin) ]

/-- The record of the ruleset `acme/api/rs1` on `deploy`: it restricts updates, blocks force
pushes and restricts deletions, and its bypass list has the admin role and
the team `acme/release`. -/
def rulesetOneRecord : List (Key × Value) :=
  ruleset "acme/api/rs1" true true true false false false true

/-- `acme/api/rs1` asked about a branch it applies to. -/
def rulesetOne : List (Key × Value) := fits rulesetOneRecord

/-- The ruleset `acme/api/rs2`, which also targets `deploy`: it restricts the
same, and its bypass list is empty. -/
def rulesetTwo : List (Key × Value) :=
  fits (ruleset "acme/api/rs2" true true true false false false false)

/-- `acme/api/rs2` with the admin role added to its bypass list. -/
def rulesetTwoAdmin : List (Key × Value) :=
  fits (ruleset "acme/api/rs2" true true true false false false true)

/-- The ruleset `acme/api/rs3`, which restricts nothing this file models. -/
def rsOpen : List (Key × Value) :=
  fits (ruleset "acme/api/rs3" false false false false false false false)

/-- The ruleset `acme/api/rs4`, which requires a pull request before
merging and restricts nothing else this file models. -/
def rsReview : List (Key × Value) :=
  fits (ruleset "acme/api/rs4" false false false true false false false)

/-- The ruleset `acme/api/rs5`, which restricts updates and does not block
force pushes. Its bypass list is empty. -/
def rsForceOnly : List (Key × Value) :=
  fits (ruleset "acme/api/rs5" true false false false false false false)

/-- A pull request into `main` of `acme/api`, written by mia: the record
`pull_request`, with the rule and the repository. -/
def miaPullRequest : List (Key × Value) :=
  ([("@pull_request.author", "mia")] : List (Key × Value)) ++ mainRule ++ api

/-- A pull request into `main` of `acme/api`, written by oscar. -/
def oscarPullRequest : List (Key × Value) :=
  ([("@pull_request.author", "oscar")] : List (Key × Value)) ++ mainRule ++ api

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
def nobody (name : Value) : Person := ⟨name, true, [], [], [], [], [], [], [], [], []⟩

/-- The owner of `acme`, and a member of `zeta`. -/
def olivia : Person :=
  { nobody "olivia" with memberships := [⟨acme, .owner⟩, ⟨zeta, .member⟩] }

/-- An owner of `acme` without two-factor authentication, and a member of
`zeta`. -/
def nico : Person :=
  { nobody "nico" with twoFactor := false, memberships := [⟨acme, .owner⟩, ⟨zeta, .member⟩] }

/-- A member of `acme` with write on `acme/api`, allowed to push to `stable`
and to force push to `hotfix`. -/
def mia : Person :=
  { nobody "mia" with
    memberships := [⟨acme, .member⟩], grants := [⟨"acme/api", .base .write⟩],
    pushAllowances := [⟨"acme/api", 15⟩],
    forcePushAllowances := [⟨"acme/api", 14⟩] }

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
    collaborations := [⟨"acme/api", .base .write⟩], pushAllowances := [⟨"acme/api", 15⟩] }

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
def nick : Person :=
  { nobody "nick" with twoFactor := false, memberships := [⟨acme, .member⟩] }

/-- A member of `acme` without two-factor authentication, on the team
`acme/identity`. -/
def nate : Person :=
  { nobody "nate" with twoFactor := false, memberships := [⟨acme, .member⟩], teams := [identity] }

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
    pushAllowances := [⟨"acme/api", 19⟩], forcePushAllowances := [⟨"acme/api", 19⟩] }

/-- Wes, named in the force push allowance of rule 19 and not in its push
allowance. -/
def wesForceOnly : Person := { wes with pushAllowances := [] }

/-- A member of `acme` with read only from the base permission, named in the
push allowance of `stable` and the force push allowance of `hotfix`. -/
def moe : Person :=
  { nobody "moe" with
    memberships := [⟨acme, .member⟩], pushAllowances := [⟨"acme/api", 15⟩],
    forcePushAllowances := [⟨"acme/api", 14⟩] }

/-- A member of `acme` and its CI/CD admin. -/
def cid : Person := { nobody "cid" with memberships := [⟨acme, .member⟩, ⟨acme, .ciCdAdmin⟩] }

/-- A member of `delta`, an admin of its repositories through the base
permission, and a member of `omega`. -/
def dan : Person := { nobody "dan" with memberships := [⟨delta, .member⟩, ⟨omega, .member⟩] }

/-- The owner of the personal account `paul`. -/
def paul : Person := nobody "paul"

/-- A collaborator on `paul/notes`. -/
def cara : Person := { nobody "cara" with personalCollaborations := ["paul/notes"] }

/-- An owner of `zeta`. -/
def zoe : Person := { nobody "zoe" with memberships := [⟨zeta, .owner⟩] }

/-- Mia's fine-grained token for `acme`: read the contents of `acme/api`. It
is approved. -/
def miaReadToken : FineToken := ⟨mia, "acme", ["acme/api"], [.contentsRead], "approved"⟩

/-- Mia's fine-grained token for `acme`, to write to `acme/api`, still
pending. -/
def miaPendingToken : FineToken := ⟨mia, "acme", ["acme/api"], [.contentsWrite], "pending"⟩

/-- Mia's read token, whose request the organisation denied. -/
def miaDeniedToken : FineToken := { miaReadToken with approval := "denied" }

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
  ⟨"ship", "acme", ["acme/api"], [.contentsWrite], ["acme/api/rs1"], [⟨"acme/api", 15⟩]⟩

/-- The app `stray` installed on `acme`, for `acme/api` with issues write
only, named in the push allowance of `stable` on `acme/hr`. -/
def strayApp : Installation :=
  ⟨"stray", "acme", ["acme/api"], [.issuesWrite], [], [⟨"acme/hr", 15⟩]⟩

/-- A workflow in `acme/api` whose `permissions` key lists contents write,
in a run that a push started. -/
def apiWorkflow : WorkflowToken := ⟨"acme/api", [.contentsWrite], false⟩

/-- The same workflow in a run that a pull request from a fork started. -/
def apiForkWorkflow : WorkflowToken := ⟨"acme/api", [.contentsWrite], true⟩

/-- A workflow in `acme/hr` whose `permissions` key lists contents write, in
a run that a pull request from a fork started. -/
def hrForkWorkflow : WorkflowToken := ⟨"acme/hr", [.contentsWrite], true⟩

/-- A workflow in `acme/site` whose `permissions` key lists contents write,
in a run that a pull request from a fork started. -/
def siteForkWorkflow : WorkflowToken := ⟨"acme/site", [.contentsWrite], true⟩

/-! ## Messages and facts -/

/-- The derived values of a request that passes every check, unless an
example gives them: the address is allowed, the single sign-on session is
live, no interaction limit covers the actor, the token is live and its
lifetime within the maximum, and no admin's request for changes is
outstanding. An example puts its own derived values first, and a query
takes the first value of a key. -/
def passing : List (Key × Value) :=
  [ ("%ip_allowed", true), ("%sso_active", true), ("%interaction_limited", false),
    ("%token_live", true), ("%lifetime_ok", true), ("%admin_changes", true) ]

/-- The records that an exclusion of some policy tests: the organisation
and the pull request. Every check is passed both, with no fields where the
entity has none: a repository in a personal account has no organisation,
and most checks are about no pull request. The core writes for each that
it was passed (`markRecord`). A record that is not passed counts as left
out, and an exclusion that tests it then applies wherever the rest of its
pattern matches. -/
def passed : List (Key × Value) := [("@org.", true), ("@pull_request.", true)]

/-- The names of the records every check is passed. -/
def passedRecords : List String := ["org", "pull_request"]

-- `passed` holds the key the core writes for each of them.
example : passed = passedRecords.map fun record => (markRecord record, .boolean true) := by
  decide +kernel

/-- The facts of an entity for one check: its own fields, the records
passed with it, its derived values, those of `passing` it does not give,
and the keys that say which records were passed. -/
def facts (entity : List (Key × Value)) : Query :=
  queryOf (entity ++ passing ++ passed)

/-- A message: the action, the kind of entity, and what else the sender
names. -/
def act (cmd kind : Value) (extra : List (Key × Value)) : Query :=
  queryOf (extra ++ [("cmd", cmd), ("kind", kind)])

/-- An action on a repository. -/
def onRepo (cmd : Value) : Query := act cmd "repository" []

/-- Submitting a review of a pull request, with what the review decides:
`comment`, `approve` or `requestChanges`. -/
def onReview (decision : Value) : Query := act "review" "repository" [("decision", decision)]

/-- An action on a branch of a repository, the branch named. -/
def onBranch (cmd branch : Value) : Query := act cmd "repository" [("branch", branch)]

/-- An action on an organisation. The organisation is passed as the record
`org`. -/
def onOrg (cmd : Value) : Query := act cmd "organisation" []

/-- An action on a team. -/
def onTeam (cmd : Value) : Query := act cmd "team" []

/-- A team as an entity: its full name, and its organisation as the record
`org`. -/
def teamOf (name : Value) (org : List (Key × Value)) : List (Key × Value) :=
  [("@team", name)] ++ org

/-- Adding a person to a team: the message names the team. The person is
the entity, passed with the team's organisation as the record `org`. -/
def addTo (team : Value) : Query := act "addMember" "team" [("team", team)]

/-- Blocking or unblocking a person: the message names the organisation
the action is for. The person is the entity, passed with that
organisation as the record `org`. -/
def userAction (cmd org : Value) : Query := act cmd "user" [("org", org)]

/-- Whether a person is a member of an organisation. The application works
this out from the organisation's members; here it is read from the
person's memberships. -/
def memberOf (person : Person) (org : Value) : Bool :=
  person.memberships.any fun membership => membership.org.name == org

/-- A person as the entity of an action for an organisation: their name,
and the derived value `%org_member`, whether they are a member of that
organisation. -/
def personEntity (person : Person) (org : Value) : List (Key × Value) :=
  [("@person", person.name), ("%org_member", .boolean (memberOf person org))]

/-- The derived values of a merge with required reviews: the approvals,
the approval of the last push, and the code owners, each met or not. -/
def reviews (approvals lastPush codeOwners : Bool) : List (Key × Value) :=
  [ ("%approvals", .boolean approvals), ("%last_push", .boolean lastPush),
    ("%code_owners", .boolean codeOwners) ]

/-- Whether a person may take an action on an entity. -/
abbrev may (person : Person) (message : Query) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsEntity message (personQuery person) (facts entity)

/-- Whether an actor may take an action on an entity. -/
abbrev actorMay (actor : Actor) (message : Query) (entity : List (Key × Value)) : Prop :=
  (policyOf actor).AllowsEntity message (actorQuery actor) (facts entity)

/-- Whether an actor may take an action on a branch: one question for each
record the application passes, each as the record `protection` with its
own derived values, `%applies` among them, beside the repository's facts,
and the action goes ahead only when every answer is yes. The records are
every branch protection rule and every ruleset of the repository, or
`unprotected` alone where it has none; there is always at least one. -/
abbrev eachSays (actor : Actor) (message : Query) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Prop :=
  sets ≠ [] ∧ ∀ rules ∈ sets, actorMay actor message (rules ++ repo)

/-- Whether an actor may force push to a branch. A force push is a push
too, and allowing force pushes overrides no other rule: the application
asks about it as a push and as a force push, of every record, and it
goes ahead only when every answer is yes. -/
abbrev forcePushSays (actor : Actor) (branch : Value) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Prop :=
  eachSays actor (onBranch "push" branch) sets repo ∧
    eachSays actor (onBranch "forcePush" branch) sets repo

/-- Whether a person may read a repository: the load check, with the
message that asks to load one repository. A list checks each repository it
returns with this same message (rule 9). -/
abbrev mayRead (person : Person) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsOperation (onRepo "read") (personQuery person)
    (.load (facts entity))

/-! ## Every policy can be defined and every excluded record is passed -/

/-- Every record that an exclusion of a policy tests is one of `passedRecords`. -/
abbrev TestsPassed (policy : Policy) : Prop :=
  ∀ record ∈ policy.excludedRecords, record ∈ passedRecords

private def actors : List Actor :=
  ([olivia, nico, mia, eli, tara, kim, ray, tia, mona, oscar, owen, osa, ben, sam, mo, ada,
    nick, nate, zed, una, ivy, tom, tod, bo, bea, wes, wesForceOnly, moe, cid, dan, paul,
    cara, zoe].map .person) ++
  [miaReadToken, miaPendingToken, miaDeniedToken, oscarToken].map .fineToken ++
  [miaClassic, miaUnauthorised, zedClassic, zoeClassic, oliviaClassic].map .classicToken ++
  [ciApp, shipApp, strayApp].map .installation ++
  [.appUser ciApp oscar] ++
  [.readOnly "acme/api", .readOnly "zeta/vault", .readWrite "acme/api"].map .deployKey ++
  [apiWorkflow, apiForkWorkflow, hrForkWorkflow, siteForkWorkflow].map .workflow

example : ∀ actor ∈ actors, (policyOf actor).Definable := by decide +kernel
example : ∀ actor ∈ actors, TestsPassed (policyOf actor) := by decide +kernel

-- Both records are tested: a person's policy tests each, and a deploy key's tests `org`.
example : (policyOf (.person olivia)).excludedRecords.eraseDups = ["org", "pull_request"] ∧
    (policyOf (.deployKey (.readOnly "acme/api"))).excludedRecords.eraseDups = ["org"] := by
  decide +kernel

/-! ## The names each check is passed

The check tests every name the analysis passes, on seven conditions
(`WellNamed`), and the names meet them. The fields of the actor's record,
the fields of the entity (`repo`, `account`, `visibility`, `archived`,
`upstream`, `fork_write_tokens`, `team`, `person`, `create_public`), the
records (`org`, `target`, `protection`, `pull_request`) and the fields of
each record have field names. No two records are passed under one name,
none is named `actor`, and each derived value's name is a name. Where a
name breaks one of these, the check gives an error that names it, and no
answer (`Policy.check`). The check does not test the names of the system
values, which the core fills. -/

/-- Names, each with a value, for a check of the names alone: the values are not
read. -/
def named (names : List String) : List (String × Value) :=
  names.map fun name => (name, .boolean true)

/-- The fields of `tara/apiFork`, as the application passes them, without
their marks. -/
def forkFields : List (String × Value) :=
  [ ("repo", "tara/apiFork"), ("account", "tara"), ("visibility", "private"),
    ("archived", false), ("upstream", "acme/api") ]

/-- The derived values of `passing`, as the application passes them,
without their marks. -/
def passingValues : List (String × Value) :=
  [ ("ip_allowed", true), ("sso_active", true), ("interaction_limited", false),
    ("token_live", true), ("lifetime_ok", true), ("admin_changes", true) ]

/-- The records of a push to an unprotected branch of `tara/apiFork`: `org`
with no fields, as the fork is in a personal account, `pull_request` with
no fields, and `protection`. -/
def forkRecords : List (String × List (String × Value)) :=
  [("org", []), ("pull_request", []), ("protection", [("protected", "no")])]

example : WellNamed [("user", "nate"), ("two_factor", false)] forkFields forkRecords
    passingValues := by decide

-- The seven conditions hold of every name the analysis passes, taken together: the
-- fields of the actor's record, the fields of an entity, each record with its fields,
-- and the derived values.
example : WellNamed (named ["token_approval", "two_factor", "user"])
    (named ["account", "archived", "create_public", "fork_write_tokens", "person", "repo",
      "team", "upstream", "visibility"])
    [("org", named ["account", "admins_delete", "admins_invite", "admins_visibility",
        "classic_tokens", "create_internal", "create_private", "create_public", "deploy_keys",
        "enterprise", "fine_approval", "fine_tokens", "ip_list", "members_create_teams",
        "private_forking", "sso", "two_factor_rule"]),
      ("target", named ["create_internal", "create_private", "create_public"]),
      ("protection", named ["admin_bypass", "block_force_push", "bypass_admin",
        "bypass_maintain", "bypass_write", "deletions", "force_pushes", "locked", "protected",
        "require_pull_request", "restrict_deletions", "restrict_push", "restrict_updates",
        "reviews", "rule", "ruleset"]),
      ("pull_request", named ["author"])]
    (named ["admin_changes", "applies", "approvals", "block_live", "code_owners",
      "interaction_limited", "ip_allowed", "last_push", "lifetime_ok", "org_member",
      "sso_active", "token_live"]) := by decide

-- The check as an implementation makes it, from what is passed. Nate pushes to the fork,
-- as `may` says (rule 20).
example : (policyOf (.person nate)).check (onBranch "push" "feature/x") []
    [("user", "nate"), ("two_factor", false)] forkFields forkRecords passingValues =
    .ok true := by decide

-- A record named twice gives an error that names it, and no answer.
example : (policyOf (.person nate)).check (onBranch "push" "feature/x") []
    [("user", "nate"), ("two_factor", false)] forkFields (forkRecords ++ [("org", [])])
    passingValues = .error (.twice "org") := by decide

-- So does a record passed with the entity under the name `actor`.
example : (policyOf (.person nate)).check (onBranch "push" "feature/x") []
    [("user", "nate"), ("two_factor", false)] forkFields
    (forkRecords ++ [("actor", [("two_factor", .boolean true)])]) passingValues =
    .error .actor := by decide

-- The keys the core reads are written under their marks. A message key has none.
example : sourceOf "cmd" = .message ∧ sourceOf "org" = .message ∧
    sourceOf "target_account" = .message := by decide
example : sourceOf "@repo" = .stored ∧ sourceOf "@org.ip_list" = .stored ∧
    sourceOf "@actor.two_factor" = .stored ∧ sourceOf "@protection.rule" = .stored := by decide
example : sourceOf "%org_member" = .derived ∧ sourceOf "%ip_allowed" = .derived := by decide

/-! ## Personal accounts -/

/-! ### Rules 1–3: Personal accounts and organisation owners (Covered) -/

example :
    may paul (onRepo "setVisibility") notes ∧
    (policyOf (.person paul)).AllowsOperation (onRepo "delete") (personQuery paul)
      (.remove (facts notes)) ∧
    ¬ may cara (onRepo "setVisibility") notes ∧
    ¬ (policyOf (.person cara)).AllowsOperation (onRepo "delete") (personQuery cara)
      (.remove (facts notes)) ∧
    may cara (onBranch "push" "main") (unprotected ++ notes) ∧
    mayRead cara notes ∧
    ¬ may cara (onRepo "inviteCollaborator") notes ∧
    ¬ mayRead zed notes ∧
    may olivia (onRepo "manageAccess") api ∧
    may olivia (onOrg "inviteMember") acmeOrg ∧
    ¬ may mia (onRepo "manageAccess") api ∧
    ¬ may mia (onOrg "inviteMember") acmeOrg ∧
    ¬ may olivia (onRepo "manageAccess") zetaApi := by decide

/-! ## Organisation roles -/

/-! ### Rules 4–6: Creating repositories and teams (Covered) -/

/-- A new repository of `acme`, with a visibility, as the sender writes it. -/
def newRepo (visibility : Value) : List (Key × Value) :=
  [ ("@repo", "acme/new"), ("@account", "acme"), ("@visibility", visibility),
    ("@archived", false) ]

/-- The message that creates a repository. -/
def creating : Query := act "create" "repository" []

/-- Whether a person may create a repository: the create check on the new
repository, passed with the record `org` of its organisation. -/
abbrev mayCreate (person : Person) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsOperation creating (personQuery person)
    (.create (facts entity))

example :
    mayCreate mia (newRepo "private" ++ acmeOrg) ∧
    ¬ mayCreate mia (newRepo "public" ++ acmeOrg) ∧
    mayCreate olivia (newRepo "public" ++ acmeOrg) ∧
    ¬ mayCreate mia (("@create_public", true) :: (newRepo "public" ++ acmeOrg)) ∧
    ¬ (policyOf (.person mia)).AllowsOperation
      (act "create" "repository" [("@org.create_public", true)]) (personQuery mia)
      (.create (facts (newRepo "public" ++ acmeOrg))) ∧
    ¬ mayCreate nick (newRepo "private" ++ acmeOrg) ∧
    ¬ mayCreate mia
      (("%sso_active", false) :: ("%ip_allowed", false) :: (newRepo "private" ++ acmeOrg)) ∧
    mayCreate mia (newRepo "internal" ++ acmeOrg) ∧
    ¬ mayCreate zed
      (("@repo", "zeta/new") :: ("@account", "zeta") :: ("@visibility", "internal") ::
        ("@archived", false) :: zetaOrg) ∧
    may mia (onOrg "createTeam") acmeOrg ∧
    ¬ may zed (onOrg "createTeam") zetaOrg ∧
    may zoe (onOrg "createTeam") zetaOrg := by decide

/-! ### Rule 7: Each other predefined organisation role allows what its column lists (Covered) -/

example :
    may ben (onOrg "manageBilling") acmeOrg ∧
    ¬ mayRead ben hr ∧
    mayRead sam hr ∧
    ¬ may sam (onBranch "push" "feature/x") (unprotected ++ hr) ∧
    may ada (onOrg "manageApps") acmeOrg ∧
    ¬ may ada (onOrg "installApp") acmeOrg ∧
    may cid (onOrg "manageActions") acmeOrg ∧
    ¬ may ada (onOrg "manageActions") acmeOrg ∧
    may olivia (onOrg "manageActions") acmeOrg ∧
    may olivia (onOrg "manageSecurity") acmeOrg := by decide

example :
    may mo (onRepo "hideComment") api ∧
    may sam (onRepo "hideComment") api ∧
    may olivia (onRepo "hideComment") api ∧
    ¬ may ben (onRepo "hideComment") site ∧
    ¬ may zed (onRepo "hideComment") site ∧
    may mo (onOrg "limitInteractions") acmeOrg ∧
    may olivia (onOrg "limitInteractions") acmeOrg ∧
    ¬ may mia (onOrg "limitInteractions") acmeOrg := by decide

/-! ### Rules 8–9: Blocking non-members (Derived value) and outside collaborators (Covered) -/

/-- The names of a list of repositories. -/
def ids (entities : List Query) : List (Option Value) := entities.map (· "@repo")

example :
    may mo (userAction "blockUser" "acme") (personEntity zed "acme" ++ acmeOrg) ∧
    may olivia (userAction "unblockUser" "acme") (personEntity zed "acme" ++ acmeOrg) ∧
    ¬ may mo (userAction "blockUser" "acme") (personEntity eli "acme" ++ acmeOrg) ∧
    ¬ may olivia (userAction "blockUser" "acme") (personEntity eli "acme" ++ acmeOrg) ∧
    ¬ may mo (userAction "blockUser" "acme") (("@person", "zed") :: acmeOrg) ∧
    ¬ may olivia (userAction "blockUser" "acme") (("@person", "eli") :: acmeOrg) ∧
    ¬ may mo (userAction "blockUser" "zeta") (personEntity eli "zeta" ++ zetaOrg) ∧
    ¬ may mia (userAction "blockUser" "acme") (personEntity zed "acme" ++ acmeOrg) := by decide

example :
    mayRead oscar api ∧
    mayRead mo hr ∧
    ¬ mayRead oscar hr ∧
    ¬ mayRead oscar tools ∧
    may osa (onRepo "manageAccess") vault ∧
    ¬ (policyOf (.person osa)).AllowsOperation (onRepo "delete") (personQuery osa)
      (.remove (facts vault)) ∧
    ids ((policyOf (.person oscar)).visible (onRepo "read") (personQuery oscar)
        [facts api, facts hr, facts site, facts tools]) =
      ids [facts api, facts site] := by decide

/-! ## Repository roles and teams -/

/-! ### Rules 10–14: Base permission, repository roles, team inheritance, and maintainers (Covered) -/

example :
    mayRead mo hr ∧
    ¬ may mo (onBranch "push" "feature/x") (unprotected ++ hr) ∧
    may tia (onRepo "moveDiscussion") api ∧
    ¬ may mona (onRepo "moveDiscussion") api ∧
    may mona (onRepo "editIssue") api ∧
    ¬ may tia (onRepo "editIssue") api ∧
    may mia (onBranch "push" "feature/x") (unprotected ++ api) ∧
    ¬ may mia (onBranch "push" "feature/x") (unprotected ++ zetaApi) ∧
    ¬ mayRead mia zetaApi ∧
    may eli (onBranch "push" "feature/x") (unprotected ++ api) ∧
    ¬ may mo (onBranch "push" "feature/x") (unprotected ++ api) := by decide

example :
    may eli (onRepo "manageTopics") tools ∧
    ¬ may eli (onBranch "push" "feature/x") (unprotected ++ hr) ∧
    ¬ may eli (onBranch "push" "feature/x") (unprotected ++ zetaApi) ∧
    may tara (onTeam "editTeam") (teamOf "acme/identity" acmeOrg) ∧
    ¬ may tara (onTeam "editTeam") (teamOf "acme/engineering" acmeOrg) ∧
    ¬ may tara (onTeam "editTeam") (teamOf "zeta/identity" zetaOrg) ∧
    ¬ may eli (onTeam "editTeam") (teamOf "acme/identity" acmeOrg) := by decide

/-! ### Rules 15–16: Adding team members (Derived value) and custom roles (Covered) -/

example :
    may tara (addTo "acme/identity") (personEntity eli "acme" ++ acmeOrg) ∧
    ¬ may tara (addTo "acme/identity") (personEntity zed "acme" ++ acmeOrg) ∧
    ¬ may tara (addTo "acme/identity") (("@person", "eli") :: acmeOrg) ∧
    ¬ may tara (addTo "acme/engineering") (personEntity eli "acme" ++ acmeOrg) ∧
    may olivia (addTo "acme/identity") (personEntity zed "acme" ++ acmeOrg) ∧
    may kim (onRepo "manageTopics") api ∧
    may kim (onRepo "createRelease") api ∧
    ¬ may kim (onRepo "manageAccess") api := by decide

/-- **A person's organisation and a team's cannot be compared.** No policy
allows exactly the queries in which the organisation of the person to be
added, passed as a value, is the team's. This is why the application
passes `%org_member` (rules 8 and 15). -/
theorem no_policy_compares_person_and_team_org :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query "@person.org" = some value ∧ query "@org.account" = some value :=
  Policy.no_policy_relates_two_keys (by decide)

/-! ## Visibility, forks and archiving -/

/-! ### Rules 17–21: Visibility, internal repos, forking, fork inheritance, and archiving (Covered) -/

example :
    mayRead zed site ∧
    may zed (onRepo "fork") site ∧
    ¬ mayRead zed api ∧
    ¬ may zed (onRepo "fork") api ∧
    mayRead zed tools ∧
    ¬ mayRead oscar tools ∧
    ¬ mayRead una tools ∧
    may olivia (onRepo "fork") vault ∧
    may olivia (onRepo "fork") core ∧
    ¬ may olivia (onRepo "fork") api ∧
    ¬ may olivia (onRepo "fork") tools ∧
    ¬ may zed (onRepo "fork") tools := by decide

example :
    may eli (onBranch "push" "feature/x") (unprotected ++ apiFork) ∧
    may mia (onBranch "push" "feature/x") (unprotected ++ api) ∧
    ¬ may mia (onBranch "push" "feature/x") (unprotected ++ apiFork) ∧
    ¬ may nate (onBranch "push" "feature/x") (unprotected ++ api) ∧
    may nate (onBranch "push" "feature/x") (unprotected ++ apiFork) ∧
    ¬ may eli (onBranch "push" "feature/x")
      (("%sso_active", false) :: ("%ip_allowed", false) :: (unprotected ++ api)) ∧
    may eli (onBranch "push" "feature/x")
      (("%sso_active", false) :: ("%ip_allowed", false) :: (unprotected ++ apiFork)) ∧
    mayRead olivia legacy ∧
    may olivia (onRepo "unarchive") legacy ∧
    ¬ may olivia (onBranch "push" "feature/x") (unprotected ++ legacy) ∧
    ¬ may olivia (onRepo "openIssue") legacy ∧
    may olivia (onRepo "hideComment") api ∧
    ¬ may olivia (onRepo "hideComment") legacy := by decide

/-! ## Moderation -/

/-! ### Rules 22–24: Blocks, timed blocks, and interaction limits (Covered / Derived value) -/

example :
    mayRead bo site ∧
    ¬ may bo (onRepo "fork") site ∧
    ¬ may bo (onRepo "comment") site ∧
    ¬ may bo (onRepo "openIssue") site ∧
    may zed (onRepo "comment") site ∧
    ¬ may bea (onRepo "fork") (("%block_live", true) :: site) ∧
    may bea (onRepo "fork") (("%block_live", false) :: site) ∧
    ¬ may bea (onRepo "fork") site ∧
    may zed (onRepo "comment") (("%interaction_limited", false) :: site) ∧
    ¬ may zed (onRepo "comment") (("%interaction_limited", true) :: site) ∧
    ¬ (policyOf (.person zed)).AllowsEntity (onRepo "comment") (personQuery zed)
      (queryOf (("%ip_allowed", true) :: ("%sso_active", true) :: (site ++ passed))) := by decide

/-- **An account's age against a limit is not a fact a policy can see.** No
policy allows exactly the queries in which an account's age is below the
age a limit asks for, each a number (rule 24). -/
theorem no_policy_checks_account_age :
    ¬ ∃ policy : Policy, ∀ age limit : Nat,
        policy.Allows (queryOf [("@actor.account_age", .number age),
          ("@limit.age", .number limit)]) ↔ age < limit :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ## Organisation settings -/

/-! ### Rules 25–26: Admin deletion/visibility/invites and repository transfers (Covered) -/

/-- Whether a person may delete a repository. -/
abbrev mayDelete (person : Person) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsOperation (onRepo "delete") (personQuery person)
    (.remove (facts entity))

/-- A transfer to an account, which the message names. -/
def transferTo (account : Value) : Query :=
  act "transfer" "repository" [("target_account", account)]

/-- The record `target`: the settings of the account a transfer is to, for
members creating private and public repositories. -/
def target (createPrivate createPublic : Bool) : List (Key × Value) :=
  [("@target.create_private", .boolean createPrivate),
    ("@target.create_public", .boolean createPublic)]

example :
    ¬ mayDelete ray api ∧
    mayDelete olivia api ∧
    may ray (onRepo "setVisibility") api ∧
    may ray (onRepo "inviteCollaborator") api ∧
    mayDelete tom vault ∧
    mayDelete dan deltaRepo ∧
    may dan (onRepo "setVisibility") deltaRepo := by decide

example :
    may olivia (transferTo "zeta") (target true true ++ api) ∧
    ¬ may olivia (transferTo "omega") (target true true ++ api) ∧
    ¬ may olivia (transferTo "zeta") (target false true ++ api) ∧
    ¬ may ray (transferTo "zeta") (target true true ++ api) ∧
    may tom (transferTo "omega") (target true true ++ vault) ∧
    may tod (transferTo "omega") (target true true ++ vault) ∧
    may dan (transferTo "omega") (target true true ++ deltaRepo) ∧
    ¬ may nico (transferTo "zeta") (target true true ++ api) ∧
    ¬ may olivia (transferTo "zeta") (("%sso_active", false) :: (target true true ++ api)) := by
  decide

/-! ### Rules 27–31: 2FA, SSO, IP allow lists, enterprise base permissions, and deploy keys -/

example :
    ¬ mayRead nick hr ∧
    mayRead mo hr ∧
    mayRead nick site ∧
    ¬ mayRead nico api ∧
    ¬ (policyOf (.person nick)).AllowsOperation
      (act "read" "repository" [("two_factor", true), ("@actor.two_factor", true)])
      (personQuery nick) (.load (facts hr)) ∧
    may mia (onRepo "read") (("%sso_active", true) :: api) ∧
    ¬ may mia (onRepo "read") (("%sso_active", false) :: api) ∧
    ¬ may olivia (onRepo "read") (("%sso_active", false) :: api) ∧
    may oscar (onRepo "read") (("%sso_active", false) :: api) ∧
    ¬ (policyOf (.person mia)).AllowsEntity (onRepo "read") (personQuery mia)
      (queryOf (("%ip_allowed", true) :: (api ++ passed))) ∧
    (policyOf (.person oscar)).AllowsEntity (onRepo "read") (personQuery oscar)
      (queryOf (("%ip_allowed", true) :: (api ++ passed))) := by decide

example :
    may mia (onRepo "read") (("%sso_active", false) :: site) ∧
    ¬ may mia (onRepo "comment") (("%sso_active", false) :: site) ∧
    may zed (onRepo "comment") (("%sso_active", false) :: site) ∧
    may owen (onBranch "push" "stable") (("%sso_active", false) :: (stableRule ++ api)) ∧
    ¬ may wes (onBranch "push" "other") (("%sso_active", false) :: (starRule ++ api)) ∧
    ¬ may mia (act "read" "repository" [("sso_active", true), ("%sso_active", true)])
      (("%sso_active", false) :: api) ∧
    may olivia (onRepo "read") (("%ip_allowed", true) :: api) ∧
    ¬ may olivia (onRepo "read") (("%ip_allowed", false) :: api) ∧
    ¬ may olivia (onRepo "read") (("%ip_allowed", false) :: site) ∧
    ¬ (policyOf (.person olivia)).AllowsEntity (onRepo "read") (personQuery olivia)
      (queryOf (("%sso_active", true) :: (api ++ passed))) ∧
    (policyOf (.person zed)).AllowsEntity (onRepo "read") (personQuery zed)
      (queryOf (vault ++ passed)) := by decide

example :
    mayRead zed vault ∧
    ¬ may zed (onBranch "push" "feature/x") (unprotected ++ vault) ∧
    ¬ mayRead ivy box ∧
    may una (onBranch "push" "feature/x") (unprotected ++ lab) ∧
    actorMay (.deployKey (.readOnly "acme/api")) (onRepo "read") api ∧
    ¬ actorMay (.deployKey (.readOnly "zeta/vault")) (onRepo "read") vault := by decide

/-- **Expiry is not a fact a policy can see.** No policy allows exactly the
queries in which the time now is before an expiry, each a number: a token's
(rule 50), the end of a single sign-on session (rule 28), of a block (rule
23), or of an interaction limit (rule 24). -/
theorem no_policy_reads_expiry :
    ¬ ∃ policy : Policy, ∀ now expiresAt : Nat,
        policy.Allows (queryOf [("now", .number now), ("@actor.expires_at", .number expiresAt)]) ↔
          now < expiresAt :=
  Policy.no_policy_orders_two_numbers (by decide)

/-- **An IP range is not something a policy can ask for.** No policy allows
exactly the addresses, written as text, that start with `10.1.`, as those
of the range `10.1.0.0/16` do (rule 29). -/
theorem no_policy_matches_address_range :
    ¬ ∃ policy : Policy, ∀ address : String,
        policy.Allows (queryOf [("address", .text address)]) ↔
          "10.1.".toList <+: address.toList :=
  Policy.no_policy_tests_prefix "address" (by decide)

/-! ## Branch protection and rulesets -/

/-! ### Rules 32–34: Protected branches, locked branches, and push restrictions (Covered) -/

example :
    may mia (onBranch "forcePush" "dev") (devRule ++ api) ∧
    ¬ may mia (onBranch "forcePush" "main") (mainRule ++ api) ∧
    may mia (onBranch "deleteBranch" "dev") (devRule ++ api) ∧
    ¬ may mia (onBranch "deleteBranch" "main") (mainRule ++ api) ∧
    may mia (onBranch "forcePush" "hotfix") (hotfixRule ++ api) ∧
    ¬ may eli (onBranch "forcePush" "hotfix") (hotfixRule ++ api) ∧
    ¬ may moe (onBranch "forcePush" "hotfix") (hotfixRule ++ api) ∧
    ¬ may wes (onBranch "forcePush" "hotfix") (hotfixRule ++ api) ∧
    may wes (onBranch "forcePush" "other") (starRule ++ api) := by decide

example :
    forcePushSays (.person mia) "dev" [devRule] api ∧
    ¬ forcePushSays (.person mia) "x" [forceRestricted] api ∧
    ¬ forcePushSays (.person mia) "x" [forceReviewed] api ∧
    forcePushSays (.person mia) "x" [rsOpen] api ∧
    ¬ forcePushSays (.person mia) "x" [rsForceOnly] api ∧
    ¬ forcePushSays (.person mia) "x" [rsReview] api ∧
    forcePushSays (.person ray) "x" [forceRestricted] api ∧
    ¬ forcePushSays (.person ray) "x" [forceReviewed] api ∧
    forcePushSays (.person wes) "other" [starRule] api ∧
    ¬ forcePushSays (.person wesForceOnly) "other" [starRule] api := by decide

example :
    may mia (onBranch "push" "dev") (devRule ++ api) ∧
    ¬ may mia (onBranch "push" "frozen") (frozenRule ++ api) ∧
    ¬ may mia (onBranch "deleteBranch" "frozen") (frozenRule ++ api) ∧
    ¬ may mia (onBranch "forcePush" "frozen") (frozenRule ++ api) ∧
    may ray (onBranch "push" "frozen") (frozenRule ++ api) ∧
    may mia (onBranch "push" "stable") (stableRule ++ api) ∧
    ¬ may eli (onBranch "push" "stable") (stableRule ++ api) ∧
    ¬ may eli (onBranch "push" "stable") (stableRule ++ tools) ∧
    may ray (onBranch "push" "pinned") (pinnedRule ++ api) ∧
    ¬ may moe (onBranch "push" "stable") (stableRule ++ api) ∧
    may wes (onBranch "push" "other") (starRule ++ api) ∧
    ¬ may wes (onBranch "push" "stable") (stableRule ++ api) ∧
    ¬ may wes (onBranch "push" "pinned") (pinnedRule ++ api) := by decide

/-- **A rule's pattern `*` is not something a pattern can ask for.** No
policy allows exactly the queries whose `@protection.rule` is the text
`*`, which is why an allowance names a rule by its id (rule 34). -/
theorem no_policy_asks_for_rule_star :
    ¬ ∃ policy : Policy, ∀ value : Value,
        policy.Allows (queryOf [("@protection.rule", value)]) ↔ value = star :=
  Policy.no_policy_asks_for_star "@protection.rule"

/-! ### Rules 35–40: Required reviews, self-approval, code owners, and admin bypass -/

example :
    ¬ may eli (onBranch "push" "main") (mainRule ++ api) ∧
    may eli (onBranch "merge" "main") (reviews true true true ++ mainRule ++ api) ∧
    ¬ may eli (onBranch "merge" "main") (reviews false true true ++ mainRule ++ api) ∧
    ¬ may eli (onBranch "merge" "main")
      (("%last_push", true) :: ("%code_owners", true) :: (mainRule ++ api)) ∧
    ¬ may mia (onRepo "approve") miaPullRequest ∧
    may eli (onRepo "approve") miaPullRequest ∧
    may oscar (onReview "approve") miaPullRequest ∧
    ¬ may oscar (onRepo "approve") miaPullRequest ∧
    may oscar (onReview "comment") oscarPullRequest ∧
    ¬ may oscar (onReview "approve") oscarPullRequest ∧
    may mia (onReview "comment") miaPullRequest ∧
    ¬ may mia (onReview "approve") miaPullRequest := by decide

example :
    ¬ may mia (onRepo "review") miaPullRequest ∧
    ¬ may mia (onRepo "approve") (mainRule ++ api) ∧
    ¬ may mia (onReview "approve") (mainRule ++ api) ∧
    ¬ may eli (onRepo "approve") (mainRule ++ api) ∧
    ¬ may eli (onBranch "merge" "main") (reviews true false true ++ mainRule ++ api) ∧
    ¬ may eli (onBranch "merge" "main") (reviews true true false ++ mainRule ++ api) ∧
    may eli (onBranch "merge" "main")
      (("%admin_changes", true) :: (reviews true true true ++ mainRule ++ api)) ∧
    ¬ may eli (onBranch "merge" "main")
      (("%admin_changes", false) :: (reviews true true true ++ mainRule ++ api)) ∧
    may ray (onBranch "merge" "main") (reviews false false false ++ mainRule ++ api) ∧
    ¬ may ray (onBranch "merge" "strict") (reviews false true true ++ strictRule ++ api) ∧
    ¬ may ray (onBranch "push" "strict") (strictRule ++ api) := by decide

/-- **Too few approvals is not a fact a policy can see.** No policy allows
exactly the queries in which the approvals given are fewer than the
approvals required, each a number (rules 35 and 45). -/
theorem no_policy_counts_approvals :
    ¬ ∃ policy : Policy, ∀ given required : Nat,
        policy.Allows (queryOf [("@pull_request.approvals", .number given),
          ("@protection.approvals_required", .number required)]) ↔ given < required :=
  Policy.no_policy_orders_two_numbers (by decide)

/-- **The last pusher and the approver cannot be compared.** No policy
allows exactly the queries in which the person who approved is the person
who pushed last (rule 37). -/
theorem no_policy_compares_pusher_and_approver :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query "@pull_request.last_pusher" = some value ∧
            query "@review.approver" = some value :=
  Policy.no_policy_relates_two_keys (by decide)

/-- **A code owners path is not something a policy can ask for.** No policy
allows exactly the changed paths under `docs/` (rule 38). -/
theorem no_policy_matches_code_owner_path :
    ¬ ∃ policy : Policy, ∀ path : String,
        policy.Allows (queryOf [("path", .text path)]) ↔ "docs/".toList <+: path.toList :=
  Policy.no_policy_tests_prefix "path" (by decide)

/-! ### Rules 41–46: Pattern matching, rule priority, and rulesets -/

example :
    ¬ may eli (onBranch "push" "release/1.0") (releaseRule ++ api) ∧
    may eli (onBranch "push" "release/1.0") (misses releaseRecord ++ api) ∧
    ¬ may eli (onBranch "push" "release/1.0") (releaseRecord ++ api) ∧
    ¬ may mia (onBranch "push" "deploy") (rulesetOne ++ api) ∧
    may mia (onBranch "push" "deploy") (misses rulesetOneRecord ++ api) ∧
    ¬ may mia (onBranch "push" "deploy") (rulesetOneRecord ++ api) ∧
    eachSays (.person eli) (onBranch "push" "feature/x")
      [misses releaseRecord, misses rulesetOneRecord] api ∧
    ¬ eachSays (.person eli) (onBranch "push" "release/1.0")
      [releaseRule, misses rulesetOneRecord] api ∧
    may eli (onBranch "push" "feature/x") (unprotected ++ api) ∧
    eachSays (.person mia) (onBranch "push" "dev") [devRule, misses starRecord] api ∧
    ¬ eachSays (.person mia) (onBranch "push" "dev") [misses devRecord, starRule] api ∧
    ¬ eachSays (.person mia) (onBranch "push" "dev") [devRule, starRecord] api := by decide

/-- **A branch name pattern is not something a policy can ask for.** No
policy allows exactly the branches whose name starts with `release/`
(rule 41). -/
theorem no_policy_matches_branch_pattern :
    ¬ ∃ policy : Policy, ∀ branch : String,
        policy.Allows (queryOf [("branch", .text branch)]) ↔
          "release/".toList <+: branch.toList :=
  Policy.no_policy_tests_prefix "branch" (by decide)

/-- **The order rules were made in is not a fact a policy can see.** No
policy allows exactly the queries in which one rule was created before
another, each time a number (rule 42). -/
theorem no_policy_orders_rules :
    ¬ ∃ policy : Policy, ∀ first second : Nat,
        policy.Allows (queryOf [("@protection.created", .number first),
          ("@other.created", .number second)]) ↔ first < second :=
  Policy.no_policy_orders_two_numbers (by decide)

example :
    may kim (onBranch "push" "deploy") (rulesetOne ++ api) ∧
    may kim (onBranch "merge" "deploy") (rulesetOne ++ api) ∧
    may ray (onBranch "push" "deploy") (rulesetOne ++ api) ∧
    ¬ may mia (onBranch "push" "deploy") (rulesetOne ++ api) ∧
    ¬ may mia (onBranch "merge" "deploy") (rulesetOne ++ api) ∧
    ¬ may kim (onBranch "push" "deploy") (rulesetOne ++ hr) ∧
    may mia (onBranch "merge" "x") (rsOpen ++ api) ∧
    may mia (onBranch "push" "x") (rsOpen ++ api) ∧
    may ray (onBranch "deleteBranch" "deploy") (rulesetOne ++ api) ∧
    may kim (onBranch "forcePush" "deploy") (rulesetOne ++ api) ∧
    ¬ may mia (onBranch "deleteBranch" "deploy") (rulesetOne ++ api) ∧
    ¬ may mia (onBranch "forcePush" "deploy") (rulesetOne ++ api) ∧
    may mia (onBranch "deleteBranch" "x") (rsOpen ++ api) := by decide

example :
    ¬ may mia (onBranch "push" "x") (rsReview ++ api) ∧
    may mia (onBranch "merge" "x") (("%approvals", true) :: (rsReview ++ api)) ∧
    ¬ may mia (onBranch "merge" "x") (("%approvals", false) :: (rsReview ++ api)) ∧
    ¬ may mia (onBranch "merge" "x") (rsReview ++ api) ∧
    ¬ eachSays (.person kim) (onBranch "push" "deploy") [rulesetOne, rulesetTwo] api ∧
    ¬ eachSays (.person kim) (onBranch "push" "deploy") [rulesetTwo, rulesetOne] api ∧
    eachSays (.person kim) (onBranch "push" "deploy") [rulesetOne] api ∧
    eachSays (.person ray) (onBranch "push" "deploy") [rulesetOne, rulesetTwoAdmin] api ∧
    ¬ eachSays (.person ray) (onBranch "push" "deploy") [rulesetOne, rulesetTwo] api ∧
    eachSays (.person mia) (onBranch "push" "deploy") [devRule, rsOpen] api ∧
    ¬ eachSays (.person mia) (onBranch "push" "deploy") [mainRule, rsOpen] api := by decide

example :
    ¬ eachSays (.person eli) (onBranch "merge" "main")
      [("%approvals", true) :: rsReview, reviews false true true ++ mainRule] api ∧
    eachSays (.person eli) (onBranch "merge" "main")
      [("%approvals", true) :: rsReview, reviews true true true ++ mainRule] api ∧
    ¬ eachSays (.person zed) (onBranch "push" "x") [] api ∧
    ¬ eachSays (.person zed) (onBranch "push" "x") [unprotected] api ∧
    eachSays (.person mia) (onBranch "push" "x") [unprotected] api := by decide

/-! ## Tokens, keys and apps -/

/-! ### Rules 47–49: Token bounds, fine-grained tokens, and organisation token policies (Covered) -/

example :
    actorMay (.classicToken miaClassic) (onBranch "push" "feature/x") (unprotected ++ api) ∧
    ¬ actorMay (.classicToken miaClassic) (onRepo "manageAccess") api ∧
    actorMay (.appUser ciApp oscar) (onRepo "read") api ∧
    ¬ actorMay (.appUser ciApp oscar) (onBranch "push" "feature/x") (unprotected ++ api) ∧
    actorMay (.fineToken miaReadToken) (onRepo "read") api ∧
    actorMay (.fineToken miaReadToken) (onRepo "read") site ∧
    ¬ actorMay (.fineToken miaReadToken) (onBranch "push" "feature/x") (unprotected ++ api) ∧
    mayRead mia tools ∧
    ¬ actorMay (.fineToken miaReadToken) (onRepo "read") tools ∧
    ¬ actorMay (.fineToken oscarToken) (onRepo "read") api := by decide

set_option maxRecDepth 16384 in
example :
    ¬ actorMay (.fineToken miaPendingToken) (onRepo "read") api ∧
    actorMay (.fineToken miaPendingToken) (onRepo "read") site ∧
    ¬ actorMay (.fineToken miaDeniedToken) (onRepo "read") api ∧
    mayRead zed vault ∧
    ¬ actorMay (.classicToken zedClassic) (onRepo "read") vault ∧
    may zoe (onOrg "inviteMember") zetaOrg ∧
    ¬ actorMay (.classicToken zoeClassic) (onOrg "inviteMember") zetaOrg ∧
    ¬ actorMay (.classicToken zoeClassic) (onTeam "editTeam") (teamOf "zeta/vaultAdmins" zetaOrg) ∧
    actorMay (.classicToken oliviaClassic) (onOrg "inviteMember") acmeOrg ∧
    ¬ actorMay (.classicToken oliviaClassic) (onRepo "delete") api ∧
    ¬ actorMay (.classicToken oliviaClassic) (onBranch "push" "x") (unprotected ++ api) := by decide

/-! ### Rules 50–52: Token expiry, maximum lifetime, and classic SSO authorisation -/

example :
    actorMay (.fineToken miaReadToken) (onRepo "read") (("%token_live", true) :: api) ∧
    ¬ actorMay (.fineToken miaReadToken) (onRepo "read") (("%token_live", false) :: api) ∧
    ¬ actorMay (.workflow apiWorkflow) (onBranch "push" "feature/x")
      (("%token_live", false) :: (unprotected ++ api)) ∧
    ¬ (policyOf (.fineToken miaReadToken)).AllowsEntity (onRepo "read")
      (actorQuery (.fineToken miaReadToken))
      (queryOf (("%ip_allowed", true) :: ("%lifetime_ok", true) :: (api ++ passed))) ∧
    actorMay (.fineToken miaReadToken) (onRepo "read") (("%lifetime_ok", true) :: api) ∧
    ¬ actorMay (.fineToken miaReadToken) (onRepo "read") (("%lifetime_ok", false) :: api) ∧
    ¬ (policyOf (.fineToken miaReadToken)).AllowsEntity (onRepo "read")
      (actorQuery (.fineToken miaReadToken))
      (queryOf (("%ip_allowed", true) :: ("%token_live", true) :: (api ++ passed))) := by decide

/-- **A lifetime within a limit is not a fact a policy can see.** No policy
allows exactly the queries in which the organisation's maximum lifetime is
below a token's lifetime, each a number (rule 51). -/
theorem no_policy_checks_lifetime :
    ¬ ∃ policy : Policy, ∀ maximum lifetime : Nat,
        policy.Allows (queryOf [("@org.max_lifetime", .number maximum),
          ("@actor.lifetime", .number lifetime)]) ↔ maximum < lifetime :=
  Policy.no_policy_orders_two_numbers (by decide)

example :
    actorMay (.classicToken miaClassic) (onRepo "read") api ∧
    actorMay (.classicToken miaClassic) (onRepo "read") (("%sso_active", false) :: api) ∧
    ¬ actorMay (.classicToken miaUnauthorised) (onRepo "read") api ∧
    actorMay (.classicToken miaUnauthorised) (onRepo "read") site ∧
    actorMay (.classicToken miaClassic) (onRepo "comment") site ∧
    ¬ actorMay (.classicToken miaUnauthorised) (onRepo "comment") site := by decide

/-! ### Rules 53–57: Installation tokens, branch rules, deploy keys, and `GITHUB_TOKEN` (Covered) -/

example :
    actorMay (.installation ciApp) (onBranch "push" "feature/x") (unprotected ++ api) ∧
    actorMay (.installation ciApp) (onRepo "openIssue") api ∧
    ¬ actorMay (.installation ciApp) (onBranch "push" "feature/x") (unprotected ++ hr) ∧
    actorMay (.installation ciApp) (onBranch "push" "dev") (devRule ++ api) ∧
    actorMay (.workflow apiWorkflow) (onBranch "push" "dev") (devRule ++ api) ∧
    actorMay (.deployKey (.readWrite "acme/api")) (onBranch "push" "dev") (devRule ++ api) ∧
    actorMay (.installation shipApp) (onBranch "push" "stable") (stableRule ++ api) ∧
    ¬ actorMay (.installation ciApp) (onBranch "push" "stable") (stableRule ++ api) ∧
    ¬ actorMay (.installation shipApp) (onBranch "push" "stable")
      (("%token_live", false) :: (stableRule ++ api)) ∧
    ¬ actorMay (.installation strayApp) (onBranch "push" "stable") (stableRule ++ hr) ∧
    actorMay (.installation shipApp) (onBranch "push" "deploy") (rulesetOne ++ api) ∧
    ¬ actorMay (.installation ciApp) (onBranch "push" "deploy") (rulesetOne ++ api) := by decide

example :
    actorMay (.deployKey (.readOnly "acme/api")) (onRepo "read") api ∧
    ¬ actorMay (.deployKey (.readOnly "acme/api")) (onBranch "push" "feature/x")
      (unprotected ++ api) ∧
    actorMay (.deployKey (.readWrite "acme/api")) (onBranch "forcePush" "feature/x")
      (unprotected ++ api) ∧
    actorMay (.deployKey (.readWrite "acme/api")) (onBranch "push" "main") (mainRule ++ api) ∧
    ¬ actorMay (.deployKey (.readWrite "acme/api")) (onRepo "read") hr ∧
    ¬ actorMay (.deployKey (.readWrite "acme/api")) (onRepo "read") zetaApi ∧
    actorMay (.workflow apiWorkflow) (onBranch "push" "feature/x") (unprotected ++ api) ∧
    ¬ actorMay (.workflow apiWorkflow) (onRepo "openIssue") api ∧
    ¬ actorMay (.workflow apiWorkflow) (onBranch "push" "feature/x") (unprotected ++ hr) ∧
    ¬ actorMay (.workflow apiForkWorkflow) (onBranch "push" "feature/x") (unprotected ++ api) ∧
    actorMay (.workflow apiForkWorkflow) (onRepo "read") api ∧
    actorMay (.workflow hrForkWorkflow) (onBranch "push" "feature/x") (unprotected ++ hr) ∧
    ¬ actorMay (.workflow siteForkWorkflow) (onBranch "push" "feature/x") (unprotected ++ site) ∧
    ¬ actorMay (.workflow apiForkWorkflow)
      (act "push" "repository" [("branch", "feature/x"), ("trigger", "push")])
      (unprotected ++ api) := by decide

/-! ## A missing field, and a record left out -/

/-- An entity's facts with one field taken out. -/
def without (key : Key) (entity : List (Key × Value)) : List (Key × Value) :=
  entity.filter fun pair => pair.1 != key

/-- The facts of an entity for a check that is not passed the record
`record`, one of those of `passed`. They hold neither the key that would
say the record was passed nor any field of it, as the core writes neither
for a record it is not passed. -/
def unpassed (record : String) (entity : List (Key × Value)) : Query :=
  queryOf ((entity.filter fun pair => recordOf pair.1 != some record) ++ passing ++
    passed.filter fun mark => recordOf mark.1 != some record)

/-! ### A field missing from a record that is passed -/

example :
    may olivia (onRepo "read") (("%ip_allowed", false) :: without "@org.ip_list" api) ∧
    leftOut (gather (onRepo "read") (personQuery olivia)
      (facts (("%ip_allowed", false) :: without "@org.ip_list" api))) "@org.ip_list" = false ∧
    may olivia (onRepo "fork") (without "@org.private_forking" api) ∧
    may olivia (onRepo "fork") (without "@visibility" api) ∧
    may olivia (onBranch "push" "feature/x") (unprotected ++ without "@archived" legacy) ∧
    may mia (onRepo "read") (("%sso_active", false) :: without "@org.sso" api) ∧
    mayRead nick (without "@org.two_factor_rule" hr) ∧
    (policyOf (.person nick)).AllowsOperation (onRepo "read")
      (queryOf [("@actor.user", "nick")]) (.load (facts hr)) := by decide

example :
    actorMay (.deployKey (.readOnly "zeta/vault")) (onRepo "read")
      (without "@org.deploy_keys" vault) ∧
    actorMay (.classicToken zedClassic) (onRepo "read") (without "@org.classic_tokens" vault) ∧
    ¬ actorMay (.fineToken miaReadToken) (onRepo "read") (("@org.fine_tokens", false) :: api) ∧
    actorMay (.fineToken miaReadToken) (onRepo "read") (without "@org.fine_tokens" api) ∧
    may bo (onRepo "fork") (without "@account" site) ∧
    ¬ may olivia (onRepo "read") (without "@org.account" api) ∧
    ¬ may eli (onBranch "push" "feature/x") (unprotected ++ without "@org.account" tools) := by
  decide

/-! ### A record that is not passed -/

example :
    unpassed "pull_request" oscarPullRequest "@pull_request.author" = none ∧
    unpassed "pull_request" oscarPullRequest "@pull_request." = none ∧
    unpassed "pull_request" oscarPullRequest "@org." = some (.boolean true) ∧
    mayRead cara (("%ip_allowed", false) :: notes) ∧
    leftOut (gather (onRepo "read") (personQuery cara)
      (unpassed "org" (("%ip_allowed", false) :: notes))) "@org.ip_list" = true ∧
    ¬ (policyOf (.person cara)).AllowsOperation (onRepo "read") (personQuery cara)
      (.load (unpassed "org" (("%ip_allowed", false) :: notes))) ∧
    (policyOf (.person cara)).AllowsOperation (onRepo "read") (personQuery cara)
      (.load (unpassed "org" notes)) := by decide

example :
    leftOut (gather (onBranch "push" "feature/x") (personQuery nate)
      (facts (unprotected ++ apiFork))) "@org.two_factor_rule" = false ∧
    may nate (onBranch "push" "feature/x") (unprotected ++ apiFork) ∧
    leftOut (gather (onBranch "push" "feature/x") (personQuery nate)
      (unpassed "org" (unprotected ++ apiFork))) "@org.two_factor_rule" = true ∧
    ¬ (policyOf (.person nate)).AllowsEntity (onBranch "push" "feature/x")
      (personQuery nate) (unpassed "org" (unprotected ++ apiFork)) ∧
    (policyOf (.person nate)).check (onBranch "push" "feature/x") []
      [("user", "nate"), ("two_factor", false)] forkFields
      [("pull_request", []), ("protection", [("protected", "no")])] passingValues = .ok false ∧
    leftOut (gather (onRepo "approve") (personQuery eli)
      (unpassed "pull_request" (mainRule ++ api))) "@pull_request.author" = true ∧
    ¬ (policyOf (.person eli)).AllowsEntity (onRepo "approve") (personQuery eli)
      (unpassed "pull_request" (mainRule ++ api)) ∧
    ((Policy.grant [[("cmd", "approve")]]).excluding (personExclusions eli)).AllowsEntity
      (onRepo "approve") (personQuery eli) (facts (mainRule ++ api)) ∧
    ¬ ((Policy.grant [[("cmd", "approve")]]).excluding (personExclusions eli)).AllowsEntity
      (onRepo "approve") (personQuery eli) (unpassed "pull_request" (mainRule ++ api)) := by decide

end SenecaAccess.Coverage.GitHub
