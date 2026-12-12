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
def may (person : Person) (message : Query) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsEntity message (personQuery person) (facts entity)

/-- `may` can be computed. -/
instance (person : Person) (message : Query) (entity : List (Key × Value)) :
    Decidable (may person message entity) :=
  inferInstanceAs (Decidable (Policy.AllowsEntity _ _ _ _))

/-- Whether an actor may take an action on an entity. -/
def actorMay (actor : Actor) (message : Query) (entity : List (Key × Value)) : Prop :=
  (policyOf actor).AllowsEntity message (actorQuery actor) (facts entity)

/-- `actorMay` can be computed. -/
instance (actor : Actor) (message : Query) (entity : List (Key × Value)) :
    Decidable (actorMay actor message entity) :=
  inferInstanceAs (Decidable (Policy.AllowsEntity _ _ _ _))

/-- Whether an actor may take an action on a branch: one question for each
record the application passes, each as the record `protection` with its
own derived values, `%applies` among them, beside the repository's facts,
and the action goes ahead only when every answer is yes. The records are
every branch protection rule and every ruleset of the repository, or
`unprotected` alone where it has none; there is always at least one. -/
def eachSays (actor : Actor) (message : Query) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Prop :=
  sets ≠ [] ∧ ∀ rules ∈ sets, actorMay actor message (rules ++ repo)

/-- `eachSays` can be computed. -/
instance (actor : Actor) (message : Query) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Decidable (eachSays actor message sets repo) :=
  inferInstanceAs (Decidable (_ ∧ ∀ rules ∈ sets, _))

/-- Whether an actor may force push to a branch. A force push is a push
too, and allowing force pushes overrides no other rule: the application
asks about it as a push and as a force push, of every record, and it
goes ahead only when every answer is yes. -/
def forcePushSays (actor : Actor) (branch : Value) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Prop :=
  eachSays actor (onBranch "push" branch) sets repo ∧
    eachSays actor (onBranch "forcePush" branch) sets repo

/-- `forcePushSays` can be computed. -/
instance (actor : Actor) (branch : Value) (sets : List (List (Key × Value)))
    (repo : List (Key × Value)) : Decidable (forcePushSays actor branch sets repo) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Whether a person may read a repository: the load check, with the
message that asks to load one repository. A list checks each repository it
returns with this same message (rule 9). -/
def mayRead (person : Person) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsOperation (onRepo "read") (personQuery person)
    (.load (facts entity))

/-- `mayRead` can be computed. -/
instance (person : Person) (entity : List (Key × Value)) :
    Decidable (mayRead person entity) :=
  inferInstanceAs (Decidable (Policy.AllowsOperation _ _ _ _))

/-! ## Every policy can be defined

Every key that the policy of each actor of the world names is one a policy
may name: after its mark, lower-case letters, digits, `_` and `.`, and an
`@` key is `@field` or `@record.field`. And each pattern of it gives each
key once. So each policy can be defined (`Policy.Definable`), and an
implementation is given it back when it defines it (`Policy.define`). The
kernel checks each policy: each proof is `decide +kernel`. -/

example : (policyOf (.person olivia)).Definable := by decide +kernel
example : (policyOf (.person nico)).Definable := by decide +kernel
example : (policyOf (.person mia)).Definable := by decide +kernel
example : (policyOf (.person eli)).Definable := by decide +kernel
example : (policyOf (.person tara)).Definable := by decide +kernel
example : (policyOf (.person kim)).Definable := by decide +kernel
example : (policyOf (.person ray)).Definable := by decide +kernel
example : (policyOf (.person tia)).Definable := by decide +kernel
example : (policyOf (.person mona)).Definable := by decide +kernel
example : (policyOf (.person oscar)).Definable := by decide +kernel
example : (policyOf (.person owen)).Definable := by decide +kernel
example : (policyOf (.person osa)).Definable := by decide +kernel
example : (policyOf (.person ben)).Definable := by decide +kernel
example : (policyOf (.person sam)).Definable := by decide +kernel
example : (policyOf (.person mo)).Definable := by decide +kernel
example : (policyOf (.person ada)).Definable := by decide +kernel
example : (policyOf (.person nick)).Definable := by decide +kernel
example : (policyOf (.person nate)).Definable := by decide +kernel
example : (policyOf (.person zed)).Definable := by decide +kernel
example : (policyOf (.person una)).Definable := by decide +kernel
example : (policyOf (.person ivy)).Definable := by decide +kernel
example : (policyOf (.person tom)).Definable := by decide +kernel
example : (policyOf (.person tod)).Definable := by decide +kernel
example : (policyOf (.person bo)).Definable := by decide +kernel
example : (policyOf (.person bea)).Definable := by decide +kernel
example : (policyOf (.person wes)).Definable := by decide +kernel
example : (policyOf (.person wesForceOnly)).Definable := by decide +kernel
example : (policyOf (.person moe)).Definable := by decide +kernel
example : (policyOf (.person cid)).Definable := by decide +kernel
example : (policyOf (.person dan)).Definable := by decide +kernel
example : (policyOf (.person paul)).Definable := by decide +kernel
example : (policyOf (.person cara)).Definable := by decide +kernel
example : (policyOf (.person zoe)).Definable := by decide +kernel
example : (policyOf (.fineToken miaReadToken)).Definable := by decide +kernel
example : (policyOf (.fineToken miaPendingToken)).Definable := by decide +kernel
example : (policyOf (.fineToken miaDeniedToken)).Definable := by decide +kernel
example : (policyOf (.fineToken oscarToken)).Definable := by decide +kernel
example : (policyOf (.classicToken miaClassic)).Definable := by decide +kernel
example : (policyOf (.classicToken miaUnauthorised)).Definable := by decide +kernel
example : (policyOf (.classicToken zedClassic)).Definable := by decide +kernel
example : (policyOf (.classicToken zoeClassic)).Definable := by decide +kernel
example : (policyOf (.classicToken oliviaClassic)).Definable := by decide +kernel
example : (policyOf (.installation ciApp)).Definable := by decide +kernel
example : (policyOf (.installation shipApp)).Definable := by decide +kernel
example : (policyOf (.installation strayApp)).Definable := by decide +kernel
example : (policyOf (.appUser ciApp oscar)).Definable := by decide +kernel
example : (policyOf (.deployKey (.readOnly "acme/api"))).Definable := by decide +kernel
example : (policyOf (.deployKey (.readOnly "zeta/vault"))).Definable := by decide +kernel
example : (policyOf (.deployKey (.readWrite "acme/api"))).Definable := by decide +kernel
example : (policyOf (.workflow apiWorkflow)).Definable := by decide +kernel
example : (policyOf (.workflow apiForkWorkflow)).Definable := by decide +kernel
example : (policyOf (.workflow hrForkWorkflow)).Definable := by decide +kernel
example : (policyOf (.workflow siteForkWorkflow)).Definable := by decide +kernel

/-! ## Every record an exclusion tests is passed

A record that an exclusion tests and that a check is not passed counts as
left out, and the exclusion then applies wherever the rest of its pattern
matches. So each check is passed every record of `Policy.excludedRecords`.
For every policy the analysis builds, each of those records is one that
`passed` names: `org` or `pull_request`. With `facts`, then, nothing an
exclusion tests is a field of a record left out
(`Policy.allowsEntity_iff_allows_of_passed`). -/

/-- Every record that an exclusion of a policy tests is one of
`passedRecords`. -/
def TestsPassed (policy : Policy) : Prop :=
  ∀ record ∈ policy.excludedRecords, record ∈ passedRecords

/-- `TestsPassed` can be computed. -/
instance (policy : Policy) : Decidable (TestsPassed policy) :=
  inferInstanceAs (Decidable (∀ record ∈ policy.excludedRecords, record ∈ passedRecords))

example : TestsPassed (policyOf (.person olivia)) := by decide +kernel
example : TestsPassed (policyOf (.person nico)) := by decide +kernel
example : TestsPassed (policyOf (.person mia)) := by decide +kernel
example : TestsPassed (policyOf (.person eli)) := by decide +kernel
example : TestsPassed (policyOf (.person tara)) := by decide +kernel
example : TestsPassed (policyOf (.person kim)) := by decide +kernel
example : TestsPassed (policyOf (.person ray)) := by decide +kernel
example : TestsPassed (policyOf (.person tia)) := by decide +kernel
example : TestsPassed (policyOf (.person mona)) := by decide +kernel
example : TestsPassed (policyOf (.person oscar)) := by decide +kernel
example : TestsPassed (policyOf (.person owen)) := by decide +kernel
example : TestsPassed (policyOf (.person osa)) := by decide +kernel
example : TestsPassed (policyOf (.person ben)) := by decide +kernel
example : TestsPassed (policyOf (.person sam)) := by decide +kernel
example : TestsPassed (policyOf (.person mo)) := by decide +kernel
example : TestsPassed (policyOf (.person ada)) := by decide +kernel
example : TestsPassed (policyOf (.person nick)) := by decide +kernel
example : TestsPassed (policyOf (.person nate)) := by decide +kernel
example : TestsPassed (policyOf (.person zed)) := by decide +kernel
example : TestsPassed (policyOf (.person una)) := by decide +kernel
example : TestsPassed (policyOf (.person ivy)) := by decide +kernel
example : TestsPassed (policyOf (.person tom)) := by decide +kernel
example : TestsPassed (policyOf (.person tod)) := by decide +kernel
example : TestsPassed (policyOf (.person bo)) := by decide +kernel
example : TestsPassed (policyOf (.person bea)) := by decide +kernel
example : TestsPassed (policyOf (.person wes)) := by decide +kernel
example : TestsPassed (policyOf (.person wesForceOnly)) := by decide +kernel
example : TestsPassed (policyOf (.person moe)) := by decide +kernel
example : TestsPassed (policyOf (.person cid)) := by decide +kernel
example : TestsPassed (policyOf (.person dan)) := by decide +kernel
example : TestsPassed (policyOf (.person paul)) := by decide +kernel
example : TestsPassed (policyOf (.person cara)) := by decide +kernel
example : TestsPassed (policyOf (.person zoe)) := by decide +kernel
example : TestsPassed (policyOf (.fineToken miaReadToken)) := by decide +kernel
example : TestsPassed (policyOf (.fineToken miaPendingToken)) := by decide +kernel
example : TestsPassed (policyOf (.fineToken miaDeniedToken)) := by decide +kernel
example : TestsPassed (policyOf (.fineToken oscarToken)) := by decide +kernel
example : TestsPassed (policyOf (.classicToken miaClassic)) := by decide +kernel
example : TestsPassed (policyOf (.classicToken miaUnauthorised)) := by decide +kernel
example : TestsPassed (policyOf (.classicToken zedClassic)) := by decide +kernel
example : TestsPassed (policyOf (.classicToken zoeClassic)) := by decide +kernel
example : TestsPassed (policyOf (.classicToken oliviaClassic)) := by decide +kernel
example : TestsPassed (policyOf (.installation ciApp)) := by decide +kernel
example : TestsPassed (policyOf (.installation shipApp)) := by decide +kernel
example : TestsPassed (policyOf (.installation strayApp)) := by decide +kernel
example : TestsPassed (policyOf (.appUser ciApp oscar)) := by decide +kernel
example : TestsPassed (policyOf (.deployKey (.readOnly "acme/api"))) := by decide +kernel
example : TestsPassed (policyOf (.deployKey (.readOnly "zeta/vault"))) := by decide +kernel
example : TestsPassed (policyOf (.deployKey (.readWrite "acme/api"))) := by decide +kernel
example : TestsPassed (policyOf (.workflow apiWorkflow)) := by decide +kernel
example : TestsPassed (policyOf (.workflow apiForkWorkflow)) := by decide +kernel
example : TestsPassed (policyOf (.workflow hrForkWorkflow)) := by decide +kernel
example : TestsPassed (policyOf (.workflow siteForkWorkflow)) := by decide +kernel

-- Both records are tested: a person's policy tests each, and a deploy key's tests `org`.
example : (policyOf (.person olivia)).excludedRecords.eraseDups = ["org", "pull_request"] := by
  decide +kernel
example : (policyOf (.deployKey (.readOnly "acme/api"))).excludedRecords.eraseDups = ["org"] := by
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

/-! ### Rule 1: A personal repository's owner may do everything to it (Covered) -/

-- The account's own record names the account. Paul may change the visibility of `notes`,
-- and delete it.
example : may paul (onRepo "setVisibility") notes := by decide
example : (policyOf (.person paul)).AllowsOperation (onRepo "delete") (personQuery paul)
    (.remove (facts notes)) := by decide
-- Cara, a collaborator, may not.
example : ¬ may cara (onRepo "setVisibility") notes := by decide
example : ¬ (policyOf (.person cara)).AllowsOperation (onRepo "delete") (personQuery cara)
    (.remove (facts notes)) := by decide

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
example : may olivia (onOrg "inviteMember") acmeOrg := by decide
-- A member may do neither.
example : ¬ may mia (onRepo "manageAccess") api := by decide
example : ¬ may mia (onOrg "inviteMember") acmeOrg := by decide
-- Owning `acme` reaches nothing of `zeta`'s repository of the same short name.
example : ¬ may olivia (onRepo "manageAccess") zetaApi := by decide

/-! ### Rule 4: A member creates private or public repositories where allowed (Covered)

The repository to be created is the entity, as the sender writes it. The
organisation's settings are stored on the organisation, and the
application passes them as the record `org` of the account the new
repository names, so the sender cannot forge them or leave them out.
-/

/-- A new repository of `acme`, with a visibility, as the sender writes
it. -/
def newRepo (visibility : Value) : List (Key × Value) :=
  [ ("@repo", "acme/new"), ("@account", "acme"), ("@visibility", visibility),
    ("@archived", false) ]

/-- The message that creates a repository. -/
def creating : Query := act "create" "repository" []

/-- Whether a person may create a repository: the create check on the new
repository, passed with the record `org` of its organisation. -/
def mayCreate (person : Person) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsOperation creating (personQuery person)
    (.create (facts entity))

/-- `mayCreate` can be computed. -/
instance (person : Person) (entity : List (Key × Value)) :
    Decidable (mayCreate person entity) :=
  inferInstanceAs (Decidable (Policy.AllowsOperation _ _ _ _))

-- `acme` lets members create private repositories, and keeps public ones to owners.
example : mayCreate mia (newRepo "private" ++ acmeOrg) := by decide
example : ¬ mayCreate mia (newRepo "public" ++ acmeOrg) := by decide
example : mayCreate olivia (newRepo "public" ++ acmeOrg) := by decide
-- A field the sender writes into the entity is the entity's own, `@create_public`, and
-- is never read for the organisation's `@org.create_public`.
example : ¬ mayCreate mia
    (("@create_public", true) :: (newRepo "public" ++ acmeOrg)) := by decide
-- Nor can the message state the setting.
example : ¬ (policyOf (.person mia)).AllowsOperation
    (act "create" "repository" [("@org.create_public", true)]) (personQuery mia)
    (.create (facts (newRepo "public" ++ acmeOrg))) := by decide
-- Nick, without two-factor authentication, may not create.
example : ¬ mayCreate nick (newRepo "private" ++ acmeOrg) := by decide
-- Nor mia, without a single sign-on session, or from outside the IP allow list.
example : ¬ mayCreate mia
    (("%sso_active", false) :: ("%ip_allowed", false) :: (newRepo "private" ++ acmeOrg)) := by
  decide

/-! ### Rule 5: A member creates internal repositories only where allowed (Covered) -/

example : mayCreate mia (newRepo "internal" ++ acmeOrg) := by decide
-- `zeta` keeps internal repositories to owners.
example : ¬ mayCreate zed
    (("@repo", "zeta/new") :: ("@account", "zeta") :: ("@visibility", "internal") ::
      ("@archived", false) :: zetaOrg) := by decide

/-! ### Rule 6: A member creates a team only where the organisation allows it (Covered) -/

-- `acme` lets members create teams, and `zeta` does not.
example : may mia (onOrg "createTeam") acmeOrg := by decide
example : ¬ may zed (onOrg "createTeam") zetaOrg := by decide
-- An owner may, whatever the setting.
example : may zoe (onOrg "createTeam") zetaOrg := by decide

/-! ### Rule 7: Each other predefined organisation role allows what its column lists (Covered)

Billing manager, security manager, app manager, moderator and CI/CD admin.
Moderators and security managers hide comments in every repository, as
the table of predefined roles says; owners and moderators set interaction
limits.
-/

-- A billing manager may manage billing, and may not read a private repository.
example : may ben (onOrg "manageBilling") acmeOrg := by decide
example : ¬ mayRead ben hr := by decide
-- A security manager may read every repository, and may not push.
example : mayRead sam hr := by decide
example : ¬ may sam (onBranch "push" "feature/x") (unprotected ++ hr) := by decide
-- An app manager may manage app registrations, and may not install an app.
example : may ada (onOrg "manageApps") acmeOrg := by decide
example : ¬ may ada (onOrg "installApp") acmeOrg := by decide
-- A CI/CD admin manages Actions, and an app manager may not.
example : may cid (onOrg "manageActions") acmeOrg := by decide
example : ¬ may ada (onOrg "manageActions") acmeOrg := by decide
-- An owner has what each of these roles has.
example : may olivia (onOrg "manageActions") acmeOrg := by decide
example : may olivia (onOrg "manageSecurity") acmeOrg := by decide
-- Hiding comments, in a private repository too.
example : may mo (onRepo "hideComment") api := by decide
example : may sam (onRepo "hideComment") api := by decide
example : may olivia (onRepo "hideComment") api := by decide
example : ¬ may ben (onRepo "hideComment") site := by decide
example : ¬ may zed (onRepo "hideComment") site := by decide
-- Interaction limits.
example : may mo (onOrg "limitInteractions") acmeOrg := by decide
example : may olivia (onOrg "limitInteractions") acmeOrg := by decide
example : ¬ may mia (onOrg "limitInteractions") acmeOrg := by decide

/-! ### Rule 8: Owners and moderators block only people who are not members (Derived value)

The message names the organisation the block is for (`org`). The person to
be blocked is the entity, passed with that organisation as the record
`org`. The application works out `%org_member`: whether the person is a
member of the organisation the message names. That is whether a value is
in a list reached from the entity, the organisation's members. The
membership that lets its holder block gives an exclusion on
`%org_member: true` for its own organisation. A person's organisation and
the organisation acted in are two values the rule cannot compare
(`no_policy_compares_person_and_team_org`).
-/

-- Zed is not a member of `acme`: mo and olivia may block him, and unblock him.
example : may mo (userAction "blockUser" "acme") (personEntity zed "acme" ++ acmeOrg) := by
  decide
example : may olivia (userAction "unblockUser" "acme") (personEntity zed "acme" ++ acmeOrg) := by
  decide
-- Eli is a member: neither may block him.
example : ¬ may mo (userAction "blockUser" "acme") (personEntity eli "acme" ++ acmeOrg) := by
  decide
example : ¬ may olivia (userAction "blockUser" "acme") (personEntity eli "acme" ++ acmeOrg) := by
  decide
-- With `%org_member` left out, the exclusion still applies: a missing derived value
-- counts as met. So leaving it out does not let a member be blocked.
example : ¬ may mo (userAction "blockUser" "acme") (("@person", "zed") :: acmeOrg) := by decide
example : ¬ may olivia (userAction "blockUser" "acme") (("@person", "eli") :: acmeOrg) := by
  decide
-- Mo acts for `acme`. Naming `zeta` gives her nothing.
example : ¬ may mo (userAction "blockUser" "zeta") (personEntity eli "zeta" ++ zetaOrg) := by
  decide
-- A member who is not a moderator may not block anyone.
example : ¬ may mia (userAction "blockUser" "acme") (personEntity zed "acme" ++ acmeOrg) := by
  decide

/-! ### Rule 9: An outside collaborator reaches only the repositories given (Covered) -/

example : mayRead oscar api := by decide
-- Base permission does not reach them: a member reads `hr`, oscar does not.
example : mayRead mo hr := by decide
example : ¬ mayRead oscar hr := by decide
-- Nor does internal visibility.
example : ¬ mayRead oscar tools := by decide
-- An admin who is an outside collaborator does not get what the settings give members.
example : may osa (onRepo "manageAccess") vault := by decide
example : ¬ (policyOf (.person osa)).AllowsOperation (onRepo "delete") (personQuery osa)
    (.remove (facts vault)) := by decide

/-- The names of a list of repositories. -/
def ids (entities : List Query) : List (Option Value) := entities.map (· "@repo")

-- A list shows oscar the repository he is added to, and the public one. Each repository
-- it returns is checked as the load of that repository: with `onRepo "read"`, the
-- message that asks to load one repository, as `mayRead` is, and not with the message
-- that asked for the list.
example : ids ((policyOf (.person oscar)).visible (onRepo "read") (personQuery oscar)
      [facts api, facts hr, facts site, facts tools]) =
    ids [facts api, facts site] := by decide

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

example : may tara (onTeam "editTeam") (teamOf "acme/identity" acmeOrg) := by decide
-- Not another team, nor a team of `zeta` with the same short name.
example : ¬ may tara (onTeam "editTeam") (teamOf "acme/engineering" acmeOrg) := by decide
example : ¬ may tara (onTeam "editTeam") (teamOf "zeta/identity" zetaOrg) := by decide
-- A member of the team who is not its maintainer may not.
example : ¬ may eli (onTeam "editTeam") (teamOf "acme/identity" acmeOrg) := by decide

/-! ### Rule 15: A maintainer adds only members of the organisation; owners anyone (Derived value)

The message names the team (`team`). The person to be added is the
entity, passed with the team's organisation as the record `org`. The
application works out `%org_member`: whether the person is a member of the
organisation of the team the message names, a value in a list reached
from the entity. The maintainer's grant asks for `%org_member: true`, so
with the value left out it gives nothing. The two organisations cannot be
compared by the rule (`no_policy_compares_person_and_team_org`). An owner
may also invite someone who is not a member, who joins the organisation
and the team.
-/

-- Eli is a member of `acme`; zed is a member of `zeta` only.
example : may tara (addTo "acme/identity") (personEntity eli "acme" ++ acmeOrg) := by decide
example : ¬ may tara (addTo "acme/identity") (personEntity zed "acme" ++ acmeOrg) := by decide
-- With `%org_member` left out, the maintainer's grant gives nothing.
example : ¬ may tara (addTo "acme/identity") (("@person", "eli") :: acmeOrg) := by decide
-- Not to a team tara does not maintain.
example : ¬ may tara (addTo "acme/engineering") (personEntity eli "acme" ++ acmeOrg) := by
  decide
-- The owner may add zed, who is not a member.
example : may olivia (addTo "acme/identity") (personEntity zed "acme" ++ acmeOrg) := by decide

/-- **A person's organisation and a team's cannot be compared.** No policy
allows exactly the queries in which the organisation of the person to be
added, passed as a value, is the team's. This is why the application
passes `%org_member` (rules 8 and 15). -/
theorem no_policy_compares_person_and_team_org :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query "@person.org" = some value ∧ query "@org.account" = some value :=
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

/-! ### Rule 18: Every enterprise member may read every internal repository (Covered)

The enterprise is a field of the record `org` of the repository's
organisation. A membership follows the stored link from its organisation
to the enterprise, and names it.
-/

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
-- The fork is in tara's personal account, so the record `org` is passed with no fields: the
-- sources say a private fork inherits the upstream's team access, and say nothing of
-- whether the upstream organisation's two-factor rule, single sign-on or IP allow list
-- reach that access. Here they do not: the empty record has none of their fields, each is
-- absent, and an exclusion that tests it is not met. Nate, without two-factor
-- authentication, is refused on `api` and pushes to the fork; eli, with no session and
-- outside the list, likewise. Were the record `org` not passed at all, each of those
-- fields would be left out and the exclusions would apply: see the last section.
example : ¬ may nate (onBranch "push" "feature/x") (unprotected ++ api) := by decide
example : may nate (onBranch "push" "feature/x") (unprotected ++ apiFork) := by decide
example : ¬ may eli (onBranch "push" "feature/x")
    (("%sso_active", false) :: ("%ip_allowed", false) :: (unprotected ++ api)) := by decide
example : may eli (onBranch "push" "feature/x")
    (("%sso_active", false) :: ("%ip_allowed", false) :: (unprotected ++ apiFork)) := by decide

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
the organisation's repositories, public ones included, by their field
`@account`.
-/

-- Bo, blocked by `acme`, may still read `acme/site`, and may not fork it or comment.
example : mayRead bo site := by decide
example : ¬ may bo (onRepo "fork") site := by decide
example : ¬ may bo (onRepo "comment") site := by decide
example : ¬ may bo (onRepo "openIssue") site := by decide
-- Zed, not blocked, may.
example : may zed (onRepo "comment") site := by decide

/-! ### Rule 23: A block for a time ends when the time runs out (Derived value)

The application works out `%block_live`: whether the time now is before
the end of the actor's block by the repository's organisation. That
compares times (`no_policy_reads_expiry`). The block's exclusion asks for
`%block_live: true`, so with the value left out it still applies.
-/

example : ¬ may bea (onRepo "fork") (("%block_live", true) :: site) := by decide
example : may bea (onRepo "fork") (("%block_live", false) :: site) := by decide
-- Left out, the block holds.
example : ¬ may bea (onRepo "fork") site := by decide

/-! ### Rule 24: An interaction limit refuses those it covers (Derived value)

The application works out `%interaction_limited`: whether a limit is in
force on the public repository, and the actor falls under its type, and
`false` where no limit is in force. That reads the limit's duration, the
account's age and the actor's prior contributions (`no_policy_reads_expiry`,
`no_policy_checks_account_age`). Members of the organisation are never
covered, which the application's answer includes. The exclusion around
every policy asks for `%interaction_limited: true`, so with the value left
out it still applies.
-/

example : may zed (onRepo "comment") (("%interaction_limited", false) :: site) := by decide
example : ¬ may zed (onRepo "comment") (("%interaction_limited", true) :: site) := by decide
-- Left out, the limit holds.
example : ¬ (policyOf (.person zed)).AllowsEntity (onRepo "comment") (personQuery zed)
    (queryOf (("%ip_allowed", true) :: ("%sso_active", true) :: (site ++ passed))) := by
  decide

/-- **An account's age against a limit is not a fact a policy can see.** No
policy allows exactly the queries in which an account's age is below the
age a limit asks for, each a number (rule 24). -/
theorem no_policy_checks_account_age :
    ¬ ∃ policy : Policy, ∀ age limit : Nat,
        policy.Allows (queryOf [("@actor.account_age", .number age),
          ("@limit.age", .number limit)]) ↔ age < limit :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ## Organisation settings -/

/-! ### Rule 25: An admin deletes, changes visibility or invites only with leave (Covered) -/

/-- Whether a person may delete a repository. -/
def mayDelete (person : Person) (entity : List (Key × Value)) : Prop :=
  (policyOf (.person person)).AllowsOperation (onRepo "delete") (personQuery person)
    (.remove (facts entity))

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

The message names the account the transfer is to (`target_account`). The
application passes that account's settings for members creating private,
public and internal repositories as the record `target`, as they are
stored. The policy asks for both sides with `Policy.both`, under the same
two-factor and single sign-on exclusions as the rest of the person's
records.
-/

/-- A transfer to an account, which the message names. -/
def transferTo (account : Value) : Query :=
  act "transfer" "repository" [("target_account", account)]

/-- The record `target`: the settings of the account a transfer is to, for
members creating private and public repositories. -/
def target (createPrivate createPublic : Bool) : List (Key × Value) :=
  [("@target.create_private", .boolean createPrivate),
    ("@target.create_public", .boolean createPublic)]

-- Olivia owns `acme` and is a member of `zeta`, whose members may create repositories.
example : may olivia (transferTo "zeta") (target true true ++ api) := by decide
-- She is not a member of `omega`.
example : ¬ may olivia (transferTo "omega") (target true true ++ api) := by decide
-- A private repository needs the target's setting for private ones.
example : ¬ may olivia (transferTo "zeta") (target false true ++ api) := by decide
-- Ray is an admin of `api`, but `acme` keeps transfers to owners, and he is not in `zeta`.
example : ¬ may ray (transferTo "zeta") (target true true ++ api) := by decide
-- An admin through a team or through the base permission transfers as one given admin
-- directly.
example : may tom (transferTo "omega") (target true true ++ vault) := by decide
example : may tod (transferTo "omega") (target true true ++ vault) := by decide
example : may dan (transferTo "omega") (target true true ++ deltaRepo) := by decide
-- Nico owns `acme` without two-factor authentication: no transfer.
example : ¬ may nico (transferTo "zeta") (target true true ++ api) := by decide
-- Without a single sign-on session, olivia may not transfer.
example : ¬ may olivia (transferTo "zeta")
    (("%sso_active", false) :: (target true true ++ api)) := by decide

/-! ### Rule 27: Under required two-factor, a person without it reaches nothing (Covered) -/

example : ¬ mayRead nick hr := by decide
example : mayRead mo hr := by decide
-- A public repository is still open to him.
example : mayRead nick site := by decide
-- An owner without it reaches nothing of the organisation either.
example : ¬ mayRead nico api := by decide
-- Whether a person uses two-factor authentication is stored on their account, and is a
-- field of the actor's record. It is not how this request was signed in, so it is not a
-- system value. A message that writes it is not read: nick is still refused.
example : ¬ (policyOf (.person nick)).AllowsOperation
    (act "read" "repository" [("two_factor", true), ("@actor.two_factor", true)])
    (personQuery nick) (.load (facts hr)) := by decide

/-! ### Rule 28: Under enforced single sign-on, a member needs a live session (Derived value)

The application works out `%sso_active`: whether the person has a single
sign-on session for the organisation of the entity that began less than
24 hours ago, or the identity provider's own period. That compares times
(`no_policy_reads_expiry`). On a public repository of the organisation, a
member without a session may still read and fork. The exclusion asks for
`%sso_active: false`, so with the value left out it still applies.
-/

example : may mia (onRepo "read") (("%sso_active", true) :: api) := by decide
example : ¬ may mia (onRepo "read") (("%sso_active", false) :: api) := by decide
example : ¬ may olivia (onRepo "read") (("%sso_active", false) :: api) := by decide
example : may oscar (onRepo "read") (("%sso_active", false) :: api) := by decide
-- Left out, mia is refused as without a session. Oscar, an outside collaborator, is not
-- asked.
example : ¬ (policyOf (.person mia)).AllowsEntity (onRepo "read") (personQuery mia)
    (queryOf (("%ip_allowed", true) :: (api ++ passed))) := by decide
example : (policyOf (.person oscar)).AllowsEntity (onRepo "read") (personQuery oscar)
    (queryOf (("%ip_allowed", true) :: (api ++ passed))) := by decide
-- A public repository: mia reads it without a session, and may not comment.
example : may mia (onRepo "read") (("%sso_active", false) :: site) := by decide
example : ¬ may mia (onRepo "comment") (("%sso_active", false) :: site) := by decide
example : may zed (onRepo "comment") (("%sso_active", false) :: site) := by decide
-- An outside collaborator is not asked for a session, on a branch they are named to
-- push to either: owen pushes to `stable` without one. Wes, a member, is refused on
-- the branch he is named for.
example : may owen (onBranch "push" "stable")
    (("%sso_active", false) :: (stableRule ++ api)) := by decide
example : ¬ may wes (onBranch "push" "other")
    (("%sso_active", false) :: (starRule ++ api)) := by decide
-- The session is worked out by the application, never written by the sender. A message
-- that claims one is not read: mia is still refused.
example : ¬ may mia (act "read" "repository" [("sso_active", true), ("%sso_active", true)])
    (("%sso_active", false) :: api) := by decide

/-- **Expiry is not a fact a policy can see.** No policy allows exactly the
queries in which the time now is before an expiry, each a number: a token's
(rule 50), the end of a single sign-on session (rule 28), of a block (rule
23), or of an interaction limit (rule 24). -/
theorem no_policy_reads_expiry :
    ¬ ∃ policy : Policy, ∀ now expiresAt : Nat,
        policy.Allows (queryOf [("now", .number now), ("@actor.expires_at", .number expiresAt)]) ↔
          now < expiresAt :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ### Rule 29: Under an IP allow list, an address outside it is refused (Derived value)

The application works out `%ip_allowed`: whether the request's address is
in one of the ranges of the list of the entity's organisation. That
matches part of an address (`no_policy_matches_address_range`). The
exclusion asks for `@org.ip_list: true` and `%ip_allowed: false`, so with
the value left out it still applies. Then no actor passes
(`ip_list_refuses_everyone`).
-/

example : may olivia (onRepo "read") (("%ip_allowed", true) :: api) := by decide
example : ¬ may olivia (onRepo "read") (("%ip_allowed", false) :: api) := by decide
-- A public repository too, for someone signed in.
example : ¬ may olivia (onRepo "read") (("%ip_allowed", false) :: site) := by decide
-- Left out, the list holds.
example : ¬ (policyOf (.person olivia)).AllowsEntity (onRepo "read") (personQuery olivia)
    (queryOf (("%sso_active", true) :: (api ++ passed))) := by decide
-- `zeta` has no list, and the value is not asked for.
example : (policyOf (.person zed)).AllowsEntity (onRepo "read") (personQuery zed)
    (queryOf (vault ++ passed)) := by decide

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
example : ¬ forcePushSays (.person wesForceOnly) "other" [starRule] api := by decide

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
names the rule by its id, `@protection.rule`, and is held to write access,
and for an app to its repositories with contents write and a live token.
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
policy allows exactly the queries whose `@protection.rule` is the text
`*`, which is why an allowance names a rule by its id (rule 34). -/
theorem no_policy_asks_for_rule_star :
    ¬ ∃ policy : Policy, ∀ value : Value,
        policy.Allows (queryOf [("@protection.rule", value)]) ↔ value = star :=
  Policy.no_policy_asks_for_star "@protection.rule"

/-! ### Rule 35: With required reviews, changes come by an approved pull request (Derived value)

The application works out `%approvals`: whether the approving reviews from
people with write access, not dismissed as stale, are at least the number
the rule requires. That counts and compares (`no_policy_counts_approvals`).
The grant for a merge asks for `%approvals: true`, so with the value left
out it gives nothing.
-/

example : ¬ may eli (onBranch "push" "main") (mainRule ++ api) := by decide
example : may eli (onBranch "merge" "main") (reviews true true true ++ mainRule ++ api) := by
  decide
example : ¬ may eli (onBranch "merge" "main") (reviews false true true ++ mainRule ++ api) := by
  decide
-- Left out, the merge is refused.
example : ¬ may eli (onBranch "merge" "main")
    (("%last_push", true) :: ("%code_owners", true) :: (mainRule ++ api)) := by decide

/-- **Too few approvals is not a fact a policy can see.** No policy allows
exactly the queries in which the approvals given are fewer than the
approvals required, each a number (rules 35 and 45). -/
theorem no_policy_counts_approvals :
    ¬ ∃ policy : Policy, ∀ given required : Nat,
        policy.Allows (queryOf [("@pull_request.approvals", .number given),
          ("@protection.approvals_required", .number required)]) ↔ given < required :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ### Rule 36: The author of a pull request may not approve it (Covered)

Each person's policy excludes approving a pull request whose author is that
person (`author_never_approves`), and submitting a review of it that
approves (`author_never_reviews_approving`). The author is a field of the
record `pull_request`. The grant of an approval, and of a review that
approves, asks for it (`@pull_request.author: *`). So a check whose record
`pull_request` is passed with no author is refused: there the author is
absent, and the exclusion has nothing to test. A check that is not passed
the record at all is refused too, by the grant, and by the exclusion, as
the author is then left out and the pair that tests it counts as met.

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
-- A review that names no decision is given nothing.
example : ¬ may mia (onRepo "review") miaPullRequest := by decide
-- The record `pull_request` passed with no fields, as for a check about no pull request:
-- an approval asks for its author (`@pull_request.author: *`), so mia's approval is
-- refused, and so is anyone's. The record not passed at all is in the last section.
example : ¬ may mia (onRepo "approve") (mainRule ++ api) := by decide
example : ¬ may mia (onReview "approve") (mainRule ++ api) := by decide
example : ¬ may eli (onRepo "approve") (mainRule ++ api) := by decide

/-! ### Rule 37: The last push needs approval from someone else, if asked (Derived value)

The application works out `%last_push`: whether someone other than the
person who pushed last has approved since that push. The check is made at
the merge, whose actor is neither the pusher nor the approver. It needs
some approval, after the last push, by someone other than the pusher: an
"or" over other records, where the method joins answers only with "and",
and an order of two times. An exclusion at the approval on the last
pusher would refuse an approval GitHub allows: the pusher may approve, and
the approval does not count (`no_policy_compares_pusher_and_approver`).
The grant asks for `%last_push: true`, so with the value left out it gives
nothing.
-/

example : may eli (onBranch "merge" "main") (reviews true true true ++ mainRule ++ api) := by
  decide
example : ¬ may eli (onBranch "merge" "main") (reviews true false true ++ mainRule ++ api) := by
  decide

/-- **The last pusher and the approver cannot be compared.** No policy
allows exactly the queries in which the person who approved is the person
who pushed last (rule 37). -/
theorem no_policy_compares_pusher_and_approver :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query "@pull_request.last_pusher" = some value ∧
            query "@review.approver" = some value :=
  Policy.no_policy_relates_two_keys (by decide)

/-! ### Rule 38: A code owner must approve a change to their files, if asked (Derived value)

The application works out `%code_owners`: whether each changed file whose
path matches a line of the `CODEOWNERS` file of the base branch, the last
matching line winning, has an approval from one of that line's owners.
That matches paths against patterns (`no_policy_matches_code_owner_path`).
-/

example : may eli (onBranch "merge" "main") (reviews true true true ++ mainRule ++ api) := by
  decide
example : ¬ may eli (onBranch "merge" "main") (reviews true true false ++ mainRule ++ api) := by
  decide

/-- **A code owners path is not something a policy can ask for.** No policy
allows exactly the changed paths under `docs/` (rule 38). -/
theorem no_policy_matches_code_owner_path :
    ¬ ∃ policy : Policy, ∀ path : String,
        policy.Allows (queryOf [("path", .text path)]) ↔ "docs/".toList <+: path.toList :=
  Policy.no_policy_tests_prefix "path" (by decide)

/-! ### Rule 39: An admin who requests changes must approve before a merge (Derived value)

The application works out `%admin_changes`: whether every person with
admin permissions whose latest review requests changes has since
approved. That relates each review to the later ones by time
(`no_policy_reads_expiry` for the order of two times).
-/

example : may eli (onBranch "merge" "main")
    (("%admin_changes", true) :: (reviews true true true ++ mainRule ++ api)) := by decide
example : ¬ may eli (onBranch "merge" "main")
    (("%admin_changes", false) :: (reviews true true true ++ mainRule ++ api)) := by decide

/-! ### Rule 40: An admin bypasses a branch rule unless the rule forbids it (Covered) -/

-- Ray, an admin, merges into `main` without approvals.
example : may ray (onBranch "merge" "main") (reviews false false false ++ mainRule ++ api) := by
  decide
-- `strict` does not let admins bypass it.
example : ¬ may ray (onBranch "merge" "strict")
    (reviews false true true ++ strictRule ++ api) := by decide
example : ¬ may ray (onBranch "push" "strict") (strictRule ++ api) := by decide
-- A writer has no bypass on `main`.
example : ¬ may eli (onBranch "merge" "main") (reviews false true true ++ mainRule ++ api) := by
  decide

/-! ### Rule 41: A rule or ruleset applies to each branch its pattern matches (Derived value)

The action is asked once for each branch protection rule and each ruleset
of the repository, each passed as the record `protection` in a question of
its own (`eachSays`). The application works out `%applies` for each: `true`
when the record's `fnmatch` pattern fits the branch the message names and,
for a protection rule, it is the one of highest priority among those that
fit (rule 42). It is about the data, and is not the answer about access.
A record that does not apply restricts nothing: the write grant takes any
move with `%applies: false`. Every pattern that reads a record asks for
`%applies: true`, so a question whose `%applies` is left out is refused.
Matching part of a name is not something a policy can do
(`no_policy_matches_branch_pattern`). A repository with no rule and no
ruleset is asked about once, as `unprotected`.
-/

-- `release/1.0` fits rule 18's pattern `release/*`, which restricts pushes: eli is
-- refused. The same push with `%applies: false`, as the application would work it out for
-- a branch the pattern does not fit, goes ahead.
example : ¬ may eli (onBranch "push" "release/1.0") (releaseRule ++ api) := by decide
example : may eli (onBranch "push" "release/1.0") (misses releaseRecord ++ api) := by decide
-- Left out, the push is refused.
example : ¬ may eli (onBranch "push" "release/1.0") (releaseRecord ++ api) := by decide
-- A ruleset likewise: `rs1` restricts updates to `deploy`, and mia is not on its bypass
-- list.
example : ¬ may mia (onBranch "push" "deploy") (rulesetOne ++ api) := by decide
example : may mia (onBranch "push" "deploy") (misses rulesetOneRecord ++ api) := by decide
example : ¬ may mia (onBranch "push" "deploy") (rulesetOneRecord ++ api) := by decide
-- Every record of the repository is asked about: neither applies to `feature/x`.
example : eachSays (.person eli) (onBranch "push" "feature/x")
    [misses releaseRecord, misses rulesetOneRecord] api := by decide
example : ¬ eachSays (.person eli) (onBranch "push" "release/1.0")
    [releaseRule, misses rulesetOneRecord] api := by decide
-- A repository with no rule and no ruleset.
example : may eli (onBranch "push" "feature/x") (unprotected ++ api) := by decide

/-- **A branch name pattern is not something a policy can ask for.** No
policy allows exactly the branches whose name starts with `release/`
(rule 41). -/
theorem no_policy_matches_branch_pattern :
    ¬ ∃ policy : Policy, ∀ branch : String,
        policy.Allows (queryOf [("branch", .text branch)]) ↔
          "release/".toList <+: branch.toList :=
  Policy.no_policy_tests_prefix "branch" (by decide)

/-! ### Rule 42: Of the protection rules on a branch, only the one of highest priority applies
(Derived value)

A rule that names the branch exactly comes first; among rules with special
characters, the one created first. The application works this into
`%applies`: of the protection rules whose pattern fits the branch, only
that one has `true`. That compares names and orders creation times
(`no_policy_orders_rules`).
-/

-- `dev` fits rule 12, for `dev`, and rule 19, for `*`, which restricts pushes. Rule 12
-- names the branch exactly and comes first: mia pushes.
example : eachSays (.person mia) (onBranch "push" "dev") [devRule, misses starRecord] api := by
  decide
-- The same push, with rule 19 the one that applies: mia is refused.
example : ¬ eachSays (.person mia) (onBranch "push" "dev") [misses devRecord, starRule] api := by
  decide
-- Left out for rule 19, the push is refused.
example : ¬ eachSays (.person mia) (onBranch "push" "dev") [devRule, starRecord] api := by
  decide

/-- **The order rules were made in is not a fact a policy can see.** No
policy allows exactly the queries in which one rule was created before
another, each time a number (rule 42). -/
theorem no_policy_orders_rules :
    ¬ ∃ policy : Policy, ∀ first second : Nat,
        policy.Allows (queryOf [("@protection.created", .number first),
          ("@other.created", .number second)]) ↔ first < second :=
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

/-! ### Rule 45: A ruleset requiring a pull request asks for its approvals (Derived value)

As rule 35: the application works out `%approvals` for the ruleset's
number (`no_policy_counts_approvals`). Each ruleset asked about has its
own value, in its own question.
-/

example : may mia (onBranch "merge" "x") (("%approvals", true) :: (rsReview ++ api)) := by decide
example : ¬ may mia (onBranch "merge" "x") (("%approvals", false) :: (rsReview ++ api)) := by
  decide
-- Left out, the merge is refused.
example : ¬ may mia (onBranch "merge" "x") (rsReview ++ api) := by decide

/-! ### Rule 46: Every ruleset that targets a branch applies, each asked alone (Covered)

`deploy` is targeted by `rs1`, whose bypass list names kim's team, and by
`rs2`, whose bypass list is empty. Each is asked about on its own, with
the repository's protection rules, and the push goes ahead only when every
answer is yes. A repository with no rule and no ruleset is asked about
once, as `unprotected`.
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
-- Each question carries its own derived values: a merge where `rs4`'s approvals are met
-- and `main`'s are not is refused.
example : ¬ eachSays (.person eli) (onBranch "merge" "main")
    [("%approvals", true) :: rsReview, reviews false true true ++ mainRule] api := by decide
example : eachSays (.person eli) (onBranch "merge" "main")
    [("%approvals", true) :: rsReview, reviews true true true ++ mainRule] api := by decide
-- No questions at all is a refusal: a repository with no record is `unprotected`.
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

The approval is stored on the token's record, and passed as a field of the
actor's record, `@actor.token_approval`. It is not a system value. It is a
positive condition of the token's grant: only an approved token, or
one of an organisation that needs no approval, passes.
-/

-- `acme` requires approval: mia's pending token may not read `api`, and may read `site`.
set_option maxRecDepth 16384 in
example : ¬ actorMay (.fineToken miaPendingToken) (onRepo "read") api := by decide
example : actorMay (.fineToken miaPendingToken) (onRepo "read") site := by decide
-- A denied request passes no more than a pending one.
example : ¬ actorMay (.fineToken miaDeniedToken) (onRepo "read") api := by decide
-- `zeta` blocks classic tokens: zed reads `vault`, his classic token does not.
example : mayRead zed vault := by decide
example : ¬ actorMay (.classicToken zedClassic) (onRepo "read") vault := by decide
-- The block reaches the organisation and its teams too. Zoe, an owner of `zeta`, invites
-- a member, and her classic token with `admin:org` does not. Olivia's does in `acme`,
-- which allows classic tokens.
example : may zoe (onOrg "inviteMember") zetaOrg := by decide
example : ¬ actorMay (.classicToken zoeClassic) (onOrg "inviteMember") zetaOrg := by decide
example : ¬ actorMay (.classicToken zoeClassic) (onTeam "editTeam")
    (teamOf "zeta/vaultAdmins" zetaOrg) := by decide
example : actorMay (.classicToken oliviaClassic) (onOrg "inviteMember") acmeOrg := by decide
-- Olivia's token with `admin:org` neither deletes `api` nor pushes to it. `kind` is the
-- kind of entity the store loads or writes, so a message that names `organisation` is
-- never checked against a repository: that is the one thing about the message the
-- analysis rests on.
example : ¬ actorMay (.classicToken oliviaClassic) (onRepo "delete") api := by decide
example : ¬ actorMay (.classicToken oliviaClassic) (onBranch "push" "x") (unprotected ++ api) :=
  by decide

/-! ### Rule 50: A token past its expiry is no longer used (Derived value)

The application works out `%token_live`: whether the time now is before
the token's expiry date. For a `GITHUB_TOKEN` that is the end of its job,
or its maximum lifetime. That compares times (`no_policy_reads_expiry`).
The token's grants ask for `%token_live: true`, so with the value left out
they give nothing.
-/

example : actorMay (.fineToken miaReadToken) (onRepo "read") (("%token_live", true) :: api) := by
  decide
example : ¬ actorMay (.fineToken miaReadToken) (onRepo "read")
    (("%token_live", false) :: api) := by decide
example : ¬ actorMay (.workflow apiWorkflow) (onBranch "push" "feature/x")
    (("%token_live", false) :: (unprotected ++ api)) := by decide
-- Left out, the token reads nothing.
example : ¬ (policyOf (.fineToken miaReadToken)).AllowsEntity (onRepo "read")
    (actorQuery (.fineToken miaReadToken))
    (queryOf (("%ip_allowed", true) :: ("%lifetime_ok", true) :: (api ++ passed))) := by
  decide

/-! ### Rule 51: A token whose lifetime breaks the maximum is blocked (Derived value)

The application works out `%lifetime_ok`: whether the token's lifetime is
within the maximum the entity's organisation sets, and `true` for a token
whose owner is not a member of it. That compares numbers
(`no_policy_checks_lifetime`). The token's grants ask for `true`.
-/

example : actorMay (.fineToken miaReadToken) (onRepo "read") (("%lifetime_ok", true) :: api) :=
  by decide
example : ¬ actorMay (.fineToken miaReadToken) (onRepo "read")
    (("%lifetime_ok", false) :: api) := by decide
-- Left out, the grant does not match.
example : ¬ (policyOf (.fineToken miaReadToken)).AllowsEntity (onRepo "read")
    (actorQuery (.fineToken miaReadToken))
    (queryOf (("%ip_allowed", true) :: ("%token_live", true) :: (api ++ passed))) := by
  decide

/-- **A lifetime within a limit is not a fact a policy can see.** No policy
allows exactly the queries in which the organisation's maximum lifetime is
below a token's lifetime, each a number (rule 51). -/
theorem no_policy_checks_lifetime :
    ¬ ∃ policy : Policy, ∀ maximum lifetime : Nat,
        policy.Allows (queryOf [("@org.max_lifetime", .number maximum),
          ("@actor.lifetime", .number lifetime)]) ↔ maximum < lifetime :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ### Rule 52: A classic token reaches a single sign-on organisation once authorised (Covered)

The authorisation stays until it is revoked, so the token needs no web
session: its owner's policy is built without the single sign-on
exclusion. Without it, the token may only read and fork the
organisation's public repositories.
-/

example : actorMay (.classicToken miaClassic) (onRepo "read") api := by decide
example : actorMay (.classicToken miaClassic) (onRepo "read") (("%sso_active", false) :: api) :=
  by decide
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
example : ¬ actorMay (.installation shipApp) (onBranch "push" "stable")
    (("%token_live", false) :: (stableRule ++ api)) := by decide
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

Whether a pull request from a fork started the run is stored on the run
the token is made for, and the builder reads it from the token's record.
The setting that sends write tokens to such workflows is the repository's
field `@fork_write_tokens`, available to private repositories only.
-/

-- The same workflow in `acme/api`: from a push it may push, from a fork's pull request
-- it may not, and it may still read.
example : actorMay (.workflow apiWorkflow) (onBranch "push" "feature/x")
    (unprotected ++ api) := by decide
example : ¬ actorMay (.workflow apiForkWorkflow) (onBranch "push" "feature/x")
    (unprotected ++ api) := by decide
example : actorMay (.workflow apiForkWorkflow) (onRepo "read") api := by decide
-- `hr`, private, sends write tokens to workflows from forks.
example : actorMay (.workflow hrForkWorkflow) (onBranch "push" "feature/x")
    (unprotected ++ hr) := by decide
-- `site` is public, and its workflows from forks get no write.
example : ¬ actorMay (.workflow siteForkWorkflow) (onBranch "push" "feature/x")
    (unprotected ++ site) := by decide
-- The message cannot say otherwise: a `trigger` the sender writes is read by no policy.
example : ¬ actorMay (.workflow apiForkWorkflow)
    (act "push" "repository" [("branch", "feature/x"), ("trigger", "push")])
    (unprotected ++ api) := by decide

/-! ## A missing field, and a record left out

A field that a record which was passed does not have is absent. It is not
left out: a pair of an exclusion that tests it is not met, so the
exclusion keeps nothing out. The same holds of a field of the entity
itself and of a field of the actor's record, which are never left out. So
the application passes each record with a value for each field an
exclusion tests. Each example below takes one such field out of a check
that is refused, with the record still passed (`passed` says so), and the
request goes through.

A record that is not passed at all is left out. A pair of an exclusion
that tests one of its fields counts as met, and the exclusion applies
wherever the rest of its pattern matches. So leaving out a record never
lets a request through (`Policy.AllowsEntity.supply_record`). The second
part of this section shows it for `org` and for `pull_request`, beside the
same entity passed the record with no fields.

Two grants also ask for a field with a value. An approval asks for
`@pull_request.author` (rule 36), and the grants of a membership or a team
ask for `@org.account`. Where that field is missing, those grants give
nothing.
-/

/-- An entity's facts with one field taken out. -/
def without (key : Key) (entity : List (Key × Value)) : List (Key × Value) :=
  entity.filter fun pair => pair.1 != key

/-! ### A field missing from a record that is passed -/

-- `@org.ip_list`: olivia, outside the list, reads `api`.
example : may olivia (onRepo "read") (("%ip_allowed", false) :: without "@org.ip_list" api) := by
  decide
-- The field is absent, and not left out: the record `org` was passed.
example : leftOut (gather (onRepo "read") (personQuery olivia)
    (facts (("%ip_allowed", false) :: without "@org.ip_list" api))) "@org.ip_list" = false := by
  decide
-- `@org.private_forking`: olivia forks `api`.
example : may olivia (onRepo "fork") (without "@org.private_forking" api) := by decide
-- `@visibility`, a field of the repository itself: likewise.
example : may olivia (onRepo "fork") (without "@visibility" api) := by decide
-- `@archived`: olivia pushes to `legacy`.
example : may olivia (onBranch "push" "feature/x") (unprotected ++ without "@archived" legacy) :=
  by decide
-- `@org.sso`: mia, with no session, reads `api`.
example : may mia (onRepo "read") (("%sso_active", false) :: without "@org.sso" api) := by decide
-- `@org.two_factor_rule`: nick, without two-factor authentication, reads `hr`.
example : mayRead nick (without "@org.two_factor_rule" hr) := by decide
-- `@actor.two_factor`, missing from the actor's record, which is never left out: likewise.
example : (policyOf (.person nick)).AllowsOperation (onRepo "read")
    (queryOf [("@actor.user", "nick")]) (.load (facts hr)) := by decide
-- `@org.deploy_keys`: a key reads `vault`, where `zeta` disables deploy keys.
example : actorMay (.deployKey (.readOnly "zeta/vault")) (onRepo "read")
    (without "@org.deploy_keys" vault) := by decide
-- `@org.classic_tokens`: zed's classic token reads `vault`.
example : actorMay (.classicToken zedClassic) (onRepo "read")
    (without "@org.classic_tokens" vault) := by decide
-- `@org.fine_tokens`: were `acme` to block fine-grained tokens, mia's would not read
-- `api`; with the field missing, it does.
example : ¬ actorMay (.fineToken miaReadToken) (onRepo "read")
    (("@org.fine_tokens", false) :: api) := by decide
example : actorMay (.fineToken miaReadToken) (onRepo "read")
    (without "@org.fine_tokens" api) := by decide
-- `@account`, a field of the repository itself: bo, blocked by `acme`, forks `site`.
example : may bo (onRepo "fork") (without "@account" site) := by decide

-- `@org.account` missing where a membership or a team gives the grant: refused, as the
-- grant asks for it.
example : ¬ may olivia (onRepo "read") (without "@org.account" api) := by decide
example : ¬ may eli (onBranch "push" "feature/x") (unprotected ++ without "@org.account" tools) :=
  by decide

/-! ### A record that is not passed -/

/-- The facts of an entity for a check that is not passed the record
`record`, one of those of `passed`. They hold neither the key that would
say the record was passed nor any field of it, as the core writes neither
for a record it is not passed. -/
def unpassed (record : String) (entity : List (Key × Value)) : Query :=
  queryOf ((entity.filter fun pair => recordOf pair.1 != some record) ++ passing ++
    passed.filter fun mark => recordOf mark.1 != some record)

-- `oscarPullRequest` names its author. With the record not passed, the author goes with
-- the key that says the record was passed, and the other record is still passed.
example : unpassed "pull_request" oscarPullRequest "@pull_request.author" = none ∧
    unpassed "pull_request" oscarPullRequest "@pull_request." = none ∧
    unpassed "pull_request" oscarPullRequest "@org." = some (.boolean true) := by decide

-- Cara reads `paul/notes`, a repository of a personal account, from an address outside
-- an IP allow list. With the record `org` passed with no fields, as the application
-- passes it, `@org.ip_list` is absent, the exclusion is not met, and she reads it.
example : mayRead cara (("%ip_allowed", false) :: notes) := by decide
-- With the record not passed, `@org.ip_list` is left out, the pair counts as met, and the
-- exclusion applies on `%ip_allowed: false`: she is refused.
example : leftOut (gather (onRepo "read") (personQuery cara)
    (unpassed "org" (("%ip_allowed", false) :: notes))) "@org.ip_list" = true := by decide
example : ¬ (policyOf (.person cara)).AllowsOperation (onRepo "read") (personQuery cara)
    (.load (unpassed "org" (("%ip_allowed", false) :: notes))) := by decide
-- The exclusion applies only where the rest of its pattern matches: from an address the
-- application allows, she reads it with the record not passed.
example : (policyOf (.person cara)).AllowsOperation (onRepo "read") (personQuery cara)
    (.load (unpassed "org" notes)) := by decide

-- The fork of rule 20. Passed the record `org` with no fields, nate pushes to it. Not
-- passed the record, `@org.two_factor_rule` is left out, the two-factor exclusion
-- applies, and he is refused.
example : leftOut (gather (onBranch "push" "feature/x") (personQuery nate)
    (facts (unprotected ++ apiFork))) "@org.two_factor_rule" = false := by decide
example : may nate (onBranch "push" "feature/x") (unprotected ++ apiFork) := by decide
example : leftOut (gather (onBranch "push" "feature/x") (personQuery nate)
    (unpassed "org" (unprotected ++ apiFork))) "@org.two_factor_rule" = true := by decide
example : ¬ (policyOf (.person nate)).AllowsEntity (onBranch "push" "feature/x")
    (personQuery nate) (unpassed "org" (unprotected ++ apiFork)) := by decide
-- The same, as an implementation checks it from what is passed: no record `org`.
example : (policyOf (.person nate)).check (onBranch "push" "feature/x") []
    [("user", "nate"), ("two_factor", false)] forkFields
    [("pull_request", []), ("protection", [("protected", "no")])] passingValues =
    .ok false := by decide

-- The record `pull_request` not passed: eli's approval is refused. The author is left
-- out, so the pair of each person's exclusion that tests it counts as met.
example : leftOut (gather (onRepo "approve") (personQuery eli)
    (unpassed "pull_request" (mainRule ++ api))) "@pull_request.author" = true := by decide
example : ¬ (policyOf (.person eli)).AllowsEntity (onRepo "approve") (personQuery eli)
    (unpassed "pull_request" (mainRule ++ api)) := by decide
-- The exclusion refuses it on its own. A grant of every approval, under eli's own
-- exclusions, allows his approval when the record is passed with no fields, and refuses
-- it when the record is not passed.
example : ((Policy.grant [[("cmd", "approve")]]).excluding (personExclusions eli)).AllowsEntity
    (onRepo "approve") (personQuery eli) (facts (mainRule ++ api)) := by decide
example : ¬ ((Policy.grant [[("cmd", "approve")]]).excluding (personExclusions eli)).AllowsEntity
    (onRepo "approve") (personQuery eli) (unpassed "pull_request" (mainRule ++ api)) := by
  decide

end SenecaAccess.Coverage.GitHub
