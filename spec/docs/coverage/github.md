# Coverage: the permission model of GitHub

The access rule is tried on GitHub's permission model: repositories of
personal accounts and of organisations, roles, teams, visibility,
moderation, branch protection and rulesets, organisation settings, and
tokens, keys and apps. Of 57 rules, 42 are covered: 74%. With derived
values, 57 of 57: 100%.

The classes, and what the application may do before the rule is asked,
are set out in [the method](README.md).

## Scope

In:

- Repositories of a personal account: the owner and collaborators.
- Organisations: the predefined roles (owner, member, moderator, billing
  manager, security manager, GitHub App manager, CI/CD admin), outside
  collaborators, the base permission, teams and their nesting, team
  maintainers, and the repository roles read, triage, moderate, write,
  maintain and admin, with custom repository roles.
- Visibility (public, private, internal), forks of private and internal
  repositories, and archived repositories.
- Moderation: hiding comments, blocking a user from an organisation, and
  interaction limits.
- Branch protection rules and rulesets, as far as they say who may push,
  merge, approve, force push or delete a branch, and whether a change must
  come by a pull request.
- The organisation settings for creating, deleting, transferring and
  changing the visibility of repositories, creating teams, inviting outside
  collaborators, forking private and internal repositories, deploy keys,
  two-factor authentication, SAML single sign-on and an IP allow list.
- Fine-grained and classic personal access tokens, the organisation's
  policy for them, GitHub App installation and user access tokens, deploy
  keys, and the `GITHUB_TOKEN` of a workflow.
- Enterprise accounts, as one rule: an enterprise's enforced base
  permission (none, read, write or admin) overrides the organisation's.
  The other enterprise policies are not modelled here.

Left out:

- Billing, plans, plan limits and rate limits: which plan offers protected
  branches, rulesets, custom roles or IP allow lists, how many people may
  be invited in a day, how many tokens a person may make, the number of
  open pull requests a user without write access may have. None of these
  is about who may do what.
- What a screen shows: which teams are visible, who appears in a mention.
- Security features (Dependabot, code scanning, secret scanning, security
  advisories), Actions secrets and runners, Packages, Codespaces, Pages,
  Copilot, and most of Discussions. Their rows in the role tables are
  decided as the rows that are kept.
- Custom organisation roles and the all-repository roles. Each is a role
  table applied to every repository of the organisation, as the base
  permission is.
- Requirements on commits rather than on people: status checks, signed
  commits, linear history, merge queues, deployments, resolved
  conversations, push rulesets on file paths and sizes, and rules on commit
  metadata. Each would be a fact worked out about the commits.
- Who may create a deploy key: here the organisation's setting is shown
  only as it disables the keys there are.
- What a transfer or a block does to existing things: issues, forks,
  stars, invitations and collaborators. What happens after the fact:
  forks deleted when access is removed, an outside collaborator removed
  for lacking two-factor authentication, a person reinstated.
- Hiding comments on repositories a person may write to, which every role
  with write access has. Only the rows for every repository are kept.
- OAuth apps, which are decided as classic tokens are.
- The `pull_request_target` event, whose `GITHUB_TOKEN` has write access
  even from a fork.
- A bypass "for pull requests only", and the "bypass branch protections"
  permission of a custom role.

Readings taken where the pages leave a choice:

- **An admin and a locked branch.** "About protected branches" says a
  locked branch is read-only, and that by default a rule's restrictions do
  not apply to people with admin permissions; the setting that stops this
  is listed after the lock. Here the bypass covers the lock: ray, an
  admin, may push to `frozen`, which is locked and lets admins bypass it.
  An admin's bypass covers pushes and merges; force pushes and deletions
  follow the rule's own settings, since the page says force pushes, once
  allowed, are for "everyone with at least write permissions ...,
  including those with admin permissions".
- **A force push is a push too.** "About protected branches" says
  "Enabling force pushes will not override any other branch protection
  rules", and "Available rules for rulesets" says the same of a ruleset's
  other rules. Here a force push is asked about twice, as a push and as a
  force push, of every record of the repository, and goes ahead only when
  every answer is yes (`forcePushSays`). The patterns for a force push say
  only that the rules let force pushes through. Mia may not force push to
  a branch whose rule allows force pushes for everyone and restricts
  pushes to named people.
- **An approval that counts, and a review.** The repository roles table
  gives every role "Submit reviews on pull requests", and write and above
  "Approve or request changes to a pull request with required reviews".
  "Approving a pull request with required reviews" shows the approvals of
  other reviewers apart, as ones that "do not affect whether the pull
  request can be merged". Here `approve` is the approval that counts, and
  `review` is submitting a review, with what it decides passed as
  `decision`. Oscar, with read, may submit a review that approves, and
  gives no approval that counts.
- **Admins are "always able to push to a protected branch".** The same
  page says so in the part on restricting who may push. Here that is read
  as admins being among those a restriction on pushes lets push, under the
  rule's other conditions. Where the rule requires reviews and admins may
  not bypass it, as on `strict`, ray is refused; on `pinned`, which
  restricts pushes, requires no reviews and lets no admin bypass it, ray
  pushes.
- **Maintain and protected branches.** The repository roles table gives
  maintain the row "Push to protected branches". The protected branches
  page names only admins and the bypass permission as passing a rule. Here
  the protected branches page is followed: eli, with maintain on
  `acme/tools`, is refused on its `stable`.
- **Moderators hide comments in every repository.** "Roles in an
  organization" says moderators hide comments in public repositories of
  the organisation; the table of predefined roles gives them "Hide
  comments on all commits, pull requests, and issues". Here the table is
  followed: mo hides a comment in the private `acme/api`.
- **Outside collaborators and the settings for admins.** The settings for
  deleting, transferring, changing visibility and inviting are worded for
  members with admin access. Here an outside collaborator with admin does
  not get those actions.
- **Tokens and single sign-on.** The pages read say that a classic token
  must be authorised and then stays authorised until it is revoked. Here
  no token is asked for a web session: the owner's policy is built
  without the single sign-on exclusion for a classic token, a
  fine-grained token and an app's user access token alike.
- **The maximum lifetime of tokens.** "Setting a personal access token
  policy" blocks a token whose lifetime breaks the maximum only if it
  belongs to a member of the organisation. Here `%lifetime_ok` folds that
  in: the application answers `true` for a token whose owner is not a
  member.

Readings the documentation read does not settle:

- **A deploy key with write access.** "Managing deploy keys" says it "can
  perform the same actions as an organization member with admin access".
  Here it reads, and makes every move on a branch that admin makes,
  passing a branch rule and a ruleset as admin would, including a ruleset
  whose bypass list has the admin role and a rule such as `pinned`. The
  list of who may be on a bypass list does not name deploy keys.
- **A parent team on a bypass list.** Here a team's place on a bypass list
  does not reach its child teams; the pages read say nothing either way.
- **A role on a bypass list and the roles above it.** Here a bypass list
  that has the write role also lets maintain and admin through, and one
  that has maintain lets admin through.
- **How single sign-on treats a fine-grained token.** No page read says;
  the reading above is taken.
- **A private fork in a personal account.** The pages read say a private
  fork inherits its upstream's permissions, and say nothing of whether the
  upstream organisation's two-factor rule, single sign-on or IP allow list
  reach access given that way. Here they do not: the fork is passed the
  record `org` with no fields (see [The facts](#the-facts)).

## Sources

| Page | Used for |
| ---- | -------- |
| [Permission levels for a personal account repository](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/repository-access-and-collaboration/permission-levels-for-a-personal-account-repository) | Rules 1, 2 |
| [Roles in an organization](https://docs.github.com/en/organizations/managing-peoples-access-to-your-organization-with-roles/roles-in-an-organization) | Rules 3, 7 to 9 |
| [Permissions of predefined organization roles](https://docs.github.com/en/organizations/managing-peoples-access-to-your-organization-with-roles/permissions-of-predefined-organization-roles) | Rules 3, 4, 6 to 8 |
| [Repository roles for an organization](https://docs.github.com/en/organizations/managing-user-access-to-your-organizations-repositories/managing-repository-roles/repository-roles-for-an-organization) | Rules 3, 11, 21, 25, 34, 35, 40, and the role table |
| [Setting base permissions for an organization](https://docs.github.com/en/organizations/managing-user-access-to-your-organizations-repositories/managing-repository-roles/setting-base-permissions-for-an-organization) | Rules 9, 10, 18, 30 |
| [About custom repository roles](https://docs.github.com/en/enterprise-cloud@latest/organizations/managing-user-access-to-your-organizations-repositories/managing-repository-roles/about-custom-repository-roles) | Rules 12, 16 |
| [About organization teams](https://docs.github.com/en/organizations/organizing-members-into-teams/about-teams) | Rules 9, 13 |
| [Assigning the team maintainer role to a team member](https://docs.github.com/en/organizations/organizing-members-into-teams/assigning-the-team-maintainer-role-to-a-team-member) | Rules 14, 15 |
| [About repositories](https://docs.github.com/en/repositories/creating-and-managing-repositories/about-repositories) | Rules 3, 17 |
| [About repositories, Enterprise Cloud](https://docs.github.com/en/enterprise-cloud@latest/repositories/creating-and-managing-repositories/about-repositories) | Rule 18 |
| [Setting repository visibility](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/managing-repository-settings/setting-repository-visibility) | Rules 17, 25 |
| [Forks](https://docs.github.com/en/pull-requests/reference/forks) | Rules 19, 20 |
| [Managing the forking policy for your organization](https://docs.github.com/en/organizations/managing-organization-settings/managing-the-forking-policy-for-your-organization) | Rule 19 |
| [Archiving repositories](https://docs.github.com/en/repositories/archiving-a-github-repository/archiving-repositories) | Rule 21 |
| [Restricting repository creation in your organization](https://docs.github.com/en/organizations/managing-organization-settings/restricting-repository-creation-in-your-organization) | Rule 4 |
| [Setting permissions for deleting or transferring repositories](https://docs.github.com/en/organizations/managing-organization-settings/setting-permissions-for-deleting-or-transferring-repositories) | Rules 9, 25, 26 |
| [Restricting repository visibility changes in your organization](https://docs.github.com/en/organizations/managing-organization-settings/restricting-repository-visibility-changes-in-your-organization) | Rule 25 |
| [Setting permissions for adding outside collaborators](https://docs.github.com/en/enterprise-cloud@latest/organizations/managing-organization-settings/setting-permissions-for-adding-outside-collaborators) | Rule 25 |
| [Transferring a repository](https://docs.github.com/en/repositories/creating-and-managing-repositories/transferring-a-repository) | Rule 26 |
| [Requiring two-factor authentication in your organization](https://docs.github.com/en/organizations/keeping-your-organization-secure/managing-two-factor-authentication-for-your-organization/requiring-two-factor-authentication-in-your-organization) | Rule 27 |
| [About authentication with single sign-on](https://docs.github.com/en/enterprise-cloud@latest/authentication/authenticating-with-single-sign-on/about-authentication-with-single-sign-on) | Rule 28 |
| [Managing allowed IP addresses for your organization](https://docs.github.com/en/enterprise-cloud@latest/organizations/keeping-your-organization-secure/managing-security-settings-for-your-organization/managing-allowed-ip-addresses-for-your-organization) | Rule 29 |
| [Enterprise policies](https://docs.github.com/en/enterprise-cloud@latest/admin/concepts/security-and-compliance/enterprise-policies) | Rule 30 |
| [Enforcing repository management policies in your enterprise](https://docs.github.com/en/enterprise-cloud@latest/admin/enforcing-policies/enforcing-policies-for-your-enterprise/enforcing-repository-management-policies-in-your-enterprise) | Rules 18, 30 |
| [About protected branches](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches) | Rules 32 to 35, 37 to 41, 54 |
| [About rulesets](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/about-rulesets) | Rules 41, 43, 46 |
| [Available rules for rulesets](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/available-rules-for-rulesets) | Rules 35, 38, 43 to 45 |
| [Creating rulesets for a repository](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/creating-rulesets-for-a-repository) | Rules 41, 43, 46, 54 |
| [Approving a pull request with required reviews](https://docs.github.com/en/pull-requests/how-tos/review-pull-requests/approving-a-pull-request-with-required-reviews) | Rules 35, 36 |
| [Pull request reviews](https://docs.github.com/en/pull-requests/reference/pull-request-reviews) | Rule 35 |
| [About code owners](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-code-owners) | Rule 38 |
| [Managing your personal access tokens](https://docs.github.com/en/authentication/keeping-your-account-and-data-secure/managing-your-personal-access-tokens) | Rules 47, 48, 49 |
| [Setting a personal access token policy for your organization](https://docs.github.com/en/organizations/managing-programmatic-access-to-your-organization/setting-a-personal-access-token-policy-for-your-organization) | Rules 49, 51 |
| [Managing requests for personal access tokens in your organization](https://docs.github.com/en/organizations/managing-programmatic-access-to-your-organization/managing-requests-for-personal-access-tokens-in-your-organization) | Rule 49 |
| [Token expiration and revocation](https://docs.github.com/en/authentication/keeping-your-account-and-data-secure/token-expiration-and-revocation) | Rule 50 |
| [Scopes for OAuth apps](https://docs.github.com/en/apps/oauth-apps/building-oauth-apps/scopes-for-oauth-apps) | Rule 47, the scopes of classic tokens |
| [Authorizing a personal access token for use with single sign-on](https://docs.github.com/en/enterprise-cloud@latest/authentication/authenticating-with-single-sign-on/authorizing-a-personal-access-token-for-use-with-single-sign-on) | Rule 52 |
| [Choosing permissions for a GitHub App](https://docs.github.com/en/apps/creating-github-apps/registering-a-github-app/choosing-permissions-for-a-github-app) | Rules 47, 53, 54 |
| [Installing a GitHub App from a third party](https://docs.github.com/en/apps/using-github-apps/installing-a-github-app-from-a-third-party) | Rules 7, 53 |
| [Managing deploy keys](https://docs.github.com/en/authentication/connecting-to-github-with-ssh/managing-deploy-keys) | Rules 54, 55 |
| [GITHUB_TOKEN](https://docs.github.com/en/actions/concepts/security/github_token) | Rules 50, 56 |
| [Use GITHUB_TOKEN for authentication in workflows](https://docs.github.com/en/actions/tutorials/authenticate-with-github_token) | Rule 56 |
| [Workflow syntax for GitHub Actions](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax) | Rules 56, 57 |
| [Setting team creation permissions in your organization](https://docs.github.com/en/organizations/managing-organization-settings/setting-team-creation-permissions-in-your-organization) | Rule 6 |
| [Adding organization members to a team](https://docs.github.com/en/organizations/organizing-members-into-teams/adding-organization-members-to-a-team) | Rule 15 |
| [Blocking a user from your organization](https://docs.github.com/en/communities/maintaining-your-safety-on-github/blocking-a-user-from-your-organization) | Rules 8, 22, 23 |
| [Limiting interactions in your organization](https://docs.github.com/en/communities/moderating-comments-and-conversations/limiting-interactions-in-your-organization) | Rules 7, 24 |
| [Managing GitHub Actions settings for a repository](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/enabling-features-for-your-repository/managing-github-actions-settings-for-a-repository) | Rule 57 |
| [Managing a branch protection rule](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/managing-a-branch-protection-rule) | Rules 34, 42 |
| [Managing the forking policy for your organization, Enterprise Cloud](https://docs.github.com/en/enterprise-cloud@latest/organizations/managing-organization-settings/managing-the-forking-policy-for-your-organization) | Rule 19 |
| [Restricting repository creation in your organization, Enterprise Cloud](https://docs.github.com/en/enterprise-cloud@latest/organizations/managing-organization-settings/restricting-repository-creation-in-your-organization) | Rule 5 |
| [Restricting deploy keys in your organization](https://docs.github.com/en/enterprise-cloud@latest/organizations/managing-organization-settings/restricting-deploy-keys-in-your-organization) | Rule 31 |

Read on 7 December 2026.

## The facts

Each check puts three queries to the policy. The message holds keys with
no mark. The facts about the request hold the actor's record, under
`@actor.`. They would hold the system values the core fills too, under
`$`, but this analysis tests none. The facts about the entity hold its
own fields under `@`, each record passed with it under `@` and the
record's name, the key that says each record was passed, and the derived
values under `%`.

The record `actor` holds what is stored about the person or the
credential that acts: `@actor.user`, the person's name;
`@actor.two_factor`, whether the person has two-factor authentication
enabled, stored on their account; and `@actor.token_approval`, a
fine-grained token's approval, stored on the token's record. Each is
stored, and none is established by the system about the request, so each
stays a field of the actor's record. None is a system value.

A fact about the request that the system establishes is a system value,
under `$`, which the core fills and the application cannot pass. No
pattern here tests one, so the analysis takes the core to fill none.
Facts about the request bear on an answer all the same, in two other
ways.

- Which kind of credential acts decides whose policy is checked. A person
  signed in, a fine-grained or classic token, an app's token, a deploy
  key and a `GITHUB_TOKEN` are each an actor with records of its own,
  and the policy is built from those (`policyOf`). So the policy of a
  person signed in holds the single sign-on exclusions, and that of a
  token does not, as single sign-on asks about a token in its own way.
  No pattern tests the kind of credential, and it is not a key.
- Two rules turn on a fact about the request and need more than the
  fact. The address the request came from is matched against the
  organisation's IP allow list (`%ip_allowed`, rule 29), and the start of
  the single sign-on session is compared with the time now
  (`%sso_active`, rule 28). Each is a derived value, which the
  application works out.

Whether a pull request from a fork started a workflow run is stored on
the run that token is made for. None of these is a key of the message,
since a sender could write one. A message key says what is asked (`cmd`,
`kind`, `branch`, `decision`, `target_account`) and the organisation or
team an action on a person is for (`org`, `team`).

| Key | Source | Means |
| --- | ------ | ----- |
| `cmd` | message | The action: `read`, `push`, `merge`, `review`, `approve`, `delete`, `transfer`, `blockUser`, `addMember` and so on. |
| `kind` | message | `repository`, `organisation`, `team` or `user`: the kind of entity, as Seneca's `name` is. The store loads or writes the entity of the kind the message names, so a message that names `organisation` is never checked against a repository. This is the one thing about the message the analysis rests on. |
| `branch` | message | The branch an action on a branch names. |
| `decision` | message | For `review`, what the review decides: `comment`, `approve` or `requestChanges`. A review that names none is given nothing. |
| `team` | message | For adding a person to a team, the team the action is for. |
| `org` | message | For blocking or unblocking a person, the organisation the action is for. |
| `target_account` | message | The account a transfer is to. |
| `@actor.user` | stored, record `actor` | The person's name. |
| `@actor.two_factor` | stored, record `actor` | Whether the person has two-factor authentication enabled on their account: `true` or `false`. |
| `@actor.token_approval` | stored, record `actor` | A fine-grained token's approval by the organisation: `approved`, `pending` or `denied`. |
| `@repo` | stored, the repository | The repository's full name, account first, such as `acme/api`. |
| `@account` | stored, the repository | The organisation or personal account that owns it. |
| `@visibility` | stored, the repository | `public`, `private` or `internal`. |
| `@archived` | stored, the repository | `true` or `false`. |
| `@upstream` | stored, the repository | For a fork, the full name of the repository it was forked from. |
| `@fork_write_tokens` | stored, the repository | For a private repository, whether it sends write tokens to workflows from forks. A public repository has no such field. |
| `@team` | stored, the team | A team's full name, such as `acme/identity`. |
| `@person` | stored, the person | For an action on a person, their name. |
| `@org.account`, `@org.enterprise` | stored, record `org` | The organisation's name, and the enterprise that owns it. |
| `@org.private_forking` | stored, record `org` | Whether private and internal repositories may be forked: `true` or `false`. |
| `@org.admins_delete`, `@org.admins_visibility`, `@org.admins_invite` | stored, record `org` | Whether members with admin access, and not only owners, may delete or transfer repositories, change their visibility, and invite outside collaborators: `true` or `false`. |
| `@org.create_private`, `@org.create_public`, `@org.create_internal`, `@org.members_create_teams` | stored, record `org` | Whether members may create private, public and internal repositories, and teams: `true` or `false`. |
| `@org.deploy_keys` | stored, record `org` | Whether deploy keys are enabled: `true` or `false`. |
| `@org.two_factor_rule`, `@org.sso`, `@org.ip_list` | stored, record `org` | Whether it requires two-factor authentication, enforces single sign-on, and has an IP allow list: `true` or `false`. |
| `@org.classic_tokens`, `@org.fine_tokens`, `@org.fine_approval` | stored, record `org` | Whether classic and fine-grained personal access tokens may reach it, and whether a fine-grained token needs its approval: `true` or `false`. |
| `@target.create_private`, `@target.create_public`, `@target.create_internal` | stored, record `target` | Whether the account a transfer is to lets members create repositories of each visibility: `true` or `false`. |
| `@protection.protected` | stored, record `protection` | `no`, `rule` or `ruleset`: what the record asked about is. `no` is passed only for a repository with no protection rule and no ruleset. |
| `@protection.rule` | stored, record `protection` | A branch protection rule's stored id, a number. |
| `@protection.restrict_push`, `@protection.reviews`, `@protection.deletions`, `@protection.locked`, `@protection.admin_bypass` | stored, record `protection` | Whether the rule restricts who may push, requires reviews, allows deletions, locks the branch, and lets admins bypass it: `true` or `false`. |
| `@protection.force_pushes` | stored, record `protection` | Who may force push: `everyone`, `named` or `blocked`. |
| `@protection.ruleset` | stored, record `protection` | A ruleset's name with its repository, such as `acme/api/rs1`. |
| `@protection.restrict_updates`, `@protection.block_force_push`, `@protection.restrict_deletions`, `@protection.require_pull_request`, `@protection.bypass_write`, `@protection.bypass_maintain`, `@protection.bypass_admin` | stored, record `protection` | Whether the ruleset restricts updates, blocks force pushes, restricts deletions and requires a pull request, and whether its bypass list has the write, maintain and admin roles: `true` or `false`. |
| `@pull_request.author` | stored, record `pull_request` | Who wrote the pull request. |
| `@org.`, `@pull_request.` | stored, written by the core | That the record `org` or `pull_request` was passed with the entity: `true`, with fields or without. No policy may name it. |
| `%ip_allowed` | derived | Whether the request's address is in a range of the IP allow list of the entity's organisation (rule 29). Worked out from the address and the list. |
| `%sso_active` | derived | Whether the person has a single sign-on session for the entity's organisation that has not run out (rule 28). Worked out from the session's start and the time now. |
| `%interaction_limited` | derived | Whether an interaction limit in force covers the actor, `false` where none is in force (rule 24). Worked out from the limit, its duration, the account's age and prior contributions. |
| `%block_live` | derived | Whether the actor's timed block by the repository's organisation has not run out (rule 23). Worked out from the block's end and the time now. |
| `%token_live` | derived | Whether the token has not expired (rule 50). Worked out from its expiry and the time now. |
| `%lifetime_ok` | derived | Whether the token's lifetime is within the maximum of the entity's organisation, `true` for a token whose owner is not a member (rule 51). Worked out from the two numbers. |
| `%approvals` | derived | Whether a pull request has the approvals the rule or ruleset asked about requires (rules 35 and 45). Worked out by counting the approving reviews. |
| `%last_push` | derived | Whether someone other than the last pusher approved after that push (rule 37). Worked out from the pushes and reviews. |
| `%code_owners` | derived | Whether each changed file's code owners approved (rule 38). Worked out from the changed paths, `CODEOWNERS` and the reviews. |
| `%admin_changes` | derived | Whether each admin who requested changes has since approved (rule 39). Worked out from the order of the reviews. |
| `%org_member` | derived | Whether the person acted on is a member of the organisation the action is for: the one the message names in `org`, or the organisation of the team it names in `team` (rules 8 and 15). Worked out from the organisation's members. |
| `%applies` | derived | Whether the record `protection` of this question applies to the branch the message names: its pattern fits the branch and, for a protection rule, it is the one of highest priority among the rules that fit (rules 41 and 42). Worked out from the branch name, each record's `fnmatch` pattern, and, for protection rules, which names the branch exactly and when each was made. It is about the data, and is not the answer about access. |

The application passes these records:

- `actor`, the actor's record, for a person and for a token that acts for
  one.
- `org`, the organisation a repository belongs to, the organisation an
  action is on, the organisation of a team, the organisation a repository
  is created in, and the organisation an action on a person is for. Every
  check is passed it. A repository of a personal account, such as
  `paul/notes` or `tara/apiFork`, has no organisation, and is passed `org`
  with no fields.
- `pull_request`, the pull request an approval or a review is of. Every
  check is passed it, with no fields where the check is about no pull
  request.
- `target`, the account a transfer is to.
- `protection`, the protection rule or ruleset asked about. The action on
  a branch is asked once for each protection rule and each ruleset of the
  repository, each with its own `%applies`. A repository with none is
  asked once, with `@protection.protected: no`.

The names follow the grammar. The check tests every name the calling code
passes, on seven conditions (`WellNamed`), and the analysis meets them.
The fields of the actor's record, the fields of the entity (`repo`,
`account`, `visibility`, `archived`, `upstream`, `fork_write_tokens`,
`team`, `person`, `create_public`), the records (`org`, `pull_request`,
`target`, `protection`) and the fields of each record have field names.
No two records are passed under one name in one check, no record passed
with the entity is named `actor`, and each derived value's name is a name
by the grammar. Where a name breaks one of these, the check gives an
error that names it, and no answer (`Policy.check`). The check does not
test the names of the system values, which the core fills. The section
"The names each check is passed" of the Lean checks the seven conditions
for every name the analysis passes, taken together: the fields of the
actor's record, the fields of an entity, each record with its fields, and
the derived values. It shows the check of a push to `tara/apiFork` from
what is passed, and the error for a record passed twice and for one named
`actor`.

The exclusions test the fields of two records, `org` and `pull_request`,
and of no other. So every check is passed both, and the core writes for
each that it was passed, `@org.: true` and `@pull_request.: true`
(`passed`, `passedRecords`). The Lean checks, for each policy the
examples use, that each record of `Policy.excludedRecords` is one of the
two (`TestsPassed`). The records `target` and `protection` are tested by
grants alone, and are passed where an action needs them.

A record that is not passed is left out, and fails closed. A pair of an
exclusion that tests one of its fields counts as met, so the exclusion
applies wherever the rest of its pattern matches. The section "A missing
field, and a record left out" of the Lean shows it beside the same entity
passed the record with no fields:

- Cara, a collaborator on `paul/notes`, reads it from an address outside
  an IP allow list when `org` is passed with no fields, since
  `@org.ip_list` is then absent. When `org` is not passed, `@org.ip_list`
  is left out, and she is refused. From an address the application
  allows, she reads it either way.
- Nate pushes to `tara/apiFork` when `org` is passed with no fields. When
  it is not passed, `@org.two_factor_rule` is left out, and the two-factor
  exclusion refuses him.
- Eli's approval is refused when `pull_request` is not passed: the author
  is left out, and each person's exclusion on it applies. It would refuse
  the approval even without the grant's `@pull_request.author: *`.

A field that a passed record lacks is absent, and not left out. It fails
open: a pair of an exclusion that tests it is not met, so the exclusion
keeps nothing out. A field of the repository itself and a field of the
actor's record are never left out either, and fail open in the same way.
For each field an exclusion tests, the same section shows a missing value
letting the request through, with the record still passed:

- A missing `@org.ip_list` lets a request from outside the IP allow list
  through.
- A missing `@org.private_forking` lets a fork of a private or internal
  repository through where the organisation forbids it.
- A missing `@visibility` lets that fork through as well.
- A missing `@archived` lets a change to an archived repository through.
- A missing `@org.sso` lets a member without a single sign-on session
  through.
- A missing `@org.two_factor_rule` lets a person without two-factor
  authentication through where the organisation requires it.
- A missing `@actor.two_factor` lets the same person through.
- A missing `@org.deploy_keys` lets a deploy key through where the
  organisation disables them.
- A missing `@org.classic_tokens` or `@org.fine_tokens` lets a token
  through where the organisation blocks it.
- A missing `@account` lets a blocked person through.
- A missing `@pull_request.author` would let the author approve their own
  pull request, and the policy refuses that check, as below.

So the application passes each record with a value for each field an
exclusion tests, and the repository and the actor's record whole. The
policy holds two fields itself, by asking for them in the grant:

- `@pull_request.author`: the grant of `approve`, and of a `review` whose
  `decision` is `approve`, asks for `@pull_request.author: *`. A check
  whose record `pull_request` has no author is refused (rule 36).
- `@org.account`, where a membership or a team gives the grant: the grants
  a membership gives on every repository of its organisation (an owner's,
  the base permission, a moderator's and a security manager's) and the
  grants a team gives on its repositories ask for `@org.account` with the
  organisation's name. A check whose record `org` lacks it is refused.

The rest rests on the application: each field of `org` that an exclusion
tests, for a role given on one repository, an outside collaboration,
reading a public repository, and the grants of tokens, keys and apps; the
fields of the actor's record; and the repository's own `@archived`,
`@visibility` and `@account`. A repository of a personal account belongs
to no organisation, and its record `org` is empty, by design, so no grant
there can ask for `@org.account`.

A private fork in a personal account, such as `tara/apiFork`, is reached
through the teams of its upstream's organisation (rule 20). It is passed
the record `org` with no fields, so the upstream organisation's two-factor
rule, single sign-on and IP allow list do not reach that access. Nate, a
member of `acme` without two-factor authentication, is refused on
`acme/api` and pushes to the fork; eli, with no session and from outside
the list, does the same. The sources say a private fork inherits its
upstream's permissions, and are silent on whether the upstream
organisation's settings reach access given that way. The analysis takes
the fork as its account's, with no organisation settings.

A list of repositories checks each repository it returns as the load of
that repository: with the message that asks to load one repository, and
not with the message that asked for the list (`Policy.visible`). Rule 9
shows it: a list shows oscar `acme/api`, which he is added to, and the
public `acme/site`, and not `acme/hr` or `acme/tools`.

A derived value that is left out counts as met in an exclusion. So
`%ip_allowed`, `%sso_active`, `%interaction_limited`, `%block_live` and
`%org_member`, which exclusions test, refuse when they are left out. The
others are asked for by grants, so leaving them out gives nothing. Either
way, leaving a derived value out never lets a request through
(`refused_with_derived_left_out`).

These keys appear only in the theorems that show what a policy cannot do.
No example passes them.

| Key | Theorem | Stands for |
| --- | ------- | ---------- |
| `@person.org`, `@org.account` | `no_policy_compares_person_and_team_org` | A person's organisation passed as a value, against the organisation acted in (rules 8, 15). |
| `now`, `@actor.expires_at` | `no_policy_reads_expiry` | The time now and an expiry (rules 23, 24, 28, 39, 50). |
| `@actor.account_age`, `@limit.age` | `no_policy_checks_account_age` | An account's age and the age a limit asks for (rule 24). |
| `address` | `no_policy_matches_address_range` | A request's IP address (rule 29). |
| `@protection.rule` | `no_policy_asks_for_rule_star` | A protection rule named by its pattern `*` (rule 34). |
| `@pull_request.approvals`, `@protection.approvals_required` | `no_policy_counts_approvals` | The approvals a pull request has and needs (rules 35, 45). |
| `@pull_request.last_pusher`, `@review.approver` | `no_policy_compares_pusher_and_approver` | Who pushed last and who approved (rule 37). |
| `path` | `no_policy_matches_code_owner_path` | A changed file's path (rule 38). |
| `branch` | `no_policy_matches_branch_pattern` | A branch's name against a pattern (rule 41). |
| `@protection.created`, `@other.created` | `no_policy_orders_rules` | When two protection rules were made (rule 42). |
| `@org.max_lifetime`, `@actor.lifetime` | `no_policy_checks_lifetime` | The organisation's maximum lifetime and a token's (rule 51). |

## The policy of an actor

`policyOf` builds the policy from the records the actor holds. Each
record gives patterns fixed by its kind, with its values written in.
Repositories and teams are named in full, account first, since names are
unique only within an account; a ruleset is named with its repository,
and a protection rule by its stored id. Every key is fixed by the kind of
record, and no key holds an id. The policy of each actor of the world is
proved to be one that can be defined (`Policy.Definable`).

| Record | Gives |
| ------ | ----- |
| Personal account | Every action on the account's repositories (`@account`). |
| Collaboration on a personal repository | Write on that repository (`@repo`). |
| Membership as owner | Admin on every repository of the organisation (`@account`, and the record `org` by `@org.account`), hiding comments there, the actions it keeps to owners, its organisation actions (`kind: organisation`, `@org.account`) and team actions (`kind: team`, `@org.account`), adding anyone to a team, and blocking a user for the organisation (`kind: user`, `org`). |
| Membership as member | The base permission in force on every repository of the organisation (`@account`, `@org.account`), read on every internal repository of its enterprise (`@org.enterprise`, `@visibility: internal`), and the creation of repositories (`@org.create_private: true` and the like) and teams (`@org.members_create_teams: true`) the organisation allows members. The builder follows the link from the organisation to its enterprise for the base permission. A base permission of admin also gives the transfer the organisation's setting allows. |
| Membership as moderator | Blocking a user for the organisation (`org`), setting interaction limits, and hiding comments in every repository of the organisation. |
| Membership as billing manager, security manager, app manager or CI/CD admin | The rows of that role's column. |
| Membership as owner or moderator, as an exclusion | No block for the organisation of a person who is a member of it: `kind: user`, `org`, `cmd: blockUser`, `%org_member: true`. |
| Membership, as an exclusion on public repositories | Without a single sign-on session (`@org.sso: true`, `%sso_active: false`), nothing but reading and forking the organisation's public repositories. |
| Repository role, as a member | The role's column on that repository (`@repo`). A custom role follows the link to the role it inherits. An admin's deletion, transfer, visibility change and invitation ask for the organisation's setting (`@org.admins_delete: true` and the like). |
| Repository role, as an outside collaborator | The role's column on that repository, without the actions the settings give members. |
| Team | The roles of the team and of every team above it, following the link to the parent, on each repository (`@repo`, with its organisation's `@org.account`) and on its private forks (`@upstream`, `@visibility: private`), and a transfer for each admin role. |
| Team on a ruleset's bypass list | Every move past that ruleset (`@protection.ruleset`), held by `Policy.both` to the repositories the person may write to, as a member or as an outside collaborator. |
| Team maintained | Managing that team (`@team`), and adding a person to it (`team`) who is a member of its organisation (`%org_member: true`). |
| Allowance on a protected branch | A push or merge where the rule restricts pushes, or a force push where it allows them for named people, the rule named by its id (`@protection.rule`), each with `%applies: true`. Held by `Policy.both` to the repositories the person may write to, as a member or as an outside collaborator. |
| Block by an organisation, as an exclusion | No fork, issue, comment, pull request or merge in the organisation's repositories (`@account`). A block for a time asks for `%block_live: true`. |

A list that names the actor is a record the actor holds, as ruled. The
people a protection rule's allowance names each hold an allowance on that
rule, and the teams a ruleset's bypass list names each hold a place on
it, which reaches their members. Neither list is passed as a fact.

The patterns of a repository role on a scope:

| Role | On the scope |
| ---- | ------------ |
| Read | `cmd` of `read`, `fork`, `openIssue`, `comment`, and `cmd: review` with each `decision`; with `decision: approve`, also `@pull_request.author: *` |
| Triage, moderate, write, maintain, admin | Read's, and the role's own actions, written out |
| Write and above, on a branch | A move with `@protection.protected: no`; a move with `%applies: false`; with `%applies: true` and `@protection.protected: rule`, the rule's fields (`@protection.restrict_push: false`, `@protection.reviews`, `@protection.locked: false`, `@protection.force_pushes: everyone`, `@protection.deletions: true`), and for a merge with required reviews `%approvals`, `%last_push`, `%code_owners` and `%admin_changes`, each `true`; with `%applies: true` and `@protection.protected: ruleset`, the ruleset's fields, and `%approvals: true` where it requires a pull request; and `cmd: approve` with `@pull_request.author: *` |
| Write, maintain, admin on a ruleset's bypass list | Every move with `%applies: true` and `@protection.bypass_write: true`, `@protection.bypass_maintain: true` or `@protection.bypass_admin: true`, by role |
| Admin, on a rule | A push or merge with `%applies: true` and `@protection.admin_bypass: true`, or with `@protection.restrict_push: true` under the rule's other conditions |

These are put together as follows.

- A person's records as a member, a transfer, and their teams' bypasses
  and their allowances on the repositories they may write to as a member
  are under the exclusions their memberships give, and, for a person
  signed in, an exclusion for single sign-on (`@org.sso: true`,
  `%sso_active: false`). Their outside collaborations are not under it,
  and nor are their bypasses and allowances on the repositories those
  collaborations let them write to, since single sign-on does not ask an
  outside collaborator for a session.
- All of a person's records are under an exclusion for two-factor
  authentication (`@org.two_factor_rule: true`,
  `@actor.two_factor: false`).
- Anyone signed in may read, fork, open issues on and comment on a public
  repository; a member without a session only reads and forks those of
  their organisation.
- A transfer is what both the person's transfers out and their transfers
  in allow (`Policy.both`). A transfer in asks for `target_account` and
  for the target's setting for the repository's visibility
  (`@target.create_private: true` and the like).
- A token that acts for a person, a classic token or an app's user access
  token, is held to what both its own grants and the person's policy allow.
  A fine-grained token uses the person's policy without their outside
  collaborations, and its grants ask for `@actor.token_approval: approved`,
  or `@org.fine_approval: false`, and for `%lifetime_ok: true`. A classic
  token's grants are its scopes, and its reach: anything but an
  organisation with `@org.sso: true`, the organisations it is authorised
  for (`@org.account`), and reading or forking a public repository. Each
  scope names the kind of entity it reaches (`kind`), and `delete_repo`
  names its command too. `admin:org` is for managing the organisation and
  its teams, so it reaches every command with `kind: organisation` or
  `kind: team`, which the store never checks against a repository.
- An installation token, a deploy key and a `GITHUB_TOKEN` have their own
  grants only, each with `%token_live: true`. Contents write makes the
  moves on a branch that write access makes. An installation also holds
  the ruleset bypasses that name its app, and its push allowances, held by
  `Policy.both` to its repositories with contents write and a live token.
  A `GITHUB_TOKEN` whose run a pull request from a fork started, as its
  record says, takes no write action, unless the repository has
  `@visibility: private` and `@fork_write_tokens: true`.
- Around every policy, an exclusion refuses changes to an archived
  repository (`@archived: true`), hiding a comment in one, a fork of a
  private or internal repository where the organisation forbids it
  (`@org.private_forking: false`), every request from outside an IP
  allow list (`@org.ip_list: true`, `%ip_allowed: false`), and the actions
  an interaction limit covers (`%interaction_limited: true`). A person's
  own exclusion, and that of their tokens, refuses approving a pull
  request they wrote (`@pull_request.author`), in an approval that counts
  or in a review, and what the blocks on them refuse. A deploy key's own
  exclusion refuses every repository of an organisation with
  `@org.deploy_keys: false`.
- An action on a branch is asked about once for each protection rule and
  each ruleset of the repository, or once as unprotected where it has
  none, each question with its own record `protection` and its own derived
  values, `%applies` among them. The action goes ahead only when every
  answer is yes (`eachSays`). A record that does not apply restricts
  nothing, and a question whose `%applies` is left out matches no pattern
  that reads a record, so it is refused. A force push is asked about in
  this way twice, as a push and as a force push (`forcePushSays`).

## Rules

### Personal accounts

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 1 | A personal repository's owner may do everything to it | Covered | The account's own record, with `@account` written in |
| 2 | A personal repository's collaborator may read and write, no more | Covered | The collaboration's write grant on `@repo` |

### Organisation roles

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 3 | An organisation owner administers it and all its repositories | Covered | The owner membership's grants on `@account` and `@org.account`, with the actions of each other organisation role |
| 4 | A member creates private or public repositories where the organisation allows | Covered | The member grant asks for `@org.create_private` or `@org.create_public` to be `true`, from the record `org` of the new repository's organisation |
| 5 | A member creates internal repositories only where the organisation allows | Covered | The member grant asks for `@org.create_internal: true` |
| 6 | A member creates a team only where the organisation allows it | Covered | The member grant asks for `@org.members_create_teams: true` |
| 7 | Each other predefined organisation role allows what its column lists | Covered | The role's column, written out: billing, security and app managers, moderators (hiding comments in every repository, interaction limits) and CI/CD admins |
| 8 | Owners and moderators block only people who are not members of the organisation | Derived value | The membership's grant for the organisation the message names in `org`, and its exclusion on `%org_member: true`: whether the person is a member of it |
| 9 | An outside collaborator reaches only the repositories given | Covered | Only the collaboration's grant on `@repo`, without the members' settings |

### Repository roles and teams

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 10 | The base permission applies to every member on every repository | Covered | The member grant on `@account`, at the base permission the builder reads from the organisation |
| 11 | Each repository role allows its column, and the roles are no chain | Covered | Each role's column, written out, on the full `@repo` |
| 12 | Roles from several routes add up | Covered | A merge of every record's grants |
| 13 | A team's access reaches its child teams, at every level | Covered | The builder follows each team's link to its parent |
| 14 | A team maintainer manages their own team | Covered | The maintainer grant on the full `@team` |
| 15 | A maintainer adds only members of the organisation to a team; an owner may add anyone | Derived value | The maintainer grant names the team in `team` and asks for `%org_member: true`: whether the person is a member of the team's organisation. The owner grant asks for `@org.account` alone |
| 16 | A custom role allows its inherited role and its added permissions | Covered | The builder follows the link to the inherited role |

### Visibility, forks and archiving

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 17 | Anyone may read and fork a public repository, none a private one | Covered | A grant on `@visibility: public` for everyone |
| 18 | Every enterprise member may read every internal repository | Covered | The member grant on `@org.enterprise` and `@visibility: internal` |
| 19 | A private or internal repository is forked only where the organisation allows | Covered | Exclusion around every policy on `@org.private_forking: false` |
| 20 | A private fork inherits its upstream's team access only | Covered | The team grant on `@upstream` as well as `@repo` |
| 21 | An archived repository is read-only for everyone, its comments included | Covered | Exclusion around every policy on `@archived: true` |

### Moderation

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 22 | A blocked person may not fork, open issues or comment in the organisation's repositories, public ones included | Covered | The block's exclusion on `@account` |
| 23 | A block for a time ends when the time runs out | Derived value | `%block_live`: compares the block's end with the time now |
| 24 | An interaction limit refuses the users it covers | Derived value | `%interaction_limited`: reads the limit's duration, the account's age and prior contributions |

### Organisation settings

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 25 | An admin deletes, changes visibility or invites only with leave | Covered | The admin grant asks for `@org.admins_delete`, `@org.admins_visibility` or `@org.admins_invite` to be `true` |
| 26 | A transfer needs leave from the source and from the target | Covered | `Policy.both` of transfers out (by any admin route) and transfers in, with `target_account`, `@visibility` and the record `target`'s setting for it |
| 27 | Under required two-factor, a person without it reaches nothing | Covered | Exclusion on `@org.two_factor_rule: true` and `@actor.two_factor: false` |
| 28 | Under enforced single sign-on, a member needs a live session | Derived value | `%sso_active`: compares the session's start with the time now. An outside collaborator is not asked, on a branch they are named to push to either |
| 29 | Under an IP allow list, an address outside it is refused | Derived value | `%ip_allowed`: matches the address against ranges |
| 30 | An enterprise's enforced base permission overrides the organisation's | Covered | The builder takes the enterprise's enforced value over the organisation's |
| 31 | Where an organisation disables deploy keys, none works | Covered | A deploy key's exclusion on `@org.deploy_keys: false` |

### Branch protection and rulesets

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 32 | A protected branch takes no force push or deletion, unless allowed | Covered | The write grant asks for `@protection.force_pushes: everyone` or `@protection.deletions: true`. An allowance for named people. A force push is asked about as a push too (`forcePushSays`) |
| 33 | A locked branch takes no push, force push or deletion | Covered | The write grant asks for `@protection.locked: false` |
| 34 | A rule that restricts pushes lets only the people it names, and admins, push | Covered | The write grant asks for `@protection.restrict_push: false`. An allowance names the rule by `@protection.rule`, held to write access. The admin grant asks for `@protection.restrict_push: true` with the rule's other conditions |
| 35 | With required reviews, changes come by an approved pull request | Derived value | `%approvals`: counts approvals and compares with the number required |
| 36 | The author of a pull request may not approve it | Covered | Each person's exclusion on `@pull_request.author` with their own name, for `approve` and for a `review` whose `decision` is `approve`. The grants of both ask for `@pull_request.author: *`, so a check without the record is refused |
| 37 | The last push needs approval from someone else, if asked | Derived value | `%last_push`: some later approval by someone other than the pusher |
| 38 | A code owner must approve a change to their files, if asked | Derived value | `%code_owners`: matches paths against the `CODEOWNERS` patterns |
| 39 | An admin who requests changes must approve before a merge | Derived value | `%admin_changes`: orders each admin's reviews in time |
| 40 | An admin bypasses a branch rule unless the rule forbids it | Covered | The admin grant asks for `@protection.admin_bypass: true` |
| 41 | A rule or ruleset applies to each branch its pattern matches | Derived value | `%applies`, in the question of each rule and ruleset of the repository: matches the branch name against the record's `fnmatch` pattern. Every pattern that reads a record asks for `%applies: true`, and the write grant takes any move with `%applies: false` |
| 42 | Of the protection rules on a branch, only the one of highest priority applies | Derived value | `%applies`: of the protection rules whose pattern fits, `true` only for the one that names the branch exactly, or else the one made first; compares names and orders creation times |
| 43 | A ruleset lets only its bypass list make the moves it restricts | Covered | The role grants ask for `@protection.bypass_write`, `@protection.bypass_maintain` or `@protection.bypass_admin`, for updates, force pushes and deletions. A team's bypass names `@protection.ruleset`, held to the repositories its member may write to |
| 44 | A ruleset requiring a pull request refuses a direct push | Covered | The write grant's direct push asks for `@protection.require_pull_request: false` |
| 45 | A ruleset requiring a pull request asks for its approvals | Derived value | `%approvals`, as in rule 35, for the ruleset |
| 46 | Every ruleset that targets a branch applies | Covered | One question for each rule and ruleset of the repository, every answer yes (`eachSays`) |

### Tokens, keys and apps

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 47 | A token acting for a person is held to both it and the person | Covered | `Policy.both` of the person's policy and the token's grants |
| 48 | A fine-grained token reaches its chosen repositories, and public ones | Covered | The token's grants on `@account` and each `@repo`, and on `@visibility: public` |
| 49 | An organisation may block tokens or require their approval | Covered | Exclusion on `@org.classic_tokens` or `@org.fine_tokens` being `false`, which for a classic token covers the organisation and its teams as well as its private and internal repositories; the grant asks for `@org.fine_approval: false` or `@actor.token_approval: approved` |
| 50 | A token past its expiry is no longer used | Derived value | `%token_live`: compares the expiry with the time now |
| 51 | A token whose lifetime breaks the maximum is blocked | Derived value | `%lifetime_ok`: compares the lifetime with the maximum |
| 52 | A classic token reaches a single sign-on organisation once authorised, without a web session | Covered | The token's reach: anything but `@org.sso: true`, reading or forking a public repository, or an authorised `@org.account`; the owner's policy without the single sign-on exclusion |
| 53 | An installation token does what the app may, on its repositories | Covered | The installation's grants on each `@repo` |
| 54 | A token, key or app meets branch rules and rulesets as a person with write access does | Covered | Contents write gives write's moves on a branch; an app's push allowances, held to its repositories with contents write, and its bypasses name it |
| 55 | A deploy key reads one repository, and with write acts there as admin | Covered | The key's grant on `@repo`, by its kind: admin's moves on a branch for a key with write |
| 56 | A `GITHUB_TOKEN` reaches its own repository, with listed permissions | Covered | The token's grants on `@repo` for the permissions listed |
| 57 | A workflow from a fork's pull request gets no write, unless a private repository allows it | Covered | The token's record says a fork's pull request started the run: the builder excludes the write actions, and grants them only with `@visibility: private` and `@fork_write_tokens: true` |

## Failings

**Numbers and times are not put in order.** Rules 23, 24, 28, 35, 39, 42,
45, 50 and 51. A block or an interaction limit lasts for a chosen time, a
single sign-on session lasts 24 hours, an interaction limit looks at an
account's age, a pull request needs a number of approvals, an admin's
later approval must follow their request for changes, protection rules
with special characters apply in the order they were made, a token has an
expiry date, and an organisation sets a maximum lifetime. Each rule
compares two numbers, or two times. No policy allows exactly the queries
in which one number is less than another
(`Policy.no_policy_orders_two_numbers`, applied in `no_policy_reads_expiry`,
`no_policy_checks_account_age`, `no_policy_counts_approvals`,
`no_policy_orders_rules` and `no_policy_checks_lifetime`). The way round:
the application makes the comparison and passes the result as a derived
value (`%block_live`, `%interaction_limited`, `%sso_active`,
`%approvals`, `%admin_changes`, `%token_live`, `%lifetime_ok`, and for
rule 42 `%applies`).

**Part of a name is not matched.** Rules 29, 38, 41 and 42. An IP allow
list holds ranges, a `CODEOWNERS` file holds path patterns with the last
match winning, and a branch rule or ruleset holds an `fnmatch` pattern
such as `release/*`. No policy allows exactly the values that start with
given text (`Policy.no_policy_tests_prefix`, applied in
`no_policy_matches_address_range`, `no_policy_matches_code_owner_path` and
`no_policy_matches_branch_pattern`). The way round: the application
matches, and passes `%ip_allowed`, `%code_owners`, or, with the record
`protection` of each rule and ruleset of the repository, `%applies`.

**A key holds no list.** Rules 8 and 15. Whether the person acted on is a
member of an organisation is whether a value is in a list, the
organisation's members, reached from the entity. A key has one value and
holds no data, so neither the list nor its members can be facts. A
person's organisation, passed as a value, cannot be compared with the
organisation acted in either (`Policy.no_policy_relates_two_keys`,
applied in `no_policy_compares_person_and_team_org`). The way round: the
message names the organisation (`org`) or the team (`team`) the action is
for, and the application passes `%org_member`, a yes or no about that one
organisation. The membership's exclusion asks for `%org_member: true`, so
it applies when the value is left out, and a member is never blocked by
mistake. The maintainer's grant asks for it as well, so with the value
left out it gives nothing.

**The star is not a value.** Rule 34. A protection rule for every branch
is made with the pattern `*`. Written from a record into a pattern, the
text `*` is read as the star, so an allowance on that rule, named by its
pattern, would let its holder past every rule of the repository. No
policy asks for the text `*` itself (`Policy.no_policy_asks_for_star`,
applied in `no_policy_asks_for_rule_star`). The way round: a rule is
named by its stored id, `@protection.rule`, a number, which is never
`*`. Names of accounts, repositories and teams cannot hold `*`. Keeping
`*` out of what is written into a pattern is the application's part: see
[Escaping the star](../../README.md#escaping-the-star).

**Two people named by one record are not related.** Rule 37. The last
push needs an approval, after it, by someone other than the person who
pushed. The check is made at the merge, whose actor is neither the pusher
nor the approver. It needs some approval of that kind: an "or" over other
records, where the method joins answers only with "and", and an order of
two times. An exclusion at the approval on the last pusher would refuse
an approval GitHub allows, since the pusher may approve and the approval
does not count. No policy says that two facts hold the same value
(`Policy.no_policy_relates_two_keys`, applied in
`no_policy_compares_pusher_and_approver`). The way round: the application
passes `%last_push`. Where one side is the actor, the policy needs no
help: each person's policy names them, so rule 36, the author not
approving their own pull request, is covered (`author_never_approves`).

**A field missing from a passed record fails open in an exclusion.** No
rule is lost to it, but it binds the application. A record that is not
passed is left out, and fails closed: an exclusion that tests one of its
fields applies wherever the rest of its pattern matches. But a field that
a passed record lacks is absent, and does not count as met, so an
exclusion whose field is missing keeps nothing out. The same holds of a
field of the repository itself and of the actor's record. The policy
holds the fields `@pull_request.author` and, where a membership or a team
gives the grant, `@org.account`, by asking for them in the grant; the
rest rests on the application, as [The facts](#the-facts) says, field by
field.

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1 to 7, 9 to 14, 16 to 22, 25 to 27, 30 to 34, 36, 40, 43, 44, 46 to 49, 52 to 57 | 42 |
| Derived value | 8, 15, 23, 24, 28, 29, 35, 37, 38, 39, 41, 42, 45, 50, 51 | 15 |
| Not covered | none | 0 |

42 of 57 rules are covered: 42 / 57 = 73.7%, so 74%. With derived values,
42 + 15 = 57 of 57: 100%.

A rule is classed by its own condition, as ruled. The grants of moves on
a branch ask for `%applies: true`, which rule 41 needs, and the grants of
tokens, keys and apps ask for `%token_live: true`, which rule 50 needs.
Rules such as 32 to 34, 43, 44 and 46, and 47, 48 and 53 to 57, are
covered all the same, as what each states is decided from the message
and stored facts.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.GitHub
```

Each rule has a section in `SenecaAccess/Coverage/GitHub.lean`, with a
case allowed and a case refused, each proved `by decide`. The policy of
each actor of the world is proved to be one that can be defined. The
theorems `ip_list_refuses_everyone`, `archived_refuses_push` and
`refused_with_derived_left_out` hold for every actor the builder can be
given, and `author_never_approves` and `author_never_reviews_approving`
for every person, and not only for those of the world.
`ip_list_refuses_everyone` holds whether `%ip_allowed` is `false` or left
out.

Some policies are large. A token that acts for a person is held by
`Policy.both`, which puts each pattern that the owner's policy grants with
each pattern that the token's grants, as one pattern. It gives no pattern
where the two ask one key for two values, and it leaves out a pair of
clauses that grants nothing. The largest is the policy of olivia's classic
token: 637 granted patterns and 53 excluded, with 4890 keys written. The
distinct keys of a policy stay under fifty (45 in that one, and 49 at
most), each fixed by the kind of record, so nothing that is data is
enumerated. The kernel checks each policy (`decide +kernel`).

For every policy of the world, each record that an exclusion tests is
`org` or `pull_request`, the records every check is passed
(`TestsPassed`, `decide +kernel`).

The section "A missing field, and a record left out" of the Lean shows,
for each field an exclusion tests, that a value missing from a record
that is passed lets the request through, and that a check whose record
`pull_request` has no author, or whose record `org` has no `@org.account`
where a membership or a team gives the grant, is refused. It shows too
that a record that is not passed is left out: with `org` not passed, the
IP allow list refuses cara on `paul/notes` and the two-factor rule refuses
nate on `tara/apiFork`, where each is allowed with `org` passed with no
fields; and with `pull_request` not passed, eli's approval is refused.

The Lean is
[`SenecaAccess/Coverage/GitHub.lean`](../../SenecaAccess/Coverage/GitHub.lean).
