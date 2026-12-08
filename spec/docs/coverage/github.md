# Coverage: the permission model of GitHub

The access rule is tried on GitHub's permission model: repositories of
personal accounts and of organisations, roles, teams, visibility,
moderation, branch protection and rulesets, organisation settings, and
tokens, keys and apps. Of 57 rules, 44 are covered: 77%. With computed
facts, 57 of 57: 100%.

The classes, and what the application may do before the rule is asked,
are set out in [the method](README.md).

This analysis was made on [the earlier method](README.md#the-earlier-method),
before a key said which source it reads, and is to be redone. Until it is,
the keys of its facts have no marks, a list is passed as one fact for each
member with the member named in the key, and what the method now calls a
derived value is called a computed fact here.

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
  force push, of every set of rules that applies, and goes ahead only when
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
  belongs to a member of the organisation. Here `lifetimeOk` folds that in:
  the application answers `yes` for a token whose owner is not a member.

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

| Key | From | Means |
| --- | ---- | ----- |
| `cmd` | context | The action: `read`, `push`, `merge`, `review`, `approve`, `delete`, `transfer`, `blockUser`, `addMember` and so on. |
| `kind` | context | `repository`, `organisation`, `team` or `user`. |
| `branch` | context | The branch an action on a branch names. |
| `decision` | context | For `review`, what the review decides: `comment`, `approve` or `requestChanges`. |
| `team` | context | For adding a person to a team, the team the message names. |
| `account` and the organisation's settings | context | For creating a repository, adding a person to a team, or blocking or unblocking a person, the organisation the message is for, its settings as stored. |
| `targetAccount` | context | The account a transfer is to, as the message names it. |
| `targetCreatePrivate`, `targetCreatePublic`, `targetCreateInternal` | context | The target organisation's settings for members creating repositories of each visibility, as stored on it. |
| `trigger` | context | What started a workflow run, as stored on the run: `forkPullRequest` for a pull request from a fork. |
| `ipAllowed` | context, computed | Whether the request's address is in the organisation's IP allow list (rule 29). |
| `ssoActive` | context, computed | Whether the person has a live single sign-on session for the organisation (rule 28). |
| `blockLive` | context, computed | Whether a block for a time has not yet run out (rule 23). |
| `interactionLimited` | context, computed | Whether an interaction limit in force covers the actor (rule 24). |
| `tokenLive` | context, computed | Whether the token has not expired (rule 50). |
| `lifetimeOk` | context, computed | Whether the token's lifetime is within the organisation's maximum, `yes` for a token whose owner is not a member (rule 51). |
| `approvals` | context, computed | Whether a pull request has the approvals its rule or ruleset requires, asked for each (rules 35 and 45). |
| `lastPush` | context, computed | Whether someone other than the last pusher approved after that push (rule 37). |
| `codeOwners` | context, computed | Whether each changed file's code owners approved (rule 38). |
| `adminChanges` | context, computed | Whether each admin who requested changes has since approved (rule 39). |
| `user` | actor | The person's name. |
| `twoFactor` | actor | Whether the person uses two-factor authentication: `on` or `off`. |
| `tokenApproval` | actor | A fine-grained token's approval by the organisation: `approved`, `pending` or `denied`. |
| `repo` | entity | The repository's full name, account first, such as `acme/api`. |
| `visibility` | entity | `public`, `private` or `internal`. |
| `archived` | entity | `yes` or `no`. |
| `account` | entity | The organisation or personal account that owns the repository, or the organisation of a team. |
| `upstream` | entity | For a fork, the full name of the repository it was forked from. |
| `forkWriteTokens` | entity | For a private repository, whether it sends write tokens to workflows from forks. |
| `team` | entity | A team's full name, such as `acme/identity`. |
| `person` | entity | For an action on a person, their name. |
| `inOrg_acme`, `inOrg_zeta`, ... | entity | For an action on a person, one fact for each organisation they are a member of, the organisation in the key, each `yes`. |
| `enterprise` | the organisation | The enterprise that owns the organisation. |
| `privateForking`, `adminsDelete`, `adminsVisibility`, `adminsInvite`, `createPrivate`, `createPublic`, `createInternal`, `membersCreateTeams`, `deployKeys` | the organisation | Its settings for forking private and internal repositories, deletion and transfer, visibility changes, invitations, creating repositories and teams, and deploy keys. |
| `twoFactorRule`, `sso`, `ipList` | the organisation | Whether it requires two-factor authentication, enforces single sign-on, and has an IP allow list. A personal account has `sso: off`. |
| `classicTokens`, `fineTokens`, `fineApproval` | the organisation | Its policy for personal access tokens. |
| `protected`, `rule` | the branch's protection | `no`, `rule` or `ruleset`, and the protection rule's stored id. The application passes the fields of each ruleset that targets the branch and of the one protection rule of highest priority, one set per question (rules 41, 42, 46). |
| `restrictPush`, `reviews`, `forcePushes`, `deletions`, `locked`, `adminBypass` | the branch protection rule | The rule's settings. |
| `ruleset`, `restrictUpdates`, `blockForcePush`, `restrictDeletions`, `requirePullRequest`, `bypassWrite`, `bypassMaintain`, `bypassAdmin` | the ruleset | The ruleset's name with its repository, such as `acme/api/rs1`, the rules it sets, and which roles its bypass list has. |
| `prAuthor` | the pull request | Who wrote it. |

Some facts are tested only by an exclusion, so leaving one out allows what
it would refuse. The application always passes them, `yes` or `no`, or
as stored: `prAuthor`, `trigger`, every `inOrg_` key of the person acted
on, `ssoActive`, `ipAllowed`, `blockLive`, `interactionLimited`,
and the stored settings of the repository's organisation. `lifetimeOk`,
`tokenLive`, a token's approval, `approvals`, `lastPush`, `codeOwners` and
`adminChanges` are asked for by the grants, so leaving them out refuses.

These keys appear only in the theorems that show what a policy cannot do.
No example passes them.

| Key | Theorem | Stands for |
| --- | ------- | ---------- |
| `candidateOrg`, `account` | `no_policy_compares_person_and_team_org` | A person's organisation passed as a value, against a team's (rule 15). |
| `now`, `expiresAt` | `no_policy_reads_expiry` | The time now and an expiry (rules 23, 24, 28, 39, 50). |
| `accountAge`, `limitAge` | `no_policy_checks_account_age` | An account's age and the age a limit asks for (rule 24). |
| `address` | `no_policy_matches_address_range` | A request's IP address (rule 29). |
| `rule` | `no_policy_asks_for_rule_star` | A protection rule named by its pattern `*` (rule 34). |
| `approvalsGiven`, `approvalsRequired` | `no_policy_counts_approvals` | The approvals a pull request has and needs (rules 35, 45). |
| `lastPusher`, `approver` | `no_policy_compares_pusher_and_approver` | Who pushed last and who approved (rule 37). |
| `path` | `no_policy_matches_code_owner_path` | A changed file's path (rule 38). |
| `branch` | `no_policy_matches_branch_pattern` | A branch's name against a pattern (rule 41). |
| `ruleCreated`, `otherCreated` | `no_policy_orders_rules` | When two protection rules were made (rule 42). |
| `maxLifetime`, `lifetime` | `no_policy_checks_lifetime` | The organisation's maximum lifetime and a token's (rule 51). |

## The policy of an actor

`policyOf` builds the policy from the records the actor holds. Each
record gives patterns fixed by its kind, with its values written in.
Repositories and teams are named in full, account first, since names are
unique only within an account; a ruleset is named with its repository,
and a protection rule by its stored id.

| Record | Gives |
| ------ | ----- |
| Personal account | Every action on the account's repositories (`account`). |
| Collaboration on a personal repository | Write on that repository. |
| Membership as owner | Admin on every repository of the organisation, hiding comments there, the actions it keeps to owners, its organisation and team actions, adding anyone to a team, and blocking a user. |
| Membership as member | The base permission in force on every repository of the organisation, read on every internal repository of its enterprise, and the creation of repositories and teams the organisation allows members. The builder follows the link from the organisation to its enterprise for the base permission. A base permission of admin also gives the transfer the organisation's setting allows. |
| Membership as moderator | Blocking a user, setting interaction limits, and hiding comments in every repository of the organisation. |
| Membership as billing manager, security manager, app manager or CI/CD admin | The rows of that role's column. |
| Membership as owner or moderator, as an exclusion | No block of a person whose facts hold the organisation's own key (`inOrg_acme: yes`). |
| Membership, as an exclusion on public repositories | Without a single sign-on session, nothing but reading and forking the organisation's public repositories. |
| Repository role, as a member | The role's column on that repository. A custom role follows the link to the role it inherits. An admin's deletion, transfer, visibility change and invitation ask for the organisation's setting. |
| Repository role, as an outside collaborator | The role's column on that repository, without the actions the settings give members. |
| Team | The roles of the team and of every team above it, following the link to the parent, on each repository and on its private forks, and a transfer for each admin role. |
| Team on a ruleset's bypass list | Every move past that ruleset, held by `Policy.both` to the repositories the person may write to, as a member or as an outside collaborator. |
| Team maintained | Managing that team, and adding a person whose facts hold the key of the team's organisation, which the record reaches by the team's link to it. |
| Allowance on a protected branch | A push or merge where the rule restricts pushes, or a force push where it allows them for named people, the rule named by its id. Held by `Policy.both` to the repositories the person may write to, as a member or as an outside collaborator. |
| Block by an organisation, as an exclusion | No fork, issue, comment, pull request or merge in the organisation's repositories. A block for a time asks for `blockLive: yes`. |

These are put together as follows.

- A person's records as a member, a transfer, and their teams' bypasses
  and their allowances on the repositories they may write to as a member
  are under the exclusions their memberships give, and, for a person
  signed in, an exclusion for single sign-on. Their outside
  collaborations are not under it, and nor are their bypasses and
  allowances on the repositories those collaborations let them write to,
  since single sign-on does not ask an outside collaborator for a
  session.
- All of a person's records are under an exclusion for two-factor
  authentication.
- Anyone signed in may read, fork, open issues on and comment on a public
  repository; a member without a session only reads and forks those of
  their organisation.
- A transfer is what both the person's transfers out and their transfers
  in allow (`Policy.both`). A transfer in asks for the target's setting
  for the repository's visibility.
- A token that acts for a person, a classic token or an app's user access
  token, is held to what both its own grants and the person's policy allow.
  A fine-grained token uses the person's policy without their outside
  collaborations, and its grants ask for its approval, or an organisation
  that needs none, and for `lifetimeOk: yes`. A classic token's grants are
  its scopes, and the accounts it reaches under single sign-on; without an
  authorisation it only reads and forks public repositories there.
- An installation token, a deploy key and a `GITHUB_TOKEN` have their own
  grants only. Contents write makes the moves on a branch that write
  access makes. An installation also holds the ruleset bypasses that name
  its app, and its push allowances, held by `Policy.both` to its
  repositories with contents write and a live token.
- Around every policy, an exclusion refuses changes to an archived
  repository, hiding a comment in one, a fork of a private or internal
  repository where the organisation forbids it, every request from outside
  an IP allow list, and the actions an interaction limit covers. A
  person's own exclusion, and that of their tokens, refuses approving a
  pull request they wrote, in an approval that counts or in a review, and
  what the blocks on them refuse. A deploy
  key's own exclusion refuses every repository of an organisation that
  disables deploy keys.
- A branch is asked about once for each ruleset that targets it and once
  for the one protection rule of highest priority, or once as
  unprotected, and the action goes ahead only when every answer is yes
  (`eachSays`). A force push is asked about in this way twice, as a push
  and as a force push (`forcePushSays`).

## Rules

### Personal accounts

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 1 | A personal repository's owner may do everything to it | Covered | The account's own record, with `account` written in |
| 2 | A personal repository's collaborator may read and write, no more | Covered | The collaboration's write grant on `repo` |

### Organisation roles

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 3 | An organisation owner administers it and all its repositories | Covered | The owner membership's grants on `account`, with the actions of each other organisation role |
| 4 | A member creates private or public repositories where the organisation allows | Covered | The member grant asks for `createPrivate` or `createPublic` to be `members`, from the stored settings in the context |
| 5 | A member creates internal repositories only where the organisation allows | Covered | The member grant asks for `createInternal: members` |
| 6 | A member creates a team only where the organisation allows it | Covered | The member grant asks for `membersCreateTeams: yes` |
| 7 | Each other predefined organisation role allows what its column lists | Covered | The role's column, written out: billing, security and app managers, moderators (hiding comments in every repository, interaction limits) and CI/CD admins |
| 8 | Owners and moderators block only people who are not members of the organisation | Covered | The membership's grant, and its exclusion on the organisation's own key |
| 9 | An outside collaborator reaches only the repositories given | Covered | Only the collaboration's grant on `repo`, without the members' settings |

### Repository roles and teams

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 10 | The base permission applies to every member on every repository | Covered | The member grant on `account`, at the base permission the builder reads from the organisation |
| 11 | Each repository role allows its column, and the roles are no chain | Covered | Each role's column, written out, on the full `repo` |
| 12 | Roles from several routes add up | Covered | A merge of every record's grants |
| 13 | A team's access reaches its child teams, at every level | Covered | The builder follows each team's link to its parent |
| 14 | A team maintainer manages their own team | Covered | The maintainer grant on the full `team` |
| 15 | A maintainer adds only members of the organisation to a team; an owner may add anyone | Covered | The maintainer grant asks for the key of the team's organisation; the owner grant asks for nothing more |
| 16 | A custom role allows its inherited role and its added permissions | Covered | The builder follows the link to the inherited role |

### Visibility, forks and archiving

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 17 | Anyone may read and fork a public repository, none a private one | Covered | A grant on `visibility: public` for everyone |
| 18 | Every enterprise member may read every internal repository | Covered | The member grant on `enterprise` and `visibility: internal` |
| 19 | A private or internal repository is forked only where the organisation allows | Covered | Exclusion around every policy on `privateForking: blocked` |
| 20 | A private fork inherits its upstream's team access only | Covered | The team grant on `upstream` as well as `repo` |
| 21 | An archived repository is read-only for everyone, its comments included | Covered | Exclusion around every policy on `archived: yes` |

### Moderation

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 22 | A blocked person may not fork, open issues or comment in the organisation's repositories, public ones included | Covered | The block's exclusion on `account` |
| 23 | A block for a time ends when the time runs out | Computed fact | `blockLive`: compares the block's end with the time now |
| 24 | An interaction limit refuses the users it covers | Computed fact | `interactionLimited`: reads the limit's duration, the account's age and prior contributions |

### Organisation settings

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 25 | An admin deletes, changes visibility or invites only with leave | Covered | The admin grant asks for `adminsDelete`, `adminsVisibility` or `adminsInvite` |
| 26 | A transfer needs leave from the source and from the target | Covered | `Policy.both` of transfers out (by any admin route) and transfers in, with `targetAccount`, `visibility` and the target's setting for it |
| 27 | Under required two-factor, a person without it reaches nothing | Covered | Exclusion on `twoFactorRule: required` and `twoFactor: off` |
| 28 | Under enforced single sign-on, a member needs a live session | Computed fact | `ssoActive`: compares the session's start with the time now. An outside collaborator is not asked, on a branch they are named to push to either |
| 29 | Under an IP allow list, an address outside it is refused | Computed fact | `ipAllowed`: matches the address against ranges |
| 30 | An enterprise's enforced base permission overrides the organisation's | Covered | The builder takes the enterprise's enforced value over the organisation's |
| 31 | Where an organisation disables deploy keys, none works | Covered | A deploy key's exclusion on `deployKeys: disabled` |

### Branch protection and rulesets

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 32 | A protected branch takes no force push or deletion, unless allowed | Covered | The write grant asks for `forcePushes: everyone` or `deletions: allowed`. An allowance for named people. A force push is asked about as a push too (`forcePushSays`) |
| 33 | A locked branch takes no push, force push or deletion | Covered | The write grant asks for `locked: no` |
| 34 | A rule that restricts pushes lets only the people it names, and admins, push | Covered | The write grant asks for `restrictPush: no`. An allowance names the rule by id, held to write access. The admin grant asks for `restrictPush: yes` with the rule's other conditions |
| 35 | With required reviews, changes come by an approved pull request | Computed fact | `approvals`: counts approvals and compares with the number required |
| 36 | The author of a pull request may not approve it | Covered | Each person's exclusion on `prAuthor` with their own name, for `approve` and for a `review` whose `decision` is `approve` |
| 37 | The last push needs approval from someone else, if asked | Computed fact | `lastPush`: some later approval by someone other than the pusher |
| 38 | A code owner must approve a change to their files, if asked | Computed fact | `codeOwners`: matches paths against the `CODEOWNERS` patterns |
| 39 | An admin who requests changes must approve before a merge | Computed fact | `adminChanges`: orders each admin's reviews in time |
| 40 | An admin bypasses a branch rule unless the rule forbids it | Covered | The admin grant asks for `adminBypass: yes` |
| 41 | A rule or ruleset applies to each branch its pattern matches | Computed fact | Which rules and rulesets target the branch: matches the name against `fnmatch` patterns |
| 42 | Of the protection rules on a branch, only the one of highest priority applies | Computed fact | Which rule is asked: compares names and orders creation times |
| 43 | A ruleset lets only its bypass list make the moves it restricts | Covered | The role grants ask for `bypassWrite`, `bypassMaintain` or `bypassAdmin`, for updates, force pushes and deletions. A team's bypass names the ruleset, held to the repositories its member may write to |
| 44 | A ruleset requiring a pull request refuses a direct push | Covered | The write grant's direct push asks for `requirePullRequest: no` |
| 45 | A ruleset requiring a pull request asks for its approvals | Computed fact | `approvals`, as in rule 35, for the ruleset |
| 46 | Every ruleset that targets a branch applies | Covered | One question for each, with the one protection rule, every answer yes (`eachSays`) |

### Tokens, keys and apps

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 47 | A token acting for a person is held to both it and the person | Covered | `Policy.both` of the person's policy and the token's grants |
| 48 | A fine-grained token reaches its chosen repositories, and public ones | Covered | The token's grants on `account` and each `repo`, and on `visibility: public` |
| 49 | An organisation may block tokens or require their approval | Covered | Exclusion on `classicTokens` or `fineTokens: blocked`, which for a classic token covers the organisation and its teams as well as its private and internal repositories; the grant asks for `fineApproval: off` or `tokenApproval: approved` |
| 50 | A token past its expiry is no longer used | Computed fact | `tokenLive`: compares the expiry with the time now |
| 51 | A token whose lifetime breaks the maximum is blocked | Computed fact | `lifetimeOk`: compares the lifetime with the maximum |
| 52 | A classic token reaches a single sign-on organisation once authorised, without a web session | Covered | The token's reach: `sso: off`, reading or forking a public repository, or an authorised `account`; the owner's policy without the single sign-on exclusion |
| 53 | An installation token does what the app may, on its repositories | Covered | The installation's grants on each `repo` |
| 54 | A token, key or app meets branch rules and rulesets as a person with write access does | Covered | Contents write gives write's moves on a branch; an app's push allowances, held to its repositories with contents write, and its bypasses name it |
| 55 | A deploy key reads one repository, and with write acts there as admin | Covered | The key's grant on `repo`, by its kind: admin's moves on a branch for a key with write |
| 56 | A `GITHUB_TOKEN` reaches its own repository, with listed permissions | Covered | The token's grants on `repo` for the permissions listed |
| 57 | A workflow from a fork's pull request gets no write, unless a private repository allows it | Covered | Exclusion on `trigger: forkPullRequest`, and a grant asking for `visibility: private` and `forkWriteTokens: on` |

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
the application makes the comparison and passes the result (`blockLive`,
`interactionLimited`, `ssoActive`, `approvals`, `adminChanges`, the rule
it asks, `tokenLive`, `lifetimeOk`).

**Part of a name is not matched.** Rules 29, 38, 41 and 42. An IP allow
list holds ranges, a `CODEOWNERS` file holds path patterns with the last
match winning, and a branch rule or ruleset holds an `fnmatch` pattern
such as `release/*`. No policy allows exactly the values that start with
given text (`Policy.no_policy_tests_prefix`, applied in
`no_policy_matches_address_range`, `no_policy_matches_code_owner_path` and
`no_policy_matches_branch_pattern`). The way round: the application
matches, and passes `ipAllowed`, `codeOwners`, or the fields of each rule
and ruleset that applies.

**The star is not a value.** Rule 34. A protection rule for every branch
is made with the pattern `*`. Written from a record into a pattern, the
text `*` is read as the star, so an allowance on that rule, named by its
pattern, would let its holder past every rule of the repository. No
policy asks for the text `*` itself (`Policy.no_policy_asks_for_star`,
applied in `no_policy_asks_for_rule_star`). The way round: a rule is
named by its stored id, which is never `*`. Names of accounts,
repositories and teams cannot hold `*`. Keeping `*` out of what is written
into a pattern is the application's part: see
[Escaping the star](../../README.md#escaping-the-star).

**Two people named by one record are not related.** Rule 37. The last
push needs an approval, after it, by someone other than the person who
pushed. The check is made at the merge, whose actor is neither the pusher
nor the approver. It needs some approval of that kind: an "or" over other
records, where the method joins answers only with "and", and an order of
two times. An exclusion at the approval on the last pusher would refuse
an approval GitHub allows, since the pusher may approve and the approval
just does not count. No policy says that two facts hold the same value
(`Policy.no_policy_relates_two_keys`, applied in
`no_policy_compares_pusher_and_approver`). The way round: the application
passes `lastPush`. Where one side is the actor, the policy needs no help:
each person's policy names them, so rule 36, the author not approving
their own pull request, is covered (`author_never_approves`). Where one
side is a record the actor holds, as the team's organisation in rule 15,
the builder writes the organisation into the key, and the rule is
covered; passed as a value to compare, it would not be
(`no_policy_compares_person_and_team_org`).

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1 to 22, 25 to 27, 30 to 34, 36, 40, 43, 44, 46 to 49, 52 to 57 | 44 |
| Computed fact | 23, 24, 28, 29, 35, 37, 38, 39, 41, 42, 45, 50, 51 | 13 |
| Not covered | none | 0 |

44 of 57 rules are covered: 77%. With computed facts, 57 of 57: 100%.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.GitHub
```

Each rule has a section in `SenecaAccess/Coverage/GitHub.lean`, with a
case allowed and a case refused, each proved `by decide`. The theorems
`ip_list_refuses_everyone` and `archived_refuses_push` hold for every
actor the builder can be given, and `author_never_approves` and
`author_never_reviews_approving` for every person, and not only for those
of the world.

The Lean is
[`SenecaAccess/Coverage/GitHub.lean`](../../SenecaAccess/Coverage/GitHub.lean).
