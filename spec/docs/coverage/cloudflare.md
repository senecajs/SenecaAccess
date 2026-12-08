# Coverage: the permission model of Cloudflare

This analysis takes who may do what to a Cloudflare account and its
resources: members and their invitations, roles and scopes, user groups,
the settings only a Super Administrator changes, Organizations and their
tiers, API tokens, the Global API Key, R2 bucket scopes and temporary
credentials, and the sign-in an account or an email domain requires. Of 66
rules, 58 are covered: 88%. With computed facts, 66 of 66: 100%.

The classes, and what the application may do before the rule is asked, are
set out in [the method](README.md).

This analysis was made on [the earlier method](README.md#the-earlier-method),
before a key said which source it reads, and is to be redone. Until it is,
the keys of its facts have no marks, a list is passed as one fact for each
member with the member named in the key, and what the method now calls a
derived value is called a computed fact here.

## Scope

In:

- Account members: invitations and who accepts them, managing members,
  leaving an account, deleting an account, two-factor enforcement, and the
  API access setting of the account and of each member.
- The settings only a Super Administrator changes: two-factor enforcement,
  the account team's editing access, SSO connectors and domain groups.
- Roles scoped to the account, to named domains, to domain groups and to
  single resources; member policies that allow or deny; user groups,
  including groups synced by SCIM.
- Cloudflare's account team, which edits an account only with the
  permission of a Super Administrator.
- Cloudflare's Organizations, its name for a group of accounts:
  Organization Super Administrators, Enterprise, Distributor and MSSP
  Organizations, invitations, creating Organizations and accounts in them,
  adding and moving accounts, and the credential the Organizations API
  takes.
- User API tokens and account API tokens: permission groups at the level
  of a user, an account, a zone or an R2 bucket; the resources a policy
  includes and excludes; denying policies; the client IP address filter;
  the dates of validity; who may create and manage tokens; a token doing
  no more than its owner; the Global API Key.
- R2: tokens scoped to named buckets, and temporary credentials bound to a
  bucket, a set of operations, object keys and prefixes, from a user token
  or an account token.
- Sign-in: dashboard SSO for an email domain, and when an SSO connector is
  enabled.
- The roles that administer Zero Trust and Cloudflare Access, as roles
  (`cloudflareAccess` and `accessAppAdmin` in the Lean).

Left out:

- Cloudflare Access and the rest of Zero Trust as a product: the policies
  that decide who reaches a customer's own applications. That is a separate
  system, with its own rules.
- Billing and plan limits: prices, the Enterprise plan as a purchase, the
  limit of 20,000 accounts and 200,000 zones in an Organization, the need
  to buy R2 before making R2 tokens. Accounts under contract, which the
  page on deleting an account sends to the account team.
- The last Super Administrator. The pages read do not say that the last
  Super Administrator of an account cannot be removed. The SCIM
  troubleshooting page says how to restore the role after all Super
  Administrators were removed by mistake, so the documentation does not
  settle such a rule.
- Disabling two-factor authentication under enforcement: the page says
  only that a member "may not have permission", which does not settle it.
- Deleting a user under SSO: the page says that the Super Administrator
  "may need to delete your account on your behalf", which does not settle
  who may.
- Removing an account from an Organization, which only Cloudflare Support
  does.
- Each product role and each permission group one by one. There are more
  than a hundred, and they differ in the product named. Rules 14 and 49
  stand for them, with DNS, Firewall, Billing, Cloudflare Access and R2 in
  the Lean, and rule 15 for the roles that state exceptions. Other roles
  with exceptions, such as Email Configuration Admin (no action on emails,
  and no reading them) and Secrets Store Deployer (reads the metadata of
  secrets, and changes none), are written as rule 15 writes the SSL/TLS
  role. Permission groups have levels beyond Read and Edit, such as Purge,
  Run, Admin and Revoke; each is a fixed set of commands, as Read and Edit
  are.
- An API token holding SSO Connectors Edit, which the dashboard SSO page
  says may also set up a connector. Rule 2 decides who among the members
  may.
- Rolling a token, the formats of secrets, presigned R2 URLs and OAuth
  clients, apart from rule 40. These are how a credential is issued, and
  not who may do what.
- What the dashboard shows, such as the effective permissions view.

Readings taken where the pages leave room:

- The Administrator "Cannot manage members nor billing profile". The Lean
  reads this as: the Administrator reads the billing profile and changes
  nothing in it, and neither reads nor changes members. Administrator Read
  Only, which "can access the full account in read-only mode", reads the
  billing profile too, and reads no member, since managing members is the
  Super Administrator's. Neither reaches account tokens: the account token
  page says that members other than Super Administrators view and manage
  only the tokens they created.
- The pages state that a deny overrides an allow for tokens ("deny →
  allow → implicit deny"). The member policies page says only that a policy
  may allow or deny. The Lean applies the token order to members too: a
  denying member policy wins. A denying policy takes away what its roles
  grant, and so not a role's own stated exceptions: denying the SSL/TLS
  role leaves DNS, which that role never grants. A Super Administrator's
  verified email address is a condition on the member and not such an
  exception, so denying that role refuses members and domain groups
  whatever the address. A Super Administrator role denied on the whole
  account makes no Super Administrator, even where another policy allows
  it.
- The IP filter is "not applied to the Verify Token endpoint", which the
  restrict tokens page links for user tokens. The account token page names
  a separate endpoint to verify an account token, and says nothing of the
  filter there. The Lean holds verifying an account token to its filter
  and its dates.
- The SSL/TLS, Caching, Performance, Page Rules, and Customization role
  "can edit most Cloudflare settings except for DNS and Firewall". The Lean
  reads "most settings" as every area of the account apart from DNS,
  Firewall and what the Administrator may not do.
- The account team gets editing access from a Super Administrator. The
  Lean gives it what an Administrator has, so that it does nothing that
  only a Super Administrator may do, such as extending its own access.
- Implicit Organization access "is equivalent to Super Administrator". No
  page says it is exempt from an account's two-factor enforcement or API
  access setting, so the Lean applies both to it, as to a member.
- Moving accounts between MSSP Organizations is listed only under what a
  Distributor can do. The Lean gives the move to a Distributor's Super
  Administrators only, and not to an MSSP's.
- Deleting an account. The page on deleting says that deleting a user
  deletes "any accounts where you are the last active member", and the
  members page says "you cannot delete your account" as a Super
  Administrator. The Lean reads this as: no member, Super Administrator or
  Administrator, deletes an account as such; a user deletes their own
  user.
- A token on all zones of an account is written as all zones of the
  account (`zone.*` under the account), which takes in zones added later.
  The Lean reads "cannot exceed the permission granted to you" as: the
  member holds the permission on the account itself, with no zone of it
  denied. Holding it on each zone today, one by one, is not enough.
- A user token on all accounts: when a member gives a token a permission
  on all accounts, the question is asked once for each account the member
  is in, each as in rule 57. An account the member is not in gives the
  token nothing, by rule 51.
- The company of an account. The Organizations errors table says "Every
  company is limited to one Organization for all business units". The Lean
  takes the company as a record of its own, which the accounts link to and
  which names the Enterprise Organization made for it, if any.

## Sources

Read on 7 December 2026.

- [Members and permissions](https://developers.cloudflare.com/fundamentals/manage-members/):
  a policy is an actor, roles and a scope.
- [Manage](https://developers.cloudflare.com/fundamentals/manage-members/manage/):
  managing members needs a Super Administrator with a verified email
  address; invitations stay pending until accepted; the member's API
  access setting; a member leaves an account; a Super Administrator cannot
  delete the account (rules 1, 3, 4, 5, 8).
- [Delete your Cloudflare account](https://developers.cloudflare.com/fundamentals/user-profiles/delete-account/):
  a user deletes their own user, and with it the accounts where they are
  the last active member (rule 5).
- [Roles](https://developers.cloudflare.com/fundamentals/manage-members/roles/):
  the account-scoped, domain-scoped and resource-scoped roles and what each
  allows, the SSL/TLS role's exceptions among them (rules 9 to 18, 55).
- [Role scopes](https://developers.cloudflare.com/fundamentals/manage-members/scope/):
  account, domain, domain group and resource scopes; which kind of role
  each takes; only Super Administrators with a verified email create domain
  groups (rules 1, 2, 9 to 13).
- [Policies](https://developers.cloudflare.com/fundamentals/manage-members/policies/):
  effective permissions are the union of all policies, direct and through
  groups (rule 19).
- [User Groups](https://developers.cloudflare.com/fundamentals/manage-members/user-groups/):
  group policies; groups synced by SCIM, and their members, are not changed
  by hand (rules 19, 21).
- [Create account member (API reference)](https://developers.cloudflare.com/api/resources/accounts/subresources/members/methods/create/):
  a member policy's `access` is `allow` or `deny`; a member's status is
  `pending` or `accepted`; the permission the call takes (rules 3, 20, 49).
- [Set up dashboard SSO](https://developers.cloudflare.com/fundamentals/manage-members/dashboard-sso/):
  only Super Administrators set it up; SSO is enforced for every user of
  the email domain; a connector is enabled after its domain is verified; a
  domain enabled on another account is not enabled until disabled there
  (rules 2, 64 to 66).
- [Two-factor authentication](https://developers.cloudflare.com/fundamentals/user-profiles/2fa/):
  only Super Administrators turn on enforcement; enforcement requires all
  members to use 2FA; a member who is not a Super Administrator turns on
  2FA before accepting (rules 2, 6, 7).
- [Verify email address](https://developers.cloudflare.com/fundamentals/user-profiles/verify-email-address/):
  adding members needs a verified address (rule 1).
- [Control API Access](https://developers.cloudflare.com/fundamentals/api/how-to/control-api-access/):
  the account's API access setting, and the member's overriding it (rules
  8, 24).
- [Allow Cloudflare access](https://developers.cloudflare.com/fundamentals/account/account-security/cloudflare-access/):
  a Super Administrator gives the account team editing access for a
  duration (rules 2, 22, 23).
- [SCIM troubleshooting](https://developers.cloudflare.com/fundamentals/account/account-security/scim-setup/troubleshooting/):
  all Super Administrators can be removed (Scope).
- [Organizations](https://developers.cloudflare.com/fundamentals/organizations/),
  [Organizations for Enterprise](https://developers.cloudflare.com/fundamentals/organizations/for-enterprise/),
  [Organizations for MSSP and Distributors](https://developers.cloudflare.com/fundamentals/organizations/for-mssp-distributors/),
  [Manage Organization members](https://developers.cloudflare.com/fundamentals/organizations/manage-members/)
  and [Limitations and troubleshooting](https://developers.cloudflare.com/fundamentals/organizations/limitations/):
  implicit Super Administrator access, the Enterprise, Distributor and
  MSSP Organizations, invitations, creating Organizations and accounts,
  one Organization for each company, an Organization's type set at
  creation, adding and moving accounts within one Distributor, the
  credential each API call takes (rules 24 to 45).
- [Create API token](https://developers.cloudflare.com/fundamentals/api/get-started/create-token/):
  token policies, Include and Exclude, Read and Edit, restrictions (rules
  45, 46, 48).
- [Create tokens via API](https://developers.cloudflare.com/fundamentals/api/how-to/create-via-api/):
  `effect` and its order, the resources a policy names, all zones of an
  account, user resources naming only the token's user, permission groups
  scoped to a level, the permission that creates user tokens, Account
  Settings Edit for managing members (rules 20, 46 to 50, 57).
- [Restrict tokens](https://developers.cloudflare.com/fundamentals/api/how-to/restrict-tokens/):
  the client IP filter, the dates, and that verifying a token is not held
  to the IP filter (rules 53, 54).
- [Account API tokens](https://developers.cloudflare.com/fundamentals/api/get-started/account-owned-tokens/):
  user tokens act for their user; who creates account tokens; a subset of
  the creator's permissions; who manages them; their scopes, R2 buckets
  among them; verifying an account token through its account (rules 16,
  17, 51, 55 to 59).
- [Troubleshooting](https://developers.cloudflare.com/fundamentals/api/troubleshooting/):
  a token cannot exceed its creator's permission (rules 56, 57).
- [Get Global API key](https://developers.cloudflare.com/fundamentals/api/get-started/keys/):
  the key has the user's permissions on all resources, after the email is
  verified (rule 52).
- [API token permissions](https://developers.cloudflare.com/fundamentals/api/reference/permissions/):
  user, account and zone permission groups, and their levels (rule 49).
- [API token templates](https://developers.cloudflare.com/fundamentals/api/reference/template/):
  the Create Additional Tokens template (rule 49).
- [R2 authentication](https://developers.cloudflare.com/r2/api/tokens/):
  bucket-scoped permissions; Object permissions work only through the
  S3-compatible API; account tokens for R2; user tokens become inactive
  when the user is removed (rules 51, 60 to 62).
- [R2 temporary credentials](https://developers.cloudflare.com/r2/api/s3/temporary-credentials/):
  one bucket, preset scope or listed actions, object keys and prefixes, a
  lifetime, from an existing R2 API token, and no more than the parent
  token (rules 54, 62, 63).

## The facts

The context always has the operation and the area. The application always
passes each computed fact, `yes` or `no`, in the context, and always writes
the stored facts of the account an entity is in. It also always follows
three links and writes what it finds, when there is something to find:

- `ssoDomainUser`, on the actor: the application works out the user's
  email domain, follows it to the domain's record, and writes `yes` when
  that record names an enabled SSO connector, `no` when not.
- `companyOrganisation`, on a new Organization: the application follows
  the link from the accounts it is made for to their company's record, and
  writes the Enterprise Organization that record names, if any.
- `domainConnector`, on an SSO connector: the application follows the
  connector to its domain's record, the one that holds `verification`, and
  writes the connector enabled for that domain, if any.

The builder reads only the records the actor holds and those they link
to; what other records say comes in the query by these links. A fact that
a rule tests only by an exclusion, `companyOrganisation` and
`domainConnector` among them, is safe only on these terms: left out, it
would not refuse. A value that comes from a record and may be the text `*`
is written with a fixed mark before it, the same way in the entity and in
the pattern: an R2 object key is written as `key:` and the key. Ids, zone
names, bucket names and email domains are taken never to be `*`. The mark,
and keeping `*` out of those other values, are the application's part: see
[Escaping the star](../../README.md#escaping-the-star).

| Key | From | Meaning |
| --- | ---- | ------- |
| `cmd` | context | The operation (`load`, `create`, `update`, `remove`), a named action (`accept`, `addToOrganisation`, `addAccount`, `moveAccount`, `receiveAccount`, `verifyToken`, `enableConnector`), or an S3 operation (`GetObject`, `PutObject`, ...). |
| `area` | context, and entity | The product or part of the account: `dns`, `firewall`, `ssl`, `members`, `users`, `billingProfile`, `accountTokens`, `apiTokens`, `r2objects`, `access`, `accounts`, `organisations`, `orgMembers`, `twoFactorEnforcement`, `teamAccess`, `ssoConnectors`, `domainGroups`, ... |
| `channel` | context | `dashboard`, `api`, `s3` or `scim`. |
| `signIn` | context | How the session signed in: `sso`, `password`, `social`, `passkey`, ... |
| `credential` | context | `session`, `userToken`, `accountToken`, `globalKey`, `tempCredential` or `oauth`. |
| `purpose` | context | `delegate` when a permission of a token being made is asked about (rules 56, 57). No pattern tests it. |
| `targetDistributor` | context, the target Organization's record | The Distributor above the Organization an account is moved to. |
| `clientIpAllowed` | context, computed | The client's address passes the token's IP filter. |
| `withinValidity` | context, computed | The time now is within the token's or the credential's dates. |
| `withinPrefixes` | context, computed | The object key starts with one of the credential's prefixes. |
| `editingWindowOpen` | context, computed | The account team's editing permission has not run out. |
| `belowFreeAccountLimit` | context, computed | The Enterprise Organization has created fewer than five Free accounts. |
| `withinNestingLimit` | context, computed | The new MSSP sub-Organization is no more than five levels deep. |
| `user` | actor | The user's id. |
| `emailVerified` | actor | `yes` or `no`. |
| `twoFactor` | actor | Whether the user has two-factor authentication on. |
| `emailDomain` | actor, computed | The part of the user's email address after `@`. |
| `ssoDomainUser` | actor, computed, the domain's record | `yes` when the user's email domain has an enabled SSO connector. |
| `id` | entity | The entity's id. |
| `object` | entity | Within `members`: `member`, `userGroup`, `groupMember` or `policyRole`. |
| `level` | entity | `user`, `account`, `zone` or `bucket`. |
| `account` | entity | The account the entity is in, as stored. |
| `zone` | entity | The zone the entity is in. |
| `inZone_<zone>` | entity, the account's zones | `yes` for each zone of the account, when a question is about all of them (rule 57). |
| `resource` | entity | The id of a resource with a scope of its own. |
| `bucket` | entity | The R2 bucket, as `<account>_<jurisdiction>_<name>`. |
| `objectKey` | entity | The key of an R2 object, as `key:` and the key. |
| `member` | entity | The user a membership or an invitation is for. |
| `createdBy` | entity | The member who created an account token. |
| `ownerUser` | entity | The user a user-level entity belongs to. |
| `token` | entity | The id of a token as an entity. |
| `group` | entity | The user group a place in a group is in. |
| `source` | entity, the group it points to | Where a user group comes from: `scim` or `manual`. |
| `organisation` | entity | The Organization an account, an Organization membership or an Organization itself is. |
| `organisationKind` | entity, the Organization it points to | The kind of the Organization an account is in. |
| `distributor` | entity, the Organization it points to | The Distributor above an MSSP Organization, or above the Organization an account is in. |
| `orgKind` | entity | The kind of an Organization: `enterprise`, `distributor` or `mssp`. |
| `parentOrganisation` | entity | The Organization a new Organization is made under. |
| `companyOrganisation` | entity, the company's record | The Enterprise Organization the new Organization's company already has, if any. |
| `roleScope` | entity, the role it points to | The kind of a role put in a policy: `account`, `domain` or `resource`. |
| `scopeType` | entity | The type of the policy's scope: `account`, `domain`, `domainGroup` or `resource`. |
| `ssoDomain` | entity | The email domain of an SSO connector. |
| `verification` | entity, the domain's record | Whether the connector's domain is `verified` or `pending`. |
| `domainConnector` | entity, the domain's record | The connector enabled for the connector's domain, if any. |
| `enforces2fa` | entity, the account it points to | Whether the account enforces two-factor authentication. |
| `apiAccess` | entity, the account it points to | The account's API access setting, `on` or `off`. |
| `now`, `expiresOn` | none | The time now and an end time, as numbers. They appear only in `no_policy_checks_expiry`, which shows no policy compares them. |
| `clientIp`, `rangeEnd` | none | A client's address and the end of a range, as numbers. They appear only in `no_policy_checks_address_range`. |

## The policy of an actor

`policyOf` builds the policy of a principal from the records of the world,
puts the exclusions that hold for everyone around it, and last the sign-in
an SSO domain requires.

- **A membership.** Each allowing member policy gives the patterns of its
  roles, from a fixed table, at the places its scope names, each with the
  membership's account: `account` for the account, `zone` for a domain, one
  `zone` for each domain of the account's domain group (the group's record
  is followed), `resource` for a resource. Each role keeps its own
  exclusions: the Super Administrator's of `members` and `domainGroups`
  without a verified email, and of moving the account; the
  Administrator's of `members`, `accountTokens`, changes to
  `billingProfile` and to the four security settings, and putting the
  account in an Organization; the SSL/TLS role's of DNS, Firewall and the
  Administrator's. No role grants `cmd: accept`. A denying policy excludes,
  role by role, the grants of the role at its places, and at the
  `inZone_<zone>` key of each zone it names (the zone's record is
  followed); what falls within the role's own exceptions is put back by
  `Policy.both` with a grant of them (`roleExceptions`: the role's
  exclusions, without the Super Administrator's email condition). An
  accepted membership also lets the member remove it. Two-factor enforcement and the
  member's API access setting are excluded from the whole membership. A
  pending membership gives only the pattern of accepting it, with
  two-factor authentication under enforcement unless it allows Super
  Administrator.
- **A user group.** The membership follows its links to its account's
  groups, and takes their policies as its own.
- **A Super Administrator membership of an Enterprise account.** An
  allowing policy makes one, unless a policy denies the role on the whole
  account. It gives creating an Enterprise Organization,
  with `twoFactor: yes` or with `ssoDomainUser: yes`. The account's plan
  is followed from the membership's link to the account.
- **An Organization membership.** It follows the Organization down its
  child links, and gives Super Administrator on each account of each
  Organization it reaches, under the account's two-factor enforcement and
  API access setting, and the management of each of those Organizations,
  as of the kind its record stores (`orgKind`), and of their members. By
  kind: an Enterprise Organization creates accounts
  with `belowFreeAccountLimit: yes` and takes in existing ones; a
  Distributor creates MSSP Organizations under it, and moves accounts
  between the MSSP Organizations below it, writing its own id as both
  `distributor` and `targetDistributor`; an MSSP creates accounts without
  limit, and MSSP sub-Organizations with `withinNestingLimit: yes`. A
  pending one gives accepting it, with `twoFactor: yes` or
  `ssoDomainUser: yes`.
- **The user.** Every user holds their own user-level entities
  (`level: user`, `ownerUser`), deleting their user among them. What the
  user's records take away: creating an Enterprise Organization, once an
  Organization record names them as creator, or once an Enterprise account
  they run is in an Organization.
- **A user token.** Its allowing policies give a pattern for each
  permission group on each included resource of the same level, with its
  commands (Read: `load`; Edit: `load`, `create`, `update`, `remove`; the
  S3 operations, with `channel: s3`, for a bucket group). User Details
  Write also creates an Organization. Excluded resources are excluded from
  that policy; denying policies from the whole token. A filter or dates add
  `clientIpAllowed: yes` or `withinValidity: yes` to each pattern.
  Verifying the token takes the dates but not the filter, and accepting
  the owner's own Organization invitation takes no permission, but the
  filter and the dates. The token's
  policy is `Policy.both` of these and its owner's policy.
- **An account token.** The same, without an owner, and with the token's
  account added to every pattern. It verifies itself, through its
  account, held to its filter and its dates.
- **A temporary credential.** Its operations on its bucket, at its object
  keys or with `withinPrefixes: yes`, with `withinValidity: yes`, put by
  `Policy.both` with its parent token's policy, a user token or an account
  token.
- **A Global API Key.** The user's policy, put by `Policy.both` with
  `emailVerified: yes`.
- **The account team.** Each account that gave it access, with
  `editingWindowOpen: yes`, apart from the Administrator's exclusions.
- **For everyone.** Fixed exclusions, the same in every world: changes to
  what SCIM syncs, from the dashboard or the API; a role in a policy of
  another kind of scope; adding an account that has an `organisation`;
  deleting an account; tokens creating accounts in an Organization;
  creating an Enterprise Organization with a `companyOrganisation`;
  enabling a connector with a `domainConnector`, or whose domain is
  `pending`.
- **Sign-in.** On the dashboard, a user with `ssoDomainUser: yes` is
  allowed only through a grant of `signIn: sso`, put with the rest by
  `Policy.both`.

Three properties hold for every world: a user token allows nothing its
owner does not (`userToken_within_owner`), a Global API Key nothing its
user does not (`globalKey_within_user`), and a temporary credential nothing
its parent token, user or account token, does not
(`tempCredential_within_parent`). The first and the third name the token
or the credential with the id asked about.

Where one action bears on several records, each is asked as its own
question, and the action goes ahead only if every answer is yes: adding an
account to an Organization (rules 41 and 42), moving an account (rules 44
and 44), and making a token, one question for each of its permissions
(rules 56 and 57).

## Rules

### Members and sign-in to the account

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 1 | Only a Super Administrator with a verified email address manages the members of an account, other Super Administrators among them, and its domain groups. | Covered | Super Administrator's exclusion of `members` and `domainGroups` with `emailVerified: no`; no other role reaches them |
| 2 | Only a Super Administrator turns on two-factor enforcement, gives the account team editing access, sets up and enables SSO connectors, and creates domain groups. | Covered | The Administrator's and the SSL/TLS role's exclusion of changes to the four settings |
| 3 | An invitation is accepted by its invitee alone, and gives no access before. | Covered | Pending membership gives only `cmd: accept` with `member` the invitee; every role excludes `cmd: accept` |
| 4 | A member leaves an account by removing their own membership. | Covered | Accepted membership gives `remove` with `member` the member |
| 5 | No member deletes an account as such; a user deletes their own user. | Covered | Exclusion of `remove` on `accounts`; the user's own grant at `level: user` |
| 6 | With two-factor enforcement on, every member, Super Administrators too, acts in the account only with two-factor authentication. | Covered | Exclusion of `enforces2fa: yes, twoFactor: no` around the accepted membership |
| 7 | With two-factor enforcement on, an invitee who is not made a Super Administrator accepts only with two-factor authentication. | Covered | The same exclusion on the accepting pattern, left off for a Super Administrator invitation |
| 8 | A member's API access setting (account default, allow, block) decides their API calls, and overrides the account's setting. | Covered | Exclusion of `channel: api` from the membership, chosen by the setting |

### Roles and scopes

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 9 | A role scoped to the account applies to the account and every domain in it. | Covered | Grant at `account` |
| 10 | A role scoped to a named domain applies to that domain only. | Covered | Grant at `account` and `zone` |
| 11 | A role scoped to a domain group applies to each domain in the group. | Covered | The account's group record followed; a grant at each `zone` |
| 12 | A role scoped to a resource applies to that resource only. | Covered | Grant at `account` and `resource` |
| 13 | A role is given only in a policy whose scope fits the role's kind. | Covered | Exclusion of the pairs of `roleScope` and `scopeType` that do not fit |
| 14 | A product role allows its own product, at the level it names (edit or read), and nothing else. | Covered | Role table: `area` and the commands of Edit or Read |
| 15 | A role that states exceptions, such as SSL/TLS, Caching, Performance, Page Rules, and Customization ("except for DNS and Firewall"), allows all at its scope but those. | Covered | Grant at `account`, excluding the stated areas inside the role |
| 16 | An Administrator does all a Super Administrator does, apart from members, account tokens, changes to the billing profile and the security settings, and putting the account in an Organization; it reads the billing profile. | Covered | Grant at `account`, with the role's exclusions |
| 17 | Administrator Read Only reads all of the account apart from members and account tokens, and changes nothing. | Covered | `load` at `account`, excluding two areas |
| 18 | A Domain Administrator has all of its domains, and reads the account-wide Firewall, Access and Workers resources. | Covered | Grant at `zone`, and `load` on three areas at `level: account` |
| 19 | A member has every policy given to them and every policy of their account's user groups they are in. | Covered | Merge; group links followed |
| 20 | A denying member policy refuses what the member's other policies allow, apart from its roles' own exceptions; a Super Administrator role denied on the account makes no Super Administrator. | Covered | Exclusion of the denied grants around the membership, with the exceptions put back by `Policy.both`; the membership's own policies read for a deny |
| 21 | A user group synced by SCIM, and who is in it, is not changed from the dashboard or the API. | Covered | Exclusion of `source: scim` with `channel` dashboard or API |
| 22 | Cloudflare's account team edits an account only while the editing permission a Super Administrator turned on lasts. | Computed fact | `editingWindowOpen`: the time now before the end |
| 23 | Cloudflare's account team does nothing that only a Super Administrator may do. | Covered | The Administrator's exclusions on the team's grant |

### Organizations

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 24 | An Organization Super Administrator is Super Administrator of every account in the Organization, without membership of it, under each account's two-factor enforcement and API access setting. | Covered | Organization record followed to its accounts; Super Administrator's grant at each, with the account's exclusions |
| 25 | A Distributor Organization's access reaches its child Organizations and their accounts. | Covered | Child links followed |
| 26 | An Organization Super Administrator manages the Organization, and invites and removes its Super Administrators, and those of the Organizations below it. | Covered | Grants on `organisations` and `orgMembers` for each Organization reached |
| 27 | An Organization's kind is set when it is created, and is not changed. | Covered | The kind the Organization's record stores written into the grant, so both sides of an update must have it |
| 28 | Through the API, reading, updating or deleting an Organization, and managing its members, take the Global API Key. | Covered | Default deny: no permission group grants these, so no token is allowed them |
| 29 | Accepting an Organization invitation, and creating an Organization, take two-factor authentication or SSO. | Computed fact | `twoFactor: yes`, or `ssoDomainUser: yes`, which rests on part of the address |
| 30 | The invitee's own user token accepts an Organization invitation, with no further permission. | Covered | Token pattern `cmd: accept` with `member` the token's owner and the token's restrictions, put with the owner's policy |
| 31 | Only a Super Administrator of an Enterprise account creates an Enterprise Organization. | Covered | Pattern from a Super Administrator membership of an account whose plan is Enterprise |
| 32 | A user one of whose Enterprise accounts is already in an Organization creates none. | Covered | The account's record, followed from the membership, gives an exclusion when Enterprise and in an Organization |
| 33 | A user creates one Enterprise Organization at most. | Covered | The Organization record that names the user as creator gives an exclusion |
| 34 | A company has one Enterprise Organization at most. | Covered | `companyOrganisation`, followed from the company's record; one exclusion with the star |
| 35 | Through the API, an Organization is created with the Global API Key, or a user token holding User Details Write. | Covered | User Details Write grants creating an Organization; other groups do not |
| 36 | A Distributor Organization's Super Administrators create MSSP Organizations under it. | Covered | Grant of `create` with `orgKind: mssp` and `parentOrganisation` the Distributor |
| 37 | An MSSP Organization nests sub-Organizations five levels deep at most. | Computed fact | `withinNestingLimit`: a depth compared with five |
| 38 | An Enterprise Organization creates five Free accounts at most. | Computed fact | `belowFreeAccountLimit`: a count compared with five |
| 39 | The Super Administrators of an MSSP Organization, and of its Distributor, create customer accounts in it, without that limit. | Covered | Grant of `create` on `accounts` with the `organisation`, by kind |
| 40 | API tokens and OAuth tokens do not create accounts in an Organization. | Covered | Exclusion of `credential` with `organisation: *` |
| 41 | An account's Super Administrator adds it to an Organization, only if it belongs to none. | Covered | Exclusion of `organisation: *`, the key's absence; the Administrator's exclusion of `addToOrganisation` |
| 42 | Only a Super Administrator of the Organization that takes the account adds it. | Covered | `addAccount` with `orgKind: enterprise`, granted by the Organization membership |
| 43 | MSSP and Distributor Organizations take in no existing account, by adding it or by a move. | Covered | `addAccount` granted only for `orgKind: enterprise`; `moveAccount` only for `organisationKind: mssp` |
| 44 | A Distributor's Super Administrators move accounts between its MSSP Organizations; an account of an Enterprise Organization does not move. | Covered | `moveAccount` on the account and `receiveAccount` on the Organization, granted from a Distributor membership with `organisationKind: mssp` and `orgKind: mssp` |
| 45 | A move stays within one Distributor. | Covered | The Distributor's id written as both `distributor` and `targetDistributor` |

### API tokens

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 46 | A token acts only on the resources its policies include: one account, all accounts, one zone, all zones of an account, or all zones. | Covered | Token grant at `account`, `zone` or the star |
| 47 | A resource a token policy excludes is out of that policy's reach. | Covered | Exclusion inside the token policy |
| 48 | A denying token policy refuses what the token's allowing policies allow. | Covered | Exclusion around the token |
| 49 | A permission group grants its area on resources of its own level (user, account, zone, bucket), with Read or with Edit: Account Settings Edit manages members, and API Tokens Edit creates user tokens. | Covered | `area` and `level` in the pattern; commands of Read or Edit |
| 50 | A token's user permissions act on its own user only. | Covered | `ownerUser` written as the token's owner |
| 51 | A user token does no more than its user may, and nothing once the user has left the account. | Covered | `Policy.both` with the owner's policy, built fresh |
| 52 | A Global API Key has all its user's access, once the user's email address is verified. | Covered | `Policy.both` of the user's policy and `emailVerified: yes` |
| 53 | A token with a client IP address filter is used only from an address the filter allows, accepting an invitation included, apart from verifying a user token. | Computed fact | `clientIpAllowed`: the address within the ranges |
| 54 | A token, verifying it and accepting an invitation included, or an R2 temporary credential, is used only between its start and its end. | Computed fact | `withinValidity`: the time now between two times |
| 55 | Only a Super Administrator, or a member with API Token Provisioning, creates account tokens. | Covered | Role table: `create` on `accountTokens` |
| 56 | A member gives a token a permission on a named resource only if they hold it there. | Covered | Each permission of the token asked as its own question |
| 57 | A member gives a token a permission on all zones of an account only if they hold it on the account, with no zone of it denied. | Covered | The account's zones listed as `inZone_<zone>: yes`; denials written at those keys too |
| 58 | A Super Administrator manages every account token; another member, only those they created. | Covered | `createdBy` written as the member |
| 59 | An account token acts with its own permissions in its own account only, whoever made it, and verifies itself there. | Covered | The token's account in every pattern, the verifying one included; no `Policy.both` with the creator |

### Resources in an account

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 60 | A token scoped to named R2 buckets acts on the objects of those buckets only. | Covered | Token grant at `bucket` |
| 61 | R2 bucket permissions act only through the S3-compatible API, not the REST API. | Covered | `channel: s3` in every pattern of a bucket group |
| 62 | An R2 temporary credential acts on its one bucket, with its operations, on its object keys, and no more than its parent token, a user or an account token. | Covered | Grant at `bucket` with listed `cmd` and `objectKey`; `Policy.both` with the parent |
| 63 | An R2 temporary credential limited to prefixes acts on the objects whose keys start with one of them. | Computed fact | `withinPrefixes`: a prefix of the key |

### Sign-in

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 64 | A user whose email address is in a domain with an enabled SSO connector uses the dashboard only signed in through its identity provider. | Computed fact | `ssoDomainUser`, which rests on part of the address; then a grant of `signIn: sso` |
| 65 | An SSO connector is enabled only if no other account has one enabled for the same email domain. | Covered | `domainConnector`, followed from the domain's record; one exclusion of `enableConnector` with the star |
| 66 | An SSO connector is enabled only once its domain is verified. | Covered | Exclusion of `enableConnector` with `verification: pending` |

## Failings

**No order: times and addresses.** Rules 22, 53 and 54. The rule would
have to say that the time now is before a token's end, after its start, or
before the end of the account team's window, and that a client's address
lies in a range. No policy puts two numbers in order
(`Policy.no_policy_orders_two_numbers`), and so none checks an expiry
(`no_policy_checks_expiry`) or a range (`no_policy_checks_address_range`).
The way round: the application compares, and passes `withinValidity`,
`editingWindowOpen` or `clientIpAllowed`.

**Counting.** Rules 37 and 38. The rule would have to count the levels an
MSSP sub-Organization sits below its MSSP, and the Free accounts an
Enterprise Organization has created, and compare each with five. A count is
not stored, and a limit above one is a number, which is not written out
(`Policy.no_policy_orders_two_keys`). The way round: the application
counts, and passes `withinNestingLimit` or `belowFreeAccountLimit`. The
limits of one Enterprise Organization for each user and for each company
(rules 33 and 34), and of one enabled connector for each domain (rule 65),
are not counts: the user's own record gives the exclusion, or the record
that names the one passes it as a stored fact.

**Part of a text.** Rules 29, 63 and 64. The rule would have to ask
whether an object key starts with a prefix, and whether an email address
ends with a domain that has an enabled SSO connector. A policy tests a
value for equality and nothing else: no policy asks for a prefix
(`no_policy_checks_prefix`, from `Policy.no_policy_tests_prefix`) or for
the end of an address (`no_policy_checks_email_domain`, from
`Policy.no_policy_tests_property`). The way round: the application works
out `withinPrefixes`, and `emailDomain`, which it follows to the domain's
record to pass `ssoDomainUser`.

**The star is not a value.** Rule 62. An R2 object key may be the text
`*`. Written from a record into a pattern, `*` is read as the star, and
the pattern takes any object: no policy asks for the text `*` itself
(`Policy.no_policy_asks_for_star`). The way round, taken here: the
application writes every object key with the mark `key:` before it, in the
credential's record and in the entity, so that a key of `*` is `key:*`.
The rule stays covered on that term.

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1 to 21, 23 to 28, 30 to 36, 39 to 52, 55 to 62, 65, 66 | 58 |
| Computed fact | 22, 29, 37, 38, 53, 54, 63, 64 | 8 |
| Not covered | none | 0 |

58 of 66 rules are covered: 58 / 66 = 87.88%, so 88%. With computed facts,
66 of 66: 66 / 66 = 100%.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.Cloudflare
```

The build passes with no warning. Every example is a proof by `decide`.
The Lean is [`SenecaAccess/Coverage/Cloudflare.lean`](../../SenecaAccess/Coverage/Cloudflare.lean).
