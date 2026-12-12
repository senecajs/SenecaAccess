import SenecaAccess.Coverage.Basic

/-!
# Coverage: the permission model of Cloudflare

Who may do what to a Cloudflare account and its resources, as Cloudflare's
documentation states it on 7 December 2026: account members and their
invitations, roles scoped to the account, to domains, to domain groups and
to single resources, member policies that allow or deny, user groups,
Organizations and their tiers, user API tokens, account API tokens, the
Global API Key, R2 bucket scopes and temporary credentials, and the sign-in
an account or an email domain requires. `docs/coverage/cloudflare.md`
lists the 66 rules and the pages they come from; this file has a section
for each.

**The world.** The accounts `acme`, `beta` and `eta` are on the Enterprise
plan, `gamma` and `delta` on the Free plan. `acme` has the zones `z1`, `z2`
and `z3`, and the domain group `prod` of `z1` and `z3`; `beta` has the zone
`zb`, enforces two-factor authentication and turns API access off. The
Enterprise Organization `orgAcme` holds `acme`. The Distributor
Organization `dist` holds the MSSP Organizations `mssp`, which holds
`gamma`, and `msspB`. Users hold memberships, Organization memberships and
tokens; each is a record of `World`.

**The policy of an actor.** `policyOf` builds it, for a principal: a user
signed in, a user token, an account token, a Global API Key, an R2
temporary credential, or Cloudflare's account team. It goes record by
record. A membership gives the patterns of its roles, put at the places its
scope names, one for each zone a domain or a domain group names; it follows
a domain group to its zones and a user group to its policies, each within
the membership's account. An Organization membership follows the
Organization to its accounts and down to its child Organizations. A record
may also take away: a denying policy, an Organization the user created, an
Enterprise account of theirs already in an Organization. A user token
gives its own patterns, put with its owner's by `Policy.both`. Fixed
exclusions that hold for every principal are put around the whole, then
the guard on the facts of the call, and the sign-in an SSO domain
requires last. Every key a policy names is fixed by
the kind of record, and every id is a value.

**What a check is passed.** Three queries, each key under its mark.

* The message, with no mark: what is asked, the command (`cmd`) and the
  area of the entity (`area`), and, where the actor holds several records of
  one kind, the one acted under (`account` for creating an Organization).
* The facts about the actor: the actor's record, under `@actor.`
  (`@actor.id`, `@actor.email_verified` and `@actor.two_factor`), and the
  system values the core fills for the request, under `$`: the channel the
  call came by (`$channel`), the credential that authenticated it
  (`$credential`) and how the session signed in (`$sign_in`). For an
  account token or the account team, which are no user, there is no
  record, and the facts are the system values alone. The credential
  also decides whose policy is checked, with no pattern testing it: each
  kind of principal has a policy of its own (`policyOf`). The analysis
  takes the core to fill `$credential` in agreement with the principal
  whose policy it checks, and rule 40 rests on that.
* The entity's facts: its own fields, as `@account` and `@zone`; the named
  records it is passed with, as `@account.two_factor_enforced` for the
  account it is in, each with the key that says it was passed, as
  `@account.`; and the derived values of the check, as `%sso_domain_user`
  and `%within_validity`.

Every check is passed the four records that an exclusion tests, `account`,
`group`, `role` and `domain` (`passed`), with no fields where the entity
has none. A record that is not passed counts as left out, so an exclusion
that tests it applies wherever the rest of its pattern matches. A field
missing from a record that was passed is absent, and an exclusion that
tests it does not apply: that each record has a value for each field
tested rests on the application. For the fields of the actor's record the
policy holds it itself: a grant with the star asks that each has a value
(`userFacts`), so a check passed without one is refused. A system value
that the core did not fill counts as met in an exclusion, as a missing
derived value does. A grant asks besides that the core filled the channel
and the credential (`callFacts`), so a call without them is refused even
where no exclusion tests them. A field that its own message writes,
such as an account's Organization or its two-factor enforcement, is not
written by a plain `update` in another area: that is the application's
part, as no pattern keeps a field as it is stored
(`Policy.AllowsOperation.update_mix`). An R2 object key is written with the fixed prefix `key:`
before it, in the entity and in the records, so that no stored key is read
as the star.

The check tests every name the analysis passes, on seven conditions
(`WellNamed`), and the names meet them: each field of the actor's record,
of an entity and of each record has a field name, each record has a field
name for its name, no two records are passed under one name, none with the
entity is named `actor`, and each derived value's name is a name. Where a
name breaks one of these, the check gives an error that names it, and no
answer (`Policy.check`). The check does not test the names of the system
values, which the core fills. A list is checked one entity at a time, each
as the load of that entity (`Policy.visible`).

**Reading the file.** One section for each rule of the page, in its
order, with an allowed case and a refused near miss, each proved by
`decide`. Where an action bears on several records, each is asked on its
own, and the action goes ahead only when every answer is yes.
-/

set_option maxRecDepth 8192

namespace SenecaAccess.Coverage.Cloudflare

open Patrun

/-! ## The records -/

/-- Whether an invitation has been accepted. -/
inductive Status where
  /-- Invited, and not yet accepted. -/
  | pending
  /-- Accepted. -/
  | accepted

/-- A member's own setting for API access to the account. -/
inductive ApiAccess where
  /-- Follow the account's setting. -/
  | accountDefault
  /-- Always allow API access. -/
  | allow
  /-- Always block API access. -/
  | block

/-- Whether a member policy, or a token policy, allows or denies. -/
inductive PolicyEffect where
  /-- The policy allows. -/
  | allow
  /-- The policy denies. -/
  | deny

/-- The roles of the world, by Cloudflare's names for them. -/
inductive Role where
  /-- Super Administrator - All Privileges (account-scoped). -/
  | superAdministrator
  /-- Administrator (account-scoped). -/
  | administrator
  /-- Administrator Read Only (account-scoped). -/
  | administratorReadOnly
  /-- DNS (account-scoped). -/
  | dns
  /-- Firewall (account-scoped). -/
  | firewall
  /-- Billing (account-scoped). -/
  | billing
  /-- Cloudflare Access (account-scoped). -/
  | cloudflareAccess
  /-- Cloudflare R2 Admin (account-scoped). -/
  | r2Admin
  /-- Cloudflare R2 Read (account-scoped). -/
  | r2Read
  /-- API Token Provisioning (account-scoped). -/
  | apiTokenProvisioning
  /-- SSL/TLS, Caching, Performance, Page Rules, and Customization
  (account-scoped). -/
  | sslTlsCaching
  /-- Domain DNS (domain-scoped). -/
  | domainDns
  /-- Domain Administrator (domain-scoped). -/
  | domainAdministrator
  /-- Cloudflare Access App Admin (resource-scoped). -/
  | accessAppAdmin

/-- The scope of a member policy. -/
inductive Scope where
  /-- The whole account. -/
  | account
  /-- One domain (zone). -/
  | domain (zone : Value)
  /-- A domain group, by its id. -/
  | domainGroup (group : Value)
  /-- One resource, by its id. -/
  | resource (id : Value)

/-- A member policy: roles, at a scope, allowed or denied. -/
structure MemberPolicy where
  /-- Allow or deny. -/
  effect : PolicyEffect
  /-- The roles (permission groups) of the policy. -/
  roles : List Role
  /-- Where the roles apply. -/
  scope : Scope

/-- A user's membership of an account. -/
structure Membership where
  /-- The member. -/
  user : Value
  /-- The account. -/
  account : Value
  /-- Whether the invitation has been accepted. -/
  status : Status
  /-- The member's own API access setting. -/
  apiAccess : ApiAccess
  /-- The policies given to the member directly. -/
  policies : List MemberPolicy
  /-- The user groups the member is in, by id. -/
  groups : List Value

/-- A user group of an account, with its policies. -/
structure UserGroup where
  /-- The account the group belongs to. -/
  account : Value
  /-- The group's id. -/
  id : Value
  /-- The policies every member of the group receives. -/
  policies : List MemberPolicy

/-- A domain group: a named set of domains of one account. -/
structure DomainGroup where
  /-- The account the group belongs to. -/
  account : Value
  /-- The group's id. -/
  id : Value
  /-- The zones in the group. -/
  zones : List Value

/-- A zone of an account. -/
structure Zone where
  /-- The account the zone is in. -/
  account : Value
  /-- The zone's id. -/
  id : Value

/-- The plan of an account, which decides who may create an Organization. -/
inductive Plan where
  /-- The Free plan. -/
  | free
  /-- The Enterprise plan. -/
  | enterprise

/-- An account record. -/
structure Account where
  /-- The account's id. -/
  id : Value
  /-- Its plan. -/
  plan : Plan
  /-- The Organization it belongs to, if any. -/
  organisation : Option Value

/-- The kind of an Organization, set when it is created. -/
inductive OrgKind where
  /-- An Enterprise Organization: one tier of accounts. -/
  | enterprise
  /-- A Distributor Organization, above MSSP Organizations. -/
  | distributor
  /-- An MSSP Organization, or a sub-Organization of one. -/
  | mssp

/-- An Organization: its kind, its accounts, its child Organizations, and
the user who created it. -/
structure Organisation where
  /-- The Organization's id. -/
  id : Value
  /-- Its kind. -/
  kind : OrgKind
  /-- The accounts it holds directly. -/
  accounts : List Value
  /-- Its child Organizations, by id. -/
  children : List Value
  /-- The user who created it. -/
  creator : Value

/-- A user's membership of an Organization, as Organization Super
Administrator, the only Organization role. -/
structure OrgMembership where
  /-- The member. -/
  user : Value
  /-- The Organization. -/
  organisation : Value
  /-- Whether the invitation has been accepted. -/
  status : Status

/-- The level of resource a permission group, or a token resource, is for. -/
inductive Level where
  /-- The user who owns the token. -/
  | user
  /-- An account. -/
  | account
  /-- A zone. -/
  | zone
  /-- An R2 bucket. -/
  | bucket

/-- The permission groups of the world's tokens, by Cloudflare's names. -/
inductive PermissionGroup where
  /-- Zone > DNS Write. -/
  | dnsWrite
  /-- Zone > Analytics Read. -/
  | analyticsRead
  /-- Account > Account Analytics Read. -/
  | accountAnalyticsRead
  /-- Account > Account Settings Write. -/
  | accountSettingsWrite
  /-- User > API Tokens Write. -/
  | apiTokensWrite
  /-- User > User Details Write. -/
  | userDetailsWrite
  /-- Workers R2 Storage Bucket Item Write (bucket). -/
  | r2BucketItemWrite
  /-- Workers R2 Storage Bucket Item Read (bucket). -/
  | r2BucketItemRead

/-- A resource a token policy includes or excludes. -/
inductive TokenResource where
  /-- The token's own user. -/
  | user
  /-- All accounts. -/
  | allAccounts
  /-- One account. -/
  | account (id : Value)
  /-- All zones in all accounts. -/
  | allZones
  /-- All zones of one account. -/
  | zonesOf (account : Value)
  /-- One zone of an account. -/
  | zone (account id : Value)
  /-- One R2 bucket, by its resource id. -/
  | bucket (id : Value)

/-- A policy of a token: permission groups on resources, allowed or
denied, with resources excluded. -/
structure TokenPolicy where
  /-- Allow or deny. -/
  effect : PolicyEffect
  /-- The permission groups. -/
  groups : List PermissionGroup
  /-- The resources included. -/
  includes : List TokenResource
  /-- The resources excluded. -/
  excludes : List TokenResource

/-- A user API token. -/
structure UserToken where
  /-- The token's id. -/
  id : Value
  /-- The user who owns it. -/
  owner : Value
  /-- Its policies. -/
  policies : List TokenPolicy
  /-- Whether it has a client IP address filter. -/
  ipFilter : Bool
  /-- Whether it has a start or an end date. -/
  dated : Bool

/-- An account API token. -/
structure AccountToken where
  /-- The token's id. -/
  id : Value
  /-- The account that owns it. -/
  account : Value
  /-- The member who created it. -/
  createdBy : Value
  /-- Its policies. -/
  policies : List TokenPolicy
  /-- Whether it has a client IP address filter. -/
  ipFilter : Bool
  /-- Whether it has a start or an end date. -/
  dated : Bool

/-- An R2 temporary credential, made from a user or an account token. -/
structure TempCredential where
  /-- The credential's id. -/
  id : Value
  /-- The token it is made from. -/
  parent : Value
  /-- The one bucket it is bound to. -/
  bucket : Value
  /-- The S3 operations it permits. -/
  actions : List Value
  /-- The exact object keys it is limited to, if any, each with the prefix
  `key:` before it. -/
  objects : List Value
  /-- Whether it is limited to prefixes of object keys. -/
  prefixes : Bool

/-- Every record the policy of an actor is built from. -/
structure World where
  /-- The accounts. -/
  accounts : List Account
  /-- The zones. -/
  zones : List Zone
  /-- The account memberships. -/
  memberships : List Membership
  /-- The user groups. -/
  userGroups : List UserGroup
  /-- The domain groups. -/
  domainGroups : List DomainGroup
  /-- The Organizations. -/
  organisations : List Organisation
  /-- The Organization memberships. -/
  orgMemberships : List OrgMembership
  /-- The user API tokens. -/
  userTokens : List UserToken
  /-- The account API tokens. -/
  accountTokens : List AccountToken
  /-- The R2 temporary credentials. -/
  tempCredentials : List TempCredential
  /-- The accounts that have given Cloudflare's account team editing access. -/
  teamAccess : List Value

/-- Who is acting. -/
inductive Principal where
  /-- A user signed in to the dashboard or the API. -/
  | session (user : Value)
  /-- A user API token, by id. -/
  | userToken (id : Value)
  /-- An account API token, by id. -/
  | accountToken (id : Value)
  /-- A user's Global API Key. -/
  | globalKey (user : Value)
  /-- An R2 temporary credential, by id. -/
  | tempCredential (id : Value)
  /-- Cloudflare's account team. -/
  | accountTeam

/-! ## The fixed tables -/

/-- The commands of reading. -/
def readCommands : List Value := ["load"]

/-- The commands of editing: Cloudflare's Edit is create, read, update,
delete and list. A list is checked as the load of each entity it returns,
so it needs no command of its own. -/
def editCommands : List Value := ["load", "create", "update", "remove"]

/-- The commands that change something, named actions among them. -/
def changeCommands : List Value := ["create", "update", "remove", "enableConnector"]

/-- The S3 operations of reading objects. -/
def objectReadActions : List Value := ["GetObject", "HeadObject", "ListObjectsV2"]

/-- The S3 operations of reading and writing objects. -/
def objectWriteActions : List Value :=
  objectReadActions ++ (["PutObject", "DeleteObject"] : List Value)

/-- One pattern for each command, with the given pairs. -/
def onCommands (commands : List Value) (pairs : Pattern) : Permission :=
  commands.map fun command => ("cmd", command) :: pairs

/-- Changing anything in the given areas. -/
def changesTo (areas : List Value) : Permission :=
  areas.flatMap fun area => onCommands changeCommands [("area", area)]

/-- The settings only a Super Administrator changes: two-factor
enforcement, the account team's editing access, SSO connectors and domain
groups. -/
def securityAreas : List Value :=
  ["twoFactorEnforcement", "teamAccess", "ssoConnectors", "domainGroups"]

/-- Accepting an invitation is the invitee's alone: no role grants it. -/
def reservedActions : Permission := [[("cmd", "accept")]]

/-- What only a Super Administrator of an account does with it: put it in
an Organization. -/
def superAdministratorActions : Permission := [[("cmd", "addToOrganisation")]]

/-- The actions on accounts and Organizations that an Organization grants
only by its kind. -/
def accountActions : Permission :=
  [[("cmd", "addAccount")], [("cmd", "receiveAccount")], [("cmd", "moveAccount")],
    [("cmd", "addToOrganisation")]]

/--
What each role grants, at a place: `location` is the pairs that name the
account, the zone or the resource of the policy's scope. `user` and
`account` are the member and the account of the membership.
-/
def roleGrants (user account : Value) (location : Pattern) : Role → Permission
  | .superAdministrator => [location]
  | .administrator => [location]
  | .administratorReadOnly => onCommands readCommands location
  | .dns => onCommands editCommands (("area", "dns") :: location)
  | .firewall => onCommands editCommands (("area", "firewall") :: location)
  | .billing => onCommands editCommands (("area", "billingProfile") :: location)
  | .cloudflareAccess => onCommands editCommands (("area", "access") :: location)
  | .r2Admin =>
    onCommands objectWriteActions (("area", "r2objects") :: location) ++
      onCommands editCommands (("area", "r2buckets") :: location)
  | .r2Read =>
    onCommands objectReadActions (("area", "r2objects") :: location) ++
      onCommands readCommands (("area", "r2buckets") :: location)
  | .apiTokenProvisioning =>
    (("cmd", "create") :: ("area", "accountTokens") :: location) ::
      onCommands editCommands (("area", "accountTokens") :: ("@created_by", user) :: location)
  | .sslTlsCaching => onCommands editCommands location
  | .domainDns => onCommands editCommands (("area", "dns") :: location)
  | .domainAdministrator =>
    location :: ((["firewall", "access", "workers"] : List Value).flatMap fun area =>
      onCommands readCommands [("area", area), ("@level", "account"), ("@account", account)])
  | .accessAppAdmin => onCommands editCommands (("area", "access") :: location)

/--
What each role leaves out of its own grant. A Super Administrator manages
members and domain groups only with a verified email address, and moves no
account (a Distributor does). An Administrator neither manages members,
edits the billing profile, reaches account tokens, changes the security
settings nor puts the account in an Organization. Administrator Read Only
reads neither members nor account tokens. The SSL/TLS role edits neither
DNS nor Firewall, nor what an Administrator may not.
-/
def roleExclusions : Role → Permission
  | .superAdministrator =>
    [[("area", "members"), ("@actor.email_verified", false)],
      [("area", "domainGroups"), ("@actor.email_verified", false)], [("cmd", "moveAccount")]]
  | .administrator =>
    ([[("area", "members")], [("area", "accountTokens")], [("cmd", "moveAccount")]] : Permission) ++
      superAdministratorActions ++ changesTo ("billingProfile" :: securityAreas)
  | .administratorReadOnly => [[("area", "members")], [("area", "accountTokens")]]
  | .sslTlsCaching =>
    ([[("area", "dns")], [("area", "firewall")], [("area", "members")],
      [("area", "accountTokens")], [("area", "billingProfile")], [("cmd", "moveAccount")]] :
        Permission) ++
      superAdministratorActions ++ changesTo securityAreas
  | _ => []

/-- What a role's grant leaves to others, which a deny of the role therefore
does not take away. A Super Administrator's verified email address is not
such a thing: it is a condition on the member, and a deny of the role
refuses members and domain groups whatever the address. -/
def roleExceptions : Role → Permission
  | .superAdministrator => [[("cmd", "moveAccount")]]
  | role => roleExclusions role

/-- Whether a role is Super Administrator. -/
def isSuperAdministrator : Role → Bool
  | .superAdministrator => true
  | _ => false

/-- Whether a member policy allows. -/
def MemberPolicy.allows (policy : MemberPolicy) : Bool :=
  match policy.effect with
  | .allow => true
  | .deny => false

/-- Whether a member policy allows the Super Administrator role. -/
def MemberPolicy.givesSuper (policy : MemberPolicy) : Bool :=
  policy.allows && policy.roles.any isSuperAdministrator

/-- Whether a member policy denies the Super Administrator role on the whole
account. -/
def MemberPolicy.deniesSuper (policy : MemberPolicy) : Bool :=
  !policy.allows && policy.roles.any isSuperAdministrator &&
    match policy.scope with
    | .account => true
    | _ => false

/-- Whether a membership's policies make a Super Administrator: one allows
the role, and none denies it on the account, since a deny wins. -/
def holdsSuper (policies : List MemberPolicy) : Bool :=
  policies.any MemberPolicy.givesSuper && !policies.any MemberPolicy.deniesSuper

/-- Whether a plan is Enterprise. -/
def Plan.isEnterprise : Plan → Bool
  | .enterprise => true
  | .free => false

/-- Whether an Organization is an Enterprise Organization. -/
def OrgKind.isEnterprise : OrgKind → Bool
  | .enterprise => true
  | _ => false

/-- The value an Organization's kind is written as. -/
def OrgKind.name : OrgKind → Value
  | .enterprise => "enterprise"
  | .distributor => "distributor"
  | .mssp => "mssp"

/-- The value a level is written as. -/
def Level.name : Level → Value
  | .user => "user"
  | .account => "account"
  | .zone => "zone"
  | .bucket => "bucket"

/-- Whether a permission group of one level applies to a resource of
another: only to its own. -/
def Level.same : Level → Level → Bool
  | .user, .user => true
  | .account, .account => true
  | .zone, .zone => true
  | .bucket, .bucket => true
  | _, _ => false

/-- The areas of a permission group. Account Settings covers the account's
members, as the members API accepts it. -/
def PermissionGroup.areas : PermissionGroup → List Value
  | .dnsWrite => ["dns"]
  | .analyticsRead => ["analytics"]
  | .accountAnalyticsRead => ["analytics"]
  | .accountSettingsWrite => ["accounts", "members"]
  | .apiTokensWrite => ["apiTokens"]
  | .userDetailsWrite => ["userDetails"]
  | .r2BucketItemWrite => ["r2objects"]
  | .r2BucketItemRead => ["r2objects"]

/-- The level of a permission group. -/
def PermissionGroup.level : PermissionGroup → Level
  | .dnsWrite => .zone
  | .analyticsRead => .zone
  | .accountAnalyticsRead => .account
  | .accountSettingsWrite => .account
  | .apiTokensWrite => .user
  | .userDetailsWrite => .user
  | .r2BucketItemWrite => .bucket
  | .r2BucketItemRead => .bucket

/-- The commands of a permission group: Read or Edit, or the S3 operations
of a bucket group. -/
def PermissionGroup.commands : PermissionGroup → List Value
  | .dnsWrite => editCommands
  | .analyticsRead => readCommands
  | .accountAnalyticsRead => readCommands
  | .accountSettingsWrite => editCommands
  | .apiTokensWrite => editCommands
  | .userDetailsWrite => editCommands
  | .r2BucketItemWrite => objectWriteActions
  | .r2BucketItemRead => objectReadActions

/-- The pairs a permission group adds besides its area and level: a bucket
group works only through the S3 API, the channel `$channel: s3`, a system
value. -/
def PermissionGroup.channel : PermissionGroup → Pattern
  | .r2BucketItemWrite => [("$channel", "s3")]
  | .r2BucketItemRead => [("$channel", "s3")]
  | _ => []

/-- What a permission group grants besides its own area: User Details Write
creates an Organization. -/
def PermissionGroup.extraGrants : PermissionGroup → Permission
  | .userDetailsWrite => [[("cmd", "create"), ("area", "organisations")]]
  | _ => []

/-- The level of a token resource. -/
def TokenResource.level : TokenResource → Level
  | .user => .user
  | .allAccounts => .account
  | .account _ => .account
  | .allZones => .zone
  | .zonesOf _ => .zone
  | .zone _ _ => .zone
  | .bucket _ => .bucket

/-- The pairs that name a token resource. The user resource is always the
token's owner: a token can name no other user. -/
def TokenResource.pairs (owner : Value) : TokenResource → Pattern
  | .user => [("@owner_user", owner)]
  | .allAccounts => [("@account", "*")]
  | .account id => [("@account", id)]
  | .allZones => [("@zone", "*")]
  | .zonesOf id => [("@account", id)]
  | .zone parent id => [("@account", parent), ("@zone", id)]
  | .bucket id => [("@bucket", id)]

/-! ## Building the policy of an actor -/

/-- The zones of a domain group of an account, by following the group's
record. -/
def zonesOfGroup (domainGroups : List DomainGroup) (account group : Value) : List Value :=
  (domainGroups.filter fun candidate => candidate.account == account && candidate.id == group)
    |>.flatMap (·.zones)

/-- The places a scope names, each with the account: the account, a zone,
each zone of a domain group, or a resource. -/
def locationsOf (domainGroups : List DomainGroup) (account : Value) : Scope → List Pattern
  | .account => [[("@account", account)]]
  | .domain zone => [[("@account", account), ("@zone", zone)]]
  | .domainGroup group =>
    (zonesOfGroup domainGroups account group).map fun zone =>
      [("@account", account), ("@zone", zone)]
  | .resource id => [[("@account", account), ("@resource", id)]]

/-- What an allowing member policy allows: each role at each place, with
the role's own exclusions and the reserved actions. -/
def allowedPart (world : World) (user account : Value) (policy : MemberPolicy) : Policy :=
  Policy.merge (policy.roles.flatMap fun role =>
    (locationsOf world.domainGroups account policy.scope).map fun location =>
      (Policy.grant (roleGrants user account location role)).excluding
        (roleExclusions role ++ reservedActions))

/-- What a denying member policy refuses for one of its roles: the role's
grants at each place its scope names. -/
def deniedGrants (world : World) (user account : Value) (scope : Scope) (role : Role) :
    Permission :=
  (locationsOf world.domainGroups account scope).flatMap fun location =>
    roleGrants user account location role

/-- A denying member policy, applied to what is allowed: for each role, what
the role grants is taken away, apart from the role's own exceptions
(`roleExceptions`), which it never granted and so does not deny. -/
def applyDenial (world : World) (user account : Value) (policy : MemberPolicy)
    (allowed : Policy) : Policy :=
  policy.roles.foldl (fun base role =>
    let refused := base.excluding (deniedGrants world user account policy.scope role)
    match roleExceptions role with
    | [] => refused
    | exceptions => refused.union (Policy.both base (.grant exceptions))) allowed

/-- The policies a membership holds: its own, and those of its account's
user groups it is in, found by following the group links. -/
def membershipPolicies (world : World) (membership : Membership) : List MemberPolicy :=
  membership.policies ++ membership.groups.flatMap fun group =>
    (world.userGroups.filter fun candidate =>
      candidate.account == membership.account && candidate.id == group).flatMap (·.policies)

/-- Two-factor enforcement: with it on for the account the entity is in, a
member without two-factor authentication is refused. It tests the record
`account`, which every check is passed, and the actor's record. -/
def twoFactorExclusion : Permission :=
  [[("@account.two_factor_enforced", true), ("@actor.two_factor", false)]]

/-- The member's API access setting, as an exclusion of API calls about the
account, which the channel of the call, the system value `$channel`, says.
The account's own setting is a field of the record `account`. -/
def apiExclusion (account : Value) : ApiAccess → Permission
  | .accountDefault =>
    [[("$channel", "api"), ("@account", account), ("@account.api_access", false)]]
  | .allow => []
  | .block => [[("$channel", "api"), ("@account", account)]]

/-- A pattern for a user with two-factor authentication, and one for a
user whose email domain has an enabled SSO connector. -/
def withTwoFactorOrSso (pairs : Pattern) : Permission :=
  [pairs ++ ([("@actor.two_factor", true)] : Pattern),
    pairs ++ ([("%sso_domain_user", true)] : Pattern)]

/-- The account a membership is of, by following its link. -/
def accountOf (world : World) (membership : Membership) : List Account :=
  world.accounts.filter fun candidate => candidate.id == membership.account

/-- Whether a membership is an accepted one that allows Super
Administrator. -/
def isSuperMembership (world : World) (membership : Membership) : Bool :=
  match membership.status with
  | .accepted => holdsSuper (membershipPolicies world membership)
  | .pending => false

/-- The patterns of creating an Enterprise Organization, which a Super
Administrator of an Enterprise account holds, with two-factor
authentication or SSO. A user may run Enterprise accounts of several
companies, so the message names the account acted under (`account`), and
the pattern asks for it; the record `company` passed is that account's
company's, which must have no Enterprise Organization yet
(`@company.has_enterprise_org: false`). -/
def organisationCreation (world : World) (membership : Membership) : Permission :=
  if isSuperMembership world membership &&
      (accountOf world membership).any (·.plan.isEnterprise) then
    withTwoFactorOrSso [("cmd", "create"), ("area", "organisations"),
      ("account", membership.account), ("@kind", "enterprise"),
      ("@company.has_enterprise_org", false)]
  else []

/--
The policy of one membership. A pending one lets the invitee accept it and
nothing else, with two-factor authentication under enforcement unless it
makes a Super Administrator. An accepted one allows what its allowing
policies allow, apart from what its denying policies deny, and lets the
member leave; two-factor enforcement and the API access setting apply to
all of it.
-/
def membershipPolicy (world : World) (membership : Membership) : Policy :=
  let policies := membershipPolicies world membership
  let user := membership.user
  let account := membership.account
  match membership.status with
  | .pending =>
    let accept : Policy := .grant
      [[("cmd", "accept"), ("area", "members"), ("@account", account), ("@member", user)]]
    if holdsSuper policies then accept
    else accept.excluding twoFactorExclusion
  | .accepted =>
    let allowed := Policy.merge
      ((policies.filter MemberPolicy.allows).map (allowedPart world user account))
    let kept := (policies.filter fun policy => !policy.allows).foldl
      (fun base policy => applyDenial world user account policy base) allowed
    let leaving : Policy := .grant [[("cmd", "remove"), ("area", "members"),
      ("@object", "member"), ("@account", account), ("@member", user)]]
    (((kept.union leaving).excluding twoFactorExclusion).excluding
      (apiExclusion account membership.apiAccess)).union
        (.grant (organisationCreation world membership))

/-- An Organization and those below it, by following the child links, as
deep as `depth`. -/
def organisationTree (organisations : List Organisation) : Nat → Value → List Organisation
  | 0, _ => []
  | depth + 1, id =>
    (organisations.filter fun candidate => candidate.id == id).flatMap fun organisation =>
      organisation :: organisation.children.flatMap (organisationTree organisations depth)

/-- What an Organization Super Administrator may do with any Organization
of their tree: manage it, as of the kind its record stores, and its
members. -/
def organisationGrants (organisation : Organisation) : Permission :=
  [ [("area", "organisations"), ("@id", organisation.id), ("@kind", organisation.kind.name)],
    [("area", "orgMembers"), ("@organisation", organisation.id)] ]

/-- What an Organization Super Administrator may do by the Organization's
kind. An Enterprise Organization creates accounts up to its limit and takes
in existing ones. A Distributor creates MSSP Organizations under it, and
moves accounts between the MSSP Organizations below it. An MSSP creates
accounts and nested MSSP Organizations. -/
def organisationActions (organisation : Organisation) : Permission :=
  match organisation.kind with
  | .enterprise =>
    [ [("cmd", "create"), ("area", "accounts"), ("@organisation", organisation.id),
        ("%below_free_account_limit", true)],
      [("cmd", "addAccount"), ("@kind", "enterprise"), ("@id", organisation.id)] ]
  | .distributor =>
    [ [("cmd", "create"), ("area", "organisations"), ("@kind", "mssp"),
        ("@parent", organisation.id)],
      [("cmd", "moveAccount"), ("@org.kind", "mssp"), ("@org.distributor", organisation.id),
        ("@target_org.distributor", organisation.id)],
      [("cmd", "receiveAccount"), ("@kind", "mssp"), ("@distributor", organisation.id)] ]
  | .mssp =>
    [ [("cmd", "create"), ("area", "accounts"), ("@organisation", organisation.id)],
      [("cmd", "create"), ("area", "organisations"), ("@kind", "mssp"),
        ("@parent", organisation.id), ("%within_nesting_limit", true)] ]

/--
The policy of an Organization membership. A pending one lets the invitee
accept it with two-factor authentication or SSO. An accepted one is Super
Administrator on every account of the Organization and of those below it,
under each account's two-factor enforcement and API access setting; it
manages each of those Organizations and their members, and does what each
one's kind allows.
-/
def organisationPolicy (world : World) (membership : OrgMembership) : Policy :=
  match membership.status with
  | .pending =>
    .grant (withTwoFactorOrSso [("cmd", "accept"), ("area", "orgMembers"),
      ("@organisation", membership.organisation), ("@member", membership.user)])
  | .accepted =>
    let tree := organisationTree world.organisations 7 membership.organisation
    (Policy.merge ((tree.flatMap (·.accounts)).map fun account =>
        (((Policy.grant [[("@account", account)]]).excluding
          (roleExclusions .superAdministrator ++ reservedActions)).excluding
          twoFactorExclusion).excluding (apiExclusion account .accountDefault))).union
      (((Policy.grant (tree.flatMap organisationGrants)).excluding
          (reservedActions ++ accountActions)).union
        (.grant (tree.flatMap organisationActions)))

/-- What every user may do to their own user: their tokens, memberships and
details, and deleting the user. -/
def selfPolicy (user : Value) : Policy :=
  .grant [[("@level", "user"), ("@owner_user", user)]]

/-- What a user's records take away: an Enterprise Organization once they
have created one, or once an Enterprise account they run is in one. -/
def userLimits (world : World) (user : Value) : Permission :=
  let creating : Pattern := [("cmd", "create"), ("area", "organisations"),
    ("@kind", "enterprise")]
  ((world.organisations.filter fun organisation =>
      organisation.creator == user && organisation.kind.isEnterprise).map
    fun _ => creating) ++
  ((world.memberships.filter fun membership =>
      membership.user == user && isSuperMembership world membership &&
        (accountOf world membership).any fun account =>
          account.plan.isEnterprise && account.organisation.isSome).map fun _ => creating)

/-- What a user's records allow: their own user, each of their
memberships, and each of their Organization memberships, apart from what
their records take away. -/
def userGrants (world : World) (user : Value) : Policy :=
  (Policy.merge ([selfPolicy user] ++
    (world.memberships.filter fun membership => membership.user == user).map
      (membershipPolicy world) ++
    (world.orgMemberships.filter fun membership => membership.user == user).map
      (organisationPolicy world))).excluding (userLimits world user)

/-- The fields of a user's own record that the exclusions test, which every
user has: whether the email address is verified, and whether two-factor
authentication is on. -/
def userFacts : Permission :=
  [[("@actor.email_verified", "*"), ("@actor.two_factor", "*")]]

/-- The policy of a user: what their records allow, for an actor record that
has a value for each field of `userFacts`. A check passed without one is
refused by the policy itself, so the exclusions that test them never miss.
Every principal that acts for a user goes through it: a session, a user
token, a Global API Key, and a temporary credential whose parent is a user
token. -/
def userPolicy (world : World) (user : Value) : Policy :=
  Policy.both (userGrants world user) (.grant userFacts)

/-- The pairs a token's restrictions add to each of its patterns: the
derived values that the client's address passes the filter and that the
time now is within the token's dates. -/
def restrictions (ipFilter dated : Bool) : Pattern :=
  (if ipFilter then ([("%client_ip_allowed", true)] : Pattern) else []) ++
    (if dated then ([("%within_validity", true)] : Pattern) else [])

/-- What a permission group grants on a resource: nothing unless the levels
agree. -/
def groupGrants (owner : Value) (group : PermissionGroup) (resource : TokenResource) :
    Permission :=
  if group.level.same resource.level then
    (group.areas.flatMap fun area => onCommands group.commands
      ([("area", area), ("@level", group.level.name)] ++ group.channel ++
        resource.pairs owner)) ++ group.extraGrants
  else []

/-- The grants of a token policy, on the resources it includes. -/
def TokenPolicy.grants (owner : Value) (policy : TokenPolicy) : Permission :=
  policy.includes.flatMap fun resource => policy.groups.flatMap fun group =>
    groupGrants owner group resource

/-- Whether a token policy allows. -/
def TokenPolicy.allows (policy : TokenPolicy) : Bool :=
  match policy.effect with
  | .allow => true
  | .deny => false

/--
The permissions of a token on their own: each allowing policy, apart from
the resources it excludes, and apart from whatever a denying policy denies.
`extra` is put with every pattern, as one pattern (`Permission.both`), which
gives each key once where the pattern does. A pattern that asks a key of
`extra` for another value gives none.
-/
def tokenPermissions (owner : Value) (policies : List TokenPolicy) (extra : Pattern) :
    Policy :=
  (Policy.merge ((policies.filter TokenPolicy.allows).map fun policy =>
      (Policy.grant (Permission.both (policy.grants owner) [extra])).excluding
        (policy.excludes.map (TokenResource.pairs owner)))).excluding
    ((policies.filter fun policy => !policy.allows).flatMap (TokenPolicy.grants owner))

/-- The policy of a user token: what both the token and its owner allow.
Verifying the token is held to its dates but not to its IP filter, and
accepting the owner's own Organization invitation needs no permission. -/
def userTokenPolicy (world : World) (token : UserToken) : Policy :=
  Policy.both
    (((tokenPermissions token.owner token.policies
        (restrictions token.ipFilter token.dated)).union
      (.grant [([("cmd", "verifyToken"), ("@token", token.id)] : Pattern) ++
        restrictions false token.dated])).union
      (.grant [([("cmd", "accept"), ("area", "orgMembers"), ("@member", token.owner)] :
        Pattern) ++ restrictions token.ipFilter token.dated]))
    (userPolicy world token.owner)

/-- The policy of an account token: its own permissions, in its own account
only, and verifying itself there, held to its filter and its dates. -/
def accountTokenPolicy (token : AccountToken) : Policy :=
  (tokenPermissions token.id token.policies
    (("@account", token.account) :: restrictions token.ipFilter token.dated)).union
  (.grant [([("cmd", "verifyToken"), ("@token", token.id), ("@account", token.account)] :
    Pattern) ++ restrictions token.ipFilter token.dated])

/-- The patterns of a temporary credential: its operations on its bucket,
limited to its objects or its prefixes, within its time. -/
def tempPatterns (credential : TempCredential) : Permission :=
  credential.actions.flatMap fun action =>
    let base : Pattern :=
      [("cmd", action), ("@bucket", credential.bucket), ("%within_validity", true)]
    if credential.objects.isEmpty && !credential.prefixes then [base]
    else credential.objects.map (fun key => base ++ ([("@object_key", key)] : Pattern)) ++
      (if credential.prefixes then [base ++ ([("%within_prefixes", true)] : Pattern)] else [])

/-- The policy of the tokens with an id, user tokens and account tokens. -/
def parentPolicy (world : World) (id : Value) : Policy :=
  (Policy.merge ((world.userTokens.filter fun token => token.id == id).map
    (userTokenPolicy world))).union
  (Policy.merge ((world.accountTokens.filter fun token => token.id == id).map
    accountTokenPolicy))

/-- The policy of each kind of principal, before the exclusions that hold
for all. -/
def principalPolicy (world : World) : Principal → Policy
  | .session user => userPolicy world user
  | .userToken id =>
    Policy.merge ((world.userTokens.filter fun token => token.id == id).map
      (userTokenPolicy world))
  | .accountToken id =>
    Policy.merge ((world.accountTokens.filter fun token => token.id == id).map
      accountTokenPolicy)
  | .globalKey user =>
    Policy.both (userPolicy world user) (.grant [[("@actor.email_verified", true)]])
  | .tempCredential id =>
    Policy.merge ((world.tempCredentials.filter fun credential => credential.id == id).map
      fun credential =>
        Policy.both (.grant (tempPatterns credential)) (parentPolicy world credential.parent))
  | .accountTeam =>
    Policy.merge (world.teamAccess.map fun account =>
      (Policy.grant [[("@account", account), ("%editing_window_open", true)]]).excluding
        (roleExclusions .administrator ++ reservedActions))

/-- What is synced by SCIM, a user group or its members, is not changed
from the dashboard or the API, which the system value `$channel` says. A
user group's own `@source`, and the `source` of the record `group` that a
place in a group is passed with, are always given. Every other entity is
passed the record `group` with no fields. -/
def scimLock : Permission :=
  (["create", "update", "remove"] : List Value).flatMap fun command =>
    (["dashboard", "api"] : List Value).flatMap fun channel =>
    [ [("cmd", command), ("@source", "scim"), ("$channel", channel)],
      [("cmd", command), ("@group.source", "scim"), ("$channel", channel)] ]

/-- A role is put only in a policy of its own kind of scope: the pairs of
role kind, a field of the record `role`, and scope type that do not fit. -/
def roleScopeMisfits : Permission :=
  ([ ("account", "domain"), ("account", "domainGroup"), ("account", "resource"),
    ("domain", "account"), ("domain", "resource"),
    ("resource", "account"), ("resource", "domain"), ("resource", "domainGroup") ] :
    List (Value × Value)).map
    fun pair => [("@object", "policyRole"), ("@role.scope", pair.1), ("@scope_type", pair.2)]

/-- API tokens and OAuth tokens do not create accounts in an Organization:
the credential that authenticated the call is the system value
`$credential`. -/
def tokenAccountCreation : Permission :=
  (["userToken", "accountToken", "oauth"] : List Value).map fun credential =>
    [("cmd", "create"), ("area", "accounts"), ("@organisation", "*"),
      ("$credential", credential)]

/-- A connector is not enabled while its domain is not verified, nor while
another connector is enabled for the domain. Both are fields of the record
`domain`, which every check is passed. A connector is created not enabled:
its own field `@enabled` is `true` only after `enableConnector`. -/
def connectorExclusions : Permission :=
  [ [("cmd", "enableConnector"), ("@domain.verified", false)],
    [("cmd", "enableConnector"), ("@domain.connector_enabled", true)],
    [("cmd", "create"), ("area", "ssoConnectors"), ("@enabled", true)] ]

/-- The exclusions that hold for every principal. No one deletes an account
as such: it goes when its last member deletes their user. -/
def globalExclusions : Permission :=
  scimLock ++ roleScopeMisfits ++
    ([[("cmd", "addToOrganisation"), ("@organisation", "*")],
      [("cmd", "remove"), ("area", "accounts")]] : Permission) ++
    tokenAccountCreation ++ connectorExclusions

/-- The sign-in an SSO domain requires: on the dashboard
(`$channel: dashboard`), a user whose email domain has an enabled
connector (`%sso_domain_user: true`) is allowed only signed in by SSO
(`$sign_in: sso`). A missing `%sso_domain_user` or `$channel` counts as
met here, and a missing `$sign_in` gives nothing in the grant. -/
def ssoGate (policy : Policy) : Policy :=
  (policy.excluding [[("$channel", "dashboard"), ("%sso_domain_user", true)]]).union
    (Policy.both policy (.grant [[("$sign_in", "sso")]]))

/-- The facts of the call that the core fills for every call, whoever the
actor is: the channel and the credential. -/
def callFacts : Permission := [[("$channel", "*"), ("$credential", "*")]]

/-- The guard on the facts of the call: a check is allowed only when the
core filled each system value of `callFacts`. It no longer keeps an
exclusion from missing: an exclusion that tests a system value that was not
filled applies all the same. What it still does is refuse a call without
them that no exclusion keeps out, such as a read of a zone of an account
that allows API access. -/
def requestGuard (policy : Policy) : Policy :=
  Policy.both policy (.grant callFacts)

/-- **The policy of an actor**, built from the records of the world that
the actor holds, and those they link to. -/
def policyOf (world : World) (principal : Principal) : Policy :=
  ssoGate (requestGuard ((principalPolicy world principal).excluding globalExclusions))

/-! ## Properties for every world -/

/-- An exclusion allows an entity exactly when its base does and the
excluded permission, as asked, does not permit the gathered query. -/
theorem allowsEntity_excluding_iff {base : Policy} {excluded : Permission}
    {message actor entity : Query} :
    (base.excluding excluded).AllowsEntity message actor entity ↔
      base.AllowsEntity message actor entity ∧
        ¬ Permission.Permits (excluded.map (answerable (gather message actor entity)))
          (gather message actor entity) :=
  Iff.rfl

/-- A merge allows an entity exactly when one of its policies does. -/
theorem allowsEntity_merge {policies : List Policy} {message actor entity : Query} :
    (Policy.merge policies).AllowsEntity message actor entity ↔
      ∃ policy ∈ policies, policy.AllowsEntity message actor entity := by
  unfold Policy.AllowsEntity
  rw [Policy.asked_merge, Policy.allows_merge]
  constructor
  · rintro ⟨asked, hmem, hallows⟩
    obtain ⟨policy, hpolicy, rfl⟩ := List.mem_map.mp hmem
    exact ⟨policy, hpolicy, hallows⟩
  · rintro ⟨policy, hpolicy, hallows⟩
    exact ⟨_, List.mem_map.mpr ⟨policy, hpolicy, rfl⟩, hallows⟩

/-- The sign-in gate allows only what the policy inside it allows. -/
theorem ssoGate_base {policy : Policy} {message actor entity : Query}
    (h : (ssoGate policy).AllowsEntity message actor entity) :
    policy.AllowsEntity message actor entity := by
  rcases Policy.allowsEntity_union.mp h with hleft | hright
  · exact (allowsEntity_excluding_iff.mp hleft).1
  · exact (Policy.allowsEntity_both_iff.mp hright).1

/-- The sign-in gate asks the same of any policy inside it: what one gated
policy allows, another allows if the policy inside it allows the entity. -/
theorem ssoGate_of {first second : Policy} {message actor entity : Query}
    (h : (ssoGate first).AllowsEntity message actor entity)
    (hsecond : second.AllowsEntity message actor entity) :
    (ssoGate second).AllowsEntity message actor entity := by
  rcases Policy.allowsEntity_union.mp h with hleft | hright
  · exact Policy.allowsEntity_union.mpr (.inl (allowsEntity_excluding_iff.mpr
      ⟨hsecond, (allowsEntity_excluding_iff.mp hleft).2⟩))
  · exact Policy.allowsEntity_union.mpr (.inr (Policy.allowsEntity_both_iff.mpr
      ⟨hsecond, (Policy.allowsEntity_both_iff.mp hright).2⟩))

/-- The guard allows only what the policy inside it allows. -/
theorem requestGuard_base {policy : Policy} {message actor entity : Query}
    (h : (requestGuard policy).AllowsEntity message actor entity) :
    policy.AllowsEntity message actor entity :=
  (Policy.allowsEntity_both_iff.mp h).1

/-- The guard asks the same of any policy inside it. -/
theorem requestGuard_of {first second : Policy} {message actor entity : Query}
    (h : (requestGuard first).AllowsEntity message actor entity)
    (hsecond : second.AllowsEntity message actor entity) :
    (requestGuard second).AllowsEntity message actor entity :=
  Policy.allowsEntity_both_iff.mpr ⟨hsecond, (Policy.allowsEntity_both_iff.mp h).2⟩

/-- The policy of an actor allows only what its principal's policy allows,
apart from the exclusions that hold for every principal. -/
theorem policyOf_base {world : World} {principal : Principal} {message actor entity : Query}
    (h : (policyOf world principal).AllowsEntity message actor entity) :
    ((principalPolicy world principal).excluding globalExclusions).AllowsEntity
      message actor entity :=
  requestGuard_base (ssoGate_base h)

/-- What the policy of one actor allows, the policy of another allows, when
the second principal's policy, apart from the exclusions for every
principal, allows the entity: the guard and the sign-in gate ask the same
of both. -/
theorem policyOf_of {world : World} {first second : Principal} {message actor entity : Query}
    (h : (policyOf world first).AllowsEntity message actor entity)
    (hsecond : ((principalPolicy world second).excluding globalExclusions).AllowsEntity
      message actor entity) :
    (policyOf world second).AllowsEntity message actor entity :=
  ssoGate_of h (requestGuard_of (ssoGate_base h) hsecond)

/-- **A user token does no more than its owner.** Whatever a user token is
allowed, for a message, an actor and an entity, the user who owns that
token is allowed signed in. -/
theorem userToken_within_owner {world : World} {id : Value} {message actor entity : Query}
    (h : (policyOf world (.userToken id)).AllowsEntity message actor entity) :
    ∃ token ∈ world.userTokens, token.id = id ∧
      (policyOf world (.session token.owner)).AllowsEntity message actor entity := by
  obtain ⟨hcore, hclear⟩ := allowsEntity_excluding_iff.mp (policyOf_base h)
  obtain ⟨policy, hmem, hallows⟩ := allowsEntity_merge.mp hcore
  obtain ⟨token, htoken, rfl⟩ := List.mem_map.mp hmem
  have hfound := List.mem_filter.mp htoken
  exact ⟨token, hfound.1, beq_iff_eq.mp hfound.2, policyOf_of h
    (allowsEntity_excluding_iff.mpr ⟨(Policy.allowsEntity_both_iff.mp hallows).2, hclear⟩)⟩

/-- **A Global API Key does no more than its user.** -/
theorem globalKey_within_user {world : World} {user : Value} {message actor entity : Query}
    (h : (policyOf world (.globalKey user)).AllowsEntity message actor entity) :
    (policyOf world (.session user)).AllowsEntity message actor entity := by
  obtain ⟨hcore, hclear⟩ := allowsEntity_excluding_iff.mp (policyOf_base h)
  exact policyOf_of h
    (allowsEntity_excluding_iff.mpr ⟨(Policy.allowsEntity_both_iff.mp hcore).1, hclear⟩)

/-- **A temporary credential does no more than its parent token.** Whatever
it is allowed, the user token or the account token it names as its parent
is allowed. -/
theorem tempCredential_within_parent {world : World} {id : Value}
    {message actor entity : Query}
    (h : (policyOf world (.tempCredential id)).AllowsEntity message actor entity) :
    ∃ credential ∈ world.tempCredentials, credential.id = id ∧
      ((policyOf world (.userToken credential.parent)).AllowsEntity message actor entity ∨
        (policyOf world (.accountToken credential.parent)).AllowsEntity message actor entity) := by
  obtain ⟨hcore, hclear⟩ := allowsEntity_excluding_iff.mp (policyOf_base h)
  obtain ⟨policy, hmem, hallows⟩ := allowsEntity_merge.mp hcore
  obtain ⟨credential, hcredential, rfl⟩ := List.mem_map.mp hmem
  have hfound := List.mem_filter.mp hcredential
  refine ⟨credential, hfound.1, beq_iff_eq.mp hfound.2, ?_⟩
  rcases Policy.allowsEntity_union.mp (Policy.allowsEntity_both_iff.mp hallows).2 with
    huser | haccount
  · exact Or.inl (policyOf_of h (allowsEntity_excluding_iff.mpr ⟨huser, hclear⟩))
  · exact Or.inr (policyOf_of h (allowsEntity_excluding_iff.mpr ⟨haccount, hclear⟩))

/-! ## What no policy can check

Each limit is stated on the entity check, for facts passed with the entity
under stored or derived keys, with an empty message and an empty actor. A
policy that checked the property for every message and actor would check
it there.
-/

/-- The policy as asked of a query depends only on which keys the query
has a value for: what was left out is read from that alone. -/
theorem asked_congr {query other : Query}
    (hsame : ∀ key, (query key).isSome = (other key).isSome)
    (policy : Policy) : policy.asked query = policy.asked other := by
  have hnone : ∀ key, (query key).isNone = (other key).isNone := by
    intro key
    have hkey := hsame key
    cases hquery : query key <;> cases hother : other key <;> simp_all
  have hleft : ∀ key, leftOut query key = leftOut other key := by
    intro key
    simp only [leftOut, hnone]
  induction policy with
  | grant permission => rfl
  | union first second ihFirst ihSecond => simp only [Policy.asked, ihFirst, ihSecond]
  | excluding base excluded ih =>
    simp only [Policy.asked, ih]
    congr 1
    apply List.map_congr_left
    intro pattern _
    unfold answerable
    apply List.filter_congr
    intro pair _
    rw [hleft]

/-- A list of facts under stored and derived keys gives no value to a key
of the message, nor to a key marked `$`. -/
theorem queryOf_facts_eq_none {pairs : List (Key × Value)} {key : Key}
    (hfacts : ∀ pair ∈ pairs, sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived)
    (hkey : sourceOf key = .message ∨ sourceOf key = .system) : queryOf pairs key = none :=
  queryOf_eq_none_of_ne fun pair hmem heq => by
    rw [← heq] at hkey
    rcases hfacts pair hmem with hpair | hpair <;> rcases hkey with hkey | hkey <;>
      rw [hpair] at hkey <;> cases hkey

/--
**The entity check on facts alone.** With an empty message and an empty
actor, the entity check on facts under stored and derived keys is the
policy, as asked of any query that has a value for the same keys, allowing
those facts.
-/
theorem allowsEntity_facts_iff {policy : Policy} {pairs : List (Key × Value)} {other : Query}
    (hfacts : ∀ pair ∈ pairs, sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived)
    (hsame : ∀ key, (queryOf pairs key).isSome = (other key).isSome) :
    policy.AllowsEntity (queryOf []) (queryOf []) (queryOf pairs) ↔
      (policy.asked other).Allows (queryOf pairs) := by
  have hgather : gather (queryOf []) (queryOf []) (queryOf pairs) = queryOf pairs := by
    funext key
    cases hsource : sourceOf key with
    | message =>
      rw [gather_of_message hsource, queryOf_facts_eq_none hfacts (.inl hsource)]
      rfl
    | stored => rw [gather_of_stored hsource]; rfl
    | derived => rw [gather_of_derived hsource]
    | system =>
      rw [gather_of_system hsource, queryOf_facts_eq_none hfacts (.inr hsource)]
      rfl
  unfold Policy.AllowsEntity
  rw [hgather, asked_congr hsame policy]

/-- Two lists of two pairs under the same keys give a value to the same
keys. -/
theorem isSome_queryOf_two (first second key : Key) (one two three four : Value) :
    (queryOf [(first, one), (second, two)] key).isSome =
      (queryOf [(first, three), (second, four)] key).isSome := by
  simp only [queryOf, List.lookup]
  cases key == first <;> cases key == second <;> rfl

/-- One pair under a key gives a value to the same keys whatever its value. -/
theorem isSome_queryOf_one (first key : Key) (one two : Value) :
    (queryOf [(first, one)] key).isSome = (queryOf [(first, two)] key).isSome := by
  simp only [queryOf, List.lookup]
  cases key == first <;> rfl

/--
**No policy checks an expiry.** Take the time now and an end time, each a
number, passed as facts under two keys, each stored or derived. No policy
allows exactly the entities in which the time now is before the end time.
This holds for a token's dates, a temporary credential's lifetime and the
account team's window.
-/
theorem no_policy_checks_expiry {now expiry : Key} (hne : now ≠ expiry)
    (hnow : sourceOf now = .stored ∨ sourceOf now = .derived)
    (hexpiry : sourceOf expiry = .stored ∨ sourceOf expiry = .derived) :
    ¬ ∃ policy : Policy, ∀ time limit : Nat,
        policy.AllowsEntity (queryOf []) (queryOf [])
            (queryOf [(now, .number time), (expiry, .number limit)]) ↔ time < limit := by
  intro ⟨policy, hexact⟩
  refine Policy.no_policy_orders_two_numbers hne
    ⟨policy.asked (queryOf [(now, .number 0), (expiry, .number 0)]), fun time limit => ?_⟩
  have hfacts : ∀ pair ∈ [(now, Value.number time), (expiry, Value.number limit)],
      sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro pair (rfl | rfl)
    · exact hnow
    · exact hexpiry
  rw [← allowsEntity_facts_iff hfacts (fun key => isSome_queryOf_two now expiry key _ _ _ _)]
  exact hexact time limit

/--
**No policy checks an address against a range.** Take a client's address
and the end of a range, each a number, passed as facts under two keys,
each stored or derived. No policy allows exactly the entities in which the
address is below the end of the range.
-/
theorem no_policy_checks_address_range {address rangeEnd : Key} (hne : address ≠ rangeEnd)
    (haddress : sourceOf address = .stored ∨ sourceOf address = .derived)
    (hend : sourceOf rangeEnd = .stored ∨ sourceOf rangeEnd = .derived) :
    ¬ ∃ policy : Policy, ∀ client last : Nat,
        policy.AllowsEntity (queryOf []) (queryOf [])
            (queryOf [(address, .number client), (rangeEnd, .number last)]) ↔ client < last :=
  no_policy_checks_expiry hne haddress hend

/-- **No policy checks a prefix of an object key.** No policy allows
exactly the R2 objects whose key, the stored field `@object_key`, starts
with `key:uploads/user-123/`. -/
theorem no_policy_checks_prefix :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.AllowsEntity (queryOf []) (queryOf []) (queryOf [("@object_key", .text text)]) ↔
          "key:uploads/user-123/".toList <+: text.toList := by
  intro ⟨policy, hexact⟩
  refine Policy.no_policy_tests_prefix "@object_key"
    (start := "key:uploads/user-123/".toList) (by decide)
    ⟨policy.asked (queryOf [("@object_key", .text "")]), fun text => ?_⟩
  have hfacts : ∀ pair ∈ [("@object_key", Value.text text)],
      sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro pair rfl
    exact .inl (show sourceOf "@object_key" = .stored by decide)
  rw [← allowsEntity_facts_iff hfacts (fun key => isSome_queryOf_one "@object_key" key _ _)]
  exact hexact text

/-- **No policy checks the domain of an email address.** For every key that
is stored or derived, and every domain that is not empty, no policy allows
exactly the entities whose value at that key is a text that ends with the
domain. -/
theorem no_policy_checks_email_domain (key : Key)
    (hkey : sourceOf key = .stored ∨ sourceOf key = .derived) {domain : List Char}
    (hdomain : domain ≠ []) :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.AllowsEntity (queryOf []) (queryOf []) (queryOf [(key, .text text)]) ↔
          domain <:+ text.toList := by
  intro ⟨written, hwritten⟩
  let policy := written.asked (queryOf [(key, .text "")])
  have hexact : ∀ text : String,
      policy.Allows (queryOf [(key, .text text)]) ↔ domain <:+ text.toList := fun text => by
    have hfacts : ∀ pair ∈ [(key, Value.text text)],
        sourceOf pair.1 = .stored ∨ sourceOf pair.1 = .derived := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro pair rfl
      exact hkey
    rw [← allowsEntity_facts_iff hfacts (fun other => isSome_queryOf_one key other _ _)]
    exact hwritten text
  -- the property that the policy would decide, of every value
  let holds : Value → Prop := fun value =>
    match value with
    | .text text => domain <:+ text.toList
    | other => policy.Allows (queryOf [(key, other)])
  refine Policy.no_policy_tests_property key holds ?_ ?_ ⟨policy, fun value => ?_⟩
  · intro values
    refine ⟨.text (String.ofList
      (List.replicate ((values.map textLength).sum + 1) 'a' ++ domain)),
      Policy.not_mem_of_longer ?_, ?_⟩
    · simp only [textLength, String.toList_ofList, List.length_append, List.length_replicate]
      omega
    · show domain <:+ (String.ofList _).toList
      simp only [String.toList_ofList]
      exact List.suffix_append _ _
  · intro values
    obtain ⟨last, rest, hlast⟩ :=
      List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hdomain)
    refine ⟨.text (String.ofList (List.replicate
      ((values.map textLength).sum + 1)
      (if last = 'a' then 'b' else 'a'))),
      Policy.not_mem_of_longer ?_, ?_⟩
    · simp only [textLength, String.toList_ofList, List.length_replicate]
      omega
    · show ¬ domain <:+ (String.ofList _).toList
      simp only [String.toList_ofList]
      intro hsuffix
      have hprefix := List.reverse_prefix.mpr hsuffix
      rw [hlast, List.reverse_replicate, List.replicate_succ, List.cons_prefix_cons] at hprefix
      obtain ⟨hhead, _⟩ := hprefix
      by_cases ha : last = 'a'
      · rw [ite_eq_left ha, ha] at hhead
        exact absurd hhead (by decide)
      · rw [ite_eq_right ha] at hhead
        exact ha hhead
  · cases value with
    | text text => exact hexact text
    | number number => exact Iff.rfl
    | boolean boolean => exact Iff.rfl

/-! ## The world -/

/-- A member policy that allows roles at a scope. -/
def allowing (roles : List Role) (scope : Scope) : MemberPolicy :=
  { effect := .allow, roles, scope }

/-- A member policy that denies roles at a scope. -/
def denying (roles : List Role) (scope : Scope) : MemberPolicy :=
  { effect := .deny, roles, scope }

/-- An accepted membership. -/
def member (user account : Value) (policies : List MemberPolicy)
    (groups : List Value := []) (apiAccess : ApiAccess := .accountDefault) : Membership :=
  { user, account, status := .accepted, apiAccess, policies, groups }

/-- A pending membership: an invitation. -/
def invited (user account : Value) (policies : List MemberPolicy) : Membership :=
  { user, account, status := .pending, apiAccess := .accountDefault, policies, groups := [] }

/-- A token policy that allows groups on resources, apart from those excluded. -/
def allowOn (groups : List PermissionGroup) (includes : List TokenResource)
    (excludes : List TokenResource := []) : TokenPolicy :=
  { effect := .allow, groups, includes, excludes }

/-- A token policy that denies groups on resources. -/
def denyOn (groups : List PermissionGroup) (includes : List TokenResource) : TokenPolicy :=
  { effect := .deny, groups, includes, excludes := [] }

/-- The world of the examples. -/
def world : World where
  accounts := [⟨"acme", .enterprise, some "orgAcme"⟩, ⟨"beta", .enterprise, none⟩,
    ⟨"eta", .enterprise, none⟩, ⟨"gamma", .free, some "mssp"⟩, ⟨"delta", .free, none⟩]
  zones := [⟨"acme", "z1"⟩, ⟨"acme", "z2"⟩, ⟨"acme", "z3"⟩, ⟨"beta", "zb"⟩]
  memberships :=
    [ member "sara" "acme" [allowing [.superAdministrator] .account],
      member "sven" "acme" [allowing [.superAdministrator] .account],
      member "adam" "acme" [allowing [.administrator] .account],
      member "rory" "acme" [allowing [.administratorReadOnly] .account],
      invited "pat" "acme" [allowing [.dns] .account],
      member "dora" "acme" [allowing [.dns] .account],
      member "dan" "acme" [allowing [.domainDns] (.domain "z1")],
      member "gina" "acme" [allowing [.cloudflareAccess] .account] ["zoneOps"],
      member "rita" "acme" [allowing [.accessAppAdmin] (.resource "app1")],
      member "rosa" "acme" [allowing [.r2Read] .account],
      member "sam" "acme" [allowing [.sslTlsCaching] .account],
      member "dave" "acme" [allowing [.domainAdministrator] (.domain "z1")],
      member "mia" "acme" [allowing [.dns] .account, denying [.domainDns] (.domain "z2")],
      member "nina" "acme" [allowing [.dns] .account, denying [.sslTlsCaching] .account],
      member "axel" "acme" [allowing [.administrator] .account,
        denying [.superAdministrator] .account],
      member "zed" "acme" [allowing [.domainDns] (.domain "z1"),
        allowing [.domainDns] (.domain "z2"), allowing [.domainDns] (.domain "z3")],
      member "tara" "acme" [allowing [.apiTokenProvisioning, .dns] .account],
      member "ivan" "acme" [allowing [.domainDns] (.domain "z1")],
      member "bob" "acme" [allowing [.dns] .account] [] .block,
      member "ben" "beta" [allowing [.dns] .account],
      member "beth" "beta" [allowing [.dns] .account],
      member "bill" "beta" [allowing [.dns] .account] [] .allow,
      member "boris" "beta" [allowing [.superAdministrator] .account],
      member "alex" "beta" [allowing [.administrator] .account],
      member "dex" "beta" [denying [.superAdministrator] .account, allowing [.dns] .account],
      member "sid" "beta" [allowing [.superAdministrator] .account,
        denying [.superAdministrator] .account],
      invited "pia" "beta" [allowing [.dns] .account],
      invited "paul" "beta" [allowing [.superAdministrator] .account],
      member "otto" "eta" [allowing [.superAdministrator] .account],
      member "carl" "eta" [allowing [.superAdministrator] .account],
      member "carl" "gamma" [allowing [.superAdministrator] .account],
      member "gus" "gamma" [allowing [.administrator] .account],
      member "bea" "delta" [allowing [.superAdministrator] .account] ]
  userGroups := [⟨"acme", "zoneOps", [allowing [.domainDns] (.domainGroup "prod")]⟩]
  domainGroups := [⟨"acme", "prod", ["z1", "z3"]⟩, ⟨"beta", "prod", ["zb"]⟩]
  organisations :=
    [ ⟨"orgAcme", .enterprise, ["acme"], [], "olga"⟩,
      ⟨"orgOtto", .enterprise, [], [], "otto"⟩,
      ⟨"dist", .distributor, [], ["mssp", "msspB"], "cloudflare"⟩,
      ⟨"mssp", .mssp, ["gamma"], [], "cloudflare"⟩,
      ⟨"msspB", .mssp, [], [], "cloudflare"⟩,
      ⟨"dist2", .distributor, [], ["mssp3"], "cloudflare"⟩,
      ⟨"mssp3", .mssp, [], [], "cloudflare"⟩ ]
  orgMemberships := [⟨"olga", "orgAcme", .accepted⟩, ⟨"dina", "dist", .accepted⟩,
    ⟨"dina", "dist2", .accepted⟩, ⟨"mona", "mssp", .accepted⟩,
    ⟨"mona", "msspB", .accepted⟩, ⟨"bea", "msspB", .accepted⟩,
    ⟨"pete", "orgAcme", .pending⟩]
  userTokens :=
    [ ⟨"t1", "sara", [allowOn [.dnsWrite] [.zonesOf "acme"] [.zone "acme" "z2"]], true, false⟩,
      ⟨"t5", "sara", [allowOn [.dnsWrite] [.zone "acme" "z3"]], false, true⟩,
      ⟨"t6", "sara", [allowOn [.dnsWrite, .analyticsRead] [.zonesOf "acme"],
        denyOn [.dnsWrite] [.zone "acme" "z3"]], false, false⟩,
      ⟨"t7", "sara", [allowOn [.analyticsRead] [.zonesOf "acme"]], false, false⟩,
      ⟨"t8", "sara", [allowOn [.apiTokensWrite] [.user]], false, false⟩,
      ⟨"t9", "ivan", [allowOn [.dnsWrite] [.zonesOf "acme"]], false, false⟩,
      ⟨"t10", "rex", [allowOn [.dnsWrite] [.zonesOf "acme"]], false, false⟩,
      ⟨"t4", "sara", [allowOn [.r2BucketItemWrite] [.bucket "acme_default_b1"]], false, false⟩,
      ⟨"t11", "olga", [allowOn [.accountSettingsWrite] [.allAccounts]], false, false⟩,
      ⟨"tp", "pete", [], false, false⟩,
      ⟨"tq", "pete", [], true, true⟩,
      ⟨"tb1", "boris", [allowOn [.userDetailsWrite] [.user]], false, false⟩,
      ⟨"tb2", "boris", [allowOn [.dnsWrite] [.zonesOf "beta"]], false, false⟩ ]
  accountTokens :=
    [ ⟨"at1", "acme", "rex", [allowOn [.dnsWrite] [.zonesOf "acme"]], false, false⟩,
      ⟨"at2", "acme", "tara", [allowOn [.dnsWrite] [.zonesOf "acme"]], false, false⟩,
      ⟨"at3", "acme", "sara", [allowOn [.dnsWrite] [.allZones]], false, false⟩,
      ⟨"at9", "acme", "sara", [allowOn [.r2BucketItemRead] [.bucket "acme_default_b1"]],
        false, false⟩ ]
  tempCredentials :=
    [ { id := "tc1", parent := "t4", bucket := "acme_default_b1",
        actions := ["GetObject", "HeadObject"], objects := ["key:shared/manifest.json"],
        prefixes := true },
      { id := "tc2", parent := "t4", bucket := "acme_default_b1",
        actions := ["GetObject"], objects := ["key:*"], prefixes := false },
      { id := "tc3", parent := "at9", bucket := "acme_default_b1",
        actions := ["GetObject"], objects := [], prefixes := false } ]
  teamAccess := ["acme"]

/-- The policy of a principal of the world. -/
def policy (principal : Principal) : Policy := policyOf world principal

/-- The users of the world. -/
def users : List Value :=
  (["sara", "sven", "adam", "rory", "pat", "dora", "dan", "gina", "rita", "rosa", "sam", "dave",
    "mia", "nina", "axel", "zed", "tara", "ivan", "bob", "ben", "beth", "bill", "boris", "alex",
    "dex", "sid", "pia", "paul", "otto", "carl", "gus", "bea", "olga", "dina", "mona", "pete",
    "rex"] : List String).map .text

/-- Every principal of the world: each user signed in and with their Global
API Key, each token, each temporary credential, and the account team. -/
def principals : List Principal :=
  users.map .session ++ users.map .globalKey ++ world.userTokens.map (.userToken ·.id) ++
    world.accountTokens.map (.accountToken ·.id) ++
    world.tempCredentials.map (.tempCredential ·.id) ++ [.accountTeam]

/-! ### The policy of every actor can be defined

Every key that the policy of each principal names is one a policy may
name: a key of the message, `@field`, `@record.field`, a derived value or a
system value. And each pattern of it gives each key once. So each policy
can be defined (`Policy.Definable`), and an implementation is given it back
when it defines it (`Policy.define`).
The kernel checks each policy, by `decide +kernel`.
-/

example : ∀ user ∈ users, (policy (.session user)).Definable := by decide +kernel
example : ∀ user ∈ users, (policy (.globalKey user)).Definable := by decide +kernel
example : ∀ token ∈ world.userTokens, (policy (.userToken token.id)).Definable := by
  decide +kernel
example : ∀ token ∈ world.accountTokens, (policy (.accountToken token.id)).Definable := by
  decide +kernel
example : ∀ credential ∈ world.tempCredentials,
    (policy (.tempCredential credential.id)).Definable := by decide +kernel
example : (policy .accountTeam).Definable := by decide +kernel

/-! ## Messages, actors and facts -/

/-- The message of a command on an area. Pairs given in `extra` come
first. The message says only what is asked. -/
def messageOf (command area : Value) (extra : List (Key × Value) := []) : Query :=
  queryOf (extra ++ ([("cmd", command), ("area", area)] : List (Key × Value)))

/-- The message of an S3 operation on an R2 object. -/
def s3Message (action : Value) (extra : List (Key × Value) := []) : Query :=
  messageOf action "r2objects" extra

/-- The facts about a user's request: the system values the core filled
for it, the channel it came by, the credential presented and how the
session signed in, if it did; and the user's record, under `actor`, with
their id, whether their email address is verified, and whether they use
two-factor authentication. By default a session on the dashboard, signed
in by SSO. -/
def actorOf (user : Value) (verified : Bool := true) (twoFactor : Bool := true)
    (channel : Value := "dashboard") (signIn : Option Value := some "sso")
    (credential : Value := "session") : Query :=
  queryOf ([("$channel", channel), ("$credential", credential)] ++
    (match signIn with
      | some how => [("$sign_in", how)]
      | none => []) ++
    [("@actor.id", user), ("@actor.email_verified", .boolean verified),
      ("@actor.two_factor", .boolean twoFactor)])

/-- The facts about a user calling the API with a credential other than a
session: no sign-in. -/
def apiActor (user credential : Value) (channel : Value := "api") : Query :=
  actorOf user (channel := channel) (signIn := none) (credential := credential)

/-- The facts about a request of an account token or the account team,
which is no user: the system values alone, and no record. -/
def requestOf (channel credential : Value) : Query :=
  queryOf [("$channel", channel), ("$credential", credential)]

/-- The facts about Sara's request, on the dashboard. -/
def sara : Query := actorOf "sara"

/-- The facts about Sara's request, by a channel with a credential. -/
def saraVia (channel credential : Value) : Query := apiActor "sara" credential channel

/-- The facts of a call the account team makes, on the dashboard with a session. -/
def teamCall : Query := requestOf "dashboard" "session"

/-- The facts about Sara's S3 call with a temporary credential. -/
def saraS3 : Query := saraVia "s3" "tempCredential"

/-- The derived value of a check made for a user whose email domain has an
enabled SSO connector, as Sara's `acme.example` has. -/
def ssoUser : List (Key × Value) := [("%sso_domain_user", true)]

/-- Sara's derived value, with others given. -/
def saraWith (values : List (Key × Value)) : List (Key × Value) := ssoUser ++ values

/-- The records that an exclusion of some policy tests: the account, the
group a place is in, the role a policy holds and the domain of a
connector. Every check is passed each of them, with no fields where the
entity has none. The core writes for each that it was passed
(`markRecord`). A record that is not passed counts as left out, and an
exclusion that tests it then applies wherever the rest of its pattern
matches. -/
def passed : List (Key × Value) :=
  [("@account.", true), ("@group.", true), ("@role.", true), ("@domain.", true)]

-- `passed` names every record that an exclusion tests: for each principal of the world,
-- each record of `Policy.excludedRecords` of its policy is one of the four. The kernel
-- checks it, by `decide +kernel`.
example : ∀ principal ∈ principals, ∀ record ∈ (policy principal).excludedRecords,
    (markRecord record, Value.boolean true) ∈ passed := by decide +kernel

/-- The facts of an entity: its own fields and the named records it is
passed with, then the derived values given, then `%sso_domain_user: false`
where it is not given, then the keys that say which records were passed. -/
def factsOf (pairs derived : List (Key × Value)) (marks : List (Key × Value) := passed) :
    Query :=
  queryOf (pairs ++ derived ++ ([("%sso_domain_user", false)] : List (Key × Value)) ++ marks)

/-- The account an entity is in, its field `@account`, and the record of
that account, `account`, with its two-factor enforcement and its API
access setting. -/
def inAccount : Value → List (Key × Value)
  | "beta" =>
    [("@account", "beta"), ("@account.two_factor_enforced", true), ("@account.api_access", false)]
  | other =>
    [("@account", other), ("@account.two_factor_enforced", false), ("@account.api_access", true)]

/-- A zone-level resource of a zone, such as a DNS record or a firewall
rule. The message's `area` says which. -/
def zoneEntity (zone : Value) (account : Value := "acme") (derived : List (Key × Value) := []) :
    Query :=
  factsOf ([("@id", zone), ("@level", "zone"), ("@zone", zone)] ++ inAccount account) derived

/-- An account-level resource of an account, by its id. -/
def accountPart (id : Value) (account : Value := "acme") (derived : List (Key × Value) := []) :
    Query :=
  factsOf ([("@id", id), ("@level", "account")] ++ inAccount account) derived

/-- An Access application, a resource of its own, in `acme`. -/
def accessApp (id : Value) (derived : List (Key × Value) := []) : Query :=
  factsOf ([("@id", id), ("@level", "account"), ("@resource", id)] ++ inAccount "acme") derived

/-- A membership of an account as an entity: an invitation or a member. -/
def memberEntity (user : Value) (account : Value := "acme")
    (derived : List (Key × Value) := []) : Query :=
  factsOf ([("@id", user), ("@object", "member"), ("@level", "account"), ("@member", user)] ++
    inAccount account) derived

/-- A user as an entity: their own profile. -/
def userEntity (user : Value) (derived : List (Key × Value) := []) : Query :=
  factsOf [("@id", user), ("@level", "user"), ("@owner_user", user)] derived

/-- An R2 object of `acme`; the key is given with its prefix `key:`. -/
def r2Object (bucket key : Value) (derived : List (Key × Value) := []) : Query :=
  factsOf ([("@id", key), ("@level", "bucket"), ("@bucket", bucket), ("@object_key", key)] ++
    inAccount "acme") derived

/-- An account token of `acme`. -/
def accountTokenEntity (id createdBy : Value) (derived : List (Key × Value) := []) : Query :=
  factsOf ([("@id", id), ("@token", id), ("@level", "account"), ("@created_by", createdBy)] ++
    inAccount "acme") derived

/-- A user token, an entity at the level of its owner. -/
def userTokenEntity (id owner : Value) (derived : List (Key × Value) := []) : Query :=
  factsOf [("@id", id), ("@token", id), ("@level", "user"), ("@owner_user", owner)] derived

/-- The Organization an account is in, its field `@organisation`, and the
record of that Organization, `org`, with the key that says it was passed,
its kind and the Distributor above it, if any. -/
def inOrganisation (id kind : Value) (distributor : Option Value := none) :
    List (Key × Value) :=
  [("@organisation", id), ("@org.", true), ("@org.kind", kind)] ++
    match distributor with
    | some above => [("@org.distributor", above)]
    | none => []

/-- An account as an entity, with the Organization it is in, if any. -/
def accountEntity (account : Value) (organisation : List (Key × Value) := [])
    (derived : List (Key × Value) := []) : Query :=
  factsOf ([("@id", account), ("@level", "account")] ++ inAccount account ++ organisation)
    derived

/-- An Organization as an entity, with the Distributor above it, if any. -/
def orgEntity (id kind : Value) (distributor : Option Value := none)
    (derived : List (Key × Value) := []) : Query :=
  factsOf (([("@id", id), ("@kind", kind)] : List (Key × Value)) ++
    match distributor with
    | some above => [("@distributor", above)]
    | none => []) derived

/-- A new Organization of a kind, under a parent if it has one. The record
of the company it is made for, `company`, says whether the company already
has an Enterprise Organization, with the key that says it was passed;
`none` leaves the record out. -/
def newOrganisation (kind : Value) (parent : Option Value := none)
    (company : Option Bool := some false) (derived : List (Key × Value) := []) : Query :=
  factsOf (([("@id", "orgNew"), ("@kind", kind)] : List (Key × Value)) ++
    (match parent with
      | some id => [("@parent", id)]
      | none => []) ++
    match company with
    | some has => [("@company.", true), ("@company.has_enterprise_org", .boolean has)]
    | none => []) derived

/-- The message of creating an Organization under an account the actor
runs, which it names. -/
def creatingUnder (account : Value) : Query :=
  messageOf "create" "organisations" [("account", account)]

/-- The facts about a user's request, on the dashboard, signed in by SSO
with a session, without the key `left`. A field of the actor's record is
then absent: the record was passed, and lacks it. A system value is then
not filled, and counts as left out. -/
def actorWithout (user : Value) (left : Key) (channel : Value := "dashboard") : Query :=
  queryOf ((([("$channel", channel), ("$credential", "session"), ("$sign_in", "sso"),
    ("@actor.id", user), ("@actor.email_verified", true),
    ("@actor.two_factor", true)] : List (Key × Value))).filter (·.1 != left))

/-- The policy of a principal without `requestGuard`: what the check would
allow if the guard did not ask for the facts of the call. -/
def withoutRequestGuard (principal : Principal) : Policy :=
  ssoGate ((principalPolicy world principal).excluding globalExclusions)

/-- A membership of an Organization, or an invitation to one. -/
def orgMemberEntity (user organisation : Value) (derived : List (Key × Value) := []) : Query :=
  factsOf [("@id", user), ("@organisation", organisation), ("@member", user)] derived

/-- An SSO connector of an account, with its email domain, passed with the
record of that domain, `domain`: whether it is verified, and whether a
connector is already enabled for it. -/
def connectorEntity (account domain : Value) (verified : Bool) (enabled : Bool := false)
    (derived : List (Key × Value) := []) (on : Bool := false) : Query :=
  factsOf ([("@id", domain), ("@level", "account"), ("@sso_domain", domain),
      ("@enabled", .boolean on)] ++
    inAccount account ++ [("@domain.verified", .boolean verified),
      ("@domain.connector_enabled", .boolean enabled)]) derived

/-- Names, each with a value, for a check of the names alone: the values are not
read. -/
def named (names : List String) : List (String × Value) :=
  names.map fun name => (name, .boolean true)

-- The names the check tests meet its conditions: the fields of the actor's record and of
-- the entity, the records `account`, `org`, `target_org`, `company`, `domain`, `group`
-- and `role` with their fields, and the derived values.
example : WellNamed [("id", "dora"), ("email_verified", true), ("two_factor", true)]
    [("id", "z1"), ("level", "zone"), ("zone", "z1"), ("account", "acme")]
    [("account", [("two_factor_enforced", true), ("api_access", true)])]
    [("sso_domain_user", false)] := by decide
example : WellNamed [] [("id", "gamma"), ("level", "account"), ("account", "gamma"),
      ("organisation", "mssp")]
    [("account", [("two_factor_enforced", false), ("api_access", true)]),
      ("org", [("kind", "mssp"), ("distributor", "dist")]),
      ("target_org", [("distributor", "dist")])] [] := by decide
example : WellNamed [] [("id", "orgNew"), ("kind", "enterprise")]
    [("company", [("has_enterprise_org", false)])] [] := by decide

-- The seven conditions hold of every name the analysis passes, taken together: the
-- fields of the actor's record, the fields of an entity, each record with its fields,
-- and the derived values.
example : WellNamed (named ["email_verified", "id", "two_factor"])
    (named ["account", "bucket", "created_by", "distributor", "enabled", "group", "id", "kind",
      "level", "member", "object", "object_key", "organisation", "owner_user", "parent",
      "resource", "scope_type", "source", "sso_domain", "team_access_end", "token",
      "two_factor_enforced", "zone"])
    [("account", named ["api_access", "two_factor_enforced"]),
      ("company", named ["has_enterprise_org"]),
      ("domain", named ["connector_enabled", "verified"]),
      ("group", named ["source"]),
      ("org", named ["distributor", "kind"]),
      ("role", named ["scope"]),
      ("target_org", named ["distributor"])]
    (named ["below_free_account_limit", "client_ip_allowed", "editing_window_open",
      "sso_domain_user", "within_nesting_limit", "within_prefixes", "within_validity"]) := by
  decide

-- The core writes those names as the keys the examples use.
example : checkedFacts [("id", "z1"), ("level", "zone"), ("zone", "z1"), ("account", "acme")]
      [("account", [("two_factor_enforced", false), ("api_access", true)])]
      [("sso_domain_user", false)] =
    ([("@id", "z1"), ("@level", "zone"), ("@zone", "z1"), ("@account", "acme"),
      ("@account.", true), ("@account.two_factor_enforced", false),
      ("@account.api_access", true), ("%sso_domain_user", false)] : List (Key × Value)) := by
  decide
example : requestFacts [("channel", "dashboard"), ("credential", "session"), ("sign_in", "sso")]
      [("id", "sara"), ("email_verified", true), ("two_factor", true)] =
    ([("$channel", "dashboard"), ("$credential", "session"), ("$sign_in", "sso"),
      ("@actor.id", "sara"), ("@actor.email_verified", true), ("@actor.two_factor", true)] :
      List (Key × Value)) := by decide

/-! ### The check, with its names

`Policy.check` is the check as an implementation makes it, from what is
passed: the message, the system values, the actor's fields, the entity's
fields, the records and the derived values. With the names as the grammar
says it gives the answer of the entity check. With a name that breaks a
condition it gives an error that names it, and no answer.
-/

/-- The records passed with a DNS record of `acme`: the account, with its
settings, and the other three with no fields. -/
def acmeRecords : List (String × List (String × Value)) :=
  [("account", [("two_factor_enforced", false), ("api_access", true)]), ("group", []),
    ("role", []), ("domain", [])]

-- Dora edits a DNS record of `acme` on the dashboard.
example : (policy (.session "dora")).check (messageOf "update" "dns")
    [("channel", "dashboard"), ("credential", "session"), ("sign_in", "sso")]
    [("id", "dora"), ("email_verified", true), ("two_factor", true)]
    [("id", "z1"), ("level", "zone"), ("zone", "z1"), ("account", "acme")] acmeRecords
    [("sso_domain_user", false)] = .ok true := by decide
-- A field of the entity named `account.two_factor_enforced` would be read as the field of
-- the record `account`. The check names it, and gives no answer.
example : (policy (.session "dora")).check (messageOf "update" "dns")
    [("channel", "dashboard"), ("credential", "session"), ("sign_in", "sso")]
    [("id", "dora"), ("email_verified", true), ("two_factor", true)]
    [("id", "z1"), ("level", "zone"), ("zone", "z1"), ("account", "acme"),
      ("account.two_factor_enforced", false)] acmeRecords
    [("sso_domain_user", false)] = .error (.field "account.two_factor_enforced") := by decide
-- A record passed with the entity under the name `actor` would state facts about the actor.
example : (policy (.session "dora")).check (messageOf "update" "dns")
    [("channel", "dashboard"), ("credential", "session"), ("sign_in", "sso")]
    [("id", "dora"), ("email_verified", true)]
    [("id", "z1"), ("level", "zone"), ("zone", "z1"), ("account", "acme")]
    (acmeRecords ++ [("actor", [("two_factor", (true : Value))])])
    [("sso_domain_user", false)] = .error .actor := by decide

/-! ## Members and sign-in to the account -/

/-! ### Rule 1: A verified Super Administrator manages members and domain groups (Covered) -/

-- Sara invites a member, removes another Super Administrator, and creates a domain group.
example : (policy (.session "sara")).AllowsOperation (messageOf "create" "members") sara
    (.create (memberEntity "newbie" (derived := ssoUser))) := by decide
example : (policy (.session "sara")).AllowsOperation (messageOf "remove" "members") sara
    (.remove (memberEntity "sven" (derived := ssoUser))) := by decide
example : (policy (.session "sara")).AllowsOperation (messageOf "create" "domainGroups") sara
    (.create (accountPart "domainGroups" (derived := ssoUser))) := by decide
-- Sven is a Super Administrator whose email is not verified.
example : ¬ (policy (.session "sven")).AllowsOperation (messageOf "create" "members")
    (actorOf "sven" (verified := false)) (.create (memberEntity "newbie")) := by decide
example : ¬ (policy (.session "sven")).AllowsOperation (messageOf "create" "domainGroups")
    (actorOf "sven" (verified := false)) (.create (accountPart "domainGroups")) := by decide
-- With `@actor.email_verified` missing from the actor's record, the field is absent, and
-- not left out: the actor's record is always passed. So the exclusion that tests it keeps
-- nothing out, and Sven's grants let him invite. This is why the application always passes
-- the field. The policy holds it too: `userFacts` asks that it has a value, so the check is
-- refused.
example : (userGrants world "sven").AllowsOperation (messageOf "create" "members")
    (actorWithout "sven" "@actor.email_verified") (.create (memberEntity "newbie")) := by
  decide
example : ¬ (policy (.session "sven")).AllowsOperation (messageOf "create" "members")
    (actorWithout "sven" "@actor.email_verified") (.create (memberEntity "newbie")) := by
  decide

/-! ### Rule 2: Only a Super Administrator changes the account's security settings (Covered) -/

-- Two-factor enforcement, the account team's access, and enabling an SSO connector.
example : (policy (.session "sara")).AllowsOperation
    (messageOf "update" "twoFactorEnforcement") sara
    (.update (accountPart "twoFactorEnforcement" (derived := ssoUser))
      (accountPart "twoFactorEnforcement" (derived := ssoUser))) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation
    (messageOf "update" "twoFactorEnforcement") (actorOf "adam")
    (.update (accountPart "twoFactorEnforcement") (accountPart "twoFactorEnforcement")) := by
  decide
example : ¬ (policy (.session "adam")).AllowsOperation (messageOf "update" "teamAccess")
    (actorOf "adam") (.update (accountPart "teamAccess") (accountPart "teamAccess")) := by
  decide
example : ¬ (policy (.session "adam")).AllowsOperation (messageOf "create" "domainGroups")
    (actorOf "adam") (.create (accountPart "domainGroups")) := by decide
example : ¬ (policy (.session "sam")).AllowsOperation (messageOf "update" "teamAccess")
    (actorOf "sam") (.update (accountPart "teamAccess") (accountPart "teamAccess")) := by
  decide
example : (policy (.session "sara")).AllowsEntity (messageOf "enableConnector" "ssoConnectors")
    sara (connectorEntity "acme" "new.example" true (derived := ssoUser)) := by decide
example : ¬ (policy (.session "adam")).AllowsEntity
    (messageOf "enableConnector" "ssoConnectors") (actorOf "adam")
    (connectorEntity "acme" "new.example" true) := by decide

/-- `acme` as an entity in the area `accounts`, with two-factor enforcement
written as a field of the account itself: the facts as they must never be
passed. -/
def acmeEnforcing (on : Bool) : Query :=
  accountEntity "acme" (inOrganisation "orgAcme" "enterprise" ++
    ([("@two_factor_enforced", .boolean on)] : List (Key × Value)))

-- What this shows: if a plain `update` in `accounts` wrote two-factor enforcement, Adam,
-- an Administrator, would turn it off. The check allows it: his grant takes the account
-- whatever the field holds, and no pattern keeps a field as it is stored
-- (`Policy.AllowsOperation.update_mix`). The application keeps it out: enforcement is
-- written only by a message in the area `twoFactorEnforcement`.
example : (policy (.session "adam")).AllowsOperation (messageOf "update" "accounts")
    (actorOf "adam") (.update (acmeEnforcing true) (acmeEnforcing false)) := by decide

/-! ### Rule 3: An invitation is accepted by its invitee alone, and gives no more (Covered) -/

example : (policy (.session "pat")).AllowsEntity (messageOf "accept" "members") (actorOf "pat")
    (memberEntity "pat") := by decide
-- Not by a Super Administrator, nor by an Administrator, for him.
example : ¬ (policy (.session "sara")).AllowsEntity (messageOf "accept" "members") sara
    (memberEntity "pat" (derived := ssoUser)) := by decide
example : ¬ (policy (.session "adam")).AllowsEntity (messageOf "accept" "members")
    (actorOf "adam") (memberEntity "pat") := by decide
-- Not another invitation, and not the access the invitation offers.
example : ¬ (policy (.session "pat")).AllowsEntity (messageOf "accept" "members")
    (actorOf "pat") (memberEntity "newbie") := by decide
example : ¬ (policy (.session "pat")).AllowsOperation (messageOf "load" "dns") (actorOf "pat")
    (.load (zoneEntity "z1")) := by decide

/-! ### Rule 4: A member leaves an account by removing their own membership (Covered) -/

example : (policy (.session "dora")).AllowsOperation (messageOf "remove" "members")
    (actorOf "dora") (.remove (memberEntity "dora")) := by decide
example : ¬ (policy (.session "dora")).AllowsOperation (messageOf "remove" "members")
    (actorOf "dora") (.remove (memberEntity "sven")) := by decide

/-! ### Rule 5: No member deletes an account; a user deletes their own user (Covered) -/

-- Not an Administrator, and not a Super Administrator.
example : ¬ (policy (.session "adam")).AllowsOperation (messageOf "remove" "accounts")
    (actorOf "adam")
    (.remove (accountEntity "acme" (inOrganisation "orgAcme" "enterprise"))) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (messageOf "remove" "accounts") sara
    (.remove (accountEntity "acme" (inOrganisation "orgAcme" "enterprise") ssoUser)) := by
  decide
example : (policy (.session "sara")).AllowsOperation (messageOf "remove" "users") sara
    (.remove (userEntity "sara" ssoUser)) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (messageOf "remove" "users") sara
    (.remove (userEntity "dora" ssoUser)) := by decide

/-! ### Rule 6: With 2FA enforced, a member acts in the account only with 2FA (Covered) -/

example : (policy (.session "beth")).AllowsOperation (messageOf "update" "dns")
    (actorOf "beth") (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide
-- Ben holds the same role, without two-factor authentication.
example : ¬ (policy (.session "ben")).AllowsOperation (messageOf "update" "dns")
    (actorOf "ben" (twoFactor := false))
    (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide
-- A Super Administrator too.
example : (policy (.session "boris")).AllowsOperation (messageOf "update" "dns")
    (actorOf "boris") (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide
example : ¬ (policy (.session "boris")).AllowsOperation (messageOf "update" "dns")
    (actorOf "boris" (twoFactor := false))
    (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide
-- Without enforcement, two-factor authentication is not asked for.
example : (policy (.session "dora")).AllowsOperation (messageOf "update" "dns")
    (actorOf "dora" (twoFactor := false)) (.update (zoneEntity "z1") (zoneEntity "z1")) := by
  decide

-- With `@actor.two_factor` missing from the actor's record, the field is absent, and the
-- exclusion of two-factor enforcement keeps nothing out: Ben's grants let him edit `beta`'s
-- DNS. This is why the application always passes the field. `userFacts` asks that it has a
-- value, so the check is refused.
example : (userGrants world "ben").AllowsOperation (messageOf "update" "dns")
    (actorWithout "ben" "@actor.two_factor")
    (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide
example : ¬ (policy (.session "ben")).AllowsOperation (messageOf "update" "dns")
    (actorWithout "ben" "@actor.two_factor")
    (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide

/-- A DNS record of `beta`, passed with the record `account` that lacks the field
`two_factor_enforced`: the record was passed, so the field is absent, and not left out. -/
def betaWithoutEnforcement : Query :=
  factsOf [("@id", "zb"), ("@level", "zone"), ("@zone", "zb"), ("@account", "beta"),
    ("@account.api_access", false)] []

-- A field missing from a record that was passed is not met in an exclusion: the exclusion
-- of two-factor enforcement does not apply, and Ben edits `beta`'s DNS without a second
-- factor. This is why the application passes the record with every field tested.
example : leftOut (gather (messageOf "update" "dns") (actorOf "ben" (twoFactor := false))
    betaWithoutEnforcement) "@account.two_factor_enforced" = false := by decide
example : (policy (.session "ben")).AllowsOperation (messageOf "update" "dns")
    (actorOf "ben" (twoFactor := false))
    (.update betaWithoutEnforcement betaWithoutEnforcement) := by decide

/-- The same DNS record of `beta` passed without the record `account`: the facts say that
the other three records were passed, and not that one. -/
def betaWithoutAccount : Query :=
  factsOf [("@id", "zb"), ("@level", "zone"), ("@zone", "zb"), ("@account", "beta")] []
    (passed.filter fun mark => mark.1 != "@account.")

-- With the record `account` left out, its field counts as met in the exclusion, and the
-- exclusion of two-factor enforcement applies: Ben is refused without a second factor, and
-- allowed with one.
example : leftOut (gather (messageOf "update" "dns") (actorOf "ben" (twoFactor := false))
    betaWithoutAccount) "@account.two_factor_enforced" = true := by decide
example : ¬ (policy (.session "ben")).AllowsOperation (messageOf "update" "dns")
    (actorOf "ben" (twoFactor := false))
    (.update betaWithoutAccount betaWithoutAccount) := by decide
example : (policy (.session "beth")).AllowsOperation (messageOf "update" "dns")
    (actorOf "beth") (.update betaWithoutAccount betaWithoutAccount) := by decide

/-! ### Rule 7: Under 2FA enforcement, a non-Super Administrator accepts with 2FA (Covered) -/

example : (policy (.session "pia")).AllowsEntity (messageOf "accept" "members")
    (actorOf "pia") (memberEntity "pia" "beta") := by decide
example : ¬ (policy (.session "pia")).AllowsEntity (messageOf "accept" "members")
    (actorOf "pia" (twoFactor := false)) (memberEntity "pia" "beta") := by decide
-- Paul is invited as Super Administrator.
example : (policy (.session "paul")).AllowsEntity (messageOf "accept" "members")
    (actorOf "paul" (twoFactor := false)) (memberEntity "paul" "beta") := by decide

/-! ### Rule 8: A member's own API access setting overrides the account's (Covered) -/

-- `beta` turns API access off. Beth follows it; Bill's own setting allows.
example : (policy (.session "beth")).AllowsOperation (messageOf "load" "dns") (actorOf "beth")
    (.load (zoneEntity "zb" "beta")) := by decide
example : ¬ (policy (.session "beth")).AllowsOperation
    (messageOf "load" "dns") (actorOf "beth" (channel := "api"))
    (.load (zoneEntity "zb" "beta")) := by decide
example : (policy (.session "bill")).AllowsOperation
    (messageOf "load" "dns") (actorOf "bill" (channel := "api"))
    (.load (zoneEntity "zb" "beta")) := by decide
-- A message cannot state the account's setting: `@account.api_access` is read from the
-- record of the account alone.
example : ¬ (policy (.session "beth")).AllowsOperation
    (messageOf "load" "dns" [("@account.api_access", true)])
    (actorOf "beth" (channel := "api")) (.load (zoneEntity "zb" "beta")) := by decide
-- Nor its channel: the call came through the API, whatever the message writes.
example : ¬ (policy (.session "beth")).AllowsOperation
    (messageOf "load" "dns" [("channel", "dashboard")])
    (actorOf "beth" (channel := "api")) (.load (zoneEntity "zb" "beta")) := by decide
-- `acme` allows API access; Bob's own setting blocks it, for his Global API Key too.
example : ¬ (policy (.session "bob")).AllowsOperation
    (messageOf "load" "dns") (actorOf "bob" (channel := "api"))
    (.load (zoneEntity "z1")) := by decide
example : ¬ (policy (.globalKey "bob")).AllowsOperation (messageOf "load" "dns")
    (apiActor "bob" "globalKey") (.load (zoneEntity "z1")) := by decide
example : (policy (.session "dora")).AllowsOperation
    (messageOf "load" "dns") (actorOf "dora" (channel := "api"))
    (.load (zoneEntity "z1")) := by decide

/-! ## Roles and scopes -/

-- With `$channel` not filled, the system value counts as left out, and the exclusion of
-- API calls applies: Beth does not read `beta`'s DNS, whose API access is off, even without
-- `requestGuard`. Leaving the channel out gains nothing.
example : leftOut (gather (messageOf "load" "dns") (actorWithout "beth" "$channel")
    (zoneEntity "zb" "beta")) "$channel" = true := by decide
example : ¬ (withoutRequestGuard (.session "beth")).AllowsOperation (messageOf "load" "dns")
    (actorWithout "beth" "$channel") (.load (zoneEntity "zb" "beta")) := by decide
example : ¬ (policy (.session "beth")).AllowsOperation (messageOf "load" "dns")
    (actorWithout "beth" "$channel") (.load (zoneEntity "zb" "beta")) := by decide
-- What the guard still does: where no exclusion tests the channel, a call without it is
-- allowed without `requestGuard`, and refused with it. Dora reads `acme`'s DNS, which allows
-- API access.
example : (withoutRequestGuard (.session "dora")).AllowsOperation (messageOf "load" "dns")
    (actorWithout "dora" "$channel") (.load (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "dora")).AllowsOperation (messageOf "load" "dns")
    (actorWithout "dora" "$channel") (.load (zoneEntity "z1")) := by decide
-- The same holds of the credential. No exclusion that tests `$credential` matches a read,
-- so the read without it is allowed without `requestGuard`, and refused with it.
example : (withoutRequestGuard (.session "dora")).AllowsOperation (messageOf "load" "dns")
    (actorWithout "dora" "$credential") (.load (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "dora")).AllowsOperation (messageOf "load" "dns")
    (actorWithout "dora" "$credential") (.load (zoneEntity "z1")) := by decide

/-! ### Rule 9: An account-scoped role applies to the account and all its domains (Covered) -/

example : (policy (.session "dora")).AllowsOperation (messageOf "update" "dns")
    (actorOf "dora") (.update (zoneEntity "z2") (zoneEntity "z2")) := by decide
example : ¬ (policy (.session "dora")).AllowsOperation (messageOf "update" "dns")
    (actorOf "dora") (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide

/-! ### Rule 10: A domain-scoped role applies to its named domain only (Covered) -/

example : (policy (.session "dan")).AllowsOperation (messageOf "update" "dns") (actorOf "dan")
    (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "dan")).AllowsOperation (messageOf "update" "dns")
    (actorOf "dan") (.update (zoneEntity "z2") (zoneEntity "z2")) := by decide
-- A list of `acme`'s DNS records shows Dan the one of his domain. Each record is checked as
-- its load, with the message that loads one DNS record (`Policy.visible`), and not with the
-- message that asked for the list, which none of Dan's grants names.
example : ((policy (.session "dan")).visible (messageOf "load" "dns") (actorOf "dan")
    [zoneEntity "z1", zoneEntity "z2", zoneEntity "z3"]).map (· "@id") =
      [some ("z1" : Value)] := by decide
example : ((policy (.session "dan")).visible (messageOf "list" "dns") (actorOf "dan")
    [zoneEntity "z1", zoneEntity "z2", zoneEntity "z3"]).length = 0 := by decide

/-! ### Rule 11: A role on a domain group applies to each domain in the group (Covered) -/

-- Gina's group policy is on `acme`'s domain group `prod`, of `z1` and `z3`: a pattern
-- for each, with the zone as a value.
example : (policy (.session "gina")).AllowsOperation (messageOf "update" "dns")
    (actorOf "gina") (.update (zoneEntity "z3") (zoneEntity "z3")) := by decide
example : ¬ (policy (.session "gina")).AllowsOperation (messageOf "update" "dns")
    (actorOf "gina") (.update (zoneEntity "z2") (zoneEntity "z2")) := by decide
-- `beta` has a domain group of the same id, of `zb`: it is not `acme`'s.
example : ¬ (policy (.session "gina")).AllowsOperation (messageOf "update" "dns")
    (actorOf "gina") (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide

/-! ### Rule 12: A resource-scoped role applies to its one resource only (Covered) -/

example : (policy (.session "rita")).AllowsOperation (messageOf "update" "access")
    (actorOf "rita") (.update (accessApp "app1") (accessApp "app1")) := by decide
example : ¬ (policy (.session "rita")).AllowsOperation (messageOf "update" "access")
    (actorOf "rita") (.update (accessApp "app2") (accessApp "app2")) := by decide

/-! ### Rule 13: A role is given only in a policy whose scope fits its kind (Covered) -/

/-- A role put in a member policy, passed with the record of the role,
`role`, whose field `scope` is the kind of the role, and with the type of
the policy's scope, `@scope_type`. -/
def policyRole (roleScope scopeType : Value) (derived : List (Key × Value) := []) : Query :=
  factsOf (([("@id", "p1"), ("@object", "policyRole"), ("@role.scope", roleScope),
    ("@scope_type", scopeType)] : List (Key × Value)) ++ inAccount "acme") derived

example : (policy (.session "sara")).AllowsOperation (messageOf "create" "members") sara
    (.create (policyRole "domain" "domainGroup" ssoUser)) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (messageOf "create" "members") sara
    (.create (policyRole "account" "domain" ssoUser)) := by decide

/-! ### Rule 14: A product role allows its own product, at its own level (Covered) -/

-- DNS edits DNS records, and not firewall rules.
example : (policy (.session "dora")).AllowsOperation (messageOf "update" "dns")
    (actorOf "dora") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "dora")).AllowsOperation (messageOf "update" "firewall")
    (actorOf "dora") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
-- Cloudflare R2 Read reads objects, and does not write them.
example : (policy (.session "rosa")).AllowsEntity
    (s3Message "GetObject") (apiActor "rosa" "session" "s3")
    (r2Object "acme_default_b1" "key:a.png") := by decide
example : ¬ (policy (.session "rosa")).AllowsEntity
    (s3Message "PutObject") (apiActor "rosa" "session" "s3")
    (r2Object "acme_default_b1" "key:a.png") := by decide

/-! ### Rule 15: A role with stated exceptions allows all but those exceptions (Covered) -/

-- Sam holds SSL/TLS, Caching, Performance, Page Rules, and Customization.
example : (policy (.session "sam")).AllowsOperation (messageOf "update" "ssl") (actorOf "sam")
    (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "sam")).AllowsOperation (messageOf "update" "dns")
    (actorOf "sam") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "sam")).AllowsOperation (messageOf "update" "firewall")
    (actorOf "sam") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide

/-! ### Rule 16: An Administrator does all but members, tokens, billing and security (Covered) -/

example : (policy (.session "adam")).AllowsOperation (messageOf "update" "dns")
    (actorOf "adam") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : (policy (.session "adam")).AllowsOperation (messageOf "load" "billingProfile")
    (actorOf "adam") (.load (accountPart "billingProfile")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation (messageOf "update" "billingProfile")
    (actorOf "adam")
    (.update (accountPart "billingProfile") (accountPart "billingProfile")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation (messageOf "create" "members")
    (actorOf "adam") (.create (memberEntity "newbie")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation (messageOf "load" "accountTokens")
    (actorOf "adam") (.load (accountTokenEntity "at1" "rex")) := by decide
example : (policy (.session "sara")).AllowsOperation (messageOf "update" "billingProfile") sara
    (.update (accountPart "billingProfile" (derived := ssoUser))
      (accountPart "billingProfile" (derived := ssoUser))) := by decide

/-! ### Rule 17: Administrator Read Only reads all but members and account tokens (Covered) -/

example : (policy (.session "rory")).AllowsOperation (messageOf "load" "billingProfile")
    (actorOf "rory") (.load (accountPart "billingProfile")) := by decide
example : ¬ (policy (.session "rory")).AllowsOperation (messageOf "update" "dns")
    (actorOf "rory") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "rory")).AllowsOperation (messageOf "load" "accountTokens")
    (actorOf "rory") (.load (accountTokenEntity "at1" "rex")) := by decide
example : ¬ (policy (.session "rory")).AllowsOperation (messageOf "load" "members")
    (actorOf "rory") (.load (memberEntity "sven")) := by decide

/-! ### Rule 18: A Domain Administrator has its domains, and reads three account areas (Covered) -/

example : (policy (.session "dave")).AllowsOperation (messageOf "update" "firewall")
    (actorOf "dave") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : (policy (.session "dave")).AllowsOperation (messageOf "load" "firewall")
    (actorOf "dave") (.load (accountPart "firewall")) := by decide
example : ¬ (policy (.session "dave")).AllowsOperation (messageOf "update" "firewall")
    (actorOf "dave") (.update (accountPart "firewall") (accountPart "firewall")) := by decide
example : ¬ (policy (.session "dave")).AllowsOperation (messageOf "update" "firewall")
    (actorOf "dave") (.update (zoneEntity "z2") (zoneEntity "z2")) := by decide

/-! ### Rule 19: A member has their own policies and those of their user groups (Covered) -/

-- Gina's own policy gives Cloudflare Access; her group's gives DNS on `prod`.
example : (policy (.session "gina")).AllowsOperation (messageOf "update" "access")
    (actorOf "gina") (.update (accessApp "app2") (accessApp "app2")) := by decide
example : (policy (.session "gina")).AllowsOperation (messageOf "update" "dns")
    (actorOf "gina") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "gina")).AllowsOperation (messageOf "update" "firewall")
    (actorOf "gina") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide

/-! ### Rule 20: A denying member policy refuses what other policies allow (Covered) -/

-- Mia has DNS on the account, and a denying policy on `z2`.
example : (policy (.session "mia")).AllowsOperation (messageOf "update" "dns") (actorOf "mia")
    (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "mia")).AllowsOperation (messageOf "update" "dns")
    (actorOf "mia") (.update (zoneEntity "z2") (zoneEntity "z2")) := by decide
-- Dex holds Super Administrator only in a denying policy: it refuses all of `beta`, and
-- makes him no Super Administrator.
example : ¬ (policy (.session "dex")).AllowsOperation (messageOf "update" "dns")
    (actorOf "dex") (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide
example : ¬ (policy (.session "dex")).AllowsOperation (creatingUnder "beta")
    (actorOf "dex") (.create (newOrganisation "enterprise")) := by decide
-- Sid's policies allow and deny Super Administrator on `beta`: the deny wins.
example : ¬ (policy (.session "sid")).AllowsOperation (creatingUnder "beta")
    (actorOf "sid") (.create (newOrganisation "enterprise")) := by decide
example : (policy (.session "boris")).AllowsOperation (creatingUnder "beta")
    (actorOf "boris") (.create (newOrganisation "enterprise")) := by decide
-- Nina has DNS, and a denying SSL/TLS policy: it denies what that role grants, and the
-- role's own exception, DNS, stays hers.
example : (policy (.session "nina")).AllowsOperation (messageOf "update" "dns")
    (actorOf "nina") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : ¬ (policy (.session "nina")).AllowsOperation (messageOf "update" "ssl")
    (actorOf "nina") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
-- Axel is an Administrator denied Super Administrator: nothing is left. A Super
-- Administrator's verified email is a condition, not an exception of the role, so the
-- deny takes the domain groups away whatever his address. Adam, an Administrator with
-- no deny, reads them with his address unverified; Axel does not, unverified or not.
example : ¬ (policy (.session "axel")).AllowsOperation (messageOf "update" "dns")
    (actorOf "axel") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : (policy (.session "adam")).AllowsOperation (messageOf "load" "domainGroups")
    (actorOf "adam" (verified := false)) (.load (accountPart "domainGroups")) := by decide
example : ¬ (policy (.session "axel")).AllowsOperation (messageOf "load" "domainGroups")
    (actorOf "axel" (verified := false)) (.load (accountPart "domainGroups")) := by decide
example : ¬ (policy (.session "axel")).AllowsOperation (messageOf "load" "domainGroups")
    (actorOf "axel") (.load (accountPart "domainGroups")) := by decide

/-! ### Rule 21: A SCIM-synced user group and its members change only through SCIM (Covered) -/

/-- A user group of `acme`, with where it comes from, its field `@source`. -/
def userGroupEntity (id source : Value) (derived : List (Key × Value) := []) : Query :=
  factsOf (([("@id", id), ("@object", "userGroup"), ("@source", source)] :
    List (Key × Value)) ++ inAccount "acme") derived

/-- Dora's place in a user group, passed with the record of the group,
`group`, whose field `source` says where it comes from. -/
def groupMemberEntity (group source : Value) (derived : List (Key × Value) := []) : Query :=
  factsOf (([("@id", "dora"), ("@object", "groupMember"), ("@group", group),
    ("@group.source", source)] : List (Key × Value)) ++ inAccount "acme") derived

example : (policy (.session "sara")).AllowsOperation (messageOf "update" "members") sara
    (.update (userGroupEntity "manualOps" "manual" ssoUser)
      (userGroupEntity "manualOps" "manual" ssoUser)) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (messageOf "update" "members") sara
    (.update (userGroupEntity "scimOps" "scim" ssoUser)
      (userGroupEntity "scimOps" "scim" ssoUser)) := by decide
example : (policy (.session "sara")).AllowsOperation (messageOf "create" "members") sara
    (.create (groupMemberEntity "manualOps" "manual" ssoUser)) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (messageOf "create" "members") sara
    (.create (groupMemberEntity "scimOps" "scim" ssoUser)) := by decide
example : (policy (.session "sara")).AllowsOperation
    (messageOf "create" "members")
    (actorOf "sara" (channel := "scim")) (.create (groupMemberEntity "scimOps" "scim" ssoUser)) :=
  by decide
-- A message that writes `channel: scim` from the dashboard is still refused.
example : ¬ (policy (.session "sara")).AllowsOperation
    (messageOf "create" "members" [("channel", "scim")])
    sara (.create (groupMemberEntity "scimOps" "scim" ssoUser)) := by decide

/-- A new member of `acme` passed without the record `group`: a member is in no user
group, and the facts say that the other three records were passed, and not that one. -/
def newbieWithoutGroup : Query :=
  factsOf (([("@id", "newbie"), ("@object", "member"), ("@level", "account"),
    ("@member", "newbie")] : List (Key × Value)) ++ inAccount "acme") ssoUser
    (passed.filter fun mark => mark.1 != "@group.")

-- With the record `group` left out, `@group.source` counts as met, and the exclusion of
-- changes to what SCIM syncs applies: Sara invites no member.
example : leftOut (gather (messageOf "create" "members") sara newbieWithoutGroup)
    "@group.source" = true := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (messageOf "create" "members") sara
    (.create newbieWithoutGroup) := by decide
-- The same member with the record `group` passed with no fields, as a member that is in no
-- group is: the field is absent, the exclusion does not apply, and Sara invites them.
example : leftOut (gather (messageOf "create" "members") sara
    (memberEntity "newbie" (derived := ssoUser))) "@group.source" = false := by decide
example : (policy (.session "sara")).AllowsOperation (messageOf "create" "members") sara
    (.create (memberEntity "newbie" (derived := ssoUser))) := by decide

/-! ### Rule 22: The account team edits only while the approved window lasts (Derived value) -/

/-!
The application works out `%editing_window_open`, from the end of the
duration the Super Administrator chose, stored on the account, and the
time now: `true` while the time now is before the end. A policy cannot
compare two times (`no_policy_checks_expiry`).
-/

/-- The derived value of a check made while the account team's window is
open. -/
def windowOpen : List (Key × Value) := [("%editing_window_open", true)]

example : (policy .accountTeam).AllowsOperation (messageOf "update" "dns") teamCall
    (.update (zoneEntity "z1" (derived := windowOpen))
      (zoneEntity "z1" (derived := windowOpen))) := by decide
example : ¬ (policy .accountTeam).AllowsOperation (messageOf "update" "dns") teamCall
    (.update (zoneEntity "z1" (derived := [("%editing_window_open", false)]))
      (zoneEntity "z1" (derived := [("%editing_window_open", false)]))) := by decide
-- Left out, the grant that tests it gives nothing.
example : ¬ (policy .accountTeam).AllowsOperation (messageOf "update" "dns") teamCall
    (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
-- A message cannot state it.
example : ¬ (policy .accountTeam).AllowsOperation
    (messageOf "update" "dns" [("%editing_window_open", true)])
    (requestOf "dashboard" "session")
    (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide

/-! ### Rule 23: The account team does nothing only a Super Administrator may (Covered) -/

example : (policy .accountTeam).AllowsOperation (messageOf "update" "firewall") teamCall
    (.update (accountPart "firewall" (derived := windowOpen))
      (accountPart "firewall" (derived := windowOpen))) := by decide
-- It extends no window of its own, invites no member, makes no account token.
example : ¬ (policy .accountTeam).AllowsOperation (messageOf "update" "teamAccess")
    (requestOf "dashboard" "session") (.update (accountPart "teamAccess" (derived := windowOpen))
      (accountPart "teamAccess" (derived := windowOpen))) := by decide
example : ¬ (policy .accountTeam).AllowsOperation (messageOf "create" "members") teamCall
    (.create (memberEntity "newbie" (derived := windowOpen))) := by decide
example : ¬ (policy .accountTeam).AllowsOperation (messageOf "create" "accountTokens")
    teamCall (.create (accountTokenEntity "at8" "team" windowOpen)) := by decide
example : ¬ (policy .accountTeam).AllowsEntity (messageOf "enableConnector" "ssoConnectors")
    teamCall (connectorEntity "acme" "new.example" true (derived := windowOpen)) := by decide
example : ¬ (policy .accountTeam).AllowsEntity (messageOf "accept" "members") teamCall
    (memberEntity "pat" (derived := windowOpen)) := by decide

/-- `acme` as an entity in the area `accounts`, with the end of the account
team's window written as a field of the account itself: the facts as they
must never be passed. -/
def acmeTeamWindow (ends : Nat) : Query :=
  accountEntity "acme" (inOrganisation "orgAcme" "enterprise" ++
    ([("@team_access_end", .number ends)] : List (Key × Value))) windowOpen

-- What this shows: if a plain `update` in `accounts` wrote the end of the team's window,
-- the team would extend its own window. The check allows it, as no pattern keeps a field
-- as it is stored (`Policy.AllowsOperation.update_mix`). The application keeps it out:
-- the window is written only by a message in the area `teamAccess`.
example : (policy .accountTeam).AllowsOperation (messageOf "update" "accounts") teamCall
    (.update (acmeTeamWindow 5) (acmeTeamWindow 500)) := by decide

/-! ## Organizations -/

/-! ### Rule 24: An Organization's Super Administrators run each of its accounts (Covered) -/

example : (policy (.session "olga")).AllowsOperation (messageOf "update" "dns")
    (actorOf "olga") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : (policy (.session "olga")).AllowsOperation (messageOf "create" "members")
    (actorOf "olga") (.create (memberEntity "newbie")) := by decide
example : ¬ (policy (.session "olga")).AllowsOperation (messageOf "update" "dns")
    (actorOf "olga") (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide

/-- A DNS record of `acme`, passed with an account record that enforces
two-factor authentication and turns API access off. -/
def acmeLocked : Query :=
  factsOf [("@id", "z1"), ("@level", "zone"), ("@zone", "z1"), ("@account", "acme"),
    ("@account.two_factor_enforced", true), ("@account.api_access", false)] []

-- The account's settings hold for implicit access as for a member.
example : ¬ (policy (.session "olga")).AllowsOperation
    (messageOf "update" "dns") (actorOf "olga" (channel := "api"))
    (.update acmeLocked acmeLocked) := by decide
example : ¬ (policy (.session "olga")).AllowsOperation (messageOf "update" "dns")
    (actorOf "olga" (twoFactor := false)) (.update acmeLocked acmeLocked) := by decide
example : (policy (.session "olga")).AllowsOperation (messageOf "update" "dns")
    (actorOf "olga") (.update acmeLocked acmeLocked) := by decide

/-! ### Rule 25: A Distributor's access reaches its child Organizations' accounts (Covered) -/

example : (policy (.session "dina")).AllowsOperation (messageOf "update" "firewall")
    (actorOf "dina")
    (.update (accountPart "firewall" "gamma") (accountPart "firewall" "gamma")) := by decide
example : ¬ (policy (.session "dina")).AllowsOperation (messageOf "update" "firewall")
    (actorOf "dina") (.update (accountPart "firewall") (accountPart "firewall")) := by decide

/-! ### Rule 26: An Organization Super Administrator manages it and its members (Covered) -/

example : (policy (.session "olga")).AllowsOperation (messageOf "create" "orgMembers")
    (actorOf "olga") (.create (orgMemberEntity "newbie" "orgAcme")) := by decide
example : (policy (.session "olga")).AllowsOperation (messageOf "update" "organisations")
    (actorOf "olga")
    (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "enterprise")) := by
  decide
example : ¬ (policy (.session "olga")).AllowsOperation (messageOf "create" "orgMembers")
    (actorOf "olga") (.create (orgMemberEntity "newbie" "dist")) := by decide
-- The Distributor's administrator manages its MSSP Organizations too.
example : (policy (.session "dina")).AllowsOperation (messageOf "create" "orgMembers")
    (actorOf "dina") (.create (orgMemberEntity "newbie" "mssp")) := by decide

/-! ### Rule 27: An Organization's kind is set when it is created (Covered) -/

/-!
An update is two questions, one on the stored Organization and one on the
updated one, and no pattern says that a fact keeps its value
(`Policy.AllowsOperation.update_mix`). The grant writes the kind the
Organization's record stores, `@kind`, followed from the membership's link,
so the updated Organization must have it too.
-/

example : (policy (.session "olga")).AllowsOperation (messageOf "update" "organisations")
    (actorOf "olga")
    (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "enterprise")) := by
  decide
example : ¬ (policy (.session "olga")).AllowsOperation (messageOf "update" "organisations")
    (actorOf "olga")
    (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "mssp")) := by decide

/-! ### Rule 28: Through the API, managing an Organization takes the Global API Key (Covered) -/

/-!
No permission group grants reading, updating or deleting an Organization,
or managing its members, so a token is refused by default deny. The
credential is `$credential`, a system value the core fills: a message that
writes `credential: globalKey` changes nothing. The Global API Key has its user's
access.
-/

example : (policy (.globalKey "olga")).AllowsOperation
    (messageOf "update" "organisations") (apiActor "olga" "globalKey")
    (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "enterprise")) := by
  decide
example : ¬ (policy (.userToken "t11")).AllowsOperation
    (messageOf "update" "organisations") (apiActor "olga" "userToken")
    (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "enterprise")) := by
  decide
example : ¬ (policy (.userToken "t11")).AllowsOperation
    (messageOf "create" "orgMembers" [("credential", "globalKey")])
    (apiActor "olga" "userToken") (.create (orgMemberEntity "newbie" "orgAcme")) := by decide

/-! ### Rule 29: Accepting or creating an Organization takes two-factor or SSO (Derived value) -/

/-!
The pending Organization membership, and a Super Administrator membership
of an Enterprise account, give one pattern with `@actor.two_factor: true`
and one with `%sso_domain_user: true`. The application works out
`%sso_domain_user` from the user's email address and the records of email
domains: the domain is the part of the address after `@`
(`no_policy_checks_email_domain`), and the value is `true` when that
domain's record names an enabled SSO connector.
-/

example : (policy (.session "pete")).AllowsEntity (messageOf "accept" "orgMembers")
    (actorOf "pete") (orgMemberEntity "pete" "orgAcme") := by decide
example : (policy (.session "pete")).AllowsEntity (messageOf "accept" "orgMembers")
    (actorOf "pete" (twoFactor := false)) (orgMemberEntity "pete" "orgAcme" ssoUser) := by
  decide
example : ¬ (policy (.session "pete")).AllowsEntity (messageOf "accept" "orgMembers")
    (actorOf "pete" (twoFactor := false)) (orgMemberEntity "pete" "orgAcme") := by decide
example : (policy (.session "boris")).AllowsOperation (creatingUnder "beta")
    (actorOf "boris" (twoFactor := false))
    (.create (newOrganisation "enterprise" (derived := ssoUser))) := by decide
example : ¬ (policy (.session "boris")).AllowsOperation (creatingUnder "beta")
    (actorOf "boris" (twoFactor := false)) (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 30: The invitee's own user token accepts, with no further permission (Covered) -/

-- Pete's token `tp` holds no permission.
example : (policy (.userToken "tp")).AllowsEntity
    (messageOf "accept" "orgMembers")
    (apiActor "pete" "userToken") (orgMemberEntity "pete" "orgAcme") := by decide
example : ¬ (policy (.userToken "tp")).AllowsEntity
    (messageOf "accept" "orgMembers")
    (apiActor "pete" "userToken") (orgMemberEntity "newbie" "orgAcme") := by decide

/-! ### Rule 31: Only Enterprise Super Administrators create Organizations (Covered) -/

example : (policy (.session "boris")).AllowsOperation (creatingUnder "beta")
    (actorOf "boris") (.create (newOrganisation "enterprise")) := by decide
-- Bea is Super Administrator of `delta`, on the Free plan; Alex is Administrator of `beta`.
example : ¬ (policy (.session "bea")).AllowsOperation (creatingUnder "delta")
    (actorOf "bea") (.create (newOrganisation "enterprise")) := by decide
example : ¬ (policy (.session "alex")).AllowsOperation (creatingUnder "beta")
    (actorOf "alex") (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 32: No Organization is made by one whose Enterprise account is in one (Covered) -/

-- Sara's Enterprise account `acme` is in `orgAcme`; the record of it takes the right away.
example : ¬ (policy (.session "sara")).AllowsOperation (creatingUnder "acme")
    sara (.create (newOrganisation "enterprise" (derived := ssoUser))) := by decide

/-- The world with `acme` in no Organization, and nothing else changed. -/
def worldAcmeAlone : World :=
  { world with accounts := world.accounts.map fun account =>
      if account.id == ("acme" : Value) then { account with organisation := none } else account }

-- The kernel checks the policy of this world too.
example : (policyOf worldAcmeAlone (.session "sara")).Definable := by decide +kernel
example : (policyOf worldAcmeAlone (.session "sara")).AllowsOperation
    (creatingUnder "acme") sara
    (.create (newOrganisation "enterprise" (derived := ssoUser))) := by decide
-- Carl runs Enterprise `eta`, in none, and Free `gamma`, in an MSSP: only Enterprise counts.
example : (policy (.session "carl")).AllowsOperation (creatingUnder "eta")
    (actorOf "carl") (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 33: A user creates one Enterprise Organization at most (Covered) -/

-- Otto runs `eta`, an Enterprise account in no Organization, and has created `orgOtto`.
example : ¬ (policy (.session "otto")).AllowsOperation (creatingUnder "eta")
    (actorOf "otto") (.create (newOrganisation "enterprise")) := by decide

/-- The world without the Organization Otto created, and nothing else changed. -/
def worldWithoutOrgOtto : World :=
  { world with organisations := world.organisations.filter fun organisation =>
      organisation.id != "orgOtto" }

-- The kernel checks the policy of this world too.
example : (policyOf worldWithoutOrgOtto (.session "otto")).Definable := by decide +kernel
example : (policyOf worldWithoutOrgOtto (.session "otto")).AllowsOperation
    (creatingUnder "eta") (actorOf "otto")
    (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 34: A company has one Enterprise Organization at most (Covered) -/

/-!
A user may run Enterprise accounts of several companies, so the message
names the account acted under (`account`), and the pattern that account's
membership gives asks for it. The new Organization is for that account's
company, a stored link. The application follows it and passes the
company's record as `company`. The record keeps, as a yes or no field
written when the company's Enterprise Organization is created, whether it
has one (`has_enterprise_org`): a stored fact, not a search. The pattern
asks for `@company.has_enterprise_org: false`, so a company that has one is
refused, and so is a check made without the company's record.
-/

example : (policy (.session "boris")).AllowsOperation (creatingUnder "beta")
    (actorOf "boris") (.create (newOrganisation "enterprise")) := by decide
-- If `beta`'s company already had one.
example : ¬ (policy (.session "boris")).AllowsOperation (creatingUnder "beta")
    (actorOf "boris") (.create (newOrganisation "enterprise" (company := some true))) := by
  decide
-- The company's record left out: the grant that tests it gives nothing.
example : ¬ (policy (.session "boris")).AllowsOperation (creatingUnder "beta")
    (actorOf "boris") (.create (newOrganisation "enterprise" (company := none))) := by decide
-- Carl runs Enterprise `eta` and Free `gamma`. Under `eta` he creates one; under `gamma`,
-- whose membership gives no such pattern, he does not, nor with no account named.
example : (policy (.session "carl")).AllowsOperation (creatingUnder "eta")
    (actorOf "carl") (.create (newOrganisation "enterprise")) := by decide
example : ¬ (policy (.session "carl")).AllowsOperation (creatingUnder "gamma")
    (actorOf "carl") (.create (newOrganisation "enterprise")) := by decide
example : ¬ (policy (.session "carl")).AllowsOperation (messageOf "create" "organisations")
    (actorOf "carl") (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 35: Through the API, an Organization is created by key or User Details (Covered) -/

example : (policy (.globalKey "boris")).AllowsOperation
    (creatingUnder "beta") (apiActor "boris" "globalKey")
    (.create (newOrganisation "enterprise")) := by decide
-- `tb1` holds User Details Write; `tb2` holds DNS Write on `beta`.
example : (policy (.userToken "tb1")).AllowsOperation
    (creatingUnder "beta") (apiActor "boris" "userToken")
    (.create (newOrganisation "enterprise")) := by decide
example : ¬ (policy (.userToken "tb2")).AllowsOperation
    (creatingUnder "beta") (apiActor "boris" "userToken")
    (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 36: A Distributor creates child MSSP Organizations (Covered) -/

example : (policy (.session "dina")).AllowsOperation (messageOf "create" "organisations")
    (actorOf "dina") (.create (newOrganisation "mssp" (some "dist"))) := by decide
example : ¬ (policy (.session "mona")).AllowsOperation (messageOf "create" "organisations")
    (actorOf "mona") (.create (newOrganisation "mssp" (some "dist"))) := by decide

/-! ### Rule 37: An MSSP nests sub-Organizations five levels deep at most (Derived value) -/

/-!
The application works out `%within_nesting_limit` from the parent links of
the Organizations above the new one: the depth of the new Organization
below its MSSP Organization, compared with five
(`Policy.no_policy_orders_two_keys`).
-/

example : (policy (.session "mona")).AllowsOperation (messageOf "create" "organisations")
    (actorOf "mona") (.create (newOrganisation "mssp" (some "mssp")
      (derived := [("%within_nesting_limit", true)]))) := by decide
example : ¬ (policy (.session "mona")).AllowsOperation (messageOf "create" "organisations")
    (actorOf "mona") (.create (newOrganisation "mssp" (some "mssp")
      (derived := [("%within_nesting_limit", false)]))) := by decide

/-! ### Rule 38: An Enterprise Organization creates five Free accounts at most (Derived value) -/

/-!
The application counts the Free accounts the Organization has created, from
the accounts' records, and passes `%below_free_account_limit`. The count is
compared with five (`Policy.no_policy_orders_two_keys`).
-/

/-- A new account in `orgAcme`, with whether the Organization is below its
limit of Free accounts. -/
def newAcmeAccount (below : Bool) : Query :=
  accountEntity "new1" (inOrganisation "orgAcme" "enterprise")
    [("%below_free_account_limit", .boolean below)]

example : (policy (.session "olga")).AllowsOperation (messageOf "create" "accounts")
    (actorOf "olga") (.create (newAcmeAccount true)) := by decide
example : ¬ (policy (.session "olga")).AllowsOperation (messageOf "create" "accounts")
    (actorOf "olga") (.create (newAcmeAccount false)) := by decide

/-! ### Rule 39: An MSSP's Super Administrators create its customer accounts (Covered) -/

/-- A new account in an MSSP Organization under `dist`. -/
def newMsspAccount (organisation : Value) : Query :=
  accountEntity "new2" (inOrganisation organisation "mssp" (some "dist"))
    [("%below_free_account_limit", false)]

-- With no limit, by the MSSP's own administrator or its Distributor's.
example : (policy (.session "mona")).AllowsOperation (messageOf "create" "accounts")
    (actorOf "mona") (.create (newMsspAccount "mssp")) := by decide
example : (policy (.session "dina")).AllowsOperation (messageOf "create" "accounts")
    (actorOf "dina") (.create (newMsspAccount "mssp")) := by decide
example : ¬ (policy (.session "olga")).AllowsOperation (messageOf "create" "accounts")
    (actorOf "olga") (.create (newMsspAccount "mssp")) := by decide

/-! ### Rule 40: API and OAuth tokens do not create accounts in an Organization (Covered) -/

-- Olga's token, on all accounts, changes an account's settings.
example : (policy (.userToken "t11")).AllowsOperation
    (messageOf "update" "accounts") (apiActor "olga" "userToken")
    (.update (accountEntity "acme" (inOrganisation "orgAcme" "enterprise"))
      (accountEntity "acme" (inOrganisation "orgAcme" "enterprise"))) := by decide
-- It does not create an account in her Organization, which she may herself.
example : ¬ (policy (.userToken "t11")).AllowsOperation
    (messageOf "create" "accounts") (apiActor "olga" "userToken")
    (.create (newAcmeAccount true)) := by decide
-- The credential is read from the system values the core filled: a message that writes
-- `credential: session` changes nothing.
example : ¬ (policy (.userToken "t11")).AllowsOperation
    (messageOf "create" "accounts" [("credential", "session")]) (apiActor "olga" "userToken")
    (.create (newAcmeAccount true)) := by decide
example : (policy (.session "olga")).AllowsOperation
    (messageOf "create" "accounts") (actorOf "olga" (channel := "api"))
    (.create (newAcmeAccount true)) := by decide
-- The policy checked is the token's because the credential is a token, and the exclusion
-- reads the credential from `$credential`. The rule rests on the core filling that value
-- in agreement with the principal whose policy it checks. A pairing the core never makes
-- shows it: the token's policy, checked with the facts of a session, would create the
-- account.
example : (policy (.userToken "t11")).AllowsOperation
    (messageOf "create" "accounts") (actorOf "olga" (channel := "api"))
    (.create (newAcmeAccount true)) := by decide

-- With `$credential` not filled, the system value counts as met in the exclusion of
-- tokens, which applies: Olga's token creates no account in her Organization, even without
-- `requestGuard`. Leaving the credential out gains nothing.
example : ¬ (withoutRequestGuard (.userToken "t11")).AllowsOperation
    (messageOf "create" "accounts") (actorWithout "olga" "$credential" "api")
    (.create (newAcmeAccount true)) := by decide
example : ¬ (policy (.userToken "t11")).AllowsOperation
    (messageOf "create" "accounts") (actorWithout "olga" "$credential" "api")
    (.create (newAcmeAccount true)) := by decide
-- Nor does her session, checked without it: the exclusion cannot tell a session from a
-- token there, and applies.
example : ¬ (withoutRequestGuard (.session "olga")).AllowsOperation
    (messageOf "create" "accounts") (actorWithout "olga" "$credential")
    (.create (newAcmeAccount true)) := by decide

/-! ### Rule 41: An account's Super Administrator adds it to an Organization if in none (Covered) -/

/-!
Adding an account bears on two records, the account and the Organization,
and each is asked on its own (rules 41 and 42). This is the account's
question: its Super Administrator, while it has no `@organisation`. An
account in no Organization has no such field, by design, so the exclusion
of `@organisation: *` does not apply to it.
-/

example : (policy (.session "bea")).AllowsEntity (messageOf "addToOrganisation" "accounts")
    (actorOf "bea") (accountEntity "delta") := by decide
example : ¬ (policy (.session "bea")).AllowsEntity (messageOf "addToOrganisation" "accounts")
    (actorOf "bea") (accountEntity "delta" (inOrganisation "orgOtto" "enterprise")) := by decide
-- Alex is Administrator of `beta`, not Super Administrator.
example : ¬ (policy (.session "alex")).AllowsEntity (messageOf "addToOrganisation" "accounts")
    (actorOf "alex") (accountEntity "beta") := by decide
-- What this shows: if a plain `update` in `accounts` wrote the account's Organization,
-- Alex would put `beta` in `orgOtto`. The check allows it: his grant takes the account
-- whatever `@organisation` holds, and no pattern keeps a field as it is stored
-- (`Policy.AllowsOperation.update_mix`). The application keeps it out: an account's
-- Organization is written only by `addToOrganisation` with `addAccount`, and by
-- `moveAccount` with `receiveAccount`.
example : (policy (.session "alex")).AllowsOperation (messageOf "update" "accounts")
    (actorOf "alex")
    (.update (accountEntity "beta") (accountEntity "beta" (inOrganisation "orgOtto" "enterprise")))
  := by decide

/-! ### Rule 42: Only the target Organization's Super Administrator adds an account (Covered) -/

example : (policy (.session "olga")).AllowsEntity (messageOf "addAccount" "organisations")
    (actorOf "olga") (orgEntity "orgAcme" "enterprise") := by decide
-- Bea runs `delta`, and is no administrator of `orgAcme`.
example : ¬ (policy (.session "bea")).AllowsEntity (messageOf "addAccount" "organisations")
    (actorOf "bea") (orgEntity "orgAcme" "enterprise") := by decide

/-! ### Rule 43: MSSP and Distributor Organizations take in no existing account (Covered) -/

/-- The message of moving an account to an Organization, which it names. -/
def movingTo (target : Value) : Query :=
  messageOf "moveAccount" "accounts" [("target", target)]

/-- The record of the Organization an account is moved to, `target_org`,
with the key that says it was passed and the Distributor above it. -/
def targetOrg (distributor : Value) : List (Key × Value) :=
  [("@target_org.", true), ("@target_org.distributor", distributor)]

-- An Enterprise Organization takes one in; an MSSP or a Distributor does not.
example : (policy (.session "olga")).AllowsEntity (messageOf "addAccount" "organisations")
    (actorOf "olga") (orgEntity "orgAcme" "enterprise") := by decide
example : ¬ (policy (.session "mona")).AllowsEntity (messageOf "addAccount" "organisations")
    (actorOf "mona") (orgEntity "mssp" "mssp" (some "dist")) := by decide
example : ¬ (policy (.session "dina")).AllowsEntity (messageOf "addAccount" "organisations")
    (actorOf "dina") (orgEntity "dist" "distributor") := by decide
-- Nor by a move: Bea runs `delta`, in none, and `msspB`.
example : ¬ (policy (.session "bea")).AllowsEntity (movingTo "msspB") (actorOf "bea")
    (accountEntity "delta" (targetOrg "dist")) := by decide
example : ¬ (policy (.session "bea")).AllowsEntity (messageOf "receiveAccount" "organisations")
    (actorOf "bea") (orgEntity "msspB" "mssp" (some "dist")) := by decide

/-! ### Rule 44: A Distributor moves accounts between its MSSP Organizations (Covered) -/

/-!
A move bears on the account and on the Organization that receives it, each
asked on its own. The message names the receiving Organization. The
account's question is passed the record of the Organization the account is
in, `org`, and the record of the one the message names, `target_org`, each
with the Distributor above it.
-/

/-- `gamma`, in `mssp` under `dist`, moved to an Organization under a
Distributor. -/
def gammaTo (distributor : Value) : Query :=
  accountEntity "gamma" (inOrganisation "mssp" "mssp" (some "dist") ++ targetOrg distributor)

example : (policy (.session "dina")).AllowsEntity (movingTo "msspB") (actorOf "dina")
    (gammaTo "dist") := by decide
example : (policy (.session "dina")).AllowsEntity (messageOf "receiveAccount" "organisations")
    (actorOf "dina") (orgEntity "msspB" "mssp" (some "dist")) := by decide
-- Mona runs `mssp` and `msspB`, and is no Distributor; Gus is Administrator of `gamma`.
example : ¬ (policy (.session "mona")).AllowsEntity (movingTo "msspB") (actorOf "mona")
    (gammaTo "dist") := by decide
example : ¬ (policy (.session "mona")).AllowsEntity
    (messageOf "receiveAccount" "organisations")
    (actorOf "mona") (orgEntity "msspB" "mssp" (some "dist")) := by decide
example : ¬ (policy (.session "gus")).AllowsEntity (movingTo "msspB") (actorOf "gus")
    (gammaTo "dist") := by decide
-- What this shows: if a plain `update` in `accounts` wrote the account's Organization,
-- Gus, an Administrator of `gamma`, would move it from `mssp` to `orgAcme`. The check
-- allows it, for the same reason as under rule 41. The application keeps it out.
example : (policy (.session "gus")).AllowsOperation (messageOf "update" "accounts")
    (actorOf "gus")
    (.update (accountEntity "gamma" (inOrganisation "mssp" "mssp" (some "dist")))
      (accountEntity "gamma" (inOrganisation "orgAcme" "enterprise"))) := by decide
-- An account of an Enterprise Organization does not move.
example : ¬ (policy (.session "olga")).AllowsEntity (movingTo "msspB") (actorOf "olga")
    (accountEntity "acme" (inOrganisation "orgAcme" "enterprise" ++ targetOrg "dist")) := by
  decide

/-! ### Rule 45: A move stays within one Distributor (Covered) -/

-- Dina also runs `dist2`, with `mssp3`; `gamma` is under `dist`.
example : (policy (.session "dina")).AllowsEntity (messageOf "receiveAccount" "organisations")
    (actorOf "dina") (orgEntity "mssp3" "mssp" (some "dist2")) := by decide
example : ¬ (policy (.session "dina")).AllowsEntity (movingTo "mssp3") (actorOf "dina")
    (gammaTo "dist2") := by decide

/-! ## API tokens -/

/-- The derived values of a check by Sara within a token's dates. -/
def saraValid : List (Key × Value) := saraWith [("%within_validity", true)]

/-- The derived values of a check by Sara from an address a token's filter
allows. -/
def saraAllowedAddress : List (Key × Value) := saraWith [("%client_ip_allowed", true)]

/-! ### Rule 46: A token acts only on the accounts and zones it includes (Covered) -/

example : (policy (.userToken "t5")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken") (.update (zoneEntity "z3" (derived := saraValid))
      (zoneEntity "z3" (derived := saraValid))) := by decide
example : ¬ (policy (.userToken "t5")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken") (.update (zoneEntity "z1" (derived := saraValid))
      (zoneEntity "z1" (derived := saraValid))) := by decide

/-! ### Rule 47: A resource a token policy excludes is out of its reach (Covered) -/

-- `t1` includes all zones of `acme` and excludes `z2`.
example : (policy (.userToken "t1")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken") (.update (zoneEntity "z1" (derived := saraAllowedAddress))
      (zoneEntity "z1" (derived := saraAllowedAddress))) := by decide
example : ¬ (policy (.userToken "t1")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken") (.update (zoneEntity "z2" (derived := saraAllowedAddress))
      (zoneEntity "z2" (derived := saraAllowedAddress))) := by decide

/-! ### Rule 48: A denying token policy refuses what its other policies allow (Covered) -/

-- `t6` allows DNS and analytics on `acme`, and denies DNS on `z3`.
example : (policy (.userToken "t6")).AllowsOperation
    (messageOf "load" "analytics") (saraVia "api" "userToken")
    (.load (zoneEntity "z3" (derived := ssoUser))) := by decide
example : (policy (.userToken "t6")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken") (.update (zoneEntity "z1" (derived := ssoUser))
      (zoneEntity "z1" (derived := ssoUser))) := by decide
example : ¬ (policy (.userToken "t6")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken") (.update (zoneEntity "z3" (derived := ssoUser))
      (zoneEntity "z3" (derived := ssoUser))) := by decide

/-! ### Rule 49: A permission group grants its area at its level, with Read or Edit (Covered) -/

-- `t7` holds Analytics Read, a zone group.
example : (policy (.userToken "t7")).AllowsOperation
    (messageOf "load" "analytics") (saraVia "api" "userToken")
    (.load (zoneEntity "z1" (derived := ssoUser))) := by decide
example : ¬ (policy (.userToken "t7")).AllowsOperation
    (messageOf "load" "analytics") (saraVia "api" "userToken")
    (.load (accountPart "analytics" (derived := ssoUser))) := by decide
example : ¬ (policy (.userToken "t7")).AllowsOperation
    (messageOf "update" "analytics") (saraVia "api" "userToken")
    (.update (zoneEntity "z1" (derived := ssoUser))
      (zoneEntity "z1" (derived := ssoUser))) := by decide
-- Account Settings Edit manages members: Olga's `t11`, on all accounts.
example : (policy (.userToken "t11")).AllowsOperation
    (messageOf "create" "members") (apiActor "olga" "userToken")
    (.create (memberEntity "newbie")) := by decide
example : ¬ (policy (.userToken "t7")).AllowsOperation
    (messageOf "create" "members") (saraVia "api" "userToken")
    (.create (memberEntity "newbie" (derived := ssoUser))) := by decide
-- API Tokens Edit creates user tokens: `t8` does, `t5` does not.
example : (policy (.userToken "t8")).AllowsOperation
    (messageOf "create" "apiTokens") (saraVia "api" "userToken")
    (.create (userTokenEntity "t13" "sara" ssoUser)) := by decide
example : ¬ (policy (.userToken "t5")).AllowsOperation
    (messageOf "create" "apiTokens") (saraVia "api" "userToken")
    (.create (userTokenEntity "t13" "sara" saraValid)) := by decide

/-! ### Rule 50: A token's user permissions act on its own user only (Covered) -/

example : (policy (.userToken "t8")).AllowsOperation
    (messageOf "load" "apiTokens") (saraVia "api" "userToken")
    (.load (userTokenEntity "t5" "sara" ssoUser)) := by decide
example : ¬ (policy (.userToken "t8")).AllowsOperation
    (messageOf "load" "apiTokens") (saraVia "api" "userToken")
    (.load (userTokenEntity "t9" "ivan" ssoUser)) := by decide

/-! ### Rule 51: A user token does no more than its user, while a member (Covered) -/

-- Ivan's token is on all zones of `acme`; Ivan has DNS on `z1` only.
example : (policy (.userToken "t9")).AllowsOperation (messageOf "update" "dns")
    (apiActor "ivan" "userToken") (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : ¬ (policy (.userToken "t9")).AllowsOperation (messageOf "update" "dns")
    (apiActor "ivan" "userToken") (.update (zoneEntity "z2") (zoneEntity "z2")) := by decide
-- Rex is no longer a member of `acme`.
example : ¬ (policy (.userToken "t10")).AllowsOperation
    (messageOf "update" "dns") (apiActor "rex" "userToken")
    (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide

/-! ### Rule 52: A Global API Key has its user's access, once the email is verified (Covered) -/

example : (policy (.globalKey "sara")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "globalKey") (.update (zoneEntity "z1" (derived := ssoUser))
      (zoneEntity "z1" (derived := ssoUser))) := by decide
example : ¬ (policy (.globalKey "sven")).AllowsOperation
    (messageOf "update" "dns")
    (actorOf "sven" (verified := false) (channel := "api") (signIn := none)
      (credential := "globalKey"))
    (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
example : (policy (.session "sven")).AllowsOperation (messageOf "update" "dns")
    (actorOf "sven" (verified := false)) (.update (zoneEntity "z1") (zoneEntity "z1")) := by
  decide

/-! ### Rule 53: A filtered token is used only from an allowed address (Derived value) -/

/-!
The application works out `%client_ip_allowed` from the client's address
and the token's filter: `true` when the address is in a range of the
filter's `in` list and in none of its `not_in` list. Being in a range is an
order on addresses (`no_policy_checks_address_range`). Verifying the token
is not held to the filter.
-/

example : (policy (.userToken "t1")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken") (.update (zoneEntity "z1" (derived := saraAllowedAddress))
      (zoneEntity "z1" (derived := saraAllowedAddress))) := by decide
example : ¬ (policy (.userToken "t1")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken")
    (.update (zoneEntity "z1" (derived := saraWith [("%client_ip_allowed", false)]))
      (zoneEntity "z1" (derived := saraWith [("%client_ip_allowed", false)]))) := by decide
-- Left out, the grant that tests it gives nothing.
example : ¬ (policy (.userToken "t1")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken") (.update (zoneEntity "z1" (derived := ssoUser))
      (zoneEntity "z1" (derived := ssoUser))) := by decide
example : (policy (.userToken "t1")).AllowsEntity
    (messageOf "verifyToken" "apiTokens") (saraVia "api" "userToken")
    (userTokenEntity "t1" "sara" (saraWith [("%client_ip_allowed", false)])) := by decide
-- Accepting an invitation with a token is held to the filter: Pete's `tq` has one.
example : (policy (.userToken "tq")).AllowsEntity (messageOf "accept" "orgMembers")
    (apiActor "pete" "userToken") (orgMemberEntity "pete" "orgAcme"
      [("%client_ip_allowed", true), ("%within_validity", true)]) := by decide
example : ¬ (policy (.userToken "tq")).AllowsEntity
    (messageOf "accept" "orgMembers") (apiActor "pete" "userToken")
    (orgMemberEntity "pete" "orgAcme"
      [("%client_ip_allowed", false), ("%within_validity", true)]) := by decide

/-! ### Rule 54: A token or credential is used only between its start and end (Derived value) -/

/-!
The application works out `%within_validity` from the time now and the
dates stored on the token: `true` when the time now is not before
`not_before` and before `expires_on`, or for a temporary credential, before
its creation time and `ttlSeconds`. `no_policy_checks_expiry` shows a
policy cannot do it. Verifying the token is held to its dates.
-/

example : (policy (.userToken "t5")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken") (.update (zoneEntity "z3" (derived := saraValid))
      (zoneEntity "z3" (derived := saraValid))) := by decide
example : ¬ (policy (.userToken "t5")).AllowsOperation (messageOf "update" "dns")
    (saraVia "api" "userToken")
    (.update (zoneEntity "z3" (derived := saraWith [("%within_validity", false)]))
      (zoneEntity "z3" (derived := saraWith [("%within_validity", false)]))) := by decide
example : ¬ (policy (.userToken "t5")).AllowsEntity
    (messageOf "verifyToken" "apiTokens") (saraVia "api" "userToken")
    (userTokenEntity "t5" "sara" (saraWith [("%within_validity", false)])) := by decide
-- Accepting an invitation with a token is held to its dates: Pete's `tq` has them.
example : (policy (.userToken "tq")).AllowsEntity (messageOf "accept" "orgMembers")
    (apiActor "pete" "userToken") (orgMemberEntity "pete" "orgAcme"
      [("%client_ip_allowed", true), ("%within_validity", true)]) := by decide
example : ¬ (policy (.userToken "tq")).AllowsEntity
    (messageOf "accept" "orgMembers") (apiActor "pete" "userToken")
    (orgMemberEntity "pete" "orgAcme"
      [("%client_ip_allowed", true), ("%within_validity", false)]) := by decide
example : (policy (.tempCredential "tc1")).AllowsEntity (s3Message "GetObject") saraS3
    (r2Object "acme_default_b1" "key:shared/manifest.json" saraValid) := by decide
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity (s3Message "GetObject") saraS3
    (r2Object "acme_default_b1" "key:shared/manifest.json"
      (saraWith [("%within_validity", false)])) := by decide

/-! ### Rule 55: API Token Provisioning or Super Administrator creates account tokens (Covered) -/

example : (policy (.session "tara")).AllowsOperation (messageOf "create" "accountTokens")
    (actorOf "tara") (.create (accountTokenEntity "at4" "tara")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation (messageOf "create" "accountTokens")
    (actorOf "adam") (.create (accountTokenEntity "at4" "adam")) := by decide

/-! ### Rule 56: A member gives a token a named resource only if they hold it (Covered) -/

/-!
Making a token bears on each of its permissions, and each is a question of
its own: the operation it grants, on the resource it names, put to the
policy of the member who makes the token. The token is made only when every
answer is yes.
-/

/-- A permission of a token being made, on one zone of an account. -/
def zonePart (zone : Value) (account : Value := "acme") : Query :=
  factsOf (([("@level", "zone"), ("@zone", zone)] : List (Key × Value)) ++ inAccount account) []

/-- The message of asking about a permission of a token being made. -/
def delegating (area : Value := "dns") : Query :=
  messageOf "update" area [("purpose", "delegate")]

example : (policy (.session "dan")).AllowsEntity delegating (actorOf "dan") (zonePart "z1") := by
  decide
example : ¬ (policy (.session "dan")).AllowsEntity delegating (actorOf "dan")
    (zonePart "z2") := by decide
-- Tara gives the DNS that `at2` holds; she holds it herself, and not analytics.
example : (policy (.session "tara")).AllowsEntity delegating (actorOf "tara")
    (zonePart "z2") := by decide
example : ¬ (policy (.session "tara")).AllowsEntity (delegating "analytics") (actorOf "tara")
    (zonePart "z1") := by decide

/-! ### Rule 57: A member gives a token all zones only if they hold it on the account (Covered) -/

/-!
A permission on all zones of an account is asked as several questions, as
one action that bears on several records. One is on the account as a
whole: a part at the level of zones with the account and no zone, which
only a permission held on the account itself allows, and which covers
zones added later. Then one on each zone of the account, found by following
the account's link to its zones: a denying policy refuses the question on
each zone it names. The permission is given only when every answer is yes.
A permission on all accounts, which a user token may hold, is asked in this
form once for each account the user is a member of.
-/

/-- A permission of a token being made, on all zones of an account: the
account and no zone. -/
def allZonesPart (account : Value) : Query :=
  factsOf (([("@level", "zone")] : List (Key × Value)) ++ inAccount account) []

/-- The zones of an account, by following the account's link to them. -/
def zonesOfAccount (account : Value) : List Value :=
  (world.zones.filter fun zone => zone.account == account).map (·.id)

/-- **The questions of giving a token DNS on all zones of an account**: one
on the account as a whole, and one on each of its zones. -/
def allZonesAllowed (principal : Principal) (actor : Query) (account : Value) : Prop :=
  (policy principal).AllowsEntity delegating actor (allZonesPart account) ∧
    ∀ zone ∈ zonesOfAccount account,
      (policy principal).AllowsEntity delegating actor (zonePart zone account)

/-- Whether every question is answered yes can be computed. -/
instance decidableAllZonesAllowed (principal : Principal) (actor : Query) (account : Value) :
    Decidable (allZonesAllowed principal actor account) := by
  unfold allZonesAllowed
  infer_instance

-- Dora holds DNS on the account.
example : allZonesAllowed (.session "dora") (actorOf "dora") "acme" := by decide
-- Mia holds it on the account, and a denial on `z2` refuses the question on that zone.
example : (policy (.session "mia")).AllowsEntity delegating (actorOf "mia")
    (allZonesPart "acme") := by decide
example : ¬ (policy (.session "mia")).AllowsEntity delegating (actorOf "mia")
    (zonePart "z2") := by decide
example : ¬ allZonesAllowed (.session "mia") (actorOf "mia") "acme" := by decide
-- Dan holds it on `z1` alone; Gina on the domain group `prod`.
example : ¬ allZonesAllowed (.session "dan") (actorOf "dan") "acme" := by decide
example : ¬ allZonesAllowed (.session "gina") (actorOf "gina") "acme" := by decide
-- Zed holds it on each zone of `acme` today, one policy each, and not on the account.
example : (∀ zone ∈ zonesOfAccount "acme",
    (policy (.session "zed")).AllowsEntity delegating (actorOf "zed") (zonePart zone)) := by
  decide
example : ¬ allZonesAllowed (.session "zed") (actorOf "zed") "acme" := by decide
-- On all accounts: Dora is a member of `acme` only, and `acme` is asked; Beth of `beta`.
example : allZonesAllowed (.session "beth") (actorOf "beth") "beta" := by decide
example : ¬ allZonesAllowed (.session "dora") (actorOf "dora") "beta" := by decide

/-! ### Rule 58: Super Administrators manage all account tokens, others their own (Covered) -/

example : (policy (.session "tara")).AllowsOperation (messageOf "update" "accountTokens")
    (actorOf "tara")
    (.update (accountTokenEntity "at2" "tara") (accountTokenEntity "at2" "tara")) := by decide
example : ¬ (policy (.session "tara")).AllowsOperation (messageOf "update" "accountTokens")
    (actorOf "tara")
    (.update (accountTokenEntity "at1" "rex") (accountTokenEntity "at1" "rex")) := by decide
example : (policy (.session "sara")).AllowsOperation (messageOf "update" "accountTokens") sara
    (.update (accountTokenEntity "at1" "rex" ssoUser)
      (accountTokenEntity "at1" "rex" ssoUser)) := by decide

/-! ### Rule 59: An account token acts, and verifies itself, in its own account only (Covered) -/

-- `at1` was made by Rex, who has left `acme`.
example : (policy (.accountToken "at1")).AllowsOperation
    (messageOf "update" "dns") (requestOf "api" "accountToken")
    (.update (zoneEntity "z1") (zoneEntity "z1")) := by decide
-- `at3` holds DNS on all zones, and reaches no zone of another account.
example : (policy (.accountToken "at3")).AllowsOperation
    (messageOf "update" "dns") (requestOf "api" "accountToken")
    (.update (zoneEntity "z2") (zoneEntity "z2")) := by decide
example : ¬ (policy (.accountToken "at3")).AllowsOperation
    (messageOf "update" "dns") (requestOf "api" "accountToken")
    (.update (zoneEntity "zb" "beta") (zoneEntity "zb" "beta")) := by decide
-- `at1` verifies itself through its account, and verifies no other token.
example : (policy (.accountToken "at1")).AllowsEntity
    (messageOf "verifyToken" "accountTokens") (requestOf "api" "accountToken")
    (accountTokenEntity "at1" "rex") := by decide
example : ¬ (policy (.accountToken "at1")).AllowsEntity
    (messageOf "verifyToken" "accountTokens") (requestOf "api" "accountToken")
    (accountTokenEntity "at2" "tara") := by decide

/-- An account token of `acme` whose policy names the zones of `beta`. No
token of the world is like it. -/
def strayToken : AccountToken :=
  ⟨"at8", "acme", "sara", [allowOn [.dnsWrite] [.zonesOf "beta"]], false, false⟩

-- Its policy gives four patterns on DNS, and each asks `@account` for `beta`. The token
-- is held to `@account: acme`, and no query matches both. So none of the four is
-- granted, and what is left is verifying itself. The policy can be defined.
example : ((allowOn [.dnsWrite] [.zonesOf "beta"]).grants "at8").length = 4 := by decide
example : (accountTokenPolicy strayToken).grants =
    ([[("cmd", "verifyToken"), ("@token", "at8"), ("@account", "acme")]] : Permission) := by
  decide
example : (accountTokenPolicy strayToken).Definable := by decide

/-! ## Resources in an account -/

/-! ### Rule 60: A token scoped to R2 buckets acts on those buckets only (Covered) -/

example : (policy (.userToken "t4")).AllowsEntity
    (s3Message "PutObject") (saraVia "s3" "userToken")
    (r2Object "acme_default_b1" "key:a.png" ssoUser) := by decide
example : ¬ (policy (.userToken "t4")).AllowsEntity
    (s3Message "PutObject") (saraVia "s3" "userToken")
    (r2Object "acme_default_b2" "key:a.png" ssoUser) := by decide

/-! ### Rule 61: R2 bucket permissions work only through the S3 API (Covered) -/

example : (policy (.userToken "t4")).AllowsEntity
    (s3Message "PutObject") (saraVia "s3" "userToken")
    (r2Object "acme_default_b1" "key:a.png" ssoUser) := by decide
example : ¬ (policy (.userToken "t4")).AllowsEntity
    (messageOf "PutObject" "r2objects") (saraVia "api" "userToken")
    (r2Object "acme_default_b1" "key:a.png" ssoUser) := by decide
-- A message that writes `channel: s3` changes nothing.
example : ¬ (policy (.userToken "t4")).AllowsEntity
    (messageOf "PutObject" "r2objects" [("channel", "s3")]) (saraVia "api" "userToken")
    (r2Object "acme_default_b1" "key:a.png" ssoUser) := by decide
-- With `$channel` not filled, the grant that tests it gives nothing, without
-- `requestGuard` too.
example : ¬ (withoutRequestGuard (.userToken "t4")).AllowsEntity
    (s3Message "PutObject") (actorWithout "sara" "$channel")
    (r2Object "acme_default_b1" "key:a.png" ssoUser) := by decide

/-! ### Rule 62: A temporary credential keeps to its bucket, actions and objects (Covered) -/

example : (policy (.tempCredential "tc1")).AllowsEntity (s3Message "GetObject") saraS3
    (r2Object "acme_default_b1" "key:shared/manifest.json" saraValid) := by decide
-- Not an operation it does not list, though its parent token holds it.
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity (s3Message "PutObject") saraS3
    (r2Object "acme_default_b1" "key:shared/manifest.json" saraValid) := by decide
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity (s3Message "ListObjectsV2") saraS3
    (r2Object "acme_default_b1" "key:shared/manifest.json" saraValid) := by decide
-- Not another bucket, and not an object it does not name.
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity (s3Message "GetObject") saraS3
    (r2Object "acme_default_b2" "key:shared/manifest.json" saraValid) := by decide
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity (s3Message "GetObject") saraS3
    (r2Object "acme_default_b1" "key:shared/other.json"
      (saraWith [("%within_validity", true), ("%within_prefixes", false)])) := by decide
-- `tc2` names the object `*`, written with its prefix: it is that object, not every one.
example : (policy (.tempCredential "tc2")).AllowsEntity (s3Message "GetObject") saraS3
    (r2Object "acme_default_b1" "key:*" saraValid) := by decide
example : ¬ (policy (.tempCredential "tc2")).AllowsEntity (s3Message "GetObject") saraS3
    (r2Object "acme_default_b1" "key:private/x" saraValid) := by decide
-- `tc3` comes from the account token `at9`, which reads `b1`.
example : (policy (.tempCredential "tc3")).AllowsEntity (s3Message "GetObject")
    (requestOf "s3" "tempCredential")
    (r2Object "acme_default_b1" "key:a.png" [("%within_validity", true)]) := by decide
example : ¬ (policy (.tempCredential "tc3")).AllowsEntity (s3Message "GetObject")
    (requestOf "s3" "tempCredential")
    (r2Object "acme_default_b2" "key:a.png" [("%within_validity", true)]) := by decide

/-! ### Rule 63: A prefix-limited credential acts only on keys with its prefixes (Derived value) -/

/-!
The application works out `%within_prefixes` from the object key and the
prefixes stored on the credential: `true` when the key starts with one of
them. A policy cannot ask whether a value starts with given text
(`no_policy_checks_prefix`).
-/

example : (policy (.tempCredential "tc1")).AllowsEntity (s3Message "GetObject") saraS3
    (r2Object "acme_default_b1" "key:uploads/user-123/a.png"
      (saraWith [("%within_validity", true), ("%within_prefixes", true)])) := by decide
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity (s3Message "GetObject") saraS3
    (r2Object "acme_default_b1" "key:private/a.png"
      (saraWith [("%within_validity", true), ("%within_prefixes", false)])) := by decide

/-! ## Sign-in -/

/-! ### Rule 64: Users of an SSO email domain sign in through its provider (Derived value) -/

/-!
The application works out `%sso_domain_user` from the user's email address
and the records of email domains: `true` when the part of the address after
`@` is a domain whose record names an enabled SSO connector. A policy
cannot ask whether an address ends with a domain
(`no_policy_checks_email_domain`). With the value given, the dashboard is
allowed to such a user only by a grant of `$sign_in: sso`, a system value.
The exclusion tests `$channel: dashboard` and the derived value, and a pair
whose value was left out counts as met. So a check made on the dashboard
without the derived value is held to what a user of an SSO domain is held
to: it is refused unless the session signed in by SSO. On another channel
the exclusion does not apply, with the value or without it. A check made
without `$channel` is held to what the dashboard is held to, and
`requestGuard` refuses it besides. A check made without `$sign_in` is
refused where the exclusion applies: the grant that tests it gives
nothing.
-/

example : (policy (.session "sara")).AllowsOperation (messageOf "load" "dns") sara
    (.load (zoneEntity "z1" (derived := ssoUser))) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation
    (messageOf "load" "dns") (actorOf "sara" (signIn := some "password"))
    (.load (zoneEntity "z1" (derived := ssoUser))) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation
    (messageOf "load" "dns") (actorOf "sara" (signIn := some "passkey"))
    (.load (zoneEntity "z1" (derived := ssoUser))) := by decide
-- A message that writes `sign_in: sso` changes nothing: Sara signed in with a password.
example : ¬ (policy (.session "sara")).AllowsOperation
    (messageOf "load" "dns" [("sign_in", "sso"), ("channel", "dashboard")])
    (actorOf "sara" (signIn := some "password"))
    (.load (zoneEntity "z1" (derived := ssoUser))) := by decide
-- Dora's address is in another domain.
example : (policy (.session "dora")).AllowsOperation
    (messageOf "load" "dns") (actorOf "dora" (signIn := some "password"))
    (.load (zoneEntity "z1")) := by decide

-- With `$sign_in` not filled, the grant of `$sign_in: sso` gives nothing: Sara, of an SSO
-- domain, is refused on the dashboard, without `requestGuard` too. Dora, of no SSO
-- domain, is not asked for it.
example : ¬ (withoutRequestGuard (.session "sara")).AllowsOperation (messageOf "load" "dns")
    (actorWithout "sara" "$sign_in") (.load (zoneEntity "z1" (derived := ssoUser))) := by
  decide
example : (policy (.session "dora")).AllowsOperation (messageOf "load" "dns")
    (actorWithout "dora" "$sign_in") (.load (zoneEntity "z1")) := by decide

/-- A DNS record of `z1` passed with no `%sso_domain_user`. -/
def zoneWithoutSso : Query :=
  queryOf (([("@id", "z1"), ("@level", "zone"), ("@zone", "z1")] : List (Key × Value)) ++
    inAccount "acme" ++ passed)

-- Left out, the value counts as met in the exclusion: Dora is refused on the dashboard
-- signed in with a password, and allowed signed in by SSO.
example : ¬ (policy (.session "dora")).AllowsOperation
    (messageOf "load" "dns") (actorOf "dora" (signIn := some "password"))
    (.load zoneWithoutSso) := by decide
example : (policy (.session "dora")).AllowsOperation (messageOf "load" "dns")
    (actorOf "dora") (.load zoneWithoutSso) := by decide
-- On the API the exclusion does not apply, with the value or without it.
example : (policy (.session "dora")).AllowsOperation (messageOf "load" "dns")
    (actorOf "dora" (channel := "api") (signIn := some "password"))
    (.load zoneWithoutSso) := by decide

/-- The facts about Sara's request with `$channel` not filled, signed in as `how`. -/
def saraWithoutChannel (how : Value) : Query :=
  queryOf [("$credential", "session"), ("$sign_in", how), ("@actor.id", "sara"),
    ("@actor.email_verified", true), ("@actor.two_factor", true)]

-- With `$channel` not filled, the check is held to what the dashboard is held to. Without
-- `requestGuard`, Sara is refused signed in with a password, and allowed signed in by SSO.
-- With the guard she is refused either way.
example : ¬ (withoutRequestGuard (.session "sara")).AllowsOperation (messageOf "load" "dns")
    (saraWithoutChannel "password") (.load (zoneEntity "z1" (derived := ssoUser))) := by
  decide
example : (withoutRequestGuard (.session "sara")).AllowsOperation (messageOf "load" "dns")
    (saraWithoutChannel "sso") (.load (zoneEntity "z1" (derived := ssoUser))) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (messageOf "load" "dns")
    (saraWithoutChannel "sso") (.load (zoneEntity "z1" (derived := ssoUser))) := by decide

/-! ### Rule 65: An SSO domain is enabled on one account at a time (Covered) -/

/-!
The email domain is a record of its own, passed with a connector as
`domain`. Its field `connector_enabled` says whether a connector is enabled
for it already, on any account. One exclusion refuses enabling another.
-/

-- `acme` has `acme.example` enabled; the domain's record says so.
example : (policy (.session "boris")).AllowsEntity (messageOf "enableConnector" "ssoConnectors")
    (actorOf "boris") (connectorEntity "beta" "beta.example" true) := by decide
example : ¬ (policy (.session "boris")).AllowsEntity
    (messageOf "enableConnector" "ssoConnectors") (actorOf "boris")
    (connectorEntity "beta" "acme.example" true (enabled := true)) := by decide

/-! ### Rule 66: An SSO connector is enabled only once its domain is verified (Covered) -/

example : (policy (.session "boris")).AllowsEntity (messageOf "enableConnector" "ssoConnectors")
    (actorOf "boris") (connectorEntity "beta" "beta.example" true) := by decide
example : ¬ (policy (.session "boris")).AllowsEntity
    (messageOf "enableConnector" "ssoConnectors")
    (actorOf "boris") (connectorEntity "beta" "beta.example" false) := by decide
-- A connector is created not enabled, whatever its domain: one written as enabled is
-- refused by the policy itself.
example : (policy (.session "boris")).AllowsOperation (messageOf "create" "ssoConnectors")
    (actorOf "boris") (.create (connectorEntity "beta" "x.example" false true)) := by decide
example : ¬ (policy (.session "boris")).AllowsOperation (messageOf "create" "ssoConnectors")
    (actorOf "boris") (.create (connectorEntity "beta" "x.example" false true (on := true))) :=
  by decide
-- What this shows: if a plain `update` in `ssoConnectors` wrote `@enabled`, Boris would
-- enable a connector of an unverified domain that another account has enabled. The check
-- allows it (`Policy.AllowsOperation.update_mix`). The application keeps it out: a
-- connector's `enabled` is written only by `enableConnector`.
example : (policy (.session "boris")).AllowsOperation (messageOf "update" "ssoConnectors")
    (actorOf "boris") (.update (connectorEntity "beta" "x.example" false true)
      (connectorEntity "beta" "x.example" false true (on := true))) := by decide

/-- A connector of `beta` passed without the record `domain`: the facts say
that the other records were passed, and not that one. -/
def connectorWithoutDomain : Query :=
  factsOf (([("@id", "x.example"), ("@level", "account"), ("@sso_domain", "x.example"),
    ("@enabled", .boolean false)] : List (Key × Value)) ++ inAccount "beta") []
    (passed.filter fun mark => mark.1 != "@domain.")

-- With the record `domain` left out, both connector exclusions apply: a field of a record
-- that was not passed counts as met in an exclusion. So Boris enables no connector, and
-- leaving the record out gains nothing.
example : ¬ (policy (.session "boris")).AllowsEntity
    (messageOf "enableConnector" "ssoConnectors") (actorOf "boris") connectorWithoutDomain :=
  by decide

end SenecaAccess.Coverage.Cloudflare
