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
scope names; it follows a domain group to its zones and a user group to its
policies, each within the membership's account. An Organization membership
follows the Organization to its accounts and down to its child
Organizations. A record may also take away: a denying policy, an
Organization the user created, an Enterprise account of theirs already in
an Organization. A user token gives its own patterns, put with its owner's
by `Policy.both`. Fixed exclusions that hold for every principal are put
around the whole, and the sign-in an SSO domain requires last. The builder
reads only the records the actor holds and those they link to; what other
records say comes in the query.

**What the application passes.** The context always has the operation and
the area of the entity. The application always passes each computed fact,
`yes` or `no`, in the context, and always writes the stored facts of the
account an entity is in. It follows three more links and writes what it
finds: from the user's email domain to whether the domain has an enabled
SSO connector (`ssoDomainUser`), from a new Organization's company to the
Enterprise Organization the company has (`companyOrganisation`), and from a
connector's domain to the connector enabled for it (`domainConnector`). An
R2 object key is written with the mark `key:` before it, in the entity and
in the records, so that no stored key is read as the star.

**Reading the file.** One section for each rule of the page, in its
order, with an allowed case and a refused near miss, each proved by
`decide`. Where an action bears on two records, each is asked on its own.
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

/-- A zone, with the key under which the application lists it when it
passes the zones of an account one fact each. -/
structure Zone where
  /-- The account the zone is in. -/
  account : Value
  /-- The zone's id. -/
  id : Value
  /-- The key that names the zone in a list, such as `inZone_z1`. -/
  listKey : Key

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

/-- An R2 temporary credential, derived from a user or an account token. -/
structure TempCredential where
  /-- The credential's id. -/
  id : Value
  /-- The token it is derived from. -/
  parent : Value
  /-- The one bucket it is bound to. -/
  bucket : Value
  /-- The S3 operations it permits. -/
  actions : List Value
  /-- The exact object keys it is limited to, if any, each with the mark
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
delete and list. -/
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
      onCommands editCommands (("area", "accountTokens") :: ("createdBy", user) :: location)
  | .sslTlsCaching => onCommands editCommands location
  | .domainDns => onCommands editCommands (("area", "dns") :: location)
  | .domainAdministrator =>
    location :: ((["firewall", "access", "workers"] : List Value).flatMap fun area =>
      onCommands readCommands [("area", area), ("level", "account"), ("account", account)])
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
    [[("area", "members"), ("emailVerified", "no")],
      [("area", "domainGroups"), ("emailVerified", "no")], [("cmd", "moveAccount")]]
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
group works only through the S3 API. -/
def PermissionGroup.channel : PermissionGroup → Pattern
  | .r2BucketItemWrite => [("channel", "s3")]
  | .r2BucketItemRead => [("channel", "s3")]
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
  | .user => [("ownerUser", owner)]
  | .allAccounts => [("account", "*")]
  | .account id => [("account", id)]
  | .allZones => [("zone", "*")]
  | .zonesOf id => [("account", id)]
  | .zone parent id => [("account", parent), ("zone", id)]
  | .bucket id => [("bucket", id)]

/-! ## Building the policy of an actor -/

/-- The zones of a domain group of an account, by following the group's
record. -/
def zonesOfGroup (domainGroups : List DomainGroup) (account group : Value) : List Value :=
  (domainGroups.filter fun candidate => candidate.account == account && candidate.id == group)
    |>.flatMap (·.zones)

/-- The places a scope names, each with the account: the account, a zone,
each zone of a domain group, or a resource. -/
def locationsOf (domainGroups : List DomainGroup) (account : Value) : Scope → List Pattern
  | .account => [[("account", account)]]
  | .domain zone => [[("account", account), ("zone", zone)]]
  | .domainGroup group =>
    (zonesOfGroup domainGroups account group).map fun zone =>
      [("account", account), ("zone", zone)]
  | .resource id => [[("account", account), ("resource", id)]]

/-- The zones a scope names. -/
def zonesOfScope (domainGroups : List DomainGroup) (account : Value) : Scope → List Value
  | .domain zone => [zone]
  | .domainGroup group => zonesOfGroup domainGroups account group
  | _ => []

/-- The list key of each named zone of an account, by following the zone's
record. -/
def listKeysOf (zones : List Zone) (account : Value) (ids : List Value) : List Key :=
  ids.flatMap fun id =>
    (zones.filter fun zone => zone.account == account && zone.id == id).map (·.listKey)

/-- What an allowing member policy allows: each role at each place, with
the role's own exclusions and the reserved actions. -/
def allowedPart (world : World) (user account : Value) (policy : MemberPolicy) : Policy :=
  Policy.merge (policy.roles.flatMap fun role =>
    (locationsOf world.domainGroups account policy.scope).map fun location =>
      (Policy.grant (roleGrants user account location role)).excluding
        (roleExclusions role ++ reservedActions))

/-- What a denying member policy refuses for one of its roles: the role's
grants at the policy's places, and at the list key of each zone it names,
so that a question about a list of zones meets it too. -/
def deniedGrants (world : World) (user account : Value) (scope : Scope) (role : Role) :
    Permission :=
  ((locationsOf world.domainGroups account scope) ++
    (listKeysOf world.zones account (zonesOfScope world.domainGroups account scope)).map
      fun key => [("account", account), (key, "yes")]).flatMap fun location =>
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

/-- Two-factor enforcement: with it on for the account, a member without
two-factor authentication is refused. -/
def twoFactorExclusion : Permission := [[("enforces2fa", "yes"), ("twoFactor", "no")]]

/-- The member's API access setting, as an exclusion of API calls about the
account. -/
def apiExclusion (account : Value) : ApiAccess → Permission
  | .accountDefault => [[("channel", "api"), ("account", account), ("apiAccess", "off")]]
  | .allow => []
  | .block => [[("channel", "api"), ("account", account)]]

/-- A pattern for a user with two-factor authentication, and one for a
user whose email domain has an enabled SSO connector. -/
def withTwoFactorOrSso (pairs : Pattern) : Permission :=
  [pairs ++ ([("twoFactor", "yes")] : Pattern), pairs ++ ([("ssoDomainUser", "yes")] : Pattern)]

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
authentication or SSO. -/
def organisationCreation (world : World) (membership : Membership) : Permission :=
  if isSuperMembership world membership &&
      (accountOf world membership).any (·.plan.isEnterprise) then
    withTwoFactorOrSso [("cmd", "create"), ("area", "organisations"),
      ("orgKind", "enterprise")]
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
      [[("cmd", "accept"), ("area", "members"), ("account", account), ("member", user)]]
    if holdsSuper policies then accept
    else accept.excluding twoFactorExclusion
  | .accepted =>
    let allowed := Policy.merge
      ((policies.filter MemberPolicy.allows).map (allowedPart world user account))
    let kept := (policies.filter fun policy => !policy.allows).foldl
      (fun base policy => applyDenial world user account policy base) allowed
    let leaving : Policy := .grant [[("cmd", "remove"), ("area", "members"),
      ("object", "member"), ("account", account), ("member", user)]]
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
  [ [("area", "organisations"), ("organisation", organisation.id),
      ("orgKind", organisation.kind.name)],
    [("area", "orgMembers"), ("organisation", organisation.id)] ]

/-- What an Organization Super Administrator may do by the Organization's
kind. An Enterprise Organization creates accounts up to its limit and takes
in existing ones. A Distributor creates MSSP Organizations under it, and
moves accounts between the MSSP Organizations below it. An MSSP creates
accounts and nested MSSP Organizations. -/
def organisationActions (organisation : Organisation) : Permission :=
  match organisation.kind with
  | .enterprise =>
    [ [("cmd", "create"), ("area", "accounts"), ("organisation", organisation.id),
        ("belowFreeAccountLimit", "yes")],
      [("cmd", "addAccount"), ("orgKind", "enterprise"), ("organisation", organisation.id)] ]
  | .distributor =>
    [ [("cmd", "create"), ("area", "organisations"), ("orgKind", "mssp"),
        ("parentOrganisation", organisation.id)],
      [("cmd", "moveAccount"), ("organisationKind", "mssp"), ("distributor", organisation.id),
        ("targetDistributor", organisation.id)],
      [("cmd", "receiveAccount"), ("orgKind", "mssp"), ("distributor", organisation.id)] ]
  | .mssp =>
    [ [("cmd", "create"), ("area", "accounts"), ("organisation", organisation.id)],
      [("cmd", "create"), ("area", "organisations"), ("orgKind", "mssp"),
        ("parentOrganisation", organisation.id), ("withinNestingLimit", "yes")] ]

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
      ("organisation", membership.organisation), ("member", membership.user)])
  | .accepted =>
    let tree := organisationTree world.organisations 7 membership.organisation
    (Policy.merge ((tree.flatMap (·.accounts)).map fun account =>
        (((Policy.grant [[("account", account)]]).excluding
          (roleExclusions .superAdministrator ++ reservedActions)).excluding
          twoFactorExclusion).excluding (apiExclusion account .accountDefault))).union
      (((Policy.grant (tree.flatMap organisationGrants)).excluding
          (reservedActions ++ accountActions)).union
        (.grant (tree.flatMap organisationActions)))

/-- What every user may do to their own user: their tokens, memberships and
details, and deleting the user. -/
def selfPolicy (user : Value) : Policy :=
  .grant [[("level", "user"), ("ownerUser", user)]]

/-- What a user's records take away: an Enterprise Organization once they
have created one, or once an Enterprise account they run is in one. -/
def userLimits (world : World) (user : Value) : Permission :=
  let creating : Pattern := [("cmd", "create"), ("area", "organisations"),
    ("orgKind", "enterprise")]
  ((world.organisations.filter fun organisation =>
      organisation.creator == user && organisation.kind.isEnterprise).map
    fun _ => creating) ++
  ((world.memberships.filter fun membership =>
      membership.user == user && isSuperMembership world membership &&
        (accountOf world membership).any fun account =>
          account.plan.isEnterprise && account.organisation.isSome).map fun _ => creating)

/-- The policy of a user: their own user, each of their memberships, and
each of their Organization memberships, apart from what their records take
away. -/
def userPolicy (world : World) (user : Value) : Policy :=
  (Policy.merge ([selfPolicy user] ++
    (world.memberships.filter fun membership => membership.user == user).map
      (membershipPolicy world) ++
    (world.orgMemberships.filter fun membership => membership.user == user).map
      (organisationPolicy world))).excluding (userLimits world user)

/-- The pairs a token's restrictions add to each of its patterns: the
computed facts that the client's address passes the filter and that the
token is within its dates. -/
def restrictions (ipFilter dated : Bool) : Pattern :=
  (if ipFilter then ([("clientIpAllowed", "yes")] : Pattern) else []) ++
    (if dated then ([("withinValidity", "yes")] : Pattern) else [])

/-- What a permission group grants on a resource: nothing unless the levels
agree. -/
def groupGrants (owner : Value) (group : PermissionGroup) (resource : TokenResource) :
    Permission :=
  if group.level.same resource.level then
    (group.areas.flatMap fun area => onCommands group.commands
      ([("area", area), ("level", group.level.name)] ++ group.channel ++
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
`extra` is added to every pattern.
-/
def tokenPermissions (owner : Value) (policies : List TokenPolicy) (extra : Pattern) :
    Policy :=
  (Policy.merge ((policies.filter TokenPolicy.allows).map fun policy =>
      (Policy.grant ((policy.grants owner).map (· ++ extra))).excluding
        (policy.excludes.map (TokenResource.pairs owner)))).excluding
    ((policies.filter fun policy => !policy.allows).flatMap (TokenPolicy.grants owner))

/-- The policy of a user token: what both the token and its owner allow.
Verifying the token is held to its dates but not to its IP filter, and
accepting the owner's own Organization invitation needs no permission. -/
def userTokenPolicy (world : World) (token : UserToken) : Policy :=
  Policy.both
    (((tokenPermissions token.owner token.policies
        (restrictions token.ipFilter token.dated)).union
      (.grant [([("cmd", "verifyToken"), ("token", token.id)] : Pattern) ++
        restrictions false token.dated])).union
      (.grant [([("cmd", "accept"), ("area", "orgMembers"), ("member", token.owner)] : Pattern) ++
        restrictions token.ipFilter token.dated]))
    (userPolicy world token.owner)

/-- The policy of an account token: its own permissions, in its own account
only, and verifying itself there, held to its filter and its dates. -/
def accountTokenPolicy (token : AccountToken) : Policy :=
  (tokenPermissions token.id token.policies
    (("account", token.account) :: restrictions token.ipFilter token.dated)).union
  (.grant [([("cmd", "verifyToken"), ("token", token.id), ("account", token.account)] : Pattern) ++
    restrictions token.ipFilter token.dated])

/-- The patterns of a temporary credential: its operations on its bucket,
limited to its objects or its prefixes, within its time. -/
def tempPatterns (credential : TempCredential) : Permission :=
  credential.actions.flatMap fun action =>
    let base : Pattern :=
      [("cmd", action), ("bucket", credential.bucket), ("withinValidity", "yes")]
    if credential.objects.isEmpty && !credential.prefixes then [base]
    else credential.objects.map (fun key => base ++ ([("objectKey", key)] : Pattern)) ++
      (if credential.prefixes then [base ++ ([("withinPrefixes", "yes")] : Pattern)] else [])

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
    Policy.both (userPolicy world user) (.grant [[("emailVerified", "yes")]])
  | .tempCredential id =>
    Policy.merge ((world.tempCredentials.filter fun credential => credential.id == id).map
      fun credential =>
        Policy.both (.grant (tempPatterns credential)) (parentPolicy world credential.parent))
  | .accountTeam =>
    Policy.merge (world.teamAccess.map fun account =>
      (Policy.grant [[("account", account), ("editingWindowOpen", "yes")]]).excluding
        (roleExclusions .administrator ++ reservedActions))

/-- What is synced by SCIM, a user group or its members, is not changed
from the dashboard or the API. -/
def scimLock : Permission :=
  (["create", "update", "remove"] : List Value).flatMap fun command =>
    (["dashboard", "api"] : List Value).map fun channel =>
    [("cmd", command), ("source", "scim"), ("channel", channel)]

/-- A role is put only in a policy of its own kind of scope: the pairs of
role kind and scope type that do not fit. -/
def roleScopeMisfits : Permission :=
  ([ ("account", "domain"), ("account", "domainGroup"), ("account", "resource"),
    ("domain", "account"), ("domain", "resource"),
    ("resource", "account"), ("resource", "domain"), ("resource", "domainGroup") ] :
    List (Value × Value)).map
    fun pair => [("object", "policyRole"), ("roleScope", pair.1), ("scopeType", pair.2)]

/-- API tokens and OAuth tokens do not create accounts in an Organization. -/
def tokenAccountCreation : Permission :=
  (["userToken", "accountToken", "oauth"] : List Value).map fun credential =>
    [("cmd", "create"), ("area", "accounts"), ("organisation", "*"),
      ("credential", credential)]

/-- A company has one Enterprise Organization: no other is created for a
company whose record names one (`companyOrganisation`). -/
def companyLimit : Permission :=
  [[("cmd", "create"), ("area", "organisations"), ("orgKind", "enterprise"),
    ("companyOrganisation", "*")]]

/-- A connector is not enabled while its domain's record names an enabled
connector (`domainConnector`), nor while the domain is not verified. -/
def connectorExclusions : Permission :=
  [ [("cmd", "enableConnector"), ("verification", "pending")],
    [("cmd", "enableConnector"), ("domainConnector", "*")] ]

/-- The exclusions that hold for every principal. No one deletes an account
as such: it goes when its last member deletes their user. -/
def globalExclusions : Permission :=
  scimLock ++ roleScopeMisfits ++
    ([[("cmd", "addToOrganisation"), ("organisation", "*")],
      [("cmd", "remove"), ("area", "accounts")]] : Permission) ++
    tokenAccountCreation ++ companyLimit ++ connectorExclusions

/-- The sign-in an SSO domain requires: on the dashboard, a user whose email
domain has an enabled connector (`ssoDomainUser: yes`) is allowed only
signed in by SSO. -/
def ssoGate (policy : Policy) : Policy :=
  (policy.excluding [[("channel", "dashboard"), ("ssoDomainUser", "yes")]]).union
    (Policy.both policy (.grant [[("signIn", "sso")]]))

/-- **The policy of an actor**, built from the records of the world that
the actor holds, and those they link to. -/
def policyOf (world : World) (principal : Principal) : Policy :=
  ssoGate ((principalPolicy world principal).excluding globalExclusions)

/-! ## Properties for every world -/

/-- The sign-in gate allows only what the policy inside it allows. -/
theorem ssoGate_base {policy : Policy} {query : Query}
    (h : (ssoGate policy).Allows query) : policy.Allows query := by
  rcases Policy.allows_union.mp h with hleft | hright
  · exact (Policy.allows_excluding.mp hleft).1
  · exact (Policy.allows_both_iff.mp hright).1

/-- The sign-in gate asks the same of any policy inside it: what one gated
policy allows, another allows if the policy inside it allows the query. -/
theorem ssoGate_of {first second : Policy} {query : Query}
    (h : (ssoGate first).Allows query) (hsecond : second.Allows query) :
    (ssoGate second).Allows query := by
  rcases Policy.allows_union.mp h with hleft | hright
  · exact Policy.allows_union.mpr
      (Or.inl (Policy.allows_excluding.mpr ⟨hsecond, (Policy.allows_excluding.mp hleft).2⟩))
  · exact Policy.allows_union.mpr
      (Or.inr (Policy.allows_both_iff.mpr ⟨hsecond, (Policy.allows_both_iff.mp hright).2⟩))

/-- **A user token does no more than its owner.** Whatever a user token is
allowed, the user who owns that token is allowed signed in. -/
theorem userToken_within_owner {world : World} {id : Value} {query : Query}
    (h : (policyOf world (.userToken id)).Allows query) :
    ∃ token ∈ world.userTokens, token.id = id ∧
      (policyOf world (.session token.owner)).Allows query := by
  obtain ⟨hcore, hclear⟩ := Policy.allows_excluding.mp (ssoGate_base h)
  obtain ⟨policy, hmem, hallows⟩ := Policy.allows_merge.mp hcore
  obtain ⟨token, htoken, rfl⟩ := List.mem_map.mp hmem
  have hfound := List.mem_filter.mp htoken
  exact ⟨token, hfound.1, beq_iff_eq.mp hfound.2, ssoGate_of h
    (Policy.allows_excluding.mpr ⟨(Policy.allows_both_iff.mp hallows).2, hclear⟩)⟩

/-- **A Global API Key does no more than its user.** -/
theorem globalKey_within_user {world : World} {user : Value} {query : Query}
    (h : (policyOf world (.globalKey user)).Allows query) :
    (policyOf world (.session user)).Allows query := by
  obtain ⟨hcore, hclear⟩ := Policy.allows_excluding.mp (ssoGate_base h)
  exact ssoGate_of h
    (Policy.allows_excluding.mpr ⟨(Policy.allows_both_iff.mp hcore).1, hclear⟩)

/-- **A temporary credential does no more than its parent token.** Whatever
it is allowed, the user token or the account token it names as its parent
is allowed. -/
theorem tempCredential_within_parent {world : World} {id : Value} {query : Query}
    (h : (policyOf world (.tempCredential id)).Allows query) :
    ∃ credential ∈ world.tempCredentials, credential.id = id ∧
      ((policyOf world (.userToken credential.parent)).Allows query ∨
        (policyOf world (.accountToken credential.parent)).Allows query) := by
  obtain ⟨hcore, hclear⟩ := Policy.allows_excluding.mp (ssoGate_base h)
  obtain ⟨policy, hmem, hallows⟩ := Policy.allows_merge.mp hcore
  obtain ⟨credential, hcredential, rfl⟩ := List.mem_map.mp hmem
  have hfound := List.mem_filter.mp hcredential
  refine ⟨credential, hfound.1, beq_iff_eq.mp hfound.2, ?_⟩
  rcases Policy.allows_union.mp (Policy.allows_both_iff.mp hallows).2 with huser | haccount
  · exact Or.inl (ssoGate_of h (Policy.allows_excluding.mpr ⟨huser, hclear⟩))
  · exact Or.inr (ssoGate_of h (Policy.allows_excluding.mpr ⟨haccount, hclear⟩))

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
  zones := [⟨"acme", "z1", "inZone_z1"⟩, ⟨"acme", "z2", "inZone_z2"⟩,
    ⟨"acme", "z3", "inZone_z3"⟩, ⟨"beta", "zb", "inZone_zb"⟩]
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

/-! ## Contexts, actors and entities -/

/-- The context of a command on an area: by default from the dashboard,
signed in by SSO, in a session. Pairs given in `extra` come first, and so
win. -/
def context (command area : Value) (extra : List (Key × Value) := []) : Query :=
  queryOf (extra ++ ([("cmd", command), ("area", area), ("channel", "dashboard"),
    ("signIn", "sso"), ("credential", "session")] : Pattern))

/-- The context of a command sent through the API with a credential. -/
def apiContext (command area credential : Value) (extra : List (Key × Value) := []) :
    Query :=
  context command area (extra ++ ([("channel", "api"), ("credential", credential)] : Pattern))

/-- The context of an S3 operation on an R2 object, with a temporary
credential unless `extra` names another. -/
def s3Context (action : Value) (extra : List (Key × Value) := []) : Query :=
  context action "r2objects"
    (extra ++ ([("channel", "s3"), ("credential", "tempCredential")] : Pattern))

/-- What is known about a user: verified email, two-factor, the domain of
their email address, which the application works out, and whether that
domain's record names an enabled SSO connector, found by following it. -/
def actor (user : Value) (verified : Value := "yes") (twoFactor : Value := "yes")
    (emailDomain : Value := "mail.example") (ssoDomainUser : Value := "no") : Query :=
  queryOf [("user", user), ("emailVerified", verified), ("twoFactor", twoFactor),
    ("emailDomain", emailDomain), ("ssoDomainUser", ssoDomainUser)]

/-- Sara, whose email address is in the SSO domain `acme.example`. -/
def sara : Query := actor "sara" (emailDomain := "acme.example") (ssoDomainUser := "yes")

/-- The settings of an account that its resources carry, as stored on the
account they point to. -/
def accountFacts : Value → List (Key × Value)
  | "beta" => [("account", "beta"), ("enforces2fa", "yes"), ("apiAccess", "off")]
  | other => [("account", other), ("enforces2fa", "no"), ("apiAccess", "on")]

/-- A DNS record of a zone. -/
def dnsRecord (zone account : Value) : Query :=
  queryOf ([("id", zone), ("area", "dns"), ("level", "zone"), ("zone", zone)] ++
    accountFacts account)

/-- A zone-level resource of an area, in `acme`. -/
def zoneResource (area zone : Value) : Query :=
  queryOf ([("id", zone), ("area", area), ("level", "zone"), ("zone", zone)] ++
    accountFacts "acme")

/-- An account-level resource of an area. -/
def accountResource (area account : Value) : Query :=
  queryOf ([("id", area), ("area", area), ("level", "account")] ++ accountFacts account)

/-- An Access application, a resource of its own. -/
def accessApp (id : Value) : Query :=
  queryOf ([("id", id), ("area", "access"), ("level", "account"), ("resource", id)] ++
    accountFacts "acme")

/-- A membership of an account as an entity: an invitation or a member. -/
def memberEntity (user : Value) (account : Value := "acme") : Query :=
  queryOf ([("id", user), ("area", "members"), ("object", "member"), ("level", "account"),
    ("member", user)] ++ accountFacts account)

/-- A user as an entity: their own profile. -/
def userEntity (user : Value) : Query :=
  queryOf [("id", user), ("area", "users"), ("level", "user"), ("ownerUser", user)]

/-- An R2 object; the key is given with its mark `key:`. -/
def r2Object (bucket key : Value) : Query :=
  queryOf ([("id", key), ("area", "r2objects"), ("level", "bucket"), ("bucket", bucket),
    ("objectKey", key)] ++ accountFacts "acme")

/-- An account token of `acme`. -/
def accountTokenEntity (id createdBy : Value) : Query :=
  queryOf ([("id", id), ("token", id), ("area", "accountTokens"), ("level", "account"),
    ("createdBy", createdBy)] ++ accountFacts "acme")

/-- A user token, an entity at the level of its owner. -/
def userTokenEntity (id owner : Value) : Query :=
  queryOf [("id", id), ("token", id), ("area", "apiTokens"), ("level", "user"),
    ("ownerUser", owner)]

/-- The facts of the Organization an account is in, followed from the
account: its id, its kind, and the Distributor above it, if any. -/
def inOrganisation (id kind : Value) (distributor : Option Value := none) :
    List (Key × Value) :=
  [("organisation", id), ("organisationKind", kind)] ++
    match distributor with
    | some above => [("distributor", above)]
    | none => []

/-- An account as an entity, with the facts of its Organization. -/
def accountEntity (account : Value) (organisation : List (Key × Value) := []) : Query :=
  queryOf ([("id", account), ("area", "accounts"), ("level", "account")] ++
    accountFacts account ++ organisation)

/-- An Organization as an entity, with the Distributor above it, if any. -/
def orgEntity (id kind : Value) (distributor : Option Value := none) : Query :=
  queryOf (([("id", id), ("area", "organisations"), ("organisation", id), ("orgKind", kind)] :
    Pattern) ++
    match distributor with
    | some above => [("distributor", above)]
    | none => [])

/-- A new Organization of a kind, under a parent if it has one. The
Enterprise Organization its company already has, if any, is followed from
the company's record and written as `companyOrganisation`. -/
def newOrganisation (kind : Value) (parent : Option Value := none)
    (companyOrganisation : Option Value := none) : Query :=
  queryOf (([("id", "orgNew"), ("area", "organisations"), ("organisation", "orgNew"),
    ("orgKind", kind)] : Pattern) ++
    (match parent with
      | some id => [("parentOrganisation", id)]
      | none => []) ++
    match companyOrganisation with
    | some id => [("companyOrganisation", id)]
    | none => [])

/-- A membership of an Organization, or an invitation to one. -/
def orgMemberEntity (user organisation : Value) : Query :=
  queryOf [("id", user), ("area", "orgMembers"), ("organisation", organisation),
    ("member", user)]

/-- An SSO connector of an account, with its email domain, and from the
domain's record whether it is verified and the connector enabled for it, if
any. -/
def connectorEntity (account domain verification : Value)
    (domainConnector : Option Value := none) : Query :=
  queryOf ([("id", domain), ("area", "ssoConnectors"), ("level", "account"),
    ("ssoDomain", domain), ("verification", verification)] ++ accountFacts account ++
    match domainConnector with
    | some id => [("domainConnector", id)]
    | none => [])

/-! ## Members and sign-in to the account -/

/-! ### Rule 1: A verified Super Administrator manages members and domain groups (Covered) -/

-- Sara invites a member, removes another Super Administrator, and creates a domain group.
example : (policy (.session "sara")).AllowsOperation (context "create" "members") sara
    (.create (memberEntity "newbie")) := by decide
example : (policy (.session "sara")).AllowsOperation (context "remove" "members") sara
    (.remove (memberEntity "sven")) := by decide
example : (policy (.session "sara")).AllowsOperation (context "create" "domainGroups") sara
    (.create (accountResource "domainGroups" "acme")) := by decide
-- Sven is a Super Administrator whose email is not verified.
example : ¬ (policy (.session "sven")).AllowsOperation (context "create" "members")
    (actor "sven" (verified := "no")) (.create (memberEntity "newbie")) := by decide
example : ¬ (policy (.session "sven")).AllowsOperation (context "create" "domainGroups")
    (actor "sven" (verified := "no")) (.create (accountResource "domainGroups" "acme")) := by
  decide

/-! ### Rule 2: Only a Super Administrator changes the account's security settings (Covered) -/

-- Two-factor enforcement, the account team's access, and enabling an SSO connector.
example : (policy (.session "sara")).AllowsOperation (context "update" "twoFactorEnforcement")
    sara (.update (accountResource "twoFactorEnforcement" "acme")
      (accountResource "twoFactorEnforcement" "acme")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation
    (context "update" "twoFactorEnforcement") (actor "adam")
    (.update (accountResource "twoFactorEnforcement" "acme")
      (accountResource "twoFactorEnforcement" "acme")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation (context "update" "teamAccess")
    (actor "adam")
    (.update (accountResource "teamAccess" "acme") (accountResource "teamAccess" "acme")) := by
  decide
example : ¬ (policy (.session "adam")).AllowsOperation (context "create" "domainGroups")
    (actor "adam") (.create (accountResource "domainGroups" "acme")) := by decide
example : ¬ (policy (.session "sam")).AllowsOperation (context "update" "teamAccess")
    (actor "sam")
    (.update (accountResource "teamAccess" "acme") (accountResource "teamAccess" "acme")) := by
  decide
example : (policy (.session "sara")).AllowsEntity (context "enableConnector" "ssoConnectors")
    sara (connectorEntity "acme" "new.example" "verified") := by decide
example : ¬ (policy (.session "adam")).AllowsEntity
    (context "enableConnector" "ssoConnectors") (actor "adam")
    (connectorEntity "acme" "new.example" "verified") := by decide

/-! ### Rule 3: An invitation is accepted by its invitee alone, and gives no more (Covered) -/

example : (policy (.session "pat")).AllowsEntity (context "accept" "members") (actor "pat")
    (memberEntity "pat") := by decide
-- Not by a Super Administrator, nor by an Administrator, for him.
example : ¬ (policy (.session "sara")).AllowsEntity (context "accept" "members") sara
    (memberEntity "pat") := by decide
example : ¬ (policy (.session "adam")).AllowsEntity (context "accept" "members") (actor "adam")
    (memberEntity "pat") := by decide
-- Not another invitation, and not the access the invitation offers.
example : ¬ (policy (.session "pat")).AllowsEntity (context "accept" "members") (actor "pat")
    (memberEntity "newbie") := by decide
example : ¬ (policy (.session "pat")).AllowsOperation (context "load" "dns") (actor "pat")
    (.load (dnsRecord "z1" "acme")) := by decide

/-! ### Rule 4: A member leaves an account by removing their own membership (Covered) -/

example : (policy (.session "dora")).AllowsOperation (context "remove" "members")
    (actor "dora") (.remove (memberEntity "dora")) := by decide
example : ¬ (policy (.session "dora")).AllowsOperation (context "remove" "members")
    (actor "dora") (.remove (memberEntity "sven")) := by decide

/-! ### Rule 5: No member deletes an account; a user deletes their own user (Covered) -/

-- Not an Administrator, and not a Super Administrator.
example : ¬ (policy (.session "adam")).AllowsOperation (context "remove" "accounts")
    (actor "adam") (.remove (accountEntity "acme" (inOrganisation "orgAcme" "enterprise"))) := by
  decide
example : ¬ (policy (.session "sara")).AllowsOperation (context "remove" "accounts") sara
    (.remove (accountEntity "acme" (inOrganisation "orgAcme" "enterprise"))) := by decide
example : (policy (.session "sara")).AllowsOperation (context "remove" "users") sara
    (.remove (userEntity "sara")) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (context "remove" "users") sara
    (.remove (userEntity "dora")) := by decide

/-! ### Rule 6: With 2FA enforced, a member acts in the account only with 2FA (Covered) -/

example : (policy (.session "beth")).AllowsOperation (context "update" "dns") (actor "beth")
    (.update (dnsRecord "zb" "beta") (dnsRecord "zb" "beta")) := by decide
-- Ben holds the same role, without two-factor authentication.
example : ¬ (policy (.session "ben")).AllowsOperation (context "update" "dns")
    (actor "ben" (twoFactor := "no"))
    (.update (dnsRecord "zb" "beta") (dnsRecord "zb" "beta")) := by decide
-- A Super Administrator too.
example : (policy (.session "boris")).AllowsOperation (context "update" "dns") (actor "boris")
    (.update (dnsRecord "zb" "beta") (dnsRecord "zb" "beta")) := by decide
example : ¬ (policy (.session "boris")).AllowsOperation (context "update" "dns")
    (actor "boris" (twoFactor := "no"))
    (.update (dnsRecord "zb" "beta") (dnsRecord "zb" "beta")) := by decide
-- Without enforcement, two-factor authentication is not asked for.
example : (policy (.session "dora")).AllowsOperation (context "update" "dns")
    (actor "dora" (twoFactor := "no"))
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide

/-! ### Rule 7: Under 2FA enforcement, a non-Super Administrator accepts with 2FA (Covered) -/

example : (policy (.session "pia")).AllowsEntity (context "accept" "members") (actor "pia")
    (memberEntity "pia" "beta") := by decide
example : ¬ (policy (.session "pia")).AllowsEntity (context "accept" "members")
    (actor "pia" (twoFactor := "no")) (memberEntity "pia" "beta") := by decide
-- Paul is invited as Super Administrator.
example : (policy (.session "paul")).AllowsEntity (context "accept" "members")
    (actor "paul" (twoFactor := "no")) (memberEntity "paul" "beta") := by decide

/-! ### Rule 8: A member's own API access setting overrides the account's (Covered) -/

-- `beta` turns API access off. Beth follows it; Bill's own setting allows.
example : (policy (.session "beth")).AllowsOperation (context "load" "dns") (actor "beth")
    (.load (dnsRecord "zb" "beta")) := by decide
example : ¬ (policy (.session "beth")).AllowsOperation
    (context "load" "dns" [("channel", "api")]) (actor "beth")
    (.load (dnsRecord "zb" "beta")) := by decide
example : (policy (.session "bill")).AllowsOperation
    (context "load" "dns" [("channel", "api")]) (actor "bill")
    (.load (dnsRecord "zb" "beta")) := by decide
-- `acme` allows API access; Bob's own setting blocks it, for his Global API Key too.
example : ¬ (policy (.session "bob")).AllowsOperation
    (context "load" "dns" [("channel", "api")]) (actor "bob")
    (.load (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.globalKey "bob")).AllowsOperation (apiContext "load" "dns" "globalKey")
    (actor "bob") (.load (dnsRecord "z1" "acme")) := by decide
example : (policy (.session "dora")).AllowsOperation
    (context "load" "dns" [("channel", "api")]) (actor "dora")
    (.load (dnsRecord "z1" "acme")) := by decide

/-! ## Roles and scopes -/

/-! ### Rule 9: An account-scoped role applies to the account and all its domains (Covered) -/

example : (policy (.session "dora")).AllowsOperation (context "update" "dns") (actor "dora")
    (.update (dnsRecord "z2" "acme") (dnsRecord "z2" "acme")) := by decide
example : ¬ (policy (.session "dora")).AllowsOperation (context "update" "dns") (actor "dora")
    (.update (dnsRecord "zb" "beta") (dnsRecord "zb" "beta")) := by decide

/-! ### Rule 10: A domain-scoped role applies to its named domain only (Covered) -/

example : (policy (.session "dan")).AllowsOperation (context "update" "dns") (actor "dan")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "dan")).AllowsOperation (context "update" "dns") (actor "dan")
    (.update (dnsRecord "z2" "acme") (dnsRecord "z2" "acme")) := by decide

/-! ### Rule 11: A role on a domain group applies to each domain in the group (Covered) -/

-- Gina's group policy is on `acme`'s domain group `prod`, of `z1` and `z3`.
example : (policy (.session "gina")).AllowsOperation (context "update" "dns") (actor "gina")
    (.update (dnsRecord "z3" "acme") (dnsRecord "z3" "acme")) := by decide
example : ¬ (policy (.session "gina")).AllowsOperation (context "update" "dns") (actor "gina")
    (.update (dnsRecord "z2" "acme") (dnsRecord "z2" "acme")) := by decide
-- `beta` has a domain group of the same id, of `zb`: it is not `acme`'s.
example : ¬ (policy (.session "gina")).AllowsOperation (context "update" "dns") (actor "gina")
    (.update (dnsRecord "zb" "beta") (dnsRecord "zb" "beta")) := by decide

/-! ### Rule 12: A resource-scoped role applies to its one resource only (Covered) -/

example : (policy (.session "rita")).AllowsOperation (context "update" "access") (actor "rita")
    (.update (accessApp "app1") (accessApp "app1")) := by decide
example : ¬ (policy (.session "rita")).AllowsOperation (context "update" "access")
    (actor "rita") (.update (accessApp "app2") (accessApp "app2")) := by decide

/-! ### Rule 13: A role is given only in a policy whose scope fits its kind (Covered) -/

/-- A role put in a member policy, with the kind of the role, as stored on
the role, and the type of the policy's scope. -/
def policyRole (roleScope scopeType : Value) : Query :=
  queryOf (([("id", "p1"), ("area", "members"), ("object", "policyRole"),
    ("roleScope", roleScope), ("scopeType", scopeType)] : Pattern) ++ accountFacts "acme")

example : (policy (.session "sara")).AllowsOperation (context "create" "members") sara
    (.create (policyRole "domain" "domainGroup")) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (context "create" "members") sara
    (.create (policyRole "account" "domain")) := by decide

/-! ### Rule 14: A product role allows its own product, at its own level (Covered) -/

-- DNS edits DNS records, and not firewall rules.
example : (policy (.session "dora")).AllowsOperation (context "update" "dns") (actor "dora")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "dora")).AllowsOperation (context "update" "firewall")
    (actor "dora")
    (.update (zoneResource "firewall" "z1") (zoneResource "firewall" "z1")) := by decide
-- Cloudflare R2 Read reads objects, and does not write them.
example : (policy (.session "rosa")).AllowsEntity (s3Context "GetObject"
    [("credential", "session")]) (actor "rosa") (r2Object "acme_default_b1" "key:a.png") := by
  decide
example : ¬ (policy (.session "rosa")).AllowsEntity (s3Context "PutObject"
    [("credential", "session")]) (actor "rosa") (r2Object "acme_default_b1" "key:a.png") := by
  decide

/-! ### Rule 15: A role with stated exceptions allows all but those exceptions (Covered) -/

-- Sam holds SSL/TLS, Caching, Performance, Page Rules, and Customization.
example : (policy (.session "sam")).AllowsOperation (context "update" "ssl") (actor "sam")
    (.update (zoneResource "ssl" "z1") (zoneResource "ssl" "z1")) := by decide
example : ¬ (policy (.session "sam")).AllowsOperation (context "update" "dns") (actor "sam")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "sam")).AllowsOperation (context "update" "firewall")
    (actor "sam")
    (.update (zoneResource "firewall" "z1") (zoneResource "firewall" "z1")) := by decide

/-! ### Rule 16: An Administrator does all but members, tokens, billing and security (Covered) -/

example : (policy (.session "adam")).AllowsOperation (context "update" "dns") (actor "adam")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : (policy (.session "adam")).AllowsOperation (context "load" "billingProfile")
    (actor "adam") (.load (accountResource "billingProfile" "acme")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation (context "update" "billingProfile")
    (actor "adam") (.update (accountResource "billingProfile" "acme")
      (accountResource "billingProfile" "acme")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation (context "create" "members")
    (actor "adam") (.create (memberEntity "newbie")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation (context "load" "accountTokens")
    (actor "adam") (.load (accountTokenEntity "at1" "rex")) := by decide
example : (policy (.session "sara")).AllowsOperation (context "update" "billingProfile") sara
    (.update (accountResource "billingProfile" "acme")
      (accountResource "billingProfile" "acme")) := by decide
-- The area is in the context: an entity written without it is still a member.
example : ¬ (policy (.session "adam")).AllowsOperation (context "create" "members")
    (actor "adam") (.create (queryOf [("id", "newbie"), ("object", "member"),
      ("level", "account"), ("member", "newbie"), ("account", "acme"),
      ("enforces2fa", "no"), ("apiAccess", "on")])) := by decide

/-! ### Rule 17: Administrator Read Only reads all but members and account tokens (Covered) -/

example : (policy (.session "rory")).AllowsOperation (context "load" "billingProfile")
    (actor "rory") (.load (accountResource "billingProfile" "acme")) := by decide
example : ¬ (policy (.session "rory")).AllowsOperation (context "update" "dns") (actor "rory")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "rory")).AllowsOperation (context "load" "accountTokens")
    (actor "rory") (.load (accountTokenEntity "at1" "rex")) := by decide
example : ¬ (policy (.session "rory")).AllowsOperation (context "load" "members")
    (actor "rory") (.load (memberEntity "sven")) := by decide

/-! ### Rule 18: A Domain Administrator has its domains, and reads three account areas (Covered) -/

example : (policy (.session "dave")).AllowsOperation (context "update" "firewall")
    (actor "dave")
    (.update (zoneResource "firewall" "z1") (zoneResource "firewall" "z1")) := by decide
example : (policy (.session "dave")).AllowsOperation (context "load" "firewall") (actor "dave")
    (.load (accountResource "firewall" "acme")) := by decide
example : ¬ (policy (.session "dave")).AllowsOperation (context "update" "firewall")
    (actor "dave")
    (.update (accountResource "firewall" "acme") (accountResource "firewall" "acme")) := by
  decide
example : ¬ (policy (.session "dave")).AllowsOperation (context "update" "firewall")
    (actor "dave")
    (.update (zoneResource "firewall" "z2") (zoneResource "firewall" "z2")) := by decide

/-! ### Rule 19: A member has their own policies and those of their user groups (Covered) -/

-- Gina's own policy gives Cloudflare Access; her group's gives DNS on `prod`.
example : (policy (.session "gina")).AllowsOperation (context "update" "access")
    (actor "gina") (.update (accessApp "app2") (accessApp "app2")) := by decide
example : (policy (.session "gina")).AllowsOperation (context "update" "dns") (actor "gina")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "gina")).AllowsOperation (context "update" "firewall")
    (actor "gina")
    (.update (zoneResource "firewall" "z1") (zoneResource "firewall" "z1")) := by decide

/-! ### Rule 20: A denying member policy refuses what other policies allow (Covered) -/

-- Mia has DNS on the account, and a denying policy on `z2`.
example : (policy (.session "mia")).AllowsOperation (context "update" "dns") (actor "mia")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "mia")).AllowsOperation (context "update" "dns") (actor "mia")
    (.update (dnsRecord "z2" "acme") (dnsRecord "z2" "acme")) := by decide
-- Dex holds Super Administrator only in a denying policy: it refuses all of `beta`, and
-- makes him no Super Administrator.
example : ¬ (policy (.session "dex")).AllowsOperation (context "update" "dns") (actor "dex")
    (.update (dnsRecord "zb" "beta") (dnsRecord "zb" "beta")) := by decide
example : ¬ (policy (.session "dex")).AllowsOperation (context "create" "organisations")
    (actor "dex") (.create (newOrganisation "enterprise")) := by decide
-- Sid's policies allow and deny Super Administrator on `beta`: the deny wins.
example : ¬ (policy (.session "sid")).AllowsOperation (context "create" "organisations")
    (actor "sid") (.create (newOrganisation "enterprise")) := by decide
example : (policy (.session "boris")).AllowsOperation (context "create" "organisations")
    (actor "boris") (.create (newOrganisation "enterprise")) := by decide
-- Nina has DNS, and a denying SSL/TLS policy: it denies what that role grants, and the
-- role's own exception, DNS, stays hers.
example : (policy (.session "nina")).AllowsOperation (context "update" "dns") (actor "nina")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "nina")).AllowsOperation (context "update" "ssl")
    (actor "nina") (.update (zoneResource "ssl" "z1") (zoneResource "ssl" "z1")) := by decide
-- Axel is an Administrator denied Super Administrator: nothing is left. A Super
-- Administrator's verified email is a condition, not an exception of the role, so the
-- domain groups are not his to read while his own email is unverified either.
example : ¬ (policy (.session "axel")).AllowsOperation (context "update" "dns") (actor "axel")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "axel")).AllowsOperation (context "load" "domainGroups")
    (actor "axel" (verified := "no")) (.load (accountResource "domainGroups" "acme")) := by
  decide

/-! ### Rule 21: A SCIM-synced user group and its members change only through SCIM (Covered) -/

/-- A user group of `acme`, with where it comes from. -/
def userGroupEntity (id source : Value) : Query :=
  queryOf ([("id", id), ("area", "members"), ("object", "userGroup"), ("source", source)] ++
    accountFacts "acme")

/-- A user's place in a user group, with where the group comes from, as
stored on the group. -/
def groupMemberEntity (group source : Value) : Query :=
  queryOf (([("id", "dora"), ("area", "members"), ("object", "groupMember"),
    ("group", group), ("source", source)] : Pattern) ++ accountFacts "acme")

example : (policy (.session "sara")).AllowsOperation (context "update" "members") sara
    (.update (userGroupEntity "manualOps" "manual") (userGroupEntity "manualOps" "manual")) := by
  decide
example : ¬ (policy (.session "sara")).AllowsOperation (context "update" "members") sara
    (.update (userGroupEntity "scimOps" "scim") (userGroupEntity "scimOps" "scim")) := by
  decide
example : (policy (.session "sara")).AllowsOperation (context "create" "members") sara
    (.create (groupMemberEntity "manualOps" "manual")) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation (context "create" "members") sara
    (.create (groupMemberEntity "scimOps" "scim")) := by decide
example : (policy (.session "sara")).AllowsOperation
    (context "create" "members" [("channel", "scim")])
    sara (.create (groupMemberEntity "scimOps" "scim")) := by decide

/-! ### Rule 22: The account team edits only while the approved window lasts (Computed fact) -/

/-!
The application works out `editingWindowOpen`: `yes` while the time now is
before the end of the duration the Super Administrator chose. A policy
cannot compare two times (`no_policy_checks_expiry`).
-/

example : (policy .accountTeam).AllowsOperation
    (context "update" "dns" [("editingWindowOpen", "yes")])
    (queryOf []) (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy .accountTeam).AllowsOperation
    (context "update" "dns" [("editingWindowOpen", "no")])
    (queryOf []) (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide

/-- **No policy checks an expiry.** No policy allows exactly the queries in
which the time now (`now`) is before the end time (`expiresOn`), each a
number. This holds for a token's dates, a temporary credential's lifetime
and the account team's window. -/
theorem no_policy_checks_expiry :
    ¬ ∃ policy : Policy, ∀ now expiry : Nat,
        policy.Allows (queryOf [("now", .number now), ("expiresOn", .number expiry)]) ↔
          now < expiry :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ### Rule 23: The account team does nothing only a Super Administrator may (Covered) -/

/-- A context of the account team, within its window. -/
def teamContext (command area : Value) : Query :=
  context command area [("editingWindowOpen", "yes")]

example : (policy .accountTeam).AllowsOperation (teamContext "update" "firewall")
    (queryOf []) (.update (accountResource "firewall" "acme")
      (accountResource "firewall" "acme")) := by decide
-- It extends no window of its own, invites no member, makes no account token.
example : ¬ (policy .accountTeam).AllowsOperation (teamContext "update" "teamAccess")
    (queryOf [])
    (.update (accountResource "teamAccess" "acme") (accountResource "teamAccess" "acme")) := by
  decide
example : ¬ (policy .accountTeam).AllowsOperation (teamContext "create" "members")
    (queryOf []) (.create (memberEntity "newbie")) := by decide
example : ¬ (policy .accountTeam).AllowsOperation (teamContext "create" "accountTokens")
    (queryOf []) (.create (accountTokenEntity "at8" "team")) := by decide
example : ¬ (policy .accountTeam).AllowsEntity (teamContext "enableConnector" "ssoConnectors")
    (queryOf []) (connectorEntity "acme" "new.example" "verified") := by decide
example : ¬ (policy .accountTeam).AllowsEntity (teamContext "accept" "members")
    (queryOf []) (memberEntity "pat") := by decide

/-! ## Organizations -/

/-! ### Rule 24: An Organization's Super Administrators run each of its accounts (Covered) -/

example : (policy (.session "olga")).AllowsOperation (context "update" "dns") (actor "olga")
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : (policy (.session "olga")).AllowsOperation (context "create" "members")
    (actor "olga") (.create (memberEntity "newbie")) := by decide
example : ¬ (policy (.session "olga")).AllowsOperation (context "update" "dns") (actor "olga")
    (.update (dnsRecord "zb" "beta") (dnsRecord "zb" "beta")) := by decide

/-- A DNS record of `acme`, written as if `acme` enforced two-factor
authentication and turned API access off. -/
def acmeLocked : Query :=
  queryOf [("id", "z1"), ("area", "dns"), ("level", "zone"), ("zone", "z1"),
    ("account", "acme"), ("enforces2fa", "yes"), ("apiAccess", "off")]

-- The account's settings hold for implicit access as for a member.
example : ¬ (policy (.session "olga")).AllowsOperation
    (context "update" "dns" [("channel", "api")]) (actor "olga")
    (.update acmeLocked acmeLocked) := by decide
example : ¬ (policy (.session "olga")).AllowsOperation (context "update" "dns")
    (actor "olga" (twoFactor := "no")) (.update acmeLocked acmeLocked) := by decide
example : (policy (.session "olga")).AllowsOperation (context "update" "dns") (actor "olga")
    (.update acmeLocked acmeLocked) := by decide

/-! ### Rule 25: A Distributor's access reaches its child Organizations' accounts (Covered) -/

example : (policy (.session "dina")).AllowsOperation (context "update" "firewall")
    (actor "dina")
    (.update (accountResource "firewall" "gamma") (accountResource "firewall" "gamma")) := by
  decide
example : ¬ (policy (.session "dina")).AllowsOperation (context "update" "firewall")
    (actor "dina")
    (.update (accountResource "firewall" "acme") (accountResource "firewall" "acme")) := by
  decide

/-! ### Rule 26: An Organization Super Administrator manages it and its members (Covered) -/

example : (policy (.session "olga")).AllowsOperation (context "create" "orgMembers")
    (actor "olga") (.create (orgMemberEntity "newbie" "orgAcme")) := by decide
example : (policy (.session "olga")).AllowsOperation (context "update" "organisations")
    (actor "olga")
    (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "enterprise")) := by
  decide
example : ¬ (policy (.session "olga")).AllowsOperation (context "create" "orgMembers")
    (actor "olga") (.create (orgMemberEntity "newbie" "dist")) := by decide
-- The Distributor's administrator manages its MSSP Organizations too.
example : (policy (.session "dina")).AllowsOperation (context "create" "orgMembers")
    (actor "dina") (.create (orgMemberEntity "newbie" "mssp")) := by decide

/-! ### Rule 27: An Organization's kind is set when it is created (Covered) -/

/-!
An update is two questions, one on the stored Organization and one on the
updated one, and no pattern says that a fact keeps its value
(`Policy.AllowsOperation.update_mix`). The grant writes the kind the
Organization's record stores, followed from the membership's link, so the
updated Organization must have it too.
-/

example : (policy (.session "olga")).AllowsOperation (context "update" "organisations")
    (actor "olga")
    (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "enterprise")) := by
  decide
example : ¬ (policy (.session "olga")).AllowsOperation (context "update" "organisations")
    (actor "olga") (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "mssp")) := by
  decide

/-! ### Rule 28: Through the API, managing an Organization takes the Global API Key (Covered) -/

/-!
No permission group grants reading, updating or deleting an Organization,
or managing its members, so a token is refused by default deny, whatever
the context says its credential is. The Global API Key has its user's
access.
-/

example : (policy (.globalKey "olga")).AllowsOperation
    (apiContext "update" "organisations" "globalKey") (actor "olga")
    (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "enterprise")) := by
  decide
example : ¬ (policy (.userToken "t11")).AllowsOperation
    (apiContext "update" "organisations" "userToken") (actor "olga")
    (.update (orgEntity "orgAcme" "enterprise") (orgEntity "orgAcme" "enterprise")) := by
  decide
example : ¬ (policy (.userToken "t11")).AllowsOperation
    (apiContext "create" "orgMembers" "userToken")
    (actor "olga") (.create (orgMemberEntity "newbie" "orgAcme")) := by decide

/-! ### Rule 29: Accepting or creating an Organization takes two-factor or SSO (Computed fact) -/

/-!
The pending Organization membership, and a Super Administrator membership
of an Enterprise account, give one pattern with `twoFactor: yes` and one
with `ssoDomainUser: yes`. The application works out the user's email
domain, the part of the address after `@`
(`no_policy_checks_email_domain`), and follows it to the domain's record,
which says whether an SSO connector is enabled for it.
-/

example : (policy (.session "pete")).AllowsEntity (context "accept" "orgMembers")
    (actor "pete") (orgMemberEntity "pete" "orgAcme") := by decide
example : (policy (.session "pete")).AllowsEntity (context "accept" "orgMembers")
    (actor "pete" (twoFactor := "no") (emailDomain := "acme.example") (ssoDomainUser := "yes"))
    (orgMemberEntity "pete" "orgAcme") := by decide
example : ¬ (policy (.session "pete")).AllowsEntity (context "accept" "orgMembers")
    (actor "pete" (twoFactor := "no")) (orgMemberEntity "pete" "orgAcme") := by decide
example : (policy (.session "boris")).AllowsOperation (context "create" "organisations")
    (actor "boris" (emailDomain := "acme.example") (twoFactor := "no") (ssoDomainUser := "yes"))
    (.create (newOrganisation "enterprise")) := by decide
example : ¬ (policy (.session "boris")).AllowsOperation (context "create" "organisations")
    (actor "boris" (twoFactor := "no")) (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 30: The invitee's own user token accepts, with no further permission (Covered) -/

-- Pete's token `tp` holds no permission.
example : (policy (.userToken "tp")).AllowsEntity (apiContext "accept" "orgMembers" "userToken")
    (actor "pete") (orgMemberEntity "pete" "orgAcme") := by decide
example : ¬ (policy (.userToken "tp")).AllowsEntity
    (apiContext "accept" "orgMembers" "userToken")
    (actor "pete") (orgMemberEntity "newbie" "orgAcme") := by decide

/-! ### Rule 31: Only Enterprise Super Administrators create Organizations (Covered) -/

example : (policy (.session "boris")).AllowsOperation (context "create" "organisations")
    (actor "boris") (.create (newOrganisation "enterprise")) := by decide
-- Bea is Super Administrator of `delta`, on the Free plan; Alex is Administrator of `beta`.
example : ¬ (policy (.session "bea")).AllowsOperation (context "create" "organisations")
    (actor "bea") (.create (newOrganisation "enterprise")) := by decide
example : ¬ (policy (.session "alex")).AllowsOperation (context "create" "organisations")
    (actor "alex") (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 32: No Organization is made by one whose Enterprise account is in one (Covered) -/

-- Sara's Enterprise account `acme` is in `orgAcme`; the record of it takes the right away.
example : ¬ (policy (.session "sara")).AllowsOperation (context "create" "organisations") sara
    (.create (newOrganisation "enterprise")) := by decide

/-- The world with `acme` in no Organization, and nothing else changed. -/
def worldAcmeAlone : World :=
  { world with accounts := world.accounts.map fun account =>
      if account.id == ("acme" : Value) then { account with organisation := none } else account }

example : (policyOf worldAcmeAlone (.session "sara")).AllowsOperation
    (context "create" "organisations") sara (.create (newOrganisation "enterprise")) := by
  decide
-- Carl runs Enterprise `eta`, in none, and Free `gamma`, in an MSSP: only Enterprise counts.
example : (policy (.session "carl")).AllowsOperation (context "create" "organisations")
    (actor "carl") (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 33: A user creates one Enterprise Organization at most (Covered) -/

-- Otto runs `eta`, an Enterprise account in no Organization, and has created `orgOtto`.
example : ¬ (policy (.session "otto")).AllowsOperation (context "create" "organisations")
    (actor "otto") (.create (newOrganisation "enterprise")) := by decide

/-- The world without the Organization Otto created, and nothing else changed. -/
def worldWithoutOrgOtto : World :=
  { world with organisations := world.organisations.filter fun organisation =>
      organisation.id != "orgOtto" }

example : (policyOf worldWithoutOrgOtto (.session "otto")).AllowsOperation
    (context "create" "organisations") (actor "otto")
    (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 34: A company has one Enterprise Organization at most (Covered) -/

/-!
The new Organization is for the company of the accounts it is made for, a
stored link. The company's record names its Enterprise Organization, if it
has one; the application follows the link and writes it as
`companyOrganisation`. One exclusion with the star refuses the create.
-/

example : (policy (.session "boris")).AllowsOperation (context "create" "organisations")
    (actor "boris") (.create (newOrganisation "enterprise")) := by decide
-- If `beta`'s company already had `orgAcme`.
example : ¬ (policy (.session "boris")).AllowsOperation (context "create" "organisations")
    (actor "boris") (.create (newOrganisation "enterprise" none (some "orgAcme"))) := by decide

/-! ### Rule 35: Through the API, an Organization is created by key or User Details (Covered) -/

example : (policy (.globalKey "boris")).AllowsOperation
    (apiContext "create" "organisations" "globalKey") (actor "boris")
    (.create (newOrganisation "enterprise")) := by decide
-- `tb1` holds User Details Write; `tb2` holds DNS Write on `beta`.
example : (policy (.userToken "tb1")).AllowsOperation
    (apiContext "create" "organisations" "userToken") (actor "boris")
    (.create (newOrganisation "enterprise")) := by decide
example : ¬ (policy (.userToken "tb2")).AllowsOperation
    (apiContext "create" "organisations" "userToken") (actor "boris")
    (.create (newOrganisation "enterprise")) := by decide

/-! ### Rule 36: A Distributor creates child MSSP Organizations (Covered) -/

example : (policy (.session "dina")).AllowsOperation (context "create" "organisations")
    (actor "dina") (.create (newOrganisation "mssp" (some "dist"))) := by decide
example : ¬ (policy (.session "mona")).AllowsOperation (context "create" "organisations")
    (actor "mona") (.create (newOrganisation "mssp" (some "dist"))) := by decide

/-! ### Rule 37: An MSSP nests sub-Organizations five levels deep at most (Computed fact) -/

/-!
The application works out `withinNestingLimit`: the depth of the new
Organization below its MSSP Organization, compared with five
(`Policy.no_policy_orders_two_keys`).
-/

example : (policy (.session "mona")).AllowsOperation
    (context "create" "organisations" [("withinNestingLimit", "yes")]) (actor "mona")
    (.create (newOrganisation "mssp" (some "mssp"))) := by decide
example : ¬ (policy (.session "mona")).AllowsOperation
    (context "create" "organisations" [("withinNestingLimit", "no")]) (actor "mona")
    (.create (newOrganisation "mssp" (some "mssp"))) := by decide

/-! ### Rule 38: An Enterprise Organization creates five Free accounts at most (Computed fact) -/

/-!
The application counts the accounts created, and passes
`belowFreeAccountLimit`. The count is compared with five
(`Policy.no_policy_orders_two_keys`).
-/

/-- A new account in `orgAcme`. -/
def newAcmeAccount : Query := accountEntity "new1" (inOrganisation "orgAcme" "enterprise")

example : (policy (.session "olga")).AllowsOperation
    (context "create" "accounts" [("belowFreeAccountLimit", "yes")]) (actor "olga")
    (.create newAcmeAccount) := by decide
example : ¬ (policy (.session "olga")).AllowsOperation
    (context "create" "accounts" [("belowFreeAccountLimit", "no")]) (actor "olga")
    (.create newAcmeAccount) := by decide

/-! ### Rule 39: An MSSP's Super Administrators create its customer accounts (Covered) -/

/-- A new account in an MSSP Organization under `dist`. -/
def newMsspAccount (organisation : Value) : Query :=
  accountEntity "new2" (inOrganisation organisation "mssp" (some "dist"))

-- With no limit, by the MSSP's own administrator or its Distributor's.
example : (policy (.session "mona")).AllowsOperation
    (context "create" "accounts" [("belowFreeAccountLimit", "no")]) (actor "mona")
    (.create (newMsspAccount "mssp")) := by decide
example : (policy (.session "dina")).AllowsOperation
    (context "create" "accounts" [("belowFreeAccountLimit", "no")]) (actor "dina")
    (.create (newMsspAccount "mssp")) := by decide
example : ¬ (policy (.session "olga")).AllowsOperation
    (context "create" "accounts" [("belowFreeAccountLimit", "no")]) (actor "olga")
    (.create (newMsspAccount "mssp")) := by decide

/-! ### Rule 40: API and OAuth tokens do not create accounts in an Organization (Covered) -/

-- Olga's token, on all accounts, changes an account's settings.
example : (policy (.userToken "t11")).AllowsOperation
    (apiContext "update" "accounts" "userToken")
    (actor "olga") (.update (accountEntity "acme" (inOrganisation "orgAcme" "enterprise"))
      (accountEntity "acme" (inOrganisation "orgAcme" "enterprise"))) := by decide
-- It does not create an account in her Organization, which she may herself.
example : ¬ (policy (.userToken "t11")).AllowsOperation
    (apiContext "create" "accounts" "userToken" [("belowFreeAccountLimit", "yes")])
    (actor "olga") (.create newAcmeAccount) := by decide
example : (policy (.session "olga")).AllowsOperation
    (context "create" "accounts" [("channel", "api"), ("belowFreeAccountLimit", "yes")])
    (actor "olga") (.create newAcmeAccount) := by decide

/-! ### Rule 41: An account's Super Administrator adds it to an Organization if in none (Covered) -/

/-!
Adding an account bears on two records, the account and the Organization,
and each is asked on its own (rules 41 and 42). This is the account's
question: its Super Administrator, while it has no `organisation`.
-/

example : (policy (.session "bea")).AllowsEntity (context "addToOrganisation" "accounts")
    (actor "bea") (accountEntity "delta") := by decide
example : ¬ (policy (.session "bea")).AllowsEntity (context "addToOrganisation" "accounts")
    (actor "bea") (accountEntity "delta" (inOrganisation "orgOtto" "enterprise")) := by decide
-- Alex is Administrator of `beta`, not Super Administrator.
example : ¬ (policy (.session "alex")).AllowsEntity (context "addToOrganisation" "accounts")
    (actor "alex") (accountEntity "beta") := by decide

/-! ### Rule 42: Only the target Organization's Super Administrator adds an account (Covered) -/

example : (policy (.session "olga")).AllowsEntity (context "addAccount" "organisations")
    (actor "olga") (orgEntity "orgAcme" "enterprise") := by decide
-- Bea runs `delta`, and is no administrator of `orgAcme`.
example : ¬ (policy (.session "bea")).AllowsEntity (context "addAccount" "organisations")
    (actor "bea") (orgEntity "orgAcme" "enterprise") := by decide

/-! ### Rule 43: MSSP and Distributor Organizations take in no existing account (Covered) -/

-- An Enterprise Organization takes one in; an MSSP or a Distributor does not.
example : (policy (.session "olga")).AllowsEntity (context "addAccount" "organisations")
    (actor "olga") (orgEntity "orgAcme" "enterprise") := by decide
example : ¬ (policy (.session "mona")).AllowsEntity (context "addAccount" "organisations")
    (actor "mona") (orgEntity "mssp" "mssp" (some "dist")) := by decide
example : ¬ (policy (.session "dina")).AllowsEntity (context "addAccount" "organisations")
    (actor "dina") (orgEntity "dist" "distributor") := by decide
-- Nor by a move: Bea runs `delta`, in none, and `msspB`.
example : ¬ (policy (.session "bea")).AllowsEntity
    (context "moveAccount" "accounts" [("targetDistributor", "dist")]) (actor "bea")
    (accountEntity "delta") := by decide
example : ¬ (policy (.session "bea")).AllowsEntity (context "receiveAccount" "organisations")
    (actor "bea") (orgEntity "msspB" "mssp" (some "dist")) := by decide

/-! ### Rule 44: A Distributor moves accounts between its MSSP Organizations (Covered) -/

/-!
A move bears on the account and on the Organization that receives it, each
asked on its own. The account's question carries the Distributor above the
receiving Organization, followed from that Organization's record, as
`targetDistributor`.
-/

/-- Moving an account to an Organization under a Distributor. -/
def moving (target : Value) : Query :=
  context "moveAccount" "accounts" [("targetDistributor", target)]

/-- `gamma`, in `mssp` under `dist`. -/
def gammaAccount : Query := accountEntity "gamma" (inOrganisation "mssp" "mssp" (some "dist"))

example : (policy (.session "dina")).AllowsEntity (moving "dist") (actor "dina")
    gammaAccount := by decide
example : (policy (.session "dina")).AllowsEntity (context "receiveAccount" "organisations")
    (actor "dina") (orgEntity "msspB" "mssp" (some "dist")) := by decide
-- Mona runs `mssp` and `msspB`, and is no Distributor; Gus is Administrator of `gamma`.
example : ¬ (policy (.session "mona")).AllowsEntity (moving "dist") (actor "mona")
    gammaAccount := by decide
example : ¬ (policy (.session "mona")).AllowsEntity (context "receiveAccount" "organisations")
    (actor "mona") (orgEntity "msspB" "mssp" (some "dist")) := by decide
example : ¬ (policy (.session "gus")).AllowsEntity (moving "dist") (actor "gus")
    gammaAccount := by decide
-- An account of an Enterprise Organization does not move.
example : ¬ (policy (.session "olga")).AllowsEntity (moving "dist") (actor "olga")
    (accountEntity "acme" (inOrganisation "orgAcme" "enterprise")) := by decide

/-! ### Rule 45: A move stays within one Distributor (Covered) -/

-- Dina also runs `dist2`, with `mssp3`; `gamma` is under `dist`.
example : (policy (.session "dina")).AllowsEntity (context "receiveAccount" "organisations")
    (actor "dina") (orgEntity "mssp3" "mssp" (some "dist2")) := by decide
example : ¬ (policy (.session "dina")).AllowsEntity (moving "dist2") (actor "dina")
    gammaAccount := by decide

/-! ## API tokens -/

/-! ### Rule 46: A token acts only on the accounts and zones it includes (Covered) -/

example : (policy (.userToken "t5")).AllowsOperation
    (apiContext "update" "dns" "userToken" [("withinValidity", "yes")]) sara
    (.update (dnsRecord "z3" "acme") (dnsRecord "z3" "acme")) := by decide
example : ¬ (policy (.userToken "t5")).AllowsOperation
    (apiContext "update" "dns" "userToken" [("withinValidity", "yes")]) sara
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide

/-! ### Rule 47: A resource a token policy excludes is out of its reach (Covered) -/

-- `t1` includes all zones of `acme` and excludes `z2`.
example : (policy (.userToken "t1")).AllowsOperation
    (apiContext "update" "dns" "userToken" [("clientIpAllowed", "yes")]) sara
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.userToken "t1")).AllowsOperation
    (apiContext "update" "dns" "userToken" [("clientIpAllowed", "yes")]) sara
    (.update (dnsRecord "z2" "acme") (dnsRecord "z2" "acme")) := by decide

/-! ### Rule 48: A denying token policy refuses what its other policies allow (Covered) -/

-- `t6` allows DNS and analytics on `acme`, and denies DNS on `z3`.
example : (policy (.userToken "t6")).AllowsOperation
    (apiContext "load" "analytics" "userToken") sara
    (.load (zoneResource "analytics" "z3")) := by decide
example : (policy (.userToken "t6")).AllowsOperation (apiContext "update" "dns" "userToken")
    sara (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.userToken "t6")).AllowsOperation (apiContext "update" "dns" "userToken")
    sara (.update (dnsRecord "z3" "acme") (dnsRecord "z3" "acme")) := by decide

/-! ### Rule 49: A permission group grants its area at its level, with Read or Edit (Covered) -/

-- `t7` holds Analytics Read, a zone group.
example : (policy (.userToken "t7")).AllowsOperation
    (apiContext "load" "analytics" "userToken") sara
    (.load (zoneResource "analytics" "z1")) := by decide
example : ¬ (policy (.userToken "t7")).AllowsOperation
    (apiContext "load" "analytics" "userToken") sara
    (.load (accountResource "analytics" "acme")) := by decide
example : ¬ (policy (.userToken "t7")).AllowsOperation
    (apiContext "update" "analytics" "userToken") sara
    (.update (zoneResource "analytics" "z1") (zoneResource "analytics" "z1")) := by decide
-- Account Settings Edit manages members: Olga's `t11`, on all accounts.
example : (policy (.userToken "t11")).AllowsOperation
    (apiContext "create" "members" "userToken")
    (actor "olga") (.create (memberEntity "newbie")) := by decide
example : ¬ (policy (.userToken "t7")).AllowsOperation
    (apiContext "create" "members" "userToken") sara
    (.create (memberEntity "newbie")) := by decide
-- API Tokens Edit creates user tokens: `t8` does, `t5` does not.
example : (policy (.userToken "t8")).AllowsOperation
    (apiContext "create" "apiTokens" "userToken") sara
    (.create (userTokenEntity "t13" "sara")) := by decide
example : ¬ (policy (.userToken "t5")).AllowsOperation
    (apiContext "create" "apiTokens" "userToken" [("withinValidity", "yes")]) sara
    (.create (userTokenEntity "t13" "sara")) := by decide

/-! ### Rule 50: A token's user permissions act on its own user only (Covered) -/

example : (policy (.userToken "t8")).AllowsOperation (apiContext "load" "apiTokens" "userToken")
    sara (.load (userTokenEntity "t5" "sara")) := by decide
example : ¬ (policy (.userToken "t8")).AllowsOperation
    (apiContext "load" "apiTokens" "userToken") sara
    (.load (userTokenEntity "t9" "ivan")) := by decide

/-! ### Rule 51: A user token does no more than its user, while a member (Covered) -/

-- Ivan's token is on all zones of `acme`; Ivan has DNS on `z1` only.
example : (policy (.userToken "t9")).AllowsOperation (apiContext "update" "dns" "userToken")
    (actor "ivan") (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.userToken "t9")).AllowsOperation (apiContext "update" "dns" "userToken")
    (actor "ivan") (.update (dnsRecord "z2" "acme") (dnsRecord "z2" "acme")) := by decide
-- Rex is no longer a member of `acme`.
example : ¬ (policy (.userToken "t10")).AllowsOperation
    (apiContext "update" "dns" "userToken")
    (actor "rex") (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide

/-! ### Rule 52: A Global API Key has its user's access, once the email is verified (Covered) -/

example : (policy (.globalKey "sara")).AllowsOperation (apiContext "update" "dns" "globalKey")
    sara (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.globalKey "sven")).AllowsOperation
    (apiContext "update" "dns" "globalKey") (actor "sven" (verified := "no"))
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : (policy (.session "sven")).AllowsOperation (context "update" "dns")
    (actor "sven" (verified := "no"))
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide

/-! ### Rule 53: A filtered token is used only from an allowed address (Computed fact) -/

/-!
The application works out `clientIpAllowed`: `yes` when the client's
address is in a range of the filter's `in` list and in none of its `not_in`
list. Being in a range is an order on addresses
(`no_policy_checks_address_range`). Verifying the token is not held to the
filter.
-/

example : (policy (.userToken "t1")).AllowsOperation
    (apiContext "update" "dns" "userToken" [("clientIpAllowed", "yes")]) sara
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.userToken "t1")).AllowsOperation
    (apiContext "update" "dns" "userToken" [("clientIpAllowed", "no")]) sara
    (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
example : (policy (.userToken "t1")).AllowsEntity
    (apiContext "verifyToken" "apiTokens" "userToken" [("clientIpAllowed", "no")]) sara
    (userTokenEntity "t1" "sara") := by decide
-- Accepting an invitation with a token is held to the filter: Pete's `tq` has one.
example : (policy (.userToken "tq")).AllowsEntity (apiContext "accept" "orgMembers" "userToken"
    [("clientIpAllowed", "yes"), ("withinValidity", "yes")]) (actor "pete")
    (orgMemberEntity "pete" "orgAcme") := by decide
example : ¬ (policy (.userToken "tq")).AllowsEntity (apiContext "accept" "orgMembers" "userToken"
    [("clientIpAllowed", "no"), ("withinValidity", "yes")]) (actor "pete")
    (orgMemberEntity "pete" "orgAcme") := by decide

/-- **No policy checks an address against a range.** No policy allows
exactly the queries in which the client's address (`clientIp`) is below the
end of a range (`rangeEnd`), each given as a number. -/
theorem no_policy_checks_address_range :
    ¬ ∃ policy : Policy, ∀ address rangeEnd : Nat,
        policy.Allows
            (queryOf [("clientIp", .number address), ("rangeEnd", .number rangeEnd)]) ↔
          address < rangeEnd :=
  Policy.no_policy_orders_two_numbers (by decide)

/-! ### Rule 54: A token or credential is used only between its start and end (Computed fact) -/

/-!
The application works out `withinValidity`: `yes` when the time now is not
before `not_before` and before `expires_on`, or for a temporary credential,
before its creation time and `ttlSeconds`. `no_policy_checks_expiry` shows
a policy cannot do it. Verifying the token is held to its dates.
-/

example : (policy (.userToken "t5")).AllowsOperation
    (apiContext "update" "dns" "userToken" [("withinValidity", "yes")]) sara
    (.update (dnsRecord "z3" "acme") (dnsRecord "z3" "acme")) := by decide
example : ¬ (policy (.userToken "t5")).AllowsOperation
    (apiContext "update" "dns" "userToken" [("withinValidity", "no")]) sara
    (.update (dnsRecord "z3" "acme") (dnsRecord "z3" "acme")) := by decide
example : ¬ (policy (.userToken "t5")).AllowsEntity
    (apiContext "verifyToken" "apiTokens" "userToken" [("withinValidity", "no")]) sara
    (userTokenEntity "t5" "sara") := by decide
-- Accepting an invitation with a token is held to its dates: Pete's `tq` has them.
example : (policy (.userToken "tq")).AllowsEntity (apiContext "accept" "orgMembers" "userToken"
    [("clientIpAllowed", "yes"), ("withinValidity", "yes")]) (actor "pete")
    (orgMemberEntity "pete" "orgAcme") := by decide
example : ¬ (policy (.userToken "tq")).AllowsEntity (apiContext "accept" "orgMembers" "userToken"
    [("clientIpAllowed", "yes"), ("withinValidity", "no")]) (actor "pete")
    (orgMemberEntity "pete" "orgAcme") := by decide
example : (policy (.tempCredential "tc1")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes")]) sara
    (r2Object "acme_default_b1" "key:shared/manifest.json") := by decide
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "no")]) sara
    (r2Object "acme_default_b1" "key:shared/manifest.json") := by decide

/-! ### Rule 55: API Token Provisioning or Super Administrator creates account tokens (Covered) -/

example : (policy (.session "tara")).AllowsOperation (context "create" "accountTokens")
    (actor "tara") (.create (accountTokenEntity "at4" "tara")) := by decide
example : ¬ (policy (.session "adam")).AllowsOperation (context "create" "accountTokens")
    (actor "adam") (.create (accountTokenEntity "at4" "adam")) := by decide

/-! ### Rule 56: A member gives a token a named resource only if they hold it (Covered) -/

/-!
Making a token bears on each of its permissions, and each is a question of
its own: the operation it grants, on the resource it names, put to the
policy of the member who makes the token. The token is made only when every
answer is yes.
-/

/-- A permission of a token being made, on DNS in one zone of `acme`. -/
def dnsPart (zone : Value) : Query :=
  queryOf (([("area", "dns"), ("level", "zone"), ("zone", zone)] : Pattern) ++
    accountFacts "acme")

/-- The context of asking about a permission of a token being made. -/
def delegating (area : Value := "dns") : Query := context "update" area [("purpose", "delegate")]

example : (policy (.session "dan")).AllowsEntity delegating (actor "dan") (dnsPart "z1") := by
  decide
example : ¬ (policy (.session "dan")).AllowsEntity delegating (actor "dan") (dnsPart "z2") := by
  decide
-- Tara gives the DNS that `at2` holds; she holds it herself, and not analytics.
example : (policy (.session "tara")).AllowsEntity delegating (actor "tara") (dnsPart "z2") := by
  decide
example : ¬ (policy (.session "tara")).AllowsEntity (delegating "analytics") (actor "tara")
    (queryOf (([("area", "analytics"), ("level", "zone"), ("zone", "z1")] : Pattern) ++
      accountFacts "acme")) := by decide

/-! ### Rule 57: A member gives a token all zones only if they hold it on the account (Covered) -/

/-!
A permission on all zones of an account names the account, and the zones of
the account are passed one fact each (`inZone_z1: yes`). The member must
hold the permission on the account itself, which covers zones added later,
with no zone of it denied: a denying policy writes its exclusion at the key
of each zone it names, so it meets the question. A permission on all
accounts, which a user token may hold, is asked once for each account the
user is a member of, each in this form.
-/

/-- A permission of a token being made, on DNS in all zones of an account,
with the account's zones listed. -/
def dnsAllZones (account : Value) : Query :=
  queryOf (([("area", "dns"), ("level", "zone")] : Pattern) ++
    (match account with
      | "acme" => [("inZone_z1", "yes"), ("inZone_z2", "yes"), ("inZone_z3", "yes")]
      | _ => [("inZone_zb", "yes")]) ++
    accountFacts account)

-- Dora holds DNS on the account.
example : (policy (.session "dora")).AllowsEntity delegating (actor "dora")
    (dnsAllZones "acme") := by decide
-- Mia holds it apart from `z2`; Dan on `z1` alone; Gina on the domain group `prod`.
example : ¬ (policy (.session "mia")).AllowsEntity delegating (actor "mia")
    (dnsAllZones "acme") := by decide
example : ¬ (policy (.session "dan")).AllowsEntity delegating (actor "dan")
    (dnsAllZones "acme") := by decide
example : ¬ (policy (.session "gina")).AllowsEntity delegating (actor "gina")
    (dnsAllZones "acme") := by decide
-- Zed holds it on each zone of `acme` today, one policy each, and not on the account.
example : ¬ (policy (.session "zed")).AllowsEntity delegating (actor "zed")
    (dnsAllZones "acme") := by decide
-- On all accounts: Dora is a member of `acme` only, and `acme` is asked; Beth of `beta`.
example : (policy (.session "beth")).AllowsEntity delegating (actor "beth")
    (dnsAllZones "beta") := by decide
example : ¬ (policy (.session "dora")).AllowsEntity delegating (actor "dora")
    (dnsAllZones "beta") := by decide

/-! ### Rule 58: Super Administrators manage all account tokens, others their own (Covered) -/

example : (policy (.session "tara")).AllowsOperation (context "update" "accountTokens")
    (actor "tara")
    (.update (accountTokenEntity "at2" "tara") (accountTokenEntity "at2" "tara")) := by decide
example : ¬ (policy (.session "tara")).AllowsOperation (context "update" "accountTokens")
    (actor "tara")
    (.update (accountTokenEntity "at1" "rex") (accountTokenEntity "at1" "rex")) := by decide
example : (policy (.session "sara")).AllowsOperation (context "update" "accountTokens") sara
    (.update (accountTokenEntity "at1" "rex") (accountTokenEntity "at1" "rex")) := by decide

/-! ### Rule 59: An account token acts, and verifies itself, in its own account only (Covered) -/

-- `at1` was made by Rex, who has left `acme`.
example : (policy (.accountToken "at1")).AllowsOperation
    (apiContext "update" "dns" "accountToken")
    (queryOf []) (.update (dnsRecord "z1" "acme") (dnsRecord "z1" "acme")) := by decide
-- `at3` holds DNS on all zones, and reaches no zone of another account.
example : (policy (.accountToken "at3")).AllowsOperation
    (apiContext "update" "dns" "accountToken")
    (queryOf []) (.update (dnsRecord "z2" "acme") (dnsRecord "z2" "acme")) := by decide
example : ¬ (policy (.accountToken "at3")).AllowsOperation
    (apiContext "update" "dns" "accountToken") (queryOf [])
    (.update (dnsRecord "zb" "beta") (dnsRecord "zb" "beta")) := by decide
-- `at1` verifies itself through its account, and verifies no other token.
example : (policy (.accountToken "at1")).AllowsEntity
    (apiContext "verifyToken" "accountTokens" "accountToken") (queryOf [])
    (accountTokenEntity "at1" "rex") := by decide
example : ¬ (policy (.accountToken "at1")).AllowsEntity
    (apiContext "verifyToken" "accountTokens" "accountToken") (queryOf [])
    (accountTokenEntity "at2" "tara") := by decide

/-! ## Resources in an account -/

/-! ### Rule 60: A token scoped to R2 buckets acts on those buckets only (Covered) -/

example : (policy (.userToken "t4")).AllowsEntity (s3Context "PutObject"
    [("credential", "userToken")]) sara (r2Object "acme_default_b1" "key:a.png") := by decide
example : ¬ (policy (.userToken "t4")).AllowsEntity (s3Context "PutObject"
    [("credential", "userToken")]) sara (r2Object "acme_default_b2" "key:a.png") := by decide

/-! ### Rule 61: R2 bucket permissions work only through the S3 API (Covered) -/

example : (policy (.userToken "t4")).AllowsEntity (s3Context "PutObject"
    [("credential", "userToken")]) sara (r2Object "acme_default_b1" "key:a.png") := by decide
example : ¬ (policy (.userToken "t4")).AllowsEntity
    (apiContext "PutObject" "r2objects" "userToken") sara
    (r2Object "acme_default_b1" "key:a.png") := by decide

/-! ### Rule 62: A temporary credential keeps to its bucket, actions and objects (Covered) -/

example : (policy (.tempCredential "tc1")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes")]) sara
    (r2Object "acme_default_b1" "key:shared/manifest.json") := by decide
-- Not an operation it does not list, though its parent token holds it.
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity
    (s3Context "PutObject" [("withinValidity", "yes")]) sara
    (r2Object "acme_default_b1" "key:shared/manifest.json") := by decide
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity
    (s3Context "ListObjectsV2" [("withinValidity", "yes")]) sara
    (r2Object "acme_default_b1" "key:shared/manifest.json") := by decide
-- Not another bucket, and not an object it does not name.
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes")]) sara
    (r2Object "acme_default_b2" "key:shared/manifest.json") := by decide
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes"), ("withinPrefixes", "no")]) sara
    (r2Object "acme_default_b1" "key:shared/other.json") := by decide
-- `tc2` names the object `*`, written with its mark: it is that object, not every one.
example : (policy (.tempCredential "tc2")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes")]) sara
    (r2Object "acme_default_b1" "key:*") := by decide
example : ¬ (policy (.tempCredential "tc2")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes")]) sara
    (r2Object "acme_default_b1" "key:private/x") := by decide
-- `tc3` comes from the account token `at9`, which reads `b1`.
example : (policy (.tempCredential "tc3")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes")]) (queryOf [])
    (r2Object "acme_default_b1" "key:a.png") := by decide
example : ¬ (policy (.tempCredential "tc3")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes")]) (queryOf [])
    (r2Object "acme_default_b2" "key:a.png") := by decide

/-! ### Rule 63: A prefix-limited credential acts only on keys with its prefixes (Computed fact) -/

/-!
The application works out `withinPrefixes`: `yes` when the object key
starts with one of the credential's prefixes. A policy cannot ask whether a
value starts with given text (`no_policy_checks_prefix`).
-/

example : (policy (.tempCredential "tc1")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes"), ("withinPrefixes", "yes")]) sara
    (r2Object "acme_default_b1" "key:uploads/user-123/a.png") := by decide
example : ¬ (policy (.tempCredential "tc1")).AllowsEntity
    (s3Context "GetObject" [("withinValidity", "yes"), ("withinPrefixes", "no")]) sara
    (r2Object "acme_default_b1" "key:private/a.png") := by decide

/-- **No policy checks a prefix of an object key.** -/
theorem no_policy_checks_prefix :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.Allows (queryOf [("objectKey", .text text)]) ↔
          "key:uploads/user-123/".toList <+: text.toList :=
  Policy.no_policy_tests_prefix "objectKey" (by decide)

/-! ## Sign-in -/

/-! ### Rule 64: Users of an SSO email domain sign in through its provider (Computed fact) -/

/-!
The application works out `emailDomain`, the part of the user's email
address after `@`, and follows it to the domain's record: `ssoDomainUser`
is `yes` when that record names an enabled SSO connector. A policy cannot
ask whether an address ends with a domain
(`no_policy_checks_email_domain`). With the fact given, the dashboard is
allowed to such a user only by a grant of `signIn: sso`.
-/

example : (policy (.session "sara")).AllowsOperation (context "load" "dns") sara
    (.load (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation
    (context "load" "dns" [("signIn", "password")])
    sara (.load (dnsRecord "z1" "acme")) := by decide
example : ¬ (policy (.session "sara")).AllowsOperation
    (context "load" "dns" [("signIn", "passkey")])
    sara (.load (dnsRecord "z1" "acme")) := by decide
-- Dora's address is in another domain.
example : (policy (.session "dora")).AllowsOperation
    (context "load" "dns" [("signIn", "password")])
    (actor "dora") (.load (dnsRecord "z1" "acme")) := by decide

/-- **No policy checks the domain of an email address.** For every key and
every domain that is not empty, no policy allows exactly the texts that end
with the domain. -/
theorem no_policy_checks_email_domain (key : Key) {domain : List Char}
    (hdomain : domain ≠ []) :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.Allows (queryOf [(key, .text text)]) ↔ domain <:+ text.toList := by
  intro ⟨policy, hexact⟩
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

/-! ### Rule 65: An SSO domain is enabled on one account at a time (Covered) -/

/-!
The domain is a record of its own. It names the connector enabled for it,
if any; the application follows the link from the connector to its domain
and writes it as `domainConnector`. One exclusion with the star refuses
enabling another.
-/

-- `acme` has `acme.example` enabled; the domain's record names that connector.
example : (policy (.session "boris")).AllowsEntity (context "enableConnector" "ssoConnectors")
    (actor "boris") (connectorEntity "beta" "beta.example" "verified") := by decide
example : ¬ (policy (.session "boris")).AllowsEntity
    (context "enableConnector" "ssoConnectors") (actor "boris")
    (connectorEntity "beta" "acme.example" "verified" (some "acmeConnector")) := by decide

/-! ### Rule 66: An SSO connector is enabled only once its domain is verified (Covered) -/

example : (policy (.session "boris")).AllowsEntity (context "enableConnector" "ssoConnectors")
    (actor "boris") (connectorEntity "beta" "beta.example" "verified") := by decide
example : ¬ (policy (.session "boris")).AllowsEntity
    (context "enableConnector" "ssoConnectors")
    (actor "boris") (connectorEntity "beta" "beta.example" "pending") := by decide

end SenecaAccess.Coverage.Cloudflare
