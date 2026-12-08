import SenecaAccess.Coverage.Basic

/-!
# Coverage: a closed multi-tenant SaaS with guests

**What is modelled.** A business application in which users belong to
organisations. Each organisation is closed: it shares nothing with another.
A user is a member of at most one organisation, with a role there (`owner`,
`admin` or `member`), and may also be a guest of any number of other
organisations. A guest reaches only the projects or folders shared with
them there. Vendor support staff read an organisation's configuration only
under a support grant the organisation has made. An organisation's API
keys act for the person who created them, within the scopes of the key.
`docs/coverage/saas.md` states the reading taken and classes each rule.

**The world.** Two organisations, `acme` and `globex`. In `acme`: `alice`
(owner), `bob` (admin), `carol` (member, named on the private project
`secret`), `dave` as a guest who views the project `roadmap`, and `hana` as
a guest who views the folder `specs` of the project `wiki`. In `globex`:
`dave` (owner), with `bob` a guest who edits the project `launch` and
`carol` a guest who views it. `erin` holds only an invitation to `acme`, and
`ziv` a guest's access and an invitation. `frank` is the vendor's support
staff, under a support grant from `acme`. `gina` has left `acme` and holds
nothing. Some API keys of `acme`.

**The policy of an actor.** `policyOf` goes record by record through what
the actor holds (`Holdings`): a membership, a guest's access, a pending
invitation, a support grant. Each record gives the patterns of its kind,
with its own values written in, and from the fixed tables of the model
(roles, states, levels). Each of a person's patterns is put with the
sign-in its record requires (`Record.gate`), and every pattern names the
record's organisation (`inOrg`). A record may also take away
(`Record.takes`): a membership takes away accepting a member's role
anywhere, and a suspended membership takes away all of its organisation.
The parts are merged, and what nobody may do (`everywhere`) and what the
records take away are excluded around the whole. An API key's policy is
what its scopes, apart from what a key never does, and its creator's reach
both allow (`keyPolicy`). Nothing in the building looks at the entity
checked, compares two values, counts or reads a clock.

**The facts.** The context gives `cmd`, `name`, and the facts the
application works out (`inForce`). The actor gives `actor`, `signIn`,
`twoFactor` and `emailVerified`, or for a key `key` and `keyState`. The
entity gives the organisation's stored settings first (`org`, `orgSso`,
`orgTwoFactor`, `orgStanding`, `orgGuests`), then the facts stored on its
project (`visibility`, `archived`) and one fact `under_<folder>: yes` for
each folder it is under, then its own fields.

**How to read the file.** The building comes first, then the theorems of
the closed boundary and of what the application works out, then the world,
then one section for each rule of `docs/coverage/saas.md`, in number order.
Every `example` is proved by `decide`, so the build fails if an answer is
wrong.
-/

set_option maxRecDepth 8192

namespace SenecaAccess.Coverage.Saas

open Patrun

/-! ## The records an actor holds -/

/-- The role of a member in their organisation. -/
inductive Role where
  /-- Holds the organisation: billing, support access, deleting it. -/
  | owner
  /-- Runs the organisation: settings, people, keys, the audit log. -/
  | admin
  /-- Works in the organisation's projects. -/
  | member

/-- Whether a membership is in force. -/
inductive MemberState where
  /-- The member works as their role allows. -/
  | active
  /-- The member reaches nothing. -/
  | suspended

/-- What a guest may do in what is shared with them. -/
inductive Level where
  /-- Read, and comment. -/
  | viewer
  /-- Also write documents and files. -/
  | editor

/-- What is shared with a guest: a project, or a folder with all under it. -/
inductive Target where
  /-- A project, by its id. -/
  | project (id : Value)
  /-- A folder, by the key of the fact `under_<folder>` that each entity
  under it carries. -/
  | folder (key : Key)

/-- What is shared with a guest, and at what level. -/
structure Share where
  /-- The project or folder shared. -/
  target : Target
  /-- What the guest may do in it. -/
  level : Level

/-- A record that gives an actor reach into one organisation. -/
inductive Record where
  /-- A membership: the organisation, the role, its state, and the private
  projects the member is named on. -/
  | member (org : Value) (role : Role) (state : MemberState) (privateProjects : List Value)
  /-- A guest's access: the organisation, and what is shared. -/
  | guest (org : Value) (shares : List Share)
  /-- A pending invitation addressed to the actor: the organisation and the
  invitation's id. -/
  | invited (org : Value) (invitation : Value)
  /-- A support grant the organisation has made to the vendor's support staff. -/
  | support (org : Value)

/-- The organisation a record is in. -/
def Record.org : Record → Value
  | .member org _ _ _ => org
  | .guest org _ => org
  | .invited org _ => org
  | .support org => org

/-- What an actor holds: their id, their email, and their records. -/
structure Holdings where
  /-- The id of the user, written where a field names them. -/
  user : Value
  /-- The address the user signs in with, written on invitations to them. -/
  email : Value
  /-- The records that give the user reach into organisations. -/
  records : List Record

/-! ## The patterns of the model -/

/-- Reading an entity of a kind. -/
def reading (name : Value) (rest : Pattern) : Pattern :=
  ("cmd", "load") :: ("name", name) :: rest

/-- A write of any command: only while the organisation is in good standing. -/
def writing (cmd name : Value) (rest : Pattern) : Pattern :=
  ("cmd", cmd) :: ("name", name) :: ("orgStanding", "good") :: rest

/-- A command that takes access away: removing, revoking, suspending,
leaving. It goes through whatever the organisation's standing. -/
def ending (cmd name : Value) (rest : Pattern) : Pattern :=
  ("cmd", cmd) :: ("name", name) :: rest

/-- Saving an entity: a write that leaves its organisation, and its place in
the organisation, unchanged. -/
def saving (name : Value) (rest : Pattern) : Pattern :=
  writing "save" name (("orgChanged", "no") :: ("placeChanged", "no") :: rest)

/-- The kinds of entity a project holds, the project included. -/
def contentKinds : List Value := ["project", "document", "file", "comment"]

/-- A scope while its project is not archived. -/
def live (scope : Pattern) : Pattern := ("archived", "no") :: scope

/-- Reading the content in a scope, and commenting on it: writing and
deleting one's own comments while the project is not archived. `scope` says
which content: `visibility: open`, a private project, a shared project, or a
folder. -/
def readContent (scope : Pattern) (user : Value) : Permission :=
  contentKinds.map (fun kind => reading kind scope) ++
  [ saving "comment" (("author", user) :: live scope),
    writing "remove" "comment" (("author", user) :: live scope) ]

/-- Also writing and deleting the documents and files in a scope, while
the project is not archived. -/
def editContent (scope : Pattern) (user : Value) : Permission :=
  readContent scope user ++
  (["document", "file"] : List Value).flatMap fun kind =>
    [saving kind (live scope), writing "remove" kind (live scope)]

/-- A member's content in a scope: editing it, and saving a project in it
that is not archived. With `openScope`, this is also creating a project,
which is created open. -/
def memberContent (scope : Pattern) (user : Value) : Permission :=
  editContent scope user ++ [saving "project" (live scope)]

/-- What an owner or an admin does to the projects they reach: change the
visibility, archive and unarchive, delete, copy within the organisation,
share, name people on it, and remove its comments. A comment is content, so
its removal asks for a project that is not archived, as every write of
content does. -/
def manageContent (org : Value) (scope : Pattern) : Permission :=
  [ writing "setVisibility" "project" scope,
    writing "archive" "project" scope,
    writing "unarchive" "project" scope,
    writing "remove" "project" scope,
    writing "copy" "project" (("targetOrg", org) :: scope),
    saving "share" scope,
    ending "remove" "share" scope,
    saving "projectMember" scope,
    ending "remove" "projectMember" scope,
    writing "remove" "comment" (live scope) ]

/-- The roles a role may offer to a new member. -/
def offers : Role → List Value
  | .owner => ["owner", "admin", "member"]
  | .admin => ["admin", "member"]
  | .member => []

/-- The roles of the memberships a role may remove, suspend and reinstate. -/
def removes : Role → List Value
  | .owner => ["owner", "admin", "member", "guest"]
  | .admin => ["admin", "member", "guest"]
  | .member => []

/-- The roles a role may change a membership from, and to. No row has
`guest`, and none is above the role's own. -/
def changes : Role → List Value
  | .owner => ["owner", "admin", "member"]
  | .admin => ["admin", "member"]
  | .member => []

/-- Whether a role manages: owners and admins. -/
def Role.manages : Role → Bool
  | .owner => true
  | .admin => true
  | .member => false

/-- A member's patterns in a scope, with the manager's for a role that manages. -/
def inScope (org user : Value) (role : Role) (scope : Pattern) : Permission :=
  memberContent scope user ++
    match role.manages with
    | true => manageContent org scope
    | false => []

/-- What every member may do, whatever their role. -/
def everyMember (user : Value) : Permission :=
  [ reading "organisation" [],
    reading "membership" [],
    ending "remove" "membership" [("user", user), ("lastOwner", "no")] ]

/-- What a role may do in the organisation as a whole, by the tables. -/
def roleTable (user : Value) (role : Role) : Permission :=
  (match role.manages with
    | true =>
      [ reading "settings" [],
        saving "settings" [],
        reading "audit" [],
        reading "invitation" [],
        ending "revoke" "invitation" [("state", "pending")],
        saving "invitation" [("state", "pending"), ("role", "guest"), ("orgGuests", "allowed")],
        reading "share" [],
        reading "apikey" [],
        saving "apikey" [("creator", user), ("keyState", "active")],
        ending "revoke" "apikey" [] ]
    | false => []) ++
  (offers role).map (fun offered =>
    saving "invitation" [("state", "pending"), ("role", offered), ("inviteeInDomain", "yes")]) ++
  (removes role).flatMap (fun held =>
    [ ending "remove" "membership" [("role", held), ("lastOwner", "no")],
      ending "suspend" "membership" [("role", held), ("lastOwner", "no")],
      writing "reinstate" "membership" [("role", held)] ]) ++
  (changes role).flatMap (fun before => (changes role).map fun after =>
    writing "setRole" "membership" [("role", before), ("newRole", after), ("lastOwner", "no")])

/-- What an owner alone may do. Billing is saved whatever the standing, so
that a lapsed payment can be put right. -/
def ownerOnly : Role → Permission
  | .owner =>
    [ writing "remove" "organisation" [],
      reading "billing" [],
      [("cmd", "save"), ("name", "billing"), ("orgChanged", "no"), ("placeChanged", "no")],
      reading "supportGrant" [],
      saving "supportGrant" [],
      ending "remove" "supportGrant" [] ]
  | _ => []

/-- The scope of the open projects. -/
def openScope : Pattern := [("visibility", "open")]

/-- The scope of a private project a member is named on. -/
def privateScope (project : Value) : Pattern :=
  [("project", project), ("visibility", "private")]

/-- A membership: while active, the role's patterns, and its patterns in
each private project the member is named on. While suspended, nothing; and
the suspension takes away (`Record.takes`). -/
def memberPolicy (org user : Value) (role : Role) (state : MemberState)
    (privateProjects : List Value) : Policy :=
  match state with
  | .active =>
    .grant (everyMember user ++ inScope org user role openScope ++ roleTable user role ++
      ownerOnly role ++ privateProjects.flatMap fun project =>
        inScope org user role (privateScope project))
  | .suspended => .grant []

/-- The scope of a target shared with a guest. -/
def Target.scope : Target → Pattern
  | .project id => [("project", id)]
  | .folder key => [(key, "yes")]

/-- A guest's access: the patterns of each share, while the access is in
force and the organisation admits guests; and leaving. -/
def guestPolicy (user : Value) (shares : List Share) : Policy :=
  .grant ((ending "remove" "membership" [("user", user), ("role", "guest")] ::
    shares.flatMap fun share =>
      match share.level with
      | .viewer => readContent share.target.scope user
      | .editor => editContent share.target.scope user).map
    fun pattern => ("guestCurrent", "yes") :: ("orgGuests", "allowed") :: pattern)

/-- The pattern of accepting one invitation, offering one role, from a
verified address. -/
def accepting (email invitation role : Value) : Pattern :=
  writing "accept" "invitation" [("id", invitation), ("invitee", email), ("state", "pending"),
    ("role", role), ("invitationCurrent", "yes"), ("emailVerified", "yes")]

/--
A pending invitation addressed to the actor. A member's role needs a free
seat; a guest's needs the organisation to admit guests. A membership the
actor holds anywhere takes away the member's roles (`Record.takes`).
-/
def invitedPolicy (email invitation : Value) : Policy :=
  .grant (((["owner", "admin", "member"] : List Value).map fun role =>
      accepting email invitation role ++ ([("seatFree", "yes")] : Pattern)) ++
    [ accepting email invitation "guest" ++ ([("orgGuests", "allowed")] : Pattern),
      reading "invitation" [("id", invitation), ("invitee", email)] ])

/-- What support staff read: the organisation's configuration, and not its
content, audit log, keys or billing. -/
def supportKinds : List Value := ["organisation", "settings", "membership", "invitation", "share"]

/-- A support grant: reading the configuration, while the grant is in force. -/
def supportPolicy : Policy :=
  .grant (supportKinds.map fun kind => reading kind [("supportCurrent", "yes")])

/-- The patterns a record gives, before sign-in and its organisation. -/
def Record.body (user email : Value) : Record → Policy
  | .member org role state privateProjects => memberPolicy org user role state privateProjects
  | .guest _ shares => guestPolicy user shares
  | .invited _ invitation => invitedPolicy email invitation
  | .support _ => supportPolicy

/--
What a record takes away, from the actor's whole reach. A membership, in
any organisation, takes away accepting a member's role anywhere: a user is
a member of one organisation. A suspended membership also takes away all of
its organisation, whatever other record the actor holds there.
-/
def Record.takes : Record → Permission
  | .member org _ state _ =>
    (((["owner", "admin", "member"] : List Value).map fun role =>
      [("cmd", "accept"), ("name", "invitation"), ("role", role)]) : Permission) ++
    match state with
    | .active => []
    | .suspended => [[("org", org)]]
  | _ => []

/-- Single sign-on: not required by the organisation, or used. -/
def ssoGate : Permission := [[("orgSso", "optional")], [("signIn", "sso")]]

/-- Two-factor: not required by the organisation, or used. -/
def twoFactorGate : Permission := [[("orgTwoFactor", "optional")], [("twoFactor", "yes")]]

/-- The sign-in a record requires: single sign-on and two-factor of a
member, two-factor of anyone else. Each pattern asks for the safe value, so
a missing or unknown one refuses. -/
def Record.gate : Record → Permission
  | .member .. => Permission.both ssoGate twoFactorGate
  | _ => twoFactorGate

/-! ## Building the policy -/

/-- The pairs every pattern of a record in an organisation has: the
organisation, and the address allow-list passed. -/
def stamp (org : Value) (pattern : Pattern) : Pattern :=
  ("org", org) :: ("addressAllowed", "yes") :: pattern

/-- A policy put inside one organisation: every pattern it grants is
stamped with the organisation. Its exclusions are its own, and unchanged. -/
def inOrg (org : Value) : Policy → Policy
  | .grant permission => .grant (permission.map (stamp org))
  | .union first second => .union (inOrg org first) (inOrg org second)
  | .excluding base excluded => .excluding (inOrg org base) excluded

/-- A policy whose every grant is put with conditions: each pattern with
each pattern of `conditions` (`Permission.both`). -/
def gated (conditions : Permission) : Policy → Policy
  | .grant permission => .grant (Permission.both permission conditions)
  | .union first second => .union (gated conditions first) (gated conditions second)
  | .excluding base excluded => .excluding (gated conditions base) excluded

/-- A record's part, before its organisation: with its sign-in for a
person (`true`), without it for the reach of a key's creator (`false`). -/
def Record.inner (signIn : Bool) (user email : Value) (record : Record) : Policy :=
  match signIn with
  | true => gated record.gate (record.body user email)
  | false => record.body user email

/-- What nobody may do, whatever they hold: read a key's secret. -/
def everywhere : Permission := [[("part", "secret")]]

/--
The reach of an actor's records. Each record gives its patterns, with or
without sign-in, in its own organisation. The parts are merged, and
`everywhere`, with what each record takes away, is excluded from the whole.
-/
def reach (signIn : Bool) (holdings : Holdings) : Policy :=
  (Policy.merge (holdings.records.map fun record =>
    inOrg record.org (record.inner signIn holdings.user holdings.email))).excluding
    (everywhere ++ holdings.records.flatMap Record.takes)

/-- **The policy of a person**: their reach, with sign-in. -/
def policyOf (holdings : Holdings) : Policy := reach true holdings

/-- What an API key's scope lets it do. -/
inductive Scope where
  /-- Read. -/
  | read
  /-- Save and remove. -/
  | write

/-- The patterns of a scope. -/
def Scope.permission : Scope → Permission
  | .read => [[("cmd", "load")]]
  | .write => [[("cmd", "save")], [("cmd", "remove")]]

/-- What a key never changes: the organisation, its people, its keys, its
settings, its support access, its billing, its audit log. -/
def keyNever : Permission :=
  (["organisation", "settings", "membership", "invitation", "share", "projectMember", "apikey",
    "supportGrant", "billing", "audit"] : List Value).flatMap fun kind =>
      [[("cmd", "save"), ("name", kind)], [("cmd", "remove"), ("name", kind)]]

/-- An API key of an organisation, with its scopes. -/
structure ApiKey where
  /-- The organisation the key belongs to. -/
  org : Value
  /-- What the key was given. -/
  scopes : List Scope

/--
**The policy of an API key.** What the key's scopes, in its organisation,
apart from `keyNever`, and its creator's reach both allow (`Policy.both`).
The key must be active (`keyState`, stored on the key) and in force
(`keyCurrent`). A key is its own credential, and its creator's reach is
taken without sign-in.
-/
def keyPolicy (key : ApiKey) (creator : Holdings) : Policy :=
  Policy.both
    (inOrg key.org ((Policy.grant ((key.scopes.flatMap Scope.permission).map fun pattern =>
      ("keyState", "active") :: ("keyCurrent", "yes") :: pattern)).excluding keyNever))
    (reach false creator)

/-! ## The closed boundary, for every actor -/

/-- Every pattern a policy put in an organisation grants names that
organisation. -/
theorem org_mem_of_mem_grants_inOrg {org : Value} {body : Policy} {pattern : Pattern}
    (hmem : pattern ∈ (inOrg org body).grants) : ("org", org) ∈ pattern := by
  induction body with
  | grant permission =>
    obtain ⟨source, _, rfl⟩ := List.mem_map.mp hmem
    exact List.mem_cons_self
  | union first second ihFirst ihSecond =>
    exact (List.mem_append.mp hmem).elim ihFirst ihSecond
  | excluding base excluded ih => exact ih hmem

/-- What a policy put in an organisation allows is in that organisation,
unless the organisation's id is the star. -/
theorem org_eq_of_allows_inOrg {org : Value} {body : Policy} {query : Query}
    (h : (inOrg org body).Allows query) (hstar : org ≠ star) :
    query "org" = some org := by
  obtain ⟨pattern, hmem, hmatch⟩ := h.permits_grants
  obtain ⟨value, hget, hor⟩ := hmatch _ (org_mem_of_mem_grants_inOrg hmem)
  rcases hor with hor | hor
  · exact absurd hor hstar
  · rw [hget, ← hor]

/--
**Nothing outside the actor's organisations.** For every actor, with or
without sign-in, and every query: if the reach built for the actor allows
the query, then the query's `org` is the organisation of a record the actor
holds. The one condition is that no organisation's id is the text `*`,
which a pattern reads as the star.
-/
theorem org_of_allows_reach {signIn : Bool} {holdings : Holdings} {query : Query}
    (hstar : ∀ record ∈ holdings.records, record.org ≠ star)
    (h : (reach signIn holdings).Allows query) :
    ∃ record ∈ holdings.records, query "org" = some record.org := by
  obtain ⟨part, hpart, hallows⟩ := Policy.allows_merge.mp h.1
  obtain ⟨record, hrecord, rfl⟩ := List.mem_map.mp hpart
  exact ⟨record, hrecord, org_eq_of_allows_inOrg hallows (hstar record hrecord)⟩

/--
**The closed boundary, for an entity.** For every actor, with or without
sign-in, and every context, actor query and entity in which neither the
context nor the actor query gives a value for `org`: if the reach built for
the actor allows the entity, then the entity's `org` is the organisation of
a record the actor holds.
-/
theorem entity_org_of_allowsEntity {signIn : Bool} {holdings : Holdings}
    {context actor entity : Query}
    (hstar : ∀ record ∈ holdings.records, record.org ≠ star)
    (hcontext : context "org" = none) (hactor : actor "org" = none)
    (h : (reach signIn holdings).AllowsEntity context actor entity) :
    ∃ record ∈ holdings.records, entity "org" = some record.org := by
  obtain ⟨record, hrecord, hget⟩ := org_of_allows_reach hstar h
  refine ⟨record, hrecord, ?_⟩
  rw [gather_apply, hcontext, hactor] at hget
  exact hget

/--
**Nothing leaves the actor's organisations by an update.** Under the same
conditions, both the entity as stored and the entity as written are in
organisations the actor holds a record in. Which of them, the rule cannot
say: see rule 3.
-/
theorem update_orgs_of_allowsOperation {signIn : Bool} {holdings : Holdings}
    {context actor stored updated : Query}
    (hstar : ∀ record ∈ holdings.records, record.org ≠ star)
    (hcontext : context "org" = none) (hactor : actor "org" = none)
    (h : (reach signIn holdings).AllowsOperation context actor (.update stored updated)) :
    (∃ record ∈ holdings.records, stored "org" = some record.org) ∧
      ∃ record ∈ holdings.records, updated "org" = some record.org :=
  ⟨entity_org_of_allowsEntity hstar hcontext hactor h.1,
    entity_org_of_allowsEntity hstar hcontext hactor h.2⟩

/--
**A record elsewhere adds nothing.** For every actor, with or without
sign-in, and every query whose `org` is a given organisation: if the reach
built from all the actor's records allows the query, so does the reach
built from their records in that organisation alone. So a membership in one
organisation gives nothing in another, and a member who is a guest
elsewhere has there at most a guest's reach. The converse does not hold,
and is not wanted: a membership elsewhere takes away a member's invitation
here (rule 20).
-/
theorem allows_records_in_of_allows_reach {signIn : Bool} {holdings : Holdings}
    {query : Query} {org : Value}
    (hstar : ∀ record ∈ holdings.records, record.org ≠ star)
    (horg : query "org" = some org)
    (h : (reach signIn holdings).Allows query) :
    (reach signIn { holdings with
      records := holdings.records.filter fun record => decide (record.org = org) }).Allows
      query := by
  obtain ⟨hbase, hclear⟩ := h
  obtain ⟨part, hpart, hallows⟩ := Policy.allows_merge.mp hbase
  obtain ⟨record, hrecord, rfl⟩ := List.mem_map.mp hpart
  have hsame := org_eq_of_allows_inOrg hallows (hstar record hrecord)
  rw [horg] at hsame
  refine ⟨Policy.allows_merge.mpr ⟨_, List.mem_map.mpr ⟨record,
    List.mem_filter.mpr ⟨hrecord, decide_eq_true (Option.some.inj hsame).symm⟩, rfl⟩,
    hallows⟩, fun hfiltered => hclear (hfiltered.mono ?_)⟩
  intro pattern hmem
  rcases List.mem_append.mp hmem with hevery | htakes
  · exact List.mem_append.mpr (.inl hevery)
  · obtain ⟨source, hsource, hin⟩ := List.mem_flatMap.mp htakes
    exact List.mem_append.mpr
      (.inr (List.mem_flatMap.mpr ⟨source, (List.mem_filter.mp hsource).1, hin⟩))

/--
**An API key stays in its organisation, and inside its creator's reach.**
Under the same conditions, if a key's policy allows an entity, the entity
is in the key's organisation, and in an organisation its creator holds a
record in.
-/
theorem entity_org_of_allowsEntity_key {key : ApiKey} {creator : Holdings}
    {context actor entity : Query}
    (hkey : key.org ≠ star) (hstar : ∀ record ∈ creator.records, record.org ≠ star)
    (hcontext : context "org" = none) (hactor : actor "org" = none)
    (h : (keyPolicy key creator).AllowsEntity context actor entity) :
    entity "org" = some key.org ∧
      ∃ record ∈ creator.records, entity "org" = some record.org := by
  obtain ⟨hscopes, hcreator⟩ := Policy.allowsEntity_both_iff.mp h
  have hget := org_eq_of_allows_inOrg hscopes hkey
  rw [gather_apply, hcontext, hactor] at hget
  exact ⟨hget, entity_org_of_allowsEntity hstar hcontext hactor hcreator⟩

/-! ## What the application works out -/

/--
**No policy reads the clock.** No policy allows exactly the queries in
which the time `now` is before the time `expiresAt`, each a number. So the
expiry of an invitation, a guest's access, a support grant or a key is
worked out by the application. Writing the times another way does not help
(`Policy.no_policy_orders_two_keys`).
-/
theorem no_policy_checks_expiry :
    ¬ ∃ policy : Policy, ∀ now expiresAt : Nat,
        policy.Allows (queryOf [("now", .number now), ("expiresAt", .number expiresAt)]) ↔
          now < expiresAt :=
  Policy.no_policy_orders_two_numbers (by decide)

/--
**No policy checks a seat limit.** No policy allows exactly the queries in
which the seats used are fewer than the seats bought, each a number. And no
fact stored on one entity holds the seats used: that is a count of
memberships.
-/
theorem no_policy_checks_seats :
    ¬ ∃ policy : Policy, ∀ used bought : Nat,
        policy.Allows (queryOf [("seatsUsed", .number used), ("seatsBought", .number bought)]) ↔
          used < bought :=
  Policy.no_policy_orders_two_numbers (by decide)

/--
**No email domain.** No policy allows exactly the invitations whose
`invitee` ends with given text, such as `@acme.com`, unless the text is
empty. So an organisation's limit on the domain of invitees is worked out
by the application (`Policy.no_policy_tests_property`).
-/
theorem no_policy_tests_email_domain {domain : List Char} (hdomain : domain ≠ []) :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.Allows (queryOf [("invitee", .text text)]) ↔ domain <:+ text.toList := by
  intro ⟨policy, hexact⟩
  -- the property that the policy would decide, of every value
  let holds : Value → Prop := fun value =>
    match value with
    | .text text => domain <:+ text.toList
    | other => policy.Allows (queryOf [("invitee", other)])
  refine Policy.no_policy_tests_property "invitee" holds ?_ ?_ ⟨policy, fun value => ?_⟩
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
    obtain ⟨head, rest, rfl⟩ := List.exists_cons_of_ne_nil hdomain
    refine ⟨.text (String.ofList (List.replicate
      ((values.map textLength).sum + 1)
      (if head = 'a' then 'b' else 'a'))),
      Policy.not_mem_of_longer ?_, ?_⟩
    · simp only [textLength, String.toList_ofList, List.length_replicate]
      omega
    · show ¬ (head :: rest) <:+ (String.ofList _).toList
      simp only [String.toList_ofList]
      intro hsuffix
      have hhead := List.eq_of_mem_replicate (hsuffix.subset List.mem_cons_self)
      by_cases ha : head = 'a'
      · rw [ite_eq_left ha, ha] at hhead
        exact absurd hhead (by decide)
      · rw [ite_eq_right ha] at hhead
        exact ha hhead
  · cases value with
    | text text => exact hexact text
    | number number => exact Iff.rfl
    | boolean boolean => exact Iff.rfl

/--
**No address range.** No policy allows exactly the requests whose
`address` starts with `10.`, the text of a network range. So an allow-list
of addresses is worked out by the application (`Policy.no_policy_tests_prefix`).
-/
theorem no_policy_tests_address_range :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.Allows (queryOf [("address", .text text)]) ↔ "10.".toList <+: text.toList :=
  Policy.no_policy_tests_prefix "address" (by decide)

/-! ## The world -/

/-- The settings of an organisation, stored on it and passed with every
entity of it: single sign-on, two-factor, standing, and guests. -/
def orgFacts (org sso twoFactor standing guests : Value) : List (Key × Value) :=
  [("org", org), ("orgSso", sso), ("orgTwoFactor", twoFactor), ("orgStanding", standing),
    ("orgGuests", guests)]

/-- An entity of `acme`, from its fields: no sign-in required, in good
standing, guests admitted. The stored settings come first, so that a field
of the same name on the entity does not take their place. -/
def inAcme (fields : List (Key × Value)) : Query :=
  queryOf (orgFacts "acme" "optional" "optional" "good" "allowed" ++ fields)

/-- An entity of `acme` as it would be with the settings given. -/
def inAcmeWith (sso twoFactor standing guests : Value) (fields : List (Key × Value)) : Query :=
  queryOf (orgFacts "acme" sso twoFactor standing guests ++ fields)

/-- An entity of `globex`, as for `acme`. -/
def inGlobex (fields : List (Key × Value)) : Query :=
  queryOf (orgFacts "globex" "optional" "optional" "good" "allowed" ++ fields)

/--
What the application works out for each check, as it stands for most of
the examples: the address is allowed, the update changes neither the
organisation nor the place in it, the membership is not the last owner's, a
seat is free, the invitee's domain is allowed, and the invitation, the
guest's access, the support grant and the key are in force. An example that
needs another answer gives it first, and the first value of a key is the
one taken.
-/
def inForce : List (Key × Value) :=
  [("addressAllowed", "yes"), ("orgChanged", "no"), ("placeChanged", "no"), ("lastOwner", "no"),
    ("seatFree", "yes"), ("inviteeInDomain", "yes"), ("invitationCurrent", "yes"),
    ("guestCurrent", "yes"), ("supportCurrent", "yes"), ("keyCurrent", "yes")]

/-- The context of a message: the command, the kind of entity, any facts
given for the example, and the facts in force. -/
def context (cmd name : Value) (facts : List (Key × Value) := []) : Query :=
  queryOf ([("cmd", cmd), ("name", name)] ++ facts ++ inForce)

/-- A person signed in: how (`sso` or `password`), whether with two-factor,
and what is stored on the user, such as a verified address. -/
def person (user signIn twoFactor : Value) (stored : List (Key × Value)) : Query :=
  queryOf ([("actor", user), ("signIn", signIn), ("twoFactor", twoFactor)] ++ stored)

/-- A request made with an API key, and the key's stored state. -/
def keyActor (key state : Value) : Query :=
  queryOf [("key", key), ("keyState", state)]

/-- The ids of a list of entities, to compare lists. -/
def ids (entities : List Query) : List (Option Value) :=
  entities.map (· "id")

/-! ### Who holds what -/

/-- `alice`, the owner of `acme`. -/
def alice : Holdings := ⟨"alice", "alice@acme.com", [.member "acme" .owner .active []]⟩

/-- `bob`, an admin of `acme`, and a guest who edits `launch` in `globex`. -/
def bob : Holdings :=
  ⟨"bob", "bob@acme.com",
    [.member "acme" .admin .active [], .guest "globex" [⟨.project "launch", .editor⟩]]⟩

/-- `carol`, a member of `acme` named on its private project `secret`, and a
guest who views `launch` in `globex`. -/
def carol : Holdings :=
  ⟨"carol", "carol@acme.com",
    [.member "acme" .member .active ["secret"],
      .guest "globex" [⟨.project "launch", .viewer⟩]]⟩

/-- `carol` named on `wiki` as well, as if it were private. -/
def carolOnWiki : Holdings :=
  ⟨"carol", "carol@acme.com", [.member "acme" .member .active ["secret", "wiki"]]⟩

/-- `carol` with her membership of `acme` suspended, holding as well a
guest's access to `roadmap` and a guest's invitation to `acme`. -/
def carolSuspended : Holdings :=
  ⟨"carol", "carol@acme.com",
    [.member "acme" .member .suspended ["secret"],
      .guest "acme" [⟨.project "roadmap", .viewer⟩], .invited "acme" "inv5"]⟩

/-- `dave`, the owner of `globex`, a guest who views `roadmap` in `acme`, and
invited to `acme` twice: as a member (`inv2`) and as a guest (`inv3`). -/
def dave : Holdings :=
  ⟨"dave", "dave@globex.com",
    [.member "globex" .owner .active [], .guest "acme" [⟨.project "roadmap", .viewer⟩],
      .invited "acme" "inv2", .invited "acme" "inv3"]⟩

/-- `hana`, a guest of `acme` who views the folder `specs`. -/
def hana : Holdings :=
  ⟨"hana", "hana@example.com", [.guest "acme" [⟨.folder "under_specs", .viewer⟩]]⟩

/-- `erin`, who holds only an invitation to `acme`. -/
def erin : Holdings := ⟨"erin", "erin@example.com", [.invited "acme" "inv1"]⟩

/-- `ziv`, a guest of `acme` with no organisation of his own, invited to be
an admin of it. -/
def ziv : Holdings :=
  ⟨"ziv", "ziv@example.com", [.guest "acme" [⟨.project "roadmap", .viewer⟩],
    .invited "acme" "inv7"]⟩

/-- `frank`, the vendor's support staff, under a support grant from `acme`. -/
def frank : Holdings := ⟨"frank", "frank@vendor.com", [.support "acme"]⟩

/-- `gina`, who has left `acme` and holds nothing. -/
def gina : Holdings := ⟨"gina", "gina@acme.com", []⟩

/-- A key of `acme`, to read. -/
def readKey : ApiKey := ⟨"acme", [.read]⟩

/-- A key of `acme`, to read and write. -/
def writeKey : ApiKey := ⟨"acme", [.read, .write]⟩

/-! ### How each signs in -/

/-- `alice`, through single sign-on with two-factor. -/
def aliceIn := person "alice" "sso" "yes" [("emailVerified", "yes")]
/-- `bob`, through single sign-on with two-factor. -/
def bobIn := person "bob" "sso" "yes" [("emailVerified", "yes")]
/-- `carol`, through single sign-on with two-factor. -/
def carolIn := person "carol" "sso" "yes" [("emailVerified", "yes")]
/-- `dave`, with a password and two-factor. -/
def daveIn := person "dave" "password" "yes" [("emailVerified", "yes")]
/-- `hana`, with a password and two-factor. -/
def hanaIn := person "hana" "password" "yes" [("emailVerified", "yes")]
/-- `erin`, with a password and two-factor. -/
def erinIn := person "erin" "password" "yes" [("emailVerified", "yes")]
/-- `ziv`, with a password and two-factor. -/
def zivIn := person "ziv" "password" "yes" [("emailVerified", "yes")]
/-- `frank`, with a password and two-factor. -/
def frankIn := person "frank" "password" "yes" [("emailVerified", "yes")]

/-! ### The entities -/

/-- The organisation `acme` itself. -/
def acmeProfile := inAcme [("id", "acme")]
/-- The settings of `acme`. -/
def acmeSettings := inAcme [("id", "acme-settings")]
/-- The billing details of `acme`. -/
def acmeBilling := inAcme [("id", "acme-billing")]
/-- `alice`'s membership of `acme`. -/
def aliceMembership := inAcme [("id", "m1"), ("user", "alice"), ("role", "owner")]
/-- `bob`'s membership of `acme`. -/
def bobMembership := inAcme [("id", "m2"), ("user", "bob"), ("role", "admin")]
/-- `carol`'s membership of `acme`. -/
def carolMembership := inAcme [("id", "m3"), ("user", "carol"), ("role", "member")]
/-- `dave`'s guest membership of `acme`. -/
def daveMembership := inAcme [("id", "m4"), ("user", "dave"), ("role", "guest")]
/-- A project of `acme`: its id is also its `project`. -/
def acmeProject (id visibility archived : Value) : Query := inAcme
  [("id", id), ("project", id), ("visibility", visibility), ("archived", archived)]
/-- The open project `roadmap`. -/
def roadmap := acmeProject "roadmap" "open" "no"
/-- `roadmap` renamed. -/
def roadmapRenamed := inAcme [("id", "roadmap"), ("project", "roadmap"), ("visibility", "open"),
  ("archived", "no"), ("title", "Roadmap 2027")]
/-- `roadmap` archived. -/
def roadmapArchived := acmeProject "roadmap" "open" "yes"
/-- The private project `secret`. -/
def secret := acmeProject "secret" "private" "no"
/-- `secret` made open by a save. -/
def secretOpened := acmeProject "secret" "open" "no"
/-- The open project `wiki`. -/
def wiki := acmeProject "wiki" "open" "no"
/-- `wiki` made private by a save. -/
def wikiHidden := acmeProject "wiki" "private" "no"
/-- A new project `p9`, open. -/
def newOpen := acmeProject "p9" "open" "no"
/-- A new project `p9`, private. -/
def newPrivate := acmeProject "p9" "private" "no"
/-- Content of `acme` in a project, with the project's stored facts. -/
def acmeContent (project visibility archived : Value) (fields : List (Key × Value)) : Query :=
  inAcme ([("project", project), ("visibility", visibility), ("archived", archived)] ++ fields)
/-- A document in `roadmap`. -/
def roadmapDoc := acmeContent "roadmap" "open" "no" [("id", "d1")]
/-- The same document with its text changed. -/
def roadmapDocEdited := acmeContent "roadmap" "open" "no" [("id", "d1"), ("text", "v2")]
/-- A document in `roadmap` while it is archived. -/
def archivedDoc := acmeContent "roadmap" "open" "yes" [("id", "d1")]
/-- A file in `roadmap`. -/
def roadmapFile := acmeContent "roadmap" "open" "no" [("id", "f1")]
/-- A document in `wiki`, in no folder. -/
def wikiDoc := acmeContent "wiki" "open" "no" [("id", "d3")]
/-- A document in the folder `specs` of `wiki`. -/
def specsDoc := acmeContent "wiki" "open" "no" [("id", "d20"), ("under_specs", "yes")]
/-- A document in `specs/api/v2`, three folders down. -/
def deepDoc := acmeContent "wiki" "open" "no"
  [("id", "d21"), ("under_specs", "yes"), ("under_api", "yes"), ("under_v2", "yes")]
/-- A document in `designs`, a folder beside `specs`. -/
def designsDoc := acmeContent "wiki" "open" "no" [("id", "d22"), ("under_designs", "yes")]
/-- A document in `secret`. -/
def secretDoc := acmeContent "secret" "private" "no" [("id", "d2")]
/-- The document of `secret` written as if it were in `roadmap`. -/
def secretDocMoved := acmeContent "roadmap" "open" "no" [("id", "d2")]
/-- `carol`'s comment in `roadmap`. -/
def carolComment := acmeContent "roadmap" "open" "no" [("id", "c1"), ("author", "carol")]
/-- `carol`'s comment in `roadmap` while it is archived. -/
def archivedComment := acmeContent "roadmap" "open" "yes" [("id", "c1"), ("author", "carol")]
/-- `bob`'s comment in `roadmap`. -/
def bobComment := acmeContent "roadmap" "open" "no" [("id", "c2"), ("author", "bob")]
/-- `carol`'s comment in `secret`. -/
def secretComment := acmeContent "secret" "private" "no" [("id", "c9"), ("author", "carol")]
/-- An invitation to `acme`. -/
def invitation (id invitee role state : Value) : Query :=
  inAcme [("id", id), ("invitee", invitee), ("role", role), ("state", state)]
/-- The invitation of `erin` to `acme` as a member, pending. -/
def erinInvitation := invitation "inv1" "erin@example.com" "member" "pending"
/-- The same invitation, accepted. -/
def erinAccepted := invitation "inv1" "erin@example.com" "member" "accepted"
/-- The same invitation, revoked. -/
def erinRevoked := invitation "inv1" "erin@example.com" "member" "revoked"
/-- The invitation of `dave` to `acme` as a member. -/
def daveAsMember := invitation "inv2" "dave@globex.com" "member" "pending"
/-- The invitation of `dave` to `acme` as a guest. -/
def daveAsGuest := invitation "inv3" "dave@globex.com" "guest" "pending"
/-- The invitation of `carol` to `acme` as a guest. -/
def carolAsGuest := invitation "inv5" "carol@acme.com" "guest" "pending"
/-- The invitation of `ziv` to `acme` as an admin. -/
def zivAsAdmin := invitation "inv7" "ziv@example.com" "admin" "pending"
/-- A new invitation to `acme`, offering the given role. -/
def newInvitation (role : Value) := invitation "inv9" "zoe@acme.com" role "pending"
/-- The share of `roadmap` with `dave`. -/
def roadmapShare := acmeContent "roadmap" "open" "no" [("id", "s1"), ("user", "dave")]
/-- A share of the folder `specs` of `wiki` with `hana`. -/
def specsShare := acmeContent "wiki" "open" "no"
  [("id", "s2"), ("user", "hana"), ("folder", "specs")]
/-- A share of the private project `secret`. -/
def secretShare := acmeContent "secret" "private" "no" [("id", "s9"), ("user", "zed")]
/-- `carol` named on `roadmap`. -/
def roadmapMember := acmeContent "roadmap" "open" "no" [("id", "pm1"), ("user", "carol")]
/-- `bob` named on `secret`. -/
def secretMember := acmeContent "secret" "private" "no" [("id", "pm2"), ("user", "bob")]
/-- An API key of `acme`, with its creator and stored state. -/
def keyRecord (id creator state : Value) : Query :=
  inAcme [("id", id), ("creator", creator), ("keyState", state)]
/-- `bob`'s key, active. -/
def bobKeyRecord := keyRecord "k1" "bob" "active"
/-- `bob`'s key, revoked. -/
def bobKeyRevoked := keyRecord "k1" "bob" "revoked"
/-- `alice`'s key, active. -/
def aliceKeyRecord := keyRecord "k2" "alice" "active"
/-- An entry of the audit log of `acme`. -/
def auditEntry := inAcme [("id", "a1")]
/-- The audit entry with its text changed. -/
def auditEntryEdited := inAcme [("id", "a1"), ("text", "changed")]
/-- The support grant of `acme`. -/
def acmeSupportGrant := inAcme [("id", "sg1")]
/-- `dave`'s membership of `globex`. -/
def globexOwner := inGlobex [("id", "m10"), ("user", "dave"), ("role", "owner")]
/-- Content of `globex` in a project, with the project's stored facts. -/
def globexContent (project visibility : Value) (fields : List (Key × Value)) : Query :=
  inGlobex ([("project", project), ("visibility", visibility), ("archived", "no")] ++ fields)
/-- The project `launch` of `globex`, private, and shared with guests. -/
def launch := globexContent "launch" "private" [("id", "launch")]
/-- `launch` made open by a save. -/
def launchOpened := globexContent "launch" "open" [("id", "launch")]
/-- A document in `launch`. -/
def launchDoc := globexContent "launch" "private" [("id", "d10")]
/-- The same document with its text changed. -/
def launchDocEdited := globexContent "launch" "private" [("id", "d10"), ("text", "v2")]
/-- A document in `plans`, an open project of `globex` shared with nobody. -/
def plansDoc := globexContent "plans" "open" [("id", "d11")]
/-- `carol`'s comment on `launch`. -/
def carolLaunchComment := globexContent "launch" "private" [("id", "c10"), ("author", "carol")]
/-- `bob`'s comment on `launch`. -/
def bobLaunchComment := globexContent "launch" "private" [("id", "c12"), ("author", "bob")]
/-- `carol`'s comment on `plans`. -/
def carolPlansComment := globexContent "plans" "open" [("id", "c11"), ("author", "carol")]
/-- The `roadmap` document of `acme`, written as if it were in `launch` of `globex`. -/
def roadmapDocMoved := globexContent "launch" "private" [("id", "d1")]

/-! ## The closed organisation -/

/-! ### Rule 1: Nothing of an organisation is reached without a record in it (Covered) -/

-- `alice` holds a record in `acme` alone. She reads `acme`, and nothing of `globex`.
example : (policyOf alice).AllowsOperation (context "load" "document") aliceIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "load" "document") aliceIn
    (.load plansDoc) := by decide
-- `erin` holds an invitation only. She reads none of the projects of `acme`.
example : ¬ (policyOf erin).AllowsOperation (context "load" "document") erinIn
    (.load roadmapDoc) := by decide
-- `gina` holds nothing, and reaches nothing.
example : ¬ (policyOf gina).AllowsOperation (context "load" "organisation")
    (person "gina" "sso" "yes" []) (.load acmeProfile) := by decide

/--
**The boundary for one actor of the world**, from `entity_org_of_allowsEntity`:
for every context and actor query that give no `org`, an entity the policy
of `alice` allows is in `acme`.
-/
theorem alice_reaches_only_acme {context actor entity : Query}
    (hcontext : context "org" = none) (hactor : actor "org" = none)
    (h : (policyOf alice).AllowsEntity context actor entity) :
    entity "org" = some "acme" := by
  obtain ⟨record, hrecord, hget⟩ :=
    entity_org_of_allowsEntity (by decide) hcontext hactor h
  simp only [alice, List.mem_singleton] at hrecord
  subst hrecord
  exact hget

/-! ### Rule 2: A member who is a guest elsewhere has there a guest's reach only (Covered) -/

-- `bob` is an admin of `acme`, and a guest who edits `launch` in `globex`.
example : (policyOf bob).AllowsOperation (context "load" "membership") bobIn
    (.load carolMembership) := by decide
example : (policyOf bob).AllowsOperation (context "save" "document") bobIn
    (.update launchDoc launchDocEdited) := by decide
-- In `globex` his role in `acme` counts for nothing: not the member list, not `plans`.
example : ¬ (policyOf bob).AllowsOperation (context "load" "membership") bobIn
    (.load globexOwner) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "load" "document") bobIn
    (.load plansDoc) := by decide

/-- For every query in `globex` that the policy of `bob` allows, the policy
of his guest record alone allows it (`allows_records_in_of_allows_reach`). -/
theorem bob_in_globex_is_a_guest {query : Query} (horg : query "org" = some "globex")
    (h : (policyOf bob).Allows query) :
    (policyOf ⟨"bob", "bob@acme.com",
      [.guest "globex" [⟨.project "launch", .editor⟩]]⟩).Allows query :=
  allows_records_in_of_allows_reach (by decide) horg h

/-! ### Rule 3: An update never moves an entity to another organisation (Computed fact)

The fact: `orgChanged`, `no` when the update writes the `org` that is
stored. Every save asks for it, so a save without it is refused. Which
fields an update changes is worked out by the application: an update is two
separate checks (`Policy.AllowsOperation.update_mix`), and the rule cannot
relate `org` as stored to `org` as written (`Policy.no_policy_relates_two_keys`).
-/

-- The rule itself cannot see the move: if the fact says `no`, `bob` moves a document of
-- `acme` into `launch` of `globex`, as he may write the one and leave behind the other.
example : (policyOf bob).AllowsOperation (context "save" "document") bobIn
    (.update roadmapDoc roadmapDocMoved) :=
  Policy.AllowsOperation.update_mix (by decide : (policyOf bob).AllowsOperation
      (context "save" "document") bobIn (.update roadmapDoc roadmapDocEdited))
    (by decide : (policyOf bob).AllowsOperation (context "save" "document") bobIn
      (.update launchDoc roadmapDocMoved))
-- Worked out, the fact refuses the move, and is asked for: a save without it is refused.
example : ¬ (policyOf bob).AllowsOperation (context "save" "document" [("orgChanged", "yes")])
    bobIn (.update roadmapDoc roadmapDocMoved) := by decide
example : ¬ (policyOf bob).AllowsOperation
    (queryOf [("cmd", "save"), ("name", "document"), ("addressAllowed", "yes"),
      ("placeChanged", "no"), ("guestCurrent", "yes")]) bobIn
    (.update roadmapDoc roadmapDocMoved) := by decide

/-! ### Rule 4: A manager copies a project they reach, only within its organisation (Covered) -/

example : (policyOf bob).AllowsEntity (context "copy" "project" [("targetOrg", "acme")])
    bobIn roadmap := by decide
-- Not into `globex`, where `bob` is a guest.
example : ¬ (policyOf bob).AllowsEntity (context "copy" "project" [("targetOrg", "globex")])
    bobIn roadmap := by decide
-- Not a private project he is not named on: a copy reads it.
example : ¬ (policyOf bob).AllowsEntity (context "copy" "project" [("targetOrg", "acme")])
    bobIn secret := by decide
-- A member copies nothing.
example : ¬ (policyOf carol).AllowsEntity (context "copy" "project" [("targetOrg", "acme")])
    carolIn roadmap := by decide

/-! ## The organisation, its members and their roles -/

/-! ### Rule 5: Every member reads the profile and the member list; a guest does not (Covered) -/

example : (policyOf carol).AllowsOperation (context "load" "organisation") carolIn
    (.load acmeProfile) := by decide
example : ids ((policyOf carol).visible (context "load" "membership") carolIn
      [aliceMembership, bobMembership, daveMembership, globexOwner]) =
    ids [aliceMembership, bobMembership, daveMembership] := by decide
example : (policyOf dave).visible (context "load" "membership") daveIn
    [aliceMembership, bobMembership] = [] := by decide

/-! ### Rule 6: Managers administer: the settings, and reading the audit log (Covered)

The rows of `roleTable` that every manager has and no member has: reading
and changing the settings, reading the audit log, reading invitations,
shares and keys.
-/

example : (policyOf bob).AllowsOperation (context "save" "settings") bobIn
    (.update acmeSettings acmeSettings) := by decide
example : (policyOf bob).AllowsOperation (context "load" "audit") bobIn (.load auditEntry) :=
  by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "settings") carolIn
    (.update acmeSettings acmeSettings) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "load" "audit") carolIn
    (.load auditEntry) := by decide

/-! ### Rule 7: Roles change only by the role table (Covered)

An owner changes a membership of `owner`, `admin` or `member` to any of
them. An admin changes one of `admin` or `member` to either. A member
changes none. The table has no row for a guest's membership, and none that
gives a role above the actor's own, so nobody raises their own role and no
guest is given a role by a change of role.
-/

example : (policyOf alice).AllowsEntity (context "setRole" "membership" [("newRole", "owner")])
    aliceIn bobMembership := by decide
example : (policyOf bob).AllowsEntity (context "setRole" "membership" [("newRole", "admin")])
    bobIn carolMembership := by decide
example : ¬ (policyOf bob).AllowsEntity (context "setRole" "membership" [("newRole", "owner")])
    bobIn carolMembership := by decide
example : ¬ (policyOf bob).AllowsEntity (context "setRole" "membership" [("newRole", "member")])
    bobIn aliceMembership := by decide
example : (policyOf bob).AllowsEntity (context "setRole" "membership" [("newRole", "member")])
    bobIn bobMembership := by decide
example : ¬ (policyOf bob).AllowsEntity (context "setRole" "membership" [("newRole", "owner")])
    bobIn bobMembership := by decide
example : ¬ (policyOf carol).AllowsEntity (context "setRole" "membership" [("newRole", "admin")])
    carolIn carolMembership := by decide
example : ¬ (policyOf alice).AllowsEntity (context "setRole" "membership" [("newRole", "admin")])
    aliceIn daveMembership := by decide

/-! ### Rule 8: The last owner can neither leave, be removed, nor lose the role (Computed fact)

The fact: `lastOwner`, `no` unless the membership is an owner's and no other
owner is left. It is a count of the organisation's owners, which no fact
stored on one membership holds, and which a check on one entity at a time
does not see. Every pattern that removes, suspends or changes a membership
asks for it.
-/

example : (policyOf alice).AllowsOperation (context "remove" "membership" [("lastOwner", "no")])
    aliceIn (.remove aliceMembership) := by decide
example : ¬ (policyOf alice).AllowsOperation
    (context "remove" "membership" [("lastOwner", "yes")]) aliceIn (.remove aliceMembership) :=
  by decide
example : ¬ (policyOf alice).AllowsEntity
    (context "setRole" "membership" [("newRole", "admin"), ("lastOwner", "yes")])
    aliceIn aliceMembership := by decide

/-! ### Rule 9: A member or a guest may leave the organisation (Covered) -/

example : (policyOf carol).AllowsOperation (context "remove" "membership") carolIn
    (.remove carolMembership) := by decide
example : (policyOf dave).AllowsOperation (context "remove" "membership") daveIn
    (.remove daveMembership) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "remove" "membership") carolIn
    (.remove bobMembership) := by decide
example : ¬ (policyOf dave).AllowsOperation (context "remove" "membership") daveIn
    (.remove carolMembership) := by decide

/-! ### Rule 10: An owner removes anyone; an admin removes anyone but an owner (Covered) -/

example : (policyOf bob).AllowsOperation (context "remove" "membership") bobIn
    (.remove carolMembership) := by decide
example : (policyOf bob).AllowsOperation (context "remove" "membership") bobIn
    (.remove daveMembership) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "remove" "membership") bobIn
    (.remove aliceMembership) := by decide
example : (policyOf alice).AllowsOperation (context "remove" "membership") aliceIn
    (.remove bobMembership) := by decide

/-! ### Rule 11: An owner suspends or reinstates anyone; an admin anyone but an owner (Covered) -/

example : (policyOf bob).AllowsEntity (context "suspend" "membership") bobIn carolMembership :=
  by decide
example : (policyOf bob).AllowsEntity (context "reinstate" "membership") bobIn
    carolMembership := by decide
example : ¬ (policyOf bob).AllowsEntity (context "suspend" "membership") bobIn
    aliceMembership := by decide
example : (policyOf alice).AllowsEntity (context "suspend" "membership") aliceIn
    bobMembership := by decide
example : ¬ (policyOf carol).AllowsEntity (context "suspend" "membership") carolIn
    bobMembership := by decide

/-! ### Rule 12: A suspended member reaches nothing of the organisation (Covered)

The suspended membership gives an exclusion of its organisation around the
whole reach, so no other record there gives anything back: not a guest's
access, not an invitation.
-/

example : (policyOf carol).AllowsOperation (context "load" "document") carolIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf carolSuspended).AllowsOperation (context "load" "document") carolIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf carolSuspended).AllowsEntity (context "accept" "invitation") carolIn
    carolAsGuest := by decide

/-! ## Invitations -/

/-! ### Rule 13: Managers invite, offering only a role they may give (Covered) -/

example : (policyOf bob).AllowsOperation (context "save" "invitation") bobIn
    (.create (newInvitation "admin")) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "save" "invitation") bobIn
    (.create (newInvitation "owner")) := by decide
example : (policyOf alice).AllowsOperation (context "save" "invitation") aliceIn
    (.create (newInvitation "owner")) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "invitation") carolIn
    (.create (newInvitation "member")) := by decide

/-! ### Rule 14: An invitation is accepted only by the person it was sent to (Covered) -/

example : (policyOf erin).AllowsEntity (context "accept" "invitation") erinIn erinInvitation :=
  by decide
example : ¬ (policyOf erin).AllowsEntity (context "accept" "invitation") erinIn daveAsGuest :=
  by decide
example : ¬ (policyOf bob).AllowsEntity (context "accept" "invitation") bobIn erinInvitation :=
  by decide

/-! ### Rule 15: An invitation is accepted only from a verified address (Covered) -/

example : ¬ (policyOf erin).AllowsEntity (context "accept" "invitation")
    (person "erin" "password" "yes" [("emailVerified", "no")]) erinInvitation := by decide
example : ¬ (policyOf erin).AllowsEntity (context "accept" "invitation")
    (person "erin" "password" "yes" []) erinInvitation := by decide

/-! ### Rule 16: Only a pending invitation is accepted, or revoked (Covered) -/

example : ¬ (policyOf erin).AllowsEntity (context "accept" "invitation") erinIn erinAccepted :=
  by decide
example : ¬ (policyOf erin).AllowsEntity (context "accept" "invitation") erinIn erinRevoked :=
  by decide
example : (policyOf bob).AllowsEntity (context "revoke" "invitation") bobIn erinInvitation :=
  by decide
example : ¬ (policyOf bob).AllowsEntity (context "revoke" "invitation") bobIn erinAccepted :=
  by decide
example : ¬ (policyOf carol).AllowsEntity (context "revoke" "invitation") carolIn
    erinInvitation := by decide

/-! ### Rule 17: An invitation expires (Computed fact)

The fact: `invitationCurrent`, `yes` while the time of the check is before
the invitation's expiry. No policy reads the clock (`no_policy_checks_expiry`).
-/

example : (policyOf erin).AllowsEntity (context "accept" "invitation"
    [("invitationCurrent", "yes")]) erinIn erinInvitation := by decide
example : ¬ (policyOf erin).AllowsEntity (context "accept" "invitation"
    [("invitationCurrent", "no")]) erinIn erinInvitation := by decide

/-! ### Rule 18: A member's invitation goes only to the organisation's email domain (Computed fact)

The fact: `inviteeInDomain`, `yes` when the organisation sets no domain or
the invitee's address ends with it. The limit is on invitations to a
member's role. A guest's invitation is not held to it: a guest is from
outside. No policy tests the end of a text (`no_policy_tests_email_domain`).
-/

example : (policyOf bob).AllowsOperation (context "save" "invitation"
    [("inviteeInDomain", "yes")]) bobIn (.create (newInvitation "member")) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "save" "invitation"
    [("inviteeInDomain", "no")]) bobIn (.create (newInvitation "member")) := by decide
example : (policyOf bob).AllowsOperation (context "save" "invitation"
    [("inviteeInDomain", "no")]) bobIn (.create (newInvitation "guest")) := by decide

/-! ### Rule 19: A member joins only while a seat is free; a guest takes no seat (Computed fact)

The fact: `seatFree`, `yes` while the members are fewer than the seats
bought. It is a count compared with a number (`no_policy_checks_seats`).
-/

example : (policyOf erin).AllowsEntity (context "accept" "invitation" [("seatFree", "yes")])
    erinIn erinInvitation := by decide
example : ¬ (policyOf erin).AllowsEntity (context "accept" "invitation" [("seatFree", "no")])
    erinIn erinInvitation := by decide
example : (policyOf dave).AllowsEntity (context "accept" "invitation" [("seatFree", "no")])
    daveIn daveAsGuest := by decide

/-! ### Rule 20: A member of one organisation joins another only as a guest (Covered)

A limit of one is not a count: the membership the actor holds, in any
organisation, takes away accepting a member's role (`Record.takes`). No
fact is asked of the actor. A guest who is a member of no organisation may
accept a member's role: that is how a guest becomes a member.
-/

example : (policyOf dave).AllowsEntity (context "accept" "invitation") daveIn daveAsGuest :=
  by decide
example : ¬ (policyOf dave).AllowsEntity (context "accept" "invitation") daveIn daveAsMember :=
  by decide
example : (policyOf ziv).AllowsEntity (context "accept" "invitation") zivIn zivAsAdmin :=
  by decide

/-! ## Projects and their content -/

/-! ### Rule 21: Members read, write and comment on open projects, and create them open (Covered) -/

example : (policyOf carol).AllowsOperation (context "save" "document") carolIn
    (.update roadmapDoc roadmapDocEdited) := by decide
example : (policyOf carol).AllowsOperation (context "save" "file") carolIn
    (.create roadmapFile) := by decide
example : (policyOf carol).AllowsOperation (context "save" "project") carolIn
    (.create newOpen) := by decide
example : (policyOf carol).AllowsOperation (context "save" "comment") carolIn
    (.create carolComment) := by decide
-- A guest who views `roadmap` reads it and does not write it.
example : (policyOf dave).AllowsOperation (context "load" "document") daveIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf dave).AllowsOperation (context "save" "document") daveIn
    (.update roadmapDoc roadmapDocEdited) := by decide

/-! ### Rule 22: A private project is reached only by the members named on it (Covered) -/

example : (policyOf carol).AllowsOperation (context "load" "document") carolIn
    (.load secretDoc) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "load" "document") bobIn
    (.load secretDoc) := by decide
-- Not even the owner, unless named.
example : ¬ (policyOf alice).AllowsOperation (context "load" "project") aliceIn
    (.load secret) := by decide

/-! ### Rule 23: A manager who reaches a project names people on it, and removes them (Covered)

A `projectMember` record names a member on a project. The records naming a
member are what `Record.member` lists as the private projects.
-/

example : (policyOf bob).AllowsOperation (context "save" "projectMember") bobIn
    (.create roadmapMember) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "save" "projectMember") bobIn
    (.create secretMember) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "projectMember") carolIn
    (.create roadmapMember) := by decide

/-! ### Rule 24: Only a manager reaching a project changes its visibility or archives it (Covered)

Also unarchives and deletes it. A project is created open; a manager who
reaches it makes it private.
-/

example : (policyOf bob).AllowsEntity (context "setVisibility" "project") bobIn roadmap :=
  by decide
example : (policyOf bob).AllowsEntity (context "archive" "project") bobIn roadmap := by decide
example : (policyOf bob).AllowsEntity (context "unarchive" "project") bobIn roadmapArchived :=
  by decide
example : (policyOf bob).AllowsOperation (context "remove" "project") bobIn (.remove roadmap) :=
  by decide
example : ¬ (policyOf bob).AllowsEntity (context "setVisibility" "project") bobIn secret :=
  by decide
example : ¬ (policyOf carol).AllowsEntity (context "setVisibility" "project") carolIn secret :=
  by decide
example : ¬ (policyOf carol).AllowsEntity (context "archive" "project") carolIn roadmap :=
  by decide
-- Nobody creates a project private, the owner included.
example : (policyOf alice).AllowsOperation (context "save" "project") aliceIn
    (.create newOpen) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "save" "project") aliceIn
    (.create newPrivate) := by decide

/-! ### Rule 25: A save changes no project's visibility, nor where content is (Computed fact)

The fact: `placeChanged`, `no` when the save leaves as stored a project's
`visibility` and `archived`, and the project and folders a document, file
or comment is in. Every save asks for it. The rule cannot see it: a member
named on a private project saves it in the private scope and in the open
scope, so the stored side matches one and the written side the other
(`Policy.AllowsOperation.update_mix`).
-/

-- Without the fact, `carol` opens `secret`, hides `wiki` once named on it, and moves a
-- document out of `secret`: each side of each update is one she may touch.
example : (policyOf carol).AllowsOperation (context "save" "project") carolIn
    (.update secret secretOpened) :=
  Policy.AllowsOperation.update_mix (by decide : (policyOf carol).AllowsOperation
      (context "save" "project") carolIn (.update secret secret))
    (by decide : (policyOf carol).AllowsOperation (context "save" "project") carolIn
      (.update roadmap secretOpened))
example : (policyOf carolOnWiki).AllowsOperation (context "save" "project") carolIn
    (.update wiki wikiHidden) := by decide
example : (policyOf carol).AllowsOperation (context "save" "document") carolIn
    (.update secretDoc secretDocMoved) := by decide
-- With the fact worked out, each is refused, and an ordinary edit is not.
example : ¬ (policyOf carol).AllowsOperation (context "save" "project"
    [("placeChanged", "yes")]) carolIn (.update secret secretOpened) := by decide
example : ¬ (policyOf carolOnWiki).AllowsOperation (context "save" "project"
    [("placeChanged", "yes")]) carolIn (.update wiki wikiHidden) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "document"
    [("placeChanged", "yes")]) carolIn (.update secretDoc secretDocMoved) := by decide
example : (policyOf carol).AllowsOperation (context "save" "project"
    [("placeChanged", "no")]) carolIn (.update roadmap roadmapRenamed) := by decide

/-! ### Rule 26: An archived project's content is read-only (Covered)

Every write of content asks for `archived: no`, stored on the project. A
manager unarchives it (rule 24).
-/

example : (policyOf carol).AllowsOperation (context "load" "document") carolIn
    (.load archivedDoc) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "document") carolIn
    (.update archivedDoc archivedDoc) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "project") carolIn
    (.update roadmapArchived roadmapArchived) := by decide
-- Nor does a manager remove a comment there, until the project is unarchived.
example : ¬ (policyOf bob).AllowsOperation (context "remove" "comment") bobIn
    (.remove archivedComment) := by decide

/-! ### Rule 27: Access to a folder reaches all that is under it, to any depth (Covered)

The application follows the stored links from the folder an entity is in
to the folder that one is in, and so on up, and passes one fact
`under_<folder>: yes` for each.
-/

example : ids ((policyOf hana).visible (context "load" "document") hanaIn
      [specsDoc, deepDoc, designsDoc, wikiDoc, roadmapDoc]) =
    ids [specsDoc, deepDoc] := by decide
example : ¬ (policyOf hana).AllowsOperation (context "load" "document") hanaIn
    (.load designsDoc) := by decide

/-! ### Rule 28: Only its author edits a comment, or deletes it, member or guest (Covered) -/

example : (policyOf carol).AllowsOperation (context "save" "comment") carolIn
    (.update carolComment carolComment) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "comment") carolIn
    (.update bobComment carolComment) := by decide
example : (policyOf carol).AllowsOperation (context "remove" "comment") carolIn
    (.remove carolLaunchComment) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "remove" "comment") carolIn
    (.remove bobLaunchComment) := by decide

/-! ### Rule 29: Managers remove any comment in the projects they reach (Covered) -/

example : (policyOf bob).AllowsOperation (context "remove" "comment") bobIn
    (.remove carolComment) := by decide
-- Not in a private project he cannot read.
example : ¬ (policyOf bob).AllowsOperation (context "remove" "comment") bobIn
    (.remove secretComment) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "save" "comment") bobIn
    (.update carolComment carolComment) := by decide

/-! ## Guests -/

/-! ### Rule 30: A guest reaches only what is shared with them (Covered) -/

example : ids ((policyOf dave).visible (context "load" "document") daveIn
      [roadmapDoc, roadmapFile, wikiDoc, secretDoc]) =
    ids [roadmapDoc, roadmapFile] := by decide
example : ¬ (policyOf dave).AllowsOperation (context "load" "organisation") daveIn
    (.load acmeProfile) := by decide
example : ¬ (policyOf dave).AllowsOperation (context "load" "share") daveIn
    (.load roadmapShare) := by decide

/-! ### Rule 31: A guest who views reads and comments; a guest who edits also writes (Covered) -/

example : (policyOf carol).AllowsOperation (context "save" "comment") carolIn
    (.create carolLaunchComment) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "document") carolIn
    (.update launchDoc launchDocEdited) := by decide
example : (policyOf bob).AllowsOperation (context "save" "document") bobIn
    (.update launchDoc launchDocEdited) := by decide
-- A guest saves no project, so does not open one.
example : ¬ (policyOf bob).AllowsOperation (context "save" "project") bobIn
    (.update launch launchOpened) := by decide

/-! ### Rule 32: A guest's access expires (Computed fact)

The fact: `guestCurrent`, `yes` while the time of the check is before the
expiry of the actor's guest access in the entity's organisation, or the
access has none. No policy reads the clock (`no_policy_checks_expiry`).
-/

example : (policyOf carol).AllowsOperation (context "load" "document" [("guestCurrent", "yes")])
    carolIn (.load launchDoc) := by decide
example : ¬ (policyOf carol).AllowsOperation
    (context "load" "document" [("guestCurrent", "no")]) carolIn (.load launchDoc) := by decide
example : (policyOf carol).AllowsOperation (context "load" "document" [("guestCurrent", "no")])
    carolIn (.load roadmapDoc) := by decide

/-! ### Rule 33: Managers share a project or folder they reach, and end the share (Covered)

A share of a folder is in the folder's project, and is decided as a share
of the project.
-/

example : (policyOf bob).AllowsOperation (context "save" "share") bobIn
    (.create roadmapShare) := by decide
example : (policyOf bob).AllowsOperation (context "save" "share") bobIn
    (.create specsShare) := by decide
example : (policyOf bob).AllowsOperation (context "remove" "share") bobIn
    (.remove roadmapShare) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "save" "share") bobIn
    (.create secretShare) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "share") carolIn
    (.create roadmapShare) := by decide

/-! ### Rule 34: An organisation may bar guests altogether (Covered) -/

example : ¬ (policyOf dave).AllowsOperation (context "load" "document") daveIn
    (.load (inAcmeWith "optional" "optional" "good" "barred"
      [("project", "roadmap"), ("visibility", "open"), ("archived", "no"), ("id", "d1")])) :=
  by decide
example : (policyOf carol).AllowsOperation (context "load" "document") carolIn
    (.load (inAcmeWith "optional" "optional" "good" "barred"
      [("project", "roadmap"), ("visibility", "open"), ("archived", "no"), ("id", "d1")])) :=
  by decide
example : ¬ (policyOf bob).AllowsOperation (context "save" "invitation") bobIn
    (.create (inAcmeWith "optional" "optional" "good" "barred"
      [("id", "inv9"), ("invitee", "zoe@x.com"), ("role", "guest"), ("state", "pending")])) :=
  by decide

/-! ## Sign-in, network and standing -/

/-! ### Rule 35: Where single sign-on is required, a member must sign in with it (Covered)

A guest signs in through their own organisation, and is not held to it.
Each grant asks for `orgSso: optional` or `signIn: sso`, so a missing or
unknown way of signing in is refused.
-/

/-- The `roadmap` document, with `acme` requiring single sign-on. -/
def roadmapDocSso := inAcmeWith "required" "optional" "good" "allowed"
  [("project", "roadmap"), ("visibility", "open"), ("archived", "no"), ("id", "d1")]

example : (policyOf carol).AllowsOperation (context "load" "document") carolIn
    (.load roadmapDocSso) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "load" "document")
    (person "carol" "password" "yes" []) (.load roadmapDocSso) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "load" "document")
    (person "carol" "magiclink" "yes" []) (.load roadmapDocSso) := by decide
example : (policyOf dave).AllowsOperation (context "load" "document") daveIn
    (.load roadmapDocSso) := by decide

/-! ### Rule 36: Where two-factor is required, a person must sign in with it (Covered)

Each grant asks for `orgTwoFactor: optional` or `twoFactor: yes`, so a
missing or unknown value is refused.
-/

/-- The `roadmap` document, with `acme` requiring two-factor. -/
def roadmapDoc2fa := inAcmeWith "optional" "required" "good" "allowed"
  [("project", "roadmap"), ("visibility", "open"), ("archived", "no"), ("id", "d1")]

example : (policyOf carol).AllowsOperation (context "load" "document") carolIn
    (.load roadmapDoc2fa) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "load" "document")
    (person "carol" "sso" "no" []) (.load roadmapDoc2fa) := by decide
example : ¬ (policyOf carol).AllowsOperation (context "load" "document")
    (queryOf [("actor", "carol"), ("signIn", "magiclink")]) (.load roadmapDoc2fa) := by decide
example : ¬ (policyOf dave).AllowsOperation (context "load" "document")
    (person "dave" "password" "no" []) (.load roadmapDoc2fa) := by decide

/-! ### Rule 37: An organisation's address allow-list holds for every request (Computed fact)

The fact: `addressAllowed`, `yes` when the organisation has no list or the
request's address is in one of its ranges. No policy tests that an address
starts with a range (`no_policy_tests_address_range`), nor puts addresses
in order (`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf carol).AllowsOperation (context "load" "document" [("addressAllowed", "yes")])
    carolIn (.load roadmapDoc) := by decide
example : ¬ (policyOf carol).AllowsOperation
    (context "load" "document" [("addressAllowed", "no")]) carolIn (.load roadmapDoc) := by
  decide

/-! ### Rule 38: A lapsed organisation is read-only, but access can still be taken away (Covered)

`orgStanding`, stored on the organisation, is `good` or `lapsed`. Every
write asks for `good`, apart from an owner's save of the billing details,
and the commands that take access away: removing a member or a share,
leaving, suspending, revoking an invitation or a key, ending a support
grant.
-/

/-- An entity of `acme` with its payment lapsed. -/
def lapsed (fields : List (Key × Value)) : Query :=
  inAcmeWith "optional" "optional" "lapsed" "allowed" fields

/-- The `roadmap` document, with the payment of `acme` lapsed. -/
def roadmapDocLapsed :=
  lapsed [("project", "roadmap"), ("visibility", "open"), ("archived", "no"), ("id", "d1")]

example : (policyOf alice).AllowsOperation (context "load" "document") aliceIn
    (.load roadmapDocLapsed) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "save" "document") aliceIn
    (.update roadmapDocLapsed roadmapDocLapsed) := by decide
example : (policyOf alice).AllowsOperation (context "save" "billing") aliceIn
    (.update (lapsed [("id", "acme-billing")]) (lapsed [("id", "acme-billing")])) := by decide
example : (policyOf bob).AllowsEntity (context "revoke" "apikey") bobIn
    (lapsed [("id", "k2"), ("creator", "alice"), ("keyState", "active")]) := by decide
example : (policyOf alice).AllowsOperation (context "remove" "supportGrant") aliceIn
    (.remove (lapsed [("id", "sg1")])) := by decide
example : (policyOf dave).AllowsOperation (context "remove" "membership") daveIn
    (.remove (lapsed [("id", "m4"), ("user", "dave"), ("role", "guest")])) := by decide
example : ¬ (policyOf bob).AllowsEntity (context "reinstate" "membership") bobIn
    (lapsed [("id", "m3"), ("user", "carol"), ("role", "member")]) := by decide

/-! ## API keys -/

/-! ### Rule 39: Managers create active keys in their own name, and revoke them (Covered)

A key's save asks for `keyState: active` on both sides, so a revoked key is
not brought back by a save. Revoking is its own command.
-/

example : (policyOf bob).AllowsOperation (context "save" "apikey") bobIn
    (.create bobKeyRecord) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "save" "apikey") bobIn
    (.create aliceKeyRecord) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "save" "apikey") bobIn
    (.update bobKeyRevoked bobKeyRecord) := by decide
example : (policyOf bob).AllowsEntity (context "revoke" "apikey") bobIn aliceKeyRecord :=
  by decide
example : ¬ (policyOf carol).AllowsOperation (context "save" "apikey") carolIn
    (.create bobKeyRecord) := by decide

/-! ### Rule 40: Nobody reads a key's secret once it is made (Covered)

The secret is asked for as a part (`part: secret`), excluded everywhere. A
load of the whole key record never returns the secret.
-/

example : (policyOf bob).AllowsOperation (context "load" "apikey") bobIn
    (.load bobKeyRecord) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "load" "apikey" [("part", "secret")]) bobIn
    (.load bobKeyRecord) := by decide

/-! ### Rule 41: A key does only what its scopes and its creator's reach both allow (Covered)

The creator's reach is built afresh at each check, so a key whose creator
has left the organisation does nothing there.
-/

example : (keyPolicy readKey bob).AllowsOperation (context "load" "document")
    (keyActor "k1" "active") (.load roadmapDoc) := by decide
-- Out of its scopes.
example : ¬ (keyPolicy readKey bob).AllowsOperation (context "save" "document")
    (keyActor "k1" "active") (.update roadmapDoc roadmapDocEdited) := by decide
-- In its scopes: `carol`, named on `secret`, reaches it, and so does her key.
example : (keyPolicy writeKey carol).AllowsOperation (context "save" "document")
    (keyActor "k3" "active") (.update secretDoc secretDoc) := by decide
-- Out of its creator's reach: `bob` is not named on `secret`, and nor is his key.
example : ¬ (keyPolicy writeKey bob).AllowsOperation (context "save" "document")
    (keyActor "k4" "active") (.update secretDoc secretDoc) := by decide
-- Its creator gone, the key does nothing.
example : ¬ (keyPolicy writeKey gina).AllowsOperation (context "load" "document")
    (keyActor "k5" "active") (.load roadmapDoc) := by decide

/-! ### Rule 42: A key never changes how the organisation is run (Covered)

It never saves or removes the organisation, its settings, memberships,
invitations, shares, project members, keys, support grants, billing or
audit log, and makes none of the named changes (roles, suspension,
visibility, archiving), whatever its scopes and its creator. It may read
what its scopes and its creator allow.
-/

example : (keyPolicy writeKey alice).AllowsOperation (context "save" "document")
    (keyActor "k6" "active") (.update roadmapDoc roadmapDocEdited) := by decide
example : (keyPolicy readKey alice).AllowsOperation (context "load" "billing")
    (keyActor "k6" "active") (.load acmeBilling) := by decide
example : ¬ (keyPolicy writeKey alice).AllowsOperation (context "save" "apikey")
    (keyActor "k6" "active") (.create aliceKeyRecord) := by decide
example : ¬ (keyPolicy writeKey alice).AllowsOperation (context "save" "supportGrant")
    (keyActor "k6" "active") (.create acmeSupportGrant) := by decide
example : ¬ (keyPolicy writeKey alice).AllowsOperation (context "save" "settings")
    (keyActor "k6" "active") (.update acmeSettings acmeSettings) := by decide
example : ¬ (keyPolicy writeKey alice).AllowsEntity
    (context "setRole" "membership" [("newRole", "owner")]) (keyActor "k6" "active")
    bobMembership := by decide

/-! ### Rule 43: A key acts only in its own organisation (Covered) -/

example : (policyOf carol).AllowsOperation (context "load" "document") carolIn
    (.load launchDoc) := by decide
example : ¬ (keyPolicy writeKey carol).AllowsOperation (context "load" "document")
    (keyActor "k3" "active") (.load launchDoc) := by decide

/-! ### Rule 44: A revoked key does nothing (Covered) -/

example : ¬ (keyPolicy readKey bob).AllowsOperation (context "load" "document")
    (keyActor "k1" "revoked") (.load roadmapDoc) := by decide

/-! ### Rule 45: A key expires (Computed fact)

The fact: `keyCurrent`, `yes` while the time of the check is before the
key's expiry, or the key has none. No policy reads the clock
(`no_policy_checks_expiry`).
-/

example : (keyPolicy readKey bob).AllowsOperation (context "load" "document"
    [("keyCurrent", "yes")]) (keyActor "k1" "active") (.load roadmapDoc) := by decide
example : ¬ (keyPolicy readKey bob).AllowsOperation (context "load" "document"
    [("keyCurrent", "no")]) (keyActor "k1" "active") (.load roadmapDoc) := by decide

/-! ## The vendor's support staff -/

/-! ### Rule 46: Support staff read the configuration, under the organisation's grant (Covered)

They read the organisation, its settings, memberships, invitations and
shares, and nothing else: no content of a project, no audit log, no keys,
no billing. They write nothing.
-/

example : (policyOf frank).AllowsOperation (context "load" "settings") frankIn
    (.load acmeSettings) := by decide
example : (policyOf frank).AllowsOperation (context "load" "invitation") frankIn
    (.load erinInvitation) := by decide
example : ¬ (policyOf frank).AllowsOperation (context "load" "billing") frankIn
    (.load acmeBilling) := by decide
example : ¬ (policyOf frank).AllowsOperation (context "load" "document") frankIn
    (.load secretDoc) := by decide
example : ¬ (policyOf frank).AllowsOperation (context "load" "document") frankIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf frank).AllowsOperation (context "load" "audit") frankIn
    (.load auditEntry) := by decide
example : ¬ (policyOf frank).AllowsOperation (context "save" "settings") frankIn
    (.update acmeSettings acmeSettings) := by decide
example : ¬ (policyOf frank).AllowsOperation (context "load" "settings") frankIn
    (.load (inGlobex [("id", "globex-settings")])) := by decide

/-! ### Rule 47: A support grant ends at the time the organisation set (Computed fact)

The fact: `supportCurrent`, `yes` while the time of the check is before
the end of the grant. No policy reads the clock (`no_policy_checks_expiry`).
-/

example : (policyOf frank).AllowsOperation (context "load" "settings"
    [("supportCurrent", "yes")]) frankIn (.load acmeSettings) := by decide
example : ¬ (policyOf frank).AllowsOperation (context "load" "settings"
    [("supportCurrent", "no")]) frankIn (.load acmeSettings) := by decide

/-! ## The audit log and the owner -/

/-! ### Rule 48: Nobody changes or deletes an entry of the audit log, an owner included (Covered)

What decides it is that no table has a row that saves or removes `audit`,
and that every grant names its kind: nothing is excluded for it. The owner
has the most rows of any actor, and a key with every scope is refused too.
-/

/-- Every pattern the policy of `alice`, the owner, grants that names
`audit` reads it. -/
theorem alice_grants_only_read_audit :
    ∀ pattern ∈ (policyOf alice).grants, (("name", "audit") : Key × Value) ∈ pattern →
      (("cmd", "load") : Key × Value) ∈ pattern := by
  decide

/-- The same of every pattern of her key with every scope. -/
theorem alice_key_grants_only_read_audit :
    ∀ pattern ∈ (keyPolicy writeKey alice).grants,
      (("name", "audit") : Key × Value) ∈ pattern →
        (("cmd", "load") : Key × Value) ∈ pattern := by
  decide

example : (policyOf alice).AllowsOperation (context "load" "audit") aliceIn (.load auditEntry) :=
  by decide
example : ¬ (policyOf alice).AllowsOperation (context "save" "audit") aliceIn
    (.update auditEntry auditEntryEdited) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "remove" "audit") aliceIn
    (.remove auditEntry) := by decide

/-! ### Rule 49: Only an owner deletes the organisation, reaches billing, grants support (Covered)

The rows of `ownerOnly`: deleting the organisation, reading and changing
its billing details, and granting and ending support access.
-/

example : (policyOf alice).AllowsOperation (context "load" "billing") aliceIn
    (.load acmeBilling) := by decide
example : (policyOf alice).AllowsOperation (context "remove" "organisation") aliceIn
    (.remove acmeProfile) := by decide
example : (policyOf alice).AllowsOperation (context "save" "supportGrant") aliceIn
    (.create acmeSupportGrant) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "load" "billing") bobIn
    (.load acmeBilling) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "remove" "organisation") bobIn
    (.remove acmeProfile) := by decide
example : ¬ (policyOf bob).AllowsOperation (context "save" "supportGrant") bobIn
    (.create acmeSupportGrant) := by decide

end SenecaAccess.Coverage.Saas
