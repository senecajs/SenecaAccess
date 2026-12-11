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
record's organisation under `@org` (`inOrg`). A record may also take away
(`Record.takes`): a membership takes away accepting a member's role
anywhere, and a suspended membership takes away all of its organisation.
The parts are merged, and what nobody may do (`everywhere`) and what the
records take away are excluded around the whole. An API key's policy is
what its scopes, apart from what a key never does, and its creator's reach
both allow (`keyPolicy`). Nothing in the building looks at the entity
checked, compares two values, counts or reads a clock.

**The facts.** Each key is under its mark.

* The message gives `cmd`, `name`, and what the sender asks for: `part`,
  `new_role`, `target_org`, and `folder`, the folder a guest acts under.
* The actor query is the system values and the record named `actor`. The
  system values are the facts about the request that the core fills when
  it authenticates the call: how the person signed in (`$sign_in`), and
  whether with a second factor (`$two_factor`). The application cannot
  pass them. A third, the address the call came from (`$address`), is
  used only in a theorem, as no pattern tests it. The record `actor` is
  the stored fields of the user or the key that acts (`@actor.id`,
  `@actor.email_verified`, or for an API key `@actor.key` and
  `@actor.key_state`). The actor query holds nothing else.
* The facts about the entity are its own fields (`@id`, `@org`,
  `@project`, `@folder`, `@user`, `@role` and the like), the stored record of its
  organisation under the name `org` (`@org.sso`, `@org.two_factor`,
  `@org.standing`, `@org.guests`), for content the stored record of its
  project under the name `project` (`@project.visibility`,
  `@project.archived`), and the derived values the application works out
  for the check (`inForce`, and `%under_folder`). Each record passed has
  the key that says it was passed, `@org.` or `@project.`, with the value
  `true` (`markRecord`).
* No exclusion of a policy the cases use tests a field of a named record
  (`testedRecords`, `excludedRecords_tested`), nor a derived value or a
  system value (`exclusions_test_no_value`). A record or a system value
  that is missing takes grants away, and gives nothing.
* A list checks each entity it returns with the message that asks to load
  one entity (`Policy.visible`), and never with the message that asked
  for the list.

**How to read the file.** The building comes first, then the theorems of
the closed boundary and of what the application works out, then the world,
then one section for each rule of `docs/coverage/saas.md`, in number order.
Every `example` is proved by `decide`, so the build fails if an answer is
wrong. The proofs that each policy can be defined, and of what the
exclusions of every policy test, use `decide +kernel`, so that the kernel
does the checking.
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
  /-- A folder, by its id, with the project the folder is in, which the
  share's record names. -/
  | folder (id project : Value)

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
  ("cmd", cmd) :: ("name", name) :: ("@org.standing", "good") :: rest

/-- A command that takes access away: removing, revoking, suspending,
leaving. It goes through whatever the organisation's standing. -/
def ending (cmd name : Value) (rest : Pattern) : Pattern :=
  ("cmd", cmd) :: ("name", name) :: rest

/-- Saving an entity: a write that leaves its organisation, and its place in
the organisation, unchanged. -/
def saving (name : Value) (rest : Pattern) : Pattern :=
  writing "save" name (("%org_changed", false) :: ("%place_changed", false) :: rest)

/-- The kinds of entity a project holds, the project included. -/
def contentKinds : List Value := ["project", "document", "file", "comment"]

/-- A scope while its project is not archived. -/
def live (scope : Pattern) : Pattern := ("@project.archived", false) :: scope

/-- Reading the content in a scope, and commenting on it: writing and
deleting one's own comments while the project is not archived. `scope` says
which content: an open project, a private project, a shared project, or a
shared folder. -/
def readContent (scope : Pattern) (user : Value) : Permission :=
  contentKinds.map (fun kind => reading kind scope) ++
  [ saving "comment" (("@author", user) :: live scope),
    writing "remove" "comment" (("@author", user) :: live scope) ]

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
    writing "copy" "project" (("target_org", org) :: scope),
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
    ending "remove" "membership" [("@user", user), ("%last_owner", false)] ]

/-- What a role may do in the organisation as a whole, by the tables. -/
def roleTable (user : Value) (role : Role) : Permission :=
  (match role.manages with
    | true =>
      [ reading "settings" [],
        saving "settings" [],
        reading "audit" [],
        reading "invitation" [],
        ending "revoke" "invitation" [("@state", "pending")],
        saving "invitation" [("@state", "pending"), ("@role", "guest"), ("@org.guests", "allowed")],
        reading "share" [],
        reading "apikey" [],
        saving "apikey" [("@creator", user), ("@key_state", "active")],
        ending "revoke" "apikey" [] ]
    | false => []) ++
  (offers role).map (fun offered =>
    saving "invitation"
      [("@state", "pending"), ("@role", offered), ("%invitee_in_domain", true)]) ++
  (removes role).flatMap (fun held =>
    [ ending "remove" "membership" [("@role", held), ("%last_owner", false)],
      ending "suspend" "membership" [("@role", held), ("%last_owner", false)],
      writing "reinstate" "membership" [("@role", held)] ]) ++
  (changes role).flatMap (fun before => (changes role).map fun after =>
    writing "setRole" "membership"
      [("@role", before), ("new_role", after), ("%last_owner", false)])

/-- What an owner alone may do. Billing is saved whatever the standing, so
that a lapsed payment can be put right. -/
def ownerOnly : Role → Permission
  | .owner =>
    [ writing "remove" "organisation" [],
      reading "billing" [],
      [("cmd", "save"), ("name", "billing"), ("%org_changed", false), ("%place_changed", false)],
      reading "supportGrant" [],
      saving "supportGrant" [],
      ending "remove" "supportGrant" [] ]
  | _ => []

/-- The scope of the open projects. -/
def openScope : Pattern := [("@project.visibility", "open")]

/-- The scope of a private project a member is named on. -/
def privateScope (project : Value) : Pattern :=
  [("@project", project), ("@project.visibility", "private")]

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

/-- The scopes of a target shared with a guest. A project is a stored fact
about the entity, `@project`. A folder gives two scopes. What lies directly
in it is a stored fact too, the entity's own `@folder`. What lies deeper is
reached with the folder named in the message, as the folder the guest acts
under, and the derived value `%under_folder`, which says whether the entity
lies under the folder the message names. Each scope of a folder also asks
for the project the folder is in, written in from the share's record. A
policy cannot check that the folder an entity names is in the project it
names, so without it a guest who edits a folder could write a document that
names the folder and another project. -/
def Target.scopes : Target → List Pattern
  | .project id => [[("@project", id)]]
  | .folder id within =>
      [ [("@project", within), ("@folder", id)],
        [("folder", id), ("@project", within), ("%under_folder", true)] ]

/-- A guest's access: the patterns of each share, while the access is in
force and the organisation admits guests; and leaving. -/
def guestPolicy (user : Value) (shares : List Share) : Policy :=
  .grant ((ending "remove" "membership" [("@user", user), ("@role", "guest")] ::
    shares.flatMap fun share => share.target.scopes.flatMap fun scope =>
      match share.level with
      | .viewer => readContent scope user
      | .editor => editContent scope user).map
    fun pattern => ("%guest_current", true) :: ("@org.guests", "allowed") :: pattern)

/-- The pattern of accepting one invitation, offering one role, from a
verified address. -/
def accepting (email invitation role : Value) : Pattern :=
  writing "accept" "invitation" [("@id", invitation), ("@invitee", email), ("@state", "pending"),
    ("@role", role), ("%invitation_current", true), ("@actor.email_verified", true)]

/--
A pending invitation addressed to the actor. A member's role needs a free
seat; a guest's needs the organisation to admit guests. A membership the
actor holds anywhere takes away the member's roles (`Record.takes`).
-/
def invitedPolicy (email invitation : Value) : Policy :=
  .grant (((["owner", "admin", "member"] : List Value).map fun role =>
      accepting email invitation role ++ ([("%seat_free", true)] : Pattern)) ++
    [ accepting email invitation "guest" ++ ([("@org.guests", "allowed")] : Pattern),
      reading "invitation" [("@id", invitation), ("@invitee", email)] ])

/-- What support staff read: the organisation's configuration, and not its
content, audit log, keys or billing. -/
def supportKinds : List Value := ["organisation", "settings", "membership", "invitation", "share"]

/-- A support grant: reading the configuration, while the grant is in force. -/
def supportPolicy : Policy :=
  .grant (supportKinds.map fun kind => reading kind [("%support_current", true)])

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
      [("cmd", "accept"), ("name", "invitation"), ("@role", role)]) : Permission) ++
    match state with
    | .active => []
    | .suspended => [[("@org", org)]]
  | _ => []

/-- Single sign-on: not required by the organisation, or used. How the
person signed in is a system value, `$sign_in`, which the core fills. -/
def ssoGate : Permission := [[("@org.sso", "optional")], [("$sign_in", "sso")]]

/-- Two-factor: not required by the organisation, or used. Whether the
person signed in with a second factor is a system value, `$two_factor`. -/
def twoFactorGate : Permission :=
  [[("@org.two_factor", "optional")], [("$two_factor", true)]]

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
  ("@org", org) :: ("%address_allowed", true) :: pattern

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
The key must be active (`@actor.key_state`, stored on the key that makes
the request) and in force (`%key_current`). A key is its own credential,
and its creator's reach is taken without sign-in.
-/
def keyPolicy (key : ApiKey) (creator : Holdings) : Policy :=
  Policy.both
    (inOrg key.org ((Policy.grant ((key.scopes.flatMap Scope.permission).map fun pattern =>
      ("@actor.key_state", "active") :: ("%key_current", true) :: pattern)).excluding keyNever))
    (reach false creator)

/-! ## The closed boundary, for every actor

The organisation an entity is in is its stored field `org`, under the key
`@org`. No message can state it: a key with a mark is never read from the
message (`Policy.allowsEntity_congr_message`).
-/

/-- Every pattern a policy put in an organisation grants names that
organisation under `@org`. -/
theorem org_mem_of_mem_grants_inOrg {org : Value} {body : Policy} {pattern : Pattern}
    (hmem : pattern ∈ (inOrg org body).grants) : ("@org", org) ∈ pattern := by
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
    query "@org" = some org := by
  obtain ⟨pattern, hmem, hmatch⟩ := h.permits_grants
  obtain ⟨value, hget, hor⟩ := hmatch _ (org_mem_of_mem_grants_inOrg hmem)
  rcases hor with hor | hor
  · exact absurd hor hstar
  · rw [hget, ← hor]

/--
**Nothing outside the actor's organisations.** For every actor, with or
without sign-in, and every query: if the reach built for the actor allows
the query, then the query's `@org` is the organisation of a record the
actor holds. The one condition is that no organisation's id is the text
`*`, which a pattern reads as the star.
-/
theorem org_of_allows_reach {signIn : Bool} {holdings : Holdings} {query : Query}
    (hstar : ∀ record ∈ holdings.records, record.org ≠ star)
    (h : (reach signIn holdings).Allows query) :
    ∃ record ∈ holdings.records, query "@org" = some record.org := by
  obtain ⟨part, hpart, hallows⟩ := Policy.allows_merge.mp h.1
  obtain ⟨record, hrecord, rfl⟩ := List.mem_map.mp hpart
  exact ⟨record, hrecord, org_eq_of_allows_inOrg hallows (hstar record hrecord)⟩

/--
**The closed boundary, for an entity.** For every actor, with or without
sign-in, every message, and every actor query that gives no value for
`@org`: if the reach built for the actor allows the entity, then the
entity's `@org` is the organisation of a record the actor holds. The
message is not constrained: `@org` is a stored key, and is never read from
it.
-/
theorem entity_org_of_allowsEntity {signIn : Bool} {holdings : Holdings}
    {message actor entity : Query}
    (hstar : ∀ record ∈ holdings.records, record.org ≠ star)
    (hactor : actor "@org" = none)
    (h : (reach signIn holdings).AllowsEntity message actor entity) :
    ∃ record ∈ holdings.records, entity "@org" = some record.org := by
  obtain ⟨record, hrecord, hget⟩ := org_of_allows_reach hstar h.allows
  refine ⟨record, hrecord, ?_⟩
  rw [gather_of_stored (key := "@org") (by decide), hactor, Option.none_or] at hget
  exact hget

/--
**Nothing leaves the actor's organisations by an update.** Under the same
conditions, both the entity as stored and the entity as written are in
organisations the actor holds a record in. Which of them, the rule cannot
say: see rule 3.
-/
theorem update_orgs_of_allowsOperation {signIn : Bool} {holdings : Holdings}
    {message actor stored updated : Query}
    (hstar : ∀ record ∈ holdings.records, record.org ≠ star)
    (hactor : actor "@org" = none)
    (h : (reach signIn holdings).AllowsOperation message actor (.update stored updated)) :
    (∃ record ∈ holdings.records, stored "@org" = some record.org) ∧
      ∃ record ∈ holdings.records, updated "@org" = some record.org :=
  ⟨entity_org_of_allowsEntity hstar hactor h.1, entity_org_of_allowsEntity hstar hactor h.2⟩

/--
**A record elsewhere adds nothing.** For every actor, with or without
sign-in, and every query whose `@org` is a given organisation: if the reach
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
    (horg : query "@org" = some org)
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
    {message actor entity : Query}
    (hkey : key.org ≠ star) (hstar : ∀ record ∈ creator.records, record.org ≠ star)
    (hactor : actor "@org" = none)
    (h : (keyPolicy key creator).AllowsEntity message actor entity) :
    entity "@org" = some key.org ∧
      ∃ record ∈ creator.records, entity "@org" = some record.org := by
  obtain ⟨hscopes, hcreator⟩ := Policy.allowsEntity_both_iff.mp h
  have hget := org_eq_of_allows_inOrg hscopes.allows hkey
  rw [gather_of_stored (key := "@org") (by decide), hactor, Option.none_or] at hget
  exact ⟨hget, entity_org_of_allowsEntity hstar hactor hcreator⟩

/-! ## What the application works out -/

/--
**No policy reads the clock.** No policy allows exactly the queries in
which the time of the check, `%now`, is before the stored expiry,
`@expires_at`, each a number. So the expiry of an invitation, a guest's
access, a support grant or a key is worked out by the application. Writing
the times another way does not help (`Policy.no_policy_orders_two_keys`).
-/
theorem no_policy_checks_expiry :
    ¬ ∃ policy : Policy, ∀ now expiresAt : Nat,
        policy.Allows (queryOf [("%now", .number now), ("@expires_at", .number expiresAt)]) ↔
          now < expiresAt :=
  Policy.no_policy_orders_two_numbers (by decide)

/--
**No policy checks a seat limit.** No policy allows exactly the queries in
which the seats used are fewer than the seats bought, each a number. And no
fact stored on one entity holds the seats used: that is a count of
memberships, so it could be passed only as a derived value, `%seats_used`.
-/
theorem no_policy_checks_seats :
    ¬ ∃ policy : Policy, ∀ used bought : Nat,
        policy.Allows
            (queryOf [("%seats_used", .number used), ("@org.seats_bought", .number bought)]) ↔
          used < bought :=
  Policy.no_policy_orders_two_numbers (by decide)

/--
**No email domain.** No policy allows exactly the invitations whose
`@invitee` ends with given text, such as `@acme.com`, unless the text is
empty. So an organisation's limit on the domain of invitees is worked out
by the application (`Policy.no_policy_tests_property`).
-/
theorem no_policy_tests_email_domain {domain : List Char} (hdomain : domain ≠ []) :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.Allows (queryOf [("@invitee", .text text)]) ↔ domain <:+ text.toList := by
  intro ⟨policy, hexact⟩
  -- the property that the policy would decide, of every value
  let holds : Value → Prop := fun value =>
    match value with
    | .text text => domain <:+ text.toList
    | other => policy.Allows (queryOf [("@invitee", other)])
  refine Policy.no_policy_tests_property "@invitee" holds ?_ ?_ ⟨policy, fun value => ?_⟩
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
`$address`, the address the call came from, a system value the core
fills, starts with `10.`, the text of a network range. So an allow-list
of addresses is worked out by the application
(`Policy.no_policy_tests_prefix`).
-/
theorem no_policy_tests_address_range :
    ¬ ∃ policy : Policy, ∀ text : String,
        policy.Allows (queryOf [("$address", .text text)]) ↔
          "10.".toList <+: text.toList :=
  Policy.no_policy_tests_prefix "$address" (by decide)

/-! ## The world -/

/-- The stored record of an organisation, passed under the name `org` with
every entity of it: the key that says it was passed, `@org.`, and then
single sign-on, two-factor, standing, and guests. -/
def orgRecord (sso twoFactor standing guests : Value) : List (Key × Value) :=
  [("@org.", true), ("@org.sso", sso), ("@org.two_factor", twoFactor),
    ("@org.standing", standing), ("@org.guests", guests)]

/-- The record of `acme`: no sign-in required, in good standing, guests
admitted. -/
def acmeRecord : List (Key × Value) := orgRecord "optional" "optional" "good" "allowed"

/-- The record of `globex`, as for `acme`. -/
def globexRecord : List (Key × Value) := orgRecord "optional" "optional" "good" "allowed"

/-- The stored record of a project, passed under the name `project` with
every entity of its content: the key that says it was passed, `@project.`,
and then its visibility and whether it is archived. For a project, it is
the project itself. -/
def projectRecord (visibility : Value) (archived : Bool) : List (Key × Value) :=
  [("@project.", true), ("@project.visibility", visibility), ("@project.archived", archived)]

/--
The records that an exclusion of some policy of the analysis tests, and
so the records that every check must pass, empty where the entity has
none. There are none. The exclusions test `part`, a key of the message;
`cmd` and `name`; `@role` of an invitation; and `@org`, a field of the
entity. No exclusion tests a field of `org`, `project` or any other named
record. `excludedRecords_tested` checks this against every policy the
analysis builds. The application passes `org` with every entity and
`project` with every entity of content all the same, as grants test them.
-/
def testedRecords : List String := []

/--
The derived values the application works out for each check, as they stand
for most of the examples: the address is allowed, the update changes
neither the organisation nor the place in it, the membership is not the
last owner's, a seat is free, the invitee's domain is allowed, and the
invitation, the guest's access, the support grant and the key are in force.
An example that needs another answer gives it with `withDerived`, or leaves
a value out with `leaveOut`.
-/
def inForce : List (Key × Value) :=
  [("%address_allowed", true), ("%org_changed", false), ("%place_changed", false),
    ("%last_owner", false), ("%seat_free", true), ("%invitee_in_domain", true),
    ("%invitation_current", true), ("%guest_current", true), ("%support_current", true),
    ("%key_current", true)]

/-- The facts about an entity: its own fields, the named records it is
passed with, and the derived values in force. -/
def checked (fields records : List (Key × Value)) : Query :=
  queryOf (fields ++ records ++ inForce)

/-- The same facts with some derived values worked out otherwise: each
value given here is read in place of the one the facts hold. -/
def withDerived (values : List (Key × Value)) (entity : Query) : Query :=
  fun key => (queryOf values key).or (entity key)

/-- The same facts with the value under one key left out. -/
def leaveOut (left : Key) (entity : Query) : Query :=
  fun key => if key == left then none else entity key

/-- An entity of `acme`, from its fields, passed with the record of `acme`. -/
def inAcme (fields : List (Key × Value)) : Query :=
  checked (("@org", "acme") :: fields) acmeRecord

/-- An entity of `acme` with the settings of `acme` as given. -/
def inAcmeWith (sso twoFactor standing guests : Value) (fields : List (Key × Value)) : Query :=
  checked (("@org", "acme") :: fields) (orgRecord sso twoFactor standing guests)

/-- An entity of `globex`, passed with the record of `globex`. -/
def inGlobex (fields : List (Key × Value)) : Query :=
  checked (("@org", "globex") :: fields) globexRecord

/-- The message: the command, the kind of entity, and anything else the
sender names. -/
def message (cmd name : Value) (extra : List (Key × Value) := []) : Query :=
  queryOf ([("cmd", cmd), ("name", name)] ++ extra)

/-- A person signed in: the system values the core fills for the request
(how they signed in, `sso` or `password`, under `$sign_in`, and whether
with two-factor, under `$two_factor`), beside the record named `actor`:
the user's id and what else is stored on the user, such as a verified
address. -/
def person (user signIn : Value) (twoFactor : Bool) (stored : List (Key × Value)) : Query :=
  queryOf ([("$sign_in", signIn), ("$two_factor", twoFactor), ("@actor.id", user)] ++ stored)

/-- A request made with an API key: the record named `actor` is the key's,
with its id and its stored state. The core fills no system value that a
policy here tests: a key is held to neither sign-in setting. -/
def keyActor (key state : Value) : Query :=
  queryOf [("@actor.key", key), ("@actor.key_state", state)]

/-- The ids of a list of entities, to compare lists. -/
def ids (entities : List Query) : List (Option Value) :=
  entities.map (· "@id")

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

/-- `hana`, a guest of `acme` who views the folder `specs`, which is in the
project `wiki`. -/
def hana : Holdings :=
  ⟨"hana", "hana@example.com", [.guest "acme" [⟨.folder "specs" "wiki", .viewer⟩]]⟩

/-- `ivy`, a guest of `acme` who edits the folder `specs`. -/
def ivy : Holdings :=
  ⟨"ivy", "ivy@example.com", [.guest "acme" [⟨.folder "specs" "wiki", .editor⟩]]⟩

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

/-! ### Each policy can be defined

Every key that the policy of each actor of the world names is one a policy
may name: a key of the message, a field of the entity, a field of the
record `actor`, `org` or `project`, a derived value, or a system value. And
each pattern of it gives each key once. So each policy can be defined
(`Policy.Definable`), and an implementation is given it back when it
defines it (`Policy.define`). The larger policies list more keys than the
elaborator's `decide` walks within its depth of recursion, so the kernel
checks each policy (`decide +kernel`).
-/

example : (policyOf alice).Definable := by decide +kernel
example : (policyOf bob).Definable := by decide +kernel
example : (policyOf carol).Definable := by decide +kernel
example : (policyOf carolOnWiki).Definable := by decide +kernel
example : (policyOf carolSuspended).Definable := by decide +kernel
example : (policyOf dave).Definable := by decide +kernel
example : (policyOf hana).Definable := by decide +kernel
example : (policyOf ivy).Definable := by decide +kernel
example : (policyOf erin).Definable := by decide +kernel
example : (policyOf ziv).Definable := by decide +kernel
example : (policyOf frank).Definable := by decide +kernel
example : (policyOf gina).Definable := by decide +kernel
example : (keyPolicy readKey bob).Definable := by decide +kernel
example : (keyPolicy writeKey carol).Definable := by decide +kernel
example : (keyPolicy writeKey bob).Definable := by decide +kernel
example : (keyPolicy writeKey gina).Definable := by decide +kernel
example : (keyPolicy writeKey alice).Definable := by decide +kernel
example : (keyPolicy readKey alice).Definable := by decide +kernel

/-! ### The records the exclusions test

Every policy that a case or a theorem of the file uses: the policy of each
actor of the world, which between them hold every role, state, share
level, invitation and grant of the model; each key's policy; and the
policy of `bob`'s guest record alone, which `bob_in_globex_is_a_guest`
names. One policy is left out by design: `carolNoPassword`, which is
written under rule 35 to show an exclusion that tests a system value.
-/

/-- The policies that the cases and theorems of the file use. -/
def policies : List Policy :=
  [policyOf alice, policyOf bob, policyOf carol, policyOf carolOnWiki, policyOf carolSuspended,
    policyOf dave, policyOf hana, policyOf ivy, policyOf erin, policyOf ziv, policyOf frank,
    policyOf gina, keyPolicy readKey bob, keyPolicy writeKey carol, keyPolicy writeKey bob,
    keyPolicy writeKey gina, keyPolicy writeKey alice, keyPolicy readKey alice,
    policyOf ⟨"bob", "bob@acme.com", [.guest "globex" [⟨.project "launch", .editor⟩]]⟩]

-- The last policy of the list can be defined too. The section above proves the others.
example : (policyOf ⟨"bob", "bob@acme.com",
    [.guest "globex" [⟨.project "launch", .editor⟩]]⟩).Definable := by decide +kernel

/-- **Every record an exclusion tests is one of `testedRecords`.** For each
policy of `policies`, each record of `Policy.excludedRecords` is in the
list. As the list is empty, no exclusion here tests a field of a named
record, and a record that is not passed changes no exclusion's answer. -/
theorem excludedRecords_tested :
    ∀ policy ∈ policies, ∀ record ∈ policy.excludedRecords, record ∈ testedRecords := by
  decide +kernel

/-- No exclusion of a policy of `policies` tests a derived value or a
system value. -/
theorem exclusions_test_no_value :
    ∀ policy ∈ policies, ∀ pattern ∈ policy.exclusions, ∀ pair ∈ pattern,
      ¬ (sourceOf pair.1 = .derived ∨ sourceOf pair.1 = .system) := by
  decide +kernel

/--
**Here, the entity check is the policy as written.** For each policy of
`policies`, whatever is passed or left out, an entity is allowed exactly
when the policy allows the gathered query
(`Policy.allowsEntity_iff_allows_of_passed`). A fact that is missing is
tested only by grants, which then give nothing.
-/
theorem allowsEntity_iff_allows_of_mem {policy : Policy} (hmem : policy ∈ policies)
    {message actor entity : Query} :
    policy.AllowsEntity message actor entity ↔ policy.Allows (gather message actor entity) :=
  Policy.allowsEntity_iff_allows_of_passed
    (fun record hrecord => by
      have hlisted := excludedRecords_tested policy hmem record hrecord
      simp [testedRecords] at hlisted)
    (fun pattern hpattern pair hpair hsource =>
      absurd hsource (exclusions_test_no_value policy hmem pattern hpattern pair hpair))

/-! ### How each signs in -/

/-- `alice`, through single sign-on with two-factor. -/
def aliceIn := person "alice" "sso" true [("@actor.email_verified", true)]
/-- `bob`, through single sign-on with two-factor. -/
def bobIn := person "bob" "sso" true [("@actor.email_verified", true)]
/-- `carol`, through single sign-on with two-factor. -/
def carolIn := person "carol" "sso" true [("@actor.email_verified", true)]
/-- `dave`, with a password and two-factor. -/
def daveIn := person "dave" "password" true [("@actor.email_verified", true)]
/-- `hana`, with a password and two-factor. -/
def hanaIn := person "hana" "password" true [("@actor.email_verified", true)]
/-- `ivy`, with a password and two-factor. -/
def ivyIn := person "ivy" "password" true [("@actor.email_verified", true)]
/-- `erin`, with a password and two-factor. -/
def erinIn := person "erin" "password" true [("@actor.email_verified", true)]
/-- `ziv`, with a password and two-factor. -/
def zivIn := person "ziv" "password" true [("@actor.email_verified", true)]
/-- `frank`, with a password and two-factor. -/
def frankIn := person "frank" "password" true [("@actor.email_verified", true)]

/-! ### The entities -/

/-- The organisation `acme` itself. -/
def acmeProfile := inAcme [("@id", "acme")]
/-- The settings of `acme`. -/
def acmeSettings := inAcme [("@id", "acme-settings")]
/-- The billing details of `acme`. -/
def acmeBilling := inAcme [("@id", "acme-billing")]
/-- `alice`'s membership of `acme`. -/
def aliceMembership := inAcme [("@id", "m1"), ("@user", "alice"), ("@role", "owner")]
/-- `bob`'s membership of `acme`. -/
def bobMembership := inAcme [("@id", "m2"), ("@user", "bob"), ("@role", "admin")]
/-- `carol`'s membership of `acme`. -/
def carolMembership := inAcme [("@id", "m3"), ("@user", "carol"), ("@role", "member")]
/-- `dave`'s guest membership of `acme`. -/
def daveMembership := inAcme [("@id", "m4"), ("@user", "dave"), ("@role", "guest")]
/-- Content of `acme` in a project, passed with the records of `acme` and of
the project. -/
def acmeContent (project visibility : Value) (archived : Bool) (fields : List (Key × Value)) :
    Query :=
  checked (("@org", "acme") :: ("@project", project) :: fields)
    (acmeRecord ++ projectRecord visibility archived)
/-- A project of `acme`: its field `project` is its own id. -/
def acmeProject (id visibility : Value) (archived : Bool) : Query :=
  acmeContent id visibility archived [("@id", id)]
/-- The open project `roadmap`. -/
def roadmap := acmeProject "roadmap" "open" false
/-- `roadmap` renamed. -/
def roadmapRenamed :=
  acmeContent "roadmap" "open" false [("@id", "roadmap"), ("@title", "Roadmap 2027")]
/-- `roadmap` archived. -/
def roadmapArchived := acmeProject "roadmap" "open" true
/-- The private project `secret`. -/
def secret := acmeProject "secret" "private" false
/-- `secret` made open by a save. -/
def secretOpened := acmeProject "secret" "open" false
/-- The open project `wiki`. -/
def wiki := acmeProject "wiki" "open" false
/-- `wiki` made private by a save. -/
def wikiHidden := acmeProject "wiki" "private" false
/-- A new project `p9`, open. -/
def newOpen := acmeProject "p9" "open" false
/-- A new project `p9`, private. -/
def newPrivate := acmeProject "p9" "private" false
/-- A document in `roadmap`. -/
def roadmapDoc := acmeContent "roadmap" "open" false [("@id", "d1")]
/-- The same document with its text changed. -/
def roadmapDocEdited := acmeContent "roadmap" "open" false [("@id", "d1"), ("@text", "v2")]
/-- A document in `roadmap` while it is archived. -/
def archivedDoc := acmeContent "roadmap" "open" true [("@id", "d1")]
/-- A file in `roadmap`. -/
def roadmapFile := acmeContent "roadmap" "open" false [("@id", "f1")]
/-- A document in `wiki`, in no folder, with `%under_folder` as worked out
for a message that names the folder `specs`. -/
def wikiDoc :=
  withDerived [("%under_folder", false)] (acmeContent "wiki" "open" false [("@id", "d3")])
/-- A document in the folder `specs` of `wiki`, with `%under_folder` as
worked out for a message that names `specs`. -/
def specsDoc := withDerived [("%under_folder", true)]
  (acmeContent "wiki" "open" false [("@id", "d20"), ("@folder", "specs")])
/-- A document in `specs/api/v2`, three folders down: its own folder is
`v2`, whose parent is `api`, whose parent is `specs`. -/
def deepDoc := withDerived [("%under_folder", true)]
  (acmeContent "wiki" "open" false [("@id", "d21"), ("@folder", "v2")])
/-- A document in `designs`, a folder beside `specs`, with `%under_folder`
as worked out for a message that names `specs`. -/
def designsDoc := withDerived [("%under_folder", false)]
  (acmeContent "wiki" "open" false [("@id", "d22"), ("@folder", "designs")])
/-- The same document, with `%under_folder` as worked out for a message
that names `designs`. -/
def designsDocUnderDesigns := withDerived [("%under_folder", true)] designsDoc
/-- A new document in the folder `specs`, in `wiki`, the project the folder
is in. -/
def newSpecsDoc := acmeContent "wiki" "open" false [("@id", "d30"), ("@folder", "specs")]
/-- A new document that names the folder `specs` and the private project
`secret`, which that folder is not in. -/
def specsDocInSecret :=
  acmeContent "secret" "private" false [("@id", "d31"), ("@folder", "specs")]
/-- A document of `roadmap` that names the folder `specs`, with
`%under_folder` as it would be worked out from that folder. -/
def specsDocInRoadmap := withDerived [("%under_folder", true)]
  (acmeContent "roadmap" "open" false [("@id", "d32"), ("@folder", "specs")])
/-- A document in `secret`. -/
def secretDoc := acmeContent "secret" "private" false [("@id", "d2")]
/-- The document of `secret` written as if it were in `roadmap`. -/
def secretDocMoved := acmeContent "roadmap" "open" false [("@id", "d2")]
/-- `carol`'s comment in `roadmap`. -/
def carolComment := acmeContent "roadmap" "open" false [("@id", "c1"), ("@author", "carol")]
/-- `carol`'s comment in `roadmap` while it is archived. -/
def archivedComment := acmeContent "roadmap" "open" true [("@id", "c1"), ("@author", "carol")]
/-- `bob`'s comment in `roadmap`. -/
def bobComment := acmeContent "roadmap" "open" false [("@id", "c2"), ("@author", "bob")]
/-- `carol`'s comment in `secret`. -/
def secretComment := acmeContent "secret" "private" false [("@id", "c9"), ("@author", "carol")]
/-- An invitation to `acme`. -/
def invitation (id invitee role state : Value) : Query :=
  inAcme [("@id", id), ("@invitee", invitee), ("@role", role), ("@state", state)]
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
def roadmapShare := acmeContent "roadmap" "open" false [("@id", "s1"), ("@user", "dave")]
/-- A share of the folder `specs` of `wiki` with `hana`. -/
def specsShare := acmeContent "wiki" "open" false
  [("@id", "s2"), ("@user", "hana"), ("@folder", "specs")]
/-- A share of the private project `secret`. -/
def secretShare := acmeContent "secret" "private" false [("@id", "s9"), ("@user", "zed")]
/-- `carol` named on `roadmap`. -/
def roadmapMember := acmeContent "roadmap" "open" false [("@id", "pm1"), ("@user", "carol")]
/-- `bob` named on `secret`. -/
def secretMember := acmeContent "secret" "private" false [("@id", "pm2"), ("@user", "bob")]
/-- An API key of `acme`, with its creator and stored state. -/
def keyRecord (id creator state : Value) : Query :=
  inAcme [("@id", id), ("@creator", creator), ("@key_state", state)]
/-- `bob`'s key, active. -/
def bobKeyRecord := keyRecord "k1" "bob" "active"
/-- `bob`'s key, revoked. -/
def bobKeyRevoked := keyRecord "k1" "bob" "revoked"
/-- `alice`'s key, active. -/
def aliceKeyRecord := keyRecord "k2" "alice" "active"
/-- An entry of the audit log of `acme`. -/
def auditEntry := inAcme [("@id", "a1")]
/-- The audit entry with its text changed. -/
def auditEntryEdited := inAcme [("@id", "a1"), ("@text", "changed")]
/-- The support grant of `acme`. -/
def acmeSupportGrant := inAcme [("@id", "sg1")]
/-- `dave`'s membership of `globex`. -/
def globexOwner := inGlobex [("@id", "m10"), ("@user", "dave"), ("@role", "owner")]
/-- Content of `globex` in a project, passed with the records of `globex` and
of the project. -/
def globexContent (project visibility : Value) (fields : List (Key × Value)) : Query :=
  checked (("@org", "globex") :: ("@project", project) :: fields)
    (globexRecord ++ projectRecord visibility false)
/-- The project `launch` of `globex`, private, and shared with guests. -/
def launch := globexContent "launch" "private" [("@id", "launch")]
/-- `launch` made open by a save. -/
def launchOpened := globexContent "launch" "open" [("@id", "launch")]
/-- A document in `launch`. -/
def launchDoc := globexContent "launch" "private" [("@id", "d10")]
/-- The same document with its text changed. -/
def launchDocEdited := globexContent "launch" "private" [("@id", "d10"), ("@text", "v2")]
/-- A document in `plans`, an open project of `globex` shared with nobody. -/
def plansDoc := globexContent "plans" "open" [("@id", "d11")]
/-- `carol`'s comment on `launch`. -/
def carolLaunchComment := globexContent "launch" "private" [("@id", "c10"), ("@author", "carol")]
/-- `bob`'s comment on `launch`. -/
def bobLaunchComment := globexContent "launch" "private" [("@id", "c12"), ("@author", "bob")]
/-- `carol`'s comment on `plans`. -/
def carolPlansComment := globexContent "plans" "open" [("@id", "c11"), ("@author", "carol")]
/-- The `roadmap` document of `acme`, written as if it were in `launch` of `globex`. -/
def roadmapDocMoved := globexContent "launch" "private" [("@id", "d1")]

/-! ### What the core is passed

The examples write the facts under their marked keys, as the core writes
them. `Policy.check` takes what is passed before the marks: the system
values the core fills, the fields of the actor's record, the entity's
fields, each record under its name, and the derived values. It checks the
names, and then gives the answer of the entity check, or an error that
names a name that breaks a condition, and no answer. It tests every name
the calling code passes, on seven conditions (`WellNamed`): each field of
the actor's record, of the entity and of each record has a field name,
each record has a field name for its name, no two records are passed under
one name, none is named `actor`, and each derived value's name is a name.
It does not test the names of the system values, which the core fills.
-/

/-- Names, each with a value, for a check of the names alone: the values are not
read. -/
def named (names : List String) : List (String × Value) :=
  names.map fun name => (name, .boolean true)

/-- The record of `acme`, as the application passes it, before the marks. -/
def acmeFields : List (String × Value) :=
  [("sso", "optional"), ("two_factor", "optional"), ("standing", "good"), ("guests", "allowed")]

-- `carol` reads the `roadmap` document, with `org` and `project` passed by name.
example : (policyOf carol).check (message "load" "document")
    [("sign_in", "sso"), ("two_factor", true)] [("id", "carol"), ("email_verified", true)]
    [("org", "acme"), ("project", "roadmap"), ("id", "d1")]
    [("org", acmeFields), ("project", [("visibility", "open"), ("archived", false)])]
    [("address_allowed", true)] = .ok true := by decide

-- The seven conditions hold of every name the analysis passes, taken together: the
-- fields of the actor's record, the fields of an entity, both records with their fields,
-- and the derived values.
example : WellNamed (named ["email_verified", "id", "key", "key_state"])
    (named ["author", "creator", "expires_at", "folder", "id", "invitee", "key_state", "org",
      "project", "role", "state", "text", "title", "user"])
    [("org", named ["guests", "sso", "standing", "two_factor"]),
      ("project", named ["archived", "visibility"])]
    (named ["address_allowed", "guest_current", "invitation_current", "invitee_in_domain",
      "key_current", "last_owner", "org_changed", "place_changed", "seat_free",
      "support_current", "under_folder"]) := by decide

-- A field of the entity named `org.guests` would be written under the key of the field
-- `guests` of the record `org`. The record `org` is not passed here, so the field would be
-- the only value of that key. The check gives an error that names it, and no answer.
example : (policyOf dave).check (message "load" "document")
    [("sign_in", "password"), ("two_factor", true)] [("id", "dave"), ("email_verified", true)]
    [("org", "acme"), ("project", "roadmap"), ("id", "d1"), ("org.guests", "allowed")]
    [("project", [("visibility", "open"), ("archived", false)])]
    [("address_allowed", true), ("guest_current", true)] = .error (.field "org.guests") := by
  decide

/-! ## The closed organisation -/

/-! ### Rule 1: Nothing of an organisation is reached without a record in it (Covered) -/

-- `alice` holds a record in `acme` alone. She reads `acme`, and nothing of `globex`.
example : (policyOf alice).AllowsOperation (message "load" "document") aliceIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf alice).AllowsOperation (message "load" "document") aliceIn
    (.load plansDoc) := by decide
-- A message cannot state the organisation: `@org` is read from the entity alone.
example : ¬ (policyOf alice).AllowsOperation (message "load" "document" [("@org", "acme")])
    aliceIn (.load plansDoc) := by decide
-- `erin` holds an invitation only. She reads none of the projects of `acme`.
example : ¬ (policyOf erin).AllowsOperation (message "load" "document") erinIn
    (.load roadmapDoc) := by decide
-- `gina` holds nothing, and reaches nothing.
example : ¬ (policyOf gina).AllowsOperation (message "load" "organisation")
    (person "gina" "sso" true []) (.load acmeProfile) := by decide

/--
**The boundary for one actor of the world**, from `entity_org_of_allowsEntity`:
for every message, and every actor query that gives no `@org`, an entity
the policy of `alice` allows is in `acme`.
-/
theorem alice_reaches_only_acme {message actor entity : Query}
    (hactor : actor "@org" = none)
    (h : (policyOf alice).AllowsEntity message actor entity) :
    entity "@org" = some "acme" := by
  obtain ⟨record, hrecord, hget⟩ := entity_org_of_allowsEntity (by decide) hactor h
  simp only [alice, List.mem_singleton] at hrecord
  subst hrecord
  exact hget

/-! ### Rule 2: A member who is a guest elsewhere has there a guest's reach only (Covered) -/

-- `bob` is an admin of `acme`, and a guest who edits `launch` in `globex`.
example : (policyOf bob).AllowsOperation (message "load" "membership") bobIn
    (.load carolMembership) := by decide
example : (policyOf bob).AllowsOperation (message "save" "document") bobIn
    (.update launchDoc launchDocEdited) := by decide
-- In `globex` his role in `acme` counts for nothing: not the member list, not `plans`.
example : ¬ (policyOf bob).AllowsOperation (message "load" "membership") bobIn
    (.load globexOwner) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "load" "document") bobIn
    (.load plansDoc) := by decide

/-- For every query in `globex` that the policy of `bob` allows, the policy
of his guest record alone allows it (`allows_records_in_of_allows_reach`). -/
theorem bob_in_globex_is_a_guest {query : Query} (horg : query "@org" = some "globex")
    (h : (policyOf bob).Allows query) :
    (policyOf ⟨"bob", "bob@acme.com",
      [.guest "globex" [⟨.project "launch", .editor⟩]]⟩).Allows query :=
  allows_records_in_of_allows_reach (by decide) horg h

/-! ### Rule 3: An update never moves an entity to another organisation (Derived value)

The derived value: `%org_changed`, `false` when the update writes the
`org` that is stored, worked out from the stored entity and the entity to
be written. It is passed with each of the two. A create has nothing stored
to change, so for a create it is `false`. Every save asks for `false`,
so a save without it is refused. Which fields an update changes is worked
out by the application: an update is two separate checks
(`Policy.AllowsOperation.update_mix`), and the rule cannot relate `@org` as
stored to `@org` as written (`Policy.no_policy_relates_two_keys`).
-/

-- The rule itself cannot see the move: if the value says `false`, `bob` moves a
-- document of `acme` into `launch` of `globex`, as he may write the one and leave
-- behind the other.
example : (policyOf bob).AllowsOperation (message "save" "document") bobIn
    (.update roadmapDoc roadmapDocMoved) :=
  Policy.AllowsOperation.update_mix (by decide : (policyOf bob).AllowsOperation
      (message "save" "document") bobIn (.update roadmapDoc roadmapDocEdited))
    (by decide : (policyOf bob).AllowsOperation (message "save" "document") bobIn
      (.update launchDoc roadmapDocMoved))
-- Worked out, the value refuses the move.
example : ¬ (policyOf bob).AllowsOperation (message "save" "document") bobIn
    (.update (withDerived [("%org_changed", true)] roadmapDoc)
      (withDerived [("%org_changed", true)] roadmapDocMoved)) := by decide
-- A grant asks for it, so with the value left out the save is refused.
example : ¬ (policyOf bob).AllowsOperation (message "save" "document") bobIn
    (.update (leaveOut "%org_changed" roadmapDoc) (leaveOut "%org_changed" roadmapDocMoved)) := by
  decide
-- A message that states the value is not read.
example : ¬ (policyOf bob).AllowsOperation (message "save" "document" [("%org_changed", false)])
    bobIn
    (.update (leaveOut "%org_changed" roadmapDoc) (leaveOut "%org_changed" roadmapDocMoved)) :=
  by decide

/-! ### Rule 4: A manager copies a project they reach, only within its organisation (Covered) -/

example : (policyOf bob).AllowsEntity (message "copy" "project" [("target_org", "acme")])
    bobIn roadmap := by decide
-- Not into `globex`, where `bob` is a guest.
example : ¬ (policyOf bob).AllowsEntity (message "copy" "project" [("target_org", "globex")])
    bobIn roadmap := by decide
-- Not a private project he is not named on: a copy reads it.
example : ¬ (policyOf bob).AllowsEntity (message "copy" "project" [("target_org", "acme")])
    bobIn secret := by decide
-- A member copies nothing.
example : ¬ (policyOf carol).AllowsEntity (message "copy" "project" [("target_org", "acme")])
    carolIn roadmap := by decide

/-! ## The organisation, its members and their roles -/

/-! ### Rule 5: Every member reads the profile and the member list; a guest does not (Covered) -/

example : (policyOf carol).AllowsOperation (message "load" "organisation") carolIn
    (.load acmeProfile) := by decide
-- A list: each membership is checked with the message that loads one membership.
example : ids ((policyOf carol).visible (message "load" "membership") carolIn
      [aliceMembership, bobMembership, daveMembership, globexOwner]) =
    ids [aliceMembership, bobMembership, daveMembership] := by decide
example : (policyOf dave).visible (message "load" "membership") daveIn
    [aliceMembership, bobMembership] = [] := by decide

/-! ### Rule 6: Managers administer: the settings, and reading the audit log (Covered)

The rows of `roleTable` that every manager has and no member has: reading
and changing the settings, reading the audit log, reading invitations,
shares and keys.
-/

example : (policyOf bob).AllowsOperation (message "save" "settings") bobIn
    (.update acmeSettings acmeSettings) := by decide
example : (policyOf bob).AllowsOperation (message "load" "audit") bobIn (.load auditEntry) :=
  by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "settings") carolIn
    (.update acmeSettings acmeSettings) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "audit") carolIn
    (.load auditEntry) := by decide

/-! ### Rule 7: Roles change only by the role table (Covered)

An owner changes a membership of `owner`, `admin` or `member` to any of
them. An admin changes one of `admin` or `member` to either. A member
changes none. The role the membership holds is its stored field `@role`;
the role asked for is the message key `new_role`. The table has no row for
a guest's membership, and none that gives a role above the actor's own, so
nobody raises their own role and no guest is given a role by a change of
role.
-/

example : (policyOf alice).AllowsEntity (message "setRole" "membership" [("new_role", "owner")])
    aliceIn bobMembership := by decide
example : (policyOf bob).AllowsEntity (message "setRole" "membership" [("new_role", "admin")])
    bobIn carolMembership := by decide
example : ¬ (policyOf bob).AllowsEntity (message "setRole" "membership" [("new_role", "owner")])
    bobIn carolMembership := by decide
example : ¬ (policyOf bob).AllowsEntity (message "setRole" "membership" [("new_role", "member")])
    bobIn aliceMembership := by decide
example : (policyOf bob).AllowsEntity (message "setRole" "membership" [("new_role", "member")])
    bobIn bobMembership := by decide
example : ¬ (policyOf bob).AllowsEntity (message "setRole" "membership" [("new_role", "owner")])
    bobIn bobMembership := by decide
example : ¬ (policyOf carol).AllowsEntity (message "setRole" "membership" [("new_role", "admin")])
    carolIn carolMembership := by decide
example : ¬ (policyOf alice).AllowsEntity (message "setRole" "membership" [("new_role", "admin")])
    aliceIn daveMembership := by decide

/-! ### Rule 8: The last owner can neither leave, be removed, nor lose the role (Derived value)

The derived value: `%last_owner`, `false` unless the membership is an
owner's and no other owner is left, worked out from the memberships of the
organisation. It is a count of the organisation's owners, which no fact
stored on one membership holds, and which a check on one entity at a time
does not see. Every pattern that removes, suspends or changes a membership
asks for `false`.
-/

example : (policyOf alice).AllowsOperation (message "remove" "membership") aliceIn
    (.remove aliceMembership) := by decide
example : ¬ (policyOf alice).AllowsOperation (message "remove" "membership") aliceIn
    (.remove (withDerived [("%last_owner", true)] aliceMembership)) := by decide
example : ¬ (policyOf alice).AllowsEntity
    (message "setRole" "membership" [("new_role", "admin")])
    aliceIn (withDerived [("%last_owner", true)] aliceMembership) := by decide
-- Left out, the grant gives nothing.
example : ¬ (policyOf alice).AllowsOperation (message "remove" "membership") aliceIn
    (.remove (leaveOut "%last_owner" aliceMembership)) := by decide

/-! ### Rule 9: A member or a guest may leave the organisation (Covered) -/

example : (policyOf carol).AllowsOperation (message "remove" "membership") carolIn
    (.remove carolMembership) := by decide
example : (policyOf dave).AllowsOperation (message "remove" "membership") daveIn
    (.remove daveMembership) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "remove" "membership") carolIn
    (.remove bobMembership) := by decide
example : ¬ (policyOf dave).AllowsOperation (message "remove" "membership") daveIn
    (.remove carolMembership) := by decide

/-! ### Rule 10: An owner removes anyone; an admin removes anyone but an owner (Covered) -/

example : (policyOf bob).AllowsOperation (message "remove" "membership") bobIn
    (.remove carolMembership) := by decide
example : (policyOf bob).AllowsOperation (message "remove" "membership") bobIn
    (.remove daveMembership) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "remove" "membership") bobIn
    (.remove aliceMembership) := by decide
example : (policyOf alice).AllowsOperation (message "remove" "membership") aliceIn
    (.remove bobMembership) := by decide

/-! ### Rule 11: An owner suspends or reinstates anyone; an admin anyone but an owner (Covered) -/

example : (policyOf bob).AllowsEntity (message "suspend" "membership") bobIn carolMembership :=
  by decide
example : (policyOf bob).AllowsEntity (message "reinstate" "membership") bobIn
    carolMembership := by decide
example : ¬ (policyOf bob).AllowsEntity (message "suspend" "membership") bobIn
    aliceMembership := by decide
example : (policyOf alice).AllowsEntity (message "suspend" "membership") aliceIn
    bobMembership := by decide
example : ¬ (policyOf carol).AllowsEntity (message "suspend" "membership") carolIn
    bobMembership := by decide

/-! ### Rule 12: A suspended member reaches nothing of the organisation (Covered)

The suspended membership gives an exclusion of its organisation, `@org`,
around the whole reach, so no other record there gives anything back: not
a guest's access, not an invitation. Every entity has the field `org`.
-/

example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf carolSuspended).AllowsOperation (message "load" "document") carolIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf carolSuspended).AllowsEntity (message "accept" "invitation") carolIn
    carolAsGuest := by decide

/-! ## Invitations -/

/-! ### Rule 13: Managers invite, offering only a role they may give (Covered) -/

example : (policyOf bob).AllowsOperation (message "save" "invitation") bobIn
    (.create (newInvitation "admin")) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "invitation") bobIn
    (.create (newInvitation "owner")) := by decide
example : (policyOf alice).AllowsOperation (message "save" "invitation") aliceIn
    (.create (newInvitation "owner")) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "invitation") carolIn
    (.create (newInvitation "member")) := by decide

/-! ### Rule 14: An invitation is accepted only by the person it was sent to (Covered) -/

example : (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn erinInvitation :=
  by decide
example : ¬ (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn daveAsGuest :=
  by decide
example : ¬ (policyOf bob).AllowsEntity (message "accept" "invitation") bobIn erinInvitation :=
  by decide

/-! ### Rule 15: An invitation is accepted only from a verified address (Covered)

`@actor.email_verified`, stored on the user, is asked for as `true`, so a
value of `false` refuses. So does a record `actor` without the field. The
actor's record is always passed, so a field it lacks is absent, not left
out, and only a grant tests this one.
-/

example : (policyOf erin).AllowsEntity (message "accept" "invitation")
    (person "erin" "password" true [("@actor.email_verified", true)]) erinInvitation := by
  decide

example : ¬ (policyOf erin).AllowsEntity (message "accept" "invitation")
    (person "erin" "password" true [("@actor.email_verified", false)]) erinInvitation := by
  decide
example : ¬ (policyOf erin).AllowsEntity (message "accept" "invitation")
    (person "erin" "password" true []) erinInvitation := by decide

/-! ### Rule 16: Only a pending invitation is accepted, or revoked (Covered) -/

example : ¬ (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn erinAccepted :=
  by decide
example : ¬ (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn erinRevoked :=
  by decide
example : (policyOf bob).AllowsEntity (message "revoke" "invitation") bobIn erinInvitation :=
  by decide
example : ¬ (policyOf bob).AllowsEntity (message "revoke" "invitation") bobIn erinAccepted :=
  by decide
example : ¬ (policyOf carol).AllowsEntity (message "revoke" "invitation") carolIn
    erinInvitation := by decide

/-! ### Rule 17: An invitation expires (Derived value)

The derived value: `%invitation_current`, `true` while the time of the
check is before the invitation's stored expiry. No policy reads the clock
(`no_policy_checks_expiry`).
-/

example : (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn
    (withDerived [("%invitation_current", true)] erinInvitation) := by decide
example : ¬ (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn
    (withDerived [("%invitation_current", false)] erinInvitation) := by decide
example : ¬ (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn
    (leaveOut "%invitation_current" erinInvitation) := by decide

/-! ### Rule 18: A member's invitation goes only to the organisation's email domain (Derived value)

The derived value: `%invitee_in_domain`, `true` when the organisation sets
no domain or the invitee's address ends with it, worked out from the
invitation's `invitee` and the domain stored on the organisation. The limit
is on invitations to a member's role. A guest's invitation is not held to
it: a guest is from outside. No policy tests the end of a text
(`no_policy_tests_email_domain`).
-/

example : (policyOf bob).AllowsOperation (message "save" "invitation") bobIn
    (.create (withDerived [("%invitee_in_domain", true)] (newInvitation "member"))) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "invitation") bobIn
    (.create (withDerived [("%invitee_in_domain", false)] (newInvitation "member"))) := by decide
example : (policyOf bob).AllowsOperation (message "save" "invitation") bobIn
    (.create (withDerived [("%invitee_in_domain", false)] (newInvitation "guest"))) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "invitation") bobIn
    (.create (leaveOut "%invitee_in_domain" (newInvitation "member"))) := by decide

/-! ### Rule 19: A member joins only while a seat is free; a guest takes no seat (Derived value)

The derived value: `%seat_free`, `true` while the members of the
organisation are fewer than the seats it bought, worked out from its
memberships and its plan. It is a count compared with a number
(`no_policy_checks_seats`).
-/

example : (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn
    (withDerived [("%seat_free", true)] erinInvitation) := by decide
example : ¬ (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn
    (withDerived [("%seat_free", false)] erinInvitation) := by decide
example : (policyOf dave).AllowsEntity (message "accept" "invitation") daveIn
    (withDerived [("%seat_free", false)] daveAsGuest) := by decide
example : ¬ (policyOf erin).AllowsEntity (message "accept" "invitation") erinIn
    (leaveOut "%seat_free" erinInvitation) := by decide

/-! ### Rule 20: A member of one organisation joins another only as a guest (Covered)

A limit of one is not a count: the membership the actor holds, in any
organisation, takes away accepting a member's role (`Record.takes`), which
the exclusion tests on the invitation's stored `@role`. Every invitation
has a role. No fact is asked of the actor. A guest who is a member of no
organisation may accept a member's role: that is how a guest becomes a
member.
-/

example : (policyOf dave).AllowsEntity (message "accept" "invitation") daveIn daveAsGuest :=
  by decide
example : ¬ (policyOf dave).AllowsEntity (message "accept" "invitation") daveIn daveAsMember :=
  by decide
example : (policyOf ziv).AllowsEntity (message "accept" "invitation") zivIn zivAsAdmin :=
  by decide

/-! ## Projects and their content -/

/-! ### Rule 21: Members read, write and comment on open projects, and create them open (Covered) -/

example : (policyOf carol).AllowsOperation (message "save" "document") carolIn
    (.update roadmapDoc roadmapDocEdited) := by decide
example : (policyOf carol).AllowsOperation (message "save" "file") carolIn
    (.create roadmapFile) := by decide
example : (policyOf carol).AllowsOperation (message "save" "project") carolIn
    (.create newOpen) := by decide
example : (policyOf carol).AllowsOperation (message "save" "comment") carolIn
    (.create carolComment) := by decide
-- A guest who views `roadmap` reads it and does not write it.
example : (policyOf dave).AllowsOperation (message "load" "document") daveIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf dave).AllowsOperation (message "save" "document") daveIn
    (.update roadmapDoc roadmapDocEdited) := by decide

/-! ### Rule 22: A private project is reached only by the members named on it (Covered) -/

example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load secretDoc) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "load" "document") bobIn
    (.load secretDoc) := by decide
-- Not even the owner, unless named.
example : ¬ (policyOf alice).AllowsOperation (message "load" "project") aliceIn
    (.load secret) := by decide

/-! ### Rule 23: A manager who reaches a project names people on it, and removes them (Covered)

A `projectMember` record names a member on a project. The records naming a
member are what `Record.member` lists as the private projects.
-/

example : (policyOf bob).AllowsOperation (message "save" "projectMember") bobIn
    (.create roadmapMember) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "projectMember") bobIn
    (.create secretMember) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "projectMember") carolIn
    (.create roadmapMember) := by decide

/-! ### Rule 24: Only a manager reaching a project changes its visibility or archives it (Covered)

Also unarchives and deletes it. A project is created open; a manager who
reaches it makes it private.

The rule rests on the application. For a project, the application itself
passes the project's id as `@project`, and the project's own `visibility`
and `archived` as the record `project`. The sender does not write
`@project` on a project. A policy cannot check that a field is the
entity's own id, as no policy relates two keys
(`Policy.no_policy_relates_two_keys`).
-/

example : (policyOf bob).AllowsEntity (message "setVisibility" "project") bobIn roadmap :=
  by decide
example : (policyOf bob).AllowsEntity (message "archive" "project") bobIn roadmap := by decide
example : (policyOf bob).AllowsEntity (message "unarchive" "project") bobIn roadmapArchived :=
  by decide
example : (policyOf bob).AllowsOperation (message "remove" "project") bobIn (.remove roadmap) :=
  by decide
example : ¬ (policyOf bob).AllowsEntity (message "setVisibility" "project") bobIn secret :=
  by decide
example : ¬ (policyOf carol).AllowsEntity (message "setVisibility" "project") carolIn secret :=
  by decide
example : ¬ (policyOf carol).AllowsEntity (message "archive" "project") carolIn roadmap :=
  by decide
-- Nobody creates a project private, the owner included.
example : (policyOf alice).AllowsOperation (message "save" "project") aliceIn
    (.create newOpen) := by decide
example : ¬ (policyOf alice).AllowsOperation (message "save" "project") aliceIn
    (.create newPrivate) := by decide
-- Nor does `carol`, named on the private project `secret`, with the facts as the
-- application passes them: the new project `p9` has `@project: p9`.
example : ¬ (policyOf carol).AllowsOperation (message "save" "project") carolIn
    (.create newPrivate) := by decide

/-- The new project `p9` with the facts as they must never be passed: its
field `project` is written as `secret`, the id of another project. -/
def newPrivateAsSecret := acmeContent "secret" "private" false [("@id", "p9")]

-- What this shows: if the sender could write `@project` on a project, `carol` would
-- create a private project, as `p9` would match her scope of `secret`. The check
-- allows it. The application keeps it out by passing a project's own id as `@project`.
example : (policyOf carol).AllowsOperation (message "save" "project") carolIn
    (.create newPrivateAsSecret) := by decide

/-! ### Rule 25: A save changes no project's visibility, nor where content is (Derived value)

The derived value: `%place_changed`, `false` when the save leaves as stored
a project's `visibility` and `archived`, and the project and folder a
document, file or comment is in, worked out from the stored entity and the
entity to be written. It is passed with each of the two. A create has
nothing stored to change, so for a create it is `false`: where a new
entity may be put is decided by the scopes its own facts match. Every save
asks for `false`. The rule cannot see it: a member named on a private project
saves it in the private scope and in the open scope, so the stored side
matches one and the written side the other
(`Policy.AllowsOperation.update_mix`).
-/

-- With the value `false` on both sides, `carol` opens `secret`, hides `wiki` once named
-- on it, and moves a document out of `secret`: each side of each update is one she may
-- touch.
example : (policyOf carol).AllowsOperation (message "save" "project") carolIn
    (.update secret secretOpened) :=
  Policy.AllowsOperation.update_mix (by decide : (policyOf carol).AllowsOperation
      (message "save" "project") carolIn (.update secret secret))
    (by decide : (policyOf carol).AllowsOperation (message "save" "project") carolIn
      (.update roadmap secretOpened))
example : (policyOf carolOnWiki).AllowsOperation (message "save" "project") carolIn
    (.update wiki wikiHidden) := by decide
example : (policyOf carol).AllowsOperation (message "save" "document") carolIn
    (.update secretDoc secretDocMoved) := by decide
-- With the value worked out, each is refused, and an ordinary edit is not.
example : ¬ (policyOf carol).AllowsOperation (message "save" "project") carolIn
    (.update (withDerived [("%place_changed", true)] secret)
      (withDerived [("%place_changed", true)] secretOpened)) := by decide
example : ¬ (policyOf carolOnWiki).AllowsOperation (message "save" "project") carolIn
    (.update (withDerived [("%place_changed", true)] wiki)
      (withDerived [("%place_changed", true)] wikiHidden)) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "document") carolIn
    (.update (withDerived [("%place_changed", true)] secretDoc)
      (withDerived [("%place_changed", true)] secretDocMoved)) := by decide
example : (policyOf carol).AllowsOperation (message "save" "project") carolIn
    (.update roadmap roadmapRenamed) := by decide
-- Left out, the grant gives nothing.
example : ¬ (policyOf carol).AllowsOperation (message "save" "project") carolIn
    (.update (leaveOut "%place_changed" roadmap) (leaveOut "%place_changed" roadmapRenamed)) :=
  by decide

/-! ### Rule 26: An archived project's content is read-only (Covered)

Every write of content asks for `@project.archived: false`, stored on the
project. A manager unarchives it (rule 24).
-/

example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load archivedDoc) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "document") carolIn
    (.update archivedDoc archivedDoc) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "project") carolIn
    (.update roadmapArchived roadmapArchived) := by decide
-- Nor does a manager remove a comment there, until the project is unarchived.
example : ¬ (policyOf bob).AllowsOperation (message "remove" "comment") bobIn
    (.remove archivedComment) := by decide

/-! ### Rule 27: Access to a folder reaches all that is under it, to any depth (Derived value)

What lies directly in a shared folder is reached by the stored `@folder`
(rule 30). What lies deeper is reached this way. The message names the
folder the guest acts under, as `folder: specs`, and the patterns a share
of a folder gives ask for that value. The derived value: `%under_folder`,
`true` when the entity lies under the folder the message names, at any
depth, worked out by following the stored links from the folder the entity
is in (`@folder`) to its parent, and so on up. A comment's `@folder` is the
folder of the document or file it is on. A project lies in no folder, so
for a project the value is `false`. A key holds no list, so the folders an
entity is under are not facts. A guest who names a folder not shared with
them is refused, and so is one who names a shared folder for an entity
outside it.
-/

/-- The message of a guest who loads a document under the folder `specs`.
A list of documents under the folder checks each with it: it asks to load
one document, and names the folder the guest acts under. -/
def underSpecs := message "load" "document" [("folder", "specs")]

example : ids ((policyOf hana).visible underSpecs hanaIn
      [specsDoc, deepDoc, designsDoc, wikiDoc]) =
    ids [specsDoc, deepDoc] := by decide
-- With a load that names no folder, the share reaches only what lies directly in the
-- folder: the message of a load keeps what the sender names of what they act under.
example : ids ((policyOf hana).visible (message "load" "document") hanaIn
      [specsDoc, deepDoc, designsDoc, wikiDoc]) =
    ids [specsDoc] := by decide
-- A shared folder named, for an entity outside it.
example : ¬ (policyOf hana).AllowsOperation underSpecs hanaIn (.load designsDoc) := by decide
-- A folder named that is not shared with her, for an entity under it.
example : ¬ (policyOf hana).AllowsOperation (message "load" "document" [("folder", "designs")])
    hanaIn (.load designsDocUnderDesigns) := by decide
-- A document in a sub-folder is reached only with the folder named and
-- `%under_folder: true`. With no folder named, it is refused.
example : (policyOf hana).AllowsOperation underSpecs hanaIn (.load deepDoc) := by decide
example : ¬ (policyOf hana).AllowsOperation (message "load" "document") hanaIn
    (.load deepDoc) := by decide
example : ¬ (policyOf hana).AllowsOperation underSpecs hanaIn
    (.load (withDerived [("%under_folder", false)] deepDoc)) := by decide
-- Left out, the grant gives nothing.
example : ¬ (policyOf hana).AllowsOperation underSpecs hanaIn
    (.load (leaveOut "%under_folder" deepDoc)) := by decide
-- A project lies in no folder: for `wiki` the value is `false`.
example : ¬ (policyOf hana).AllowsOperation (message "load" "project" [("folder", "specs")])
    hanaIn (.load (withDerived [("%under_folder", false)] wiki)) := by decide
-- A message that states the value is not read.
example : ¬ (policyOf hana).AllowsOperation
    (message "load" "document" [("folder", "specs"), ("%under_folder", true)]) hanaIn
    (.load designsDoc) := by decide

/-! ### Rule 28: Only its author edits a comment, or deletes it, member or guest (Covered) -/

example : (policyOf carol).AllowsOperation (message "save" "comment") carolIn
    (.update carolComment carolComment) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "comment") carolIn
    (.update bobComment carolComment) := by decide
example : (policyOf carol).AllowsOperation (message "remove" "comment") carolIn
    (.remove carolLaunchComment) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "remove" "comment") carolIn
    (.remove bobLaunchComment) := by decide

/-! ### Rule 29: Managers remove any comment in the projects they reach (Covered) -/

example : (policyOf bob).AllowsOperation (message "remove" "comment") bobIn
    (.remove carolComment) := by decide
-- Not in a private project he cannot read.
example : ¬ (policyOf bob).AllowsOperation (message "remove" "comment") bobIn
    (.remove secretComment) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "comment") bobIn
    (.update carolComment carolComment) := by decide

/-! ## Guests -/

/-! ### Rule 30: A guest reaches only what is shared with them (Covered)

A share of a project is decided by the stored `@project`, and a share of a
folder, for what lies directly in it, by the stored `@folder`, with the
project the folder is in. How far below a shared folder the share reaches
is rule 27.
-/

-- A list checks each entity it returns as the load of that entity. A list of
-- documents checks each with the message that loads one document, and a list of
-- files each with the message that loads one file.
example : ids ((policyOf dave).visible (message "load" "document") daveIn
      [roadmapDoc, wikiDoc, secretDoc]) =
    ids [roadmapDoc] := by decide
example : ids ((policyOf dave).visible (message "load" "file") daveIn [roadmapFile]) =
    ids [roadmapFile] := by decide
example : ¬ (policyOf dave).AllowsOperation (message "load" "organisation") daveIn
    (.load acmeProfile) := by decide
example : ¬ (policyOf dave).AllowsOperation (message "load" "share") daveIn
    (.load roadmapShare) := by decide
-- `hana` reads a document directly in `specs` with no folder named and no derived
-- value, and is refused one in another folder.
example : (policyOf hana).AllowsOperation (message "load" "document") hanaIn
    (.load (leaveOut "%under_folder" specsDoc)) := by decide
example : ¬ (policyOf hana).AllowsOperation (message "load" "document") hanaIn
    (.load (leaveOut "%under_folder" designsDoc)) := by decide
-- A document of another project, with `%under_folder` worked out as `false`.
example : ¬ (policyOf hana).AllowsOperation underSpecs hanaIn
    (.load (withDerived [("%under_folder", false)] roadmapDoc)) := by decide
-- The same with `%under_folder` left out.
example : ¬ (policyOf hana).AllowsOperation underSpecs hanaIn (.load roadmapDoc) := by decide

-- A share of a folder names the project the folder is in. `ivy` edits the folder
-- `specs`, and writes a new document in it.
example : (policyOf ivy).AllowsOperation (message "save" "document") ivyIn
    (.create newSpecsDoc) := by decide
-- She is refused one that names the folder and the private project `secret`: a policy
-- cannot check that a folder is in the project an entity names, so the pattern asks for
-- the project the share's record names.
example : ¬ (policyOf ivy).AllowsOperation (message "save" "document") ivyIn
    (.create specsDocInSecret) := by decide
-- Nor does `hana` read a document of `roadmap` that names the folder, by the stored
-- folder or with the folder named.
example : ¬ (policyOf hana).AllowsOperation (message "load" "document") hanaIn
    (.load specsDocInRoadmap) := by decide
example : ¬ (policyOf hana).AllowsOperation underSpecs hanaIn (.load specsDocInRoadmap) := by
  decide

/-! ### Rule 31: A guest who views reads and comments; a guest who edits also writes (Covered) -/

example : (policyOf carol).AllowsOperation (message "save" "comment") carolIn
    (.create carolLaunchComment) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "document") carolIn
    (.update launchDoc launchDocEdited) := by decide
example : (policyOf bob).AllowsOperation (message "save" "document") bobIn
    (.update launchDoc launchDocEdited) := by decide
-- A guest saves no project, so does not open one.
example : ¬ (policyOf bob).AllowsOperation (message "save" "project") bobIn
    (.update launch launchOpened) := by decide

/-! ### Rule 32: A guest's access expires (Derived value)

The derived value: `%guest_current`, `true` while the time of the check is
before the stored expiry of the actor's guest access in the entity's
organisation, or the access has none. No policy reads the clock
(`no_policy_checks_expiry`).
-/

example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load (withDerived [("%guest_current", true)] launchDoc)) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load (withDerived [("%guest_current", false)] launchDoc)) := by decide
example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load (withDerived [("%guest_current", false)] roadmapDoc)) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load (leaveOut "%guest_current" launchDoc)) := by decide

/-! ### Rule 33: Managers share a project or folder they reach, and end the share (Covered)

A share of a folder is in the folder's project, and is decided as a share
of the project.
-/

example : (policyOf bob).AllowsOperation (message "save" "share") bobIn
    (.create roadmapShare) := by decide
example : (policyOf bob).AllowsOperation (message "save" "share") bobIn
    (.create specsShare) := by decide
example : (policyOf bob).AllowsOperation (message "remove" "share") bobIn
    (.remove roadmapShare) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "share") bobIn
    (.create secretShare) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "share") carolIn
    (.create roadmapShare) := by decide

/-! ### Rule 34: An organisation may bar guests altogether (Covered)

Every guest's pattern, and a guest's invitation, asks for
`@org.guests: allowed`, stored on the organisation.
-/

/-- The `roadmap` document, with `acme` barring guests. -/
def roadmapDocBarred : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (orgRecord "optional" "optional" "good" "barred" ++ projectRecord "open" false)

example : ¬ (policyOf dave).AllowsOperation (message "load" "document") daveIn
    (.load roadmapDocBarred) := by decide
example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load roadmapDocBarred) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "invitation") bobIn
    (.create (inAcmeWith "optional" "optional" "good" "barred"
      [("@id", "inv9"), ("@invitee", "zoe@x.com"), ("@role", "guest"), ("@state", "pending")])) :=
  by decide

/-- The `roadmap` document with no record of its organisation passed: no
`@org.` and no field of `org`. The record counts as left out. -/
def roadmapDocNoOrg : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")] (projectRecord "open" false)

/-- The `roadmap` document with the record `org` passed with no fields, as
a record that does not exist is passed: the key `@org.` alone. -/
def roadmapDocEmptyOrg : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (([("@org.", true)] : List (Key × Value)) ++ projectRecord "open" false)

-- No exclusion tests a field of `org` (`excludedRecords_tested`), so a record `org`
-- that is not passed does not count as met anywhere: the grant that asks for
-- `@org.guests: allowed` gives nothing, and `dave`, a guest, is refused.
example : leftOut (gather (message "load" "document") daveIn roadmapDocNoOrg) "@org.guests" =
    true := by decide
example : ¬ (policyOf dave).AllowsOperation (message "load" "document") daveIn
    (.load roadmapDocNoOrg) := by decide
-- Passed with no fields, the record is not left out, and has no `guests`: the grant
-- on the safe value gives nothing, and `dave` is refused.
example : leftOut (gather (message "load" "document") daveIn roadmapDocEmptyOrg) "@org.guests" =
    false := by decide
example : ¬ (policyOf dave).AllowsOperation (message "load" "document") daveIn
    (.load roadmapDocEmptyOrg) := by decide
-- A member's reading asks nothing of `guests`, and `carol` signed in with single sign-on
-- and two-factor meets the sign-in gate by her own sign-in. She reads either way.
example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load roadmapDocNoOrg) := by decide
example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load roadmapDocEmptyOrg) := by decide

/-! ## Sign-in, network and standing -/

/-! ### Rule 35: Where single sign-on is required, a member must sign in with it (Covered)

A guest signs in through their own organisation, and is not held to it.
Each grant asks for `@org.sso: optional` or `$sign_in: sso`, so a
missing or unknown way of signing in is refused. How the person signed in
is a system value: the core fills it, and the application cannot pass it.
-/

/-- The `roadmap` document, with `acme` requiring single sign-on. -/
def roadmapDocSso : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (orgRecord "required" "optional" "good" "allowed" ++ projectRecord "open" false)

example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load roadmapDocSso) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "document")
    (person "carol" "password" true []) (.load roadmapDocSso) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "document")
    (person "carol" "magiclink" true []) (.load roadmapDocSso) := by decide
example : (policyOf dave).AllowsOperation (message "load" "document") daveIn
    (.load roadmapDocSso) := by decide

/-- `carol` on a request for which the core filled no system value: the
record `actor` alone. -/
def carolUnfilled := queryOf [("@actor.id", "carol"), ("@actor.email_verified", true)]

-- A system value that is not filled counts as left out. A grant that tests it gives
-- nothing: where single sign-on is required, `carol` is refused.
example : leftOut (gather (message "load" "document") carolUnfilled roadmapDocSso) "$sign_in" =
    true := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "document") carolUnfilled
    (.load roadmapDocSso) := by decide
-- Where it is not required, the organisation's setting meets the gate, and she reads.
example : (policyOf carol).AllowsOperation (message "load" "document") carolUnfilled
    (.load roadmapDoc) := by decide
-- The application cannot state the system value: a `$sign_in` among the facts about the
-- entity, or in the message, is not read.
example : ¬ (policyOf carol).AllowsOperation (message "load" "document" [("$sign_in", "sso")])
    carolUnfilled (.load (withDerived [("$sign_in", "sso")] roadmapDocSso)) := by decide

/--
The policy of `carol` with a sign-in rule written as an exclusion: a
request signed in with a password is refused. No policy of the analysis
has it, as no exclusion here tests a system value
(`exclusions_test_no_value`). It is here to show what an exclusion does
with a system value that is not filled. It would also let through a way
of signing in it does not name, such as `magiclink`, which is why the
analysis asks in a grant for the safe value.
-/
def carolNoPassword : Policy :=
  (policyOf carol).excluding [[("$sign_in", "password")]]

-- It can be defined: `$sign_in` is a key a policy may name.
example : carolNoPassword.Definable := by decide +kernel

example : carolNoPassword.AllowsOperation (message "load" "document") carolIn
    (.load roadmapDoc) := by decide
example : ¬ carolNoPassword.AllowsOperation (message "load" "document")
    (person "carol" "password" true []) (.load roadmapDoc) := by decide
-- With `$sign_in` not filled, the pair counts as met, and the exclusion applies: the
-- request that `policyOf carol` allows above is refused.
example : ¬ carolNoPassword.AllowsOperation (message "load" "document") carolUnfilled
    (.load roadmapDoc) := by decide

/-! ### Rule 36: Where two-factor is required, a person must sign in with it (Covered)

Each grant asks for `@org.two_factor: optional` or `$two_factor: true`,
so a missing or unknown value is refused. Whether the person signed in
with a second factor is a system value, which the core fills.
-/

/-- The `roadmap` document, with `acme` requiring two-factor. -/
def roadmapDoc2fa : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (orgRecord "optional" "required" "good" "allowed" ++ projectRecord "open" false)

example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load roadmapDoc2fa) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "document")
    (person "carol" "sso" false []) (.load roadmapDoc2fa) := by decide
-- With `$two_factor` not filled, the value counts as left out. In an exclusion it would
-- count as met, but only a grant tests it here, and that grant gives nothing: `carol`
-- is refused. When this fact was the field `@actor.two_factor` of the actor's record, it
-- was absent rather than left out, with the same answer.
example : leftOut (gather (message "load" "document")
    (queryOf [("$sign_in", "magiclink"), ("@actor.id", "carol")]) roadmapDoc2fa) "$two_factor" =
    true := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "document")
    (queryOf [("$sign_in", "magiclink"), ("@actor.id", "carol")]) (.load roadmapDoc2fa) :=
  by decide
example : ¬ (policyOf dave).AllowsOperation (message "load" "document")
    (person "dave" "password" false []) (.load roadmapDoc2fa) := by decide

/-! ### Rule 37: An organisation's address allow-list holds for every request (Derived value)

The derived value: `%address_allowed`, `true` when the organisation has no
list or the request's address is in one of its ranges, worked out from the
address the request came from and the ranges stored on the organisation.
No policy tests that an address starts with a range
(`no_policy_tests_address_range`), nor puts addresses in order
(`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load (withDerived [("%address_allowed", true)] roadmapDoc)) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load (withDerived [("%address_allowed", false)] roadmapDoc)) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load (leaveOut "%address_allowed" roadmapDoc)) := by decide

/-! ### Rule 38: A lapsed organisation is read-only, but access can still be taken away (Covered)

`@org.standing`, stored on the organisation, is `good` or `lapsed`. Every
write asks for `good`, apart from an owner's save of the billing details,
and the commands that take access away: removing a member or a share,
leaving, suspending, revoking an invitation or a key, ending a support
grant.
-/

/-- An entity of `acme` with its payment lapsed. -/
def lapsed (fields : List (Key × Value)) : Query :=
  inAcmeWith "optional" "optional" "lapsed" "allowed" fields

/-- The `roadmap` document, with the payment of `acme` lapsed. -/
def roadmapDocLapsed : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (orgRecord "optional" "optional" "lapsed" "allowed" ++ projectRecord "open" false)

example : (policyOf alice).AllowsOperation (message "load" "document") aliceIn
    (.load roadmapDocLapsed) := by decide
example : ¬ (policyOf alice).AllowsOperation (message "save" "document") aliceIn
    (.update roadmapDocLapsed roadmapDocLapsed) := by decide
example : (policyOf alice).AllowsOperation (message "save" "billing") aliceIn
    (.update (lapsed [("@id", "acme-billing")]) (lapsed [("@id", "acme-billing")])) := by decide
example : (policyOf bob).AllowsEntity (message "revoke" "apikey") bobIn
    (lapsed [("@id", "k2"), ("@creator", "alice"), ("@key_state", "active")]) := by decide
example : (policyOf alice).AllowsOperation (message "remove" "supportGrant") aliceIn
    (.remove (lapsed [("@id", "sg1")])) := by decide
example : (policyOf dave).AllowsOperation (message "remove" "membership") daveIn
    (.remove (lapsed [("@id", "m4"), ("@user", "dave"), ("@role", "guest")])) := by decide
example : ¬ (policyOf bob).AllowsEntity (message "reinstate" "membership") bobIn
    (lapsed [("@id", "m3"), ("@user", "carol"), ("@role", "member")]) := by decide

/-- The `roadmap` document passed with the record of `acme` lacking the
field `standing`. -/
def roadmapDocNoStanding : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (([("@org.", true), ("@org.sso", "optional"), ("@org.two_factor", "optional"),
      ("@org.guests", "allowed")] : List (Key × Value)) ++ projectRecord "open" false)

-- Only grants test `@org.standing`, so a write is refused whether the record `org` is not
-- passed, passed with no fields, or passed without the field. A field missing from a
-- record that was passed is absent, not left out. Reading asks nothing of it.
example : ¬ (policyOf carol).AllowsOperation (message "save" "document") carolIn
    (.update roadmapDocNoOrg roadmapDocNoOrg) := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "document") carolIn
    (.update roadmapDocEmptyOrg roadmapDocEmptyOrg) := by decide
example : leftOut (gather (message "save" "document") carolIn roadmapDocNoStanding)
    "@org.standing" = false := by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "document") carolIn
    (.update roadmapDocNoStanding roadmapDocNoStanding) := by decide
example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load roadmapDocNoStanding) := by decide

/-! ## API keys -/

/-! ### Rule 39: Managers create active keys in their own name, and revoke them (Covered)

A key's save asks for `@key_state: active` on both sides, so a revoked key
is not brought back by a save. Revoking is its own command. The key
record's own `@key_state` and the requesting key's `@actor.key_state` are
two keys.
-/

example : (policyOf bob).AllowsOperation (message "save" "apikey") bobIn
    (.create bobKeyRecord) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "apikey") bobIn
    (.create aliceKeyRecord) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "apikey") bobIn
    (.update bobKeyRevoked bobKeyRecord) := by decide
example : (policyOf bob).AllowsEntity (message "revoke" "apikey") bobIn aliceKeyRecord :=
  by decide
example : ¬ (policyOf carol).AllowsOperation (message "save" "apikey") carolIn
    (.create bobKeyRecord) := by decide

/-! ### Rule 40: Nobody reads a key's secret once it is made (Covered)

The secret is asked for as a part (`part: secret`), excluded everywhere. A
load of the whole key record never returns the secret.
-/

example : (policyOf bob).AllowsOperation (message "load" "apikey") bobIn
    (.load bobKeyRecord) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "load" "apikey" [("part", "secret")]) bobIn
    (.load bobKeyRecord) := by decide

/-! ### Rule 41: A key does only what its scopes and its creator's reach both allow (Covered)

The creator's reach is built afresh at each check, so a key whose creator
has left the organisation does nothing there.
-/

example : (keyPolicy readKey bob).AllowsOperation (message "load" "document")
    (keyActor "k1" "active") (.load roadmapDoc) := by decide
-- Out of its scopes.
example : ¬ (keyPolicy readKey bob).AllowsOperation (message "save" "document")
    (keyActor "k1" "active") (.update roadmapDoc roadmapDocEdited) := by decide
-- In its scopes: `carol`, named on `secret`, reaches it, and so does her key.
example : (keyPolicy writeKey carol).AllowsOperation (message "save" "document")
    (keyActor "k3" "active") (.update secretDoc secretDoc) := by decide
-- Out of its creator's reach: `bob` is not named on `secret`, and nor is his key.
example : ¬ (keyPolicy writeKey bob).AllowsOperation (message "save" "document")
    (keyActor "k4" "active") (.update secretDoc secretDoc) := by decide
-- Its creator gone, the key does nothing.
example : ¬ (keyPolicy writeKey gina).AllowsOperation (message "load" "document")
    (keyActor "k5" "active") (.load roadmapDoc) := by decide

/-! ### Rule 42: A key never changes how the organisation is run (Covered)

It never saves or removes the organisation, its settings, memberships,
invitations, shares, project members, keys, support grants, billing or
audit log, and makes none of the named changes (roles, suspension,
visibility, archiving), whatever its scopes and its creator. It may read
what its scopes and its creator allow.
-/

example : (keyPolicy writeKey alice).AllowsOperation (message "save" "document")
    (keyActor "k6" "active") (.update roadmapDoc roadmapDocEdited) := by decide
example : (keyPolicy readKey alice).AllowsOperation (message "load" "billing")
    (keyActor "k6" "active") (.load acmeBilling) := by decide
example : ¬ (keyPolicy writeKey alice).AllowsOperation (message "save" "apikey")
    (keyActor "k6" "active") (.create aliceKeyRecord) := by decide
example : ¬ (keyPolicy writeKey alice).AllowsOperation (message "save" "supportGrant")
    (keyActor "k6" "active") (.create acmeSupportGrant) := by decide
example : ¬ (keyPolicy writeKey alice).AllowsOperation (message "save" "settings")
    (keyActor "k6" "active") (.update acmeSettings acmeSettings) := by decide
example : ¬ (keyPolicy writeKey alice).AllowsEntity
    (message "setRole" "membership" [("new_role", "owner")]) (keyActor "k6" "active")
    bobMembership := by decide

/-! ### Rule 43: A key acts only in its own organisation (Covered) -/

example : (policyOf carol).AllowsOperation (message "load" "document") carolIn
    (.load launchDoc) := by decide
example : ¬ (keyPolicy writeKey carol).AllowsOperation (message "load" "document")
    (keyActor "k3" "active") (.load launchDoc) := by decide

/-! ### Rule 44: A revoked key does nothing (Covered) -/

example : (keyPolicy readKey bob).AllowsOperation (message "load" "document")
    (keyActor "k1" "active") (.load roadmapDoc) := by decide
example : ¬ (keyPolicy readKey bob).AllowsOperation (message "load" "document")
    (keyActor "k1" "revoked") (.load roadmapDoc) := by decide

/-! ### Rule 45: A key expires (Derived value)

The derived value: `%key_current`, `true` while the time of the check is
before the key's stored expiry, or the key has none. No policy reads the
clock (`no_policy_checks_expiry`).
-/

example : (keyPolicy readKey bob).AllowsOperation (message "load" "document")
    (keyActor "k1" "active") (.load (withDerived [("%key_current", true)] roadmapDoc)) := by
  decide
example : ¬ (keyPolicy readKey bob).AllowsOperation (message "load" "document")
    (keyActor "k1" "active") (.load (withDerived [("%key_current", false)] roadmapDoc)) := by
  decide
example : ¬ (keyPolicy readKey bob).AllowsOperation (message "load" "document")
    (keyActor "k1" "active") (.load (leaveOut "%key_current" roadmapDoc)) := by decide

/-! ## The vendor's support staff -/

/-! ### Rule 46: Support staff read the configuration, under the organisation's grant (Covered)

They read the organisation, its settings, memberships, invitations and
shares, and nothing else: no content of a project, no audit log, no keys,
no billing. They write nothing.
-/

example : (policyOf frank).AllowsOperation (message "load" "settings") frankIn
    (.load acmeSettings) := by decide
example : (policyOf frank).AllowsOperation (message "load" "invitation") frankIn
    (.load erinInvitation) := by decide
example : ¬ (policyOf frank).AllowsOperation (message "load" "billing") frankIn
    (.load acmeBilling) := by decide
example : ¬ (policyOf frank).AllowsOperation (message "load" "document") frankIn
    (.load secretDoc) := by decide
example : ¬ (policyOf frank).AllowsOperation (message "load" "document") frankIn
    (.load roadmapDoc) := by decide
example : ¬ (policyOf frank).AllowsOperation (message "load" "audit") frankIn
    (.load auditEntry) := by decide
example : ¬ (policyOf frank).AllowsOperation (message "save" "settings") frankIn
    (.update acmeSettings acmeSettings) := by decide
example : ¬ (policyOf frank).AllowsOperation (message "load" "settings") frankIn
    (.load (inGlobex [("@id", "globex-settings")])) := by decide

/-! ### Rule 47: A support grant ends at the time the organisation set (Derived value)

The derived value: `%support_current`, `true` while the time of the check
is before the end stored on the grant. No policy reads the clock
(`no_policy_checks_expiry`).
-/

example : (policyOf frank).AllowsOperation (message "load" "settings") frankIn
    (.load (withDerived [("%support_current", true)] acmeSettings)) := by decide
example : ¬ (policyOf frank).AllowsOperation (message "load" "settings") frankIn
    (.load (withDerived [("%support_current", false)] acmeSettings)) := by decide
example : ¬ (policyOf frank).AllowsOperation (message "load" "settings") frankIn
    (.load (leaveOut "%support_current" acmeSettings)) := by decide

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

example : (policyOf alice).AllowsOperation (message "load" "audit") aliceIn (.load auditEntry) :=
  by decide
example : ¬ (policyOf alice).AllowsOperation (message "save" "audit") aliceIn
    (.update auditEntry auditEntryEdited) := by decide
example : ¬ (policyOf alice).AllowsOperation (message "remove" "audit") aliceIn
    (.remove auditEntry) := by decide

/-! ### Rule 49: Only an owner deletes the organisation, reaches billing, grants support (Covered)

The rows of `ownerOnly`: deleting the organisation, reading and changing
its billing details, and granting and ending support access.
-/

example : (policyOf alice).AllowsOperation (message "load" "billing") aliceIn
    (.load acmeBilling) := by decide
example : (policyOf alice).AllowsOperation (message "remove" "organisation") aliceIn
    (.remove acmeProfile) := by decide
example : (policyOf alice).AllowsOperation (message "save" "supportGrant") aliceIn
    (.create acmeSupportGrant) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "load" "billing") bobIn
    (.load acmeBilling) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "remove" "organisation") bobIn
    (.remove acmeProfile) := by decide
example : ¬ (policyOf bob).AllowsOperation (message "save" "supportGrant") bobIn
    (.create acmeSupportGrant) := by decide

end SenecaAccess.Coverage.Saas
