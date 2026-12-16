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
        policy.Allows (queryOf [("@invitee", .text text)]) ↔ domain <:+ text.toList :=
  Policy.no_policy_tests_suffix "@invitee" hdomain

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

/-! ### Each policy can be defined, and the records its exclusions test -/

/-- The policies that the cases and theorems of the file use. -/
def policies : List Policy :=
  [policyOf alice, policyOf bob, policyOf carol, policyOf carolOnWiki, policyOf carolSuspended,
    policyOf dave, policyOf hana, policyOf ivy, policyOf erin, policyOf ziv, policyOf frank,
    policyOf gina, keyPolicy readKey bob, keyPolicy writeKey carol, keyPolicy writeKey bob,
    keyPolicy writeKey gina, keyPolicy writeKey alice, keyPolicy readKey alice,
    policyOf ⟨"bob", "bob@acme.com", [.guest "globex" [⟨.project "launch", .editor⟩]]⟩]

example : ∀ policy ∈ policies, policy.Definable := by decide +kernel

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

private abbrev may (h : Holdings) (actor msg entity : Query) : Prop :=
  (policyOf h).AllowsEntity msg actor entity

private abbrev mayOp (h : Holdings) (actor msg : Query) (op : EntityOperation) : Prop :=
  (policyOf h).AllowsOperation msg actor op

private abbrev mayKey (k : ApiKey) (h : Holdings) (actor msg : Query)
    (op : EntityOperation) : Prop :=
  (keyPolicy k h).AllowsOperation msg actor op

/-! ## The closed organisation (Rules 1–4) -/

/-- For every message and actor query with no `@org`, any entity `alice` reaches is in `acme`. -/
theorem alice_reaches_only_acme {message actor entity : Query}
    (hactor : actor "@org" = none)
    (h : (policyOf alice).AllowsEntity message actor entity) :
    entity "@org" = some "acme" := by
  obtain ⟨record, hrecord, hget⟩ := entity_org_of_allowsEntity (by decide) hactor h
  simp only [alice, List.mem_singleton] at hrecord
  subst hrecord; exact hget

/-- For every query in `globex` allowed for `bob`, his guest record alone allows it. -/
theorem bob_in_globex_is_a_guest {query : Query} (horg : query "@org" = some "globex")
    (h : (policyOf bob).Allows query) :
    (policyOf ⟨"bob", "bob@acme.com",
      [.guest "globex" [⟨.project "launch", .editor⟩]]⟩).Allows query :=
  allows_records_in_of_allows_reach (by decide) horg h

-- Rule 3: without `%org_changed`, `update_mix` permits cross-org move.
example : mayOp bob bobIn (message "save" "document") (.update roadmapDoc roadmapDocMoved) :=
  Policy.AllowsOperation.update_mix
    (by decide : mayOp bob bobIn (message "save" "document") (.update roadmapDoc roadmapDocEdited))
    (by decide : mayOp bob bobIn (message "save" "document") (.update launchDoc roadmapDocMoved))

-- Rules 1–4 (org boundary, guest-only reach elsewhere, `%org_changed`, project copy)
example :
    mayOp alice aliceIn (message "load" "document") (.load roadmapDoc) ∧
    ¬ mayOp alice aliceIn (message "load" "document") (.load plansDoc) ∧
    ¬ mayOp alice aliceIn (message "load" "document" [("@org", "acme")]) (.load plansDoc) ∧
    ¬ mayOp erin erinIn (message "load" "document") (.load roadmapDoc) ∧
    ¬ mayOp gina (person "gina" "sso" true []) (message "load" "organisation") (.load acmeProfile) ∧
    mayOp bob bobIn (message "load" "membership") (.load carolMembership) ∧
    mayOp bob bobIn (message "save" "document") (.update launchDoc launchDocEdited) ∧
    ¬ mayOp bob bobIn (message "load" "membership") (.load globexOwner) ∧
    ¬ mayOp bob bobIn (message "load" "document") (.load plansDoc) ∧
    ¬ mayOp bob bobIn (message "save" "document")
      (.update (withDerived [("%org_changed", true)] roadmapDoc)
        (withDerived [("%org_changed", true)] roadmapDocMoved)) ∧
    ¬ mayOp bob bobIn (message "save" "document")
      (.update (leaveOut "%org_changed" roadmapDoc) (leaveOut "%org_changed" roadmapDocMoved)) ∧
    ¬ mayOp bob bobIn (message "save" "document" [("%org_changed", false)])
      (.update (leaveOut "%org_changed" roadmapDoc) (leaveOut "%org_changed" roadmapDocMoved)) ∧
    may bob bobIn (message "copy" "project" [("target_org", "acme")]) roadmap ∧
    ¬ may bob bobIn (message "copy" "project" [("target_org", "globex")]) roadmap ∧
    ¬ may bob bobIn (message "copy" "project" [("target_org", "acme")]) secret ∧
    ¬ may carol carolIn (message "copy" "project" [("target_org", "acme")]) roadmap := by decide

/-! ## The organisation, its members and their roles (Rules 5–12) -/

-- Rules 5–8 (profile/members list, settings/audit, role table, last owner)
example :
    mayOp carol carolIn (message "load" "organisation") (.load acmeProfile) ∧
    ids ((policyOf carol).visible (message "load" "membership") carolIn
      [aliceMembership, bobMembership, daveMembership, globexOwner]) =
      ids [aliceMembership, bobMembership, daveMembership] ∧
    (policyOf dave).visible (message "load" "membership") daveIn
      [aliceMembership, bobMembership] = [] ∧
    mayOp bob bobIn (message "save" "settings") (.update acmeSettings acmeSettings) ∧
    mayOp bob bobIn (message "load" "audit") (.load auditEntry) ∧
    ¬ mayOp carol carolIn (message "save" "settings") (.update acmeSettings acmeSettings) ∧
    ¬ mayOp carol carolIn (message "load" "audit") (.load auditEntry) ∧
    may alice aliceIn (message "setRole" "membership" [("new_role", "owner")]) bobMembership ∧
    may bob bobIn (message "setRole" "membership" [("new_role", "admin")]) carolMembership ∧
    ¬ may bob bobIn (message "setRole" "membership" [("new_role", "owner")]) carolMembership ∧
    ¬ may bob bobIn (message "setRole" "membership" [("new_role", "member")]) aliceMembership ∧
    may bob bobIn (message "setRole" "membership" [("new_role", "member")]) bobMembership ∧
    ¬ may bob bobIn (message "setRole" "membership" [("new_role", "owner")]) bobMembership ∧
    ¬ may carol carolIn (message "setRole" "membership" [("new_role", "admin")]) carolMembership ∧
    ¬ may alice aliceIn (message "setRole" "membership" [("new_role", "admin")]) daveMembership := by
  decide

-- Rules 8–12 (last owner, leaving, removing, suspending, suspended member)
example :
    mayOp alice aliceIn (message "remove" "membership") (.remove aliceMembership) ∧
    ¬ mayOp alice aliceIn (message "remove" "membership")
      (.remove (withDerived [("%last_owner", true)] aliceMembership)) ∧
    ¬ may alice aliceIn (message "setRole" "membership" [("new_role", "admin")])
      (withDerived [("%last_owner", true)] aliceMembership) ∧
    ¬ mayOp alice aliceIn (message "remove" "membership")
      (.remove (leaveOut "%last_owner" aliceMembership)) ∧
    mayOp carol carolIn (message "remove" "membership") (.remove carolMembership) ∧
    mayOp dave daveIn (message "remove" "membership") (.remove daveMembership) ∧
    ¬ mayOp carol carolIn (message "remove" "membership") (.remove bobMembership) ∧
    ¬ mayOp dave daveIn (message "remove" "membership") (.remove carolMembership) ∧
    mayOp bob bobIn (message "remove" "membership") (.remove carolMembership) ∧
    mayOp bob bobIn (message "remove" "membership") (.remove daveMembership) ∧
    ¬ mayOp bob bobIn (message "remove" "membership") (.remove aliceMembership) ∧
    mayOp alice aliceIn (message "remove" "membership") (.remove bobMembership) ∧
    may bob bobIn (message "suspend" "membership") carolMembership ∧
    may bob bobIn (message "reinstate" "membership") carolMembership ∧
    ¬ may bob bobIn (message "suspend" "membership") aliceMembership ∧
    may alice aliceIn (message "suspend" "membership") bobMembership ∧
    ¬ may carol carolIn (message "suspend" "membership") bobMembership ∧
    mayOp carol carolIn (message "load" "document") (.load roadmapDoc) ∧
    ¬ mayOp carolSuspended carolIn (message "load" "document") (.load roadmapDoc) ∧
    ¬ may carolSuspended carolIn (message "accept" "invitation") carolAsGuest := by decide

/-! ## Invitations (Rules 13–20) -/

-- Rules 13–16 (invite role limits, recipient match, verified email, pending state)
example :
    mayOp bob bobIn (message "save" "invitation") (.create (newInvitation "admin")) ∧
    ¬ mayOp bob bobIn (message "save" "invitation") (.create (newInvitation "owner")) ∧
    mayOp alice aliceIn (message "save" "invitation") (.create (newInvitation "owner")) ∧
    ¬ mayOp carol carolIn (message "save" "invitation") (.create (newInvitation "member")) ∧
    may erin erinIn (message "accept" "invitation") erinInvitation ∧
    ¬ may erin erinIn (message "accept" "invitation") daveAsGuest ∧
    ¬ may bob bobIn (message "accept" "invitation") erinInvitation ∧
    may erin (person "erin" "password" true [("@actor.email_verified", true)])
      (message "accept" "invitation") erinInvitation ∧
    ¬ may erin (person "erin" "password" true [("@actor.email_verified", false)])
      (message "accept" "invitation") erinInvitation ∧
    ¬ may erin (person "erin" "password" true [])
      (message "accept" "invitation") erinInvitation ∧
    ¬ may erin erinIn (message "accept" "invitation") erinAccepted ∧
    ¬ may erin erinIn (message "accept" "invitation") erinRevoked ∧
    may bob bobIn (message "revoke" "invitation") erinInvitation ∧
    ¬ may bob bobIn (message "revoke" "invitation") erinAccepted ∧
    ¬ may carol carolIn (message "revoke" "invitation") erinInvitation := by decide

-- Rules 17–20 (expiry, email domain, seat limit, single-org membership)
example :
    may erin erinIn (message "accept" "invitation")
      (withDerived [("%invitation_current", true)] erinInvitation) ∧
    ¬ may erin erinIn (message "accept" "invitation")
      (withDerived [("%invitation_current", false)] erinInvitation) ∧
    ¬ may erin erinIn (message "accept" "invitation")
      (leaveOut "%invitation_current" erinInvitation) ∧
    mayOp bob bobIn (message "save" "invitation")
      (.create (withDerived [("%invitee_in_domain", true)] (newInvitation "member"))) ∧
    ¬ mayOp bob bobIn (message "save" "invitation")
      (.create (withDerived [("%invitee_in_domain", false)] (newInvitation "member"))) ∧
    mayOp bob bobIn (message "save" "invitation")
      (.create (withDerived [("%invitee_in_domain", false)] (newInvitation "guest"))) ∧
    ¬ mayOp bob bobIn (message "save" "invitation")
      (.create (leaveOut "%invitee_in_domain" (newInvitation "member"))) ∧
    may erin erinIn (message "accept" "invitation")
      (withDerived [("%seat_free", true)] erinInvitation) ∧
    ¬ may erin erinIn (message "accept" "invitation")
      (withDerived [("%seat_free", false)] erinInvitation) ∧
    may dave daveIn (message "accept" "invitation")
      (withDerived [("%seat_free", false)] daveAsGuest) ∧
    ¬ may erin erinIn (message "accept" "invitation") (leaveOut "%seat_free" erinInvitation) ∧
    may dave daveIn (message "accept" "invitation") daveAsGuest ∧
    ¬ may dave daveIn (message "accept" "invitation") daveAsMember ∧
    may ziv zivIn (message "accept" "invitation") zivAsAdmin := by decide

/-! ## Projects and their content (Rules 21–29) -/

def newPrivateAsSecret := acmeContent "secret" "private" false [("@id", "p9")]
def underSpecs := message "load" "document" [("folder", "specs")]

-- Rule 25: without `%place_changed`, `update_mix` permits opening a private project.
example : mayOp carol carolIn (message "save" "project") (.update secret secretOpened) :=
  Policy.AllowsOperation.update_mix
    (by decide : mayOp carol carolIn (message "save" "project") (.update secret secret))
    (by decide : mayOp carol carolIn (message "save" "project") (.update roadmap secretOpened))

-- Rules 21–24 (open & private projects, project members, visibility/archiving)
example :
    mayOp carol carolIn (message "save" "document") (.update roadmapDoc roadmapDocEdited) ∧
    mayOp carol carolIn (message "save" "file") (.create roadmapFile) ∧
    mayOp carol carolIn (message "save" "project") (.create newOpen) ∧
    mayOp carol carolIn (message "save" "comment") (.create carolComment) ∧
    mayOp dave daveIn (message "load" "document") (.load roadmapDoc) ∧
    ¬ mayOp dave daveIn (message "save" "document") (.update roadmapDoc roadmapDocEdited) ∧
    mayOp carol carolIn (message "load" "document") (.load secretDoc) ∧
    ¬ mayOp bob bobIn (message "load" "document") (.load secretDoc) ∧
    ¬ mayOp alice aliceIn (message "load" "project") (.load secret) ∧
    mayOp bob bobIn (message "save" "projectMember") (.create roadmapMember) ∧
    ¬ mayOp bob bobIn (message "save" "projectMember") (.create secretMember) ∧
    ¬ mayOp carol carolIn (message "save" "projectMember") (.create roadmapMember) ∧
    may bob bobIn (message "setVisibility" "project") roadmap ∧
    may bob bobIn (message "archive" "project") roadmap ∧
    may bob bobIn (message "unarchive" "project") roadmapArchived ∧
    mayOp bob bobIn (message "remove" "project") (.remove roadmap) ∧
    ¬ may bob bobIn (message "setVisibility" "project") secret ∧
    ¬ may carol carolIn (message "setVisibility" "project") secret ∧
    ¬ may carol carolIn (message "archive" "project") roadmap ∧
    mayOp alice aliceIn (message "save" "project") (.create newOpen) ∧
    ¬ mayOp alice aliceIn (message "save" "project") (.create newPrivate) ∧
    ¬ mayOp carol carolIn (message "save" "project") (.create newPrivate) ∧
    mayOp carol carolIn (message "save" "project") (.create newPrivateAsSecret) := by decide

-- Rules 25–26 (`%place_changed`, archived projects read-only)
example :
    mayOp carolOnWiki carolIn (message "save" "project") (.update wiki wikiHidden) ∧
    mayOp carol carolIn (message "save" "document") (.update secretDoc secretDocMoved) ∧
    ¬ mayOp carol carolIn (message "save" "project")
      (.update (withDerived [("%place_changed", true)] secret)
        (withDerived [("%place_changed", true)] secretOpened)) ∧
    ¬ mayOp carolOnWiki carolIn (message "save" "project")
      (.update (withDerived [("%place_changed", true)] wiki)
        (withDerived [("%place_changed", true)] wikiHidden)) ∧
    ¬ mayOp carol carolIn (message "save" "document")
      (.update (withDerived [("%place_changed", true)] secretDoc)
        (withDerived [("%place_changed", true)] secretDocMoved)) ∧
    mayOp carol carolIn (message "save" "project") (.update roadmap roadmapRenamed) ∧
    ¬ mayOp carol carolIn (message "save" "project")
      (.update (leaveOut "%place_changed" roadmap) (leaveOut "%place_changed" roadmapRenamed)) ∧
    mayOp carol carolIn (message "load" "document") (.load archivedDoc) ∧
    ¬ mayOp carol carolIn (message "save" "document") (.update archivedDoc archivedDoc) ∧
    ¬ mayOp carol carolIn (message "save" "project") (.update roadmapArchived roadmapArchived) ∧
    ¬ mayOp bob bobIn (message "remove" "comment") (.remove archivedComment) := by decide

-- Rules 27–29 (recursive folder shares via `%under_folder`, comment authorship & moderation)
example :
    ids ((policyOf hana).visible underSpecs hanaIn [specsDoc, deepDoc, designsDoc, wikiDoc]) =
      ids [specsDoc, deepDoc] ∧
    ids ((policyOf hana).visible (message "load" "document") hanaIn
      [specsDoc, deepDoc, designsDoc, wikiDoc]) = ids [specsDoc] ∧
    ¬ mayOp hana hanaIn underSpecs (.load designsDoc) ∧
    ¬ mayOp hana hanaIn (message "load" "document" [("folder", "designs")])
      (.load designsDocUnderDesigns) ∧
    mayOp hana hanaIn underSpecs (.load deepDoc) ∧
    ¬ mayOp hana hanaIn (message "load" "document") (.load deepDoc) ∧
    ¬ mayOp hana hanaIn underSpecs (.load (withDerived [("%under_folder", false)] deepDoc)) ∧
    ¬ mayOp hana hanaIn underSpecs (.load (leaveOut "%under_folder" deepDoc)) ∧
    ¬ mayOp hana hanaIn (message "load" "project" [("folder", "specs")])
      (.load (withDerived [("%under_folder", false)] wiki)) ∧
    ¬ mayOp hana hanaIn
      (message "load" "document" [("folder", "specs"), ("%under_folder", true)])
      (.load designsDoc) ∧
    mayOp carol carolIn (message "save" "comment") (.update carolComment carolComment) ∧
    ¬ mayOp carol carolIn (message "save" "comment") (.update bobComment carolComment) ∧
    mayOp carol carolIn (message "remove" "comment") (.remove carolLaunchComment) ∧
    ¬ mayOp carol carolIn (message "remove" "comment") (.remove bobLaunchComment) ∧
    mayOp bob bobIn (message "remove" "comment") (.remove carolComment) ∧
    ¬ mayOp bob bobIn (message "remove" "comment") (.remove secretComment) ∧
    ¬ mayOp bob bobIn (message "save" "comment") (.update carolComment carolComment) := by decide

/-! ## Guests (Rules 30–34) -/

def roadmapDocBarred : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (orgRecord "optional" "optional" "good" "barred" ++ projectRecord "open" false)
def roadmapDocNoOrg : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")] (projectRecord "open" false)
def roadmapDocEmptyOrg : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (([("@org.", true)] : List (Key × Value)) ++ projectRecord "open" false)

-- Rules 30–31 (guest shares, folder project binding, viewer vs editor)
example :
    ids ((policyOf dave).visible (message "load" "document") daveIn
      [roadmapDoc, wikiDoc, secretDoc]) = ids [roadmapDoc] ∧
    ids ((policyOf dave).visible (message "load" "file") daveIn [roadmapFile]) =
      ids [roadmapFile] ∧
    ¬ mayOp dave daveIn (message "load" "organisation") (.load acmeProfile) ∧
    ¬ mayOp dave daveIn (message "load" "share") (.load roadmapShare) ∧
    mayOp hana hanaIn (message "load" "document") (.load (leaveOut "%under_folder" specsDoc)) ∧
    ¬ mayOp hana hanaIn (message "load" "document") (.load (leaveOut "%under_folder" designsDoc)) ∧
    ¬ mayOp hana hanaIn underSpecs (.load (withDerived [("%under_folder", false)] roadmapDoc)) ∧
    ¬ mayOp hana hanaIn underSpecs (.load roadmapDoc) ∧
    mayOp ivy ivyIn (message "save" "document") (.create newSpecsDoc) ∧
    ¬ mayOp ivy ivyIn (message "save" "document") (.create specsDocInSecret) ∧
    ¬ mayOp hana hanaIn (message "load" "document") (.load specsDocInRoadmap) ∧
    ¬ mayOp hana hanaIn underSpecs (.load specsDocInRoadmap) ∧
    mayOp carol carolIn (message "save" "comment") (.create carolLaunchComment) ∧
    ¬ mayOp carol carolIn (message "save" "document") (.update launchDoc launchDocEdited) ∧
    mayOp bob bobIn (message "save" "document") (.update launchDoc launchDocEdited) ∧
    ¬ mayOp bob bobIn (message "save" "project") (.update launch launchOpened) := by decide

-- Rules 32–34 (guest expiry, managing shares, barring guests & missing/empty `org` record)
example :
    mayOp carol carolIn (message "load" "document")
      (.load (withDerived [("%guest_current", true)] launchDoc)) ∧
    ¬ mayOp carol carolIn (message "load" "document")
      (.load (withDerived [("%guest_current", false)] launchDoc)) ∧
    mayOp carol carolIn (message "load" "document")
      (.load (withDerived [("%guest_current", false)] roadmapDoc)) ∧
    ¬ mayOp carol carolIn (message "load" "document") (.load (leaveOut "%guest_current" launchDoc)) ∧
    mayOp bob bobIn (message "save" "share") (.create roadmapShare) ∧
    mayOp bob bobIn (message "save" "share") (.create specsShare) ∧
    mayOp bob bobIn (message "remove" "share") (.remove roadmapShare) ∧
    ¬ mayOp bob bobIn (message "save" "share") (.create secretShare) ∧
    ¬ mayOp carol carolIn (message "save" "share") (.create roadmapShare) ∧
    ¬ mayOp dave daveIn (message "load" "document") (.load roadmapDocBarred) ∧
    mayOp carol carolIn (message "load" "document") (.load roadmapDocBarred) ∧
    ¬ mayOp bob bobIn (message "save" "invitation")
      (.create (inAcmeWith "optional" "optional" "good" "barred"
        [("@id", "inv9"), ("@invitee", "zoe@x.com"), ("@role", "guest"), ("@state", "pending")])) ∧
    leftOut (gather (message "load" "document") daveIn roadmapDocNoOrg) "@org.guests" = true ∧
    ¬ mayOp dave daveIn (message "load" "document") (.load roadmapDocNoOrg) ∧
    leftOut (gather (message "load" "document") daveIn roadmapDocEmptyOrg) "@org.guests" = false ∧
    ¬ mayOp dave daveIn (message "load" "document") (.load roadmapDocEmptyOrg) ∧
    mayOp carol carolIn (message "load" "document") (.load roadmapDocNoOrg) ∧
    mayOp carol carolIn (message "load" "document") (.load roadmapDocEmptyOrg) := by decide

/-! ## Sign-in, network and standing (Rules 35–38) -/

def roadmapDocSso : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (orgRecord "required" "optional" "good" "allowed" ++ projectRecord "open" false)
def carolUnfilled := queryOf [("@actor.id", "carol"), ("@actor.email_verified", true)]
def carolNoPassword : Policy := (policyOf carol).excluding [[("$sign_in", "password")]]
def roadmapDoc2fa : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (orgRecord "optional" "required" "good" "allowed" ++ projectRecord "open" false)
def lapsed (fields : List (Key × Value)) : Query :=
  inAcmeWith "optional" "optional" "lapsed" "allowed" fields
def roadmapDocLapsed : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (orgRecord "optional" "optional" "lapsed" "allowed" ++ projectRecord "open" false)
def roadmapDocNoStanding : Query :=
  checked [("@org", "acme"), ("@project", "roadmap"), ("@id", "d1")]
    (([("@org.", true), ("@org.sso", "optional"), ("@org.two_factor", "optional"),
      ("@org.guests", "allowed")] : List (Key × Value)) ++ projectRecord "open" false)

example : carolNoPassword.Definable := by decide +kernel

-- Rules 35–37 (SSO, 2FA, unfilled system values, address allow-list)
example :
    mayOp carol carolIn (message "load" "document") (.load roadmapDocSso) ∧
    ¬ mayOp carol (person "carol" "password" true []) (message "load" "document")
      (.load roadmapDocSso) ∧
    ¬ mayOp carol (person "carol" "magiclink" true []) (message "load" "document")
      (.load roadmapDocSso) ∧
    mayOp dave daveIn (message "load" "document") (.load roadmapDocSso) ∧
    leftOut (gather (message "load" "document") carolUnfilled roadmapDocSso) "$sign_in" = true ∧
    ¬ mayOp carol carolUnfilled (message "load" "document") (.load roadmapDocSso) ∧
    mayOp carol carolUnfilled (message "load" "document") (.load roadmapDoc) ∧
    ¬ mayOp carol carolUnfilled (message "load" "document" [("$sign_in", "sso")])
      (.load (withDerived [("$sign_in", "sso")] roadmapDocSso)) ∧
    carolNoPassword.AllowsOperation (message "load" "document") carolIn (.load roadmapDoc) ∧
    ¬ carolNoPassword.AllowsOperation (message "load" "document")
      (person "carol" "password" true []) (.load roadmapDoc) ∧
    ¬ carolNoPassword.AllowsOperation (message "load" "document") carolUnfilled (.load roadmapDoc) ∧
    mayOp carol carolIn (message "load" "document") (.load roadmapDoc2fa) ∧
    ¬ mayOp carol (person "carol" "sso" false []) (message "load" "document") (.load roadmapDoc2fa) ∧
    leftOut (gather (message "load" "document")
      (queryOf [("$sign_in", "magiclink"), ("@actor.id", "carol")]) roadmapDoc2fa) "$two_factor" =
      true ∧
    ¬ mayOp carol (queryOf [("$sign_in", "magiclink"), ("@actor.id", "carol")])
      (message "load" "document") (.load roadmapDoc2fa) ∧
    ¬ mayOp dave (person "dave" "password" false []) (message "load" "document")
      (.load roadmapDoc2fa) ∧
    mayOp carol carolIn (message "load" "document")
      (.load (withDerived [("%address_allowed", true)] roadmapDoc)) ∧
    ¬ mayOp carol carolIn (message "load" "document")
      (.load (withDerived [("%address_allowed", false)] roadmapDoc)) ∧
    ¬ mayOp carol carolIn (message "load" "document")
      (.load (leaveOut "%address_allowed" roadmapDoc)) := by decide

-- Rule 38 (lapsed standing: read-only + billing + access removal, missing standing field)
example :
    mayOp alice aliceIn (message "load" "document") (.load roadmapDocLapsed) ∧
    ¬ mayOp alice aliceIn (message "save" "document") (.update roadmapDocLapsed roadmapDocLapsed) ∧
    mayOp alice aliceIn (message "save" "billing")
      (.update (lapsed [("@id", "acme-billing")]) (lapsed [("@id", "acme-billing")])) ∧
    may bob bobIn (message "revoke" "apikey")
      (lapsed [("@id", "k2"), ("@creator", "alice"), ("@key_state", "active")]) ∧
    mayOp alice aliceIn (message "remove" "supportGrant") (.remove (lapsed [("@id", "sg1")])) ∧
    mayOp dave daveIn (message "remove" "membership")
      (.remove (lapsed [("@id", "m4"), ("@user", "dave"), ("@role", "guest")])) ∧
    ¬ may bob bobIn (message "reinstate" "membership")
      (lapsed [("@id", "m3"), ("@user", "carol"), ("@role", "member")]) ∧
    ¬ mayOp carol carolIn (message "save" "document") (.update roadmapDocNoOrg roadmapDocNoOrg) ∧
    ¬ mayOp carol carolIn (message "save" "document")
      (.update roadmapDocEmptyOrg roadmapDocEmptyOrg) ∧
    leftOut (gather (message "save" "document") carolIn roadmapDocNoStanding) "@org.standing" =
      false ∧
    ¬ mayOp carol carolIn (message "save" "document")
      (.update roadmapDocNoStanding roadmapDocNoStanding) ∧
    mayOp carol carolIn (message "load" "document") (.load roadmapDocNoStanding) := by decide

/-! ## API keys, support staff, audit log, and owner (Rules 39–49) -/

/-- Every pattern `alice`'s policy grants that names `audit` reads it. -/
theorem alice_grants_only_read_audit :
    ∀ pattern ∈ (policyOf alice).grants, (("name", "audit") : Key × Value) ∈ pattern →
      (("cmd", "load") : Key × Value) ∈ pattern := by decide

/-- Every pattern `alice`'s write key grants that names `audit` reads it. -/
theorem alice_key_grants_only_read_audit :
    ∀ pattern ∈ (keyPolicy writeKey alice).grants,
      (("name", "audit") : Key × Value) ∈ pattern →
        (("cmd", "load") : Key × Value) ∈ pattern := by decide

-- Rules 39–45 (API keys: lifecycle, secret exclusion, scope∩creator, no admin writes, org, revoked, expiry)
example :
    mayOp bob bobIn (message "save" "apikey") (.create bobKeyRecord) ∧
    ¬ mayOp bob bobIn (message "save" "apikey") (.create aliceKeyRecord) ∧
    ¬ mayOp bob bobIn (message "save" "apikey") (.update bobKeyRevoked bobKeyRecord) ∧
    may bob bobIn (message "revoke" "apikey") aliceKeyRecord ∧
    ¬ mayOp carol carolIn (message "save" "apikey") (.create bobKeyRecord) ∧
    mayOp bob bobIn (message "load" "apikey") (.load bobKeyRecord) ∧
    ¬ mayOp bob bobIn (message "load" "apikey" [("part", "secret")]) (.load bobKeyRecord) ∧
    mayKey readKey bob (keyActor "k1" "active") (message "load" "document") (.load roadmapDoc) ∧
    ¬ mayKey readKey bob (keyActor "k1" "active") (message "save" "document")
      (.update roadmapDoc roadmapDocEdited) ∧
    mayKey writeKey carol (keyActor "k3" "active") (message "save" "document")
      (.update secretDoc secretDoc) ∧
    ¬ mayKey writeKey bob (keyActor "k4" "active") (message "save" "document")
      (.update secretDoc secretDoc) ∧
    ¬ mayKey writeKey gina (keyActor "k5" "active") (message "load" "document") (.load roadmapDoc) ∧
    mayKey writeKey alice (keyActor "k6" "active") (message "save" "document")
      (.update roadmapDoc roadmapDocEdited) ∧
    mayKey readKey alice (keyActor "k6" "active") (message "load" "billing") (.load acmeBilling) ∧
    ¬ mayKey writeKey alice (keyActor "k6" "active") (message "save" "apikey")
      (.create aliceKeyRecord) ∧
    ¬ mayKey writeKey alice (keyActor "k6" "active") (message "save" "supportGrant")
      (.create acmeSupportGrant) ∧
    ¬ mayKey writeKey alice (keyActor "k6" "active") (message "save" "settings")
      (.update acmeSettings acmeSettings) ∧
    ¬ (keyPolicy writeKey alice).AllowsEntity
      (message "setRole" "membership" [("new_role", "owner")]) (keyActor "k6" "active")
      bobMembership := by decide

-- Rules 43–49 (key org/revoked/expiry, vendor support & expiry, audit immutability, owner-only)
example :
    mayOp carol carolIn (message "load" "document") (.load launchDoc) ∧
    ¬ mayKey writeKey carol (keyActor "k3" "active") (message "load" "document") (.load launchDoc) ∧
    ¬ mayKey readKey bob (keyActor "k1" "revoked") (message "load" "document") (.load roadmapDoc) ∧
    mayKey readKey bob (keyActor "k1" "active") (message "load" "document")
      (.load (withDerived [("%key_current", true)] roadmapDoc)) ∧
    ¬ mayKey readKey bob (keyActor "k1" "active") (message "load" "document")
      (.load (withDerived [("%key_current", false)] roadmapDoc)) ∧
    ¬ mayKey readKey bob (keyActor "k1" "active") (message "load" "document")
      (.load (leaveOut "%key_current" roadmapDoc)) ∧
    mayOp frank frankIn (message "load" "settings") (.load acmeSettings) ∧
    mayOp frank frankIn (message "load" "invitation") (.load erinInvitation) ∧
    ¬ mayOp frank frankIn (message "load" "billing") (.load acmeBilling) ∧
    ¬ mayOp frank frankIn (message "load" "document") (.load secretDoc) ∧
    ¬ mayOp frank frankIn (message "load" "document") (.load roadmapDoc) ∧
    ¬ mayOp frank frankIn (message "load" "audit") (.load auditEntry) ∧
    ¬ mayOp frank frankIn (message "save" "settings") (.update acmeSettings acmeSettings) ∧
    ¬ mayOp frank frankIn (message "load" "settings")
      (.load (inGlobex [("@id", "globex-settings")])) ∧
    mayOp frank frankIn (message "load" "settings")
      (.load (withDerived [("%support_current", true)] acmeSettings)) ∧
    ¬ mayOp frank frankIn (message "load" "settings")
      (.load (withDerived [("%support_current", false)] acmeSettings)) ∧
    ¬ mayOp frank frankIn (message "load" "settings")
      (.load (leaveOut "%support_current" acmeSettings)) := by decide

example :
    mayOp alice aliceIn (message "load" "audit") (.load auditEntry) ∧
    ¬ mayOp alice aliceIn (message "save" "audit") (.update auditEntry auditEntryEdited) ∧
    ¬ mayOp alice aliceIn (message "remove" "audit") (.remove auditEntry) ∧
    mayOp alice aliceIn (message "load" "billing") (.load acmeBilling) ∧
    mayOp alice aliceIn (message "remove" "organisation") (.remove acmeProfile) ∧
    mayOp alice aliceIn (message "save" "supportGrant") (.create acmeSupportGrant) ∧
    ¬ mayOp bob bobIn (message "load" "billing") (.load acmeBilling) ∧
    ¬ mayOp bob bobIn (message "remove" "organisation") (.remove acmeProfile) ∧
    ¬ mayOp bob bobIn (message "save" "supportGrant") (.create acmeSupportGrant) := by decide

end SenecaAccess.Coverage.Saas
