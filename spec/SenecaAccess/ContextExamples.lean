import SenecaAccess.Naming

/-!
# Worked examples: requests in a context

Two organisations, three projects, their roles, a chosen duty, and two users.
No stored policy names an organisation or a project: each holds where its actor
is held.
-/

namespace SenecaAccess.ContextExamples

open Patrun

/-! ## The configuration -/

/-- The kinds of actor. Entities carry `org_id`, `project_id` and `user_id`;
`duty` is chosen so a context may name it. -/
def kinds : Kinds :=
  [{ name := "org", sort := .carried "org_id" },
   { name := "project", sort := .carried "project_id", requires := ["org"] },
   { name := "user", sort := .carried "user_id" },
   { name := "duty", sort := .chosen, requires := ["org"] },
   { name := "role", sort := .plain, requires := ["org"] },
   { name := "group", sort := .plain }]

/-- An issue carries its organisation and its project. -/
def issue : EntityKind := { carries := ["org", "project"] }

/-- The settings of an organisation carry the organisation alone. -/
def settings : EntityKind := { carries := ["org"] }

/-- A profile carries its user. -/
def profile : EntityKind := { carries := ["user"] }

/-- The record of a project carries its organisation, and `project` by its own id. -/
def projectRecord : EntityKind := { carries := ["org"], recordOf := some "project" }

/-! ## The actors, their records and the memberships -/

def alice : Actor := ⟨"user", "alice"⟩
def bob : Actor := ⟨"user", "bob"⟩
def acme : Actor := ⟨"org", "acme"⟩
def initech : Actor := ⟨"org", "initech"⟩
def website : Actor := ⟨"project", "website"⟩
def api : Actor := ⟨"project", "api"⟩
def scratch : Actor := ⟨"project", "scratch"⟩
def acmeMembers : Actor := ⟨"role", "acme-members"⟩
def websiteDevelopers : Actor := ⟨"role", "website-developers"⟩
def initechGuests : Actor := ⟨"role", "initech-guests"⟩
def acmeOnCall : Actor := ⟨"duty", "acme-on-call"⟩
def admins : Actor := ⟨"group", "admins"⟩

/-- The records. Projects lie in `acme`; `scratch` also carries bob. -/
def records (actor : Actor) : Option (List (String × Value)) :=
  ([(alice, []), (bob, []), (acme, []), (initech, []),
    (website, [("org_id", "acme")]),
    (api, [("org_id", "acme")]),
    (scratch, [("org_id", "acme"), ("user_id", "bob")]),
    (acmeMembers, [("org_id", "acme")]),
    (websiteDevelopers, [("org_id", "acme"), ("project_id", "website")]),
    (initechGuests, [("org_id", "initech")]),
    (acmeOnCall, [("org_id", "acme")]),
    (admins, [])] : List (Actor × List (String × Value))).lookup actor

/-- Alice is a member of `acme`, developer of `website`, on call for `acme`, and guest of
`initech`. Bob is a guest of `initech` and a site administrator. -/
def memberships : List (Actor × Actor) :=
  [(alice, acmeMembers), (alice, websiteDevelopers), (alice, acmeOnCall),
   (alice, initechGuests), (bob, initechGuests), (bob, admins)]

/-- What the records and the memberships give. -/
def dir : Directory := Directory.ofRecords kinds records memberships

example : dir.reach alice =
    ([(alice, [("user", "alice")]),
      (acmeMembers, [("org", "acme")]),
      (websiteDevelopers, [("org", "acme"), ("project", "website")]),
      (acmeOnCall, [("org", "acme"), ("duty", "acme-on-call")]),
      (initechGuests, [("org", "initech")])] : List (Actor × Scope)) := by decide +kernel

/-- Stored policies: none names an organisation or a project. -/
def stored (actor : Actor) : Option StoredPolicy :=
  ([(acmeMembers, [([[("cmd", "load")], [("cmd", "report")]], [])]),
    (websiteDevelopers, [([[("cmd", "save")]], [])]),
    (acmeOnCall, [([[("cmd", "remove")]], [])]),
    (initechGuests, [([[("cmd", "load")]], [])]),
    (admins, [([[("cmd", "load")]], [])]),
    (alice, [([[("cmd", "load")], [("cmd", "save")], [("cmd", "greet")]], [])]),
    (bob, [([[("cmd", "load")], [("cmd", "save")], [("cmd", "greet")]], [])])] :
      List (Actor × StoredPolicy)).lookup actor

/-- The policy that each actor owns, as built for alice and for bob. -/
def forAlice : Actor → Policy := Policy.ownedBy stored alice.id
def forBob : Actor → Policy := Policy.ownedBy stored bob.id

/-- The messages. -/
def loading := queryOf [("cmd", "load")]
def saving := queryOf [("cmd", "save")]
def removing := queryOf [("cmd", "remove")]
def reporting := queryOf [("cmd", "report")]
def greeting := queryOf [("cmd", "greet")]

/-- No fact about the request is tested here. -/
def facts := queryOf []

/-- Three issues, the settings of `acme`, and a profile. -/
def websiteIssue := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website")]
def apiIssue := queryOf [("@id", "i2"), ("@org_id", "acme"), ("@project_id", "api")]
def initechIssue := queryOf [("@id", "i3"), ("@org_id", "initech"), ("@project_id", "intranet")]
def acmeSettings := queryOf [("@org_id", "acme")]
def aliceProfile := queryOf [("@user_id", "alice")]

/-- The ids of a list of entities. -/
def ids (entities : List Query) : List (Option Value) :=
  entities.map fun entity => entity "@id"

private abbrev mayEntity (owned : Actor → Policy) (user : Actor) (ctx : Scope)
    (kind : EntityKind) (msg entity : Query) : Prop :=
  dir.AllowsEntityIn kinds owned user ctx kind msg facts entity

private abbrev mayMsg (owned : Actor → Policy) (user : Actor) (ctx : Scope)
    (msg : Query) : Prop :=
  dir.AllowsMessageIn kinds owned user ctx msg facts

/-! ## Consistent, and completed -/

-- Completion from records, consistent vs inconsistent contexts, and missing records.
example :
    dir.completed [("project", "website")] = ([("project", "website"), ("org", "acme")] : Scope) ∧
    dir.Consistent [("org", "acme"), ("project", "website")] ∧
    ¬ dir.Consistent [("org", "initech"), ("project", "website")] ∧
    dir.completed [("org", "initech"), ("project", "website")] = [] ∧
    dir.completed [("org", "initech"), ("project", "website"), ("user", "bob")] =
      ([("user", "bob")] : Scope) ∧
    ¬ dir.Consistent [("project", "intranet")] := by decide

-- An actor whose id is `*` counts as having no record.
example : ¬ dir.Consistent [("org", "*")] :=
  Directory.starFree_ofRecords.not_consistent_of_names_star (pair := ("org", "*"))
    (by decide) rfl
example : dir.completed [("org", "*"), ("user", "bob")] = ([("user", "bob")] : Scope) := by
  decide

-- A context that names a plain kind (role or group) is never consistent.
example :
    dir.scope acmeMembers = some ([("org", "acme")] : Scope) ∧
    ¬ dir.GivesItself acmeMembers ∧
    ¬ dir.Consistent [("role", "acme-members")] ∧
    dir.completed [("role", "acme-members")] = [] ∧
    dir.completedFor alice [("role", "acme-members")] = ([("user", "alice")] : Scope) ∧
    dir.scope ⟨"role", "nobody"⟩ = none := by decide

example : ¬ dir.Consistent [("role", "nobody")] :=
  Directory.not_consistent_ofRecords_of_plain (pair := ("role", "nobody")) (by decide) (by decide)

example : ¬ dir.Consistent [("org", "acme"), ("group", "admins")] :=
  Directory.not_consistent_ofRecords_of_sort_plain (pair := ("group", "admins")) (by decide)
    (by decide) (by decide)

example : dir.completed [("org", "acme"), ("group", "admins"), ("user", "bob")] =
    ([("user", "bob")] : Scope) := by decide

-- Chosen kinds give themselves; `completedFor` adds the acting user only if absent.
example :
    dir.GivesItself acmeOnCall ∧
    dir.Consistent [("duty", "acme-on-call")] ∧
    dir.completed [("duty", "acme-on-call")] =
      ([("duty", "acme-on-call"), ("org", "acme")] : Scope) ∧
    dir.completedFor alice [("org", "acme")] = ([("org", "acme"), ("user", "alice")] : Scope) ∧
    dir.completedFor alice [("org", "acme"), ("user", "bob")] =
      ([("org", "acme"), ("user", "bob")] : Scope) := by decide

/-! ## Where an entity lies, and within -/

example :
    kinds.LiesIn [] issue websiteIssue [("org", "acme")] ∧
    kinds.LiesIn [] issue websiteIssue [("org", "acme"), ("project", "website")] ∧
    ¬ kinds.LiesIn [] issue websiteIssue [("org", "acme"), ("project", "api")] ∧
    ¬ kinds.LiesIn [] issue websiteIssue [("org", "initech")] ∧
    ¬ kinds.LiesIn [] settings acmeSettings [("org", "acme"), ("project", "website")] ∧
    ¬ kinds.LiesIn [] issue websiteIssue [("org", "acme"), ("duty", "acme-on-call")] ∧
    kinds.LiesIn [("duty", "acme-on-call")] issue websiteIssue
      [("org", "acme"), ("duty", "acme-on-call")] ∧
    kinds.LiesIn [] projectRecord (queryOf [("@id", "website"), ("@org_id", "acme")])
      [("org", "acme"), ("project", "website")] ∧
    kinds.Within [("org", "acme")] issue websiteIssue ∧
    ¬ kinds.Within [("org", "initech")] issue websiteIssue ∧
    kinds.Within [("org", "acme"), ("project", "website")] settings acmeSettings ∧
    ¬ kinds.Within [("project", "website")] issue (queryOf [("@org_id", "acme")]) := by decide

/-! ## A request on an entity -/

-- No context, cross-org context, project scoping, and non-carrying entity kinds.
example :
    mayEntity forAlice alice [] issue loading websiteIssue ∧
    mayEntity forAlice alice [] issue loading initechIssue ∧
    ¬ mayEntity forAlice alice [("org", "initech")] issue loading websiteIssue ∧
    mayEntity forAlice alice [] issue saving websiteIssue ∧
    ¬ mayEntity forAlice alice [] issue saving apiIssue ∧
    ¬ mayEntity forAlice alice [] settings saving acmeSettings := by decide +kernel

-- Global admin policy vs scoped policies, and user-owned entities.
example :
    dir.inForce kinds bob [] issue websiteIssue = [admins] ∧
    mayEntity forBob bob [] issue loading websiteIssue ∧
    ¬ mayEntity forBob bob [] issue saving websiteIssue ∧
    dir.inForce kinds alice [] issue websiteIssue = [acmeMembers, websiteDevelopers] ∧
    dir.inForce kinds alice [] profile aliceProfile = [alice] ∧
    mayEntity forAlice alice [] profile saving aliceProfile := by decide +kernel

-- Chosen kinds hold only while the context names them, and stay scoped to their org.
example :
    mayEntity forAlice alice [("duty", "acme-on-call")] issue removing websiteIssue ∧
    ¬ mayEntity forAlice alice [("org", "acme")] issue removing websiteIssue ∧
    acmeOnCall ∉ dir.inForce kinds alice [("duty", "acme-on-call")] issue initechIssue := by
  decide +kernel

-- Updates are checked at both ends; lists filter entity-by-entity; inconsistent contexts still
-- enforce `Within` on the context as sent.
example :
    dir.AllowsOperationIn kinds forAlice alice [] issue saving facts
      (.update websiteIssue websiteIssue) ∧
    ¬ dir.AllowsOperationIn kinds forAlice alice [] issue saving facts
      (.update websiteIssue apiIssue) ∧
    ids (dir.visibleIn kinds forAlice alice [] issue loading facts
      [websiteIssue, apiIssue, initechIssue]) = ids [websiteIssue, apiIssue, initechIssue] ∧
    ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts
      [websiteIssue, apiIssue, initechIssue]) = ids [websiteIssue, apiIssue] ∧
    ¬ mayEntity forAlice alice [("org", "initech"), ("project", "website")]
      issue loading websiteIssue := by decide +kernel

/-! ## A message that names no entity -/

-- Policies in force for messages across empty, org, project, other-user, inconsistent, and admin contexts.
example :
    dir.inForceMessage alice [("org", "acme")] = [alice, acmeMembers] ∧
    mayMsg forAlice alice [("org", "acme")] reporting ∧
    dir.inForceMessage alice [] = [alice] ∧
    ¬ mayMsg forAlice alice [] reporting ∧
    mayMsg forAlice alice [] greeting ∧
    dir.inForceMessage alice [("project", "website")] = [alice, acmeMembers, websiteDevelopers] ∧
    dir.inForceMessage alice [("org", "acme"), ("user", "bob")] = [acmeMembers] ∧
    ¬ mayMsg forAlice alice [("org", "acme"), ("user", "bob")] greeting ∧
    dir.inForceMessage alice [("org", "initech"), ("project", "website")] = [alice] ∧
    dir.inForceMessage bob [("org", "acme"), ("user", "alice")] = [admins] := by decide +kernel

-- Message ownership ids must repeat the context as sent (no record lookup).
example :
    mayMsg forAlice alice [("org", "acme")] (queryOf [("cmd", "report"), ("org_id", "acme")]) ∧
    ¬ mayMsg forAlice alice [("org", "acme")] (queryOf [("cmd", "report"), ("org_id", "initech")]) ∧
    ¬ mayMsg forAlice alice [("org", "acme")]
      (queryOf [("cmd", "report"), ("project_id", "website")]) ∧
    ¬ mayMsg forBob bob [("project", "website")] (queryOf [("cmd", "greet"), ("org_id", "acme")]) ∧
    ¬ mayMsg forBob bob [("project", "website")]
      (queryOf [("cmd", "greet"), ("org_id", "initech")]) ∧
    mayMsg forBob bob [("project", "website")]
      (queryOf [("cmd", "greet"), ("project_id", "website")]) := by decide +kernel

-- `user_id` is compared with the acting user unless the context names a user.
example :
    sentFor alice [] = ([("user", "alice")] : Scope) ∧
    sentFor alice [("org", "acme"), ("user", "bob")] =
      ([("org", "acme"), ("user", "bob")] : Scope) := by decide

example :
    mayMsg forAlice alice [] (queryOf [("cmd", "greet"), ("user_id", "alice")]) ∧
    ¬ mayMsg forAlice alice [] (queryOf [("cmd", "greet"), ("user_id", "bob")]) ∧
    mayMsg forAlice alice [("org", "acme"), ("user", "bob")]
      (queryOf [("cmd", "report"), ("user_id", "bob")]) ∧
    ¬ mayMsg forAlice alice [("org", "acme"), ("user", "bob")]
      (queryOf [("cmd", "report"), ("user_id", "alice")]) := by decide +kernel

-- Duplicate kinds in context reject any ownership field for that kind, while bare messages pass.
example :
    ¬ kinds.Repeats (sentFor alice [("org", "acme"), ("org", "initech")])
      (queryOf [("cmd", "greet"), ("org_id", "acme")]) ∧
    ¬ kinds.Repeats (sentFor alice [("org", "acme"), ("org", "initech")])
      (queryOf [("cmd", "greet"), ("org_id", "initech")]) ∧
    kinds.Repeats (sentFor alice [("org", "acme"), ("org", "initech")]) greeting := by decide

example :
    ¬ mayMsg forAlice alice [("org", "acme"), ("org", "initech")]
      (queryOf [("cmd", "greet"), ("org_id", "acme")]) ∧
    ¬ mayMsg forAlice alice [("org", "acme"), ("org", "initech")]
      (queryOf [("cmd", "greet"), ("org_id", "initech")]) ∧
    mayMsg forAlice alice [("org", "acme"), ("org", "initech")] greeting ∧
    mayMsg forAlice alice [("org", "initech"), ("project", "website")]
      (queryOf [("cmd", "greet"), ("org_id", "initech"), ("project_id", "website")]) := by
  decide +kernel

/-! ## A request in a context that names a plain kind -/

example :
    ¬ mayMsg forAlice alice [("role", "acme-members")] reporting ∧
    mayMsg forAlice alice [("duty", "acme-on-call")] reporting ∧
    mayEntity forAlice alice [("role", "acme-members")] issue loading websiteIssue ∧
    ¬ mayEntity forAlice alice [("org", "initech"), ("role", "acme-members")]
      issue loading websiteIssue := by decide +kernel

/-! ## What a context names -/

-- Naming more carried kinds never allows an entity that was refused.
example : mayEntity forAlice alice [] issue loading websiteIssue :=
  Directory.AllowsEntityIn.of_more_carried (more := [("project", "website")]) (by decide)
    (by decide) (fun _ hmem => absurd hmem List.not_mem_nil)
    (fun pair hmem _ => by rw [List.mem_singleton.mp hmem]; exact ⟨"project_id", by decide⟩)
    (by decide +kernel)

-- Naming more can refuse an entity; naming a chosen kind can grant; entity vs message scoping.
example :
    mayEntity forAlice alice [("org", "acme")] issue loading apiIssue ∧
    ¬ mayEntity forAlice alice [("org", "acme"), ("project", "website")] issue loading apiIssue ∧
    ¬ mayEntity forAlice alice [] issue removing websiteIssue ∧
    mayEntity forAlice alice [("duty", "acme-on-call")] issue removing websiteIssue ∧
    websiteDevelopers ∈ dir.inForce kinds alice [("project", "website")] issue websiteIssue ∧
    websiteDevelopers ∈ dir.inForceMessage alice [("project", "website")] ∧
    websiteDevelopers ∈ dir.inForce kinds alice [("org", "acme")] issue websiteIssue ∧
    websiteDevelopers ∉ dir.inForceMessage alice [("org", "acme")] := by decide +kernel

-- A user who holds nothing in what a context names gets the same policies whether consistent or not.
example : ¬ dir.Consistent [("org", "acme"), ("project", "intranet")] := by decide
example :
    dir.inForceMessage bob [("org", "acme")] = [bob, admins] ∧
    dir.inForceMessage bob [("org", "acme"), ("project", "intranet")] = [bob, admins] ∧
    dir.inForceMessage bob [] = [bob, admins] ∧
    dir.inForceMessage bob [("org", "acme"), ("project", "website")] = [bob, admins] ∧
    mayMsg forBob bob [("org", "acme"), ("project", "website")]
      (queryOf [("cmd", "greet"), ("org_id", "acme")]) ∧
    mayMsg forBob bob [("org", "acme"), ("project", "intranet")]
      (queryOf [("cmd", "greet"), ("org_id", "acme")]) := by decide +kernel

-- `allowsMessageIn_iff_userAlone` characterization for bob.
example : mayMsg forBob bob [("org", "acme"), ("project", "intranet")]
      (queryOf [("cmd", "greet"), ("org_id", "acme")]) ↔
    kinds.Repeats (sentFor bob [("org", "acme"), ("project", "intranet")])
        (queryOf [("cmd", "greet"), ("org_id", "acme")]) ∧
      ∃ actor, dir.InForceMessage bob [] actor ∧
        (forBob actor).AllowsMessage (queryOf [("cmd", "greet"), ("org_id", "acme")]) facts :=
  Directory.allowsMessageIn_iff_userAlone (by decide) (by decide +kernel)
    (fun other scope hheld hne pair hmem =>
      (by decide +kernel : ∀ entry ∈ dir.reach bob, entry.1 ≠ bob → ∀ pair ∈ entry.2,
          pair ∉ dir.together [("org", "acme"), ("project", "intranet")])
        (other, scope) (Directory.mem_reach.mpr hheld) hne pair hmem)

-- A project record carrying another user (`scratch` carries `bob`) puts alice's policy out of force,
-- while message `user_id` is still checked against what was sent.
example :
    dir.completedFor alice [("project", "scratch")] =
      ([("project", "scratch"), ("org", "acme"), ("user", "bob")] : Scope) ∧
    sentFor alice [("project", "scratch")] =
      ([("project", "scratch"), ("user", "alice")] : Scope) := by decide

example :
    dir.inForceMessage alice [("project", "scratch")] = [acmeMembers] ∧
    mayMsg forAlice alice [("project", "scratch")]
      (queryOf [("cmd", "report"), ("user_id", "alice")]) ∧
    ¬ mayMsg forAlice alice [("project", "scratch")]
      (queryOf [("cmd", "report"), ("user_id", "bob")]) ∧
    mayMsg forAlice alice [("project", "website")] greeting ∧
    ¬ mayMsg forAlice alice [("project", "scratch")] greeting := by decide +kernel

/-- A project of `acme` that is alice's own. -/
def notes : Actor := ⟨"project", "notes"⟩

/-- The records, with the record of `notes`. -/
def recordsWithNotes (actor : Actor) : Option (List (String × Value)) :=
  if actor = notes then some [("org_id", "acme"), ("user_id", "alice")] else records actor

/-- What those records and the same memberships give. -/
def withNotes : Directory := Directory.ofRecords kinds recordsWithNotes memberships

-- A project record carrying another user reveals its org when completed.
example :
    withNotes.completedFor bob [("org", "acme"), ("project", "notes")] =
      ([("org", "acme"), ("project", "notes"), ("user", "alice")] : Scope) ∧
    ¬ withNotes.Consistent [("org", "initech"), ("project", "notes")] := by decide

example :
    mayMsg forBob bob [("org", "acme"), ("project", "notes")] greeting ∧
    withNotes.inForceMessage bob [("org", "acme"), ("project", "notes")] = [admins] ∧
    ¬ withNotes.AllowsMessageIn kinds forBob bob [("org", "acme"), ("project", "notes")]
      greeting facts ∧
    withNotes.AllowsMessageIn kinds forBob bob [("org", "initech"), ("project", "notes")]
      greeting facts := by decide +kernel

/-! ## Ownership never grants -/

example : (dir.applies forAlice alice).AllowsEntity loading facts websiteIssue :=
  Directory.AllowsEntityIn.applies
    (show mayEntity forAlice alice [] issue loading websiteIssue by decide +kernel)

example : (dir.applies forAlice alice).AllowsEntity saving facts apiIssue := by decide +kernel

end SenecaAccess.ContextExamples
