import SenecaAccess.Naming

/-!
# Worked examples: requests in a context

Two organisations, three projects, their roles, a duty that is switched on
by the context, and two users. No stored policy names an organisation or a
project: each holds where its actor is held. The build checks every
example, so it fails if any of them is false. Most are proofs by `decide`
or by `decide +kernel`, and a few apply a theorem.
-/

namespace SenecaAccess.ContextExamples

open Patrun

/-! ## The configuration -/

/-- The kinds of actor. Entities carry `org_id`, `project_id` and
`user_id`. A duty is chosen: no entity carries it, and a context may name
it. -/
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

/-- The record of a project carries its organisation, and the kind
`project` by its own id. -/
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

/-- The records. The projects lie in `acme`. The record of the project
`scratch` also carries a user: it is bob's own. -/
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

/-- The memberships. Alice is a member of `acme`, a developer of its
project `website`, on call for `acme`, and a guest of `initech`. Bob is a
guest of `initech` and a site administrator. -/
def memberships : List (Actor × Actor) :=
  [(alice, acmeMembers), (alice, websiteDevelopers), (alice, acmeOnCall),
   (alice, initechGuests), (bob, initechGuests), (bob, admins)]

/-- What the records and the memberships give. -/
def dir : Directory := Directory.ofRecords kinds records memberships

/-- The reach of alice: each actor with the scope that it is held in. -/
example : dir.reach alice =
    ([(alice, [("user", "alice")]),
      (acmeMembers, [("org", "acme")]),
      (websiteDevelopers, [("org", "acme"), ("project", "website")]),
      (acmeOnCall, [("org", "acme"), ("duty", "acme-on-call")]),
      (initechGuests, [("org", "initech")])] : List (Actor × Scope)) := by decide +kernel

/--
The stored policy of each actor. None names an organisation or a project.
A member loads, and asks for a report. A developer saves. Whoever is on
call removes. A guest loads. A site administrator loads. A user loads and
saves, and greets.
-/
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

/-! ## Consistent, and completed -/

/-- A context that names a project alone is completed with the organisation
that the project lies in, from the record of the project. -/
example : dir.completed [("project", "website")] =
    ([("project", "website"), ("org", "acme")] : Scope) := by decide

/-- A context that names a project and its organisation is consistent. -/
example : dir.Consistent [("org", "acme"), ("project", "website")] := by decide

/-- A context that names a project and another organisation is not
consistent. Its completed context gives nothing. -/
example : ¬ dir.Consistent [("org", "initech"), ("project", "website")] := by decide
example : dir.completed [("org", "initech"), ("project", "website")] = [] := by decide

/-- With a user, such a context is completed as that user alone. -/
example : dir.completed [("org", "initech"), ("project", "website"), ("user", "bob")] =
    ([("user", "bob")] : Scope) := by decide

/-- A context that names an actor with no record is not consistent. -/
example : ¬ dir.Consistent [("project", "intranet")] := by decide

/-- Neither is a context that names an actor whose id is the text `*`,
whatever the records hold: such an actor counts as having no record
(statement 56 of `sketch/access-resolution/plan.md`, section 1). -/
example : ¬ dir.Consistent [("org", "*")] :=
  Directory.starFree_ofRecords.not_consistent_of_names_star (pair := ("org", "*"))
    (by decide) rfl
example : dir.completed [("org", "*"), ("user", "bob")] = ([("user", "bob")] : Scope) := by
  decide

/-- **A context that names a plain kind is not consistent** (statement 58
of `sketch/access-resolution/plan.md`, section 1). A role is of a plain
kind. The record of the role `acme-members` gives the organisation `acme`,
and it does not give the role itself. So the context is not completed with
the organisation. -/
example : dir.scope acmeMembers = some ([("org", "acme")] : Scope) := by decide
example : ¬ dir.GivesItself acmeMembers := by decide
example : ¬ dir.Consistent [("role", "acme-members")] := by decide
example : dir.completed [("role", "acme-members")] = [] := by decide

/-- For a message that names no entity, such a context is completed as the
acting user alone. -/
example : dir.completedFor alice [("role", "acme-members")] =
    ([("user", "alice")] : Scope) := by decide

/-- A role with no record is answered alike: a context that names it is
not consistent, by the theorem. -/
example : dir.scope ⟨"role", "nobody"⟩ = none := by decide
example : ¬ dir.Consistent [("role", "nobody")] :=
  Directory.not_consistent_ofRecords_of_plain (pair := ("role", "nobody")) (by decide)
    (by decide)

/-- A group is of a plain kind as well, and a context that names one beside
an organisation is not consistent. With a user, it is completed as that
user alone. -/
example : ¬ dir.Consistent [("org", "acme"), ("group", "admins")] :=
  Directory.not_consistent_ofRecords_of_sort_plain (pair := ("group", "admins")) (by decide)
    (by decide) (by decide)
example : dir.completed [("org", "acme"), ("group", "admins"), ("user", "bob")] =
    ([("user", "bob")] : Scope) := by decide

/-- A duty is of a chosen kind. Its record gives the duty itself, and a
context may name it. -/
example : dir.GivesItself acmeOnCall := by decide
example : dir.Consistent [("duty", "acme-on-call")] := by decide
example : dir.completed [("duty", "acme-on-call")] =
    ([("duty", "acme-on-call"), ("org", "acme")] : Scope) := by decide

/-- For a message that names no entity, where the context names no user,
the completed context also gives the acting user. -/
example : dir.completedFor alice [("org", "acme")] =
    ([("org", "acme"), ("user", "alice")] : Scope) := by decide

/-- A context that names another user keeps that user. -/
example : dir.completedFor alice [("org", "acme"), ("user", "bob")] =
    ([("org", "acme"), ("user", "bob")] : Scope) := by decide

/-! ## Where an entity lies, and within -/

/-- An issue of the project `website` lies in the organisation, and in the
project. It does not lie in the other project, nor in `initech`. -/
example : kinds.LiesIn [] issue websiteIssue [("org", "acme")] := by decide
example : kinds.LiesIn [] issue websiteIssue [("org", "acme"), ("project", "website")] := by
  decide
example : ¬ kinds.LiesIn [] issue websiteIssue [("org", "acme"), ("project", "api")] := by
  decide
example : ¬ kinds.LiesIn [] issue websiteIssue [("org", "initech")] := by decide

/-- The settings of an organisation carry no project, so they lie in the
scope of no role of a project. -/
example : ¬ kinds.LiesIn [] settings acmeSettings [("org", "acme"), ("project", "website")] := by
  decide

/-- No entity lies in a scope that names a chosen kind, unless the
completed context gives that kind. -/
example : ¬ kinds.LiesIn [] issue websiteIssue [("org", "acme"), ("duty", "acme-on-call")] := by
  decide
example : kinds.LiesIn [("duty", "acme-on-call")] issue websiteIssue
    [("org", "acme"), ("duty", "acme-on-call")] := by decide

/-- The record of the project `website` carries the kind `project` by its
own id. -/
example : kinds.LiesIn [] projectRecord (queryOf [("@id", "website"), ("@org_id", "acme")])
    [("org", "acme"), ("project", "website")] := by decide

/-- An issue is within the context of its organisation, and not within the
context of another. -/
example : kinds.Within [("org", "acme")] issue websiteIssue := by decide
example : ¬ kinds.Within [("org", "initech")] issue websiteIssue := by decide

/-- A kind that the kind of entity does not carry puts no condition: the
settings of `acme` are within a context that names a project. -/
example : kinds.Within [("org", "acme"), ("project", "website")] settings acmeSettings := by
  decide

/-- A field with no value is not a match. -/
example : ¬ kinds.Within [("project", "website")] issue (queryOf [("@org_id", "acme")]) := by
  decide

/-! ## A request on an entity -/

/-- With no context, alice loads an issue of `acme`: the entity says where
it is, and the members' policy is in force for it. -/
example : dir.AllowsEntityIn kinds forAlice alice [] issue loading facts websiteIssue := by
  decide +kernel

/-- She loads an issue of `initech` as well, as a guest there. So "all my
issues" can be asked with no context. -/
example : dir.AllowsEntityIn kinds forAlice alice [] issue loading facts initechIssue := by
  decide +kernel

/-- In the context of `initech`, an issue of `acme` is not within the
context, whatever policy allows it. -/
example : ¬ dir.AllowsEntityIn kinds forAlice alice [("org", "initech")] issue loading facts
    websiteIssue := by decide +kernel

/-- A developer of `website` saves an issue of that project, and not an
issue of the project `api`. The stored policy names no project. -/
example : dir.AllowsEntityIn kinds forAlice alice [] issue saving facts websiteIssue := by
  decide +kernel
example : ¬ dir.AllowsEntityIn kinds forAlice alice [] issue saving facts apiIssue := by
  decide +kernel

/-- The developers' policy says nothing about the settings of the
organisation, which carry no project. -/
example : ¬ dir.AllowsEntityIn kinds forAlice alice [] settings saving facts acmeSettings := by
  decide +kernel

/-- Bob is a guest of `initech` alone. No policy that he holds is in force
for an issue of `acme` but the administrators', which is held everywhere
and lets him load it. He saves nothing there. -/
example : dir.inForce kinds bob [] issue websiteIssue = [admins] := by decide +kernel
example : dir.AllowsEntityIn kinds forBob bob [] issue loading facts websiteIssue := by
  decide +kernel
example : ¬ dir.AllowsEntityIn kinds forBob bob [] issue saving facts websiteIssue := by
  decide +kernel

/-- The policies in force for alice, for an issue of `website`. -/
example : dir.inForce kinds alice [] issue websiteIssue = [acmeMembers, websiteDevelopers] := by
  decide +kernel

/-- A user's own policy is in force for what carries that user. -/
example : dir.inForce kinds alice [] profile aliceProfile = [alice] := by decide +kernel
example : dir.AllowsEntityIn kinds forAlice alice [] profile saving facts aliceProfile := by
  decide +kernel

/-- **A chosen kind holds only while the context names it.** Alice removes
an issue of `acme` in the context of her duty, and not otherwise. -/
example : dir.AllowsEntityIn kinds forAlice alice [("duty", "acme-on-call")] issue removing
    facts websiteIssue := by decide +kernel
example : ¬ dir.AllowsEntityIn kinds forAlice alice [("org", "acme")] issue removing facts
    websiteIssue := by decide +kernel

/-- The duty is a duty of `acme`: it is held in the scope of that
organisation and the duty. Its policy is not in force for an issue of
`initech`, in the context that names the duty. -/
example : acmeOnCall ∉ dir.inForce kinds alice [("duty", "acme-on-call")] issue initechIssue := by
  decide +kernel

/-- **An update is checked at both ends.** Moving an issue from `website`
to `api` needs the save to be granted in both projects. -/
example : dir.AllowsOperationIn kinds forAlice alice [] issue saving facts
    (.update websiteIssue websiteIssue) := by decide +kernel
example : ¬ dir.AllowsOperationIn kinds forAlice alice [] issue saving facts
    (.update websiteIssue apiIssue) := by decide +kernel

/-- **A list is checked one entity at a time.** With no context alice sees
the issues of both organisations. In the context of `acme` she sees those
of `acme`. -/
example : ids (dir.visibleIn kinds forAlice alice [] issue loading facts
    [websiteIssue, apiIssue, initechIssue]) = ids [websiteIssue, apiIssue, initechIssue] := by
  decide +kernel
example : ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts
    [websiteIssue, apiIssue, initechIssue]) = ids [websiteIssue, apiIssue] := by
  decide +kernel

/-- In a context that is not consistent, "within" reads the context as it
was sent. The issue of `website` carries `acme`, and the context names
`initech`. -/
example : ¬ dir.AllowsEntityIn kinds forAlice alice [("org", "initech"), ("project", "website")]
    issue loading facts websiteIssue := by decide +kernel

/-! ## A message that names no entity -/

def reporting := queryOf [("cmd", "report")]
def greeting := queryOf [("cmd", "greet")]

/-- A message lies where the completed context says. In the context of
`acme` the members' policy is in force, and so is alice's own. -/
example : dir.inForceMessage alice [("org", "acme")] = [alice, acmeMembers] := by
  decide +kernel
example : dir.AllowsMessageIn kinds forAlice alice [("org", "acme")] reporting facts := by
  decide +kernel

/-- With no context, no policy that is held in an organisation is in force
for a message. -/
example : dir.inForceMessage alice [] = [alice] := by decide +kernel
example : ¬ dir.AllowsMessageIn kinds forAlice alice [] reporting facts := by decide +kernel
example : dir.AllowsMessageIn kinds forAlice alice [] greeting facts := by decide +kernel

/-- A context that names a project brings in the role of the project and
the role of its organisation. -/
example : dir.inForceMessage alice [("project", "website")] =
    [alice, acmeMembers, websiteDevelopers] := by decide +kernel

/-- A context that names another user puts alice's own policy out of
force. -/
example : dir.inForceMessage alice [("org", "acme"), ("user", "bob")] = [acmeMembers] := by
  decide +kernel
example : ¬ dir.AllowsMessageIn kinds forAlice alice [("org", "acme"), ("user", "bob")] greeting
    facts := by decide +kernel

/-- In a context that is not consistent, the user's own policy stays in
force, and no policy of an organisation is. -/
example : dir.inForceMessage alice [("org", "initech"), ("project", "website")] = [alice] := by
  decide +kernel

/-- A policy that is held everywhere is in force in every context. -/
example : dir.inForceMessage bob [("org", "acme"), ("user", "alice")] = [admins] := by
  decide +kernel

/-- **A message's own ids repeat the context as it was sent.** A key that
is named as an ownership field must hold the id that the context names for
the kind of that field. -/
example : dir.AllowsMessageIn kinds forAlice alice [("org", "acme")]
    (queryOf [("cmd", "report"), ("org_id", "acme")]) facts := by decide +kernel
example : ¬ dir.AllowsMessageIn kinds forAlice alice [("org", "acme")]
    (queryOf [("cmd", "report"), ("org_id", "initech")]) facts := by decide +kernel

/-- A key for a kind that the context does not name is refused. -/
example : ¬ dir.AllowsMessageIn kinds forAlice alice [("org", "acme")]
    (queryOf [("cmd", "report"), ("project_id", "website")]) facts := by decide +kernel

/-- No record is read for the comparison. The project `website` lies in
`acme`, and the context of the project alone names no organisation. So a
greeting that holds the id of an organisation is refused there, whichever
organisation it is, and bob does not learn from it where the project lies.
A greeting that holds the id of the project repeats what was sent. -/
example : ¬ dir.AllowsMessageIn kinds forBob bob [("project", "website")]
    (queryOf [("cmd", "greet"), ("org_id", "acme")]) facts := by decide +kernel
example : ¬ dir.AllowsMessageIn kinds forBob bob [("project", "website")]
    (queryOf [("cmd", "greet"), ("org_id", "initech")]) facts := by decide +kernel
example : dir.AllowsMessageIn kinds forBob bob [("project", "website")]
    (queryOf [("cmd", "greet"), ("project_id", "website")]) facts := by decide +kernel

/-- The user's field is compared with the acting user where the context
names no user, and with the user that the context names where it names
one. -/
example : sentFor alice [] = ([("user", "alice")] : Scope) := by decide
example : sentFor alice [("org", "acme"), ("user", "bob")] =
    ([("org", "acme"), ("user", "bob")] : Scope) := by decide
example : dir.AllowsMessageIn kinds forAlice alice []
    (queryOf [("cmd", "greet"), ("user_id", "alice")]) facts := by decide +kernel
example : ¬ dir.AllowsMessageIn kinds forAlice alice []
    (queryOf [("cmd", "greet"), ("user_id", "bob")]) facts := by decide +kernel
example : dir.AllowsMessageIn kinds forAlice alice [("org", "acme"), ("user", "bob")]
    (queryOf [("cmd", "report"), ("user_id", "bob")]) facts := by decide +kernel
example : ¬ dir.AllowsMessageIn kinds forAlice alice [("org", "acme"), ("user", "bob")]
    (queryOf [("cmd", "report"), ("user_id", "alice")]) facts := by decide +kernel

/-- A key for a kind that the context names with two ids is refused,
whichever of the two it holds. A message that holds no ownership field
repeats every context. -/
example : ¬ kinds.Repeats (sentFor alice [("org", "acme"), ("org", "initech")])
    (queryOf [("cmd", "greet"), ("org_id", "acme")]) := by decide
example : ¬ kinds.Repeats (sentFor alice [("org", "acme"), ("org", "initech")])
    (queryOf [("cmd", "greet"), ("org_id", "initech")]) := by decide
example : kinds.Repeats (sentFor alice [("org", "acme"), ("org", "initech")]) greeting := by
  decide

/-- So a greeting that holds either id is refused in that context. The
context is not consistent, and alice's own policy is in force in it: the
greeting that holds no ownership field is allowed. -/
example : ¬ dir.AllowsMessageIn kinds forAlice alice [("org", "acme"), ("org", "initech")]
    (queryOf [("cmd", "greet"), ("org_id", "acme")]) facts := by decide +kernel
example : ¬ dir.AllowsMessageIn kinds forAlice alice [("org", "acme"), ("org", "initech")]
    (queryOf [("cmd", "greet"), ("org_id", "initech")]) facts := by decide +kernel
example : dir.AllowsMessageIn kinds forAlice alice [("org", "acme"), ("org", "initech")]
    greeting facts := by decide +kernel

/-- In a context that is not consistent, a message may hold ids that do
not hold together: they repeat what was sent. The project `website` lies
in `acme`. Alice's own policy is in force in the context that names it
beside `initech`, and lets her greet. -/
example : dir.AllowsMessageIn kinds forAlice alice [("org", "initech"), ("project", "website")]
    (queryOf [("cmd", "greet"), ("org_id", "initech"), ("project_id", "website")]) facts := by
  decide +kernel

/-! ## A request in a context that names a plain kind -/

/-- **A message in a context that names a role.** Such a context is not
consistent (statement 58 of `sketch/access-resolution/plan.md`,
section 1), so it is answered with the policies in force of the context
that names its user alone. The members of `acme` may ask for a report in
the organisation, and alice is one of them. The context that names their
role is not completed with the organisation, so the report is refused
there. A duty is of a chosen kind: the context that names alice's duty is
completed with the organisation, and the report is allowed. -/
example : ¬ dir.AllowsMessageIn kinds forAlice alice [("role", "acme-members")] reporting
    facts := by decide +kernel
example : dir.AllowsMessageIn kinds forAlice alice [("duty", "acme-on-call")] reporting
    facts := by decide +kernel

/-- **A request on an entity** is also asked to be within the context as
it was sent. Alice loads the issue of `website` in the context that names
the role alone, as she does with no context. Beside the organisation
`initech`, the issue is not within what was sent, and the load is
refused. -/
example : dir.AllowsEntityIn kinds forAlice alice [("role", "acme-members")] issue loading
    facts websiteIssue := by decide +kernel
example : ¬ dir.AllowsEntityIn kinds forAlice alice
    [("org", "initech"), ("role", "acme-members")] issue loading facts websiteIssue := by
  decide +kernel

/-! ## What a context names -/

/-- **Naming more never allows an entity that was refused.** Alice loads
the issue of `website` in the context of that project, so she loads it
with no context. -/
example : dir.AllowsEntityIn kinds forAlice alice [] issue loading facts websiteIssue :=
  Directory.AllowsEntityIn.of_more_carried (more := [("project", "website")]) (by decide)
    (by decide) (fun _ hmem => absurd hmem List.not_mem_nil)
    (fun pair hmem _ => by
      rw [List.mem_singleton.mp hmem]
      exact ⟨"project_id", by decide⟩)
    (by decide +kernel)

/-- Naming more can refuse what was allowed: the issue of `api` is not
within the context of the project `website`. -/
example : dir.AllowsEntityIn kinds forAlice alice [("org", "acme")] issue loading facts
    apiIssue := by decide +kernel
example : ¬ dir.AllowsEntityIn kinds forAlice alice [("org", "acme"), ("project", "website")]
    issue loading facts apiIssue := by decide +kernel

/-- Naming a chosen kind is another matter. It brings a policy into force,
and allows what was refused without it. -/
example : ¬ dir.AllowsEntityIn kinds forAlice alice [] issue removing facts websiteIssue := by
  decide +kernel
example : dir.AllowsEntityIn kinds forAlice alice [("duty", "acme-on-call")] issue removing
    facts websiteIssue := by decide +kernel

/-- Where the context names the project, the role of its developers is in
force for an issue of the project and for a message alike. Where the
context names the organisation alone, the role is in force for the issue,
which says where it is, and not for a message. -/
example : websiteDevelopers ∈ dir.inForce kinds alice [("project", "website")] issue
    websiteIssue := by decide +kernel
example : websiteDevelopers ∈ dir.inForceMessage alice [("project", "website")] := by
  decide +kernel
example : websiteDevelopers ∈ dir.inForce kinds alice [("org", "acme")] issue websiteIssue := by
  decide +kernel
example : websiteDevelopers ∉ dir.inForceMessage alice [("org", "acme")] := by decide +kernel

/-- **A user who holds nothing in what a context names.** Bob holds no
role in `acme`. For a message, the policies in force for him are the same
in the context of `acme`, in a context of `acme` that is not consistent,
and with no context: his own, and the administrators', which is held
everywhere. -/
example : dir.inForceMessage bob [("org", "acme")] = [bob, admins] := by decide +kernel
example : ¬ dir.Consistent [("org", "acme"), ("project", "intranet")] := by decide
example : dir.inForceMessage bob [("org", "acme"), ("project", "intranet")] = [bob, admins] := by
  decide +kernel
example : dir.inForceMessage bob [] = [bob, admins] := by decide +kernel

/-- The answer is the same as well. A greeting that holds the id of `acme`
repeats the context as it was sent, whether or not the context is
consistent, and the policies in force are the same in both. -/
example : dir.inForceMessage bob [("org", "acme"), ("project", "website")] = [bob, admins] := by
  decide +kernel
example : dir.AllowsMessageIn kinds forBob bob [("org", "acme"), ("project", "website")]
    (queryOf [("cmd", "greet"), ("org_id", "acme")]) facts := by decide +kernel
example : dir.AllowsMessageIn kinds forBob bob [("org", "acme"), ("project", "intranet")]
    (queryOf [("cmd", "greet"), ("org_id", "acme")]) facts := by decide +kernel

/-- So bob is answered by what he sent and by the policies in force of the
context that names its user alone, which here is the empty context. Three
things are asked: that his record gives him alone, that no record of what
the context names gives a user, and that nothing else in his reach is held
in what the context and those records give. -/
example : dir.AllowsMessageIn kinds forBob bob [("org", "acme"), ("project", "intranet")]
      (queryOf [("cmd", "greet"), ("org_id", "acme")]) facts ↔
    kinds.Repeats (sentFor bob [("org", "acme"), ("project", "intranet")])
        (queryOf [("cmd", "greet"), ("org_id", "acme")]) ∧
      ∃ actor, dir.InForceMessage bob [] actor ∧
        (forBob actor).AllowsMessage (queryOf [("cmd", "greet"), ("org_id", "acme")]) facts :=
  Directory.allowsMessageIn_iff_userAlone (by decide) (by decide +kernel)
    (fun other scope hheld hne pair hmem =>
      (by decide +kernel : ∀ entry ∈ dir.reach bob, entry.1 ≠ bob → ∀ pair ∈ entry.2,
          pair ∉ dir.together [("org", "acme"), ("project", "intranet")])
        (other, scope) (Directory.mem_reach.mpr hheld) hne pair hmem)

/-- The record of the project `scratch` carries a user, so the completed
context gives that user, and the acting user is not added. Alice's own
policy is then out of force, as in a context that names another user. -/
example : dir.completedFor alice [("project", "scratch")] =
    ([("project", "scratch"), ("org", "acme"), ("user", "bob")] : Scope) := by decide
example : dir.inForceMessage alice [("project", "scratch")] = [acmeMembers] := by decide +kernel

/-- The message's own ids are still compared with what was sent. The
context names no user, so the user's field must hold alice's id, and not
the id that the record gives. -/
example : sentFor alice [("project", "scratch")] =
    ([("project", "scratch"), ("user", "alice")] : Scope) := by decide
example : dir.AllowsMessageIn kinds forAlice alice [("project", "scratch")]
    (queryOf [("cmd", "report"), ("user_id", "alice")]) facts := by decide +kernel
example : ¬ dir.AllowsMessageIn kinds forAlice alice [("project", "scratch")]
    (queryOf [("cmd", "report"), ("user_id", "bob")]) facts := by decide +kernel

/-- The policies in force still read the records. Alice's own policy lets
her greet. It is in force in the context of the project `website`, whose
record gives no user, and out of force in the context of `scratch`, whose
record gives bob. So the answer shows her that the record of `scratch`
gives another user. -/
example : dir.AllowsMessageIn kinds forAlice alice [("project", "website")] greeting
    facts := by decide +kernel
example : ¬ dir.AllowsMessageIn kinds forAlice alice [("project", "scratch")] greeting
    facts := by decide +kernel

/-- A project of `acme` that is alice's own. -/
def notes : Actor := ⟨"project", "notes"⟩

/-- The records, with the record of that project. -/
def recordsWithNotes (actor : Actor) : Option (List (String × Value)) :=
  if actor = notes then some [("org_id", "acme"), ("user_id", "alice")] else records actor

/-- What those records and the same memberships give. -/
def withNotes : Directory := Directory.ofRecords kinds recordsWithNotes memberships

/-- **The answers show which organisation such a project lies in.** Bob
holds nothing in `acme`, and his own policy lets him greet. With no record
of `notes`, the context that names the project beside `acme` is not
consistent. It is answered with the policies in force of the context that
names its user alone, where bob's own policy is in force, and the greeting
is allowed. With the record, the same context is consistent and is
completed with alice. Bob's own policy is out of force, and the same
greeting is refused. Beside `initech` the context is not consistent, and
the greeting is allowed. -/
example : dir.AllowsMessageIn kinds forBob bob [("org", "acme"), ("project", "notes")]
    greeting facts := by decide +kernel
example : withNotes.completedFor bob [("org", "acme"), ("project", "notes")] =
    ([("org", "acme"), ("project", "notes"), ("user", "alice")] : Scope) := by decide
example : withNotes.inForceMessage bob [("org", "acme"), ("project", "notes")] = [admins] := by
  decide +kernel
example : ¬ withNotes.AllowsMessageIn kinds forBob bob [("org", "acme"), ("project", "notes")]
    greeting facts := by decide +kernel
example : ¬ withNotes.Consistent [("org", "initech"), ("project", "notes")] := by decide
example : withNotes.AllowsMessageIn kinds forBob bob [("org", "initech"), ("project", "notes")]
    greeting facts := by decide +kernel

/-! ## Ownership never grants -/

/-- What is allowed in a context is allowed by the policy that applies. -/
example : (dir.applies forAlice alice).AllowsEntity loading facts websiteIssue :=
  Directory.AllowsEntityIn.applies
    (show dir.AllowsEntityIn kinds forAlice alice [] issue loading facts websiteIssue by
      decide +kernel)

/-- The policy that applies counts every policy that alice holds, wherever
it is held. So it allows the save of an issue of `api`, which no policy in
force for that issue allows. -/
example : (dir.applies forAlice alice).AllowsEntity saving facts apiIssue := by decide +kernel

end SenecaAccess.ContextExamples
