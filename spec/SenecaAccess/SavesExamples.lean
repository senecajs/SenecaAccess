import SenecaAccess.Saves
import SenecaAccess.BoundsExamples

/-!
# Worked examples: saves

The organisations, projects, roles and users of the examples for a request
in a context (`SenecaAccess.ContextExamples`), with the bounds of
`SenecaAccess.BoundsExamples`, and the saves that they make. The build
checks every example, so it fails if any of them is false. An example that
walks the memberships is proved by `decide +kernel`, a few apply a theorem,
and the others are proved by `decide`.
-/

namespace SenecaAccess.SavesExamples

open Patrun ContextExamples BoundsExamples

/-! ## An entity carries every kind of where it lies -/

/-- An issue as a client may send it, with the project alone. -/
def bareIssue := queryOf [("@id", "i5"), ("@project_id", "website")]

/-- **The ownership fields are filled from the records.** The issue names
the project `website`, whose record gives the organisation `acme`. As it is
sent the issue is not complete, and as it is filled it is. -/
example : dir.completion kinds issue bareIssue "@org_id" = some "acme" := by decide
example : dir.completion kinds issue bareIssue "@project_id" = some "website" := by decide
example : ¬ dir.Complete kinds issue bareIssue := by decide
example : dir.Complete kinds issue (dir.completion kinds issue bareIssue) := by decide

/-- A complete entity is filled with nothing. -/
example : dir.Complete kinds issue websiteIssue := by decide
example : dir.completion kinds issue websiteIssue = websiteIssue :=
  Directory.completion_of_complete (by decide)

/-- **The fields disagree with the records.** The issue names the project
`website` and the organisation `initech`, and the record of the project
gives `acme`. The value that was sent is kept, and the issue is not
complete. -/
example : dir.completion kinds issue crossedIssue "@org_id" = some "initech" := by decide
example : ¬ dir.Complete kinds issue (dir.completion kinds issue crossedIssue) := by decide

/-- **An actor that the fields name has no record.** No record is kept for
the project `intranet`. -/
example : ¬ dir.Complete kinds issue initechIssue :=
  Directory.not_complete_of_no_record (owner := ⟨"project", "intranet"⟩) (by decide)
    (by decide)

/-- **The kind of entity has no field for a kind that the records give.**
The record of the project `scratch` names a user, and an issue carries no
user. A note carries the project and not the organisation, and the record
of `website` gives the organisation. -/
example : ¬ dir.Complete kinds issue scratchIssue := by decide
example : ¬ dir.Complete kinds note websiteNote := by decide

/-- A kind of entity that carries the organisation, the project and a
user. -/
def task : EntityKind := { carries := ["org", "project", "user"] }

/-- A task as a client may send it, with the project `scratch` alone. -/
def bareTask := queryOf [("@id", "t1"), ("@project_id", "scratch")]

/-- A task of `scratch` is filled with the organisation and with the user
that the record of the project names, and is then complete. -/
example : dir.completion kinds task bareTask "@org_id" = some "acme" := by decide
example : dir.completion kinds task bareTask "@user_id" = some "bob" := by decide
example : dir.Complete kinds task (dir.completion kinds task bareTask) := by decide

/-! ### The records are read once -/

/-- A user whose record names the project `website`, and not the
organisation of that project. -/
def dave : Actor := ⟨"user", "dave"⟩

/-- The directory with that user. -/
def withDave : Directory :=
  Directory.ofRecords kinds
    (fun actor => if actor = dave then some [("project_id", "website")] else records actor)
    memberships

/-- A task as a client may send it, with the user `dave` alone. -/
def daveTask := queryOf [("@id", "t2"), ("@user_id", "dave")]

/-- **The records are read once.** The record of `dave` gives the project,
and the task is filled with it. The record of the project gives the
organisation, and that record is not read: the task as filled names the
project and no organisation, and is not complete. So such a save is
refused, and is not stored half filled. -/
example : withDave.completion kinds task daveTask "@project_id" = some "website" := by decide
example : withDave.completion kinds task daveTask "@org_id" = none := by decide
example : ¬ withDave.Complete kinds task (withDave.completion kinds task daveTask) := by
  decide

/-! ## The stored policies, and the fields that name one -/

/-- The ownership fields that each stored policy carries. One policy
carries none, one is of the organisation `acme`, one is of the project
`website`, and one is of the organisation `initech`. -/
def policyFields (id : Value) : Option Scope :=
  ([("p-open", []),
    ("p-acme", [("org", "acme")]),
    ("p-website", [("org", "acme"), ("project", "website")]),
    ("p-initech", [("org", "initech")])] : List (Value × Scope)).lookup id

/-! ## A create is filled, and then checked -/

/-- A new issue as a client may send it, with no ownership field. -/
def newIssue := queryOf [("@id", "i6")]

/-- The context of the project `website`. -/
def inWebsite : Scope := [("org", "acme"), ("project", "website")]

/-- **A create is filled from the completed context.** In the context of
the project `website`, a new issue is stored with the organisation and the
project. -/
example : dir.toStore kinds alice inWebsite issue (.create newIssue) "@org_id" = some "acme" := by
  decide
example : dir.toStore kinds alice inWebsite issue (.create newIssue) "@project_id" =
    some "website" := by decide

/-- **The entity as it will be stored is the one checked.** The policy of
the developers of `website` grants a save, and alice is one of them. The
issue as it is sent carries neither the organisation nor the project, so it
is not within the context, and the request is refused. As it is filled it
lies in the project, and the save is allowed. -/
example : ¬ dir.AllowsOperationBounded kinds forAlice noLimits asAlice inWebsite issue saving
    facts (.create newIssue) := by decide +kernel
example : dir.AllowsSave kinds forAlice noLimits policyFields asAlice inWebsite issue saving
    facts (.create newIssue) := by decide +kernel

/-- The project `website` is frozen in the limits of the examples for
bounds, and the bound of a place binds a save as it binds any request. -/
example : ¬ dir.AllowsSave kinds forAlice limits policyFields asAlice inWebsite issue saving
    facts (.create newIssue) := by decide +kernel

/-- A new issue that the client sends with the project `api`. -/
def newApiIssue := queryOf [("@id", "i7"), ("@project_id", "api")]

/-- **A value that the client gives is kept, and must still lie within the
context.** The issue keeps the project `api`, which is not the project of
the context, and the save is refused. -/
example : dir.toStore kinds alice inWebsite issue (.create newApiIssue) "@project_id" =
    some "api" := by decide
example : ¬ dir.AllowsSave kinds forAlice noLimits policyFields asAlice inWebsite issue saving
    facts (.create newApiIssue) :=
  Directory.not_allowsSave_create_of_differs (pair := ("project", "website"))
    (field := "project_id") (id := "api") (by decide) (by decide) (by decide) (by decide)

/-- **With no context nothing is filled.** The new issue carries nothing.
Alice holds no policy everywhere, so her save is refused. Bob is one of the
administrators, a group with no scope whose policy grants everything, and
his save is allowed. -/
example : ¬ dir.AllowsSave kinds forAlice noLimits policyFields asAlice [] issue saving facts
    (.create newIssue) := by decide +kernel
example : dir.AllowsSave kinds administrators noLimits policyFields asBob [] issue saving
    facts (.create newIssue) := by decide +kernel

/-! ### The acting user -/

/-- A kind of entity that a user alone owns, configured to be filled from
the acting user. -/
def ownProfile : EntityKind := { carries := ["user"], fillsUser := true }

/-- A new profile as a client may send it. -/
def newProfile := queryOf [("@id", "pr1")]

/-- **`user_id` is filled from the acting user only where the kind of
entity says so.** With the setting, alice's new profile is stored with her
id, and her own policy allows the save. Without it nothing is filled, the
profile carries no user, and her own policy is not in force for it. -/
example : dir.toStore kinds alice [] ownProfile (.create newProfile) "@user_id" =
    some "alice" := by decide
example : dir.AllowsSave kinds forAlice noLimits policyFields asAlice [] ownProfile saving
    facts (.create newProfile) := by decide +kernel
example : dir.toStore kinds alice [] profile (.create newProfile) "@user_id" = none := by
  decide
example : ¬ dir.AllowsSave kinds forAlice noLimits policyFields asAlice [] profile saving
    facts (.create newProfile) := by decide +kernel

/-! ## A save that is not complete is refused -/

/-- **An entity that is not complete is not saved, whatever the bounds
are.** An issue of the project `scratch` carries no user, though the record
of the project names one. With no bound, the rule with bounds allows bob
its create. As a save it is refused: the issue is not complete. -/
example : dir.AllowsOperationBounded kinds administrators noLimits asBob [] issue saving
    facts (.create scratchIssue) := by decide +kernel
example : ¬ dir.AllowsSave kinds administrators noLimits policyFields asBob [] issue saving
    facts (.create scratchIssue) := by decide +kernel

/-- The same for a note of `website`, which carries no organisation, and
for an issue that names the project `website` and another organisation. -/
example : ¬ dir.AllowsSave kinds administrators noLimits policyFields asBob [] note saving
    facts (.create websiteNote) := by decide +kernel
example : ¬ dir.AllowsSave kinds administrators noLimits policyFields asBob [] issue saving
    facts (.create crossedIssue) := by decide +kernel

/-- **The bound of each place binds a complete entity.** A task of
`scratch` is filled with all that the record of the project gives. Bob
saves it where no bound is laid, and not where the project is shut. -/
example : dir.AllowsSave kinds administrators noLimits policyFields asBob [] task saving facts
    (.create bareTask) := by decide +kernel
example : ¬ dir.AllowsSave kinds administrators scratchShut policyFields asBob [] task saving
    facts (.create bareTask) := by decide +kernel

/-! ## The record of an organisation, a project or a user -/

/-- The record of a project, with the fields that name its policy and its
bound. -/
def namedProject : EntityKind :=
  { carries := ["org"], recordOf := some "project", names := ["policy_id", "bound_id"] }

/-- A policy for the members of `acme` that grants a save. The role is held
in the organisation. -/
def orgWriters (actor : Actor) : Policy :=
  if actor = acmeMembers then .grant [[("cmd", "save")]] else Policy.nothing

/-- A policy for the developers of `website` that grants everything. The
role is held in the project. -/
def projectWriters (actor : Actor) : Policy :=
  if actor = websiteDevelopers then .grant [[]] else Policy.nothing

/-- The context of the organisation `acme`. -/
def inAcme : Scope := [("org", "acme")]

/-- The record of a new project, as a client may send it. -/
def freshProject := queryOf [("@id", "fresh")]

/-- **The record of a project is created from above.** The part on bounds
refused the create of `BoundsExamples.newProject`, since a new project has
no record yet. A create is placed by the record's other ownership fields
alone, and the save is allowed. -/
example : ¬ dir.AllowsOperationBounded kinds administrators noLimits asBob [] projectRecord
    saving facts (.create newProject) := by decide +kernel
example : dir.AllowsSave kinds administrators noLimits policyFields asBob [] projectRecord
    saving facts (.create newProject) := by decide +kernel

/-- A role of the organisation creates the record of a new project of the
organisation. In the context of `acme` the record is filled with the
organisation. -/
example : dir.toStore kinds alice inAcme namedProject (.create freshProject) "@org_id" =
    some "acme" := by decide
example : dir.AllowsSave kinds orgWriters noLimits policyFields asAlice inAcme namedProject
    saving facts (.create freshProject) := by decide +kernel

/-- **No role of a project creates the record of a project.** The policy of
the developers of `website` grants everything, and it is held in a scope
that gives the project. The record of a new project lies in no such scope,
whatever the context. -/
example : ¬ dir.AllowsSave kinds projectWriters noLimits policyFields asAlice inWebsite
    namedProject saving facts (.create freshProject) := by decide +kernel
example : ¬ dir.AllowsSave kinds projectWriters noLimits policyFields asAlice inAcme
    namedProject saving facts (.create freshProject) := by decide +kernel

/-- The record of `website` with a title, with a policy of `acme`, with a
policy of its own project, and with a policy that is not stored. -/
def titledWebsite := queryOf [("@id", "website"), ("@org_id", "acme"), ("@title", "Web")]
def websiteWithAcme :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@policy_id", "p-acme")]
def websiteWithOwn :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@policy_id", "p-website")]
def websiteWithNone :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@policy_id", "p-missing")]

/-- **An update that names no policy is placed as the record itself.** A
developer of `website` changes the title of the project's record. -/
example : ¬ namedProject.Renames websiteRecord titledWebsite := by decide
example : dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update websiteRecord titledWebsite) := by decide +kernel

/-- **No role of a place names the policy of that place.** The same
developer may not give the record a policy: the update changes a field that
names one, so the record is placed from above, where the role is not held.
A role of the organisation may. -/
example : namedProject.Renames websiteRecord websiteWithAcme := by decide
example : ¬ dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update websiteRecord websiteWithAcme) := by decide +kernel
example : dir.AllowsSave kinds orgWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update websiteRecord websiteWithAcme) := by decide +kernel

/-- **A record names only a policy that lies above it.** The record of the
project `website` may name a policy of `acme`, or one that carries no
field. It may not name a policy of its own project, nor one of another
organisation, nor one that is not stored. -/
example : kinds.NamedFromAbove namedProject policyFields websiteWithAcme := by decide
example : kinds.NamedFromAbove namedProject policyFields
    (queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-open")]) := by decide
example : ¬ kinds.NamedFromAbove namedProject policyFields websiteWithOwn := by decide
example : ¬ kinds.NamedFromAbove namedProject policyFields
    (queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-initech")]) := by
  decide
example : ¬ kinds.NamedFromAbove namedProject policyFields websiteWithNone := by decide

/-- So a role of the organisation, which may name the policy of the
project, is refused where it names one of those. -/
example : ¬ dir.AllowsSave kinds orgWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update websiteRecord websiteWithOwn) := by decide +kernel
example : ¬ dir.AllowsSave kinds orgWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update websiteRecord websiteWithNone) := by decide +kernel

/-- The record of an organisation, with the fields that name its policy
and its bound. It has no other ownership field. -/
def namedOrg : EntityKind :=
  { carries := [], recordOf := some "org", names := ["policy_id", "bound_id"] }

/-- **The bound of an organisation carries no field.** The record of
`acme` may name the policy that carries none, and not a policy of `acme`
itself. -/
example : kinds.NamedFromAbove namedOrg policyFields
    (queryOf [("@id", "acme"), ("@bound_id", "p-open")]) := by decide
example : ¬ kinds.NamedFromAbove namedOrg policyFields
    (queryOf [("@id", "acme"), ("@bound_id", "p-acme")]) := by decide

/-- **Only a policy that is held everywhere creates an organisation.** The
record of a new organisation carries nothing but its own `id`. Bob, an
administrator, creates it. Alice's own policy grants everything here, and
it is held in her own scope: she does not. -/
example : dir.AllowsSave kinds administrators noLimits policyFields asBob [] namedOrg saving
    facts (.create (queryOf [("@id", "newco")])) := by decide +kernel
example : ¬ dir.AllowsSave kinds ownEverything noLimits policyFields asAlice [] namedOrg
    saving facts (.create (queryOf [("@id", "newco")])) := by decide +kernel

/-- A policy for the members of `acme` and for the guests of `initech`
that grants a save. Each role is held in its organisation, and neither is
held everywhere. -/
def twoOrgs (actor : Actor) : Policy :=
  if actor = acmeMembers ∨ actor = initechGuests then .grant [[("cmd", "save")]]
  else Policy.nothing

/-- The record of `initech` that names a bound, the same with none, and the
record of `acme`, which names none. -/
def initechBound := queryOf [("@id", "initech"), ("@bound_id", "p-open")]
def initechBare := queryOf [("@id", "initech")]
def acmeBare := queryOf [("@id", "acme")]

/-- **An update is of the stored entity.** Alice holds a role in each
organisation. She may not lift the bound that the record of `initech`
names: that update changes a naming field, so the record is placed from
above. Nor may she store the record of `acme`, which names no bound, under
the `id` of `initech`. That update changes no naming field, and it is
refused because the entity as it will be stored has another `id` than the
stored one. -/
example : ¬ dir.AllowsSave kinds twoOrgs noLimits policyFields asAlice [] namedOrg saving
    facts (.update initechBound initechBare) := by decide +kernel
example : ¬ namedOrg.Renames acmeBare initechBare := by decide
example : ¬ dir.SameEntity kinds alice [] namedOrg (.update acmeBare initechBare) := by decide
example : ¬ dir.AllowsSave kinds twoOrgs noLimits policyFields asAlice [] namedOrg saving
    facts (.update acmeBare initechBare) :=
  Directory.not_allowsSave_update_of_id_differs (id := "initech") (by decide) (by decide)

/-- A policy for the developers of `website` and for the guests of
`initech` that grants everything. Neither role is held above the project. -/
def movers (actor : Actor) : Policy :=
  if actor = websiteDevelopers ∨ actor = initechGuests then .grant [[]] else Policy.nothing

/-- The record of `website`, moved to the organisation `initech`. -/
def movedWebsite := queryOf [("@id", "website"), ("@org_id", "initech")]

/-- **An update that changes an ownership field moves the entity.** The
ownership fields are those of the kinds that entities carry. A title is not
one, and neither is a field that names a policy. -/
example : kinds.ownershipFields = ["org_id", "project_id", "user_id"] := by decide
example : kinds.Moves websiteRecord movedWebsite := by decide
example : ¬ kinds.Moves websiteRecord titledWebsite := by decide
example : ¬ kinds.Moves websiteRecord websiteWithAcme := by decide

/-- **An update that moves a record is placed from above, at both ends.**
It changes an ownership field and no naming field. Alice holds a role of
the project and a role of `initech`. Each has a policy here that grants
everything, and neither is held above the project in `acme`, so the move is
refused. Placed as the record itself, the same update would be allowed. -/
example : ¬ namedProject.Renames websiteRecord movedWebsite := by decide
example : ¬ dir.AllowsSave kinds movers noLimits policyFields asAlice [] namedProject saving
    facts (.update websiteRecord movedWebsite) := by decide +kernel
example : dir.AllowsOperationBounded kinds movers noLimits asAlice [] namedProject saving
    facts (.update websiteRecord movedWebsite) := by decide +kernel

/-- A role of each organisation moves the record: alice then holds a policy
above the project where it lies, and one above it where it will lie. The
record as it will be stored is complete: its other ownership field names
`initech`, which has a record. -/
example : dir.AllowsSave kinds twoOrgs noLimits policyFields asAlice [] namedProject saving
    facts (.update websiteRecord movedWebsite) := by decide +kernel
example : dir.Complete kinds namedProject movedWebsite := by decide

/-- A bound of the organisation `acme` that takes saves and removes away. -/
def acmeFrozen : Limits :=
  { bound := fun actor => if actor = acme then some noWrites else none }

/-- **The bound of a project does not bind the move of its record, and the
bound of its organisation does.** Placed from above, the record names its
organisation, and not its own project. So the freeze of `website` applies
to the record as itself, and not to the record as the move places it. A
freeze of `acme` refuses the move. -/
example : dir.entityBounds kinds frozen asAlice [] namedProject websiteRecord = [noWrites] := by
  decide
example : dir.entityBounds kinds frozen asAlice [] namedProject.above websiteRecord = [] := by
  decide
example : dir.AllowsSave kinds twoOrgs frozen policyFields asAlice [] namedProject saving
    facts (.update websiteRecord movedWebsite) := by decide +kernel
example : ¬ dir.AllowsSave kinds twoOrgs acmeFrozen policyFields asAlice [] namedProject
    saving facts (.update websiteRecord movedWebsite) := by decide +kernel

/-- The record of the project `scratch`, as an entity. The stored record
gives a user, and the kind of record carries none. -/
def scratchRecord := queryOf [("@id", "scratch"), ("@org_id", "acme"), ("@user_id", "bob")]

/-- **A record that is placed as itself is bound by its own place, whether
or not it lies in the scope of that place.** The record of `scratch` is
complete, and names its own project by its `id`. It lies outside the scope
of the project, which gives a user. The bound of the project applies to it
all the same: with no bound the rule with bounds allows bob's load of the
record, and it refuses the load where the project is shut. -/
example : dir.Complete kinds projectRecord scratchRecord := by decide
example : kinds.places projectRecord scratchRecord = [acme, scratch] := by decide
example : dir.scope scratch =
    some ([("org", "acme"), ("project", "scratch"), ("user", "bob")] : Scope) := by decide
example : ¬ kinds.LiesIn (dir.completed []) projectRecord scratchRecord
    ([("org", "acme"), ("project", "scratch"), ("user", "bob")] : Scope) := by decide
example : dir.AllowsOperationBounded kinds administrators noLimits asBob [] projectRecord
    loading facts (.load scratchRecord) := by decide +kernel
example : ¬ dir.AllowsOperationBounded kinds administrators scratchShut asBob []
    projectRecord loading facts (.load scratchRecord) := by decide +kernel

/-- A kind of record of a project that carries no organisation. -/
def bareProject : EntityKind := { recordOf := some "project" }

/-- **A complete record that is placed as itself can be bound by a place
which it does not name.** As a record of this kind, the record of `website`
names its own project alone. The stored record gives the organisation
`acme`, so the bound of `acme` applies: the rule with bounds refuses bob's
load of the record where the organisation is shut. -/
example : dir.Complete kinds bareProject websiteRecord := by decide
example : kinds.places bareProject websiteRecord = [website] := by decide
example : dir.entityPlaces kinds bareProject websiteRecord = [website, acme] := by decide
example : dir.AllowsOperationBounded kinds administrators noLimits asBob [] bareProject
    loading facts (.load websiteRecord) := by decide +kernel
example : ¬ dir.AllowsOperationBounded kinds administrators acmeShut asBob [] bareProject
    loading facts (.load websiteRecord) := by decide +kernel

/-- The record of `website` with a user. -/
def websiteOfAlice :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@user_id", "alice")]

/-- **A field that the directory reads is an ownership field of a record,
whether or not the kind of entity carries its kind.** The record of a
project carries the organisation alone here. The directory still reads a
`user_id` from it, and gives the project a scope with that user. So an
update that gives the record a `user_id` is a move, and the developer of
`website` may not make it. -/
example : kinds.scope website [("org_id", "acme"), ("user_id", "alice")] =
    some ([("org", "acme"), ("project", "website"), ("user", "alice")] : Scope) := by decide
example : kinds.Moves websiteRecord websiteOfAlice := by decide
example : ¬ dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update websiteRecord websiteOfAlice) := by decide +kernel

/-- A policy for the members of `acme` that grants a remove. The role is
held in the organisation. -/
def orgRemovers (actor : Actor) : Policy :=
  if actor = acmeMembers then .grant [[("cmd", "remove")]] else Policy.nothing

/-- **The record of a project is removed from above.** The policy of the
developers of `website` grants everything in the project, and does not
remove the record of the project. A role of the organisation that may
remove does. The developer still loads the record. -/
example : ¬ dir.AllowsOperationPlaced kinds projectWriters noLimits asAlice [] namedProject
    removing facts (.remove websiteRecord) := by decide +kernel
example : dir.AllowsOperationPlaced kinds orgRemovers noLimits asAlice [] namedProject
    removing facts (.remove websiteRecord) := by decide +kernel
example : dir.AllowsOperationPlaced kinds projectWriters noLimits asAlice [] namedProject
    loading facts (.load websiteRecord) := by decide +kernel

/-- The record of a user, with the field that names the user's policy. -/
def namedUser : EntityKind := { carries := [], recordOf := some "user", names := ["policy_id"] }

/-- Alice's record, the same with a title, and the same with a policy. -/
def aliceRecord := queryOf [("@id", "alice")]
def titledAlice := queryOf [("@id", "alice"), ("@title", "Dr")]
def aliceWithPolicy := queryOf [("@id", "alice"), ("@policy_id", "p-open")]

/-- **No user's own policy lets the user choose it.** Alice's own policy
grants a save, and it is in force for her own record. So she changes the
title. An update that names her policy places the record from above, where
it carries nothing: her own policy is not in force, and the save is
refused. An administrator, held everywhere, names it. -/
example : dir.AllowsSave kinds forAlice noLimits policyFields asAlice [] namedUser saving
    facts (.update aliceRecord titledAlice) := by decide +kernel
example : ¬ dir.AllowsSave kinds forAlice noLimits policyFields asAlice [] namedUser saving
    facts (.update aliceRecord aliceWithPolicy) := by decide +kernel
example : dir.AllowsSave kinds administrators noLimits policyFields asBob [] namedUser saving
    facts (.update aliceRecord aliceWithPolicy) := by decide +kernel

/-- Alice's record with an organisation. -/
def aliceInAcme := queryOf [("@id", "alice"), ("@org_id", "acme")]

/-- **No user's own policy moves the user's record, or removes it.** The
record of a user carries nothing but its own `id`. An update that gives it
an `org_id` is a move, and a remove is placed from above as well. Alice's
own policy is not in force there. An administrator, held everywhere, may do
both. -/
example : ¬ dir.AllowsSave kinds forAlice noLimits policyFields asAlice [] namedUser saving
    facts (.update aliceRecord aliceInAcme) := by decide +kernel
example : dir.AllowsSave kinds administrators noLimits policyFields asBob [] namedUser saving
    facts (.update aliceRecord aliceInAcme) := by decide +kernel
example : ¬ dir.AllowsOperationPlaced kinds ownEverything noLimits asAlice [] namedUser
    removing facts (.remove aliceRecord) := by decide +kernel
example : dir.AllowsOperationPlaced kinds administrators noLimits asBob [] namedUser removing
    facts (.remove aliceRecord) := by decide +kernel

/-! ### A record that carries a user beside its organisation -/

/-- The record of a project that carries a user as well as its
organisation. -/
def ownedProject : EntityKind :=
  { carries := ["org", "user"], recordOf := some "project", names := ["policy_id", "bound_id"] }

/-- Bob's own policy grants everything, and no other actor's policy grants
anything. He holds it in his own scope. -/
def bobsOwn (actor : Actor) : Policy := if actor = bob then .grant [[]] else Policy.nothing

/-- A new project of `acme` with bob's id, and the record of `scratch`
moved to `initech`. -/
def bobsProject := queryOf [("@id", "bobs"), ("@org_id", "acme"), ("@user_id", "bob")]
def scratchInInitech :=
  queryOf [("@id", "scratch"), ("@org_id", "initech"), ("@user_id", "bob")]

/-- **A scope that does not give the record's own kind need not be a scope
of the organisation.** Bob's reach holds no actor of `acme`: he is a guest
of `initech` and one of the administrators, and here only his own policy
grants anything. His own scope gives no project, so his own policy is held
above a project record that carries his id: it creates one in `acme`, moves
`scratch` to `initech`, and removes it. Where the record of a project
carries the organisation alone, the same policy creates nothing in `acme`.
-/
example : dir.reach bob = ([(bob, [("user", "bob")]), (initechGuests, [("org", "initech")]),
    (admins, [])] : List (Actor × Scope)) := by decide +kernel
example : dir.AllowsSave kinds bobsOwn noLimits policyFields asBob [] ownedProject saving
    facts (.create bobsProject) := by decide +kernel
example : dir.AllowsSave kinds bobsOwn noLimits policyFields asBob [] ownedProject saving
    facts (.update scratchRecord scratchInInitech) := by decide +kernel
example : dir.AllowsOperationPlaced kinds bobsOwn noLimits asBob [] ownedProject removing
    facts (.remove scratchRecord) := by decide +kernel
example : ¬ dir.AllowsSave kinds bobsOwn noLimits policyFields asBob [] namedProject saving
    facts (.create (queryOf [("@id", "bobs"), ("@org_id", "acme")])) := by decide +kernel

/-! ### With a chosen kind -/

/-- The configuration with a chosen kind `region`. The region `eu` has a
record that gives no ownership field, and alice is a member of it. Its
policy grants everything, and no other actor's policy grants anything. -/
def withRegion : Kinds := kinds ++ [{ name := "region", sort := .chosen }]
def eu : Actor := ⟨"region", "eu"⟩
def regionRecords (actor : Actor) : Option (List (String × Value)) :=
  if actor = eu then some [] else records actor
def inRegions : Directory :=
  Directory.ofRecords withRegion regionRecords ((alice, eu) :: memberships)
def ofEu (actor : Actor) : Policy := if actor = eu then .grant [[]] else Policy.nothing

/-- **With a chosen kind, a policy that is held in a scope of that kind
alone removes the record of an organisation, and creates one.** Placed from
above, the record of an organisation carries nothing, and a scope of chosen
kinds that the context gives holds it. So "only a policy that is held
everywhere" is of a configuration with no chosen kind. -/
example : inRegions.scope eu = some ([("region", "eu")] : Scope) := by decide
example : inRegions.AllowsOperationPlaced withRegion ofEu noLimits asAlice [("region", "eu")]
    namedOrg removing facts (.remove acmeBare) := by decide +kernel
example : inRegions.AllowsSave withRegion ofEu noLimits policyFields asAlice [("region", "eu")]
    namedOrg saving facts (.create (queryOf [("@id", "newco")])) := by decide +kernel

/-- **The same policy removes the record of a project, and moves it.** The
record of `website` carries the organisation alone. The policy of the
region is held in no organisation, and the context gives its scope. -/
example : inRegions.AllowsOperationPlaced withRegion ofEu noLimits asAlice [("region", "eu")]
    namedProject removing facts (.remove websiteRecord) := by decide +kernel
example : inRegions.AllowsSave withRegion ofEu noLimits policyFields asAlice [("region", "eu")]
    namedProject saving facts (.update websiteRecord movedWebsite) := by decide +kernel

/-! ## Memberships -/

/-- A membership: an entity with the ownership fields of the actor that
gains the member. -/
def membership : EntityKind := { carries := ["org", "project"] }

/-- A membership of the developers of `website`, one of the members of
`acme`, and one of the administrators. -/
def joinsDevelopers :=
  queryOf [("@id", "m1"), ("@org_id", "acme"), ("@project_id", "website")]
def joinsMembers := queryOf [("@id", "m2"), ("@org_id", "acme")]
def joinsAdmins := queryOf [("@id", "m3")]

/-- **A membership carries the ownership fields of the actor that gains
the member**, and no other. The administrators have no scope, so a
membership of theirs carries nothing. The duty `acme-on-call` is of a
chosen kind, which no entity carries, so a membership of the duty carries
the organisation alone. -/
example : dir.CarriesScopeOf kinds membership joinsDevelopers websiteDevelopers := by decide
example : dir.CarriesScopeOf kinds membership joinsMembers acmeMembers := by decide
example : dir.CarriesScopeOf kinds membership joinsAdmins admins := by decide
example : dir.CarriesScopeOf kinds membership joinsMembers acmeOnCall := by decide
example : ¬ dir.CarriesScopeOf kinds membership joinsDevelopers acmeMembers := by decide
example : ¬ dir.CarriesScopeOf kinds membership joinsMembers admins := by decide
example : ¬ dir.CarriesScopeOf kinds membership joinsMembers websiteDevelopers := by decide

/-- **The membership of an organisation or a project carries that actor's
own kind too.** The scope of `acme` gives the organisation by the record's
own `id`, and the record has no other ownership field. A membership of
`acme` carries the organisation, and one that carries nothing is not a
membership of `acme`. A membership of the project `website` carries the
organisation and the project. -/
example : records acme = some [] := by decide
example : dir.CarriesScopeOf kinds membership joinsMembers acme := by decide
example : ¬ dir.CarriesScopeOf kinds membership joinsAdmins acme := by decide
example : dir.CarriesScopeOf kinds membership joinsDevelopers website := by decide
example : ¬ dir.CarriesScopeOf kinds membership joinsMembers website := by decide

/-- A new membership, as a client may send it. -/
def newMembership := queryOf [("@id", "m4")]

/-- **The write of a membership is checked where the joined actor lies.**
In the context of `website`, a developer of the project adds a member to
the developers: the membership is filled with the organisation and the
project, and the policy of the role is in force there. -/
example : dir.AllowsMembershipSave kinds forAlice noLimits policyFields asAlice inWebsite
    membership saving facts (.create newMembership) websiteDevelopers := by decide +kernel

/-- **No role of a project adds to a role of the organisation.** In the
context of the project, the membership is filled with the project. As the
save of an entity it is allowed, and as the membership of the members of
`acme` it is refused: that role does not carry the project. In the context
of the organisation the membership carries the organisation alone, and the
policy of the developers is not in force there. A role of the organisation
that grants the save adds the member. -/
example : dir.AllowsSave kinds projectWriters noLimits policyFields asAlice inWebsite
    membership saving facts (.create newMembership) := by decide +kernel
example : ¬ dir.AllowsMembershipSave kinds projectWriters noLimits policyFields asAlice
    inWebsite membership saving facts (.create newMembership) acmeMembers := by
  decide +kernel
example : ¬ dir.AllowsMembershipSave kinds projectWriters noLimits policyFields asAlice inAcme
    membership saving facts (.create newMembership) acmeMembers := by decide +kernel
example : dir.AllowsMembershipSave kinds orgWriters noLimits policyFields asAlice inAcme
    membership saving facts (.create newMembership) acmeMembers := by decide +kernel

/-- So a role of an organisation that grants the save adds a member to the
organisation itself, and a role of a project to the project. -/
example : dir.AllowsMembershipSave kinds orgWriters noLimits policyFields asAlice inAcme
    membership saving facts (.create newMembership) acme := by decide +kernel
example : dir.AllowsMembershipSave kinds projectWriters noLimits policyFields asAlice inWebsite
    membership saving facts (.create newMembership) website := by decide +kernel

/-- **A group with no scope carries nothing, so only a policy that is held
everywhere adds to it.** Bob is one of the administrators, and adds a
member to them. Alice's own policy grants everything here, and it is held
in her own scope: it does not add a member to the administrators. -/
example : dir.AllowsMembershipSave kinds administrators noLimits policyFields asBob []
    membership saving facts (.create newMembership) admins := by decide +kernel
example : ¬ dir.AllowsMembershipSave kinds ownEverything noLimits policyFields asAlice []
    membership saving facts (.create newMembership) admins := by decide +kernel

/-! ## A bounded credential -/

/-- **No request made with a bounded credential saves a kind of entity on
the configuration's list.** The credential's bound grants everything, and
so does alice's own policy. -/
example : ¬ dir.AllowsSave kinds ownEverything noLimits policyFields wide [] apiToken saving
    facts (.create newToken) :=
  Directory.not_allowsSave_of_barred (by decide)

/-! ## The record of no actor -/

/-- **No record is saved with the text `*` as its `id`** (statement 56 of
`sketch/access-resolution/plan.md`, section 1). Bob, an administrator,
creates the record of an organisation with another id, and not the record
of one with that id. Nothing else refuses that save: the record is
complete, it names no policy, and the operation is allowed. -/
def starOrg := queryOf [("@id", "*")]
example : kinds.StarRecord namedOrg starOrg := by decide
example : ¬ kinds.StarRecord namedOrg (queryOf [("@id", "newco")]) := by decide
example : ¬ dir.AllowsSave kinds administrators noLimits policyFields asBob [] namedOrg saving
    facts (.create starOrg) :=
  Directory.not_allowsSave_of_id_star (by decide) (by decide)
example : dir.Complete kinds namedOrg (dir.toStore kinds bob [] namedOrg (.create starOrg)) ∧
    kinds.NamedFromAbove namedOrg policyFields
      (dir.toStore kinds bob [] namedOrg (.create starOrg)) ∧
    dir.AllowsOperationPlaced kinds administrators noLimits asBob [] namedOrg saving facts
      (dir.operation kinds bob [] namedOrg (.create starOrg)) := by decide +kernel

/-- An update that would store a record under that id is refused as
well. -/
example : ¬ dir.AllowsSave kinds administrators noLimits policyFields asBob [] namedOrg saving
    facts (.update starOrg (queryOf [("@id", "*"), ("@title", "Any")])) :=
  Directory.not_allowsSave_of_id_star (by decide) (by decide)

/-- **Nor is a record that gives a kind that text as its id.** The record
of a project whose `org_id` is the text names an organisation that is no
actor, so the record is not complete either. -/
def starProject := queryOf [("@id", "fresh"), ("@org_id", "*")]
example : kinds.StarRecord namedProject starProject := by decide
example : ¬ dir.AllowsSave kinds administrators noLimits policyFields asBob [] namedProject
    saving facts (.create starProject) :=
  Directory.not_allowsSave_of_field_star (name := "project") (field := "org_id") rfl
    (by decide) (by decide)
example : ¬ dir.Complete kinds namedProject starProject :=
  Directory.starFree_ofRecords.not_complete_of_owner_star (owner := ⟨"org", "*"⟩) (by decide)
    rfl

/-- **Every ownership field of a record counts**, as it does where a
directory reads the record. The record of an organisation carries no
project. One that holds the text as its `project_id` is refused, and a
directory that is read from the records would give its organisation no
scope. -/
def strayOrg := queryOf [("@id", "newco"), ("@project_id", "*")]
example : kinds.StarRecord namedOrg strayOrg := by decide
example : ¬ dir.AllowsSave kinds administrators noLimits policyFields asBob [] namedOrg saving
    facts (.create strayOrg) :=
  Directory.not_allowsSave_of_field_star (name := "org") (field := "project_id") rfl
    (by decide) (by decide)
example : kinds.scope ⟨"org", "newco"⟩ [("project_id", "*")] = none := by decide

/-- **The field of the record's own kind is not read.** The kind `org` is
given the organisation's own `id`, so the record of an organisation that
holds the text as its `org_id` is the record of an actor, and its save is
allowed. -/
def ownFieldOrg := queryOf [("@id", "newco"), ("@org_id", "*")]
example : ¬ kinds.StarRecord namedOrg ownFieldOrg := by decide
example : kinds.scope ⟨"org", "newco"⟩ [("org_id", "*")] =
    some ([("org", "newco")] : Scope) := by decide
example : dir.AllowsSave kinds administrators noLimits policyFields asBob [] namedOrg saving
    facts (.create ownFieldOrg) := by decide +kernel

/-- **An entity that is not the record of an actor** is never the record
of no actor. An issue may have the text as its `id`. An issue that names a
project of that id is not complete, since no such project has a record. -/
example : ¬ kinds.StarRecord issue (queryOf [("@id", "*"), ("@project_id", "website")]) := by
  decide
example : ¬ dir.Complete kinds issue (queryOf [("@id", "i9"), ("@project_id", "*")]) :=
  Directory.starFree_ofRecords.not_complete_of_owner_star (owner := ⟨"project", "*"⟩)
    (by decide) rfl

/-- **A user whose id is that text saves nothing**, whatever the policy of
each actor grants. -/
example : ¬ dir.AllowsSave kinds grantsAll noLimits policyFields asStar [] issue saving facts
    (.create websiteIssue) :=
  Directory.starFree_ofRecords.not_allowsSave_of_user_star rfl

/-- **No membership is saved in an actor of that id.** -/
example : ¬ dir.AllowsMembershipSave kinds administrators noLimits policyFields asBob []
    membership saving facts (.create newMembership) ⟨"group", "*"⟩ :=
  Directory.starFree_ofRecords.not_allowsMembershipSave_of_joined_star rfl

/-! ## The policy that a record names, at a read -/

/-- A stored policy that grants a save. -/
def grantsSave : StoredPolicy := [([[("cmd", "save")]], [])]

/-- The store of policies. Each stored policy carries the fields of
`policyFields`, and grants a save. -/
def policyStore (id : Value) : Option (Scope × StoredPolicy) :=
  (policyFields id).map fun pairs => (pairs, grantsSave)

/-- The pairs that the store gives each stored policy are those of
`policyFields`. -/
example (id : Value) : Kinds.carriedIn policyStore id = policyFields id := by
  unfold Kinds.carriedIn policyStore
  cases policyFields id <;> rfl

/-- The record of a role. It carries the organisation and the project in
which the role is held, and names the role's policy. -/
def roleRecord : EntityKind :=
  { carries := ["org", "project"], recordOf := some "role", names := ["policy_id"] }

/-- The record of the developers of `website`, with a policy of the
project, and with a policy of another organisation. -/
def developersRecord :=
  queryOf [("@id", "website-developers"), ("@org_id", "acme"), ("@project_id", "website"),
    ("@policy_id", "p-website")]
def developersAstray :=
  queryOf [("@id", "website-developers"), ("@org_id", "acme"), ("@project_id", "website"),
    ("@policy_id", "p-initech")]

/-- **A record holds the policy that it names, where that policy lies above
it.** The role is held in the project `website` of `acme`, so its record
holds a policy of the project. It holds none by a field that names a policy
of `initech`. The record of the project holds a policy of `acme`. It holds
none by a field that names a policy of the project itself, or one that is
not stored. -/
example : kinds.namedPolicy roleRecord policyStore developersRecord "policy_id" =
    some grantsSave := rfl
example : kinds.namedPolicy roleRecord policyStore developersAstray "policy_id" = none := by
  decide
example : kinds.namedPolicy namedProject policyStore websiteWithAcme "policy_id" =
    some grantsSave := rfl
example : kinds.namedPolicy namedProject policyStore websiteWithOwn "policy_id" = none := by
  decide
example : kinds.namedPolicy namedProject policyStore websiteWithNone "policy_id" = none := by
  decide

/-- The record of `website` in the organisation `initech`, with a policy of
`acme`. -/
def websiteAway :=
  queryOf [("@id", "website"), ("@org_id", "initech"), ("@policy_id", "p-acme")]

/-- **The test is of the record as it is read.** The test of a save
refuses this name. A record that is in the store with it all the same
holds no policy by the field. -/
example : ¬ kinds.NamedFromAbove namedProject policyFields websiteAway := by decide
example : kinds.namedPolicy namedProject policyStore websiteAway "policy_id" = none := by
  decide

/-- The records of the roles as they are read: the record of the developers
of `website` with a policy of the project, and with a policy of another
organisation. -/
def rolesRead (actor : Actor) : Option (EntityKind × Query) :=
  if actor = websiteDevelopers then some (roleRecord, developersRecord) else none
def rolesAstray (actor : Actor) : Option (EntityKind × Query) :=
  if actor = websiteDevelopers then some (roleRecord, developersAstray) else none

/-- The policy that each actor owns, as it is built for alice from the
records as they are read. -/
def readOwned : Actor → Policy :=
  Policy.ownedByIn kinds (kinds.storedBy policyStore rolesRead "policy_id") alice.id
def astrayOwned : Actor → Policy :=
  Policy.ownedByIn kinds (kinds.storedBy policyStore rolesAstray "policy_id") alice.id

/-- **A record that names a policy which its fields from above do not give
holds no policy** (statement 65). Alice is a developer of `website`. Where
the record of that role names a policy of the project, the rule allows her
save of an issue of the project. Where it names a policy of `initech`, the
role owns the policy that grants nothing, and the rule refuses the save. -/
example : dir.AllowsEntityIn kinds readOwned alice [] issue saving facts websiteIssue := by
  decide +kernel
example : astrayOwned websiteDevelopers = Policy.nothing := by decide
example : ¬ dir.AllowsEntityIn kinds astrayOwned alice [] issue saving facts websiteIssue := by
  decide +kernel

/-- The record of `website` with a bound of `acme`, with a bound of another
organisation, and with a bound that is not stored. -/
def boundedWebsite :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-acme")]
def astrayWebsite :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-initech")]
def unstoredWebsite :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-missing")]

/-- The records of the places as they are read, with each of the three. No
other actor has a record here. -/
def placesRead (actor : Actor) : Option (EntityKind × Query) :=
  if actor = website then some (namedProject, boundedWebsite) else none
def placesAstray (actor : Actor) : Option (EntityKind × Query) :=
  if actor = website then some (namedProject, astrayWebsite) else none
def placesUnstored (actor : Actor) : Option (EntityKind × Query) :=
  if actor = website then some (namedProject, unstoredWebsite) else none

/-- The bounds that the records name, as they are read for bob, with each
of the three. -/
def readLimits : Limits := { bound := kinds.boundBy policyStore placesRead "bound_id" bob.id }
def astrayLimits : Limits :=
  { bound := kinds.boundBy policyStore placesAstray "bound_id" bob.id }
def unstoredLimits : Limits :=
  { bound := kinds.boundBy policyStore placesUnstored "bound_id" bob.id }

/-- **A bound so named refuses** (statement 65). Bob is an administrator.
Where the record of `website` names a bound of `acme`, the bound is the
stored policy as it is built. It grants a save and nothing else, so the
rule with bounds allows bob's create of an issue of the project, and
refuses his load. Where the record names a bound of `initech`, the bound is
the policy that grants nothing, and the rule with bounds refuses the
create. -/
example : dir.AllowsOperationBounded kinds administrators readLimits asBob [] issue saving
    facts (.create websiteIssue) := by decide +kernel
example : ¬ dir.AllowsOperationBounded kinds administrators readLimits asBob [] issue loading
    facts (.load websiteIssue) := by decide +kernel
example : astrayLimits.bound website = some Policy.nothing := by decide
example : ¬ dir.AllowsOperationBounded kinds administrators astrayLimits asBob [] issue saving
    facts (.create websiteIssue) := by decide +kernel

/-- A bound that is named, and under which nothing is stored, is the policy
that grants nothing as well, and the rule with bounds refuses the create.
An actor with no record has no bound. -/
example : unstoredLimits.bound website = some Policy.nothing := by decide
example : ¬ dir.AllowsOperationBounded kinds administrators unstoredLimits asBob [] issue
    saving facts (.create websiteIssue) := by decide +kernel
example : kinds.boundBy policyStore placesRead "bound_id" bob.id acme = none := by decide

/-- **A record as an allowed save stores it holds the policy that it
names.** Alice saves the record of the project `website` with a policy of
`acme`, by a role of the organisation that grants a save. The record as it
will be stored holds that policy. -/
example : dir.AllowsSave kinds orgWriters noLimits (Kinds.carriedIn policyStore) asAlice []
    namedProject saving facts (.update websiteRecord websiteWithAcme) := by decide +kernel
example : kinds.namedPolicy namedProject policyStore
    (dir.toStore kinds alice [] namedProject (.update websiteRecord websiteWithAcme))
    "policy_id" = some grantsSave := rfl

/-! ## The system's own save -/

/-- The limits of the examples for bounds, with a policy for the system
that grants a save. The project `website` is frozen there. -/
def systemSaves : Limits := { bound := bound, system := .grant [[("cmd", "save")]] }

/-- No bound, and a policy for the system that grants everything. -/
def systemAll : Limits := { system := .grant [[]] }

/-- **The system's own save is filled** (statement 66). In the context of
the project `website`, a new issue is stored with the organisation and the
project. The policy of the system grants a save, and the save is allowed.
The project is frozen, so alice's create is refused there: no bound is
asked for the system. -/
example : dir.systemToStore kinds inWebsite issue (.create newIssue) "@org_id" = some "acme" := by
  decide
example : dir.systemToStore kinds inWebsite issue (.create newIssue) "@project_id" =
    some "website" := by decide
example : dir.AllowsSystemSave kinds systemSaves policyFields inWebsite issue saving facts
    (.create newIssue) := by decide
example : ¬ dir.AllowsSave kinds forAlice systemSaves policyFields asAlice inWebsite issue saving
    facts (.create newIssue) := by decide +kernel

/-- **With no context, the save is filled from the records.** An issue that
names the project `website` alone is stored with the organisation `acme`,
which the record of the project gives, and the save is allowed. An issue
that names no actor is stored with no organisation and no project. No
record is asked of it, so it is complete, and the save is allowed. -/
example : dir.systemToStore kinds [] issue (.create bareIssue) "@org_id" = some "acme" := by
  decide
example : dir.AllowsSystemSave kinds systemSaves policyFields [] issue saving facts
    (.create bareIssue) := by decide
example : kinds.owners issue newIssue = [] := by decide
example : dir.systemToStore kinds [] issue (.create newIssue) "@org_id" = none := by decide
example : dir.systemToStore kinds [] issue (.create newIssue) "@project_id" = none := by decide
example : dir.AllowsSystemSave kinds systemSaves policyFields [] issue saving facts
    (.create newIssue) := by decide

/-- A profile that names a user with no record. -/
def ghostProfile := queryOf [("@id", "pr2"), ("@user_id", "ghost")]

/-- **An entity that names no place may still name an actor.** The profile
names no place, and it names the user `ghost`, who has no record. So it is
not complete, and the system's create of it is refused under a policy of
the system that grants everything. -/
example : kinds.places ownProfile ghostProfile = [] := by decide
example : kinds.owners ownProfile ghostProfile = [⟨"user", "ghost"⟩] := by decide
example : ¬ dir.Complete kinds ownProfile (dir.systemToStore kinds [] ownProfile
    (.create ghostProfile)) := by decide
example : ¬ dir.AllowsSystemSave kinds systemAll policyFields [] ownProfile saving facts
    (.create ghostProfile) := by decide

/-- **It is refused where what would be stored is not complete.** The
policy of the system grants everything here. The first issue names the
project `website` and the organisation `initech`. The second names a
project with no record. The note is of a kind with no field for the
organisation that the record of its project gives. -/
example : ¬ dir.AllowsSystemSave kinds systemAll policyFields [] issue saving facts
    (.create crossedIssue) := by decide
example : ¬ dir.AllowsSystemSave kinds systemAll policyFields [] issue saving facts
    (.create initechIssue) := by decide
example : ¬ dir.AllowsSystemSave kinds systemAll policyFields [] note saving facts
    (.create websiteNote) := by decide

/-- **The system policy alone decides.** The limits of the examples for
bounds give the system a policy that grants a load alone, and the save is
refused. Nothing asks that a value which the system gives lies within the
context: in the context of `website`, the system creates an issue of the
project `api`. The same create by alice is refused, above. -/
example : ¬ dir.AllowsSystemSave kinds limits policyFields inWebsite issue saving facts
    (.create newIssue) := by decide
example : dir.AllowsSystemSave kinds systemSaves policyFields inWebsite issue saving facts
    (.create newApiIssue) := by decide

/-- **A context that is not consistent fills nothing here.** The project
`website` is not of the organisation `initech`, so the context that names
both is not consistent, and it names no user. A new issue is stored with
neither, and the save is allowed. -/
example : ¬ dir.Consistent [("org", "initech"), ("project", "website")] := by decide
example : dir.systemToStore kinds [("org", "initech"), ("project", "website")] issue
    (.create newIssue) "@org_id" = none := by decide
example : dir.systemToStore kinds [("org", "initech"), ("project", "website")] issue
    (.create newIssue) "@project_id" = none := by decide
example : dir.AllowsSystemSave kinds systemSaves policyFields
    [("org", "initech"), ("project", "website")] issue saving facts (.create newIssue) := by
  decide

/-- **What may be stored is the same for the system.** The system creates
the record of a project in the organisation `acme`, and names a policy of
`acme` for the project `website`: no policy that is held above is asked.
Under a policy of the system that grants everything, it is refused a name
that does not lie above the record, a name under which nothing is stored,
the record of no actor, and an update that would store an entity under the
`id` of another. -/
example : dir.AllowsSystemSave kinds systemSaves policyFields inAcme namedProject saving facts
    (.create freshProject) := by decide
example : dir.AllowsSystemSave kinds systemSaves policyFields [] namedProject saving facts
    (.update websiteRecord websiteWithAcme) := by decide
example : ¬ dir.AllowsSystemSave kinds systemAll policyFields [] namedProject saving facts
    (.update websiteRecord websiteWithOwn) := by decide
example : ¬ dir.AllowsSystemSave kinds systemAll policyFields [] namedProject saving facts
    (.update websiteRecord websiteWithNone) := by decide
example : ¬ dir.AllowsSystemSave kinds systemAll policyFields [] namedOrg saving facts
    (.create starOrg) := by decide
example : ¬ dir.AllowsSystemSave kinds systemAll policyFields [] issue saving facts
    (.update websiteIssue secondIssue) := by decide

/-- **No acting user is filled.** A profile is filled with the acting user
where a user creates it. The system's own request carries no user, and
with no context the profile is stored with none. -/
example : dir.toStore kinds alice [] ownProfile (.create newProfile) "@user_id" =
    some "alice" := by decide
example : dir.systemToStore kinds [] ownProfile (.create newProfile) "@user_id" = none := by
  decide

/-- **A save, from wherever it comes.** The system's own is filled and
checked against the policy of the system, here under the limits in which
the project is frozen. One that carries an identification is checked by the
rule: alice's create is allowed here with no limits, and is refused above
where the project is frozen. One that arrived from outside with no
identification is refused. -/
example : dir.AllowsSaveFrom kinds forAlice systemSaves policyFields inWebsite issue saving
    facts (.create newIssue) .system := by decide
example : dir.AllowsSaveFrom kinds forAlice noLimits policyFields inWebsite issue saving
    facts (.create newIssue) (.identified asAlice) := by decide +kernel
example : ¬ dir.AllowsSaveFrom kinds forAlice systemSaves policyFields inWebsite issue saving
    facts (.create newIssue) .outside := by decide

/-- **The system's own save of a membership.** A membership of the
developers of `website` carries the organisation and the project, and the
system saves it. It does not save, for that role, a membership that
carries the organisation alone. -/
example : dir.AllowsSystemMembershipSave kinds systemSaves policyFields [] membership saving
    facts (.create joinsDevelopers) websiteDevelopers := by decide
example : ¬ dir.AllowsSystemMembershipSave kinds systemAll policyFields [] membership saving
    facts (.create joinsMembers) websiteDevelopers := by decide

end SenecaAccess.SavesExamples
