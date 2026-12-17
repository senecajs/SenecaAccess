import SenecaAccess.Saves
import SenecaAccess.BoundsExamples

/-!
# Worked examples: saves

Uses the configuration of `ContextExamples` and `BoundsExamples` to check save
completion, placement from above, naming policies/bounds, memberships, `*`-id
rejection, policy reading, and system saves.
-/

namespace SenecaAccess.SavesExamples

open Patrun ContextExamples BoundsExamples

/-! ## An entity carries every kind of where it lies -/

/-- An issue as a client may send it, with the project alone. -/
def bareIssue := queryOf [("@id", "i5"), ("@project_id", "website")]

/-- A kind of entity that carries the organisation, the project and a user. -/
def task : EntityKind := { carries := ["org", "project", "user"] }

/-- A task sent with the project `scratch` alone. -/
def bareTask := queryOf [("@id", "t1"), ("@project_id", "scratch")]

/-- A user whose record names the project `website` without its organisation. -/
def dave : Actor := ⟨"user", "dave"⟩

/-- The directory with `dave`. -/
def withDave : Directory :=
  Directory.ofRecords kinds
    (fun actor => if actor = dave then some [("project_id", "website")] else records actor)
    memberships

/-- A task sent with the user `dave` alone. -/
def daveTask := queryOf [("@id", "t2"), ("@user_id", "dave")]

-- Ownership fields are filled from records (once), kept when client disagrees, and incomplete when
-- an entity kind lacks a field or records require a second hop.
example :
    dir.completion kinds issue bareIssue "@org_id" = some "acme" ∧
    dir.completion kinds issue bareIssue "@project_id" = some "website" ∧
    ¬ dir.Complete kinds issue bareIssue ∧
    dir.Complete kinds issue (dir.completion kinds issue bareIssue) ∧
    dir.Complete kinds issue websiteIssue ∧
    dir.completion kinds issue crossedIssue "@org_id" = some "initech" ∧
    ¬ dir.Complete kinds issue (dir.completion kinds issue crossedIssue) ∧
    ¬ dir.Complete kinds issue scratchIssue ∧
    ¬ dir.Complete kinds note websiteNote ∧
    dir.completion kinds task bareTask "@org_id" = some "acme" ∧
    dir.completion kinds task bareTask "@user_id" = some "bob" ∧
    dir.Complete kinds task (dir.completion kinds task bareTask) ∧
    withDave.completion kinds task daveTask "@project_id" = some "website" ∧
    withDave.completion kinds task daveTask "@org_id" = none ∧
    ¬ withDave.Complete kinds task (withDave.completion kinds task daveTask) := by decide

example : dir.completion kinds issue websiteIssue = websiteIssue :=
  Directory.completion_of_complete (by decide)

example : ¬ dir.Complete kinds issue initechIssue :=
  Directory.not_complete_of_no_record (owner := ⟨"project", "intranet"⟩) (by decide) (by decide)

/-! ## The stored policies, and the fields that name one -/

/-- The ownership fields that each stored policy carries. -/
def policyFields (id : Value) : Option Scope :=
  ([("p-open", []),
    ("p-acme", [("org", "acme")]),
    ("p-website", [("org", "acme"), ("project", "website")]),
    ("p-initech", [("org", "initech")])] : List (Value × Scope)).lookup id

private abbrev maySave (owned : Actor → Policy) (lim : Limits) (who : Identification)
    (ctx : Scope) (kind : EntityKind) (msg : Query) (op : Save) : Prop :=
  dir.AllowsSave kinds owned lim policyFields who ctx kind msg facts op

private abbrev maySys (lim : Limits) (ctx : Scope) (kind : EntityKind) (msg : Query)
    (op : Save) : Prop :=
  dir.AllowsSystemSave kinds lim policyFields ctx kind msg facts op

private abbrev mayPlaced (owned : Actor → Policy) (lim : Limits) (who : Identification)
    (ctx : Scope) (kind : EntityKind) (msg : Query) (op : EntityOperation) : Prop :=
  dir.AllowsOperationPlaced kinds owned lim who ctx kind msg facts op

/-! ## A create is filled, and then checked -/

/-- A new issue sent with no ownership field. -/
def newIssue := queryOf [("@id", "i6")]

/-- The context of the project `website`. -/
def inWebsite : Scope := [("org", "acme"), ("project", "website")]

/-- A new issue sent with the project `api`. -/
def newApiIssue := queryOf [("@id", "i7"), ("@project_id", "api")]

/-- A user-owned kind configured to fill `user_id` from the acting user. -/
def ownProfile : EntityKind := { carries := ["user"], fillsUser := true }

/-- A new profile sent with no ownership field. -/
def newProfile := queryOf [("@id", "pr1")]

example :
    dir.toStore kinds alice inWebsite issue (.create newIssue) "@org_id" = some "acme" ∧
    dir.toStore kinds alice inWebsite issue (.create newIssue) "@project_id" = some "website" ∧
    dir.toStore kinds alice inWebsite issue (.create newApiIssue) "@project_id" = some "api" ∧
    dir.toStore kinds alice [] ownProfile (.create newProfile) "@user_id" = some "alice" ∧
    dir.toStore kinds alice [] profile (.create newProfile) "@user_id" = none := by decide

example :
    ¬ dir.AllowsOperationBounded kinds forAlice noLimits asAlice inWebsite issue saving facts
      (.create newIssue) ∧
    maySave forAlice noLimits asAlice inWebsite issue saving (.create newIssue) ∧
    ¬ maySave forAlice limits asAlice inWebsite issue saving (.create newIssue) ∧
    ¬ maySave forAlice noLimits asAlice [] issue saving (.create newIssue) ∧
    maySave administrators noLimits asBob [] issue saving (.create newIssue) ∧
    maySave forAlice noLimits asAlice [] ownProfile saving (.create newProfile) ∧
    ¬ maySave forAlice noLimits asAlice [] profile saving (.create newProfile) := by decide +kernel

example : ¬ maySave forAlice noLimits asAlice inWebsite issue saving (.create newApiIssue) :=
  Directory.not_allowsSave_create_of_differs (pair := ("project", "website"))
    (field := "project_id") (id := "api") (by decide) (by decide) (by decide) (by decide)

/-! ## A save that is not complete is refused -/

example :
    dir.AllowsOperationBounded kinds administrators noLimits asBob [] issue saving facts
      (.create scratchIssue) ∧
    ¬ maySave administrators noLimits asBob [] issue saving (.create scratchIssue) ∧
    ¬ maySave administrators noLimits asBob [] note saving (.create websiteNote) ∧
    ¬ maySave administrators noLimits asBob [] issue saving (.create crossedIssue) ∧
    maySave administrators noLimits asBob [] task saving (.create bareTask) ∧
    ¬ maySave administrators scratchShut asBob [] task saving (.create bareTask) := by
  decide +kernel

/-! ## The record of an organisation, a project or a user -/

/-- The record of a project, with policy and bound naming fields. -/
def namedProject : EntityKind :=
  { carries := ["org"], recordOf := some "project", names := ["policy_id", "bound_id"] }

/-- A policy for `acmeMembers` that grants a save. -/
def orgWriters (actor : Actor) : Policy :=
  if actor = acmeMembers then .grant [[("cmd", "save")]] else Policy.nothing

/-- A policy for `websiteDevelopers` that grants everything. -/
def projectWriters (actor : Actor) : Policy :=
  if actor = websiteDevelopers then .grant [[]] else Policy.nothing

/-- The context of the organisation `acme`. -/
def inAcme : Scope := [("org", "acme")]

/-- The record of a new project sent with its id alone. -/
def freshProject := queryOf [("@id", "fresh")]

/-- Variants of the `website` project record (title, policy from above, own policy, missing). -/
def titledWebsite := queryOf [("@id", "website"), ("@org_id", "acme"), ("@title", "Web")]
def websiteWithAcme :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@policy_id", "p-acme")]
def websiteWithOwn :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@policy_id", "p-website")]
def websiteWithNone :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@policy_id", "p-missing")]

/-- The record of an organisation, with policy and bound naming fields. -/
def namedOrg : EntityKind :=
  { carries := [], recordOf := some "org", names := ["policy_id", "bound_id"] }

-- Project records are created and renamed from above; named policies must lie above the record.
example :
    dir.toStore kinds alice inAcme namedProject (.create freshProject) "@org_id" = some "acme" ∧
    ¬ namedProject.Renames websiteRecord titledWebsite ∧
    namedProject.Renames websiteRecord websiteWithAcme ∧
    kinds.NamedFromAbove namedProject policyFields websiteWithAcme ∧
    kinds.NamedFromAbove namedProject policyFields
      (queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-open")]) ∧
    ¬ kinds.NamedFromAbove namedProject policyFields websiteWithOwn ∧
    ¬ kinds.NamedFromAbove namedProject policyFields
      (queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-initech")]) ∧
    ¬ kinds.NamedFromAbove namedProject policyFields websiteWithNone ∧
    kinds.NamedFromAbove namedOrg policyFields
      (queryOf [("@id", "acme"), ("@bound_id", "p-open")]) ∧
    ¬ kinds.NamedFromAbove namedOrg policyFields
      (queryOf [("@id", "acme"), ("@bound_id", "p-acme")]) := by decide

example :
    ¬ dir.AllowsOperationBounded kinds administrators noLimits asBob [] projectRecord saving facts
      (.create newProject) ∧
    maySave administrators noLimits asBob [] projectRecord saving (.create newProject) ∧
    maySave orgWriters noLimits asAlice inAcme namedProject saving (.create freshProject) ∧
    ¬ maySave projectWriters noLimits asAlice inWebsite namedProject saving (.create freshProject) ∧
    ¬ maySave projectWriters noLimits asAlice inAcme namedProject saving (.create freshProject) ∧
    maySave projectWriters noLimits asAlice [] namedProject saving
      (.update websiteRecord titledWebsite) ∧
    ¬ maySave projectWriters noLimits asAlice [] namedProject saving
      (.update websiteRecord websiteWithAcme) ∧
    maySave orgWriters noLimits asAlice [] namedProject saving
      (.update websiteRecord websiteWithAcme) ∧
    ¬ maySave orgWriters noLimits asAlice [] namedProject saving
      (.update websiteRecord websiteWithOwn) ∧
    ¬ maySave orgWriters noLimits asAlice [] namedProject saving
      (.update websiteRecord websiteWithNone) ∧
    maySave administrators noLimits asBob [] namedOrg saving
      (.create (queryOf [("@id", "newco")])) ∧
    ¬ maySave ownEverything noLimits asAlice [] namedOrg saving
      (.create (queryOf [("@id", "newco")])) := by decide +kernel

/-- A policy for `acmeMembers` and `initechGuests` that grants a save. -/
def twoOrgs (actor : Actor) : Policy :=
  if actor = acmeMembers ∨ actor = initechGuests then .grant [[("cmd", "save")]]
  else Policy.nothing

/-- Organisation records for `initech` (with/without bound) and `acme`. -/
def initechBound := queryOf [("@id", "initech"), ("@bound_id", "p-open")]
def initechBare := queryOf [("@id", "initech")]
def acmeBare := queryOf [("@id", "acme")]

/-- A policy for `websiteDevelopers` and `initechGuests` that grants everything. -/
def movers (actor : Actor) : Policy :=
  if actor = websiteDevelopers ∨ actor = initechGuests then .grant [[]] else Policy.nothing

/-- The record of `website`, moved to `initech`. -/
def movedWebsite := queryOf [("@id", "website"), ("@org_id", "initech")]

/-- A freeze bound on `acme`. -/
def acmeFrozen : Limits :=
  { bound := fun actor => if actor = acme then some noWrites else none }

-- Updates must preserve entity id; moves are placed from above at both ends and bound by the
-- enclosing organisation rather than the project itself.
example :
    ¬ namedOrg.Renames acmeBare initechBare ∧
    ¬ dir.SameEntity kinds alice [] namedOrg (.update acmeBare initechBare) ∧
    kinds.ownershipFields = ["org_id", "project_id", "user_id"] ∧
    kinds.Moves websiteRecord movedWebsite ∧
    ¬ kinds.Moves websiteRecord titledWebsite ∧
    ¬ kinds.Moves websiteRecord websiteWithAcme ∧
    ¬ namedProject.Renames websiteRecord movedWebsite ∧
    dir.Complete kinds namedProject movedWebsite ∧
    dir.entityBounds kinds frozen asAlice [] namedProject websiteRecord = [noWrites] ∧
    dir.entityBounds kinds frozen asAlice [] namedProject.above websiteRecord = [] := by decide

example : ¬ maySave twoOrgs noLimits asAlice [] namedOrg saving (.update acmeBare initechBare) :=
  Directory.not_allowsSave_update_of_id_differs (id := "initech") (by decide) (by decide)

example :
    ¬ maySave twoOrgs noLimits asAlice [] namedOrg saving (.update initechBound initechBare) ∧
    ¬ maySave movers noLimits asAlice [] namedProject saving (.update websiteRecord movedWebsite) ∧
    dir.AllowsOperationBounded kinds movers noLimits asAlice [] namedProject saving facts
      (.update websiteRecord movedWebsite) ∧
    maySave twoOrgs noLimits asAlice [] namedProject saving (.update websiteRecord movedWebsite) ∧
    maySave twoOrgs frozen asAlice [] namedProject saving (.update websiteRecord movedWebsite) ∧
    ¬ maySave twoOrgs acmeFrozen asAlice [] namedProject saving
      (.update websiteRecord movedWebsite) := by decide +kernel

/-- The record of `scratch`, carrying bob even though `projectRecord` does not. -/
def scratchRecord := queryOf [("@id", "scratch"), ("@org_id", "acme"), ("@user_id", "bob")]

/-- A kind of project record that carries no organisation. -/
def bareProject : EntityKind := { recordOf := some "project" }

/-- The record of `website` with a user. -/
def websiteOfAlice :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@user_id", "alice")]

/-- A policy for `acmeMembers` that grants a remove. -/
def orgRemovers (actor : Actor) : Policy :=
  if actor = acmeMembers then .grant [[("cmd", "remove")]] else Policy.nothing

/-- The record of a user, with a policy naming field. -/
def namedUser : EntityKind := { carries := [], recordOf := some "user", names := ["policy_id"] }

/-- Alice's user record variants. -/
def aliceRecord := queryOf [("@id", "alice")]
def titledAlice := queryOf [("@id", "alice"), ("@title", "Dr")]
def aliceWithPolicy := queryOf [("@id", "alice"), ("@policy_id", "p-open")]
def aliceInAcme := queryOf [("@id", "alice"), ("@org_id", "acme")]

-- Records placed as themselves are bound by their own place and places above; any ownership field
-- read by the directory counts as a move; removes of actor records are placed from above.
example :
    dir.Complete kinds projectRecord scratchRecord ∧
    kinds.places projectRecord scratchRecord = [acme, scratch] ∧
    dir.scope scratch = some ([("org", "acme"), ("project", "scratch"), ("user", "bob")] : Scope) ∧
    ¬ kinds.LiesIn (dir.completed []) projectRecord scratchRecord
      ([("org", "acme"), ("project", "scratch"), ("user", "bob")] : Scope) ∧
    dir.Complete kinds bareProject websiteRecord ∧
    kinds.places bareProject websiteRecord = [website] ∧
    dir.entityPlaces kinds bareProject websiteRecord = [website, acme] ∧
    kinds.scope website [("org_id", "acme"), ("user_id", "alice")] =
      some ([("org", "acme"), ("project", "website"), ("user", "alice")] : Scope) ∧
    kinds.Moves websiteRecord websiteOfAlice := by decide

example :
    dir.AllowsOperationBounded kinds administrators noLimits asBob [] projectRecord loading facts
      (.load scratchRecord) ∧
    ¬ dir.AllowsOperationBounded kinds administrators scratchShut asBob [] projectRecord loading
      facts (.load scratchRecord) ∧
    dir.AllowsOperationBounded kinds administrators noLimits asBob [] bareProject loading facts
      (.load websiteRecord) ∧
    ¬ dir.AllowsOperationBounded kinds administrators acmeShut asBob [] bareProject loading facts
      (.load websiteRecord) ∧
    ¬ maySave projectWriters noLimits asAlice [] namedProject saving
      (.update websiteRecord websiteOfAlice) ∧
    ¬ mayPlaced projectWriters noLimits asAlice [] namedProject removing (.remove websiteRecord) ∧
    mayPlaced orgRemovers noLimits asAlice [] namedProject removing (.remove websiteRecord) ∧
    mayPlaced projectWriters noLimits asAlice [] namedProject loading (.load websiteRecord) ∧
    maySave forAlice noLimits asAlice [] namedUser saving (.update aliceRecord titledAlice) ∧
    ¬ maySave forAlice noLimits asAlice [] namedUser saving (.update aliceRecord aliceWithPolicy) ∧
    maySave administrators noLimits asBob [] namedUser saving
      (.update aliceRecord aliceWithPolicy) ∧
    ¬ maySave forAlice noLimits asAlice [] namedUser saving (.update aliceRecord aliceInAcme) ∧
    maySave administrators noLimits asBob [] namedUser saving (.update aliceRecord aliceInAcme) ∧
    ¬ mayPlaced ownEverything noLimits asAlice [] namedUser removing (.remove aliceRecord) ∧
    mayPlaced administrators noLimits asBob [] namedUser removing (.remove aliceRecord) := by
  decide +kernel

/-! ### A record that carries a user beside its organisation -/

/-- A project record that carries a user as well as its organisation. -/
def ownedProject : EntityKind :=
  { carries := ["org", "user"], recordOf := some "project", names := ["policy_id", "bound_id"] }

/-- Bob's own policy granting everything in his own scope. -/
def bobsOwn (actor : Actor) : Policy := if actor = bob then .grant [[]] else Policy.nothing

/-- A new project of `acme` carrying bob, and `scratch` moved to `initech`. -/
def bobsProject := queryOf [("@id", "bobs"), ("@org_id", "acme"), ("@user_id", "bob")]
def scratchInInitech :=
  queryOf [("@id", "scratch"), ("@org_id", "initech"), ("@user_id", "bob")]

example :
    dir.reach bob = ([(bob, [("user", "bob")]), (initechGuests, [("org", "initech")]),
      (admins, [])] : List (Actor × Scope)) ∧
    maySave bobsOwn noLimits asBob [] ownedProject saving (.create bobsProject) ∧
    maySave bobsOwn noLimits asBob [] ownedProject saving
      (.update scratchRecord scratchInInitech) ∧
    mayPlaced bobsOwn noLimits asBob [] ownedProject removing (.remove scratchRecord) ∧
    ¬ maySave bobsOwn noLimits asBob [] namedProject saving
      (.create (queryOf [("@id", "bobs"), ("@org_id", "acme")])) := by decide +kernel

/-! ### With a chosen kind -/

/-- Configuration with a chosen kind `region`, actor `eu`, and policy granting everything for `eu`. -/
def withRegion : Kinds := kinds ++ [{ name := "region", sort := .chosen }]
def eu : Actor := ⟨"region", "eu"⟩
def regionRecords (actor : Actor) : Option (List (String × Value)) :=
  if actor = eu then some [] else records actor
def inRegions : Directory :=
  Directory.ofRecords withRegion regionRecords ((alice, eu) :: memberships)
def ofEu (actor : Actor) : Policy := if actor = eu then .grant [[]] else Policy.nothing

example : inRegions.scope eu = some ([("region", "eu")] : Scope) := by decide
example :
    inRegions.AllowsOperationPlaced withRegion ofEu noLimits asAlice [("region", "eu")]
      namedOrg removing facts (.remove acmeBare) ∧
    inRegions.AllowsSave withRegion ofEu noLimits policyFields asAlice [("region", "eu")]
      namedOrg saving facts (.create (queryOf [("@id", "newco")])) ∧
    inRegions.AllowsOperationPlaced withRegion ofEu noLimits asAlice [("region", "eu")]
      namedProject removing facts (.remove websiteRecord) ∧
    inRegions.AllowsSave withRegion ofEu noLimits policyFields asAlice [("region", "eu")]
      namedProject saving facts (.update websiteRecord movedWebsite) := by decide +kernel

/-! ## Memberships -/

/-- A membership carrying org and project ownership fields. -/
def membership : EntityKind := { carries := ["org", "project"] }

private abbrev mayMember (owned : Actor → Policy) (lim : Limits) (who : Identification)
    (ctx : Scope) (op : Save) (joined : Actor) : Prop :=
  dir.AllowsMembershipSave kinds owned lim policyFields who ctx membership saving facts op joined

/-- Memberships for `websiteDevelopers`, `acmeMembers`, `admins`, and a bare new membership. -/
def joinsDevelopers :=
  queryOf [("@id", "m1"), ("@org_id", "acme"), ("@project_id", "website")]
def joinsMembers := queryOf [("@id", "m2"), ("@org_id", "acme")]
def joinsAdmins := queryOf [("@id", "m3")]
def newMembership := queryOf [("@id", "m4")]

example :
    dir.CarriesScopeOf kinds membership joinsDevelopers websiteDevelopers ∧
    dir.CarriesScopeOf kinds membership joinsMembers acmeMembers ∧
    dir.CarriesScopeOf kinds membership joinsAdmins admins ∧
    dir.CarriesScopeOf kinds membership joinsMembers acmeOnCall ∧
    ¬ dir.CarriesScopeOf kinds membership joinsDevelopers acmeMembers ∧
    ¬ dir.CarriesScopeOf kinds membership joinsMembers admins ∧
    ¬ dir.CarriesScopeOf kinds membership joinsMembers websiteDevelopers ∧
    records acme = some [] ∧
    dir.CarriesScopeOf kinds membership joinsMembers acme ∧
    ¬ dir.CarriesScopeOf kinds membership joinsAdmins acme ∧
    dir.CarriesScopeOf kinds membership joinsDevelopers website ∧
    ¬ dir.CarriesScopeOf kinds membership joinsMembers website := by decide

example :
    mayMember forAlice noLimits asAlice inWebsite (.create newMembership) websiteDevelopers ∧
    maySave projectWriters noLimits asAlice inWebsite membership saving (.create newMembership) ∧
    ¬ mayMember projectWriters noLimits asAlice inWebsite (.create newMembership) acmeMembers ∧
    ¬ mayMember projectWriters noLimits asAlice inAcme (.create newMembership) acmeMembers ∧
    mayMember orgWriters noLimits asAlice inAcme (.create newMembership) acmeMembers ∧
    mayMember orgWriters noLimits asAlice inAcme (.create newMembership) acme ∧
    mayMember projectWriters noLimits asAlice inWebsite (.create newMembership) website ∧
    mayMember administrators noLimits asBob [] (.create newMembership) admins ∧
    ¬ mayMember ownEverything noLimits asAlice [] (.create newMembership) admins := by
  decide +kernel

/-! ## A bounded credential -/

example : ¬ maySave ownEverything noLimits wide [] apiToken saving (.create newToken) :=
  Directory.not_allowsSave_of_barred (by decide)

/-! ## The record of no actor -/

def starOrg := queryOf [("@id", "*")]
def starProject := queryOf [("@id", "fresh"), ("@org_id", "*")]
def strayOrg := queryOf [("@id", "newco"), ("@project_id", "*")]
def ownFieldOrg := queryOf [("@id", "newco"), ("@org_id", "*")]

example :
    kinds.StarRecord namedOrg starOrg ∧
    ¬ kinds.StarRecord namedOrg (queryOf [("@id", "newco")]) ∧
    kinds.StarRecord namedProject starProject ∧
    kinds.StarRecord namedOrg strayOrg ∧
    kinds.scope ⟨"org", "newco"⟩ [("project_id", "*")] = none ∧
    ¬ kinds.StarRecord namedOrg ownFieldOrg ∧
    kinds.scope ⟨"org", "newco"⟩ [("org_id", "*")] = some ([("org", "newco")] : Scope) ∧
    ¬ kinds.StarRecord issue (queryOf [("@id", "*"), ("@project_id", "website")]) := by decide

example : ¬ maySave administrators noLimits asBob [] namedOrg saving (.create starOrg) :=
  Directory.not_allowsSave_of_id_star (by decide) (by decide)
example : ¬ maySave administrators noLimits asBob [] namedOrg saving
    (.update starOrg (queryOf [("@id", "*"), ("@title", "Any")])) :=
  Directory.not_allowsSave_of_id_star (by decide) (by decide)
example : ¬ maySave administrators noLimits asBob [] namedProject saving (.create starProject) :=
  Directory.not_allowsSave_of_field_star (name := "project") (field := "org_id") rfl
    (by decide) (by decide)
example : ¬ dir.Complete kinds namedProject starProject :=
  Directory.starFree_ofRecords.not_complete_of_owner_star (owner := ⟨"org", "*"⟩) (by decide) rfl
example : ¬ maySave administrators noLimits asBob [] namedOrg saving (.create strayOrg) :=
  Directory.not_allowsSave_of_field_star (name := "org") (field := "project_id") rfl
    (by decide) (by decide)
example : ¬ dir.Complete kinds issue (queryOf [("@id", "i9"), ("@project_id", "*")]) :=
  Directory.starFree_ofRecords.not_complete_of_owner_star (owner := ⟨"project", "*"⟩)
    (by decide) rfl
example : ¬ maySave grantsAll noLimits asStar [] issue saving (.create websiteIssue) :=
  Directory.starFree_ofRecords.not_allowsSave_of_user_star rfl
example : ¬ mayMember administrators noLimits asBob [] (.create newMembership) ⟨"group", "*"⟩ :=
  Directory.starFree_ofRecords.not_allowsMembershipSave_of_joined_star rfl

example :
    dir.Complete kinds namedOrg (dir.toStore kinds bob [] namedOrg (.create starOrg)) ∧
    kinds.NamedFromAbove namedOrg policyFields
      (dir.toStore kinds bob [] namedOrg (.create starOrg)) ∧
    mayPlaced administrators noLimits asBob [] namedOrg saving
      (dir.operation kinds bob [] namedOrg (.create starOrg)) ∧
    maySave administrators noLimits asBob [] namedOrg saving (.create ownFieldOrg) := by
  decide +kernel

/-! ## The policy that a record names, at a read -/

/-- A stored policy that grants a save. -/
def grantsSave : StoredPolicy := [([[("cmd", "save")]], [])]

/-- Policy store pairing `policyFields` scopes with `grantsSave`. -/
def policyStore (id : Value) : Option (Scope × StoredPolicy) :=
  (policyFields id).map fun pairs => (pairs, grantsSave)

example (id : Value) : Kinds.carriedIn policyStore id = policyFields id := by
  unfold Kinds.carriedIn policyStore
  cases policyFields id <;> rfl

/-- The record of a role carrying org and project and naming `policy_id`. -/
def roleRecord : EntityKind :=
  { carries := ["org", "project"], recordOf := some "role", names := ["policy_id"] }

def developersRecord :=
  queryOf [("@id", "website-developers"), ("@org_id", "acme"), ("@project_id", "website"),
    ("@policy_id", "p-website")]
def developersAstray :=
  queryOf [("@id", "website-developers"), ("@org_id", "acme"), ("@project_id", "website"),
    ("@policy_id", "p-initech")]
def websiteAway :=
  queryOf [("@id", "website"), ("@org_id", "initech"), ("@policy_id", "p-acme")]

example : kinds.namedPolicy roleRecord policyStore developersRecord "policy_id" =
    some grantsSave := rfl
example : kinds.namedPolicy namedProject policyStore websiteWithAcme "policy_id" =
    some grantsSave := rfl
example : kinds.namedPolicy namedProject policyStore
    (dir.toStore kinds alice [] namedProject (.update websiteRecord websiteWithAcme))
    "policy_id" = some grantsSave := rfl

example :
    kinds.namedPolicy roleRecord policyStore developersAstray "policy_id" = none ∧
    kinds.namedPolicy namedProject policyStore websiteWithOwn "policy_id" = none ∧
    kinds.namedPolicy namedProject policyStore websiteWithNone "policy_id" = none ∧
    ¬ kinds.NamedFromAbove namedProject policyFields websiteAway ∧
    kinds.namedPolicy namedProject policyStore websiteAway "policy_id" = none := by decide

def rolesRead (actor : Actor) : Option (EntityKind × Query) :=
  if actor = websiteDevelopers then some (roleRecord, developersRecord) else none
def rolesAstray (actor : Actor) : Option (EntityKind × Query) :=
  if actor = websiteDevelopers then some (roleRecord, developersAstray) else none

def readOwned : Actor → Policy :=
  Policy.ownedByIn kinds (kinds.storedBy policyStore rolesRead "policy_id") alice.id
def astrayOwned : Actor → Policy :=
  Policy.ownedByIn kinds (kinds.storedBy policyStore rolesAstray "policy_id") alice.id

def boundedWebsite :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-acme")]
def astrayWebsite :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-initech")]
def unstoredWebsite :=
  queryOf [("@id", "website"), ("@org_id", "acme"), ("@bound_id", "p-missing")]

def placesRead (actor : Actor) : Option (EntityKind × Query) :=
  if actor = website then some (namedProject, boundedWebsite) else none
def placesAstray (actor : Actor) : Option (EntityKind × Query) :=
  if actor = website then some (namedProject, astrayWebsite) else none
def placesUnstored (actor : Actor) : Option (EntityKind × Query) :=
  if actor = website then some (namedProject, unstoredWebsite) else none

def readLimits : Limits := { bound := kinds.boundBy policyStore placesRead "bound_id" bob.id }
def astrayLimits : Limits :=
  { bound := kinds.boundBy policyStore placesAstray "bound_id" bob.id }
def unstoredLimits : Limits :=
  { bound := kinds.boundBy policyStore placesUnstored "bound_id" bob.id }

-- Statement 65: astray or missing named policies/bounds become `Policy.nothing`.
example :
    astrayOwned websiteDevelopers = Policy.nothing ∧
    astrayLimits.bound website = some Policy.nothing ∧
    unstoredLimits.bound website = some Policy.nothing ∧
    kinds.boundBy policyStore placesRead "bound_id" bob.id acme = none := by decide

example :
    dir.AllowsEntityIn kinds readOwned alice [] issue saving facts websiteIssue ∧
    ¬ dir.AllowsEntityIn kinds astrayOwned alice [] issue saving facts websiteIssue ∧
    dir.AllowsOperationBounded kinds administrators readLimits asBob [] issue saving facts
      (.create websiteIssue) ∧
    ¬ dir.AllowsOperationBounded kinds administrators readLimits asBob [] issue loading facts
      (.load websiteIssue) ∧
    ¬ dir.AllowsOperationBounded kinds administrators astrayLimits asBob [] issue saving facts
      (.create websiteIssue) ∧
    ¬ dir.AllowsOperationBounded kinds administrators unstoredLimits asBob [] issue saving facts
      (.create websiteIssue) ∧
    dir.AllowsSave kinds orgWriters noLimits (Kinds.carriedIn policyStore) asAlice [] namedProject
      saving facts (.update websiteRecord websiteWithAcme) := by decide +kernel

/-! ## The system's own save -/

/-- Bounds of `BoundsExamples` with a system policy granting save. -/
def systemSaves : Limits := { bound := bound, system := .grant [[("cmd", "save")]] }

/-- No bound, and a system policy granting everything. -/
def systemAll : Limits := { system := .grant [[]] }

/-- A profile naming a user with no record. -/
def ghostProfile := queryOf [("@id", "pr2"), ("@user_id", "ghost")]

-- Statement 66: system saves fill from context/records (never acting user), ignore bounds, and
-- enforce completeness, naming-from-above, no `*`-records, and same-entity updates.
example :
    dir.systemToStore kinds inWebsite issue (.create newIssue) "@org_id" = some "acme" ∧
    dir.systemToStore kinds inWebsite issue (.create newIssue) "@project_id" = some "website" ∧
    maySys systemSaves inWebsite issue saving (.create newIssue) ∧
    dir.systemToStore kinds [] issue (.create bareIssue) "@org_id" = some "acme" ∧
    maySys systemSaves [] issue saving (.create bareIssue) ∧
    kinds.owners issue newIssue = [] ∧
    dir.systemToStore kinds [] issue (.create newIssue) "@org_id" = none ∧
    dir.systemToStore kinds [] issue (.create newIssue) "@project_id" = none ∧
    maySys systemSaves [] issue saving (.create newIssue) ∧
    kinds.places ownProfile ghostProfile = [] ∧
    kinds.owners ownProfile ghostProfile = [⟨"user", "ghost"⟩] ∧
    ¬ dir.Complete kinds ownProfile
      (dir.systemToStore kinds [] ownProfile (.create ghostProfile)) ∧
    ¬ maySys systemAll [] ownProfile saving (.create ghostProfile) ∧
    ¬ maySys systemAll [] issue saving (.create crossedIssue) ∧
    ¬ maySys systemAll [] issue saving (.create initechIssue) ∧
    ¬ maySys systemAll [] note saving (.create websiteNote) ∧
    ¬ maySys limits inWebsite issue saving (.create newIssue) ∧
    maySys systemSaves inWebsite issue saving (.create newApiIssue) ∧
    ¬ dir.Consistent [("org", "initech"), ("project", "website")] ∧
    dir.systemToStore kinds [("org", "initech"), ("project", "website")] issue
      (.create newIssue) "@org_id" = none ∧
    dir.systemToStore kinds [("org", "initech"), ("project", "website")] issue
      (.create newIssue) "@project_id" = none ∧
    maySys systemSaves [("org", "initech"), ("project", "website")] issue saving
      (.create newIssue) ∧
    maySys systemSaves inAcme namedProject saving (.create freshProject) ∧
    maySys systemSaves [] namedProject saving (.update websiteRecord websiteWithAcme) ∧
    ¬ maySys systemAll [] namedProject saving (.update websiteRecord websiteWithOwn) ∧
    ¬ maySys systemAll [] namedProject saving (.update websiteRecord websiteWithNone) ∧
    ¬ maySys systemAll [] namedOrg saving (.create starOrg) ∧
    ¬ maySys systemAll [] issue saving (.update websiteIssue secondIssue) ∧
    dir.toStore kinds alice [] ownProfile (.create newProfile) "@user_id" = some "alice" ∧
    dir.systemToStore kinds [] ownProfile (.create newProfile) "@user_id" = none ∧
    dir.AllowsSaveFrom kinds forAlice systemSaves policyFields inWebsite issue saving facts
      (.create newIssue) .system ∧
    ¬ dir.AllowsSaveFrom kinds forAlice systemSaves policyFields inWebsite issue saving facts
      (.create newIssue) .outside ∧
    dir.AllowsSystemMembershipSave kinds systemSaves policyFields [] membership saving facts
      (.create joinsDevelopers) websiteDevelopers ∧
    ¬ dir.AllowsSystemMembershipSave kinds systemAll policyFields [] membership saving facts
      (.create joinsMembers) websiteDevelopers := by decide

example :
    ¬ maySave forAlice systemSaves asAlice inWebsite issue saving (.create newIssue) ∧
    dir.AllowsSaveFrom kinds forAlice noLimits policyFields inWebsite issue saving facts
      (.create newIssue) (.identified asAlice) := by decide +kernel

end SenecaAccess.SavesExamples
