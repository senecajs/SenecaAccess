import SenecaAccess.Pinned
import SenecaAccess.ContextExamples

/-!
# Worked examples: the pinned policy

Uses the configuration of `ContextExamples` to check scope pinning, pinned reach
policies, `Placed`/`PlacedChosen`, equivalence with the context rule, necessity
of every theorem side-condition, and `NamesNoKind`.
-/

namespace SenecaAccess.PinnedExamples

open Patrun ContextExamples

/-! ## The pins of a scope -/

/-- A policy that grants a load and excludes the project `api`. -/
def notApi : Policy := (Policy.grant [[("cmd", "load")]]).excluding [[("@project_id", "api")]]

example :
    kinds.WellNamed ∧
    ¬ ({ name := "project", sort := .carried "project" } : Kind).WellNamed ∧
    ¬ ({ name := "project", sort := .carried "id" } : Kind).WellNamed ∧
    kinds.pinsEntity issue [("org", "acme"), ("project", "website")] =
      (some [("@org_id", "acme"), ("@project_id", "website")] : Option Pattern) ∧
    kinds.pinsEntity settings [("org", "acme"), ("project", "website")] = none ∧
    kinds.pinsEntity projectRecord [("org", "acme"), ("project", "website")] =
      (some [("@org_id", "acme"), ("@id", "website")] : Option Pattern) ∧
    kinds.pinsEntity issue [("org", "acme"), ("duty", "acme-on-call")] =
      (some [("@org_id", "acme"), ("$duty", "acme-on-call")] : Option Pattern) ∧
    kinds.pinsEntity profile [("user", "alice")] = (some [("@user_id", "alice")] : Option Pattern) ∧
    kinds.pinsEntity issue [("user", "alice")] = none ∧
    pinsMessage [("org", "acme"), ("project", "website")] =
      ([("$org", "acme"), ("$project", "website")] : Pattern) := by decide

example :
    ((forAlice websiteDevelopers).pinnedEntity kinds issue
      [("org", "acme"), ("project", "website")]).grants =
      ([[("cmd", "save"), ("@org_id", "acme"), ("@project_id", "website")]] : Permission) ∧
    ((forAlice websiteDevelopers).pinnedEntity kinds settings
      [("org", "acme"), ("project", "website")]).grants = [] ∧
    ((forAlice websiteDevelopers).pinnedMessage
      [("org", "acme"), ("project", "website")]).grants =
      ([[("cmd", "save"), ("$org", "acme"), ("$project", "website")]] : Permission) ∧
    ((Policy.grant [[("cmd", "load"), ("@org_id", "acme")]]).pinnedEntity kinds issue
      [("org", "acme")]).grants = ([[("cmd", "load"), ("@org_id", "acme")]] : Permission) ∧
    ((Policy.grant [[("cmd", "load"), ("@org_id", "initech")]]).pinnedEntity kinds issue
      [("org", "acme")]).grants = [] ∧
    ((Policy.grant [[("cmd", "load"), ("@org_id", star)]]).pinnedEntity kinds issue
      [("org", "acme")]).grants = ([[("cmd", "load"), ("@org_id", "acme")]] : Permission) ∧
    (notApi.pinnedEntity kinds issue [("org", "acme")]).grants =
      ([[("cmd", "load"), ("@org_id", "acme")]] : Permission) ∧
    (notApi.pinnedEntity kinds issue [("org", "acme")]).exclusions =
      ([[("@project_id", "api")]] : Permission) ∧
    (notApi.pinnedEntity kinds issue [("org", "acme")]).Definable := by decide

/-! ## The pinned policy of a reach -/

example :
    (dir.pinnedEntity kinds forAlice alice issue).grants =
      ([[("cmd", "load"), ("@org_id", "acme")],
        [("cmd", "report"), ("@org_id", "acme")],
        [("cmd", "save"), ("@org_id", "acme"), ("@project_id", "website")],
        [("cmd", "remove"), ("@org_id", "acme"), ("$duty", "acme-on-call")],
        [("cmd", "load"), ("@org_id", "initech")]] : Permission) ∧
    (dir.pinnedEntity kinds forAlice alice profile).grants =
      ([[("cmd", "load"), ("@user_id", "alice")],
        [("cmd", "save"), ("@user_id", "alice")],
        [("cmd", "greet"), ("@user_id", "alice")]] : Permission) ∧
    (dir.pinnedEntity kinds forBob bob issue).grants =
      ([[("cmd", "load"), ("@org_id", "initech")], [("cmd", "load")]] : Permission) ∧
    (dir.pinnedMessage forAlice alice).grants =
      ([[("cmd", "load"), ("$user", "alice")],
        [("cmd", "save"), ("$user", "alice")],
        [("cmd", "greet"), ("$user", "alice")],
        [("cmd", "load"), ("$org", "acme")],
        [("cmd", "report"), ("$org", "acme")],
        [("cmd", "save"), ("$org", "acme"), ("$project", "website")],
        [("cmd", "remove"), ("$org", "acme"), ("$duty", "acme-on-call")],
        [("cmd", "load"), ("$org", "initech")]] : Permission) ∧
    (dir.pinnedEntity kinds forAlice alice issue).Definable ∧
    (dir.pinnedMessage forAlice alice).Definable := by decide +kernel

/-! ## Where a request is, as the core writes it -/

/-- System values written by the core for a user in a context. -/
def facts (user : Actor) (context : Scope) : Query :=
  queryOf (requestFacts (kinds.placeValues (dir.completedFor user context) ++ []) [])

theorem placed (user : Actor) (context : Scope) :
    kinds.Placed (dir.completedFor user context) (facts user context) :=
  Kinds.placed_requestFacts fun _ hmem => absurd hmem List.not_mem_nil

theorem placedChosen (user : Actor) (context : Scope) :
    kinds.PlacedChosen (dir.completed context) (facts user context) :=
  Directory.placedChosen_of_placed_completedFor (by decide) (placed user context)

example :
    kinds.placeValues (dir.completedFor alice [("project", "website")]) =
      ([("project", "website"), ("org", "acme"), ("user", "alice")] : Scope) ∧
    kinds.placeValues (dir.completedFor alice [("user", "bob")]) = ([("user", "bob")] : Scope) ∧
    kinds.placeValues [("admin", "yes"), ("org", "acme")] = ([("org", "acme")] : Scope) ∧
    facts alice [("org", "acme")] "$org" = some "acme" ∧
    facts alice [("org", "acme")] "$user" = some "alice" ∧
    facts alice [("org", "acme")] "$project" = none ∧
    kinds.StatesNoField issue (facts alice [("org", "acme")]) := by decide

/-! ## The rule as one policy -/

example : dir.NoStarId alice ∧ dir.NamesKinds kinds alice := by decide +kernel

theorem noStar : ∀ actor scope, Directory.HeldIn dir alice actor scope →
    ∀ pair ∈ scope, pair.2 ≠ star :=
  Directory.noStarId_iff.mp (by decide +kernel)

example (context : Scope) (message entity : Query) :
    dir.AllowsEntityIn kinds forAlice alice context issue message (facts alice context)
        entity ↔
      kinds.Within (dir.withinContext context) issue entity ∧
        (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity message
          (facts alice context) entity :=
  Directory.allowsEntityIn_iff_pinnedEntity (placedChosen alice context)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar

example (context : Scope) (message : Query) :
    dir.AllowsMessageIn kinds forAlice alice context message (facts alice context) ↔
      kinds.Repeats (sentFor alice context) message ∧
        (dir.pinnedMessage forAlice alice).AllowsMessage message (facts alice context) :=
  Directory.allowsMessageIn_iff_pinnedMessage (placed alice context)
    (fun _ _ hheld => Directory.names_of_heldIn_ofRecords hheld) noStar

example (context : Scope) (message : Query) (operation : EntityOperation) :
    dir.AllowsOperationIn kinds forAlice alice context issue message (facts alice context)
        operation ↔
      kinds.WithinOperation (dir.withinContext context) issue operation ∧
        (dir.pinnedEntity kinds forAlice alice issue).AllowsOperation message
          (facts alice context) operation :=
  Directory.allowsOperationIn_iff_pinnedEntity (placedChosen alice context)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar

example (user : Actor) (context : Scope) (message entity : Query) :
    dir.AllowsEntityPinned kinds (Policy.ownedByIn kinds stored user.id) user context issue
        message (facts user context) entity ↔
      dir.AllowsEntityIn kinds (Policy.ownedByIn kinds stored user.id) user context issue
        message (facts user context) entity :=
  Directory.allowsEntityPinned_iff (placedChosen user context)
    (Kinds.statesNoField_requestFacts (by decide) _ _)

example (user : Actor) (context : Scope) (message : Query) :
    dir.AllowsMessagePinned kinds (Policy.ownedByIn kinds stored user.id) user context message
        (facts user context) ↔
      dir.AllowsMessageIn kinds (Policy.ownedByIn kinds stored user.id) user context message
        (facts user context) :=
  Directory.allowsMessagePinned_iff (placed user context)

example (user : Actor) (stored : Actor → Option StoredPolicy) :
    (dir.pinnedEntity kinds (Policy.ownedByIn kinds stored user.id) user issue).Definable :=
  Directory.definable_pinnedEntity_ownedByIn (by decide)
example (user : Actor) (stored : Actor → Option StoredPolicy) :
    (dir.pinnedMessage (Policy.ownedByIn kinds stored user.id) user).Definable :=
  Directory.definable_pinnedMessage_ownedByIn (by decide) Directory.namesKinds_ofRecords

def retitled := queryOf
  [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"), ("@title", "Fixed")]
def moved := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "api")]

example :
    (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity saving
      (facts alice [("org", "acme")]) websiteIssue ∧
    ¬ (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity saving
      (facts alice [("org", "acme")]) apiIssue ∧
    (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity removing
      (facts alice [("org", "acme"), ("duty", "acme-on-call")]) websiteIssue ∧
    ¬ (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity removing
      (facts alice [("org", "acme")]) websiteIssue ∧
    ids ((dir.pinnedEntity kinds forAlice alice issue).visible loading
      (facts alice [("org", "acme")]) [websiteIssue, apiIssue, initechIssue]) =
      ([some "i1", some "i2", some "i3"] : List (Option Value)) ∧
    ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading
      (facts alice [("org", "acme")]) [websiteIssue, apiIssue, initechIssue]) =
      ([some "i1", some "i2"] : List (Option Value)) ∧
    (dir.pinnedEntity kinds forAlice alice issue).AllowsOperation saving
      (facts alice [("org", "acme")]) (.update websiteIssue retitled) ∧
    ¬ (dir.pinnedEntity kinds forAlice alice issue).AllowsOperation saving
      (facts alice [("org", "acme")]) (.update websiteIssue moved) := by decide +kernel

/-! ## An actor that is held in two scopes -/

def carol : Actor := ⟨"user", "carol"⟩
def readers : Actor := ⟨"group", "readers"⟩

def twoRecords (actor : Actor) : Option (List (String × Value)) :=
  ([(carol, []), (acmeMembers, [("org_id", "acme")]), (initechGuests, [("org_id", "initech")]),
    (readers, [])] : List (Actor × List (String × Value))).lookup actor
def twoDir : Directory := Directory.ofRecords kinds twoRecords
  [(carol, acmeMembers), (carol, initechGuests), (acmeMembers, readers), (initechGuests, readers)]
def twoOwned (actor : Actor) : Policy :=
  if actor = readers then .grant [[("cmd", "load")]] else Policy.nothing

example :
    twoDir.reach carol =
      ([(carol, [("user", "carol")]), (acmeMembers, [("org", "acme")]),
        (initechGuests, [("org", "initech")]), (readers, [("org", "acme")]),
        (readers, [("org", "initech")])] : List (Actor × Scope)) ∧
    (twoDir.pinnedEntity kinds twoOwned carol issue).grants =
      ([[("cmd", "load"), ("@org_id", "acme")], [("cmd", "load"), ("@org_id", "initech")]] :
        Permission) ∧
    (twoDir.pinnedMessage twoOwned carol).grants =
      ([[("cmd", "load"), ("$org", "acme")], [("cmd", "load"), ("$org", "initech")]] :
        Permission) := by decide +kernel

/-! ## Each condition is needed -/

def orgWritten : Query := queryOf [("$org", "acme"), ("$user", "alice")]
def statesOrg : Query := queryOf [("@org_id", "acme")]

example : ¬ kinds.StatesNoField issue statesOrg := by decide

-- Dropping `PlacedChosen`, `Placed`, or `StatesNoField` causes pinned and context checks to diverge.
example :
    ¬ kinds.PlacedChosen (dir.completed [("org", "acme"), ("duty", "acme-on-call")]) (queryOf []) ∧
    dir.AllowsEntityIn kinds forAlice alice [("org", "acme"), ("duty", "acme-on-call")]
      issue removing (queryOf []) websiteIssue ∧
    ¬ (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity removing (queryOf [])
      websiteIssue ∧
    ¬ kinds.Placed (dir.completedFor alice []) orgWritten ∧
    ¬ dir.AllowsMessageIn kinds forAlice alice [] reporting orgWritten ∧
    kinds.Repeats (sentFor alice []) reporting ∧
    (dir.pinnedMessage forAlice alice).AllowsMessage reporting orgWritten ∧
    ¬ dir.AllowsEntityIn kinds forAlice alice [] issue reporting statesOrg initechIssue ∧
    kinds.Within (dir.withinContext []) issue initechIssue ∧
    (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity reporting statesOrg
      initechIssue := by decide +kernel

-- Dropping `NoStarId` via a hand-built directory diverges; `ofRecords` rejects `*` as no actor.
def starUser : Actor := ⟨"user", "*"⟩
def starDir : Directory :=
  { scope := fun actor =>
      if actor = starUser then some [("user", "*")]
      else if actor = bob then some [("user", "bob")] else none,
    memberships := [] }
def starStored (actor : Actor) : Option StoredPolicy :=
  if actor = starUser then some [([[("cmd", "load")]], [])] else none
def starOwned : Actor → Policy := Policy.ownedByIn kinds starStored starUser.id
def bobProfile : Query := queryOf [("@user_id", "bob")]
def starFacts : Query :=
  queryOf (requestFacts (kinds.placeValues (starDir.completedFor starUser [("user", "bob")])) [])

def starRecords (actor : Actor) : Option (List (String × Value)) :=
  ([(starUser, []), (bob, [])] : List (Actor × List (String × Value))).lookup actor
def recordsDir : Directory := Directory.ofRecords kinds starRecords []

example : ¬ starDir.StarFree := fun hfree => (hfree starUser [("user", "*")] rfl).1 rfl
example : recordsDir.NoStarId starUser := Directory.noStarId_ofRecords
example : ¬ recordsDir.AllowsEntityIn kinds starOwned starUser [("user", "bob")] profile
    loading starFacts bobProfile :=
  Directory.starFree_ofRecords.not_allowsEntityIn_of_user_star rfl

example :
    recordsDir.scope starUser = none ∧
    recordsDir.scope bob = some ([("user", "bob")] : Scope) ∧
    recordsDir.reach starUser = [] := by decide

example :
    ¬ starDir.NoStarId starUser ∧
    (starDir.pinnedEntity kinds starOwned starUser profile).grants =
      ([[("cmd", "load"), ("@user_id", "*")]] : Permission) ∧
    kinds.PlacedChosen (starDir.completed [("user", "bob")]) starFacts ∧
    kinds.StatesNoField profile starFacts ∧
    ¬ starDir.AllowsEntityIn kinds starOwned starUser [("user", "bob")] profile loading
      starFacts bobProfile ∧
    kinds.Within (starDir.withinContext [("user", "bob")]) profile bobProfile ∧
    (starDir.pinnedEntity kinds starOwned starUser profile).AllowsEntity loading starFacts
      bobProfile ∧
    ¬ starDir.AllowsEntityPinned kinds starOwned starUser [("user", "bob")] profile
      loading starFacts bobProfile ∧
    (recordsDir.pinnedEntity kinds starOwned starUser profile).grants = [] ∧
    ¬ (recordsDir.pinnedEntity kinds starOwned starUser profile).AllowsEntity loading
      starFacts bobProfile ∧
    ¬ recordsDir.AllowsEntityPinned kinds starOwned starUser [("user", "bob")] profile
      loading starFacts bobProfile := by decide +kernel

-- Dropping `NamesKinds` via a hand-built directory with undeclared kind `team`.
def teamLead : Actor := ⟨"role", "team-lead"⟩
def handDir : Directory :=
  { scope := fun actor =>
      if actor = carol then some [("user", "carol")]
      else if actor = teamLead then some [("team", "t1")] else none,
    memberships := [(carol, teamLead)] }
def teamOwned (actor : Actor) : Policy :=
  if actor = teamLead then .grant [[("cmd", "load")]] else Policy.nothing
def teamFacts : Query :=
  queryOf (requestFacts (kinds.placeValues (handDir.completedFor carol []) ++
    ([("team", "t1")] : List (String × Value))) [])

example :
    ¬ handDir.NamesKinds kinds carol ∧
    kinds.Placed (handDir.completedFor carol []) teamFacts ∧
    ¬ handDir.AllowsMessageIn kinds teamOwned carol [] loading teamFacts ∧
    kinds.Repeats (sentFor carol []) loading ∧
    (handDir.pinnedMessage teamOwned carol).AllowsMessage loading teamFacts ∧
    ¬ handDir.AllowsMessagePinned kinds teamOwned carol [] loading teamFacts := by decide +kernel

/-! ## No stored pattern tests the context -/

def storedBad (actor : Actor) : Option StoredPolicy :=
  if actor = acmeMembers then some [([[("cmd", "load"), ("$project", "website")]], [])]
  else stored actor
def onlyNamed : Policy := .grant [[("cmd", "load"), ("$project", "website")]]
def unlessApi : Policy := (Policy.grant [[("cmd", "report")]]).excluding [[("$project", "api")]]

example :
    (∀ actor ∈ [alice, bob, acmeMembers, websiteDevelopers, acmeOnCall, initechGuests, admins],
      (forAlice actor).NamesNoKind kinds) ∧
    Policy.defineIn kinds (.grant [[("cmd", "load"), ("$project", "website")]]) =
      .error (.kind "project") ∧
    Policy.defineIn kinds (.grant [[("cmd", "load"), ("$local", true)]]) =
      .ok (.grant [[("cmd", "load"), ("$local", true)]]) ∧
    Policy.ownedByIn kinds storedBad "alice" acmeMembers = Policy.nothing ∧
    Policy.ownedByIn kinds storedBad "alice" websiteDevelopers = forAlice websiteDevelopers ∧
    ¬ onlyNamed.AllowsEntity loading (facts alice [("org", "acme")]) websiteIssue ∧
    onlyNamed.AllowsEntity loading (facts alice [("org", "acme"), ("project", "website")])
      websiteIssue ∧
    ¬ unlessApi.AllowsMessage reporting (facts alice [("project", "api")]) ∧
    unlessApi.AllowsMessage reporting (facts alice [("org", "acme")]) := by decide

example :
    (dir.pinnedMessage forAlice alice).Definable ∧
    ¬ (dir.pinnedMessage forAlice alice).NamesNoKind kinds := by decide +kernel

end SenecaAccess.PinnedExamples
