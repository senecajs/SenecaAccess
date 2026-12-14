import SenecaAccess.Pinned
import SenecaAccess.ContextExamples

/-!
# Worked examples: the pinned policy

The organisations, projects, roles and users of
`SenecaAccess/ContextExamples.lean`, with each policy pinned to the scope
that its actor is held in. The build checks every example, so it fails if
any of them is false. Most are proofs by `decide` or by `decide +kernel`,
and a few apply a theorem.
-/

namespace SenecaAccess.PinnedExamples

open Patrun ContextExamples

/-! ## The pins of a scope -/

/-- The configuration of the examples is well named. -/
example : kinds.WellNamed := by decide

/-- For an issue, the scope of a role of a project is pinned on the two
fields by which an issue carries its organisation and its project. -/
example : kinds.pinsEntity issue [("org", "acme"), ("project", "website")] =
    (some [("@org_id", "acme"), ("@project_id", "website")] : Option Pattern) := by decide

/-- The settings of an organisation carry no project, so that scope has no
pins for them. -/
example : kinds.pinsEntity settings [("org", "acme"), ("project", "website")] = none := by
  decide

/-- The record of a project carries the kind `project` by its own id, so
the kind is pinned on `id`. -/
example : kinds.pinsEntity projectRecord [("org", "acme"), ("project", "website")] =
    (some [("@org_id", "acme"), ("@id", "website")] : Option Pattern) := by decide

/-- A chosen kind is pinned on the system value with its name. -/
example : kinds.pinsEntity issue [("org", "acme"), ("duty", "acme-on-call")] =
    (some [("@org_id", "acme"), ("$duty", "acme-on-call")] : Option Pattern) := by decide

/-- A user's own scope is pinned for a profile, which carries its user, and
has no pins for an issue, which does not. -/
example : kinds.pinsEntity profile [("user", "alice")] =
    (some [("@user_id", "alice")] : Option Pattern) := by decide
example : kinds.pinsEntity issue [("user", "alice")] = none := by decide

/-- For a message that names no entity, each kind of the scope is pinned on
the system value with its name. -/
example : pinsMessage [("org", "acme"), ("project", "website")] =
    ([("$org", "acme"), ("$project", "website")] : Pattern) := by decide

/-! ## A policy with the ids of a scope -/

/-- The policy of the developers of the project `website` grants a save. As
it is pinned for an issue, it grants the save of an issue of that project
in that organisation. -/
example : ((forAlice websiteDevelopers).pinnedEntity kinds issue
    [("org", "acme"), ("project", "website")]).grants =
    ([[("cmd", "save"), ("@org_id", "acme"), ("@project_id", "website")]] : Permission) := by
  decide

/-- For the settings of an organisation it grants nothing. -/
example : ((forAlice websiteDevelopers).pinnedEntity kinds settings
    [("org", "acme"), ("project", "website")]).grants = [] := by decide

/-- As it is pinned for a message, it grants the save where the system
values give that organisation and that project. -/
example : ((forAlice websiteDevelopers).pinnedMessage
    [("org", "acme"), ("project", "website")]).grants =
    ([[("cmd", "save"), ("$org", "acme"), ("$project", "website")]] : Permission) := by decide

/-- A granted pattern may name a field that is also pinned. Where its value
agrees with the pin, nothing is added. -/
example : ((Policy.grant [[("cmd", "load"), ("@org_id", "acme")]]).pinnedEntity kinds issue
    [("org", "acme")]).grants = ([[("cmd", "load"), ("@org_id", "acme")]] : Permission) := by
  decide

/-- Where its value differs from the pin, the pattern is left out. -/
example : ((Policy.grant [[("cmd", "load"), ("@org_id", "initech")]]).pinnedEntity kinds issue
    [("org", "acme")]).grants = [] := by decide

/-- Where the pattern asks only that the field has a value, the pin takes
the place of the star. -/
example : ((Policy.grant [[("cmd", "load"), ("@org_id", star)]]).pinnedEntity kinds issue
    [("org", "acme")]).grants = ([[("cmd", "load"), ("@org_id", "acme")]] : Permission) := by
  decide

/-- A policy that grants a load, and excludes the project `api`. -/
def notApi : Policy := (Policy.grant [[("cmd", "load")]]).excluding [[("@project_id", "api")]]

/-- An exclusion gains no pin. -/
example : (notApi.pinnedEntity kinds issue [("org", "acme")]).grants =
    ([[("cmd", "load"), ("@org_id", "acme")]] : Permission) := by decide
example : (notApi.pinnedEntity kinds issue [("org", "acme")]).exclusions =
    ([[("@project_id", "api")]] : Permission) := by decide

/-- The pinned policy can be defined, as the policy can. -/
example : (notApi.pinnedEntity kinds issue [("org", "acme")]).Definable := by decide

/-! ## The pinned policy of a reach -/

/-- What the pinned policy of alice's reach grants for an issue. The role
of each organisation is pinned to its organisation, the developers to their
project, and the duty to its organisation and to the duty. Her own policy
is left out: an issue carries no user. -/
example : (dir.pinnedEntity kinds forAlice alice issue).grants =
    ([[("cmd", "load"), ("@org_id", "acme")],
      [("cmd", "report"), ("@org_id", "acme")],
      [("cmd", "save"), ("@org_id", "acme"), ("@project_id", "website")],
      [("cmd", "remove"), ("@org_id", "acme"), ("$duty", "acme-on-call")],
      [("cmd", "load"), ("@org_id", "initech")]] : Permission) := by decide +kernel

/-- For a profile, only her own policy is left, pinned to her. -/
example : (dir.pinnedEntity kinds forAlice alice profile).grants =
    ([[("cmd", "load"), ("@user_id", "alice")],
      [("cmd", "save"), ("@user_id", "alice")],
      [("cmd", "greet"), ("@user_id", "alice")]] : Permission) := by decide +kernel

/-- Bob is a site administrator, and that group is held in the empty scope.
Its policy gains no pin. -/
example : (dir.pinnedEntity kinds forBob bob issue).grants =
    ([[("cmd", "load"), ("@org_id", "initech")], [("cmd", "load")]] : Permission) := by
  decide +kernel

/-- What the pinned policy of alice's reach grants for a message that names
no entity. -/
example : (dir.pinnedMessage forAlice alice).grants =
    ([[("cmd", "load"), ("$user", "alice")],
      [("cmd", "save"), ("$user", "alice")],
      [("cmd", "greet"), ("$user", "alice")],
      [("cmd", "load"), ("$org", "acme")],
      [("cmd", "report"), ("$org", "acme")],
      [("cmd", "save"), ("$org", "acme"), ("$project", "website")],
      [("cmd", "remove"), ("$org", "acme"), ("$duty", "acme-on-call")],
      [("cmd", "load"), ("$org", "initech")]] : Permission) := by decide +kernel

/-- Both can be defined. -/
example : (dir.pinnedEntity kinds forAlice alice issue).Definable := by decide +kernel
example : (dir.pinnedMessage forAlice alice).Definable := by decide +kernel

/-! ## Where a request is, as the core writes it -/

/-- The system values that the core writes for a request of alice in a
context that names the project `website`: the project, the organisation
that it lies in, and alice, as the context names no user. -/
example : kinds.placeValues (dir.completedFor alice [("project", "website")]) =
    ([("project", "website"), ("org", "acme"), ("user", "alice")] : Scope) := by decide

/-- In a context that names another user, that user is written. -/
example : kinds.placeValues (dir.completedFor alice [("user", "bob")]) =
    ([("user", "bob")] : Scope) := by decide

/-- A name that is not the name of a kind writes no system value, whatever
the context holds. -/
example : kinds.placeValues [("admin", "yes"), ("org", "acme")] =
    ([("org", "acme")] : Scope) := by decide

/-- The facts that the core writes for a request of a user, in a context:
the system values of the kinds, and nothing else. -/
def facts (user : Actor) (context : Scope) : Query :=
  queryOf (requestFacts (kinds.placeValues (dir.completedFor user context) ++ []) [])

/-- They say where a message of the user is. -/
theorem placed (user : Actor) (context : Scope) :
    kinds.Placed (dir.completedFor user context) (facts user context) :=
  Kinds.placed_requestFacts fun _ hmem => absurd hmem List.not_mem_nil

/-- They say which chosen kinds the context gives, so they serve a request
on an entity as well. The kind `user` is not a chosen kind here. -/
theorem placedChosen (user : Actor) (context : Scope) :
    kinds.PlacedChosen (dir.completed context) (facts user context) :=
  Directory.placedChosen_of_placed_completedFor (by decide) (placed user context)

/-- In the context of the organisation `acme`, the facts for alice give the
organisation and alice, and no project. -/
example : facts alice [("org", "acme")] "$org" = some "acme" := by decide
example : facts alice [("org", "acme")] "$user" = some "alice" := by decide
example : facts alice [("org", "acme")] "$project" = none := by decide

/-! ## The rule as one policy -/

/-- No scope that an actor of alice's reach is held in gives a kind the id
`*`. -/
theorem noStar : ∀ actor scope, Directory.HeldIn dir alice actor scope →
    ∀ pair ∈ scope, pair.2 ≠ star := by
  intro actor scope hheld
  have hall : ∀ held ∈ dir.reach alice, ∀ pair ∈ held.2, pair.2 ≠ star := by decide +kernel
  exact hall (actor, scope) (Directory.mem_reach.mpr hheld)

/-- **In every context, and for every issue, the rule is what the entity
check answers for the pinned policy of alice's reach**, beside "within". -/
example (context : Scope) (message entity : Query) :
    dir.AllowsEntityIn kinds forAlice alice context issue message (facts alice context)
        entity ↔
      kinds.Within (dir.withinContext context) issue entity ∧
        (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity message
          (facts alice context) entity :=
  Directory.allowsEntityIn_iff_pinnedEntity (placedChosen alice context)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar

/-- **In every context, and for every message that names no entity, the
rule is what the message check answers for the pinned policy of alice's
reach**, beside the condition on the message's own ids. -/
example (context : Scope) (message : Query) :
    dir.AllowsMessageIn kinds forAlice alice context message (facts alice context) ↔
      kinds.Repeats (dir.completedFor alice context) message ∧
        (dir.pinnedMessage forAlice alice).AllowsMessage message (facts alice context) :=
  Directory.allowsMessageIn_iff_pinnedMessage (placed alice context)
    (fun _ _ hheld => Directory.names_of_heldIn_ofRecords hheld) noStar

/-- The pinned policy lets alice save an issue of the project `website`,
and not an issue of the project `api`. -/
example : (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity saving
    (facts alice [("org", "acme")]) websiteIssue := by decide +kernel
example : ¬ (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity saving
    (facts alice [("org", "acme")]) apiIssue := by decide +kernel

/-- It lets her remove an issue only where the context names the duty. -/
example : (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity removing
    (facts alice [("org", "acme"), ("duty", "acme-on-call")]) websiteIssue := by decide +kernel
example : ¬ (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity removing
    (facts alice [("org", "acme")]) websiteIssue := by decide +kernel

/-- A list in the context of `acme`: what the pinned policy shows, of the
issues that are within the context. The pinned policy also shows the issue
of `initech`, which alice may load as a guest, and "within" leaves it
out. -/
example : ids ((dir.pinnedEntity kinds forAlice alice issue).visible loading
    (facts alice [("org", "acme")]) [websiteIssue, apiIssue, initechIssue]) =
    ([some "i1", some "i2", some "i3"] : List (Option Value)) := by decide +kernel
example : ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading
    (facts alice [("org", "acme")]) [websiteIssue, apiIssue, initechIssue]) =
    ([some "i1", some "i2"] : List (Option Value)) := by decide +kernel

/-! ## No stored pattern tests the context -/

/-- No stored policy of the examples names a system value of a kind. -/
example : ∀ actor ∈ [alice, bob, acmeMembers, websiteDevelopers, acmeOnCall, initechGuests,
    admins], (forAlice actor).NamesNoKind kinds := by decide

/-- A policy that names the system value of the kind `project` is refused
when it is defined. -/
example : Policy.defineIn kinds (.grant [[("cmd", "load"), ("$project", "website")]]) =
    .error (.kind "project") := by decide

/-- A policy that names another system value is defined. -/
example : Policy.defineIn kinds (.grant [[("cmd", "load"), ("$local", true)]]) =
    .ok (.grant [[("cmd", "load"), ("$local", true)]]) := by decide

/-- The actor of a stored policy that names such a value owns the policy
that grants nothing. -/
def storedBad (actor : Actor) : Option StoredPolicy :=
  if actor = acmeMembers then some [([[("cmd", "load"), ("$project", "website")]], [])]
  else stored actor
example : Policy.ownedByIn kinds storedBad "alice" acmeMembers = Policy.nothing := by decide
example : Policy.ownedByIn kinds storedBad "alice" websiteDevelopers =
    forAlice websiteDevelopers := by decide

/-- Why such a pattern is refused. A grant on the system value of the kind
`project` would hold only where the context names the project, so naming
one more kind would allow what was refused. -/
def onlyNamed : Policy := .grant [[("cmd", "load"), ("$project", "website")]]
example : ¬ onlyNamed.AllowsEntity loading (facts alice [("org", "acme")]) websiteIssue := by
  decide
example : onlyNamed.AllowsEntity loading (facts alice [("org", "acme"), ("project", "website")])
    websiteIssue := by decide

/-- And an exclusion on it would be escaped, for a message, by a context
that names no project. -/
def unlessApi : Policy := (Policy.grant [[("cmd", "report")]]).excluding [[("$project", "api")]]
example : ¬ unlessApi.AllowsMessage reporting (facts alice [("project", "api")]) := by
  decide
example : unlessApi.AllowsMessage reporting (facts alice [("org", "acme")]) := by
  decide

end SenecaAccess.PinnedExamples
