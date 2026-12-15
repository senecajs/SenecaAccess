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

/-- No scope of alice's reach gives a kind the id `*`, and each names only
kinds of the configuration. Both are computed from the reach. -/
example : dir.NoStarId alice := by decide +kernel
example : dir.NamesKinds kinds alice := by decide +kernel

/-- The first, in the words in which the theorems ask it. -/
theorem noStar : ∀ actor scope, Directory.HeldIn dir alice actor scope →
    ∀ pair ∈ scope, pair.2 ≠ star :=
  Directory.noStarId_iff.mp (by decide +kernel)

/-- The facts that the core writes state no ownership field of an issue. -/
example : kinds.StatesNoField issue (facts alice [("org", "acme")]) := by decide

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

/-- **In every context, and for every operation on an issue, the rule is
what the check of the operation answers for the pinned policy of alice's
reach**, beside "within" for each entity of the operation. -/
example (context : Scope) (message : Query) (operation : EntityOperation) :
    dir.AllowsOperationIn kinds forAlice alice context issue message (facts alice context)
        operation ↔
      kinds.WithinOperation (dir.withinContext context) issue operation ∧
        (dir.pinnedEntity kinds forAlice alice issue).AllowsOperation message
          (facts alice context) operation :=
  Directory.allowsOperationIn_iff_pinnedEntity (placedChosen alice context)
    (Kinds.statesNoField_requestFacts (by decide) _ _) noStar

/-- **With its guard, the pinned policy answers as the rule does**: for
every user, whatever ids the user's reach holds, in every context, for
every issue and for every message that names no entity. The policies are
those that are built from the stored policies. -/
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

/-- The pinned policy of a reach can be defined for those policies, for
every user and whatever is stored. -/
example (user : Actor) (stored : Actor → Option StoredPolicy) :
    (dir.pinnedEntity kinds (Policy.ownedByIn kinds stored user.id) user issue).Definable :=
  Directory.definable_pinnedEntity_ownedByIn (by decide)
example (user : Actor) (stored : Actor → Option StoredPolicy) :
    (dir.pinnedMessage (Policy.ownedByIn kinds stored user.id) user).Definable :=
  Directory.definable_pinnedMessage_ownedByIn (by decide) Directory.namesKinds_ofRecords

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

/-- An update is checked at both ends. The pinned policy lets alice change
an issue of the project `website`, and not move it to the project `api`. -/
def retitled := queryOf
  [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"), ("@title", "Fixed")]
def moved := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "api")]
example : (dir.pinnedEntity kinds forAlice alice issue).AllowsOperation saving
    (facts alice [("org", "acme")]) (.update websiteIssue retitled) := by decide +kernel
example : ¬ (dir.pinnedEntity kinds forAlice alice issue).AllowsOperation saving
    (facts alice [("org", "acme")]) (.update websiteIssue moved) := by decide +kernel

/-! ## An actor that is held in two scopes -/

def carol : Actor := ⟨"user", "carol"⟩
def readers : Actor := ⟨"group", "readers"⟩

/-- Carol is a member of a role of `acme` and of a role of `initech`, and
each role is a member of the group of readers, which has no scope of its
own. -/
def twoRecords (actor : Actor) : Option (List (String × Value)) :=
  ([(carol, []), (acmeMembers, [("org_id", "acme")]), (initechGuests, [("org_id", "initech")]),
    (readers, [])] : List (Actor × List (String × Value))).lookup actor
def twoDir : Directory := Directory.ofRecords kinds twoRecords
  [(carol, acmeMembers), (carol, initechGuests), (acmeMembers, readers), (initechGuests, readers)]

/-- Only the group owns a policy, and it grants a load. -/
def twoOwned (actor : Actor) : Policy :=
  if actor = readers then .grant [[("cmd", "load")]] else Policy.nothing

/-- The group is held in two scopes, one by each path. -/
example : twoDir.reach carol =
    ([(carol, [("user", "carol")]), (acmeMembers, [("org", "acme")]),
      (initechGuests, [("org", "initech")]), (readers, [("org", "acme")]),
      (readers, [("org", "initech")])] : List (Actor × Scope)) := by decide +kernel

/-- So its policy is pinned twice, once for each scope. -/
example : (twoDir.pinnedEntity kinds twoOwned carol issue).grants =
    ([[("cmd", "load"), ("@org_id", "acme")], [("cmd", "load"), ("@org_id", "initech")]] :
      Permission) := by decide +kernel
example : (twoDir.pinnedMessage twoOwned carol).grants =
    ([[("cmd", "load"), ("$org", "acme")], [("cmd", "load"), ("$org", "initech")]] :
      Permission) := by decide +kernel

/-! ## Each condition is needed

Each example here drops one condition of the theorems on the rule as one
policy, and the pinned policy then answers otherwise than the rule. -/

/-- **The system values of the chosen kinds.** The context names the duty,
and no system value is written. The rule allows the remove, and the pinned
policy refuses it. -/
example : ¬ kinds.PlacedChosen (dir.completed [("org", "acme"), ("duty", "acme-on-call")])
    (queryOf []) := by decide +kernel
example : dir.AllowsEntityIn kinds forAlice alice [("org", "acme"), ("duty", "acme-on-call")]
    issue removing (queryOf []) websiteIssue := by decide +kernel
example : ¬ (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity removing (queryOf [])
    websiteIssue := by decide +kernel

/-- **The system values, for a message.** `$org` is written, and the
context names no organisation. The rule refuses the report, and the pinned
policy allows it. -/
def orgWritten : Query := queryOf [("$org", "acme"), ("$user", "alice")]
example : ¬ kinds.Placed (dir.completedFor alice []) orgWritten := by decide +kernel
example : ¬ dir.AllowsMessageIn kinds forAlice alice [] reporting orgWritten := by
  decide +kernel
example : kinds.Repeats (dir.completedFor alice []) reporting ∧
    (dir.pinnedMessage forAlice alice).AllowsMessage reporting orgWritten := by decide +kernel

/-- **No ownership field among the facts.** The facts about the request
state `@org_id`. The entity check reads it in place of the entity's own. So
the pinned policy allows a report on an issue of `initech`, by the policy
of the members of `acme`, and the rule refuses it. -/
def statesOrg : Query := queryOf [("@org_id", "acme")]
example : ¬ kinds.StatesNoField issue statesOrg := by decide
example : ¬ dir.AllowsEntityIn kinds forAlice alice [] issue reporting statesOrg
    initechIssue := by decide +kernel
example : kinds.Within (dir.withinContext []) issue initechIssue ∧
    (dir.pinnedEntity kinds forAlice alice issue).AllowsEntity reporting statesOrg
      initechIssue := by decide +kernel

/-- **No id `*`.** A directory that is written by hand gives a record to a
user whose own id is the text `*`. No directory that is read from records
does (statement 56 of `sketch/access-resolution/plan.md`, section 1). The
user's own scope gives the kind `user` that id, and the pin on it is read
as the star. The policy of the user leaves no value open. -/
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

/-- What the core writes for the user, in the context that names bob. -/
def starFacts : Query :=
  queryOf (requestFacts (kinds.placeValues (starDir.completedFor starUser [("user", "bob")])) [])

example : ¬ starDir.StarFree := fun hfree => (hfree starUser [("user", "*")] rfl).1 rfl
example : ¬ starDir.NoStarId starUser := by decide +kernel
example : (starDir.pinnedEntity kinds starOwned starUser profile).grants =
    ([[("cmd", "load"), ("@user_id", "*")]] : Permission) := by decide +kernel

/-- The rule refuses the load of bob's profile, and the pinned policy
allows it. The other conditions hold. -/
example : kinds.PlacedChosen (starDir.completed [("user", "bob")]) starFacts := by
  decide +kernel
example : kinds.StatesNoField profile starFacts := by decide +kernel
example : ¬ starDir.AllowsEntityIn kinds starOwned starUser [("user", "bob")] profile loading
    starFacts bobProfile := by decide +kernel
example : kinds.Within (starDir.withinContext [("user", "bob")]) profile bobProfile ∧
    (starDir.pinnedEntity kinds starOwned starUser profile).AllowsEntity loading starFacts
      bobProfile := by decide +kernel

/-- With its guard the pinned policy is not used for that user, and the
answer is the rule's. -/
example : ¬ starDir.AllowsEntityPinned kinds starOwned starUser [("user", "bob")] profile
    loading starFacts bobProfile := by decide +kernel

/-- **Read from records, that user is no actor.** The same two users, each
with a record, in a directory that is read from the records. The user whose
id is the text `*` counts as having no record. Its reach is empty, the
condition holds, and its pinned policy grants nothing. -/
def starRecords (actor : Actor) : Option (List (String × Value)) :=
  ([(starUser, []), (bob, [])] : List (Actor × List (String × Value))).lookup actor
def recordsDir : Directory := Directory.ofRecords kinds starRecords []

example : recordsDir.scope starUser = none := by decide
example : recordsDir.scope bob = some ([("user", "bob")] : Scope) := by decide
example : recordsDir.reach starUser = [] := by decide
example : recordsDir.NoStarId starUser := Directory.noStarId_ofRecords
example : (recordsDir.pinnedEntity kinds starOwned starUser profile).grants = [] := by
  decide +kernel

/-- The rule refuses the load, and so does the pinned policy, with its
guard and without it. -/
example : ¬ recordsDir.AllowsEntityIn kinds starOwned starUser [("user", "bob")] profile
    loading starFacts bobProfile :=
  Directory.starFree_ofRecords.not_allowsEntityIn_of_user_star rfl
example : ¬ (recordsDir.pinnedEntity kinds starOwned starUser profile).AllowsEntity loading
    starFacts bobProfile := by decide +kernel
example : ¬ recordsDir.AllowsEntityPinned kinds starOwned starUser [("user", "bob")] profile
    loading starFacts bobProfile := by decide +kernel

/-- **Scopes that name only kinds.** A directory that is written by hand
holds a role in a scope that names `team`, which is no kind. The core fills
a system value of that name. The rule refuses the load, since nothing gives
a kind that the configuration does not name, and the pinned policy allows
it. -/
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

example : ¬ handDir.NamesKinds kinds carol := by decide +kernel
example : kinds.Placed (handDir.completedFor carol []) teamFacts := by decide +kernel
example : ¬ handDir.AllowsMessageIn kinds teamOwned carol [] loading teamFacts := by
  decide +kernel
example : kinds.Repeats (handDir.completedFor carol []) loading ∧
    (handDir.pinnedMessage teamOwned carol).AllowsMessage loading teamFacts := by decide +kernel

/-- With its guard the pinned policy is not used there either. -/
example : ¬ handDir.AllowsMessagePinned kinds teamOwned carol [] loading teamFacts := by
  decide +kernel

/-! ## No stored pattern tests the context -/

/-- No stored policy of the examples names a system value of a kind. -/
example : ∀ actor ∈ [alice, bob, acmeMembers, websiteDevelopers, acmeOnCall, initechGuests,
    admins], (forAlice actor).NamesNoKind kinds := by decide

/-- A policy that names the system value of the kind `project` is refused
when it is defined. -/
example : Policy.defineIn kinds (.grant [[("cmd", "load"), ("$project", "website")]]) =
    .error (.kind "project") := by decide

/-- A pinned policy names such values by construction. It can be defined,
and it is never put to that refusal, which is of a policy before any
pin. -/
example : (dir.pinnedMessage forAlice alice).Definable := by decide +kernel
example : ¬ (dir.pinnedMessage forAlice alice).NamesNoKind kinds := by decide +kernel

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
