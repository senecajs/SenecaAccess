import SenecaAccess.Bounds
import SenecaAccess.ContextExamples

/-!
# Worked examples: bounds, the guard list and the system's own messages

Uses the configuration of `SenecaAccess.ContextExamples` with place, user, staff,
and credential bounds, guard lists, and system/outside requests.
-/

namespace SenecaAccess.BoundsExamples

open Patrun ContextExamples

/-! ## The bounds, and who asks -/

/-- A bound that grants every load, and nothing else. -/
def loadsOnly : Policy := .grant [[("cmd", "load")]]

/-- A bound that grants everything but a save and a remove. -/
def noWrites : Policy := .excluding (.grant [[]]) [[("cmd", "save")], [("cmd", "remove")]]

/-- A bound that grants everything but the report. -/
def noReport : Policy := .excluding (.grant [[]]) [[("cmd", "report")]]

/-- Bounds named by records: `website` is frozen, `acme` has no report, bob may only load. -/
def bound (actor : Actor) : Option Policy :=
  ([(website, noWrites), (acme, noReport), (bob, loadsOnly)] :
    List (Actor × Policy)).lookup actor

/-- The bounds above, no guard list, and a load-only system policy. -/
def limits : Limits := { bound := bound, system := loadsOnly }

/-- No bound and no guard list. -/
def noLimits : Limits := {}

/-- Alice and bob, each with their own credential. -/
def asAlice : Identification := { user := alice }
def asBob : Identification := { user := bob }

/-- The settings of `initech`, bob's profile, and a second issue of `website`. -/
def initechSettings := queryOf [("@org_id", "initech")]
def bobProfile := queryOf [("@user_id", "bob")]
def secondIssue := queryOf [("@id", "i4"), ("@org_id", "acme"), ("@project_id", "website")]

private abbrev mayEntity (owned : Actor → Policy) (lim : Limits) (who : Identification)
    (ctx : Scope) (kind : EntityKind) (msg entity : Query) : Prop :=
  dir.AllowsEntityBounded kinds owned lim who ctx kind msg facts entity

private abbrev mayOp (owned : Actor → Policy) (lim : Limits) (who : Identification)
    (ctx : Scope) (kind : EntityKind) (msg : Query) (op : EntityOperation) : Prop :=
  dir.AllowsOperationBounded kinds owned lim who ctx kind msg facts op

private abbrev mayMsg (owned : Actor → Policy) (lim : Limits) (who : Identification)
    (ctx : Scope) (msg : Query) : Prop :=
  dir.AllowsMessageBounded kinds owned lim who ctx msg facts

/-! ## The bound of a place -/

example :
    kinds.places issue websiteIssue = [acme, website] ∧
    kinds.places profile aliceProfile = [] ∧
    (dir.entityBounds kinds limits asAlice [] issue websiteIssue).length = 2 := by decide

-- A freeze on `website` refuses saves regardless of context, leaves loads and `api` alone.
example :
    dir.AllowsEntityIn kinds forAlice alice [] issue saving facts websiteIssue ∧
    ¬ mayEntity forAlice limits asAlice [] issue saving websiteIssue ∧
    mayEntity forAlice limits asAlice [] issue loading websiteIssue ∧
    ¬ mayEntity forAlice limits asAlice [("org", "acme"), ("project", "website")]
      issue saving websiteIssue ∧
    mayEntity forAlice limits asAlice [] issue loading apiIssue := by decide +kernel

/-- A policy for `admins` that grants remove. -/
def removers (actor : Actor) : Policy :=
  if actor = admins then .grant [[("cmd", "remove")]] else Policy.nothing

/-- The freeze on `website` alone. -/
def frozen : Limits := { bound := fun actor => if actor = website then some noWrites else none }

-- A place bound binds global administrators too.
example :
    dir.AllowsEntityIn kinds removers bob [] issue removing facts websiteIssue ∧
    ¬ mayEntity removers frozen asBob [] issue removing websiteIssue := by decide +kernel

-- A place with no record refuses even under `noLimits`; with records, `noLimits` matches the rule.
example :
    dir.AllowsEntityIn kinds forAlice alice [] issue loading facts initechIssue ∧
    mayEntity forAlice noLimits asAlice [] issue saving websiteIssue := by decide +kernel

example : ¬ mayEntity forAlice noLimits asAlice [] issue loading initechIssue :=
  Directory.not_allowsEntityBounded_of_no_record (place := ⟨"project", "intranet"⟩)
    (by decide) (by decide)

/-! ### The bound of every place that an entity names, and of each above -/

/-- A policy for `admins` that grants everything. -/
def administrators (actor : Actor) : Policy :=
  if actor = admins then .grant [[]] else Policy.nothing

/-- An issue of the project `scratch`. -/
def scratchIssue := queryOf [("@id", "s1"), ("@org_id", "acme"), ("@project_id", "scratch")]

/-- The project `scratch` is shut: its bound grants nothing. -/
def scratchShut : Limits :=
  { bound := fun actor => if actor = scratch then some Policy.nothing else none }

-- A named place's bound applies even when the entity lies outside the place's scope.
example :
    kinds.places issue scratchIssue = [acme, scratch] ∧
    dir.entityPlaces kinds issue scratchIssue = [acme, scratch] ∧
    (dir.entityBounds kinds scratchShut asBob [] issue scratchIssue).length = 1 := by decide

example : ¬ mayOp administrators scratchShut asBob [] issue saving (.create scratchIssue) := by
  decide +kernel

/-- A kind of entity that carries the project and not the organisation. -/
def note : EntityKind := { carries := ["project"] }

/-- A note of the project `website`. -/
def websiteNote := queryOf [("@id", "n1"), ("@project_id", "website")]

/-- The organisation `acme` is shut, and nothing else is. -/
def acmeShut : Limits :=
  { bound := fun actor => if actor = acme then some Policy.nothing else none }

-- Bounds of places above the named places apply as well.
example :
    kinds.places note websiteNote = [website] ∧
    dir.placesAbove kinds website = [acme, website] ∧
    dir.entityPlaces kinds note websiteNote = [website, acme] := by decide

example :
    ¬ mayOp administrators acmeShut asBob [] note saving (.create websiteNote) ∧
    mayOp administrators noLimits asBob [] note saving (.create websiteNote) := by decide +kernel

/-- Both `website` and `acme` are shut. -/
def bothShut : Limits :=
  { bound := fun actor => if actor = website ∨ actor = acme then some Policy.nothing else none }

/-- An issue that names `website` and `initech`. -/
def crossedIssue :=
  queryOf [("@id", "x1"), ("@org_id", "initech"), ("@project_id", "website")]

-- Untrue ownership fields still pick up the bounds of the project and its true organisation.
example :
    dir.entityPlaces kinds issue crossedIssue = [initech, website, acme] ∧
    dir.entityPlaces kinds issue websiteIssue = [acme, website] ∧
    (dir.entityBounds kinds bothShut asBob [] issue crossedIssue).length = 2 := by decide

example :
    ¬ mayOp administrators bothShut asBob [] issue saving (.create crossedIssue) ∧
    ¬ mayOp administrators bothShut asBob [] issue saving (.create websiteIssue) := by
  decide +kernel

/-! ### The record of a new project -/

/-- The record of a new project of `acme`, and the record of `website`. -/
def newProject := queryOf [("@id", "fresh"), ("@org_id", "acme")]
def websiteRecord := queryOf [("@id", "website"), ("@org_id", "acme")]

-- Creating a new project record is refused here because its own place has no record yet.
example : kinds.places projectRecord newProject = [acme, ⟨"project", "fresh"⟩] := by decide
example :
    dir.AllowsOperationIn kinds administrators bob [] projectRecord saving facts
      (.create newProject) ∧
    ¬ mayOp administrators noLimits asBob [] projectRecord saving (.create newProject) ∧
    mayOp administrators noLimits asBob [] projectRecord saving
      (.update websiteRecord websiteRecord) := by decide +kernel

-- A plan bound on `acme` blocks `report` in `acme`'s context while allowing `greet`.
example :
    kinds.placesOf (dir.completedFor alice [("org", "acme")]) = [acme] ∧
    kinds.placesOf (dir.completedFor alice []) = [] := by decide

example :
    dir.AllowsMessageIn kinds forAlice alice [("org", "acme")] reporting facts ∧
    ¬ mayMsg forAlice limits asAlice [("org", "acme")] reporting ∧
    mayMsg forAlice limits asAlice [("org", "acme")] greeting := by decide +kernel

/-! ## The bound of a user -/

example :
    dir.AllowsEntityIn kinds forBob bob [] profile saving facts bobProfile ∧
    ¬ mayEntity forBob limits asBob [] profile saving bobProfile ∧
    mayEntity forBob limits asBob [] profile loading bobProfile ∧
    dir.AllowsMessageIn kinds forBob bob [] greeting facts ∧
    ¬ mayMsg forBob limits asBob [] greeting := by decide +kernel

/-! ## The bound of a credential -/

/-- A token for alice, scoped to `acme` and loading. -/
def token : Identification :=
  { user := alice, credential := some [([("org", "acme")], loadsOnly)] }

/-- A token for alice, scoped to `website` and loading. -/
def websiteToken : Identification :=
  { user := alice,
    credential := some [([("org", "acme"), ("project", "website")], loadsOnly)] }

example :
    mayEntity forAlice noLimits token [] issue loading websiteIssue ∧
    ¬ mayEntity forAlice noLimits token [] issue saving websiteIssue ∧
    mayEntity forAlice noLimits asAlice [] settings loading initechSettings ∧
    ¬ mayEntity forAlice noLimits token [] settings loading initechSettings ∧
    mayEntity forAlice noLimits asAlice [] profile loading aliceProfile ∧
    ¬ mayEntity forAlice noLimits token [] profile loading aliceProfile ∧
    mayEntity forAlice noLimits
      { user := alice, credential := some [([("org", "acme")], loadsOnly), ([], loadsOnly)] } []
      profile loading aliceProfile ∧
    ids (dir.visibleBounded kinds forAlice noLimits token [] issue loading facts
      [websiteIssue, apiIssue, secondIssue]) = ids [websiteIssue, apiIssue, secondIssue] ∧
    ids (dir.visibleBounded kinds forAlice noLimits websiteToken [] issue loading facts
      [websiteIssue, apiIssue, secondIssue]) = ids [websiteIssue, secondIssue] := by decide +kernel

-- Pinned and merged credential bounds agree with per-request checks.
example :
    (Directory.credentialPinnedEntity kinds issue
      [([("org", "acme")], loadsOnly)]).AllowsEntity loading facts websiteIssue ∧
    ¬ (Directory.credentialPinnedEntity kinds issue
      [([("org", "acme")], loadsOnly)]).AllowsEntity saving facts websiteIssue ∧
    ¬ (Directory.credentialPinnedEntity kinds settings
      [([("org", "acme")], loadsOnly)]).AllowsEntity loading facts initechSettings ∧
    (Directory.credentialPinnedMessage
      [([], .excluding (.grant [[]]) [[("cmd", "greet")]])]).AllowsMessage reporting facts ∧
    ¬ (Directory.credentialPinnedMessage
      [([], .excluding (.grant [[]]) [[("cmd", "greet")]])]).AllowsMessage greeting facts := by
  decide

-- An empty credential bound refuses everything.
example : ¬ mayEntity forAlice noLimits { user := alice, credential := some [] } []
    issue loading websiteIssue :=
  Directory.not_allowsEntityBounded_of_no_part rfl

/-! ### The kinds of entity that a bounded credential may not write -/

/-- An API token carries its user and is closed to writes by bounded credentials. -/
def apiToken : EntityKind := { carries := ["user"], closed := true }

/-- A new token for alice. -/
def newToken := queryOf [("@user_id", "alice")]

/-- A bounded credential whose bound grants everything. -/
def wide : Identification := { user := alice, credential := some [([], .grant [[]])] }

/-- Alice's own policy granting everything on what she owns. -/
def ownEverything (actor : Actor) : Policy :=
  if actor = alice then .grant [[]] else Policy.nothing

example :
    mayOp ownEverything noLimits asAlice [] apiToken saving (.create newToken) ∧
    mayOp ownEverything noLimits asAlice [] apiToken saving (.update newToken newToken) ∧
    mayOp ownEverything noLimits asAlice [] apiToken removing (.remove newToken) ∧
    ¬ mayOp ownEverything noLimits wide [] apiToken saving (.create newToken) ∧
    ¬ mayOp ownEverything noLimits wide [] apiToken saving (.update newToken newToken) ∧
    ¬ mayOp ownEverything noLimits wide [] apiToken removing (.remove newToken) ∧
    mayOp ownEverything noLimits wide [] apiToken loading (.load newToken) ∧
    mayOp ownEverything noLimits wide [] profile saving (.create aliceProfile) := by
  decide +kernel

/-! ## What a bounded answer shows of a record -/

/-- A bound that grants everything but the greeting. -/
def noGreeting : Policy := .excluding (.grant [[]]) [[("cmd", "greet")]]

/-- Only `acme` has the `noGreeting` bound. -/
def quiet : Limits := { bound := fun actor => if actor = acme then some noGreeting else none }

/-- Another organisation in which bob holds nothing. -/
def globex : Actor := ⟨"org", "globex"⟩

/-- The records with `website` moved into `globex`. -/
def recordsMoved (actor : Actor) : Option (List (String × Value)) :=
  if actor = globex then some []
  else if actor = website then some [("org_id", "globex")]
  else records actor

/-- Directory with `website` moved into `globex`. -/
def moved : Directory := Directory.ofRecords kinds recordsMoved memberships

/-- A token for bob, scoped to `acme` and granting everything. -/
def bobToken : Identification :=
  { user := bob, credential := some [([("org", "acme")], .grant [[]])] }

-- Both place bounds and credential bounds read the completed context.
example :
    dir.AllowsMessageIn kinds forBob bob [("project", "website")] greeting facts ∧
    ¬ mayMsg forBob quiet asBob [("project", "website")] greeting ∧
    moved.AllowsMessageIn kinds forBob bob [("project", "website")] greeting facts ∧
    moved.AllowsMessageBounded kinds forBob quiet asBob [("project", "website")] greeting facts ∧
    mayMsg forBob noLimits bobToken [("project", "website")] greeting ∧
    ¬ moved.AllowsMessageBounded kinds forBob noLimits bobToken [("project", "website")]
      greeting facts := by decide +kernel

/-! ## Staff who act as a user -/

/-- Bob acts as alice with a session bound that excludes `greet`. -/
def bobAsAlice : Identification :=
  { user := alice, staff := some bob,
    credential := some [([], .excluding (.grant [[]]) [[("cmd", "greet")]])] }

example :
    mayMsg forAlice noLimits asAlice [] greeting ∧
    ¬ mayMsg forAlice noLimits bobAsAlice [] greeting ∧
    mayEntity forAlice limits bobAsAlice [] profile loading aliceProfile ∧
    ¬ mayEntity forAlice limits bobAsAlice [] profile saving aliceProfile ∧
    mayEntity forAlice noLimits bobAsAlice [] profile saving aliceProfile ∧
    ¬ mayEntity forAlice noLimits { user := alice, staff := some ⟨"user", "nobody"⟩ } []
      profile loading aliceProfile := by decide +kernel

/-! ## The guard list -/

/-- A guard list that names the report. -/
def guarded : Limits := { guard := [[("cmd", "report")]] }

/-- A policy granting `report` to both `admins` (global) and `acmeMembers` (scoped). -/
def reporters (actor : Actor) : Policy :=
  if actor = admins ∨ actor = acmeMembers then .grant [[("cmd", "report")]]
  else Policy.nothing

/-- A guard list that names loads. -/
def guardedLoads : Limits := { guard := [[("cmd", "load")]] }

example :
    mayMsg forAlice noLimits asAlice [("org", "acme")] reporting ∧
    ¬ mayMsg forAlice guarded asAlice [("org", "acme")] reporting ∧
    mayMsg forAlice guarded asAlice [("org", "acme")] greeting ∧
    mayMsg reporters guarded asBob [] reporting ∧
    ¬ mayMsg reporters guarded asAlice [("org", "acme")] reporting ∧
    ¬ mayEntity forAlice guardedLoads asAlice [] issue loading websiteIssue ∧
    mayEntity forBob guardedLoads asBob [] issue loading websiteIssue := by decide +kernel

/-! ## The system's own messages, and a message from outside -/

example :
    dir.AllowsOperationFrom kinds forAlice limits [] issue loading facts
      (.load initechIssue) .system ∧
    ¬ dir.AllowsOperationFrom kinds forAlice limits [] issue saving facts
      (.create websiteIssue) .system ∧
    ¬ dir.AllowsOperationFrom kinds forAlice limits [] issue loading facts
      (.load websiteIssue) .outside ∧
    ¬ dir.AllowsMessageFrom kinds forAlice limits [] greeting facts .outside := by decide

example : ¬ dir.AllowsOperationFrom kinds forAlice limits [] issue saving facts
    (.create websiteIssue) (.identified asAlice) := by decide +kernel

/-! ## An actor whose id is the text `*` -/

/-- A user whose id is `*`. -/
def asStar : Identification := { user := ⟨"user", "*"⟩ }

/-- A policy that grants everything, for every actor. -/
def grantsAll (_ : Actor) : Policy := .grant [[]]

/-- An issue of `website` whose `org_id` is `*`. -/
def starIssue := queryOf [("@id", "i9"), ("@org_id", "*"), ("@project_id", "website")]

-- A `*` user is refused everything; any other user is allowed by `grantsAll`.
example : ¬ mayEntity grantsAll noLimits asStar [] issue loading websiteIssue :=
  Directory.starFree_ofRecords.not_allowsEntityBounded_of_user_star rfl
example : ¬ mayOp grantsAll noLimits asStar [] issue saving (.create websiteIssue) :=
  Directory.starFree_ofRecords.not_allowsOperationBounded_of_user_star rfl
example : dir.visibleBounded kinds grantsAll noLimits asStar [] issue loading facts
    [websiteIssue, apiIssue] = [] :=
  Directory.starFree_ofRecords.visibleBounded_eq_nil_of_user_star rfl
example : ¬ mayMsg grantsAll noLimits asStar [] greeting :=
  Directory.starFree_ofRecords.not_allowsMessageBounded_of_user_star rfl

example :
    mayEntity grantsAll noLimits asBob [] issue loading websiteIssue ∧
    mayOp grantsAll noLimits asBob [] issue saving (.create websiteIssue) ∧
    ids (dir.visibleBounded kinds grantsAll noLimits asBob [] issue loading facts
      [websiteIssue, apiIssue]) = ids [websiteIssue, apiIssue] ∧
    mayMsg grantsAll noLimits asBob [] greeting ∧
    mayEntity administrators noLimits asBob [] issue loading websiteIssue := by decide +kernel

-- A `*` staff member acts as no user; an entity naming a `*` place is refused for everyone.
example : ¬ mayEntity forAlice noLimits { user := alice, staff := some ⟨"user", "*"⟩ } []
    profile loading aliceProfile :=
  Directory.starFree_ofRecords.not_allowsEntityBounded_of_staff_star rfl rfl

example : ¬ mayEntity administrators noLimits asBob [] issue loading starIssue :=
  Directory.starFree_ofRecords.not_allowsEntityBounded_of_place_star
    (place := ⟨"org", "*"⟩) (by decide) rfl

end SenecaAccess.BoundsExamples
