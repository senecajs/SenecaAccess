import SenecaAccess.Bounds
import SenecaAccess.ContextExamples

/-!
# Worked examples: bounds, the guard list and the system's own messages

The organisations, projects, roles and users of the examples for a request
in a context (`SenecaAccess.ContextExamples`), with bounds laid on some of
them. The build checks every example, so it fails if any of them is false.
An example that walks the memberships is proved by `decide +kernel`, a
few apply a theorem, and the others are proved by `decide`.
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

/-- The bounds that the records name. The project `website` is frozen: its
bound grants everything but a save and a remove. The organisation `acme`
has a plan without the report. Bob may only load. -/
def bound (actor : Actor) : Option Policy :=
  ([(website, noWrites), (acme, noReport), (bob, loadsOnly)] :
    List (Actor × Policy)).lookup actor

/-- The limits: the bounds above, and no guard list. The configuration
gives the system a policy that loads. -/
def limits : Limits := { bound := bound, system := loadsOnly }

/-- No bound and no guard list. -/
def noLimits : Limits := {}

/-- Alice, with her own credential. -/
def asAlice : Identification := { user := alice }

/-- Bob, with his own credential. -/
def asBob : Identification := { user := bob }

/-- The settings of `initech`, bob's profile, and a second issue of
`website`. -/
def initechSettings := queryOf [("@org_id", "initech")]
def bobProfile := queryOf [("@user_id", "bob")]
def secondIssue := queryOf [("@id", "i4"), ("@org_id", "acme"), ("@project_id", "website")]

/-! ## The bound of a place -/

/-- The places that an issue names are its organisation and its project. A
profile names none: a user owns no bound of a place. -/
example : kinds.places issue websiteIssue = [acme, website] := by decide
example : kinds.places profile aliceProfile = [] := by decide

/-- The bounds that apply to alice's request on an issue of `website`: that
of the organisation and that of the project. -/
example : (dir.entityBounds kinds limits asAlice [] issue websiteIssue).length = 2 := by
  decide

/-- **A freeze.** Alice is a developer of `website` and saves an issue
there, by the rule. With the project's bound the save is refused, and the
load is still allowed. -/
example : dir.AllowsEntityIn kinds forAlice alice [] issue saving facts websiteIssue := by
  decide +kernel
example : ¬ dir.AllowsEntityBounded kinds forAlice limits asAlice [] issue saving facts
    websiteIssue := by decide +kernel
example : dir.AllowsEntityBounded kinds forAlice limits asAlice [] issue loading facts
    websiteIssue := by decide +kernel

/-- The bound applies whatever the context names: the issue lies in the
project's scope. -/
example : ¬ dir.AllowsEntityBounded kinds forAlice limits asAlice
    [("org", "acme"), ("project", "website")] issue saving facts websiteIssue := by
  decide +kernel

/-- The bound of `website` says nothing of an issue of the project `api`.
Alice loads it as before. -/
example : dir.AllowsEntityBounded kinds forAlice limits asAlice [] issue loading facts
    apiIssue := by decide +kernel

/-- **A bound binds whoever acts.** Bob is a site administrator, whose
policy is held everywhere. The freeze binds an administrator who removes as
it binds a developer. -/
def removers (actor : Actor) : Policy :=
  if actor = admins then .grant [[("cmd", "remove")]] else Policy.nothing

/-- The freeze alone. -/
def frozen : Limits := { bound := fun actor => if actor = website then some noWrites else none }

example : dir.AllowsEntityIn kinds removers bob [] issue removing facts websiteIssue := by
  decide +kernel
example : ¬ dir.AllowsEntityBounded kinds removers frozen asBob [] issue removing facts
    websiteIssue := by decide +kernel

/-- **A place with no record refuses.** The issue of `initech` names the
project `intranet`, which has no record. Alice loads it by the rule, as a
guest of `initech`. With bounds nobody does, though no record names a
bound: the record that would name the project's bound cannot be read. -/
example : dir.AllowsEntityIn kinds forAlice alice [] issue loading facts initechIssue := by
  decide +kernel
example : ¬ dir.AllowsEntityBounded kinds forAlice noLimits asAlice [] issue loading facts
    initechIssue :=
  Directory.not_allowsEntityBounded_of_no_record (place := ⟨"project", "intranet"⟩)
    (by decide) (by decide)

/-- **Without a bound the answer is the rule's**, where each place has a
record. -/
example : dir.AllowsEntityBounded kinds forAlice noLimits asAlice [] issue saving facts
    websiteIssue := by decide +kernel

/-! ### The bound of every place that an entity names, and of each above -/

/-- A policy for the administrators' group that grants everything. The
group has no scope, and bob is a member. -/
def administrators (actor : Actor) : Policy :=
  if actor = admins then .grant [[]] else Policy.nothing

/-- An issue of the project `scratch`. -/
def scratchIssue := queryOf [("@id", "s1"), ("@org_id", "acme"), ("@project_id", "scratch")]

/-- The project `scratch` is shut: its bound grants nothing. -/
def scratchShut : Limits :=
  { bound := fun actor => if actor = scratch then some Policy.nothing else none }

/-- **The bound of every place that an entity names applies** (statement 63
of `sketch/access-resolution/plan.md`, section 1). The record of the
project `scratch` names a user, so the scope of the project gives that
user. An issue of `scratch` carries no user, and lies outside that scope.
The project is a place of the issue all the same, and its bound applies:
the project is shut, and the rule with bounds refuses bob's create of the
issue. -/
example : kinds.places issue scratchIssue = [acme, scratch] := by decide
example : dir.entityPlaces kinds issue scratchIssue = [acme, scratch] := by decide
example : (dir.entityBounds kinds scratchShut asBob [] issue scratchIssue).length = 1 := by
  decide
example : ¬ dir.AllowsOperationBounded kinds administrators scratchShut asBob [] issue saving
    facts (.create scratchIssue) := by decide +kernel

/-- A kind of entity that carries the project and not the organisation. -/
def note : EntityKind := { carries := ["project"] }

/-- A note of the project `website`. -/
def websiteNote := queryOf [("@id", "n1"), ("@project_id", "website")]

/-- The organisation `acme` is shut, and nothing else is. -/
def acmeShut : Limits :=
  { bound := fun actor => if actor = acme then some Policy.nothing else none }

/-- **So does the bound of every place above those.** A note of `website`
names one place, the project. The record of the project gives the
organisation `acme`. The organisation is shut, so the rule with bounds
refuses bob's create of the note, though the note names no organisation.
With no bound it allows the create. -/
example : kinds.places note websiteNote = [website] := by decide
example : dir.placesAbove kinds website = [acme, website] := by decide
example : dir.entityPlaces kinds note websiteNote = [website, acme] := by decide
example : ¬ dir.AllowsOperationBounded kinds administrators acmeShut asBob [] note saving facts
    (.create websiteNote) := by decide +kernel
example : dir.AllowsOperationBounded kinds administrators noLimits asBob [] note saving facts
    (.create websiteNote) := by decide +kernel

/-- The project `website` and the organisation `acme` are both shut. -/
def bothShut : Limits :=
  { bound := fun actor => if actor = website ∨ actor = acme then some Policy.nothing else none }

/-- An issue that names the project `website` and another organisation. -/
def crossedIssue :=
  queryOf [("@id", "x1"), ("@org_id", "initech"), ("@project_id", "website")]

/-- **The bounds of the places of a true entity apply to an entity that
is untrue to where it lies.** The issue names two places, and the record
of the project gives a third: the project's own organisation. The bounds
of the project and of its own organisation apply to it, as they do to an
issue of `website` that names `acme`. Three places have their bounds
applied to it, and two to that issue. -/
example : dir.entityPlaces kinds issue crossedIssue = [initech, website, acme] := by decide
example : dir.entityPlaces kinds issue websiteIssue = [acme, website] := by decide
example : (dir.entityBounds kinds bothShut asBob [] issue crossedIssue).length = 2 := by
  decide
example : ¬ dir.AllowsOperationBounded kinds administrators bothShut asBob [] issue saving
    facts (.create crossedIssue) := by decide +kernel
example : ¬ dir.AllowsOperationBounded kinds administrators bothShut asBob [] issue saving
    facts (.create websiteIssue) := by decide +kernel

/-! ### The record of a new project -/

/-- The record of a new project of `acme`, and the record of `website`. -/
def newProject := queryOf [("@id", "fresh"), ("@org_id", "acme")]
def websiteRecord := queryOf [("@id", "website"), ("@org_id", "acme")]

/-- **The create of the record of a project is refused in this part.** The
record names its own place by its `id`, and a new project has no record
yet. So the create is allowed by the rule and refused with bounds, though
no record names a bound. The update of the record of a project that has
one is allowed. A save places such a create by the record's other ownership
fields alone (`EntityKind.placedFor`). -/
example : kinds.places projectRecord newProject = [acme, ⟨"project", "fresh"⟩] := by decide
example : dir.AllowsOperationIn kinds administrators bob [] projectRecord saving facts
    (.create newProject) := by decide +kernel
example : ¬ dir.AllowsOperationBounded kinds administrators noLimits asBob [] projectRecord
    saving facts (.create newProject) := by decide +kernel
example : dir.AllowsOperationBounded kinds administrators noLimits asBob [] projectRecord
    saving facts (.update websiteRecord websiteRecord) := by decide +kernel

/-- **A plan without a feature.** In the context of `acme`, the members'
policy grants alice the report, and the bound of `acme` refuses it. With no
context the completed context gives no organisation: no policy of `acme` is
in force, and no bound of `acme` applies. -/
example : dir.AllowsMessageIn kinds forAlice alice [("org", "acme")] reporting facts := by
  decide +kernel
example : ¬ dir.AllowsMessageBounded kinds forAlice limits asAlice [("org", "acme")]
    reporting facts := by decide +kernel
example : kinds.placesOf (dir.completedFor alice [("org", "acme")]) = [acme] := by decide
example : kinds.placesOf (dir.completedFor alice []) = [] := by decide

/-- The same bound lets her greet in that context: it excludes the report
alone. -/
example : dir.AllowsMessageBounded kinds forAlice limits asAlice [("org", "acme")] greeting
    facts := by decide +kernel

/-! ## The bound of a user -/

/-- Bob's own policy lets him save his profile. His bound grants loads
alone, so the save is refused and the load is allowed. -/
example : dir.AllowsEntityIn kinds forBob bob [] profile saving facts bobProfile := by
  decide +kernel
example : ¬ dir.AllowsEntityBounded kinds forBob limits asBob [] profile saving facts
    bobProfile := by decide +kernel
example : dir.AllowsEntityBounded kinds forBob limits asBob [] profile loading facts
    bobProfile := by decide +kernel

/-- It follows the user, and not the place: it binds a message of his that
names no entity as well, whatever the context. -/
example : dir.AllowsMessageIn kinds forBob bob [] greeting facts := by decide +kernel
example : ¬ dir.AllowsMessageBounded kinds forBob limits asBob [] greeting facts := by
  decide +kernel

/-! ## The bound of a credential -/

/-- A token that acts for alice. It is limited to `acme` and to loading:
its bound has one part, scoped to that organisation. -/
def token : Identification :=
  { user := alice, credential := some [([("org", "acme")], loadsOnly)] }

/-- With the token alice loads an issue of `acme`, and saves none. -/
example : dir.AllowsEntityBounded kinds forAlice noLimits token [] issue loading facts
    websiteIssue := by decide +kernel
example : ¬ dir.AllowsEntityBounded kinds forAlice noLimits token [] issue saving facts
    websiteIssue := by decide +kernel

/-- She loads the settings of `initech` as a guest there. The token does
not: they lie outside its part. -/
example : dir.AllowsEntityBounded kinds forAlice noLimits asAlice [] settings loading facts
    initechSettings := by decide +kernel
example : ¬ dir.AllowsEntityBounded kinds forAlice noLimits token [] settings loading facts
    initechSettings := by decide +kernel

/-- **A token that is scoped to an organisation reads nothing that no
organisation owns.** Her own profile carries no organisation. A second part
with no scope grants it. -/
example : dir.AllowsEntityBounded kinds forAlice noLimits asAlice [] profile loading facts
    aliceProfile := by decide +kernel
example : ¬ dir.AllowsEntityBounded kinds forAlice noLimits token [] profile loading facts
    aliceProfile := by decide +kernel
example : dir.AllowsEntityBounded kinds forAlice noLimits
    { user := alice, credential := some [([("org", "acme")], loadsOnly), ([], loadsOnly)] } []
    profile loading facts aliceProfile := by decide +kernel

/-- A list with the token holds the issues of `acme` that alice may load.
A token that is scoped to the project `website` leaves the issue of the
project `api` out. -/
def websiteToken : Identification :=
  { user := alice,
    credential := some [([("org", "acme"), ("project", "website")], loadsOnly)] }

example : ids (dir.visibleBounded kinds forAlice noLimits token [] issue loading facts
    [websiteIssue, apiIssue, secondIssue]) = ids [websiteIssue, apiIssue, secondIssue] := by
  decide +kernel
example : ids (dir.visibleBounded kinds forAlice noLimits websiteToken [] issue loading facts
    [websiteIssue, apiIssue, secondIssue]) = ids [websiteIssue, secondIssue] := by
  decide +kernel

/-- **Pinned and merged once**, the bound of the token answers as it does
when it is asked one request at a time. -/
example : (Directory.credentialPinnedEntity kinds issue
    [([("org", "acme")], loadsOnly)]).AllowsEntity loading facts websiteIssue := by decide
example : ¬ (Directory.credentialPinnedEntity kinds issue
    [([("org", "acme")], loadsOnly)]).AllowsEntity saving facts websiteIssue := by decide
example : ¬ (Directory.credentialPinnedEntity kinds settings
    [([("org", "acme")], loadsOnly)]).AllowsEntity loading facts initechSettings := by decide
example : (Directory.credentialPinnedMessage
    [([], .excluding (.grant [[]]) [[("cmd", "greet")]])]).AllowsMessage reporting facts := by
  decide
example : ¬ (Directory.credentialPinnedMessage
    [([], .excluding (.grant [[]]) [[("cmd", "greet")]])]).AllowsMessage greeting facts := by
  decide

/-- A bound of a credential with no part refuses every request. -/
example : ¬ dir.AllowsEntityBounded kinds forAlice noLimits
    { user := alice, credential := some [] } [] issue loading facts websiteIssue :=
  Directory.not_allowsEntityBounded_of_no_part rfl

/-! ### The kinds of entity that a bounded credential may not write -/

/-- An API token is an entity that carries its user. The configuration
lists the kind: no request made with a bounded credential writes it. -/
def apiToken : EntityKind := { carries := ["user"], closed := true }

/-- A new token for alice. -/
def newToken := queryOf [("@user_id", "alice")]

/-- A credential whose bound grants everything. -/
def wide : Identification := { user := alice, credential := some [([], .grant [[]])] }

/-- Alice's own policy, were it to grant everything on what she alone
owns. -/
def ownEverything (actor : Actor) : Policy :=
  if actor = alice then .grant [[]] else Policy.nothing

/-- With her own credential alice creates a token for herself, changes it
and removes it. -/
example : dir.AllowsOperationBounded kinds ownEverything noLimits asAlice [] apiToken saving
    facts (.create newToken) := by decide +kernel
example : dir.AllowsOperationBounded kinds ownEverything noLimits asAlice [] apiToken saving
    facts (.update newToken newToken) := by decide +kernel
example : dir.AllowsOperationBounded kinds ownEverything noLimits asAlice [] apiToken removing
    facts (.remove newToken) := by decide +kernel

/-- With a bounded credential she does none of the three, though its bound
grants everything. She still loads the token. -/
example : ¬ dir.AllowsOperationBounded kinds ownEverything noLimits wide [] apiToken saving
    facts (.create newToken) := by decide +kernel
example : ¬ dir.AllowsOperationBounded kinds ownEverything noLimits wide [] apiToken saving
    facts (.update newToken newToken) := by decide +kernel
example : ¬ dir.AllowsOperationBounded kinds ownEverything noLimits wide [] apiToken removing
    facts (.remove newToken) := by decide +kernel
example : dir.AllowsOperationBounded kinds ownEverything noLimits wide [] apiToken loading
    facts (.load newToken) := by decide +kernel

/-- The same credential saves her profile, which is not on the list. -/
example : dir.AllowsOperationBounded kinds ownEverything noLimits wide [] profile saving facts
    (.create aliceProfile) := by decide +kernel

/-! ## What a bounded answer shows of a record -/

/-- A bound that grants everything but the greeting. -/
def noGreeting : Policy := .excluding (.grant [[]]) [[("cmd", "greet")]]

/-- The organisation `acme` is bound so, and nothing else is bound. -/
def quiet : Limits := { bound := fun actor => if actor = acme then some noGreeting else none }

/-- An organisation in which bob holds nothing, as he holds nothing in
`acme`. -/
def globex : Actor := ⟨"org", "globex"⟩

/-- The records, with that organisation, and with the project `website` in
it. -/
def recordsMoved (actor : Actor) : Option (List (String × Value)) :=
  if actor = globex then some []
  else if actor = website then some [("org_id", "globex")]
  else records actor

/-- What those records and the same memberships give. -/
def moved : Directory := Directory.ofRecords kinds recordsMoved memberships

/-- **The bound of a place reads the completed context.** Bob holds
nothing in `acme`, and his own policy lets him greet. The context of the
project `website` alone names no organisation. Its completed context gives
the organisation of the project's record, and the bound of that
organisation applies. Where the record gives `acme`, whose bound refuses a
greeting, the greeting is refused. Where it gives `globex`, which has no
bound, the same greeting in the same context is allowed. The rule allows
it in both. So the answer of the bounded check depends on what the record
of the project holds. -/
example : dir.AllowsMessageIn kinds forBob bob [("project", "website")] greeting facts := by
  decide +kernel
example : ¬ dir.AllowsMessageBounded kinds forBob quiet asBob [("project", "website")]
    greeting facts := by decide +kernel
example : moved.AllowsMessageIn kinds forBob bob [("project", "website")] greeting facts := by
  decide +kernel
example : moved.AllowsMessageBounded kinds forBob quiet asBob [("project", "website")]
    greeting facts := by decide +kernel

/-- A token that acts for bob. It is limited to `acme`: its bound has one
part, scoped to that organisation, which grants everything. -/
def bobToken : Identification :=
  { user := bob, credential := some [([("org", "acme")], .grant [[]])] }

/-- **The bound of a credential reads the completed context as well.**
With the token, bob greets in the context of the project `website` alone
where the record of the project gives `acme`: the completed context then
lies in the scope of the token's part. Where the record gives `globex`,
the same greeting in the same context is refused. So the answer shows him
whether `website` lies in the organisation of the token. -/
example : dir.AllowsMessageBounded kinds forBob noLimits bobToken [("project", "website")]
    greeting facts := by decide +kernel
example : ¬ moved.AllowsMessageBounded kinds forBob noLimits bobToken [("project", "website")]
    greeting facts := by decide +kernel

/-! ## Staff who act as a user -/

/-- Bob acts as alice. The credential of the session carries a bound that
grants everything but the greeting. -/
def bobAsAlice : Identification :=
  { user := alice, staff := some bob,
    credential := some [([], .excluding (.grant [[]]) [[("cmd", "greet")]])] }

/-- Alice's own policy lets her greet. Acted as, she does not: the bound of
the session refuses it. -/
example : dir.AllowsMessageBounded kinds forAlice noLimits asAlice [] greeting facts := by
  decide +kernel
example : ¬ dir.AllowsMessageBounded kinds forAlice noLimits bobAsAlice [] greeting facts := by
  decide +kernel

/-- **The bound of the member of staff applies as well.** Bob may only
load. So where he acts as alice, her profile is loaded and is not saved,
though her own policy grants the save and the session's bound allows it. -/
example : dir.AllowsEntityBounded kinds forAlice limits bobAsAlice [] profile loading facts
    aliceProfile := by decide +kernel
example : ¬ dir.AllowsEntityBounded kinds forAlice limits bobAsAlice [] profile saving facts
    aliceProfile := by decide +kernel
example : dir.AllowsEntityBounded kinds forAlice noLimits bobAsAlice [] profile saving facts
    aliceProfile := by decide +kernel

/-- A member of staff with no record is refused. -/
example : ¬ dir.AllowsEntityBounded kinds forAlice noLimits
    { user := alice, staff := some ⟨"user", "nobody"⟩ } [] profile loading facts
    aliceProfile := by decide +kernel

/-! ## The guard list -/

/-- A guard list that names the report. -/
def guarded : Limits := { guard := [[("cmd", "report")]] }

/-- The members' policy grants alice the report in the context of `acme`.
That policy is held in the organisation and not everywhere, so with the
guard list the report is refused. -/
example : dir.AllowsMessageBounded kinds forAlice noLimits asAlice [("org", "acme")] reporting
    facts := by decide +kernel
example : ¬ dir.AllowsMessageBounded kinds forAlice guarded asAlice [("org", "acme")] reporting
    facts := by decide +kernel

/-- The list changes nothing for a message that it does not name. -/
example : dir.AllowsMessageBounded kinds forAlice guarded asAlice [("org", "acme")] greeting
    facts := by decide +kernel

/-- **A policy that is held everywhere still grants a message on the
list.** The administrators' group has no scope, and bob is a member. Were
its policy to grant the report, bob would send it in any context. -/
def reporters (actor : Actor) : Policy :=
  if actor = admins ∨ actor = acmeMembers then .grant [[("cmd", "report")]]
  else Policy.nothing

example : dir.AllowsMessageBounded kinds reporters guarded asBob [] reporting facts := by
  decide +kernel
example : ¬ dir.AllowsMessageBounded kinds reporters guarded asAlice [("org", "acme")]
    reporting facts := by decide +kernel

/-- The list guards a request on an entity in the same way. With loads on
the list, alice no longer loads an issue of `acme` as a member, and bob
loads it as an administrator. -/
def guardedLoads : Limits := { guard := [[("cmd", "load")]] }

example : ¬ dir.AllowsEntityBounded kinds forAlice guardedLoads asAlice [] issue loading facts
    websiteIssue := by decide +kernel
example : dir.AllowsEntityBounded kinds forBob guardedLoads asBob [] issue loading facts
    websiteIssue := by decide +kernel

/-! ## The system's own messages, and a message from outside -/

/-- The system's own load is checked against the policy that the
configuration gives the system, and against no bound: it loads an issue
that names a project with no record, which nobody else loads. It saves
nothing, since that policy grants no save. -/
example : dir.AllowsOperationFrom kinds forAlice limits [] issue loading facts
    (.load initechIssue) .system := by decide
example : ¬ dir.AllowsOperationFrom kinds forAlice limits [] issue saving facts
    (.create websiteIssue) .system := by decide

/-- A request that carries an identification is checked by the rule, with
the bounds. -/
example : ¬ dir.AllowsOperationFrom kinds forAlice limits [] issue saving facts
    (.create websiteIssue) (.identified asAlice) := by decide +kernel

/-- A request with no identification that arrived from outside is
refused. -/
example : ¬ dir.AllowsOperationFrom kinds forAlice limits [] issue loading facts
    (.load websiteIssue) .outside := by decide
example : ¬ dir.AllowsMessageFrom kinds forAlice limits [] greeting facts .outside := by
  decide

/-! ## An actor whose id is the text `*` -/

/-- A user whose id is the text `*`. No directory that is read from records
gives such a user a record (statement 56 of
`sketch/access-resolution/plan.md`, section 1). -/
def asStar : Identification := { user := ⟨"user", "*"⟩ }

/-- A policy that grants everything, for every actor. -/
def grantsAll (_ : Actor) : Policy := .grant [[]]

/-- **Such a user is allowed nothing**, whatever the policy of each actor
grants: no entity, no operation, no list and no message. -/
example : ¬ dir.AllowsEntityBounded kinds grantsAll noLimits asStar [] issue loading facts
    websiteIssue :=
  Directory.starFree_ofRecords.not_allowsEntityBounded_of_user_star rfl
example : ¬ dir.AllowsOperationBounded kinds grantsAll noLimits asStar [] issue saving facts
    (.create websiteIssue) :=
  Directory.starFree_ofRecords.not_allowsOperationBounded_of_user_star rfl
example : dir.visibleBounded kinds grantsAll noLimits asStar [] issue loading facts
    [websiteIssue, apiIssue] = [] :=
  Directory.starFree_ofRecords.visibleBounded_eq_nil_of_user_star rfl
example : ¬ dir.AllowsMessageBounded kinds grantsAll noLimits asStar [] greeting facts :=
  Directory.starFree_ofRecords.not_allowsMessageBounded_of_user_star rfl

/-- Any other user is allowed each of them by that policy. -/
example : dir.AllowsEntityBounded kinds grantsAll noLimits asBob [] issue loading facts
    websiteIssue := by decide +kernel
example : dir.AllowsOperationBounded kinds grantsAll noLimits asBob [] issue saving facts
    (.create websiteIssue) := by decide +kernel
example : ids (dir.visibleBounded kinds grantsAll noLimits asBob [] issue loading facts
    [websiteIssue, apiIssue]) = ids [websiteIssue, apiIssue] := by decide +kernel
example : dir.AllowsMessageBounded kinds grantsAll noLimits asBob [] greeting facts := by
  decide +kernel

/-- **A member of staff whose id is that text acts as no user.** -/
example : ¬ dir.AllowsEntityBounded kinds forAlice noLimits
    { user := alice, staff := some ⟨"user", "*"⟩ } [] profile loading facts aliceProfile :=
  Directory.starFree_ofRecords.not_allowsEntityBounded_of_staff_star rfl rfl

/-- An issue of the project `website` whose `org_id` is the text `*`. -/
def starIssue := queryOf [("@id", "i9"), ("@org_id", "*"), ("@project_id", "website")]

/-- **An entity that names a place whose id is that text is refused,
whoever acts.** Bob, an administrator, loads an issue of the project
`website`, and does not load that one. -/
example : dir.AllowsEntityBounded kinds administrators noLimits asBob [] issue loading facts
    websiteIssue := by decide +kernel
example : ¬ dir.AllowsEntityBounded kinds administrators noLimits asBob [] issue loading facts
    starIssue :=
  Directory.starFree_ofRecords.not_allowsEntityBounded_of_place_star
    (place := ⟨"org", "*"⟩) (by decide) rfl

end SenecaAccess.BoundsExamples
