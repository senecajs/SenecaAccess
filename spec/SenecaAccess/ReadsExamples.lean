import SenecaAccess.Reads
import SenecaAccess.SavesExamples

/-!
# Worked examples: what a request reads of an entity

A policy that loads an issue, unless the issue is secret, and unless its
owner is blocked. An issue has a title, which the policy does not name, and
is passed with the record of its owner. The context examples follow: the
organisations, projects and users of `SenecaAccess/ContextExamples.lean`,
and the record of a project of `SenecaAccess/SavesExamples.lean`. The build
checks every example, so it fails if any of them is false. Most are proofs
by `decide` or by `decide +kernel`, and four apply a theorem.
-/

namespace SenecaAccess.ReadsExamples

open Patrun ContextExamples BoundsExamples SavesExamples

/-- A policy that loads an issue, unless the issue is secret, and unless
its owner is blocked. -/
def careful : Policy :=
  (Policy.grant [[("cmd", "load")]]).excluding
    [[("@status", "secret")], [("@owner.blocked", true)]]

/-- An open issue of the website, passed with the record of its owner. The
record has no field `blocked`. -/
def openIssue := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "open"), ("@title", "The page is slow"), ("@owner.", true),
  ("@owner.name", "bob")]

/-- A secret issue of the website. -/
def secretIssue := queryOf [("@id", "i4"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "secret"), ("@title", "A leak"), ("@owner.", true), ("@owner.name", "bob")]

/-! ## What a policy reads -/

/-- The policy names three keys, and one of its exclusions names the record
`owner`. So the entity check reads three keys of an entity: the two that
are fields of stored records, and the mark that says whether the record
`owner` was passed. The key `cmd` is read of the message. -/
example : careful.keys = ["cmd", "@status", "@owner.blocked"] := by decide
example : careful.excludedRecords = ["owner"] := by decide
example : careful.reads = ["@status", "@owner.blocked", "@owner."] := by decide

/-- The open issue is loaded, and the secret one is not. -/
example : careful.AllowsEntity loading facts openIssue := by decide
example : ¬ careful.AllowsEntity loading facts secretIssue := by decide

/-- Cut down to the keys that the policy reads, an issue has no title. -/
example : onlyKeys careful.reads openIssue "@title" = none := by decide
example : onlyKeys careful.reads openIssue "@status" = some "open" := by decide

/-- Cut down so, each issue gets the answer that it got. -/
example : careful.AllowsEntity loading facts (onlyKeys careful.reads openIssue) := by decide
example : ¬ careful.AllowsEntity loading facts (onlyKeys careful.reads secretIssue) := by
  decide

/-- The same by the theorem, for a list that holds more keys. -/
example : careful.AllowsEntity loading facts (onlyKeys ("@title" :: careful.reads) openIssue) :=
  (Policy.allowsEntity_onlyKeys fun _ hkey => List.mem_cons_of_mem _ hkey).mpr (by decide)

/-- Each key that this policy reads is needed. Without the status, the
secret issue is loaded: an exclusion does not match a field that has no
value. -/
example : careful.AllowsEntity loading facts
    (onlyKeys ["@owner.blocked", "@owner."] secretIssue) := by decide

/-- Without the mark that says the owner's record was passed, the open
issue is refused: the pair that tests the owner is left out of the
exclusion, and what is left of the pattern matches every issue. -/
example : ¬ careful.AllowsEntity loading facts
    (onlyKeys ["@status", "@owner.blocked"] openIssue) := by decide

/-- An issue whose owner is blocked. -/
def blockedIssue := queryOf [("@id", "i5"), ("@status", "open"), ("@owner.", true),
  ("@owner.blocked", true)]

/-- Without the field `blocked` of the owner's record, the issue of a
blocked owner is loaded. -/
example : ¬ careful.AllowsEntity loading facts blockedIssue := by decide
example : careful.AllowsEntity loading facts
    (onlyKeys ["@status", "@owner."] blockedIssue) := by decide

/-- A policy whose second pattern grants nothing that its first does not. -/
def shadowed : Policy := .grant [[("cmd", "load")], [("cmd", "load"), ("@status", "open")]]

/-- **The keys that a policy reads are not the least for every policy.**
This one reads the status, and its first pattern loads an issue whatever
the status is: the issue with no field at all is loaded. -/
example : shadowed.reads = ["@status"] := by decide
example : shadowed.AllowsEntity loading facts (onlyKeys [] secretIssue) := by decide

/-- A message is read at the keys that the policy names. A key that it does
not name changes no answer. -/
example : careful.AllowsMessage (queryOf [("cmd", "load"), ("page", "2")]) facts ↔
    careful.AllowsMessage loading facts :=
  Policy.allowsMessage_congr (by decide) fun _ _ _ => rfl

/-! ## Shorter lists -/

/-- What the calling code passes of an issue to the check that is passed
names: its fields, and the records of its owner and of its project. -/
def issueFields : List (String × Value) :=
  [("id", "i1"), ("status", "open"), ("title", "The page is slow")]
def issueRecords : List (String × List (String × Value)) :=
  [("owner", [("name", "bob")]), ("project", [("name", "Website")])]

/-- Cut down to the keys that the policy reads, the lists hold one field,
and the record of the owner, whole. The policy names nothing of the record
of the project, so that record is not passed. -/
example : cutFields careful.reads issueFields = ([("status", "open")] : List (String × Value)) := by
  decide
example : cutRecords careful.reads issueRecords =
    ([("owner", [("name", "bob")])] : List (String × List (String × Value))) := by decide

/-- The check gives one answer of the whole lists and of the shorter ones,
and the answer is that the issue is loaded. -/
example : careful.check loading [] [] (cutFields careful.reads issueFields)
    (cutRecords careful.reads issueRecords) (cutDerived careful.reads []) =
    careful.check loading [] [] issueFields issueRecords [] :=
  Policy.check_cut (by decide) fun _ hkey => hkey
example : careful.check loading [] [] issueFields issueRecords [] = .ok true := by decide

/-- The names of the whole lists must meet the conditions. A field with a
wrong name, which the policy does not read, makes the check of the whole
lists an error. The shorter lists do not hold the field, and their check
answers. -/
example : careful.check loading [] [] (("created at", "1") :: issueFields) issueRecords [] =
    .error (.field "created at") := by decide
example : careful.check loading [] []
    (cutFields careful.reads (("created at", "1") :: issueFields))
    (cutRecords careful.reads issueRecords) [] = .ok true := by decide

/-! ## In a context -/

/-- The ownership fields of an issue, of a profile, and of the record of a
project, which carries the kind `project` by its own `id`. -/
example : kinds.ownership issue = ["@org_id", "@project_id"] := by decide
example : kinds.ownership profile = ["@user_id"] := by decide
example : kinds.ownership projectRecord = ["@org_id", "@id"] := by decide

/-- No policy of alice's reach names a field of an entity. So in the
context of `acme` her request reads the ownership fields of an issue and
nothing else of it: the issue of the website is loaded, and so is the issue
cut down to those two fields. -/
example : dir.AllowsEntityIn kinds forAlice alice [("org", "acme")] issue loading facts
    websiteIssue := by decide +kernel
example : dir.AllowsEntityIn kinds forAlice alice [("org", "acme")] issue loading facts
    (onlyKeys (kinds.ownership issue) websiteIssue) := by decide +kernel

/-- The ownership fields are needed. In the context of the website, the
issue without its project is not within the context. -/
example : dir.AllowsEntityIn kinds forAlice alice [("project", "website")] issue loading facts
    websiteIssue := by decide +kernel
example : ¬ dir.AllowsEntityIn kinds forAlice alice [("project", "website")] issue loading facts
    (onlyKeys ["@org_id"] websiteIssue) := by decide +kernel

/-- A policy for the guests of `initech` that loads an open issue, and one
for the members of `acme` that loads every issue. -/
def guests (actor : Actor) : Policy :=
  if actor = initechGuests then .grant [[("cmd", "load"), ("@status", "open")]]
  else if actor = acmeMembers then .grant [[("cmd", "load")]]
  else Policy.nothing

/-- An open issue of `acme`, and one of `initech`. -/
def acmeOpen := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "open")]
def initechOpen := queryOf [("@id", "i3"), ("@org_id", "initech"),
  ("@project_id", "intranet"), ("@status", "open")]

/-- **The keys of an actor that is not in force are not read.** Alice is a
guest of `initech`, so the keys of her reach hold the status. The guests of
`initech` are in force for no issue of `acme`. So an issue of `acme` is
loaded with its ownership fields alone. With no context, the guests are in
force for an issue of `initech`, and the status is read of it. -/
example : (kinds.ownership issue ++
    (dir.reach alice).flatMap fun pair => (guests pair.1).reads) =
    ["@org_id", "@project_id", "@status"] := by decide +kernel
example : dir.AllowsEntityIn kinds guests alice [("org", "acme")] issue loading facts
    (onlyKeys (kinds.ownership issue) acmeOpen) := by decide +kernel
example : dir.AllowsEntityIn kinds guests alice [] issue loading facts initechOpen := by
  decide +kernel
example : ¬ dir.AllowsEntityIn kinds guests alice [] issue loading facts
    (onlyKeys (kinds.ownership issue) initechOpen) := by decide +kernel

/-- A list of issues that are cut down to their ownership fields and their
`id` shows the same two issues, of the three, as the list of the whole
issues does. -/
example : ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts
    [websiteIssue, apiIssue, initechIssue]) = ids [websiteIssue, apiIssue] := by
  decide +kernel
example : ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts
    ([websiteIssue, apiIssue, initechIssue].map
      (onlyKeys ("@id" :: kinds.ownership issue)))) = ids [websiteIssue, apiIssue] := by
  decide +kernel

/-! ## The stored entity of an update -/

/-- The keys that a load of alice reads of the record of a project: its
ownership fields, since no policy of her reach names a field. -/
def loadKeys : List Key :=
  kinds.ownership namedProject ++
    (dir.reach alice).flatMap fun pair => (projectWriters pair.1).reads

example : loadKeys = ["@org_id", "@id"] := by decide +kernel

/-- **The check of a save reads more than a load does.** The record of the
project `website` is stored with the policy of `acme` that it names
(`websiteWithAcme`), and a developer sends it with the policy taken away
(`websiteRecord`). The update takes away a field that names a policy, so the
record is placed from above, and a developer of the project is refused. With
the stored record cut down to the keys of a load, the field is gone from
both, the update changes no naming field, and the same save is allowed. -/
example : ¬ dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update websiteWithAcme websiteRecord) := by decide +kernel
example : dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update (onlyKeys loadKeys websiteWithAcme) websiteRecord) := by
  decide +kernel

/-- The fields of its own kind that the check of an update reads of the
stored record: its ownership fields, of which `id` is one, and the fields
that name a policy or a bound. -/
def kindKeys : List Key :=
  kinds.ownership namedProject ++ namedProject.names.map markField

example : kindKeys = ["@org_id", "@id", "@policy_id", "@bound_id"] := by decide

/-- **Of the record of an actor, each ownership field of the configuration
is read too.** The stored record holds a `user_id`, which the kind of
record does not carry, and the update takes it away. That moves the
record, so it is placed from above, and a developer of the project is
refused. With the stored record cut down to the fields of its own kind, the
`user_id` is gone from both, the update moves nothing, and the same save is
allowed. -/
example : ¬ dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update websiteOfAlice websiteRecord) := by decide +kernel
example : dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update (onlyKeys kindKeys websiteOfAlice) websiteRecord) := by
  decide +kernel

/-- The keys that the check of an update reads of the stored record of a
project: `id`, the fields that name a policy or a bound, and each ownership
field of the configuration. No policy of alice's reach names a field, and
no bound applies. -/
def saveKeys : List Key :=
  "@id" :: namedProject.names.map markField ++ kinds.ownershipFields.map markField

example : saveKeys = ["@id", "@policy_id", "@bound_id", "@org_id", "@project_id", "@user_id"] := by
  decide

/-- Cut down to those, each stored record gets the answer that it got. -/
example : ¬ dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update (onlyKeys saveKeys websiteWithAcme) websiteRecord) := by
  decide +kernel
example : ¬ dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update (onlyKeys saveKeys websiteOfAlice) websiteRecord) := by
  decide +kernel

/-- The same by the theorem, which asks five things of the list of keys.
The kind is the record of an actor, so nothing is asked of its own
ownership fields apart. -/
example : dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
    saving facts (.update (onlyKeys saveKeys websiteWithAcme) websiteRecord) ↔
    dir.AllowsSave kinds projectWriters noLimits policyFields asAlice [] namedProject
      saving facts (.update websiteWithAcme websiteRecord) :=
  Directory.allowsSave_update_onlyKeys (by decide) (by decide) (by decide) (by decide)
    (fun actor scope hheld =>
      (by decide +kernel : ∀ pair ∈ dir.reach alice,
        ∀ key ∈ (projectWriters pair.1).reads, key ∈ saveKeys)
        (actor, scope) (Directory.mem_reach.mpr hheld))
    (by decide +kernel)

/-- The issue of the website as alice sends it, with a title. -/
def titledIssue := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@title", "The page is slow")]

/-- **Of an entity that is not the record of an actor, the check of an
update reads `id` and the ownership fields.** Alice gives an issue of the
website a title, in the context of the project. Without its ownership
fields the stored issue is not within the context, and without its `id` the
update is not of the stored issue. With both, the update is allowed as it
is of the whole issue. -/
example : dir.AllowsSave kinds forAlice noLimits policyFields asAlice [("project", "website")]
    issue saving facts (.update websiteIssue titledIssue) := by decide +kernel
example : ¬ dir.AllowsSave kinds forAlice noLimits policyFields asAlice [("project", "website")]
    issue saving facts (.update (onlyKeys ["@id"] websiteIssue) titledIssue) := by
  decide +kernel
example : ¬ dir.AllowsSave kinds forAlice noLimits policyFields asAlice [("project", "website")]
    issue saving facts (.update (onlyKeys (kinds.ownership issue) websiteIssue) titledIssue) := by
  decide +kernel
example : dir.AllowsSave kinds forAlice noLimits policyFields asAlice [("project", "website")]
    issue saving facts
    (.update (onlyKeys ("@id" :: kinds.ownership issue) websiteIssue) titledIssue) := by
  decide +kernel

/-! ## The stored entity of a remove

The remove of the record of an actor is placed from above
(`EntityKind.placedFor`), so it reads the ownership fields of the kind as
it is so placed. For a kind of record that carries its own kind by no
field, those are among the ownership fields of the kind. For one that
carries it by a field as well, they are not.
-/

/-- The record of a project that lies in a project: it carries the kind
`project` by its own `id`, and by a field as well. -/
def subProject : EntityKind :=
  { carries := ["org", "project"], recordOf := some "project", names := ["policy_id"] }

/-- The record of the project `api`, which lies in the project `website`. -/
def storedApi := queryOf [("@id", "api"), ("@org_id", "acme"), ("@project_id", "website")]

/-- The ownership fields of the kind, and those of the kind as a remove
places it. -/
example : kinds.ownership subProject = ["@org_id", "@id"] := by decide
example : kinds.ownership subProject.above = ["@org_id", "@project_id"] := by decide

/-- **Cut down to the ownership fields of its kind, the record is refused a
remove that the whole record is allowed.** A developer of `website` removes
the record of `api`. Cut down so, the stored record names no project, and
no role of the project is in force for it. -/
example : dir.AllowsOperationPlaced kinds projectWriters noLimits asAlice [] subProject
    removing facts (.remove storedApi) := by decide +kernel
example : ¬ dir.AllowsOperationPlaced kinds projectWriters noLimits asAlice [] subProject
    removing facts (.remove (onlyKeys (kinds.ownership subProject) storedApi)) := by
  decide +kernel

/-- **And it is allowed a remove that the whole record is refused.** The
project `website` is frozen. A member of `acme` who may remove is refused
the record of `api`, which lies in the frozen project. Cut down, the stored
record names no frozen place. -/
example : ¬ dir.AllowsOperationPlaced kinds orgRemovers frozen asAlice [] subProject
    removing facts (.remove storedApi) := by decide +kernel
example : dir.AllowsOperationPlaced kinds orgRemovers frozen asAlice [] subProject
    removing facts (.remove (onlyKeys (kinds.ownership subProject) storedApi)) := by
  decide +kernel

/-- **With the ownership fields of the kind as the remove places it, the
answer is that of the whole record**, by the theorem. The policies of the
reach read no key of an entity, and neither does the bound. -/
example : dir.AllowsOperationPlaced kinds orgRemovers frozen asAlice [] subProject
    removing facts (.remove (onlyKeys (kinds.ownership subProject.above) storedApi)) ↔
    dir.AllowsOperationPlaced kinds orgRemovers frozen asAlice [] subProject
      removing facts (.remove storedApi) :=
  Directory.allowsOperationPlaced_remove_onlyKeys (fun _ h => h)
    (fun actor _ _ key hkey => by
      have : (orgRemovers actor).reads = [] := by
        unfold orgRemovers; split <;> decide
      rw [this] at hkey; cases hkey)
    (by decide +kernel)

/-- **A kind of record that carries its own kind by no field.** The
ownership fields of the kind as a remove places it are among those of the
kind, so the keys of a load serve a remove of the record of a project. -/
example : kinds.ownership namedProject = ["@org_id", "@id"] := by decide
example : kinds.ownership namedProject.above = ["@org_id"] := by decide
example : ∀ key ∈ kinds.ownership namedProject.above, key ∈ kinds.ownership namedProject :=
  Kinds.ownership_above_subset fun name hrecord => by
    obtain rfl : "project" = name := Option.some.inj hrecord
    decide
example : dir.AllowsOperationPlaced kinds orgRemovers noLimits asAlice [] namedProject
    removing facts (.remove (onlyKeys (kinds.ownership namedProject) websiteRecord)) := by
  decide +kernel

end SenecaAccess.ReadsExamples
