import SenecaAccess.Reads
import SenecaAccess.SavesExamples

/-!
# Worked examples: what a request reads of an entity

Checks key-set narrowing (`Policy.reads`, `onlyKeys`, `cutFields`/`cutRecords`)
for plain checks, context checks, update saves, and removes.
-/

namespace SenecaAccess.ReadsExamples

open Patrun ContextExamples BoundsExamples SavesExamples

/-- Loads an issue unless it is secret or its owner is blocked. -/
def careful : Policy :=
  (Policy.grant [[("cmd", "load")]]).excluding
    [[("@status", "secret")], [("@owner.blocked", true)]]

/-- An open issue passed with the owner's record (no `blocked` field). -/
def openIssue := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "open"), ("@title", "The page is slow"), ("@owner.", true),
  ("@owner.name", "bob")]

/-- A secret issue passed with the owner's record. -/
def secretIssue := queryOf [("@id", "i4"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "secret"), ("@title", "A leak"), ("@owner.", true), ("@owner.name", "bob")]

/-- An open issue whose owner is blocked. -/
def blockedIssue := queryOf [("@id", "i5"), ("@status", "open"), ("@owner.", true),
  ("@owner.blocked", true)]

/-- A policy whose second grant pattern is shadowed by the first. -/
def shadowed : Policy := .grant [[("cmd", "load")], [("cmd", "load"), ("@status", "open")]]

private abbrev maySave (owned : Actor → Policy) (ctx : Scope) (kind : EntityKind)
    (op : Save) : Prop :=
  dir.AllowsSave kinds owned noLimits policyFields asAlice ctx kind saving facts op

private abbrev mayRemove (owned : Actor → Policy) (lim : Limits) (kind : EntityKind)
    (entity : Query) : Prop :=
  dir.AllowsOperationPlaced kinds owned lim asAlice [] kind removing facts (.remove entity)

/-! ## What a policy reads -/

example :
    careful.keys = ["cmd", "@status", "@owner.blocked"] ∧
    careful.excludedRecords = ["owner"] ∧
    careful.reads = ["@status", "@owner.blocked", "@owner."] ∧
    careful.AllowsEntity loading facts openIssue ∧
    ¬ careful.AllowsEntity loading facts secretIssue ∧
    onlyKeys careful.reads openIssue "@title" = none ∧
    onlyKeys careful.reads openIssue "@status" = some "open" ∧
    careful.AllowsEntity loading facts (onlyKeys careful.reads openIssue) ∧
    ¬ careful.AllowsEntity loading facts (onlyKeys careful.reads secretIssue) ∧
    -- Dropping any of the three keys changes an answer.
    careful.AllowsEntity loading facts (onlyKeys ["@owner.blocked", "@owner."] secretIssue) ∧
    ¬ careful.AllowsEntity loading facts (onlyKeys ["@status", "@owner.blocked"] openIssue) ∧
    ¬ careful.AllowsEntity loading facts blockedIssue ∧
    careful.AllowsEntity loading facts (onlyKeys ["@status", "@owner."] blockedIssue) ∧
    -- `reads` is conservative (not necessarily minimal).
    shadowed.reads = ["@status"] ∧
    shadowed.AllowsEntity loading facts (onlyKeys [] secretIssue) := by decide

example : careful.AllowsEntity loading facts (onlyKeys ("@title" :: careful.reads) openIssue) :=
  (Policy.allowsEntity_onlyKeys fun _ hkey => List.mem_cons_of_mem _ hkey).mpr (by decide)

example : careful.AllowsMessage (queryOf [("cmd", "load"), ("page", "2")]) facts ↔
    careful.AllowsMessage loading facts :=
  Policy.allowsMessage_congr (by decide) fun _ _ _ => rfl

/-! ## Shorter lists -/

def issueFields : List (String × Value) :=
  [("id", "i1"), ("status", "open"), ("title", "The page is slow")]
def issueRecords : List (String × List (String × Value)) :=
  [("owner", [("name", "bob")]), ("project", [("name", "Website")])]

example :
    cutFields careful.reads issueFields = ([("status", "open")] : List (String × Value)) ∧
    cutRecords careful.reads issueRecords =
      ([("owner", [("name", "bob")])] : List (String × List (String × Value))) ∧
    careful.check loading [] [] issueFields issueRecords [] = .ok true ∧
    careful.check loading [] [] (("created at", "1") :: issueFields) issueRecords [] =
      .error (.field "created at") ∧
    careful.check loading [] [] (cutFields careful.reads (("created at", "1") :: issueFields))
      (cutRecords careful.reads issueRecords) [] = .ok true := by decide

example : careful.check loading [] [] (cutFields careful.reads issueFields)
    (cutRecords careful.reads issueRecords) (cutDerived careful.reads []) =
    careful.check loading [] [] issueFields issueRecords [] :=
  Policy.check_cut (by decide) fun _ hkey => hkey

/-! ## In a context -/

/-- Guests of `initech` load open issues; members of `acme` load all issues. -/
def guests (actor : Actor) : Policy :=
  if actor = initechGuests then .grant [[("cmd", "load"), ("@status", "open")]]
  else if actor = acmeMembers then .grant [[("cmd", "load")]]
  else Policy.nothing

def acmeOpen := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@status", "open")]
def initechOpen := queryOf [("@id", "i3"), ("@org_id", "initech"),
  ("@project_id", "intranet"), ("@status", "open")]

example :
    kinds.ownership issue = ["@org_id", "@project_id"] ∧
    kinds.ownership profile = ["@user_id"] ∧
    kinds.ownership projectRecord = ["@org_id", "@id"] := by decide

example :
    dir.AllowsEntityIn kinds forAlice alice [("org", "acme")] issue loading facts websiteIssue ∧
    dir.AllowsEntityIn kinds forAlice alice [("org", "acme")] issue loading facts
      (onlyKeys (kinds.ownership issue) websiteIssue) ∧
    dir.AllowsEntityIn kinds forAlice alice [("project", "website")] issue loading facts
      websiteIssue ∧
    ¬ dir.AllowsEntityIn kinds forAlice alice [("project", "website")] issue loading facts
      (onlyKeys ["@org_id"] websiteIssue) ∧
    (kinds.ownership issue ++ (dir.reach alice).flatMap fun pair => (guests pair.1).reads) =
      ["@org_id", "@project_id", "@status"] ∧
    -- Keys of an actor not in force (`initechGuests`) are not needed for an `acme` issue.
    dir.AllowsEntityIn kinds guests alice [("org", "acme")] issue loading facts
      (onlyKeys (kinds.ownership issue) acmeOpen) ∧
    dir.AllowsEntityIn kinds guests alice [] issue loading facts initechOpen ∧
    ¬ dir.AllowsEntityIn kinds guests alice [] issue loading facts
      (onlyKeys (kinds.ownership issue) initechOpen) ∧
    ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts
      [websiteIssue, apiIssue, initechIssue]) = ids [websiteIssue, apiIssue] ∧
    ids (dir.visibleIn kinds forAlice alice [("org", "acme")] issue loading facts
      ([websiteIssue, apiIssue, initechIssue].map
        (onlyKeys ("@id" :: kinds.ownership issue)))) = ids [websiteIssue, apiIssue] := by
  decide +kernel

/-! ## The stored entity of an update -/

/-- Keys read on a load of `namedProject` for alice. -/
def loadKeys : List Key :=
  kinds.ownership namedProject ++
    (dir.reach alice).flatMap fun pair => (projectWriters pair.1).reads

/-- Ownership and naming fields of `namedProject`. -/
def kindKeys : List Key :=
  kinds.ownership namedProject ++ namedProject.names.map markField

/-- All keys read on an update of `namedProject`: `id`, naming fields, and all ownership fields. -/
def saveKeys : List Key :=
  "@id" :: namedProject.names.map markField ++ kinds.ownershipFields.map markField

/-- The `website` issue with a title added. -/
def titledIssue := queryOf [("@id", "i1"), ("@org_id", "acme"), ("@project_id", "website"),
  ("@title", "The page is slow")]

example :
    kindKeys = ["@org_id", "@id", "@policy_id", "@bound_id"] ∧
    saveKeys = ["@id", "@policy_id", "@bound_id", "@org_id", "@project_id", "@user_id"] := by
  decide

example :
    loadKeys = ["@org_id", "@id"] ∧
    ¬ maySave projectWriters [] namedProject (.update websiteWithAcme websiteRecord) ∧
    maySave projectWriters [] namedProject
      (.update (onlyKeys loadKeys websiteWithAcme) websiteRecord) ∧
    ¬ maySave projectWriters [] namedProject (.update websiteOfAlice websiteRecord) ∧
    maySave projectWriters [] namedProject
      (.update (onlyKeys kindKeys websiteOfAlice) websiteRecord) ∧
    ¬ maySave projectWriters [] namedProject
      (.update (onlyKeys saveKeys websiteWithAcme) websiteRecord) ∧
    ¬ maySave projectWriters [] namedProject
      (.update (onlyKeys saveKeys websiteOfAlice) websiteRecord) ∧
    maySave forAlice [("project", "website")] issue (.update websiteIssue titledIssue) ∧
    ¬ maySave forAlice [("project", "website")] issue
      (.update (onlyKeys ["@id"] websiteIssue) titledIssue) ∧
    ¬ maySave forAlice [("project", "website")] issue
      (.update (onlyKeys (kinds.ownership issue) websiteIssue) titledIssue) ∧
    maySave forAlice [("project", "website")] issue
      (.update (onlyKeys ("@id" :: kinds.ownership issue) websiteIssue) titledIssue) := by
  decide +kernel

example : maySave projectWriters [] namedProject
      (.update (onlyKeys saveKeys websiteWithAcme) websiteRecord) ↔
    maySave projectWriters [] namedProject (.update websiteWithAcme websiteRecord) :=
  Directory.allowsSave_update_onlyKeys (by decide) (by decide) (by decide) (by decide)
    (fun actor scope hheld =>
      (by decide +kernel : ∀ pair ∈ dir.reach alice,
        ∀ key ∈ (projectWriters pair.1).reads, key ∈ saveKeys)
        (actor, scope) (Directory.mem_reach.mpr hheld))
    (by decide +kernel)

/-! ## The stored entity of a remove -/

/-- A project record that carries `project` both by its `id` and by a field. -/
def subProject : EntityKind :=
  { carries := ["org", "project"], recordOf := some "project", names := ["policy_id"] }

/-- The record of `api` lying inside `website`. -/
def storedApi := queryOf [("@id", "api"), ("@org_id", "acme"), ("@project_id", "website")]

example :
    kinds.ownership subProject = ["@org_id", "@id"] ∧
    kinds.ownership subProject.above = ["@org_id", "@project_id"] ∧
    kinds.ownership namedProject = ["@org_id", "@id"] ∧
    kinds.ownership namedProject.above = ["@org_id"] := by decide

example :
    mayRemove projectWriters noLimits subProject storedApi ∧
    ¬ mayRemove projectWriters noLimits subProject
      (onlyKeys (kinds.ownership subProject) storedApi) ∧
    ¬ mayRemove orgRemovers frozen subProject storedApi ∧
    mayRemove orgRemovers frozen subProject (onlyKeys (kinds.ownership subProject) storedApi) ∧
    mayRemove orgRemovers noLimits namedProject
      (onlyKeys (kinds.ownership namedProject) websiteRecord) := by decide +kernel

example : mayRemove orgRemovers frozen subProject
      (onlyKeys (kinds.ownership subProject.above) storedApi) ↔
    mayRemove orgRemovers frozen subProject storedApi :=
  Directory.allowsOperationPlaced_remove_onlyKeys (fun _ h => h)
    (fun actor _ _ key hkey => by
      have : (orgRemovers actor).reads = [] := by unfold orgRemovers; split <;> decide
      rw [this] at hkey; cases hkey)
    (by decide +kernel)

example : ∀ key ∈ kinds.ownership namedProject.above, key ∈ kinds.ownership namedProject :=
  Kinds.ownership_above_subset fun name hrecord => by
    obtain rfl : "project" = name := Option.some.inj hrecord
    decide

end SenecaAccess.ReadsExamples
