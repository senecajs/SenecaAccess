import SenecaAccess.FastPath

/-!
# Worked examples: performance optimisations validated against the permission model

Tests every optimisation side-by-side against the plain reference check
(`Directory.AllowsEntityBounded`, `Directory.visibleBounded`, `Listing.limited`,
`Listing.count`, `Directory.AllowsSave`) on concrete entities and policies:

1. `Condition.normalize`: singleton `oneOf`, contradiction folding, subsumption,
   `OR`-to-`oneOf` factoring, double negation.
2. SQL three-valued `NULL` compilation (`SqlCondition.ofCondition`,
   `SqlStore.toStore`): counterexample for naive SQL `NOT`, and exact SQL
   pushdown, `COUNT`, and `LIMIT` with `IS NULL` guards.
3. Application query conjunction (`Condition.withQuery`, `Keys.listWithQuery`):
   cross-org query served by an `assignee_id` index where access-only planning
   refuses.
4. Bounds pushdown (`Directory.conditionBounded`): frozen project bound folding
   to `Condition.never` (zero store reads), exact bounded `COUNT`/`LIMIT`/`FIRST`
   under `ContextFixesPlaces`, and static column projection `staticBoundedKeys`.
5. Save-side `Helper` overwrite & `Keys.required` enforcement
   (`Helper.write`, `Directory.toStoreWithHelpers`, `Directory.AllowsSaveWithHelpers`).
6. Exact/injective helpers and `FlagHelper` for exclusions (`not`), `oneOf`,
   and `present`.
7. Multi-valued ACL token fields (`TokenStore`, `entityScopeTokens`,
   `requestScopeTokens`): pruning unrelated global roles and sound token pushdown.
8. Cross-record `Mirror` (`@project.archived` mirrored onto `_proj_archived`):
   exact pushdown when synced, plus stale-mirror counterexample.
9. K-way ordered merge, ID deduplication, and multi-branch keyed paging
   (`mergeMany`, `dedupById`, `readPlanPage`, `limitedPlan`, `pageLoop`).
10. Switchable end-to-end master pipeline (`fastVisibleBounded`,
    `fastLimitedBounded`, `fastKeyedLimitedBounded`) tested with BOTH
    `useFastPath = true` and `useFastPath = false`.
-/

namespace SenecaAccess.OptimisationExamples

open Patrun

/-! ## Shared miniature multi-tenant workspace -/

def kinds : Kinds := [
  { name := "org", sort := .carried "org_id" },
  { name := "project", sort := .carried "project_id" },
  { name := "user", sort := .carried "user_id" }
]

def taskKind : EntityKind := { carries := ["org", "project"] }

def alice : Actor := ⟨"user", "alice"⟩
def acme : Actor := ⟨"org", "acme"⟩
def initech : Actor := ⟨"org", "initech"⟩
def p1 : Actor := ⟨"project", "p1"⟩
def p2 : Actor := ⟨"project", "p2"⟩
def frozenProj : Actor := ⟨"project", "frozen"⟩
def acmeEditor : Actor := ⟨"role", "acme_editor"⟩
def initechViewer : Actor := ⟨"role", "initech_viewer"⟩
def globalNotesAdmin : Actor := ⟨"role", "notes_admin"⟩

def dir : Directory where
  scope
    | ⟨"user", "alice"⟩ => some [("user", "alice")]
    | ⟨"org", "acme"⟩ => some [("org", "acme")]
    | ⟨"org", "initech"⟩ => some [("org", "initech")]
    | ⟨"project", "p1"⟩ => some [("org", "acme"), ("project", "p1")]
    | ⟨"project", "p2"⟩ => some [("org", "acme"), ("project", "p2")]
    | ⟨"project", "frozen"⟩ => some [("org", "acme"), ("project", "frozen")]
    | ⟨"role", "acme_editor"⟩ => some [("org", "acme")]
    | ⟨"role", "initech_viewer"⟩ => some [("org", "initech")]
    | ⟨"role", "notes_admin"⟩ => some []
    | _ => none
  memberships := [
    (alice, acmeEditor),
    (alice, initechViewer),
    (alice, globalNotesAdmin)
  ]

def taskLoadPolicy : Policy :=
  (Policy.grant [[("cmd", "load"), ("entity", "task")]])
    |>.excluding [[("@confidential", true)]]

def taskMirroredPolicy : Policy :=
  (Policy.grant [[("cmd", "load"), ("entity", "task")]])
    |>.excluding [[("@confidential", true)], [("@project.archived", true)]]

def taskSavePolicy : Policy :=
  Policy.grant [[("cmd", "save"), ("entity", "task")]]

def notesOnlyPolicy : Policy :=
  Policy.grant [[("cmd", "load"), ("entity", "note")]]

def owned : Actor → Policy
  | ⟨"role", "acme_editor"⟩ => taskLoadPolicy.union taskSavePolicy
  | ⟨"role", "initech_viewer"⟩ => taskLoadPolicy
  | ⟨"role", "notes_admin"⟩ => notesOnlyPolicy
  | _ => Policy.nothing

def ownedMirrored : Actor → Policy
  | ⟨"role", "acme_editor"⟩ => taskMirroredPolicy
  | ⟨"role", "initech_viewer"⟩ => taskMirroredPolicy
  | ⟨"role", "notes_admin"⟩ => notesOnlyPolicy
  | _ => Policy.nothing

def limits : Limits where
  guard := []
  bound
    | ⟨"project", "frozen"⟩ => some Policy.nothing
    | ⟨"org", "acme"⟩ => some (Policy.grant [[("cmd", "load"), ("entity", "task"), ("@status", "open")]])
    | _ => none
  system := Policy.nothing

def noBoundsLimits : Limits where
  guard := []
  bound _ := none
  system := Policy.nothing

def whoAlice : Identification := { user := alice }
def loadTask : Query := queryOf [("cmd", "load"), ("entity", "task")]
def saveTask : Query := queryOf [("cmd", "save"), ("entity", "task")]
def actorFacts : Query := queryOf []
def knownTask : Known :=
  { message := loadTask, actor := actorFacts, records := queryOf [], passed := [] }

-- Concrete task entities (notice `t1` has NO `@confidential` field, i.e., SQL NULL;
-- `"@project."` is `markRecord "project"` marking the related project record as passed).
def t1 : Query := queryOf [
  ("@id", "t1"), ("@org_id", "acme"), ("@project_id", "p1"),
  ("@status", "open"), ("@assignee_id", "alice"),
  ("@project.", true), ("@project.archived", false), ("@_proj_archived", false),
  ("@_not_conf", "yes"), ("@tier", "std"), ("@_tier_tok", "T:std")
]
def t2 : Query := queryOf [
  ("@id", "t2"), ("@org_id", "acme"), ("@project_id", "p1"),
  ("@status", "open"), ("@assignee_id", "bob"), ("@confidential", true),
  ("@project.", true), ("@project.archived", false), ("@_proj_archived", false),
  ("@_not_conf", "no"), ("@tier", "secret"), ("@_tier_tok", "T:secret")
]
def t3 : Query := queryOf [
  ("@id", "t3"), ("@org_id", "acme"), ("@project_id", "p1"),
  ("@status", "closed"), ("@assignee_id", "alice"), ("@confidential", false),
  ("@project.", true), ("@project.archived", false), ("@_proj_archived", false),
  ("@_not_conf", "yes"), ("@tier", "std"), ("@_tier_tok", "T:std")
]
def t4 : Query := queryOf [
  ("@id", "t4"), ("@org_id", "acme"), ("@project_id", "p1"),
  ("@status", "open"), ("@assignee_id", "alice"),
  ("@project.", true), ("@project.archived", true), ("@_proj_archived", true),
  ("@_not_conf", "yes"), ("@tier", "std"), ("@_tier_tok", "T:std")
]
def t5 : Query := queryOf [
  ("@id", "t5"), ("@org_id", "initech"), ("@project_id", "p2"),
  ("@status", "open"), ("@assignee_id", "alice"),
  ("@project.", true), ("@project.archived", false), ("@_proj_archived", false),
  ("@_not_conf", "yes"), ("@tier", "std"), ("@_tier_tok", "T:std")
]
def tFrozen : Query := queryOf [
  ("@id", "t6"), ("@org_id", "acme"), ("@project_id", "frozen"),
  ("@status", "open"), ("@assignee_id", "alice"),
  ("@project.", true), ("@project.archived", false), ("@_proj_archived", false),
  ("@_not_conf", "yes"), ("@tier", "std"), ("@_tier_tok", "T:std")
]

def p1Tasks : List Query := [t1, t2, t3, t4]
def allTasks : List Query := [t1, t2, t3, t4, t5]

def ids (xs : List Query) : List (Option Value) := xs.map fun e => e (markField "id")

def taskRank (e : Query) : Nat :=
  match e (markField "id") with
  | some (.text "t1") => 1
  | some (.text "t2") => 2
  | some (.text "t3") => 3
  | some (.text "t4") => 4
  | some (.text "t5") => 5
  | some (.text "t6") => 6
  | _ => 99

def keyOrder : KeyOrder := []

/-! ## 1. Condition normalisation (`Condition.normalize`) -/

example :
    -- Singleton oneOf folds to equals
    (Condition.oneOf "org_id" ["acme"]).normalize = .equals "org_id" "acme" ∧
    -- Empty oneOf folds to never
    (Condition.oneOf "org_id" []).normalize = .never ∧
    -- Contradictory equalities fold to never
    (Condition.and (.equals "status" "open") (.equals "status" "closed")).normalize = .never ∧
    -- Double negation cancels
    (Condition.not (.not (.equals "status" "open"))).normalize = .equals "status" "open" ∧
    -- Subsumption drops the narrower disjunct
    (Condition.or (.equals "org_id" "acme")
      (.and (.equals "org_id" "acme") (.equals "status" "open"))).normalize =
      .equals "org_id" "acme" ∧
    -- OR-to-oneOf factoring groups equalities on the same field
    (Condition.or (.equals "org_id" "acme") (.equals "org_id" "initech")).normalize =
      .oneOf "org_id" ["acme", "initech"] := by
  decide +kernel

/-! ## 2. SQL three-valued `NULL` compilation (`SqlCondition`, `SqlStore`) -/

-- `t1` has NO `@confidential` field (SQL NULL).
-- Naive SQL `NOT (confidential = true)` evaluates to `none` (UNKNOWN) and DROPS `t1`,
-- whereas compiled `SqlCondition.ofCondition` evaluates to `some true` and matches the plain check!
example :
    let cond := Condition.not (.equals "confidential" true)
    let naiveSql := SqlCondition.not (.eq "confidential" true)
    let compiledSql := SqlCondition.ofCondition cond
    t1 (markField "confidential") = none ∧
    cond.Holds t1 ∧
    naiveSql.eval3 t1 = none ∧
    ¬ naiveSql.Holds t1 ∧
    compiledSql.eval3 t1 = some true ∧
    compiledSql.Holds t1 ∧
    ids (SqlStore.exact.toStore.read p1Tasks cond) = ids [t1, t3, t4] ∧
    (SqlStore.exact.toStore.read p1Tasks cond).length =
      Listing.count (fun e => cond.holds e) p1Tasks := by
  dsimp only [SqlCondition.Holds]
  decide

/-! ## 3. Application query conjunction (`Condition.withQuery`, `Keys.listWithQuery`) -/

def assigneeKeys : Keys where
  indexes := [{ partition := ["assignee_id"] }]
  required := ["id"]

-- Without the app query, the access condition fixes `org_id` (no index on `org_id`), so
-- `Keys.plan` refuses (`none`). With `appQuery := equals "assignee_id" "alice"`,
-- `Keys.listWithQuery` plans on the `assignee_id` index and matches the plain check!
example :
    let accessCond := dir.declaredConditionIn kinds owned alice [] taskKind knownTask []
    let appQuery := Condition.equals "assignee_id" "alice"
    assigneeKeys.plan accessCond.parts = none ∧
    (assigneeKeys.plan (appQuery.withQuery accessCond).parts).isSome = true ∧
    (assigneeKeys.listWithQuery Store.exact allTasks appQuery accessCond []
      (fun e => decide (dir.AllowsEntityIn kinds owned alice [] taskKind loadTask actorFacts e))).map ids =
      some (ids (dir.visibleIn kinds owned alice [] taskKind loadTask actorFacts
        (allTasks.filter fun e => decide (appQuery.Holds e)))) := by
  decide +kernel

/-! ## 4. Bounds pushdown, zero-read short-circuiting, exact COUNT/LIMIT, and static projection -/

-- Frozen project bound folds `conditionBounded` to `Condition.never` → 0 DB reads!
example :
    let frozenCtx : Scope := [("org", "acme"), ("project", "frozen")]
    dir.conditionBounded kinds owned limits whoAlice frozenCtx taskKind knownTask [] = .never ∧
    dir.visibleBounded kinds owned limits whoAlice frozenCtx taskKind loadTask actorFacts
      [tFrozen] = [] := by
  decide +kernel

-- In context `[("org", "acme"), ("project", "p1")]`, `ContextFixesPlaces` holds,
-- the org bound `status = open` pushes down into `conditionBounded`, and
-- `SqlStore.exact.toStore.read` gives exact list, exact COUNT, exact LIMIT, and exact FIRST!
def p1Ctx : Scope := [("org", "acme"), ("project", "p1")]

theorem p1Cond_eq :
    dir.conditionBounded kinds owned limits whoAlice p1Ctx taskKind knownTask [] =
      .and (.equals "org_id" "acme")
        (.and (.equals "project_id" "p1")
          (.and (.not (.equals "confidential" true)) (.equals "status" "open"))) := by
  decide +kernel

example :
    let cond := dir.conditionBounded kinds owned limits whoAlice p1Ctx taskKind knownTask []
    let sqlStore := SqlStore.exact.toStore
    let plainCheck := fun e => decide (dir.AllowsEntityBounded kinds owned limits whoAlice
      p1Ctx taskKind loadTask actorFacts e)
    kinds.ContextFixesPlaces (dir.withinContext p1Ctx) taskKind ∧
    ids (sqlStore.read p1Tasks cond) = ids [t1, t4] ∧
    ids (dir.visibleBounded kinds owned limits whoAlice p1Ctx taskKind loadTask actorFacts p1Tasks) =
      ids [t1, t4] ∧
    (sqlStore.read p1Tasks cond).length = Listing.count plainCheck p1Tasks ∧
    ids ((sqlStore.read p1Tasks cond).take 1) = ids (Listing.limited plainCheck 1 p1Tasks) ∧
    (sqlStore.read p1Tasks cond).head?.map (fun e => e (markField "id")) =
      (Listing.first plainCheck p1Tasks).map (fun e => e (markField "id")) ∧
    -- Static column projection under bounds preserves the visible list (exact length on
    -- `staticBoundedKeys`, and exact `ids` when `id` is projected alongside `staticBoundedKeys`)
    (dir.visibleBounded kinds owned limits whoAlice p1Ctx taskKind loadTask actorFacts
      (p1Tasks.map (onlyKeys (dir.staticBoundedKeys kinds owned limits whoAlice p1Ctx taskKind)))).length =
      2 ∧
    ids (dir.visibleBounded kinds owned limits whoAlice p1Ctx taskKind loadTask actorFacts
      (p1Tasks.map (onlyKeys (markField "id" :: dir.staticBoundedKeys kinds owned limits whoAlice p1Ctx taskKind)))) =
      ids [t1, t4] := by
  dsimp only
  rw [p1Cond_eq]
  decide

/-! ## 5. Save-side `Helper` overwrite & `Keys.required` enforcement -/

def orgStatusHelper : Helper where
  name := "_org_status"
  fields := ["org_id", "status"]
  token
    | [.text o, .text s] => some (.text (o ++ "#" ++ s))
    | _ => none

-- Client sends a SPOOFED `@_org_status = "fake"`; `toStoreWithHelpers` overwrites it to `"acme#open"`.
def spoofedCreate : Save := .create (queryOf [
  ("@id", "t_new"), ("@org_id", "acme"), ("@project_id", "p1"),
  ("@status", "open"), ("@_org_status", "fake")
])
def missingIdCreate : Save := .create (queryOf [
  ("@org_id", "acme"), ("@project_id", "p1"), ("@status", "open")
])

example :
    let p1Ctx : Scope := [("org", "acme"), ("project", "p1")]
    let stored := dir.toStoreWithHelpers kinds alice p1Ctx taskKind [orgStatusHelper] spoofedCreate
    stored (markField "_org_status") = some (.text "acme#open") ∧
    orgStatusHelper.Exact stored ∧
    orgStatusHelper.Carries stored ∧
    assigneeKeys.Carries stored ∧
    dir.AllowsSaveWithHelpers kinds owned noBoundsLimits (fun _ => none) assigneeKeys
      [orgStatusHelper] whoAlice p1Ctx taskKind saveTask actorFacts spoofedCreate ∧
    -- Missing `Keys.required` (`id`) is refused!
    ¬ dir.AllowsSaveWithHelpers kinds owned noBoundsLimits (fun _ => none) assigneeKeys
      [orgStatusHelper] whoAlice p1Ctx taskKind saveTask actorFacts missingIdCreate := by
  decide

/-! ## 6. Exact/injective helpers and `FlagHelper` for exclusions -/

def tierHelper : Helper where
  name := "_tier_tok"
  fields := ["tier"]
  token
    | [.text s] => some (.text ("T:" ++ s))
    | _ => none

def notConfFlag : FlagHelper where
  name := "_not_conf"
  flagValue := "yes"
  predicate := .not (.equals "confidential" true)

def flagKeys : Keys where
  indexes := [{ partition := ["_not_conf"] }]
  required := ["id"]

example :
    -- Injective exact helper preserves `not (equals ...)` on both `t1` (std) and `t2` (secret)
    tierHelper.Exact t1 ∧ tierHelper.Exact t2 ∧
    ((Condition.not (.equals "_tier_tok" "T:secret")).Holds t1 ↔
      (Condition.not (.equals "tier" "secret")).Holds t1) ∧
    ((Condition.not (.equals "_tier_tok" "T:secret")).Holds t2 ↔
      (Condition.not (.equals "tier" "secret")).Holds t2) ∧
    -- FlagHelper carries the exclusion on all tasks and makes it partition-key-servable!
    (∀ e ∈ p1Tasks, notConfFlag.Carries e) ∧
    flagKeys.canServe { partition := ["_not_conf"] } (notConfFlag.rewrite notConfFlag.predicate) = true ∧
    (∀ e ∈ p1Tasks, (notConfFlag.rewrite notConfFlag.predicate).Holds e ↔
      notConfFlag.predicate.Holds e) := by
  decide

/-! ## 7. Multi-valued ACL token fields (`TokenStore` + `scopeTokenScheme`) -/

def scopeTokenStore : TokenStore where
  entityTokens := entityScopeTokens kinds taskKind
  gives req entity := decide (∃ t ∈ req, t ∈ entityScopeTokens kinds taskKind entity)

-- Alice has `globalNotesAdmin` (scope `[]`) for `note`, and org-scoped roles for `task`.
-- `requestScopeTokens` prunes `globalNotesAdmin` so `"*"` is NOT queried for `task`,
-- and `scopeTokenStore.readTokens` + plain check matches `visibleBounded`!
example :
    let reqTokens := dir.requestScopeTokens kinds
      (dir.guarded limits.guard owned alice loadTask) alice taskKind knownTask []
    globalScopeToken ∉ reqTokens ∧
    pairScopeToken "org" "acme" ∈ reqTokens ∧
    pairScopeToken "org" "initech" ∈ reqTokens ∧
    ids (dir.visibleBounded kinds owned limits whoAlice [] taskKind loadTask actorFacts
      (scopeTokenStore.readTokens allTasks reqTokens)) =
      ids (dir.visibleBounded kinds owned limits whoAlice [] taskKind loadTask actorFacts
        allTasks) := by
  decide +kernel

/-! ## 8. Cross-record `Mirror` (`@project.archived` → `_proj_archived`) -/

def archivedMirror : Mirror where
  field := "_proj_archived"
  record := "project"
  sourceField := "archived"

-- Stale entity where `@project.archived = true` (excluded!) but `_proj_archived = false` (stale!)
def tStale : Query := queryOf [
  ("@id", "t_stale"), ("@org_id", "acme"), ("@project_id", "p1"),
  ("@status", "open"), ("@project.", true),
  ("@project.archived", true), ("@_proj_archived", false)
]

example :
    let p1Ctx : Scope := [("org", "acme"), ("project", "p1")]
    let mirCond := dir.mirroredConditionBounded kinds ownedMirrored limits whoAlice p1Ctx
      taskKind knownTask [] [archivedMirror]
    -- Synced entities: `t4` (`archived = true`) is excluded at the store level (`t1` alone returned!)
    (∀ e ∈ p1Tasks, archivedMirror.Synced e) ∧
    ids (SqlStore.exact.toStore.read p1Tasks mirCond) = ids [t1] ∧
    ids (dir.visibleBounded kinds ownedMirrored limits whoAlice p1Ctx taskKind loadTask actorFacts
      p1Tasks) = ids [t1] ∧
    -- Stale mirror counterexample: `Synced` fails on `tStale`, so the plain check refuses it
    -- even though the mirrored condition holds on the stale column (showing why post-check or
    -- freshness is essential).
    ¬ archivedMirror.Synced tStale ∧
    mirCond.Holds tStale ∧
    ¬ dir.AllowsEntityBounded kinds ownedMirrored limits whoAlice p1Ctx taskKind loadTask
      actorFacts tStale := by
  decide +kernel

/-! ## 9. K-way ordered merge, ID deduplication, and multi-branch keyed paging -/

def orgStatusKeys : Keys where
  indexes := [{ partition := ["org_id"] }, { partition := ["assignee_id"] }]
  required := ["id"]

def overlapClauses : List Condition := [.equals "org_id" "acme", .equals "assignee_id" "alice"]
def overlapReads : List KeyedRead := (orgStatusKeys.plan overlapClauses).getD []

-- Two overlapping clauses: `org_id = acme` and `assignee_id = alice` both match `t1`, `t3`, `t4`.
-- `mergeMany` returns each entity ONCE in exact global rank order; `limitedPlan` and `pageLoop`
-- both equal `Listing.limited`!
example :
    let check := fun e => decide (dir.AllowsEntityBounded kinds owned noBoundsLimits whoAlice
      [] taskKind loadTask actorFacts e)
    let merged := mergeMany taskRank
      (overlapReads.map fun r => allTasks.filter (r.gives orgStatusKeys Store.exact))
    (orgStatusKeys.plan overlapClauses).isSome = true ∧
    ids merged = ids allTasks ∧
    ids (dedupById [] merged) = ids allTasks ∧
    ids (limitedPlan taskRank orgStatusKeys Store.exact allTasks overlapReads check 2) =
      ids (Listing.limited check 2 allTasks) ∧
    ids (pageLoop taskRank orgStatusKeys Store.exact allTasks overlapReads check 2 [] 0 [2, 4, 5]) =
      ids (Listing.limited check 2 allTasks) := by
  decide +kernel

/-! ## 10. Switchable end-to-end master pipeline (`useFastPath = true` vs `false`) -/

example :
    let p1Ctx : Scope := [("org", "acme"), ("project", "p1")]
    let appQuery := Condition.equals "assignee_id" "alice"
    let sqlStore := SqlStore.exact.toStore
    let fastTrue := dir.fastVisibleBounded true keyOrder dir kinds owned owned limits whoAlice
      p1Ctx taskKind knownTask [] [archivedMirror] appQuery sqlStore p1Tasks
    let fastFalse := dir.fastVisibleBounded false keyOrder dir kinds owned owned limits whoAlice
      p1Ctx taskKind knownTask [] [archivedMirror] appQuery sqlStore p1Tasks
    let fastMirTrue := dir.fastVisibleBounded true keyOrder dir kinds ownedMirrored ownedMirrored
      limits whoAlice p1Ctx taskKind knownTask [] [archivedMirror] appQuery sqlStore p1Tasks
    let fastMirFalse := dir.fastVisibleBounded false keyOrder dir kinds ownedMirrored ownedMirrored
      limits whoAlice p1Ctx taskKind knownTask [] [archivedMirror] appQuery sqlStore p1Tasks
    let fastLimTrue := dir.fastLimitedBounded true keyOrder dir kinds owned owned limits whoAlice
      p1Ctx taskKind knownTask [] [archivedMirror] appQuery sqlStore p1Tasks 1
    let fastLimFalse := dir.fastLimitedBounded false keyOrder dir kinds owned owned limits whoAlice
      p1Ctx taskKind knownTask [] [archivedMirror] appQuery sqlStore p1Tasks 1
    let fastKeyedTrue := dir.fastKeyedLimitedBounded true keyOrder taskRank assigneeKeys []
      dir kinds owned owned limits whoAlice p1Ctx taskKind knownTask [] [archivedMirror]
      appQuery sqlStore p1Tasks 1
    let fastKeyedFalse := dir.fastKeyedLimitedBounded false keyOrder taskRank assigneeKeys []
      dir kinds owned owned limits whoAlice p1Ctx taskKind knownTask [] [archivedMirror]
      appQuery sqlStore p1Tasks 1
    ids fastTrue = ids fastFalse ∧
    ids fastTrue = ids [t1, t4] ∧
    ids fastMirTrue = ids fastMirFalse ∧
    ids fastMirTrue = ids [t1] ∧
    ids fastLimTrue = ids fastLimFalse ∧
    ids fastLimTrue = ids [t1] ∧
    ids fastKeyedTrue = ids fastKeyedFalse ∧
    ids fastKeyedTrue = ids [t1] := by
  decide +kernel

end SenecaAccess.OptimisationExamples
