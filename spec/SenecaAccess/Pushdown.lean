import SenecaAccess.Normalize
import SenecaAccess.Limited
import SenecaAccess.Reads

/-!
# Application query conjunction, bounds pushdown, and static projection

The earlier modules derive a store condition from the user's reach and the
context (`Directory.declaredConditionIn`), and leave three sources of
performance on the table:

1. **Application query conjunction (`Condition.withQuery`,
   `Keys.listWithQuery`).** A keyed store plans a list from the clauses of
   the condition it is given (`Keys.plan`). When the access condition alone
   leaves a partition key unfixed (for example, a cross-organisation query
   filtered by `assignee_id = u0`), access-only planning refuses the list even
   though the application's own query fixes a declared index's partition key.
   Conjoining the application's query with the access condition simplified
   under the query's fixed equalities (`Condition.withQuery`), and normalizing,
   gives a single condition whose clauses carry both the query's fixed keys
   and the access constraints, without changing the list.
2. **Request-known and context-known bounds pushdown
   (`Directory.requestBounds`, `Directory.conditionBounded`,
   `Directory.sufficientBounded`).** `Directory.visibleBounded_read_declaredConditionIn`
   pushes down only the guarded reach policy, leaving every bound (place
   bounds, user bound, staff bound, and credential bound) to the post-read
   check. Because of that, a frozen project or read-only user bound still
   reads rows from the store, and a bounded list can never be proved exact
   for store-side `COUNT` or `LIMIT`. Here we derive the bounds already known
   from the request and context (`Directory.requestBounds`), conjoin their
   conditions into `Directory.conditionBounded` (normalized), and prove:
   - **Soundness** (`Directory.holds_conditionBounded_of_allowsEntityBounded`,
     `Directory.visibleBounded_read_conditionBounded`).
   - **Zero-read short-circuiting** (`Directory.not_allowsEntityBounded_of_conditionBounded_never`,
     `Directory.visibleBounded_eq_nil_of_conditionBounded_never`): whenever
     `conditionBounded` normalizes to `Condition.never` (for instance, a
     frozen project bound, a refusing user or staff bound, or an empty/mismatched
     credential bound), no entity can be allowed and the store need not be
     read at all.
   - **Exactness under context-fixed places** (`Kinds.ContextFixesPlaces`,
     `Directory.allowsEntityBounded_iff_holds_conditionBounded`,
     `Directory.read_conditionBounded_eq_visibleBounded`): when the context
     fixes every non-user carried kind that the entity kind carries, and the
     pinned reach policy and request bounds are covered with the declarations,
     `conditionBounded` is exact for `AllowsEntityBounded`, enabling exact
     store-side `COUNT`, `LIMIT`, and `FIRST` under bounds
     (`Directory.length_read_conditionBounded_eq_count`,
     `Directory.take_read_conditionBounded_eq_limited`,
     `Directory.head?_read_conditionBounded_eq_first`).
   - **Keyed index planning under bounds**
     (`Directory.listBounded_conditionBounded_eq_some`,
     `Directory.listBounded_withQuery_eq_some`).
3. **Static column projection under bounds (`Directory.staticBoundedKeys`).**
   `Directory.visibleBounded_onlyKeys` asks for every key read by every bound
   that applies to any entity in the list, without saying how to compute that
   key set before reading. Under `Kinds.ContextFixesPlaces` (or with an
   explicit superset `extraBoundKeys` covering any unfixed places' bounds),
   `Directory.staticBoundedKeys` computes the exact column set up front before
   querying the store (`Directory.visibleBounded_onlyKeys_context`,
   `Directory.visibleBounded_onlyKeys_of_superset`).
-/

namespace SenecaAccess

open Patrun

/-! ## Application query conjunction and index planning -/

namespace Condition

variable {appQuery accessCond : Condition} {entity : Query}

/--
**Conjoin an application query with an access condition**, propagating the
application query's top-level fixed equalities into the access condition and
normalizing the result. This lets index planning use partition/sort keys fixed
by either the application query or the access condition, and lets
contradictions between them fold to `Condition.never`.
-/
def withQuery (appQuery accessCond : Condition) : Condition :=
  (appQuery.and (accessCond.given appQuery.fixed)).normalize

/-- An entity satisfies `appQuery.withQuery accessCond` exactly when it
satisfies both the application query and the access condition. -/
theorem holds_withQuery_iff :
    (appQuery.withQuery accessCond).Holds entity ↔
      appQuery.Holds entity ∧ accessCond.Holds entity := by
  unfold withQuery
  rw [holds_normalize_iff, holds_and_iff]
  constructor
  · rintro ⟨happ, hacc⟩
    exact ⟨happ, (holds_given_iff (holds_fixed happ)).mp hacc⟩
  · rintro ⟨happ, hacc⟩
    exact ⟨happ, (holds_given_iff (holds_fixed happ)).mpr hacc⟩

/-- Conjoining two well-named conditions produces a well-named condition. -/
theorem WellNamed.withQuery (happ : appQuery.WellNamed) (hacc : accessCond.WellNamed) :
    (appQuery.withQuery accessCond).WellNamed :=
  WellNamed.normalize (wellNamed_and.mpr ⟨happ, hacc.given _⟩)

/-- If `accessCond` is sound for `check` among entities matching `appQuery`,
then `appQuery.withQuery accessCond` is sound for "matches `appQuery` and
passes `check`" among all entities. -/
theorem SoundOn.withQuery {entities : List Query} {check : Query → Prop}
    (hsound : accessCond.SoundOn check (entities.filter fun entity => decide (appQuery.Holds entity))) :
    (appQuery.withQuery accessCond).SoundOn
      (fun entity => appQuery.Holds entity ∧ check entity) entities := by
  intro entity hmem ⟨happ, hcheck⟩
  exact holds_withQuery_iff.mpr
    ⟨happ, hsound entity (List.mem_filter.mpr ⟨hmem, decide_eq_true happ⟩) hcheck⟩

end Condition

namespace Store

/--
**Reading a store with `appQuery.withQuery accessCond`** and then checking
both the application query and the access check returns the exact plain list
of entities matching `appQuery` that pass `check`.
-/
theorem filter_read_withQuery {store : Store} {entities : List Query}
    {appQuery accessCond : Condition} {check : Query → Bool}
    (hkeeps : store.Keeps) (happ : appQuery.WellNamed) (hacc : accessCond.WellNamed)
    (hsound : accessCond.SoundOn (fun entity => check entity = true)
      (entities.filter fun entity => decide (appQuery.Holds entity))) :
    (store.read entities (appQuery.withQuery accessCond)).filter
        (fun entity => decide (appQuery.Holds entity) && check entity) =
      (entities.filter fun entity => decide (appQuery.Holds entity)).filter check := by
  have hsound' : (appQuery.withQuery accessCond).SoundOn
      (fun entity => (decide (appQuery.Holds entity) && check entity) = true) entities := by
    intro entity hmem hboth
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hboth
    exact Condition.SoundOn.withQuery hsound entity hmem ⟨of_decide_eq_true h1, h2⟩
  rw [filter_read hkeeps (happ.withQuery hacc) hsound', List.filter_filter]
  apply List.filter_congr
  intro entity _
  exact Bool.and_comm _ _

end Store

namespace Keys

/--
**A keyed list planned from an application query conjoined with an access
condition**, optionally enriched with helper fields. Each clause of
`(appQuery.withQuery accessCond).parts` gets the helper pairs and is planned
against the declared indexes, and every read entity is checked against both
`appQuery` and `check`.
-/
def listWithQuery (keys : Keys) (store : Store) (entities : List Query)
    (appQuery accessCond : Condition) (helpers : List Helper) (check : Query → Bool) :
    Option (List Query) :=
  keys.list store entities
    ((appQuery.withQuery accessCond).parts.map (Helper.addAll helpers))
    (fun entity => decide (appQuery.Holds entity) && check entity)

/--
**A keyed list planned with an application query is the plain check's list.**
When the application query fixes a partition key that the access condition
alone did not fix, `Keys.listWithQuery` can succeed with an index plan and
still produce the exact plain list of entities matching `appQuery` that pass
`check`.
-/
theorem listWithQuery_eq_some {keys : Keys} {store : Store} {entities : List Query}
    {appQuery accessCond : Condition} {helpers : List Helper} {check : Query → Bool}
    {answer : List Query}
    (hkeeps : store.Keeps) (happ : appQuery.WellNamed) (hacc : accessCond.WellNamed)
    (hnames : ∀ helper ∈ helpers, isFieldName helper.name = true)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hhelpers : ∀ entity ∈ entities, ∀ helper ∈ helpers, helper.Carries entity)
    (hsound : accessCond.SoundOn (fun entity => check entity = true)
      (entities.filter fun entity => decide (appQuery.Holds entity)))
    (hlist : keys.listWithQuery store entities appQuery accessCond helpers check = some answer) :
    answer = (entities.filter fun entity => decide (appQuery.Holds entity)).filter check := by
  have hsound' : (appQuery.withQuery accessCond).SoundOn
      (fun entity => (decide (appQuery.Holds entity) && check entity) = true) entities := by
    intro entity hmem hboth
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hboth
    exact Condition.SoundOn.withQuery hsound entity hmem ⟨of_decide_eq_true h1, h2⟩
  have heq := Helper.list_addAll_eq_some hkeeps hnames
    (fun _ hpart => (happ.withQuery hacc).of_mem_parts hpart)
    hcarries hhelpers hsound'.parts hlist
  rw [heq, List.filter_filter]
  apply List.filter_congr
  intro entity _
  exact Bool.and_comm _ _

end Keys

/-! ## Request-known and context-known bounds -/

namespace Kinds

/--
**The context fixes every place of an entity kind** when every non-user
carried kind that `entityKind` carries is named in `within`. Under this
condition, every entity that is within `within` has its full set of
`Directory.entityPlaces` determined statically from the context before any
row is read from the store.
-/
def ContextFixesPlaces (kinds : Kinds) (within : Scope) (entityKind : EntityKind) : Prop :=
  ∀ name, name ≠ userKind → (kinds.fieldOf entityKind name).isSome = true →
    ∃ id, (name, id) ∈ within

/-- `ContextFixesPlaces` is decidable, since only kinds configured in `kinds`
have `(kinds.fieldOf entityKind name).isSome = true`. -/
theorem contextFixesPlaces_iff {kinds : Kinds} {within : Scope} {entityKind : EntityKind} :
    kinds.ContextFixesPlaces within entityKind ↔
      ∀ kind ∈ kinds, kind.name ≠ userKind → (kinds.fieldOf entityKind kind.name).isSome = true →
        ∃ pair ∈ within, pair.1 = kind.name := by
  constructor
  · intro h kind _ hne hfield
    obtain ⟨id, hmem⟩ := h kind.name hne hfield
    exact ⟨(kind.name, id), hmem, rfl⟩
  · intro h name hne hfield
    obtain ⟨kind, hmem, hname⟩ := mem_names_of_fieldOf_isSome hfield
    rw [← hname] at hne hfield
    obtain ⟨pair, hpair, hfst⟩ := h kind hmem hne hfield
    refine ⟨pair.2, ?_⟩
    rw [← hname, ← hfst]
    exact hpair

instance decidableContextFixesPlaces (kinds : Kinds) (within : Scope) (entityKind : EntityKind) :
    Decidable (kinds.ContextFixesPlaces within entityKind) :=
  decidable_of_iff _ contextFixesPlaces_iff.symm

end Kinds

namespace Policy

/-- Every key read by `Policy.merge policies` is read by some member policy. -/
theorem mem_reads_merge {policies : List Policy} {key : Key}
    (hmem : key ∈ (Policy.merge policies).reads) :
    ∃ policy ∈ policies, key ∈ policy.reads := by
  induction policies with
  | nil =>
    simp [Policy.merge, Policy.reads, Policy.keys, Policy.patterns,
      Policy.excludedRecords, Policy.exclusions] at hmem
  | cons head tail ih =>
    have hstep : Policy.merge (head :: tail) = Policy.union head (Policy.merge tail) := rfl
    rw [hstep] at hmem
    unfold Policy.reads at hmem
    rcases List.mem_append.mp hmem with hkey | hrec
    · obtain ⟨hkey, hsrc⟩ := List.mem_filter.mp hkey
      unfold Policy.keys at hkey
      rw [Policy.patterns, List.flatMap_append, List.mem_append] at hkey
      rcases hkey with hhead | htail
      · exact ⟨head, List.mem_cons_self,
          List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hhead, hsrc⟩))⟩
      · obtain ⟨p, hp, hpreads⟩ := ih (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨htail, hsrc⟩)))
        exact ⟨p, List.mem_cons_of_mem _ hp, hpreads⟩
    · obtain ⟨recName, hrec', rfl⟩ := List.mem_map.mp hrec
      unfold Policy.excludedRecords at hrec'
      obtain ⟨hrec'', hne⟩ := List.mem_filter.mp hrec'
      rw [Policy.exclusions, List.flatMap_append, List.mem_append] at hrec''
      rcases hrec'' with hhead | htail
      · exact ⟨head, List.mem_cons_self,
          List.mem_append.mpr (.inr (List.mem_map.mpr ⟨recName,
            List.mem_filter.mpr ⟨hhead, hne⟩, rfl⟩))⟩
      · obtain ⟨p, hp, hpreads⟩ := ih (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨recName,
            List.mem_filter.mpr ⟨htail, hne⟩, rfl⟩)))
        exact ⟨p, List.mem_cons_of_mem _ hp, hpreads⟩

end Policy

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy} {limits : Limits}
variable {who : Identification} {user place : Actor} {context : Scope}
variable {entityKind : EntityKind} {message acting entity : Query}
variable {known : Known} {declared : List Declaration} {entities : List Query}
variable {store : Store}

/--
**The places named directly by the context for an entity kind**: every pair
`(k, id)` in `dir.withinContext context` for a non-user carried kind `k` that
`entityKind` carries.
-/
def contextNamedPlaces (dir : Directory) (kinds : Kinds) (context : Scope)
    (entityKind : EntityKind) : List Actor :=
  (dir.withinContext context).filterMap fun pair =>
    if pair.1 ≠ userKind && (kinds.fieldOf entityKind pair.1).isSome then
      some ⟨pair.1, pair.2⟩
    else none

/-- Membership in `contextNamedPlaces`. -/
theorem mem_contextNamedPlaces :
    place ∈ dir.contextNamedPlaces kinds context entityKind ↔
      place.kind ≠ userKind ∧ (kinds.fieldOf entityKind place.kind).isSome = true ∧
        (place.kind, place.id) ∈ dir.withinContext context := by
  unfold contextNamedPlaces
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨pair, hmem, hsome⟩
    split at hsome
    · rename_i hcond
      cases hsome
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hcond.1, hcond.2, hmem⟩
    · cases hsome
  · rintro ⟨hne, hfield, hmem⟩
    refine ⟨(place.kind, place.id), hmem, ?_⟩
    simp only [hne, ne_eq, not_false_eq_true, decide_true, hfield, Bool.and_self, ↓reduceIte]

/--
**The places whose bounds are known from the context alone**: the places named
by `dir.withinContext context` for `entityKind`, together with every place
given by the directory records of those places.
-/
def contextPlaces (dir : Directory) (kinds : Kinds) (context : Scope)
    (entityKind : EntityKind) : List Actor :=
  let named := dir.contextNamedPlaces kinds context entityKind
  addNew named (named.flatMap (dir.placesAbove kinds))

/-- Membership in `contextPlaces`. -/
theorem mem_contextPlaces :
    place ∈ dir.contextPlaces kinds context entityKind ↔
      place ∈ dir.contextNamedPlaces kinds context entityKind ∨
        ∃ named ∈ dir.contextNamedPlaces kinds context entityKind,
          ∃ scope, dir.scope named = some scope ∧ place ∈ kinds.placesOf scope := by
  unfold contextPlaces
  dsimp only
  rw [mem_addNew, List.mem_flatMap]
  simp only [mem_placesAbove]

/-- Every place named by the context for `entityKind` is named by every entity
within the context. -/
theorem mem_places_of_mem_contextNamedPlaces
    (hwithin : kinds.Within (dir.withinContext context) entityKind entity)
    (hmem : place ∈ dir.contextNamedPlaces kinds context entityKind) :
    place ∈ kinds.places entityKind entity := by
  obtain ⟨hne, hfield, hpair⟩ := mem_contextNamedPlaces.mp hmem
  exact Kinds.mem_places.mpr ⟨hne, hwithin (place.kind, place.id) hpair hfield⟩

/-- **Every context-known place is a place whose bound applies to every entity
within the context.** -/
theorem mem_entityPlaces_of_mem_contextPlaces
    (hwithin : kinds.Within (dir.withinContext context) entityKind entity)
    (hmem : place ∈ dir.contextPlaces kinds context entityKind) :
    place ∈ dir.entityPlaces kinds entityKind entity := by
  rcases mem_contextPlaces.mp hmem with hnamed | ⟨named, hnamed, scope, hscope, habove⟩
  · exact mem_entityPlaces_of_mem_places (mem_places_of_mem_contextNamedPlaces hwithin hnamed)
  · exact mem_entityPlaces_of_above
      (mem_places_of_mem_contextNamedPlaces hwithin hnamed) hscope habove

/-- When the context fixes every non-user carried kind of `entityKind`, every
place named by an entity within the context is already in `contextNamedPlaces`. -/
theorem mem_contextNamedPlaces_of_mem_places
    (hfixes : kinds.ContextFixesPlaces (dir.withinContext context) entityKind)
    (hwithin : kinds.Within (dir.withinContext context) entityKind entity)
    (hmem : place ∈ kinds.places entityKind entity) :
    place ∈ dir.contextNamedPlaces kinds context entityKind := by
  obtain ⟨hne, hcarried⟩ := Kinds.mem_places.mp hmem
  have hfield : (kinds.fieldOf entityKind place.kind).isSome = true := by
    unfold Kinds.carriedId at hcarried
    cases hf : kinds.fieldOf entityKind place.kind with
    | none => simp [hf] at hcarried
    | some _ => rfl
  obtain ⟨id, hpair⟩ := hfixes place.kind hne hfield
  have hid : kinds.carriedId entityKind entity place.kind = some id :=
    hwithin (place.kind, id) hpair hfield
  rw [hcarried] at hid
  have heq : place.id = id := Option.some.inj hid
  exact mem_contextNamedPlaces.mpr ⟨hne, hfield, heq ▸ hpair⟩

/-- **When the context fixes all places of `entityKind`, `contextPlaces` and
`entityPlaces` contain the exact same actors for every entity within the
context.** -/
theorem mem_entityPlaces_iff_mem_contextPlaces
    (hfixes : kinds.ContextFixesPlaces (dir.withinContext context) entityKind)
    (hwithin : kinds.Within (dir.withinContext context) entityKind entity) :
    place ∈ dir.entityPlaces kinds entityKind entity ↔
      place ∈ dir.contextPlaces kinds context entityKind := by
  constructor
  · intro hmem
    rcases mem_entityPlaces.mp hmem with hnamed | ⟨named, hnamed, scope, hscope, habove⟩
    · exact mem_contextPlaces.mpr (.inl (mem_contextNamedPlaces_of_mem_places hfixes hwithin hnamed))
    · exact mem_contextPlaces.mpr
        (.inr ⟨named, mem_contextNamedPlaces_of_mem_places hfixes hwithin hnamed, scope, hscope, habove⟩)
  · exact mem_entityPlaces_of_mem_contextPlaces hwithin

/--
**The bounds known from the request and context alone, before any entity is
read**: the bounds of `contextPlaces`, the acting user's bound, the staff
member's bound (or `Policy.nothing` when the staff member has no record), and
the credential's pinned-and-merged entity bound.
-/
def requestBounds (dir : Directory) (kinds : Kinds) (limits : Limits) (who : Identification)
    (context : Scope) (entityKind : EntityKind) : List Policy :=
  (dir.contextPlaces kinds context entityKind).filterMap
      (dir.placeBound limits.bound (fun _ => True)) ++
    ((limits.bound who.user).toList ++
      (dir.staffBounds limits.bound who.staff ++
        (who.credential.map (credentialPinnedEntity kinds entityKind)).toList))

/-- The pinned-and-merged credential bound is definable when every part's
policy is definable and the configuration is well named. -/
theorem definable_credentialPinnedEntity {parts : List (Scope × Policy)}
    (hparts : ∀ part ∈ parts, part.2.Definable) (hwell : kinds.WellNamed) :
    (credentialPinnedEntity kinds entityKind parts).Definable := by
  apply Policy.Definable.merge
  intro policy hmem
  obtain ⟨part, hpart, rfl⟩ := List.mem_map.mp hmem
  exact (hparts part hpart).pinnedEntity hwell

/-- Every policy in `requestBounds` is definable when each stored bound and
credential part policy is definable and the configuration is well named. -/
theorem definable_requestBounds
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed) :
    ∀ policy ∈ dir.requestBounds kinds limits who context entityKind, policy.Definable := by
  intro policy hmem
  unfold requestBounds at hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · obtain ⟨place, _, hsome⟩ := List.mem_filterMap.mp hmem
    unfold placeBound at hsome
    split at hsome
    · cases hsome; exact Policy.definable_nothing
    · split at hsome
      · exact hbound place policy hsome
      · cases hsome
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hbound who.user policy (Option.mem_toList.mp hmem)
  rcases List.mem_append.mp hmem with hmem | hmem
  · cases hstaff : who.staff with
    | none => simp [staffBounds, hstaff] at hmem
    | some member =>
      simp only [staffBounds, hstaff] at hmem
      split at hmem
      · exact hbound member policy (Option.mem_toList.mp hmem)
      · rw [List.mem_singleton.mp hmem]; exact Policy.definable_nothing
  · cases hcred : who.credential with
    | none => simp [hcred] at hmem
    | some parts =>
      simp only [hcred, Option.map_some, Option.toList_some, List.mem_singleton] at hmem
      rw [hmem]
      exact definable_credentialPinnedEntity (hparts parts hcred) hwell

/-- What all policies in `requestBounds` ask together of an entity. -/
theorem forall_requestBounds_iff
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star) :
    (∀ bound ∈ dir.requestBounds kinds limits who context entityKind,
        bound.AllowsEntity message acting entity) ↔
      (∀ place ∈ dir.contextPlaces kinds context entityKind, (dir.scope place).isSome ∧
        ∀ policy, limits.bound place = some policy →
          policy.AllowsEntity message acting entity) ∧
      (∀ policy, limits.bound who.user = some policy →
        policy.AllowsEntity message acting entity) ∧
      (∀ member, who.staff = some member → (dir.scope member).isSome ∧
        ∀ policy, limits.bound member = some policy →
          policy.AllowsEntity message acting entity) ∧
      (∀ parts, who.credential = some parts → ∃ part ∈ parts,
        kinds.LiesIn (dir.completed context) entityKind entity part.1 ∧
          part.2.AllowsEntity message acting entity) := by
  unfold requestBounds
  simp only [List.forall_mem_append,
    forall_placeBound_iff (allows := fun p : Policy => p.AllowsEntity message acting entity)
      Policy.not_allowsEntity_nothing,
    forall_staffBounds_iff (allows := fun p : Policy => p.AllowsEntity message acting entity)
      Policy.not_allowsEntity_nothing,
    true_imp_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr Iff.rfl ?_))
  · refine forall_congr' fun place => imp_congr Iff.rfl ?_
    cases dir.scope place <;> simp
  · simp [Option.mem_toList]
  · cases hcred : who.credential with
    | none => simp
    | some parts =>
      simp only [Option.map_some, Option.toList_some, List.mem_singleton, forall_eq,
        Option.some.injEq, forall_eq']
      rw [allowsEntity_credentialPinnedEntity hplaced dir.oneEach_completed hfields
        (hcredStar parts hcred), allowsEntity_credentialBound]

/-- **Every bound in `requestBounds` must allow every boundedly allowed
entity.** -/
theorem allowsEntity_requestBounds_of_allowsEntityBounded
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hallows : dir.AllowsEntityBounded kinds owned limits who context entityKind message acting
      entity) :
    ∀ bound ∈ dir.requestBounds kinds limits who context entityKind,
      bound.AllowsEntity message acting entity := by
  rw [forall_requestBounds_iff hplaced hfields hcredStar]
  obtain ⟨hin, hplaces, huser, hstaff, hcred⟩ := allowsEntityBounded_iff.mp hallows
  exact ⟨fun place hmem => hplaces place (mem_entityPlaces_of_mem_contextPlaces hin.1 hmem),
    huser, hstaff, hcred⟩

/-- **When the context fixes all places of `entityKind`, `AllowsEntityBounded`
is equivalent to the guarded rule plus `requestBounds`.** -/
theorem allowsEntityBounded_iff_requestBounds
    (hfixes : kinds.ContextFixesPlaces (dir.withinContext context) entityKind)
    (hplaced : kinds.PlacedChosen (dir.completed context) acting)
    (hfields : kinds.StatesNoField entityKind acting)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind message acting entity ↔
      dir.AllowsEntityIn kinds (dir.guarded limits.guard owned who.user message) who.user context
          entityKind message acting entity ∧
        ∀ bound ∈ dir.requestBounds kinds limits who context entityKind,
          bound.AllowsEntity message acting entity := by
  rw [allowsEntityBounded_iff, forall_requestBounds_iff hplaced hfields hcredStar]
  constructor
  · rintro ⟨hin, hplaces, huser, hstaff, hcred⟩
    exact ⟨hin, fun place hmem => hplaces place (mem_entityPlaces_of_mem_contextPlaces hin.1 hmem),
      huser, hstaff, hcred⟩
  · rintro ⟨hin, hplaces, huser, hstaff, hcred⟩
    exact ⟨hin,
      fun place hmem =>
        hplaces place ((mem_entityPlaces_iff_mem_contextPlaces hfixes hin.1).mp hmem),
      huser, hstaff, hcred⟩

/-! ## Bounded store condition pushdown -/

/--
**The normalized store condition for a bounded request in a context**: the
context's condition, the guarded pinned reach policy's declared condition, and
the declared condition of every request-known and context-known bound in
`Directory.requestBounds`, simplified under the context's fixed equalities and
normalized with `Condition.normalize`.
-/
def conditionBounded (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (known : Known) (declared : List Declaration := []) : Condition :=
  let within := kinds.withinCondition (dir.withinContext context) entityKind
  let base := dir.declaredConditionIn kinds
    (dir.guarded limits.guard owned who.user known.message) who.user context entityKind
    known declared
  let boundConds := (dir.requestBounds kinds limits who context entityKind).map fun bound =>
    (bound.declaredCondition known declared).given within.fixed
  (base.and (Condition.all boundConds)).normalize

/--
**The normalized sufficient (sure) store condition for a bounded request in a
context**: uses `declaredSufficient` for both the guarded pinned reach policy
and every bound in `Directory.requestBounds`.
-/
def sufficientBounded (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (known : Known) (declared : List Declaration := []) : Condition :=
  let within := kinds.withinCondition (dir.withinContext context) entityKind
  let reach := (dir.pinnedEntity kinds
    (dir.guarded limits.guard owned who.user known.message) who.user
    entityKind).declaredSufficient known declared
  let boundConds := (dir.requestBounds kinds limits who context entityKind).map fun bound =>
    (bound.declaredSufficient known declared).given within.fixed
  (within.and ((reach.given within.fixed).and (Condition.all boundConds))).normalize

/-- Unfolded semantics of `conditionBounded`. -/
theorem holds_conditionBounded_iff :
    (dir.conditionBounded kinds owned limits who context entityKind known declared).Holds entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ((dir.pinnedEntity kinds (dir.guarded limits.guard owned who.user known.message)
          who.user entityKind).declaredCondition known declared).Holds entity ∧
        ∀ bound ∈ dir.requestBounds kinds limits who context entityKind,
          (bound.declaredCondition known declared).Holds entity := by
  unfold conditionBounded
  dsimp only
  rw [Condition.holds_normalize_iff, Condition.holds_and_iff, holds_declaredConditionIn_iff,
    Condition.holds_all_iff]
  constructor
  · rintro ⟨⟨hwithin, hreach⟩, hbounds⟩
    have hw : (kinds.withinCondition (dir.withinContext context) entityKind).Holds entity :=
      Kinds.holds_withinCondition_iff.mpr hwithin
    refine ⟨hwithin, hreach, fun bound hmem => ?_⟩
    exact (Condition.holds_given_iff (Condition.holds_fixed hw)).mp
      (hbounds _ (List.mem_map_of_mem hmem))
  · rintro ⟨hwithin, hreach, hbounds⟩
    have hw : (kinds.withinCondition (dir.withinContext context) entityKind).Holds entity :=
      Kinds.holds_withinCondition_iff.mpr hwithin
    refine ⟨⟨hwithin, hreach⟩, fun c hc => ?_⟩
    obtain ⟨bound, hmem, rfl⟩ := List.mem_map.mp hc
    exact (Condition.holds_given_iff (Condition.holds_fixed hw)).mpr (hbounds bound hmem)

/-- Unfolded semantics of `sufficientBounded`. -/
theorem holds_sufficientBounded_iff :
    (dir.sufficientBounded kinds owned limits who context entityKind known declared).Holds entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ((dir.pinnedEntity kinds (dir.guarded limits.guard owned who.user known.message)
          who.user entityKind).declaredSufficient known declared).Holds entity ∧
        ∀ bound ∈ dir.requestBounds kinds limits who context entityKind,
          (bound.declaredSufficient known declared).Holds entity := by
  unfold sufficientBounded
  dsimp only
  rw [Condition.holds_normalize_iff, Condition.holds_and_iff, Condition.holds_and_iff,
    Condition.holds_all_iff]
  constructor
  · rintro ⟨hw, hreach, hbounds⟩
    have hfixed := Condition.holds_fixed hw
    refine ⟨Kinds.holds_withinCondition_iff.mp hw,
      (Condition.holds_given_iff hfixed).mp hreach, fun bound hmem => ?_⟩
    exact (Condition.holds_given_iff hfixed).mp (hbounds _ (List.mem_map_of_mem hmem))
  · rintro ⟨hwithin, hreach, hbounds⟩
    have hw : (kinds.withinCondition (dir.withinContext context) entityKind).Holds entity :=
      Kinds.holds_withinCondition_iff.mpr hwithin
    have hfixed := Condition.holds_fixed hw
    refine ⟨hw, (Condition.holds_given_iff hfixed).mpr hreach, fun c hc => ?_⟩
    obtain ⟨bound, hmem, rfl⟩ := List.mem_map.mp hc
    exact (Condition.holds_given_iff hfixed).mpr (hbounds bound hmem)

/-- `conditionBounded` is of stored fields whenever all policies, bounds,
credential parts, declarations, and the configuration are well named. -/
theorem wellNamed_conditionBounded
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed) :
    (dir.conditionBounded kinds owned limits who context entityKind known declared).WellNamed := by
  unfold conditionBounded
  dsimp only
  apply Condition.WellNamed.normalize
  rw [Condition.wellNamed_and]
  refine ⟨wellNamed_declaredConditionIn (fun a => definable_guarded hall a) hwell hnamed, ?_⟩
  rw [Condition.wellNamed_all]
  intro c hc
  obtain ⟨bound, hmem, rfl⟩ := List.mem_map.mp hc
  exact (Policy.wellNamed_declaredCondition
    (definable_requestBounds hbound hparts hwell bound hmem).1 hnamed).given _

/-- `sufficientBounded` is of stored fields under the same conditions. -/
theorem wellNamed_sufficientBounded
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed) :
    (dir.sufficientBounded kinds owned limits who context entityKind known declared).WellNamed := by
  unfold sufficientBounded
  dsimp only
  apply Condition.WellNamed.normalize
  rw [Condition.wellNamed_and, Condition.wellNamed_and]
  refine ⟨Kinds.wellNamed_withinCondition hwell,
    (Policy.wellNamed_declaredWith
      (definable_pinnedEntity (fun a => definable_guarded hall a) hwell).1 hnamed).given _, ?_⟩
  rw [Condition.wellNamed_all]
  intro c hc
  obtain ⟨bound, hmem, rfl⟩ := List.mem_map.mp hc
  exact (Policy.wellNamed_declaredWith
    (definable_requestBounds hbound hparts hwell bound hmem).1 hnamed).given _

/--
**Soundness of `conditionBounded`.** Every entity of the request (for which
each declaration holds) that is allowed by `AllowsEntityBounded` satisfies
`conditionBounded`.
-/
theorem holds_conditionBounded_of_allowsEntityBounded
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity)
    (hallows : dir.AllowsEntityBounded kinds owned limits who context entityKind
      known.message known.actor entity) :
    (dir.conditionBounded kinds owned limits who context entityKind known declared).Holds
      entity := by
  rw [holds_conditionBounded_iff]
  obtain ⟨hwithin, hreach⟩ :=
    (allowsEntityIn_iff_pinnedEntity hplaced hfields hstar).mp hallows.1
  have hreq := allowsEntity_requestBounds_of_allowsEntityBounded hplaced hfields hcredStar hallows
  exact ⟨hwithin,
    Policy.holds_declaredCondition_of_allowsEntity hof hdeclared hreach,
    fun bound hmem =>
      Policy.holds_declaredCondition_of_allowsEntity hof hdeclared (hreq bound hmem)⟩

/--
**Zero-read short-circuiting for a single entity**: when `conditionBounded`
normalizes to `Condition.never` (for example, a frozen project bound, a
refusing user/staff bound, or a credential scoped outside the context), no
entity of the request can be allowed.
-/
theorem not_allowsEntityBounded_of_conditionBounded_never
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity)
    (hnever : dir.conditionBounded kinds owned limits who context entityKind known declared =
      .never) :
    ¬ dir.AllowsEntityBounded kinds owned limits who context entityKind
      known.message known.actor entity := by
  intro hallows
  have hholds := holds_conditionBounded_of_allowsEntityBounded hplaced hfields hstar hcredStar
    hof hdeclared hallows
  rw [hnever] at hholds
  exact Condition.not_holds_never hholds

/--
**Zero-read short-circuiting for a list**: when `conditionBounded` normalizes
to `Condition.never`, the bounded visible list is `[]` and the store need not
be queried at all.
-/
theorem visibleBounded_eq_nil_of_conditionBounded_never
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity)
    (hnever : dir.conditionBounded kinds owned limits who context entityKind known declared =
      .never) :
    dir.visibleBounded kinds owned limits who context entityKind
      known.message known.actor entities = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun entity hmem =>
    let ⟨hin, hallows⟩ := mem_visibleBounded.mp hmem
    not_allowsEntityBounded_of_conditionBounded_never hplaced hfields hstar hcredStar
      (hof entity hin) (hdeclared entity hin) hnever hallows

/--
**Sound store pushdown with bounds**: reading from any store that keeps the
contract with `conditionBounded` and running the plain bounded check returns
the exact plain bounded list.
-/
theorem visibleBounded_read_conditionBounded
    (hkeeps : store.Keeps)
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity) :
    dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        (store.read entities
          (dir.conditionBounded kinds owned limits who context entityKind known declared)) =
      dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        entities :=
  visibleBounded_read hkeeps
    (wellNamed_conditionBounded hall hbound hparts hwell hnamed)
    fun entity hmem hallowed =>
      holds_conditionBounded_of_allowsEntityBounded hplaced hfields hstar hcredStar
        (hof entity hmem) (hdeclared entity hmem) hallowed

/--
**Sufficiency of `sufficientBounded` under context-fixed places**: when the
context fixes every non-user carried kind of `entityKind`, every entity of the
request that satisfies `sufficientBounded` is allowed by `AllowsEntityBounded`.
-/
theorem allowsEntityBounded_of_holds_sufficientBounded
    (hfixes : kinds.ContextFixesPlaces (dir.withinContext context) entityKind)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity)
    (hholds : (dir.sufficientBounded kinds owned limits who context entityKind known
      declared).Holds entity) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind
      known.message known.actor entity := by
  obtain ⟨hwithin, hreach, hbounds⟩ := holds_sufficientBounded_iff.mp hholds
  rw [allowsEntityBounded_iff_requestBounds hfixes hplaced hfields hcredStar,
    allowsEntityIn_iff_pinnedEntity hplaced hfields hstar]
  exact ⟨⟨hwithin, Policy.allowsEntity_of_holds_declaredSufficient hof hdeclared hreach⟩,
    fun bound hmem =>
      Policy.allowsEntity_of_holds_declaredSufficient hof hdeclared (hbounds bound hmem)⟩

/--
**Exactness of `conditionBounded` under context-fixed places and coverage**:
when the context fixes all places of `entityKind` and both the guarded pinned
reach policy and every policy in `requestBounds` are covered with `declared`,
an entity of the request is boundedly allowed if and only if it satisfies
`conditionBounded`.
-/
theorem allowsEntityBounded_iff_holds_conditionBounded
    (hfixes : kinds.ContextFixesPlaces (dir.withinContext context) entityKind)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hcovReach : (dir.pinnedEntity kinds
      (dir.guarded limits.guard owned who.user known.message) who.user
      entityKind).CoveredWith known declared)
    (hcovBounds : ∀ bound ∈ dir.requestBounds kinds limits who context entityKind,
      bound.CoveredWith known declared)
    (hof : known.Of entity)
    (hdeclared : ∀ declaration ∈ declared, declaration.Holds entity) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind
        known.message known.actor entity ↔
      (dir.conditionBounded kinds owned limits who context entityKind known declared).Holds
        entity := by
  rw [allowsEntityBounded_iff_requestBounds hfixes hplaced hfields hcredStar,
    allowsEntityIn_iff_pinnedEntity hplaced hfields hstar, holds_conditionBounded_iff,
    Policy.allowsEntity_iff_holds_declaredCondition hcovReach hof hdeclared, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact forall_congr' fun bound => imp_congr_right fun hmem =>
    Policy.allowsEntity_iff_holds_declaredCondition (hcovBounds bound hmem) hof hdeclared

/--
**Exact store read under bounds**: when the store evaluates `conditionBounded`
exactingly (`store.test cond = cond.Holds`) and the hypotheses of
`allowsEntityBounded_iff_holds_conditionBounded` hold on all candidate
entities, the store read itself IS the bounded visible list (no post-read
filter needed, and store-side `COUNT`, `LIMIT`, and `FIRST` are exact).
-/
theorem read_conditionBounded_eq_visibleBounded
    (hfits : (dir.conditionBounded kinds owned limits who context entityKind known
      declared).fits store.abilities = true)
    (htest : ∀ entity ∈ entities,
      store.test (dir.conditionBounded kinds owned limits who context entityKind known declared)
        entity =
      (dir.conditionBounded kinds owned limits who context entityKind known declared).holds entity)
    (hfixes : kinds.ContextFixesPlaces (dir.withinContext context) entityKind)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hcovReach : (dir.pinnedEntity kinds
      (dir.guarded limits.guard owned who.user known.message) who.user
      entityKind).CoveredWith known declared)
    (hcovBounds : ∀ bound ∈ dir.requestBounds kinds limits who context entityKind,
      bound.CoveredWith known declared)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity) :
    store.read entities
        (dir.conditionBounded kinds owned limits who context entityKind known declared) =
      dir.visibleBounded kinds owned limits who context entityKind
        known.message known.actor entities := by
  unfold Store.read visibleBounded
  rw [Store.sent_of_fits hfits]
  apply List.filter_congr
  intro entity hmem
  rw [htest entity hmem, Bool.eq_iff_iff, decide_eq_true_eq]
  exact (allowsEntityBounded_iff_holds_conditionBounded hfixes hplaced hfields hstar hcredStar
    hcovReach hcovBounds (hof entity hmem) (hdeclared entity hmem)).symm

/-- Exact store-side `COUNT` under bounds. -/
theorem length_read_conditionBounded_eq_count
    (hread : store.read entities
        (dir.conditionBounded kinds owned limits who context entityKind known declared) =
      dir.visibleBounded kinds owned limits who context entityKind
        known.message known.actor entities) :
    (store.read entities
        (dir.conditionBounded kinds owned limits who context entityKind known declared)).length =
      Listing.count
        (fun entity => decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
          known.message known.actor entity))
        entities :=
  Store.length_read_eq_count hread

/-- Exact store-side `LIMIT` under bounds. -/
theorem take_read_conditionBounded_eq_limited {limit : Nat}
    (hread : store.read entities
        (dir.conditionBounded kinds owned limits who context entityKind known declared) =
      dir.visibleBounded kinds owned limits who context entityKind
        known.message known.actor entities) :
    (store.read entities
        (dir.conditionBounded kinds owned limits who context entityKind known declared)).take
        limit =
      Listing.limited
        (fun entity => decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
          known.message known.actor entity))
        limit entities :=
  Store.take_read_eq_limited hread

/-- Exact store-side `FIRST` (`load` by query) under bounds. -/
theorem head?_read_conditionBounded_eq_first
    (hread : store.read entities
        (dir.conditionBounded kinds owned limits who context entityKind known declared) =
      dir.visibleBounded kinds owned limits who context entityKind
        known.message known.actor entities) :
    (store.read entities
        (dir.conditionBounded kinds owned limits who context entityKind known declared)).head? =
      Listing.first
        (fun entity => decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
          known.message known.actor entity))
        entities :=
  Store.head?_read_eq_first hread

/-! ## Keyed index planning with app query and bounds -/

/--
**A keyed list in a context, planned with an application query and helpers.**
-/
theorem listIn_withQuery_eq_some {keys : Keys} {appQuery : Condition} {helpers : List Helper}
    {answer : List Query}
    (hkeeps : store.Keeps) (happ : appQuery.WellNamed)
    (hall : ∀ actor, (owned actor).Definable) (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed)
    (hnames : ∀ helper ∈ helpers, isFieldName helper.name = true)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hhelpers : ∀ entity ∈ entities, ∀ helper ∈ helpers, helper.Carries entity)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity)
    (hlist : keys.listWithQuery store entities appQuery
      (dir.declaredConditionIn kinds owned user context entityKind known declared) helpers
      (fun entity => decide (dir.AllowsEntityIn kinds owned user context entityKind
        known.message known.actor entity)) = some answer) :
    answer = dir.visibleIn kinds owned user context entityKind known.message known.actor
      (entities.filter fun entity => decide (appQuery.Holds entity)) :=
  Keys.listWithQuery_eq_some hkeeps happ (wellNamed_declaredConditionIn hall hwell hnamed)
    hnames hcarries hhelpers
    (fun entity hmem hcheck =>
      let hmem' := (List.mem_filter.mp hmem).1
      holds_declaredConditionIn_of_allowsEntityIn hplaced hfields hstar
        (hof entity hmem') (hdeclared entity hmem') (of_decide_eq_true hcheck))
    hlist

/--
**A keyed bounded list, planned with `conditionBounded`, an application query,
and helpers.**
-/
theorem listBounded_withQuery_eq_some {keys : Keys} {appQuery : Condition} {helpers : List Helper}
    {answer : List Query}
    (hkeeps : store.Keeps) (happ : appQuery.WellNamed)
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed)
    (hnames : ∀ helper ∈ helpers, isFieldName helper.name = true)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hhelpers : ∀ entity ∈ entities, ∀ helper ∈ helpers, helper.Carries entity)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity)
    (hlist : keys.listWithQuery store entities appQuery
      (dir.conditionBounded kinds owned limits who context entityKind known declared) helpers
      (fun entity => decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
        known.message known.actor entity)) = some answer) :
    answer = dir.visibleBounded kinds owned limits who context entityKind
      known.message known.actor
      (entities.filter fun entity => decide (appQuery.Holds entity)) :=
  Keys.listWithQuery_eq_some hkeeps happ
    (wellNamed_conditionBounded hall hbound hparts hwell hnamed)
    hnames hcarries hhelpers
    (fun entity hmem hcheck =>
      let hmem' := (List.mem_filter.mp hmem).1
      holds_conditionBounded_of_allowsEntityBounded hplaced hfields hstar hcredStar
        (hof entity hmem') (hdeclared entity hmem') (of_decide_eq_true hcheck))
    hlist

/--
**A keyed bounded list without a separate application query**, planned from
the parts of `conditionBounded` with helpers.
-/
theorem listBounded_conditionBounded_eq_some {keys : Keys} {helpers : List Helper}
    {answer : List Query}
    (hkeeps : store.Keeps)
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ declaration ∈ declared, declaration.condition.WellNamed)
    (hnames : ∀ helper ∈ helpers, isFieldName helper.name = true)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hcarries : ∀ entity ∈ entities, keys.Carries entity)
    (hhelpers : ∀ entity ∈ entities, ∀ helper ∈ helpers, helper.Carries entity)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ declaration ∈ declared, declaration.Holds entity)
    (hlist : keys.list store entities
      ((dir.conditionBounded kinds owned limits who context entityKind known declared).parts.map
        (Helper.addAll helpers))
      (fun entity => decide (dir.AllowsEntityBounded kinds owned limits who context entityKind
        known.message known.actor entity)) = some answer) :
    answer = dir.visibleBounded kinds owned limits who context entityKind
      known.message known.actor entities :=
  Helper.list_addAll_eq_some hkeeps hnames
    (fun _ hpart =>
      (wellNamed_conditionBounded hall hbound hparts hwell hnamed).of_mem_parts hpart)
    hcarries hhelpers
    (Condition.SoundOn.parts fun entity hmem hcheck =>
      holds_conditionBounded_of_allowsEntityBounded hplaced hfields hstar hcredStar
        (hof entity hmem) (hdeclared entity hmem) (of_decide_eq_true hcheck))
    hlist

/-! ## Static column projection under bounds -/

/--
**The static set of keys to project from the store for a bounded list**:
the ownership fields of `entityKind`, every key read by any actor in the
user's reach, every key read by any context-known place bound, user bound,
staff bound, or credential bound part, plus any caller-supplied
`extraBoundKeys` covering bounds of places not fixed by the context.
-/
def staticBoundedKeys (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (extraBoundKeys : List Key := []) : List Key :=
  kinds.ownership entityKind ++
    ((dir.reach who.user).flatMap fun pair => (owned pair.1).reads) ++
    (((dir.contextPlaces kinds context entityKind).filterMap
        (dir.placeBound limits.bound (fun _ => True)) ++
      (limits.bound who.user).toList ++
      dir.staffBounds limits.bound who.staff).flatMap Policy.reads) ++
    (who.credential.toList.flatMap fun parts => parts.flatMap fun part => part.2.reads) ++
    extraBoundKeys

/-- Every ownership field is in `staticBoundedKeys`. -/
theorem mem_staticBoundedKeys_of_ownership {extraBoundKeys : List Key} {key : Key}
    (hkey : key ∈ kinds.ownership entityKind) :
    key ∈ dir.staticBoundedKeys kinds owned limits who context entityKind extraBoundKeys := by
  unfold staticBoundedKeys
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl hkey)))

/-- Every key read by any actor in the user's reach is in `staticBoundedKeys`. -/
theorem mem_staticBoundedKeys_of_reach {extraBoundKeys : List Key} {actor : Actor}
    {scope : Scope} {key : Key}
    (hheld : HeldIn dir who.user actor scope) (hkey : key ∈ (owned actor).reads) :
    key ∈ dir.staticBoundedKeys kinds owned limits who context entityKind extraBoundKeys := by
  unfold staticBoundedKeys
  simp only [List.mem_append, List.mem_flatMap]
  exact .inl (.inl (.inl (.inr ⟨(actor, scope), mem_reach.mpr hheld, hkey⟩)))

/-- Helper: every key read by a bound in `entityBounds` is in `staticBoundedKeys`
whenever every non-context place's bound reads are covered by `extraBoundKeys`. -/
theorem mem_staticBoundedKeys_of_entityBounds {extraBoundKeys : List Key} {bound : Policy}
    {key : Key}
    (hextra : ∀ place ∈ dir.entityPlaces kinds entityKind entity,
      place ∉ dir.contextPlaces kinds context entityKind →
      ∀ policy ∈ (dir.placeBound limits.bound (fun _ => True) place).toList,
        ∀ k ∈ policy.reads, k ∈ extraBoundKeys)
    (hbound : bound ∈ dir.entityBounds kinds limits who context entityKind entity)
    (hkey : key ∈ bound.reads) :
    key ∈ dir.staticBoundedKeys kinds owned limits who context entityKind extraBoundKeys := by
  unfold entityBounds boundsFor at hbound
  unfold staticBoundedKeys
  simp only [List.mem_append, List.mem_flatMap]
  rcases List.mem_append.mp hbound with hplace | hrest
  · obtain ⟨place, hplaceMem, hsome⟩ := List.mem_filterMap.mp hplace
    by_cases hctx : place ∈ dir.contextPlaces kinds context entityKind
    · left; left; right
      exact ⟨bound, .inl (.inl (List.mem_filterMap.mpr ⟨place, hctx, hsome⟩)), hkey⟩
    · right
      exact hextra place hplaceMem hctx bound (Option.mem_toList.mpr hsome) key hkey
  rcases List.mem_append.mp hrest with huser | hrest
  · left; left; right
    exact ⟨bound, .inl (.inr huser), hkey⟩
  rcases List.mem_append.mp hrest with hstaff | hcred
  · left; left; right
    exact ⟨bound, .inr hstaff, hkey⟩
  · cases hcr : who.credential with
    | none => simp [hcr] at hcred
    | some parts =>
      simp only [hcr, Option.map_some, Option.toList_some, List.mem_singleton] at hcred
      subst hcred
      unfold credentialBound at hkey
      obtain ⟨policy, hpol, hk⟩ := Policy.mem_reads_merge hkey
      obtain ⟨part, hpart, rfl⟩ := List.mem_map.mp hpol
      left; right
      exact ⟨parts, Option.mem_toList.mpr rfl, part, (List.mem_filter.mp hpart).1, hk⟩

/--
**Static column projection under bounds with a superset for unfixed places**:
cutting every entity down to `staticBoundedKeys` before running the bounded
check returns the exact same list, cut down.
-/
theorem visibleBounded_onlyKeys_of_superset {extraBoundKeys : List Key}
    (hextra : ∀ entity ∈ entities,
      ∀ place ∈ dir.entityPlaces kinds entityKind entity,
        place ∉ dir.contextPlaces kinds context entityKind →
        ∀ policy ∈ (dir.placeBound limits.bound (fun _ => True) place).toList,
          ∀ k ∈ policy.reads, k ∈ extraBoundKeys) :
    dir.visibleBounded kinds owned limits who context entityKind message acting
        (entities.map (onlyKeys (dir.staticBoundedKeys kinds owned limits who context entityKind
          extraBoundKeys))) =
      (dir.visibleBounded kinds owned limits who context entityKind message acting entities).map
        (onlyKeys (dir.staticBoundedKeys kinds owned limits who context entityKind
          extraBoundKeys)) :=
  visibleBounded_onlyKeys
    (fun _ hkey => mem_staticBoundedKeys_of_ownership hkey)
    (fun _ _ hheld _ hkey => mem_staticBoundedKeys_of_reach hheld hkey)
    (fun entity hmem _ hbound _ hkey =>
      mem_staticBoundedKeys_of_entityBounds (hextra entity hmem) hbound hkey)

/--
**Exact static column projection under context-fixed places**: when the context
fixes every non-user carried kind of `entityKind` and every candidate entity is
within the context (for example, already returned by a store read for
`conditionBounded` or `withinCondition`), `staticBoundedKeys` with
`extraBoundKeys = []` is sufficient with no unknown place bounds.
-/
theorem visibleBounded_onlyKeys_context
    (hfixes : kinds.ContextFixesPlaces (dir.withinContext context) entityKind)
    (hwithin : ∀ entity ∈ entities,
      kinds.Within (dir.withinContext context) entityKind entity) :
    dir.visibleBounded kinds owned limits who context entityKind message acting
        (entities.map (onlyKeys (dir.staticBoundedKeys kinds owned limits who context entityKind))) =
      (dir.visibleBounded kinds owned limits who context entityKind message acting entities).map
        (onlyKeys (dir.staticBoundedKeys kinds owned limits who context entityKind)) :=
  visibleBounded_onlyKeys_of_superset fun entity hmem _ hplace hnot =>
    absurd ((mem_entityPlaces_iff_mem_contextPlaces hfixes (hwithin entity hmem)).mp hplace) hnot

end Directory

end SenecaAccess
