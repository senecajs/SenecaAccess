import SenecaAccess.Pushdown
import SenecaAccess.Kept

/-!
# Special-purpose entity fields for store selection

`SenecaAccess/Declared.lean` introduces `Helper` fields as hypotheses on stored
entities (`Helper.Carries`) that enrich top-level equalities of grants. This
module extends the specification with four special-purpose entity-field
mechanisms that make real database selects fast while remaining provably
equivalent to the plain permission check:

1. **Save-side enforcement of `Helper` fields and `Keys.required`
   (`Helper.write`, `Helper.writeAll`, `Directory.toStoreWithHelpers`,
   `Directory.AllowsSaveWithHelpers`).** On every save, the plugin
   deterministically computes and overwrites each declared helper field from
   the entity's own fields, ignoring any client-supplied value in that field
   (`Helper.write_ignores_client`). Under `Helper.Independent` and
   `Helper.DisjointFromSave`, every allowed save produces a stored entity that
   satisfies `Helper.Exact` (hence `Helper.Carries`) for every helper and
   `Keys.Carries` for `Keys.required`, while preserving `Directory.Complete`,
   `Kinds.NamedFromAbove`, `Directory.SameEntityOf`, and `¬ Kinds.StarRecord`.
2. **Exact and injective helpers for exclusions (`not`), `present`, and
   `oneOf` (`Helper.Exact`, `Helper.Injective`, `FlagHelper`).** A colliding
   helper cannot safely be pushed under `Condition.not` (as
   `DeclaredExamples.lean` demonstrates). Here we prove that when a helper is
   `Exact` and `Injective`, rewriting `equals`, `not (equals ...)`, `oneOf`,
   `not (oneOf ...)`, and (when total) `present` onto the helper field is
   provably exact (`Helper.holds_not_equals_iff_exact`,
   `Helper.holds_oneOf_iff_exact`, `Helper.holds_present_iff_total`). We also
   define `FlagHelper` for dedicated stored exclusion/boolean flag columns
   (e.g., `not_confidential = "yes"`), proving exact rewriting and direct
   partition-key indexability (`FlagHelper.canServe_rewrite`).
3. **Denormalized multi-valued access / ACL token fields (`TokenStore`,
   `entityScopeTokens`, `requestScopeTokens`).** Models Postgres GIN array
   overlap (`&&`), MongoDB multikey `$in`, or an inverted ACL token index.
   Each entity stores `O(#ownership fields)` scope tokens (one per carried
   `(kind, id)` plus a global token `"*"`), and a request queries the index
   with the tokens of only those `(actor, scope)` pairs in the user's reach
   whose policy condition does not normalize to `Condition.never`. We prove
   soundness for both `Directory.visibleIn` and `Directory.visibleBounded`
   (`Directory.visibleIn_readTokens_scopeTokens`,
   `Directory.visibleBounded_readTokens_scopeTokens`), plus exactness when a
   token scheme is exact (`TokenStore.readTokens_eq_filter_of_exact`).
4. **Cross-record mirrored helper fields (`Mirror`, `Mirror.Synced`,
   `Policy.mirroredCondition`, `Directory.mirroredConditionIn`,
   `Directory.mirroredConditionBounded`).** Policies frequently inspect a
   parent record's attribute such as `@project.archived` or `@org.plan`, which
   `Known.factOf` marks `.unread`. A `Mirror` copies `@record.sourceField`
   onto a stored field of the child entity. When `Mirror.Synced` holds (the
   mirrored value matches the source record field and the source record is
   present), `Policy.mirroredCondition` compiles both grants AND exclusions on
   `@record.sourceField` into stored-field conditions on the child entity,
   proved sound, exact when covered, well-named, and composable with
   `Kept.History` (`Mirror.synced_of_history_unchanged`).
-/

namespace SenecaAccess

open Patrun

/-! ## Part 1: Save-side enforcement of `Helper` fields and `Keys.required` -/

/-- An entity with one key cleared (`none`). -/
def clearKey (entity : Query) (key : Key) : Query :=
  fun other => if other = key then none else entity other

/-- The cleared key has `none`. -/
theorem clearKey_self {entity : Query} {key : Key} :
    clearKey entity key key = none := by
  simp [clearKey]

/-- Every other key is unchanged by `clearKey`. -/
theorem clearKey_of_ne {entity : Query} {key other : Key} (hne : other ≠ key) :
    clearKey entity key other = entity other := by
  simp [clearKey, hne]

namespace Helper

variable {helper : Helper} {helpers : List Helper} {entity other : Query}

/--
**Exact helper invariant**: the entity's stored helper field equals the exact
`Option Value` computed by `helper.valueOf entity` (`some v` when computed,
`none` when no value is computed). This is strictly stronger than
`Helper.Carries` and is enforced by `Helper.write`.
-/
def Exact (helper : Helper) (entity : Query) : Prop :=
  entity (markField helper.name) = helper.valueOf entity

instance decidableExact (helper : Helper) (entity : Query) : Decidable (helper.Exact entity) := by
  unfold Exact
  infer_instance

/-- `Helper.Exact` implies `Helper.Carries`. -/
theorem Exact.carries (hexact : helper.Exact entity) : helper.Carries entity := by
  unfold Carries
  unfold Exact at hexact
  cases hv : helper.valueOf entity with
  | none => trivial
  | some v => rw [hv] at hexact; exact hexact

/--
**Deterministic save-side helper write (overwrite policy)**: computes
`helper.valueOf entity` and writes it to `markField helper.name`, clearing the
field if no value is produced. Any client-supplied value in `markField helper.name`
is overwritten or removed.
-/
def write (helper : Helper) (entity : Query) : Query :=
  match helper.valueOf entity with
  | some value => setKey entity (markField helper.name) value
  | none => clearKey entity (markField helper.name)

/-- Writing a helper sets its own field to `helper.valueOf entity`. -/
theorem write_self : helper.write entity (markField helper.name) = helper.valueOf entity := by
  unfold write
  cases hv : helper.valueOf entity with
  | none => exact clearKey_self
  | some v => exact setKey_self

/-- Writing a helper changes no other key. -/
theorem write_of_ne {key : Key} (hne : key ≠ markField helper.name) :
    helper.write entity key = entity key := by
  unfold write
  cases helper.valueOf entity with
  | none => exact clearKey_of_ne hne
  | some v => exact setKey_of_ne hne

/-- Two entities agreeing on all fields in `fields` have the same `valuesOf`. -/
theorem valuesOf_congr {fields : List String}
    (hsame : ∀ f ∈ fields, entity (markField f) = other (markField f)) :
    valuesOf entity fields = valuesOf other fields := by
  induction fields with
  | nil => rfl
  | cons f rest ih =>
    unfold valuesOf at ih ⊢
    simp only [List.mapM_cons]
    rw [hsame f List.mem_cons_self,
      ih (fun g hg => hsame g (List.mem_cons_of_mem _ hg))]

/-- Two entities agreeing on `helper.fields` compute the same `helper.valueOf`. -/
theorem valueOf_congr
    (hsame : ∀ f ∈ helper.fields, entity (markField f) = other (markField f)) :
    helper.valueOf entity = helper.valueOf other := by
  unfold valueOf
  rw [valuesOf_congr hsame]

/-- A helper is self-independent when its output field is not among its own
input fields. -/
def SelfIndependent (helper : Helper) : Prop :=
  helper.name ∉ helper.fields

instance decidableSelfIndependent (helper : Helper) : Decidable helper.SelfIndependent := by
  unfold SelfIndependent; infer_instance

/-- Writing a self-independent helper does not change its own `valueOf`. -/
theorem valueOf_write (hind : helper.SelfIndependent) :
    helper.valueOf (helper.write entity) = helper.valueOf entity :=
  valueOf_congr fun f hf =>
    write_of_ne fun heq => hind (by
      have hname : f = helper.name := markField_inj heq
      exact hname ▸ hf)

/-- **After `helper.write`, a self-independent helper is `Exact`.** -/
theorem exact_write (hind : helper.SelfIndependent) :
    helper.Exact (helper.write entity) := by
  unfold Exact
  rw [write_self, valueOf_write hind]

/-- **After `helper.write`, a self-independent helper satisfies `Carries`.** -/
theorem carries_write (hind : helper.SelfIndependent) :
    helper.Carries (helper.write entity) :=
  (exact_write hind).carries

/--
**Client-spoofed helper values are ignored**: if two entities agree on every
key except `markField helper.name`, then `helper.write` produces the exact
same entity on both.
-/
theorem write_ignores_client (hind : helper.SelfIndependent)
    (hsame : ∀ key, key ≠ markField helper.name → entity key = other key) :
    helper.write entity = helper.write other := by
  funext key
  have hval : helper.valueOf entity = helper.valueOf other :=
    valueOf_congr fun f hf => hsame (markField f) fun heq => hind (markField_inj heq ▸ hf)
  by_cases hk : key = markField helper.name
  · rw [hk, write_self, write_self, hval]
  · rw [write_of_ne hk, write_of_ne hk, hsame key hk]

/-- Deterministically write every helper in a list onto an entity. -/
def writeAll (helpers : List Helper) (entity : Query) : Query :=
  helpers.foldl (fun acc h => h.write acc) entity

/-- Keys not named by any helper in `helpers` are untouched by `writeAll`. -/
theorem writeAll_of_not_mem {key : Key}
    (hnot : ∀ h ∈ helpers, key ≠ markField h.name) :
    writeAll helpers entity key = entity key := by
  induction helpers generalizing entity with
  | nil => rfl
  | cons h rest ih =>
    show writeAll rest (h.write entity) key = entity key
    rw [ih (fun h' hh' => hnot h' (List.mem_cons_of_mem _ hh')),
      write_of_ne (hnot h List.mem_cons_self)]

/--
**Independence of a list of helpers**: all helper field names are distinct,
and no helper's output field is an input field of any helper in the list
(including itself).
-/
structure Independent (helpers : List Helper) : Prop where
  /-- Helper names are pairwise distinct. -/
  nodup : (helpers.map Helper.name).Nodup
  /-- No helper writes to an input field of any helper in the list. -/
  noInputOverlap : ∀ h₁ ∈ helpers, ∀ h₂ ∈ helpers, h₁.name ∉ h₂.fields

/-- Writing any helper list preserves `valueOf` of every helper in `helpers`
under `noInputOverlap`. -/
theorem valueOf_writeAll_of_disjoint {target : Helper}
    (hdisj : ∀ h ∈ helpers, h.name ∉ target.fields) :
    target.valueOf (writeAll helpers entity) = target.valueOf entity :=
  valueOf_congr fun _ hf =>
    writeAll_of_not_mem fun h hh heq => hdisj h hh (markField_inj heq ▸ hf)

/-- **After `writeAll`, every helper in an independent list is `Exact` on the
resulting entity.** -/
theorem exact_writeAll (hind : Independent helpers) :
    ∀ h ∈ helpers, h.Exact (writeAll helpers entity) := by
  have haux : ∀ (hs : List Helper) (acc : Query),
      (hs.map Helper.name).Nodup →
      (∀ h₁ ∈ hs, ∀ h₂ ∈ hs, h₁.name ∉ h₂.fields) →
      ∀ h ∈ hs, h.Exact (writeAll hs acc) := by
    intro hs
    induction hs with
    | nil => intro _ _ _ _ hm; cases hm
    | cons first rest ih =>
      intro acc hnodup hoverlap h hm
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      have hrestNodup : (rest.map Helper.name).Nodup := hnodup.2
      have hrestOverlap : ∀ h₁ ∈ rest, ∀ h₂ ∈ rest, h₁.name ∉ h₂.fields :=
        fun h₁ hh₁ h₂ hh₂ =>
          hoverlap h₁ (List.mem_cons_of_mem _ hh₁) h₂ (List.mem_cons_of_mem _ hh₂)
      rcases List.mem_cons.mp hm with rfl | htail
      · show writeAll rest (h.write acc) (markField h.name) =
          h.valueOf (writeAll rest (h.write acc))
        have hnotInRest : ∀ h' ∈ rest, markField h.name ≠ markField h'.name := by
          intro h' hh' heq
          exact hnodup.1 ⟨h', hh', (markField_inj heq).symm⟩
        rw [writeAll_of_not_mem hnotInRest, write_self,
          valueOf_writeAll_of_disjoint (fun h' hh' =>
            hoverlap h' (List.mem_cons_of_mem _ hh') h List.mem_cons_self),
          valueOf_write (hoverlap h List.mem_cons_self h List.mem_cons_self)]
      · exact ih (first.write acc) hrestNodup hrestOverlap h htail
  exact haux helpers entity hind.nodup hind.noInputOverlap

/-- **After `writeAll`, every helper in an independent list satisfies
`Carries`.** -/
theorem carries_writeAll (hind : Independent helpers) :
    ∀ h ∈ helpers, h.Carries (writeAll helpers entity) :=
  fun h hm => (exact_writeAll hind h hm).carries

/--
**Disjointness of helpers from save-structural fields**: no helper writes to
`id`, any ownership field of the configuration (`kinds.ownershipFields`), or
any policy/bound naming field of `entityKind` (`entityKind.names`).
-/
structure DisjointFromSave (kinds : Kinds) (entityKind : EntityKind)
    (helpers : List Helper) : Prop where
  /-- No helper overwrites `id`. -/
  notId : ∀ h ∈ helpers, h.name ≠ "id"
  /-- No helper overwrites any ownership field of the configuration. -/
  notOwnershipFields : ∀ h ∈ helpers, h.name ∉ kinds.ownershipFields
  /-- No helper overwrites a naming field of `entityKind`. -/
  notNaming : ∀ h ∈ helpers, h.name ∉ entityKind.names

/-- Under `DisjointFromSave`, no helper overwrites any ownership key of any
entity kind. -/
theorem DisjointFromSave.not_mem_ownership {kinds : Kinds} {entityKind anyKind : EntityKind}
    (hdisj : DisjointFromSave kinds entityKind helpers) {key : Key}
    (hkey : key ∈ kinds.ownership anyKind) :
    ∀ h ∈ helpers, key ≠ markField h.name := by
  intro h hh heq
  rcases Kinds.ownership_id_or_field hkey with rfl | ⟨field, hfield, rfl⟩
  · exact hdisj.notId h hh (markField_inj heq).symm
  · exact hdisj.notOwnershipFields h hh (markField_inj heq ▸ hfield)

end Helper

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy} {limits : Limits}
variable {policies : Value → Option Scope} {who : Identification} {user : Actor}
variable {context : Scope} {entityKind : EntityKind} {message acting entity : Query}
variable {save : Save} {helpers : List Helper} {keys : Keys}

/-- Under `Helper.DisjointFromSave`, `Helper.writeAll` preserves every
ownership field of `entityKind.above`, hence preserves `Directory.Complete`. -/
theorem complete_writeAll_iff
    (hdisj : Helper.DisjointFromSave kinds entityKind helpers) :
    dir.Complete kinds entityKind (Helper.writeAll helpers entity) ↔
      dir.Complete kinds entityKind entity := by
  have hcarried :
      kinds.carriedId entityKind.above (Helper.writeAll helpers entity) =
        kinds.carriedId entityKind.above entity :=
    Kinds.carriedId_congr fun key hkey =>
      Helper.writeAll_of_not_mem (hdisj.not_mem_ownership hkey)
  have howners :
      kinds.owners entityKind (Helper.writeAll helpers entity) =
        kinds.owners entityKind entity := by
    unfold Kinds.owners Kinds.carried
    rw [hcarried]
  simp only [complete_iff, howners, hcarried]

/-- Under `Helper.DisjointFromSave`, `Helper.writeAll` preserves
`Kinds.NamedFromAbove`. -/
theorem namedFromAbove_writeAll_iff
    (hdisj : Helper.DisjointFromSave kinds entityKind helpers) :
    kinds.NamedFromAbove entityKind policies (Helper.writeAll helpers entity) ↔
      kinds.NamedFromAbove entityKind policies entity := by
  have hcarried :
      kinds.carriedId entityKind.above (Helper.writeAll helpers entity) =
        kinds.carriedId entityKind.above entity :=
    Kinds.carriedId_congr fun key hkey =>
      Helper.writeAll_of_not_mem (hdisj.not_mem_ownership hkey)
  have hnaming : ∀ field ∈ entityKind.names,
      Helper.writeAll helpers entity (markField field) = entity (markField field) :=
    fun field hfield => Helper.writeAll_of_not_mem fun h hh heq =>
      hdisj.notNaming h hh (markField_inj heq ▸ hfield)
  simp only [Kinds.namedFromAbove_iff, hcarried]
  refine forall_congr' fun field => imp_congr_right fun hfield => ?_
  rw [hnaming field hfield]

/-- Under `Helper.DisjointFromSave`, `Helper.writeAll` preserves
`Kinds.StarRecord`. -/
theorem starRecord_writeAll_iff
    (hdisj : Helper.DisjointFromSave kinds entityKind helpers) :
    kinds.StarRecord entityKind (Helper.writeAll helpers entity) ↔
      kinds.StarRecord entityKind entity := by
  have hid : Helper.writeAll helpers entity (markField "id") = entity (markField "id") :=
    Helper.writeAll_of_not_mem fun h hh heq => hdisj.notId h hh (markField_inj heq).symm
  unfold Kinds.StarRecord
  cases hrec : entityKind.recordOf with
  | none => exact Iff.rfl
  | some name =>
    rw [hid]
    refine or_congr Iff.rfl (exists_congr fun field => and_congr_right fun hother => ?_)
    have hown : field ∈ kinds.ownershipFields := by
      unfold Kinds.otherFields Kinds.ownershipFields at hother
      obtain ⟨kind, hkind, hsome⟩ := List.mem_filterMap.mp hother
      split at hsome
      · rename_i carried hsort
        cases hsome
        exact Kinds.mem_ownershipFields.mpr ⟨kind, (List.mem_filter.mp hkind).1, hsort⟩
      · cases hsome
    rw [Helper.writeAll_of_not_mem fun h hh heq =>
      hdisj.notOwnershipFields h hh (markField_inj heq ▸ hown)]

/-- Under `Helper.DisjointFromSave`, `Helper.writeAll` preserves
`Directory.SameEntityOf`. -/
theorem sameEntityOf_writeAll_iff
    (hdisj : Helper.DisjointFromSave kinds entityKind helpers) :
    SameEntityOf (Helper.writeAll helpers entity) save ↔ SameEntityOf entity save := by
  cases save with
  | create _ => exact Iff.rfl
  | update old _ =>
    unfold SameEntityOf
    rw [Helper.writeAll_of_not_mem fun h hh heq => hdisj.notId h hh (markField_inj heq).symm]

/--
**The entity as it will be stored with helper fields populated**: first
performs standard ownership completion (`Directory.toStore`), then
deterministically writes all declared helper fields (`Helper.writeAll`),
overwriting any client-sent helper values.
-/
def toStoreWithHelpers (dir : Directory) (kinds : Kinds) (user : Actor) (context : Scope)
    (entityKind : EntityKind) (helpers : List Helper) (save : Save) : Query :=
  Helper.writeAll helpers (dir.toStore kinds user context entityKind save)

/--
**Save check with helper fields and `Keys.required` enforcement**: checks all
five conditions of `AllowsSaveWith` on the helper-populated entity
`toStoreWithHelpers`, AND requires `keys.Carries stored` so every stored
entity satisfies the required-attribute invariant needed by `Keys.list`.
-/
def AllowsSaveWithHelpers (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (policies : Value → Option Scope) (keys : Keys)
    (helpers : List Helper) (who : Identification) (context : Scope)
    (entityKind : EntityKind) (message acting : Query) (save : Save) : Prop :=
  let stored := dir.toStoreWithHelpers kinds who.user context entityKind helpers save
  dir.AllowsSaveWith kinds policies entityKind stored (operationOf stored save)
      (SameEntityOf stored save)
      (dir.AllowsOperationPlaced kinds owned limits who context entityKind message acting) ∧
    keys.Carries stored

instance decidableAllowsSaveWithHelpers (dir : Directory) (kinds : Kinds)
    (owned : Actor → Policy) (limits : Limits) (policies : Value → Option Scope)
    (keys : Keys) (helpers : List Helper) (who : Identification) (context : Scope)
    (entityKind : EntityKind) (message acting : Query) (save : Save) :
    Decidable (dir.AllowsSaveWithHelpers kinds owned limits policies keys helpers who context
      entityKind message acting save) := by
  unfold AllowsSaveWithHelpers
  infer_instance

/-- **Every allowed save under `AllowsSaveWithHelpers` produces an entity that
is `Exact` (and therefore `Carries`) for every independent helper.** -/
theorem AllowsSaveWithHelpers.exact_helpers (hind : Helper.Independent helpers) :
    ∀ h ∈ helpers, h.Exact (dir.toStoreWithHelpers kinds who.user context entityKind helpers save) :=
  Helper.exact_writeAll hind

/-- **Every allowed save under `AllowsSaveWithHelpers` produces an entity that
satisfies `Helper.Carries` for every independent helper.** -/
theorem AllowsSaveWithHelpers.carries_helpers (hind : Helper.Independent helpers) :
    ∀ h ∈ helpers,
      h.Carries (dir.toStoreWithHelpers kinds who.user context entityKind helpers save) :=
  Helper.carries_writeAll hind

/-- **Every allowed save under `AllowsSaveWithHelpers` produces an entity that
satisfies `keys.Carries` (`Keys.required`).** -/
theorem AllowsSaveWithHelpers.carries_keys
    (h : dir.AllowsSaveWithHelpers kinds owned limits policies keys helpers who context
      entityKind message acting save) :
    keys.Carries (dir.toStoreWithHelpers kinds who.user context entityKind helpers save) :=
  h.2

/-- **A save whose stored entity lacks a `Keys.required` attribute is refused.** -/
theorem not_allowsSaveWithHelpers_of_not_carries_keys
    (hnot : ¬ keys.Carries (dir.toStoreWithHelpers kinds who.user context entityKind helpers save)) :
    ¬ dir.AllowsSaveWithHelpers kinds owned limits policies keys helpers who context
      entityKind message acting save :=
  fun h => hnot h.2

/-- **Every allowed save under `AllowsSaveWithHelpers` is complete.** -/
theorem AllowsSaveWithHelpers.complete
    (h : dir.AllowsSaveWithHelpers kinds owned limits policies keys helpers who context
      entityKind message acting save) :
    dir.Complete kinds entityKind
      (dir.toStoreWithHelpers kinds who.user context entityKind helpers save) :=
  h.1.1

/-- **Every allowed save under `AllowsSaveWithHelpers` is not a star record.** -/
theorem AllowsSaveWithHelpers.not_starRecord
    (h : dir.AllowsSaveWithHelpers kinds owned limits policies keys helpers who context
      entityKind message acting save) :
    ¬ kinds.StarRecord entityKind
      (dir.toStoreWithHelpers kinds who.user context entityKind helpers save) :=
  h.1.2.2.2.2

/-- **Every allowed update under `AllowsSaveWithHelpers` keeps the stored `id`.** -/
theorem AllowsSaveWithHelpers.sameEntity
    (h : dir.AllowsSaveWithHelpers kinds owned limits policies keys helpers who context
      entityKind message acting save) :
    SameEntityOf (dir.toStoreWithHelpers kinds who.user context entityKind helpers save) save :=
  h.1.2.2.2.1

end Directory

/-! ## Part 2: Exact & injective helpers for exclusions (`not`), `present`, and `oneOf` -/

namespace Helper

variable {helper : Helper} {entity : Query}

/--
**An injective helper**: distinct input tuples never produce the same token.
Unlike a colliding helper, an injective helper that is also `Exact` on an
entity preserves exact equivalence under negation (`Condition.not`) and
membership (`Condition.oneOf`).
-/
def Injective (helper : Helper) : Prop :=
  ∀ xs ys v, helper.token xs = some v → helper.token ys = some v → xs = ys

/--
**Exact equivalence for a single-field injective helper**: when `helper` reads
`[field]`, is `Exact` on `entity`, is `Injective`, and maps `[v]` to `some tok`,
the helper field holds `tok` if and only if `field` holds `v`.
-/
theorem equals_iff_of_exact_injective {field : String} {v tok : Value}
    (hfields : helper.fields = [field])
    (hexact : helper.Exact entity)
    (hinj : helper.Injective)
    (htok : helper.token [v] = some tok) :
    entity (markField helper.name) = some tok ↔ entity (markField field) = some v := by
  unfold Exact valueOf valuesOf at hexact
  rw [hfields] at hexact
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at hexact
  rw [hexact]
  cases hf : entity (markField field) with
  | none =>
    simp
  | some w =>
    simp only [Option.bind_some]
    constructor
    · intro hw
      have hlist : [w] = [v] := hinj [w] [v] tok hw htok
      exact congrArg some (List.cons.inj hlist).1
    · intro hEq
      have hwv : w = v := Option.some.inj hEq
      rw [hwv, htok]

/-- **Exact `equals` rewriting** for a single-field exact injective helper. -/
theorem holds_equals_iff_exact {field : String} {v tok : Value}
    (hfields : helper.fields = [field]) (hexact : helper.Exact entity)
    (hinj : helper.Injective) (htok : helper.token [v] = some tok) :
    (Condition.equals helper.name tok).Holds entity ↔ (Condition.equals field v).Holds entity := by
  rw [Condition.holds_equals_iff, Condition.holds_equals_iff]
  exact equals_iff_of_exact_injective hfields hexact hinj htok

/-- **Exact `not (equals ...)` (exclusion) rewriting** for a single-field
exact injective helper. -/
theorem holds_not_equals_iff_exact {field : String} {v tok : Value}
    (hfields : helper.fields = [field]) (hexact : helper.Exact entity)
    (hinj : helper.Injective) (htok : helper.token [v] = some tok) :
    (Condition.not (.equals helper.name tok)).Holds entity ↔
      (Condition.not (.equals field v)).Holds entity := by
  rw [Condition.holds_not_iff, Condition.holds_not_iff]
  exact not_congr (holds_equals_iff_exact hfields hexact hinj htok)

/-- Helper lemma: mapping `mapM` preserves membership. -/
theorem mem_mapM_iff {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (hmap : xs.mapM f = some ys) {y : β} :
    y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmap
    subst hmap
    simp
  | cons x rest ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hmap
    obtain ⟨b, hb, bs, hbs, rfl⟩ := hmap
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with rfl | htail
      · exact ⟨x, List.mem_cons_self, hb⟩
      · obtain ⟨x', hx', hfx'⟩ := (ih hbs).mp htail
        exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩
    · rintro ⟨x', hx', hfx'⟩
      rcases List.mem_cons.mp hx' with rfl | htail
      · rw [hb] at hfx'
        exact Option.some.inj hfx' ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((ih hbs).mpr ⟨x', htail, hfx'⟩)

/-- **Exact `oneOf` rewriting** for a single-field exact injective helper. -/
theorem holds_oneOf_iff_exact {field : String} {vals toks : List Value}
    (hfields : helper.fields = [field]) (hexact : helper.Exact entity)
    (hinj : helper.Injective)
    (htoks : vals.mapM (fun v => helper.token [v]) = some toks) :
    (Condition.oneOf helper.name toks).Holds entity ↔ (Condition.oneOf field vals).Holds entity := by
  rw [Condition.holds_oneOf_iff, Condition.holds_oneOf_iff]
  constructor
  · rintro ⟨tok, htokMem, hfieldEq⟩
    obtain ⟨v, hvMem, htok⟩ := (mem_mapM_iff htoks).mp htokMem
    exact ⟨v, hvMem, (equals_iff_of_exact_injective hfields hexact hinj htok).mp hfieldEq⟩
  · rintro ⟨v, hvMem, hfieldEq⟩
    have hsome : ∃ tok, helper.token [v] = some tok := by
      clear hfieldEq
      induction vals generalizing toks with
      | nil => cases hvMem
      | cons head tail ih =>
        simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at htoks
        obtain ⟨b, hb, bs, hbs, rfl⟩ := htoks
        rcases List.mem_cons.mp hvMem with rfl | htail
        · exact ⟨b, hb⟩
        · exact ih hbs htail
    obtain ⟨tok, htok⟩ := hsome
    exact ⟨tok, (mem_mapM_iff htoks).mpr ⟨v, hvMem, htok⟩,
      (equals_iff_of_exact_injective hfields hexact hinj htok).mpr hfieldEq⟩

/-- **Exact `not (oneOf ...)` rewriting** for a single-field exact injective
helper. -/
theorem holds_not_oneOf_iff_exact {field : String} {vals toks : List Value}
    (hfields : helper.fields = [field]) (hexact : helper.Exact entity)
    (hinj : helper.Injective)
    (htoks : vals.mapM (fun v => helper.token [v]) = some toks) :
    (Condition.not (.oneOf helper.name toks)).Holds entity ↔
      (Condition.not (.oneOf field vals)).Holds entity := by
  rw [Condition.holds_not_iff, Condition.holds_not_iff]
  exact not_congr (holds_oneOf_iff_exact hfields hexact hinj htoks)

/-- **Exact `present` rewriting** for a single-field exact helper whose `token`
function is total on singletons (`∀ v, (helper.token [v]).isSome = true`). -/
theorem holds_present_iff_total {field : String}
    (hfields : helper.fields = [field]) (hexact : helper.Exact entity)
    (htotal : ∀ v, (helper.token [v]).isSome = true) :
    (Condition.present helper.name).Holds entity ↔ (Condition.present field).Holds entity := by
  rw [Condition.holds_present_iff, Condition.holds_present_iff]
  unfold Exact valueOf valuesOf at hexact
  rw [hfields] at hexact
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at hexact
  rw [hexact]
  cases hf : entity (markField field) with
  | none => simp
  | some v =>
    simp only [Option.bind_some]
    exact ⟨fun _ => ⟨v, rfl⟩, fun _ => Option.isSome_iff_exists.mp (htotal v)⟩

end Helper

/-! ### Dedicated exclusion / boolean flag helpers (`FlagHelper`) -/

/--
**A dedicated stored flag field** materializing an arbitrary condition (such
as an exclusion `Condition.not (.equals "confidential" "true")` or a compound
predicate) as an indexable equality `flag.name = flag.flagValue`.
-/
structure FlagHelper where
  /-- Stored field name on the entity (e.g. `"_not_confidential"`). -/
  name : String
  /-- Stored value indicating that `predicate` holds (e.g. `"yes"`). -/
  flagValue : Value
  /-- The condition materialized by this flag field. -/
  predicate : Condition
deriving DecidableEq, Repr

namespace FlagHelper

variable {flag : FlagHelper} {entity : Query}

/-- **Flag invariant**: `entity` has `flag.flagValue` in `flag.name` if and
only if `flag.predicate.Holds entity`. -/
def Carries (flag : FlagHelper) (entity : Query) : Prop :=
  entity (markField flag.name) = some flag.flagValue ↔ flag.predicate.Holds entity

instance decidableCarries (flag : FlagHelper) (entity : Query) : Decidable (flag.Carries entity) := by
  unfold Carries; infer_instance

/-- Save-side write of a flag helper: sets `flag.name` to `flag.flagValue` when
`flag.predicate` holds, and otherwise sets it to `absentValue` (or clears it
when `absentValue = none`). -/
def write (flag : FlagHelper) (absentValue : Option Value) (entity : Query) : Query :=
  if flag.predicate.holds entity then
    setKey entity (markField flag.name) flag.flagValue
  else
    match absentValue with
    | some v => setKey entity (markField flag.name) v
    | none => clearKey entity (markField flag.name)

/-- Two entities agreeing on all fields mentioned by `cond` agree on `cond.Holds`. -/
theorem holds_congr_fields {cond : Condition} {e₁ e₂ : Query}
    (hsame : ∀ f ∈ cond.fields, e₁ (markField f) = e₂ (markField f)) :
    cond.Holds e₁ ↔ cond.Holds e₂ := by
  induction cond with
  | always | never => exact Iff.rfl
  | equals f v =>
    simp only [Condition.holds_equals_iff]
    rw [hsame f (by simp [Condition.fields])]
  | present f =>
    simp only [Condition.holds_present_iff]
    rw [hsame f (by simp [Condition.fields])]
  | oneOf f vs =>
    simp only [Condition.holds_oneOf_iff]
    rw [hsame f (by simp [Condition.fields])]
  | and a b iha ihb =>
    simp only [Condition.holds_and_iff]
    exact and_congr
      (iha fun f hf => hsame f (List.mem_append.mpr (.inl hf)))
      (ihb fun f hf => hsame f (List.mem_append.mpr (.inr hf)))
  | or a b iha ihb =>
    simp only [Condition.holds_or_iff]
    exact or_congr
      (iha fun f hf => hsame f (List.mem_append.mpr (.inl hf)))
      (ihb fun f hf => hsame f (List.mem_append.mpr (.inr hf)))
  | not a iha =>
    simp only [Condition.holds_not_iff]
    exact not_congr (iha fun f hf => hsame f hf)

/-- **Writing a `FlagHelper` establishes `FlagHelper.Carries`**, provided
`flag.name` is not read by `flag.predicate` and `absentValue ≠ some flag.flagValue`. -/
theorem carries_write {absentValue : Option Value}
    (hself : flag.name ∉ flag.predicate.fields)
    (hne : absentValue ≠ some flag.flagValue) :
    flag.Carries (flag.write absentValue entity) := by
  unfold Carries
  have hpred : flag.predicate.Holds (flag.write absentValue entity) ↔ flag.predicate.Holds entity := by
    apply holds_congr_fields
    intro f hf
    have hneq : markField f ≠ markField flag.name := fun heq => hself (markField_inj heq ▸ hf)
    unfold write
    split
    · exact setKey_of_ne hneq
    · cases absentValue with
      | none => exact clearKey_of_ne hneq
      | some v => exact setKey_of_ne hneq
  rw [hpred]
  unfold write
  cases hh : flag.predicate.holds entity with
  | true =>
    simp only [↓reduceIte, setKey_self, true_iff]
    exact hh
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ flag.predicate.Holds entity := by
      intro h; rw [Condition.Holds, hh] at h; cases h
    cases habs : absentValue with
    | none =>
      simp [clearKey_self, hnot]
    | some v =>
      simp only [setKey_self]
      have hvne : some v ≠ some flag.flagValue := habs ▸ hne
      simp [hvne, hnot]

/--
**Rewrite occurrences of `flag.predicate` in a condition to an indexed equality
`Condition.equals flag.name flag.flagValue`.**
-/
def rewrite (flag : FlagHelper) : Condition → Condition
  | .and a b =>
    if Condition.and a b = flag.predicate then .equals flag.name flag.flagValue
    else .and (flag.rewrite a) (flag.rewrite b)
  | .or a b =>
    if Condition.or a b = flag.predicate then .equals flag.name flag.flagValue
    else .or (flag.rewrite a) (flag.rewrite b)
  | .not a =>
    if Condition.not a = flag.predicate then .equals flag.name flag.flagValue
    else .not (flag.rewrite a)
  | cond =>
    if cond = flag.predicate then .equals flag.name flag.flagValue else cond

/-- **`FlagHelper.rewrite` preserves `Condition.Holds` exactly** on every
entity that carries the flag. -/
theorem holds_rewrite_iff (hcarries : flag.Carries entity) (cond : Condition) :
    (flag.rewrite cond).Holds entity ↔ cond.Holds entity := by
  induction cond with
  | always | never | equals _ _ | present _ | oneOf _ _ =>
    simp only [rewrite]
    split
    · rename_i heq
      rw [heq, Condition.holds_equals_iff]
      exact hcarries
    · exact Iff.rfl
  | and a b iha ihb =>
    simp only [rewrite]
    split
    · rename_i heq
      rw [heq, Condition.holds_equals_iff]
      exact hcarries
    · simp only [Condition.holds_and_iff, iha, ihb]
  | or a b iha ihb =>
    simp only [rewrite]
    split
    · rename_i heq
      rw [heq, Condition.holds_equals_iff]
      exact hcarries
    · simp only [Condition.holds_or_iff, iha, ihb]
  | not a iha =>
    simp only [rewrite]
    split
    · rename_i heq
      rw [heq, Condition.holds_equals_iff]
      exact hcarries
    · simp only [Condition.holds_not_iff, iha]

/-- `FlagHelper.rewrite` preserves `WellNamed` when `flag.name` is a field name. -/
theorem wellNamed_rewrite (hname : isFieldName flag.name = true) {cond : Condition}
    (hwell : cond.WellNamed) : (flag.rewrite cond).WellNamed := by
  induction cond with
  | always | never | equals _ _ | present _ | oneOf _ _ =>
    simp only [rewrite]
    split
    · exact Condition.wellNamed_equals.mpr hname
    · exact hwell
  | and a b iha ihb =>
    simp only [rewrite]
    split
    · exact Condition.wellNamed_equals.mpr hname
    · obtain ⟨ha, hb⟩ := Condition.wellNamed_and.mp hwell
      exact Condition.wellNamed_and.mpr ⟨iha ha, ihb hb⟩
  | or a b iha ihb =>
    simp only [rewrite]
    split
    · exact Condition.wellNamed_equals.mpr hname
    · obtain ⟨ha, hb⟩ := Condition.wellNamed_or.mp hwell
      exact Condition.wellNamed_or.mpr ⟨iha ha, ihb hb⟩
  | not a iha =>
    simp only [rewrite]
    split
    · exact Condition.wellNamed_equals.mpr hname
    · exact iha hwell

/-- **An index on `flag.name` can serve a rewritten flag predicate** when
`flag.flagValue` is keyable (turning an unindexable exclusion into a direct
partition-key lookup). -/
theorem canServe_rewrite {keys : Keys} (hkeyable : keys.keyable flag.flagValue = true) :
    keys.canServe { partition := [flag.name] } (flag.rewrite flag.predicate) = true := by
  have heq : flag.rewrite flag.predicate = .equals flag.name flag.flagValue := by
    cases h : flag.predicate <;> simp [rewrite, h]
  rw [heq, Keys.canServe_iff]
  refine ⟨by simp, fun f hf => ?_, fun _ hm => by cases hm⟩
  rw [List.mem_singleton] at hf
  subst hf
  unfold Keys.fixedValue
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨(flag.name, flag.flagValue), by simp [Condition.fixed], by simp [hkeyable]⟩

end FlagHelper

/-! ## Part 3: Denormalized multi-valued access / ACL token fields -/

/-- A multi-valued set of access tokens stored on an entity or passed in a
`containsAny` query (modeling Postgres GIN array `&&`, MongoDB multikey `$in`,
or an inverted access index). -/
abbrev TokenSet := List Value

/--
**A store with a multi-valued token index**: each stored entity carries a
`TokenSet` (e.g., `_access_tokens`), and the store can filter entities by
overlap with a request's `TokenSet` (`gives`).
-/
structure TokenStore where
  /-- The multi-valued token field stored on each entity. -/
  entityTokens : Query → TokenSet
  /-- Whether the store returns `entity` for a `containsAny reqTokens` query. -/
  gives : TokenSet → Query → Bool

namespace TokenStore

variable {tstore : TokenStore} {entities : List Query} {reqTokens : TokenSet}
variable {check : Query → Bool}

/-- **Token store soundness contract**: the store returns every entity whose
stored token set overlaps `reqTokens` (it may return extra entities, which
the plain check removes). -/
def Keeps (tstore : TokenStore) : Prop :=
  ∀ reqTokens entity, (∃ t ∈ reqTokens, t ∈ tstore.entityTokens entity) →
    tstore.gives reqTokens entity = true

/-- **Exact token store**: the store returns an entity if and only if its
stored token set overlaps `reqTokens`. -/
def Exact (tstore : TokenStore) : Prop :=
  ∀ reqTokens entity,
    tstore.gives reqTokens entity = decide (∃ t ∈ reqTokens, t ∈ tstore.entityTokens entity)

/-- An exact token store satisfies `Keeps`. -/
theorem Exact.keeps (hexact : tstore.Exact) : tstore.Keeps := by
  intro req entity h
  rw [hexact req entity]
  exact decide_eq_true h

/-- What the token store returns for a `containsAny reqTokens` read. -/
def readTokens (tstore : TokenStore) (entities : List Query) (reqTokens : TokenSet) :
    List Query :=
  entities.filter (tstore.gives reqTokens)

/--
**Sound token-index pushdown**: if `tstore.Keeps` and every entity passing
`check` shares at least one token with `reqTokens`, reading via `readTokens`
and running `check` produces the exact plain check list.
-/
theorem filter_readTokens (hkeeps : tstore.Keeps)
    (hcovers : ∀ entity ∈ entities, check entity = true →
      ∃ t ∈ reqTokens, t ∈ tstore.entityTokens entity) :
    (tstore.readTokens entities reqTokens).filter check = entities.filter check := by
  unfold readTokens
  rw [List.filter_filter]
  apply List.filter_congr
  intro entity hmem
  cases hc : check entity with
  | false => simp
  | true =>
    have hg : tstore.gives reqTokens entity = true :=
      hkeeps reqTokens entity (hcovers entity hmem hc)
    simp [hg]

/--
**Exact token-index read**: when `tstore.Exact` and token overlap is exact for
`check` on `entities`, `readTokens` itself IS the plain list (enabling exact
store-side `COUNT` and `LIMIT` directly on the token index).
-/
theorem readTokens_eq_filter_of_exact (hexact : tstore.Exact)
    (hequiv : ∀ entity ∈ entities,
      check entity = true ↔ ∃ t ∈ reqTokens, t ∈ tstore.entityTokens entity) :
    tstore.readTokens entities reqTokens = entities.filter check := by
  unfold readTokens
  apply List.filter_congr
  intro entity hmem
  rw [hexact reqTokens entity, Bool.eq_iff_iff, decide_eq_true_eq]
  exact (hequiv entity hmem).symm

end TokenStore

/-! ### Concrete proved-by-construction scope token scheme -/

/-- Canonical string tag of a `Value` for scope token encoding. -/
def valueTag : Value → String
  | .text s => "t:" ++ s
  | .number n => "n:" ++ toString n
  | .boolean b => "b:" ++ toString b

/-- Canonical token for a carried `(kind, id)` pair. -/
def pairScopeToken (kindName : String) (id : Value) : Value :=
  .text (kindName ++ ":" ++ valueTag id)

/-- Global token carried by every entity so unscoped/global grants still match. -/
def globalScopeToken : Value := .text "*"

/--
**The scope tokens stored on an entity** (`O(#ownership fields) + 1`):
`globalScopeToken` plus `pairScopeToken k id` for every carried kind `k`
where `kinds.carriedId entityKind entity k = some id`.
-/
def entityScopeTokens (kinds : Kinds) (entityKind : EntityKind) (entity : Query) : TokenSet :=
  globalScopeToken ::
    kinds.filterMap fun kind =>
      match kind.sort with
      | .carried _ =>
        (kinds.carriedId entityKind entity kind.name).map (pairScopeToken kind.name)
      | _ => none

/-- Every entity carries `globalScopeToken`. -/
theorem mem_entityScopeTokens_global {kinds : Kinds} {entityKind : EntityKind} {entity : Query} :
    globalScopeToken ∈ entityScopeTokens kinds entityKind entity :=
  List.mem_cons_self

/-- If `k` is a carried kind and `kinds.carriedId entityKind entity k = some id`,
then `pairScopeToken k id ∈ entityScopeTokens kinds entityKind entity`. -/
theorem mem_entityScopeTokens_pair {kinds : Kinds} {entityKind : EntityKind} {entity : Query}
    {name field : String} {id : Value}
    (hsort : (kinds.kind name).map Kind.sort = some (.carried field))
    (hid : kinds.carriedId entityKind entity name = some id) :
    pairScopeToken name id ∈ entityScopeTokens kinds entityKind entity := by
  obtain ⟨kind, hkind, hfield⟩ := Option.map_eq_some_iff.mp hsort
  obtain ⟨hmem, hname⟩ := Kinds.mem_of_kind hkind
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨kind, hmem, ?_⟩)
  rw [hfield, hname, hid]
  rfl

/-- Pick a representative token for one scope: the first pair `(k, id) ∈ scope`
that is a carried kind of `entityKind`, or `globalScopeToken` if `scope` names
no carried kind of `entityKind`. -/
def scopeRepresentativeToken (kinds : Kinds) (entityKind : EntityKind) (scope : Scope) : Value :=
  match scope.find? fun pair =>
    match (kinds.kind pair.1).map Kind.sort with
    | some (.carried _) => (kinds.fieldOf entityKind pair.1).isSome
    | _ => false with
  | some pair => pairScopeToken pair.1 pair.2
  | none => globalScopeToken

/-- **Every entity lying in `scope` carries `scopeRepresentativeToken kinds entityKind scope`.** -/
theorem mem_entityScopeTokens_representative {kinds : Kinds} {completed scope : Scope}
    {entityKind : EntityKind} {entity : Query}
    (hlies : kinds.LiesIn completed entityKind entity scope) :
    scopeRepresentativeToken kinds entityKind scope ∈ entityScopeTokens kinds entityKind entity := by
  unfold scopeRepresentativeToken
  cases hfind : scope.find? (fun pair =>
      match (kinds.kind pair.1).map Kind.sort with
      | some (.carried _) => (kinds.fieldOf entityKind pair.1).isSome
      | _ => false) with
  | none => exact mem_entityScopeTokens_global
  | some pair =>
    have hmem : pair ∈ scope := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    cases hsort : (kinds.kind pair.1).map Kind.sort with
    | none => simp [hsort] at hpred
    | some sort =>
      cases sort with
      | carried field =>
        have hgives := hlies pair hmem
        unfold Kinds.Gives at hgives
        simp only [hsort] at hgives
        exact mem_entityScopeTokens_pair hsort hgives
      | _ => simp [hsort] at hpred

namespace Directory

/--
**The request scope tokens for a user and request**: for every `(actor, scope)`
in `dir.reach user` whose policy's normalized declared condition is not
`Condition.never` (pruning actors that cannot grant this message!), emits
`scopeRepresentativeToken kinds entityKind scope`.
-/
def requestScopeTokens (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (user : Actor) (entityKind : EntityKind) (known : Known)
    (declared : List Declaration := []) : TokenSet :=
  ((dir.reach user).filter fun pair =>
      decide (((owned pair.1).declaredCondition known declared).normalize ≠ .never)).map
    fun pair => scopeRepresentativeToken kinds entityKind pair.2

/-- **Coverage of `requestScopeTokens`**: every entity allowed by
`AllowsEntityIn` shares at least one token with `requestScopeTokens`. -/
theorem requestScopeTokens_covers {dir : Directory} {kinds : Kinds} {owned : Actor → Policy}
    {user : Actor} {context : Scope} {entityKind : EntityKind} {known : Known}
    {declared : List Declaration} {entity : Query}
    (hof : known.Of entity)
    (hdeclared : ∀ d ∈ declared, d.Holds entity)
    (hallows : dir.AllowsEntityIn kinds owned user context entityKind known.message known.actor
      entity) :
    ∃ t ∈ dir.requestScopeTokens kinds owned user entityKind known declared,
      t ∈ entityScopeTokens kinds entityKind entity := by
  obtain ⟨_, actor, ⟨scope, hheld, hlies⟩, hpol⟩ := hallows
  have hcond : (((owned actor).declaredCondition known declared).normalize).Holds entity :=
    Condition.holds_normalize_iff.mpr
      (Policy.holds_declaredCondition_of_allowsEntity hof hdeclared hpol)
  have hne : ((owned actor).declaredCondition known declared).normalize ≠ .never := by
    intro hnever
    rw [hnever] at hcond
    exact Condition.not_holds_never hcond
  refine ⟨scopeRepresentativeToken kinds entityKind scope, ?_,
    mem_entityScopeTokens_representative hlies⟩
  unfold requestScopeTokens
  exact List.mem_map.mpr
    ⟨(actor, scope),
      List.mem_filter.mpr ⟨mem_reach.mpr hheld, decide_eq_true hne⟩, rfl⟩

/--
**Sound multi-valued token-index pushdown for `Directory.visibleIn`**: when
each entity's stored token field holds `entityScopeTokens` and the token store
keeps the contract, `readTokens` + plain check returns the exact `visibleIn`.
-/
theorem visibleIn_readTokens_scopeTokens {dir : Directory} {kinds : Kinds}
    {owned : Actor → Policy} {user : Actor} {context : Scope} {entityKind : EntityKind}
    {known : Known} {declared : List Declaration} {entities : List Query}
    {tstore : TokenStore}
    (hkeeps : tstore.Keeps)
    (htokens : ∀ entity ∈ entities,
      tstore.entityTokens entity = entityScopeTokens kinds entityKind entity)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ d ∈ declared, d.Holds entity) :
    dir.visibleIn kinds owned user context entityKind known.message known.actor
        (tstore.readTokens entities
          (dir.requestScopeTokens kinds owned user entityKind known declared)) =
      dir.visibleIn kinds owned user context entityKind known.message known.actor entities :=
  TokenStore.filter_readTokens hkeeps fun entity hmem hcheck => by
    rw [htokens entity hmem]
    exact requestScopeTokens_covers (hof entity hmem) (hdeclared entity hmem)
      (of_decide_eq_true hcheck)

/--
**Sound multi-valued token-index pushdown for `Directory.visibleBounded`**:
using the guarded reach policies, `readTokens` + plain bounded check returns
the exact `visibleBounded`.
-/
theorem visibleBounded_readTokens_scopeTokens {dir : Directory} {kinds : Kinds}
    {owned : Actor → Policy} {limits : Limits} {who : Identification} {context : Scope}
    {entityKind : EntityKind} {known : Known} {declared : List Declaration}
    {entities : List Query} {tstore : TokenStore}
    (hkeeps : tstore.Keeps)
    (htokens : ∀ entity ∈ entities,
      tstore.entityTokens entity = entityScopeTokens kinds entityKind entity)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ d ∈ declared, d.Holds entity) :
    dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        (tstore.readTokens entities
          (dir.requestScopeTokens kinds (dir.guarded limits.guard owned who.user known.message)
            who.user entityKind known declared)) =
      dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        entities :=
  TokenStore.filter_readTokens hkeeps fun entity hmem hcheck => by
    rw [htokens entity hmem]
    exact requestScopeTokens_covers (hof entity hmem) (hdeclared entity hmem)
      (of_decide_eq_true hcheck).1

end Directory

/-! ## Part 4: Cross-record mirrored helper fields -/

/--
**A cross-record mirrored field**: copies the source field `@record.sourceField`
from a related record (for example, `@project.archived` or `@org.plan`) onto
a stored field `field` of the child entity so that queries on `@record.sourceField`
can be pushed directly into the child entity's store query.
-/
structure Mirror where
  /-- Stored field name on the child entity (e.g. `"_project_archived"`). -/
  field : String
  /-- Name of the source record (e.g. `"project"`). -/
  record : String
  /-- Name of the source field on that record (e.g. `"archived"`). -/
  sourceField : String
deriving DecidableEq, Repr

namespace Mirror

variable {mirror : Mirror} {mirrors : List Mirror} {entity : Query}

/-- The source key `@record.sourceField` that this mirror copies. -/
def sourceKey (mirror : Mirror) : Key :=
  markRecordField mirror.record mirror.sourceField

/-- A mirror is well named when its stored field, source record name, and
source field name are valid field names. -/
def WellNamed (mirror : Mirror) : Prop :=
  isFieldName mirror.field = true ∧
    isFieldName mirror.record = true ∧
    isFieldName mirror.sourceField = true

instance decidableWellNamed (mirror : Mirror) : Decidable mirror.WellNamed := by
  unfold WellNamed; infer_instance

/--
**Mirror synchronization invariant**: the child entity's stored field
`mirror.field` equals `@record.sourceField`, AND the source record is present
on the entity (`(entity (markRecord mirror.record)).isSome = true`, ensuring
that exclusions on `@record.sourceField` are not left out).
-/
def Synced (mirror : Mirror) (entity : Query) : Prop :=
  entity (markField mirror.field) = entity mirror.sourceKey ∧
    (entity (markRecord mirror.record)).isSome = true

instance decidableSynced (mirror : Mirror) (entity : Query) : Decidable (mirror.Synced entity) := by
  unfold Synced; infer_instance

/--
**Composing `Mirror.Synced` with `Kept.History`**: if the source record
field's history `hist` is unchanged from a stamp `stamp` through `use`, the
mirror was synced at a moment `syncedAt ≤ use` that holds the stamp, and the
entity's stored mirror field equals `hist.stored syncedAt` while the entity's
live source key reads `hist.stored use` (with the record passed), then
`mirror.Synced entity` holds at `use`.
-/
theorem synced_of_history_unchanged {hist : Kept.History (Option Value)}
    {syncedAt stamp use : Nat}
    (hback : hist.NeverBack) (hholds : hist.Holds syncedAt stamp)
    (horder : syncedAt ≤ use) (hunch : hist.Unchanged stamp use)
    (hmirrored : entity (markField mirror.field) = hist.stored syncedAt)
    (hlive : entity mirror.sourceKey = hist.stored use)
    (hpassed : (entity (markRecord mirror.record)).isSome = true) :
    mirror.Synced entity :=
  ⟨hmirrored.trans ((hist.stored_eq_of_holds hback hholds horder hunch).trans hlive.symm), hpassed⟩

end Mirror

namespace Known

variable {known : Known} {mirrors : List Mirror} {declared : List Declaration}
variable {pattern : Pattern} {entity : Query} {key : Key} {sure : Bool}

/--
**What is known of a key, extended with cross-record mirrors**: any key that
`known.factOf` marks `.unread` and that matches `m.sourceKey` for some
`m ∈ mirrors` is promoted to `.field m.field`.
-/
def mirroredFactOf (known : Known) (mirrors : List Mirror) (key : Key) : Fact :=
  match known.factOf key with
  | .unread =>
    match mirrors.find? fun m => decide (key = m.sourceKey) with
    | some m => .field m.field
    | none => .unread
  | other => other

/-- A key that `mirroredFactOf` calls `.known` is already `.known` in `known`. -/
theorem mirroredFactOf_known_iff :
    known.mirroredFactOf mirrors key = .known ↔ known.factOf key = .known := by
  unfold mirroredFactOf
  cases h : known.factOf key with
  | known => simp
  | field name => simp
  | unread =>
    simp only [reduceCtorEq, iff_false]
    cases mirrors.find? fun m => decide (key = m.sourceKey) <;> simp

/-- When `mirroredFactOf` produces `.field name`, either `known.factOf key = .field name`
or `known.factOf key = .unread` and some mirror `m ∈ mirrors` maps `key` to `name`. -/
theorem mirroredFactOf_field_cases {name : String}
    (hfact : known.mirroredFactOf mirrors key = .field name) :
    known.factOf key = .field name ∨
      (known.factOf key = .unread ∧
        ∃ m ∈ mirrors, key = m.sourceKey ∧ name = m.field) := by
  unfold mirroredFactOf at hfact
  cases h : known.factOf key with
  | known => rw [h] at hfact; cases hfact
  | field f =>
    rw [h] at hfact
    cases hfact
    exact .inl rfl
  | unread =>
    rw [h] at hfact
    cases hf : mirrors.find? (fun m => decide (key = m.sourceKey)) with
    | none => rw [hf] at hfact; cases hfact
    | some m =>
      rw [hf] at hfact
      cases hfact
      have hdec := List.find?_some hf
      exact .inr ⟨rfl, m, List.mem_of_find?_eq_some hf, of_decide_eq_true hdec, rfl⟩

/-- **Value of a mirrored field key in `gather`**: equals `entity (markField name)`
when every mirror is synced on `entity`. -/
theorem gather_of_mirroredField {name : String}
    (hsynced : ∀ m ∈ mirrors, m.Synced entity)
    (hfact : known.mirroredFactOf mirrors key = .field name) :
    gather known.message known.actor entity key = entity (markField name) := by
  rcases mirroredFactOf_field_cases hfact with hown | ⟨hunread, m, hm, rfl, rfl⟩
  · exact gather_of_field hown
  · rw [gather_of_unread hunread, (hsynced m hm).1]

/-- **A mirrored field key is never left out** when every mirror is well named
and synced on `entity`. -/
theorem leftOut_of_mirroredField {name : String}
    (hwell : ∀ m ∈ mirrors, m.WellNamed)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity)
    (hfact : known.mirroredFactOf mirrors key = .field name) :
    leftOut (gather known.message known.actor entity) key = false := by
  rcases mirroredFactOf_field_cases hfact with hown | ⟨_, m, hm, rfl, rfl⟩
  · exact leftOut_of_field hown
  · obtain ⟨_, hrec, _⟩ := hwell m hm
    obtain ⟨mark, hmark⟩ := Option.isSome_iff_exists.mp (hsynced m hm).2
    have hgathered : (gather known.message known.actor entity (markRecord m.record)).isSome = true := by
      rw [gather_of_stored (sourceOf_markRecord m.record), hmark]
      cases known.actor (markRecord m.record) <;> rfl
    obtain ⟨gmark, hgmark⟩ := Option.isSome_iff_exists.mp hgathered
    exact leftOut_markRecordField_of_passed m.sourceField hrec hgmark

/-- Field tests of a pattern using `mirroredFactOf`. -/
def mirroredTests (known : Known) (mirrors : List Mirror) (pattern : Pattern) : List Condition :=
  pattern.filterMap fun pair =>
    match known.mirroredFactOf mirrors pair.1 with
    | .field name => some (Condition.ofPair name pair.2)
    | _ => none

/-- Semantics of `mirroredTests`. -/
theorem holds_mirroredTests_iff :
    (Condition.all (known.mirroredTests mirrors pattern)).Holds entity ↔
      ∀ pair ∈ pattern, ∀ name, known.mirroredFactOf mirrors pair.1 = .field name →
        meets (entity (markField name)) pair.2 = true := by
  rw [Condition.holds_all_iff]
  unfold mirroredTests
  constructor
  · intro hall pair hpair name hfact
    exact Condition.holds_ofPair_iff.mp <|
      hall (Condition.ofPair name pair.2)
        (List.mem_filterMap.mpr ⟨pair, hpair, by rw [hfact]⟩)
  · intro hall cond hcond
    obtain ⟨pair, hpair, hsome⟩ := List.mem_filterMap.mp hcond
    cases hfact : known.mirroredFactOf mirrors pair.1 with
    | known => rw [hfact] at hsome; cases hsome
    | unread => rw [hfact] at hsome; cases hsome
    | field name =>
      rw [hfact] at hsome
      cases hsome
      exact Condition.holds_ofPair_iff.mpr (hall pair hpair name hfact)

/-- Coverage of a pattern using `mirroredFactOf` and `declared`. -/
def mirroredCoversWith (known : Known) (declared : List Declaration) (mirrors : List Mirror)
    (pattern : Pattern) : Bool :=
  pattern.all fun pair =>
    decide (known.mirroredFactOf mirrors pair.1 ≠ .unread) ||
      declared.any fun d => d.exactly && decide (d.pair = pair)

theorem mirroredCoversWith_iff :
    known.mirroredCoversWith declared mirrors pattern = true ↔
      ∀ pair ∈ pattern, known.mirroredFactOf mirrors pair.1 ≠ .unread ∨
        ∃ d ∈ declared, d.exactly = true ∧ d.pair = pair := by
  unfold mirroredCoversWith
  rw [List.all_eq_true]
  refine forall_congr' fun pair => imp_congr_right fun _ => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]

/-- Coverage of an excluded pattern using `mirroredFactOf`. -/
def mirroredCovers (known : Known) (mirrors : List Mirror) (pattern : Pattern) : Bool :=
  pattern.all fun pair => decide (known.mirroredFactOf mirrors pair.1 ≠ .unread)

theorem mirroredCovers_iff :
    known.mirroredCovers mirrors pattern = true ↔
      ∀ pair ∈ pattern, known.mirroredFactOf mirrors pair.1 ≠ .unread := by
  unfold mirroredCovers
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]

/-- Condition of a granted pattern using declarations and mirrors. -/
def mirroredGranted (known : Known) (declared : List Declaration) (mirrors : List Mirror)
    (sure : Bool) (pattern : Pattern) : Condition :=
  if known.left pattern && (!sure || known.mirroredCoversWith declared mirrors pattern) then
    Condition.all (known.mirroredTests mirrors pattern ++ Declaration.tests declared pattern)
  else Condition.never

/-- Condition of an excluded pattern using mirrors. -/
def mirroredExcluded (known : Known) (mirrors : List Mirror) (sure : Bool)
    (pattern : Pattern) : Condition :=
  if known.bites pattern && (sure || known.mirroredCovers mirrors pattern) then
    Condition.not (Condition.all (known.mirroredTests mirrors pattern))
  else Condition.always

/-- Soundness of `mirroredGranted`. -/
theorem holds_mirroredGranted_of_matches
    (hof : known.Of entity)
    (hdeclared : ∀ d ∈ declared, d.Holds entity)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity)
    (hmatch : Matches pattern (gather known.message known.actor entity)) :
    (known.mirroredGranted declared mirrors false pattern).Holds entity := by
  have hleft : known.left pattern = true := (left_of_matches hof hmatch).1
  unfold mirroredGranted
  simp only [hleft, Bool.not_false, Bool.true_or, Bool.and_self, ↓reduceIte]
  rw [Condition.holds_all_iff]
  intro c hc
  rcases List.mem_append.mp hc with hm | hd
  · have hmt : (Condition.all (known.mirroredTests mirrors pattern)).Holds entity := by
      rw [holds_mirroredTests_iff]
      intro pair hpair name hfact
      rw [← gather_of_mirroredField hsynced hfact]
      exact matches_iff_meets.mp hmatch pair hpair
    exact Condition.holds_all_iff.mp hmt c hm
  · obtain ⟨d, hdMem, hpair, rfl⟩ := Declaration.mem_tests_iff.mp hd
    have hmeets := matches_iff_meets.mp hmatch d.pair hpair
    have hderiv : gather known.message known.actor entity (markDerived d.name) =
        entity (markDerived d.name) := gather_of_derived (sourceOf_markDerived d.name)
    rw [Declaration.pair, hderiv] at hmeets
    exact (hdeclared d hdMem).1 hmeets

/-- Sufficiency of `mirroredGranted true`. -/
theorem matches_of_holds_mirroredGranted
    (hof : known.Of entity)
    (hdeclared : ∀ d ∈ declared, d.Holds entity)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity)
    (hholds : (known.mirroredGranted declared mirrors true pattern).Holds entity) :
    Matches pattern (gather known.message known.actor entity) := by
  unfold mirroredGranted at hholds
  split at hholds
  · rename_i hboth
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hboth
    obtain ⟨hleft, hcov⟩ := hboth
    rw [matches_iff_meets]
    intro pair hpair
    cases hmf : known.mirroredFactOf mirrors pair.1 with
    | known =>
      have hk := mirroredFactOf_known_iff.mp hmf
      rw [gather_of_known hof hk]
      exact left_iff.mp hleft pair hpair hk
    | field name =>
      rw [gather_of_mirroredField hsynced hmf]
      have hmt : (Condition.all (known.mirroredTests mirrors pattern)).Holds entity :=
        Condition.holds_all_iff.mpr fun c hc =>
          Condition.holds_all_iff.mp hholds c (List.mem_append.mpr (.inl hc))
      exact holds_mirroredTests_iff.mp hmt pair hpair name hmf
    | unread =>
      rcases mirroredCoversWith_iff.mp hcov pair hpair with hne | ⟨d, hdMem, hexact, hdpair⟩
      · exact absurd hmf hne
      · subst hdpair
        have hdHolds : d.condition.Holds entity :=
          Condition.holds_all_iff.mp hholds d.condition
            (List.mem_append.mpr (.inr (Declaration.mem_tests_iff.mpr ⟨d, hdMem, hpair, rfl⟩)))
        have hderiv : gather known.message known.actor entity (markDerived d.name) =
            entity (markDerived d.name) := gather_of_derived (sourceOf_markDerived d.name)
        rw [Declaration.pair, hderiv]
        exact (hdeclared d hdMem).2 hexact hdHolds
  · exact absurd hholds Condition.not_holds_never

/-- Soundness of `mirroredExcluded`. -/
theorem holds_mirroredExcluded_of_not_matches
    (hof : known.Of entity)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity)
    (hclear : ¬ Matches (answerable (gather known.message known.actor entity) pattern)
      (gather known.message known.actor entity)) :
    (known.mirroredExcluded mirrors false pattern).Holds entity := by
  unfold mirroredExcluded
  split
  · rename_i hboth
    simp only [Bool.false_or, Bool.and_eq_true] at hboth
    obtain ⟨hbites, hcov⟩ := hboth
    rw [Condition.holds_not_iff]
    intro htests
    apply hclear
    rw [matches_iff_meets]
    intro pair hpair
    obtain ⟨hmem, hleft⟩ := mem_answerable_iff.mp hpair
    cases hmf : known.mirroredFactOf mirrors pair.1 with
    | known =>
      have hk := mirroredFactOf_known_iff.mp hmf
      rw [leftOut_of_known hof hk] at hleft
      rw [gather_of_known hof hk]
      rcases bites_iff.mp hbites pair hmem hk with hout | hmeets
      · rw [hleft] at hout; cases hout
      · exact hmeets
    | field name =>
      rw [gather_of_mirroredField hsynced hmf]
      exact holds_mirroredTests_iff.mp htests pair hmem name hmf
    | unread =>
      exact absurd hmf (mirroredCovers_iff.mp hcov pair hmem)
  · exact Condition.holds_always

/-- Sufficiency of `mirroredExcluded true`. -/
theorem not_matches_of_holds_mirroredExcluded
    (hof : known.Of entity)
    (hwell : ∀ m ∈ mirrors, m.WellNamed)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity)
    (hholds : (known.mirroredExcluded mirrors true pattern).Holds entity) :
    ¬ Matches (answerable (gather known.message known.actor entity) pattern)
      (gather known.message known.actor entity) := by
  intro hmatch
  have hbites : known.bites pattern = true := (bites_of_matches hof hmatch).1
  unfold mirroredExcluded at hholds
  simp only [hbites, Bool.true_or, Bool.and_self, ↓reduceIte] at hholds
  apply Condition.holds_not_iff.mp hholds
  rw [holds_mirroredTests_iff]
  intro pair hpair name hfact
  rw [← gather_of_mirroredField hsynced hfact]
  exact matches_iff_meets.mp hmatch pair
    (mem_answerable_iff.mpr ⟨hpair, leftOut_of_mirroredField hwell hsynced hfact⟩)

/-- `mirroredTests` are all well named when the pattern and mirrors are well named. -/
theorem wellNamed_mirroredTests (hpat : ∀ pair ∈ pattern, isPolicyKey pair.1 = true)
    (hmirrors : ∀ m ∈ mirrors, m.WellNamed) :
    ∀ c ∈ known.mirroredTests mirrors pattern, c.WellNamed := by
  intro c hc
  obtain ⟨pair, hpair, hsome⟩ := List.mem_filterMap.mp hc
  cases hmf : known.mirroredFactOf mirrors pair.1 with
  | known => rw [hmf] at hsome; cases hsome
  | unread => rw [hmf] at hsome; cases hsome
  | field name =>
    rw [hmf] at hsome
    cases hsome
    rcases mirroredFactOf_field_cases hmf with hown | ⟨_, m, hm, _, rfl⟩
    · obtain ⟨_, _, hownField⟩ := factOf_field_iff.mp hown
      have hfn := isFieldName_of_ownField hownField (hpat pair hpair)
      unfold Condition.ofPair
      split <;> simp [Condition.WellNamed, Condition.fields, hfn]
    · have hfn := (hmirrors m hm).1
      unfold Condition.ofPair
      split <;> simp [Condition.WellNamed, Condition.fields, hfn]

end Known

namespace Policy

variable {policy : Policy} {known : Known} {declared : List Declaration}
variable {mirrors : List Mirror} {entity : Query} {sure : Bool}

private theorem mem_patterns_of_mem_exclusions {p : Pattern}
    (hmem : p ∈ policy.exclusions) : p ∈ policy.patterns := by
  induction policy with
  | grant _ => cases hmem
  | union a b iha ihb =>
    rcases List.mem_append.mp hmem with ha | hb
    · exact List.mem_append.mpr (.inl (iha ha))
    · exact List.mem_append.mpr (.inr (ihb hb))
  | excluding base excl ih =>
    rcases List.mem_append.mp hmem with hb | he
    · exact List.mem_append.mpr (.inl (ih hb))
    · exact List.mem_append.mpr (.inr he)

/-- **Mirrored condition of a policy** (sound when `sure = false`, sufficient
when `sure = true`), built directly via `Policy.conditionOf`. -/
def mirroredWith (policy : Policy) (known : Known) (declared : List Declaration)
    (mirrors : List Mirror) (sure : Bool) : Condition :=
  policy.conditionOf (known.mirroredGranted declared mirrors sure)
    (known.mirroredExcluded mirrors sure)

/-- Sound mirrored condition of a policy (normalized). -/
def mirroredCondition (policy : Policy) (known : Known) (declared : List Declaration)
    (mirrors : List Mirror) : Condition :=
  (policy.mirroredWith known declared mirrors false).normalize

/-- Sufficient (sure) mirrored condition of a policy (normalized). -/
def mirroredSufficient (policy : Policy) (known : Known) (declared : List Declaration)
    (mirrors : List Mirror) : Condition :=
  (policy.mirroredWith known declared mirrors true).normalize

/-- A policy is covered with declarations and mirrors when every left granted
pattern is covered by `mirroredCoversWith` and every biting excluded pattern
is covered by `mirroredCovers`. -/
def MirroredCovered (policy : Policy) (known : Known) (declared : List Declaration)
    (mirrors : List Mirror) : Prop :=
  (∀ p ∈ policy.grants, known.left p = true → known.mirroredCoversWith declared mirrors p = true) ∧
    (∀ p ∈ policy.exclusions, known.bites p = true → known.mirroredCovers mirrors p = true)

instance decidableMirroredCovered (policy : Policy) (known : Known) (declared : List Declaration)
    (mirrors : List Mirror) : Decidable (policy.MirroredCovered known declared mirrors) := by
  unfold MirroredCovered; infer_instance

/-- **Soundness of `Policy.mirroredCondition`**. -/
theorem holds_mirroredCondition_of_allowsEntity
    (hof : known.Of entity)
    (hdeclared : ∀ d ∈ declared, d.Holds entity)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity)
    (hallows : policy.AllowsEntity known.message known.actor entity) :
    (policy.mirroredCondition known declared mirrors).Holds entity :=
  Condition.holds_normalize_iff.mpr <|
    holds_conditionOf_of_allowsEntity
      (fun _ _ hm => Known.holds_mirroredGranted_of_matches hof hdeclared hsynced hm)
      (fun _ _ hclear => Known.holds_mirroredExcluded_of_not_matches hof hsynced hclear)
      hallows

/-- **Sufficiency of `Policy.mirroredSufficient`**. -/
theorem allowsEntity_of_holds_mirroredSufficient
    (hof : known.Of entity)
    (hdeclared : ∀ d ∈ declared, d.Holds entity)
    (hwellM : ∀ m ∈ mirrors, m.WellNamed)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity)
    (hholds : (policy.mirroredSufficient known declared mirrors).Holds entity) :
    policy.AllowsEntity known.message known.actor entity :=
  allowsEntity_of_holds_conditionOf
    (fun _ _ hh => Known.matches_of_holds_mirroredGranted hof hdeclared hsynced hh)
    (fun _ _ hh => Known.not_matches_of_holds_mirroredExcluded hof hwellM hsynced hh)
    (Condition.holds_normalize_iff.mp hholds)

/-- Under `MirroredCovered`, `mirroredWith ... true = mirroredWith ... false`. -/
theorem mirroredSufficient_eq_mirroredCondition
    (hcov : policy.MirroredCovered known declared mirrors) :
    policy.mirroredSufficient known declared mirrors =
      policy.mirroredCondition known declared mirrors := by
  unfold mirroredSufficient mirroredCondition
  congr 1
  refine conditionOf_congr ?_ ?_
  · intro p hp
    unfold Known.mirroredGranted
    cases hleft : known.left p with
    | false => simp
    | true => simp [hcov.1 p hp hleft]
  · intro p hp
    unfold Known.mirroredExcluded
    cases hbites : known.bites p with
    | false => simp
    | true => simp [hcov.2 p hp hbites]

/-- **Exactness of `Policy.mirroredCondition` when covered.** -/
theorem allowsEntity_iff_holds_mirroredCondition
    (hcov : policy.MirroredCovered known declared mirrors)
    (hof : known.Of entity)
    (hdeclared : ∀ d ∈ declared, d.Holds entity)
    (hwellM : ∀ m ∈ mirrors, m.WellNamed)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity) :
    policy.AllowsEntity known.message known.actor entity ↔
      (policy.mirroredCondition known declared mirrors).Holds entity :=
  ⟨holds_mirroredCondition_of_allowsEntity hof hdeclared hsynced,
   fun h => allowsEntity_of_holds_mirroredSufficient hof hdeclared hwellM hsynced
     (by rw [mirroredSufficient_eq_mirroredCondition hcov]; exact h)⟩

/-- **`Policy.mirroredCondition` is well named** whenever the policy is well
formed and all declarations and mirrors are well named. -/
theorem wellNamed_mirroredCondition (hwell : policy.WellFormed)
    (hnamed : ∀ d ∈ declared, d.condition.WellNamed)
    (hwellM : ∀ m ∈ mirrors, m.WellNamed) :
    (policy.mirroredCondition known declared mirrors).WellNamed := by
  apply Condition.WellNamed.normalize
  refine wellNamed_conditionOf ?_ ?_
  · intro p hp
    unfold Known.mirroredGranted
    split
    · rw [Condition.wellNamed_all]
      intro c hc
      rcases List.mem_append.mp hc with hm | hd
      · exact Known.wellNamed_mirroredTests
          (fun pair hpair => hwell pair.1 (List.mem_flatMap.mpr
            ⟨p, mem_patterns_of_mem_grants hp, List.mem_map.mpr ⟨pair, hpair, rfl⟩⟩))
          hwellM c hm
      · obtain ⟨d, hdMem, _, rfl⟩ := Declaration.mem_tests_iff.mp hd
        exact hnamed d hdMem
    · simp [Condition.WellNamed, Condition.fields]
  · intro p hp
    unfold Known.mirroredExcluded
    split
    · intro f hf
      have hall : (Condition.all (known.mirroredTests mirrors p)).WellNamed :=
        Condition.wellNamed_all.mpr <| Known.wellNamed_mirroredTests
          (fun pair hpair => hwell pair.1 (List.mem_flatMap.mpr
            ⟨p, mem_patterns_of_mem_exclusions hp, List.mem_map.mpr ⟨pair, hpair, rfl⟩⟩))
          hwellM
      exact hall f hf
    · simp [Condition.WellNamed, Condition.fields]

end Policy

namespace Directory

variable {dir : Directory} {kinds : Kinds} {owned : Actor → Policy} {limits : Limits}
variable {who : Identification} {context : Scope} {entityKind : EntityKind}
variable {known : Known} {declared : List Declaration} {mirrors : List Mirror}
variable {entities : List Query} {store : Store}

/--
**Normalized bounded store condition with declarations and cross-record mirrors**:
conjoins the context condition, the guarded pinned reach policy's
`mirroredCondition`, and every request-bound policy's `mirroredCondition`.
-/
def mirroredConditionBounded (dir : Directory) (kinds : Kinds) (owned : Actor → Policy)
    (limits : Limits) (who : Identification) (context : Scope) (entityKind : EntityKind)
    (known : Known) (declared : List Declaration := [])
    (mirrors : List Mirror := []) : Condition :=
  let within := kinds.withinCondition (dir.withinContext context) entityKind
  let reach := (dir.pinnedEntity kinds
    (dir.guarded limits.guard owned who.user known.message) who.user
    entityKind).mirroredCondition known declared mirrors
  let boundConds := (dir.requestBounds kinds limits who context entityKind).map fun bound =>
    (bound.mirroredCondition known declared mirrors).given within.fixed
  (within.and ((reach.given within.fixed).and (Condition.all boundConds))).normalize

/-- Unfolded semantics of `mirroredConditionBounded`. -/
theorem holds_mirroredConditionBounded_iff {entity : Query} :
    (dir.mirroredConditionBounded kinds owned limits who context entityKind known declared
        mirrors).Holds entity ↔
      kinds.Within (dir.withinContext context) entityKind entity ∧
        ((dir.pinnedEntity kinds (dir.guarded limits.guard owned who.user known.message)
          who.user entityKind).mirroredCondition known declared mirrors).Holds entity ∧
        ∀ bound ∈ dir.requestBounds kinds limits who context entityKind,
          (bound.mirroredCondition known declared mirrors).Holds entity := by
  unfold mirroredConditionBounded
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

/-- `mirroredConditionBounded` is well named. -/
theorem wellNamed_mirroredConditionBounded
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ d ∈ declared, d.condition.WellNamed)
    (hwellM : ∀ m ∈ mirrors, m.WellNamed) :
    (dir.mirroredConditionBounded kinds owned limits who context entityKind known declared
      mirrors).WellNamed := by
  unfold mirroredConditionBounded
  dsimp only
  apply Condition.WellNamed.normalize
  rw [Condition.wellNamed_and, Condition.wellNamed_and]
  refine ⟨Kinds.wellNamed_withinCondition hwell,
    (Policy.wellNamed_mirroredCondition
      (definable_pinnedEntity (fun a => definable_guarded hall a) hwell).1 hnamed hwellM).given _,
    ?_⟩
  rw [Condition.wellNamed_all]
  intro c hc
  obtain ⟨bound, hmem, rfl⟩ := List.mem_map.mp hc
  exact (Policy.wellNamed_mirroredCondition
    (definable_requestBounds hbound hparts hwell bound hmem).1 hnamed hwellM).given _

/-- **Soundness of `mirroredConditionBounded`**. -/
theorem holds_mirroredConditionBounded_of_allowsEntityBounded {entity : Query}
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : known.Of entity)
    (hdeclared : ∀ d ∈ declared, d.Holds entity)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity)
    (hallows : dir.AllowsEntityBounded kinds owned limits who context entityKind
      known.message known.actor entity) :
    (dir.mirroredConditionBounded kinds owned limits who context entityKind known declared
      mirrors).Holds entity := by
  rw [holds_mirroredConditionBounded_iff]
  obtain ⟨hwithin, hreach⟩ :=
    (allowsEntityIn_iff_pinnedEntity hplaced hfields hstar).mp hallows.1
  have hreq := allowsEntity_requestBounds_of_allowsEntityBounded hplaced hfields hcredStar hallows
  exact ⟨hwithin,
    Policy.holds_mirroredCondition_of_allowsEntity hof hdeclared hsynced hreach,
    fun bound hmem =>
      Policy.holds_mirroredCondition_of_allowsEntity hof hdeclared hsynced (hreq bound hmem)⟩

/-- **Exactness of `mirroredConditionBounded` under context-fixed places and
mirrored coverage.** -/
theorem allowsEntityBounded_iff_holds_mirroredConditionBounded {entity : Query}
    (hfixes : kinds.ContextFixesPlaces (dir.withinContext context) entityKind)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hcovReach : (dir.pinnedEntity kinds
      (dir.guarded limits.guard owned who.user known.message) who.user
      entityKind).MirroredCovered known declared mirrors)
    (hcovBounds : ∀ bound ∈ dir.requestBounds kinds limits who context entityKind,
      bound.MirroredCovered known declared mirrors)
    (hof : known.Of entity)
    (hdeclared : ∀ d ∈ declared, d.Holds entity)
    (hwellM : ∀ m ∈ mirrors, m.WellNamed)
    (hsynced : ∀ m ∈ mirrors, m.Synced entity) :
    dir.AllowsEntityBounded kinds owned limits who context entityKind
        known.message known.actor entity ↔
      (dir.mirroredConditionBounded kinds owned limits who context entityKind known declared
        mirrors).Holds entity := by
  rw [allowsEntityBounded_iff_requestBounds hfixes hplaced hfields hcredStar,
    allowsEntityIn_iff_pinnedEntity hplaced hfields hstar, holds_mirroredConditionBounded_iff,
    Policy.allowsEntity_iff_holds_mirroredCondition hcovReach hof hdeclared hwellM hsynced,
    and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact forall_congr' fun bound => imp_congr_right fun hmem =>
    Policy.allowsEntity_iff_holds_mirroredCondition (hcovBounds bound hmem) hof hdeclared
      hwellM hsynced

/-- **Sound store list pushdown with cross-record mirrors and bounds.** -/
theorem visibleBounded_read_mirroredConditionBounded
    (hkeeps : store.Keeps)
    (hall : ∀ actor, (owned actor).Definable)
    (hbound : ∀ actor policy, limits.bound actor = some policy → policy.Definable)
    (hparts : ∀ parts, who.credential = some parts → ∀ part ∈ parts, part.2.Definable)
    (hwell : kinds.WellNamed)
    (hnamed : ∀ d ∈ declared, d.condition.WellNamed)
    (hwellM : ∀ m ∈ mirrors, m.WellNamed)
    (hplaced : kinds.PlacedChosen (dir.completed context) known.actor)
    (hfields : kinds.StatesNoField entityKind known.actor)
    (hstar : ∀ actor scope, HeldIn dir who.user actor scope → ∀ pair ∈ scope, pair.2 ≠ star)
    (hcredStar : ∀ parts, who.credential = some parts →
      ∀ part ∈ parts, ∀ pair ∈ part.1, pair.2 ≠ star)
    (hof : ∀ entity ∈ entities, known.Of entity)
    (hdeclared : ∀ entity ∈ entities, ∀ d ∈ declared, d.Holds entity)
    (hsynced : ∀ entity ∈ entities, ∀ m ∈ mirrors, m.Synced entity) :
    dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        (store.read entities
          (dir.mirroredConditionBounded kinds owned limits who context entityKind known declared
            mirrors)) =
      dir.visibleBounded kinds owned limits who context entityKind known.message known.actor
        entities :=
  visibleBounded_read hkeeps
    (wellNamed_mirroredConditionBounded hall hbound hparts hwell hnamed hwellM)
    fun entity hmem hallowed =>
      holds_mirroredConditionBounded_of_allowsEntityBounded hplaced hfields hstar hcredStar
        (hof entity hmem) (hdeclared entity hmem) (hsynced entity hmem) hallowed

end Directory

end SenecaAccess
