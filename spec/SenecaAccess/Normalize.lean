import SenecaAccess.Condition

/-!
# Condition normalisation and SQL three-valued `NULL` compilation

Two condition-level passes that tighten store pushdown without changing which
entities satisfy a condition:

1. **Condition normalisation (`Condition.normalize`).** Eliminates empty and
   singleton `oneOf`, removes duplicate conjuncts and disjuncts, folds
   contradictions (`f = v₁ ∧ f = v₂` for `v₁ ≠ v₂`, `c ∧ ¬c`, `f = v ∧ ¬present f`,
   `f = v ∧ f ∈ vs` for `v ∉ vs`), drops redundant `present f` alongside
   `equals f v` or non-empty `oneOf f vs`, removes subsumed disjuncts
   (`a ∨ (a ∧ b) → a`), and groups disjunctions of equalities on the same field
   into `oneOf` (`(common ∧ f = v₁) ∨ (common ∧ f = v₂) → common ∧ f ∈ [v₁, v₂]`).
   Every step preserves exact semantics (`Condition.holds_normalize_iff`) and
   stored-field naming (`Condition.WellNamed.normalize`).

2. **SQL three-valued `NULL` compilation (`SqlCondition`, `SqlCondition.ofCondition`).**
   In SQL's three-valued logic (`TRUE`, `FALSE`, `UNKNOWN`), comparisons against
   `NULL` (`=`, `!=`, `IN`, `NOT IN`) evaluate to `UNKNOWN`, and a `WHERE` clause
   keeps a row only when the predicate evaluates to `TRUE`. So naive SQL
   `WHERE NOT (col = v)` drops entities that lack `col`, violating the
   specification's `Condition.not` semantics (`SqlCondition.not_holds_naive_not_of_none`).
   `SqlCondition.ofCondition` compiles any `Condition` into negation normal form
   with explicit `IS NULL` guards (`col IS NULL OR col != v`,
   `col IS NULL OR col NOT IN vs`), which is proved to be always two-valued
   (`SqlCondition.eval3_ofCondition`) and exact (`SqlCondition.holds_ofCondition_iff`).
   `SqlStore.toStore` bridges a SQL store directly into `Store`, allowing SQL
   adapters to push exclusions down into `WHERE` while keeping `Store.Keeps`.
-/

namespace SenecaAccess

open Patrun

/-! ## Part 1: Condition normalisation -/

namespace Condition

variable {condition first second : Condition} {entity : Query}
variable {field : String} {value : Value} {values : List Value}

/-- Deduplicate a list while keeping the first occurrence of each element. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | head :: tail => head :: (dedup tail).filter (· != head)

theorem mem_dedup_iff {α : Type} [DecidableEq α] {xs : List α} {x : α} :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons head tail ih =>
    simp only [dedup, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq, ih]
    by_cases hx : x = head
    · simp [hx]
    · simp [hx]

/-- Normalize an atomic `oneOf` into `never`, `equals`, or a deduplicated `oneOf`. -/
def normOneOf (field : String) (values : List Value) : Condition :=
  match dedup values with
  | [] => never
  | [value] => equals field value
  | deduped => oneOf field deduped

theorem holds_normOneOf_iff :
    (normOneOf field values).Holds entity ↔ (oneOf field values).Holds entity := by
  unfold normOneOf
  cases h : dedup values with
  | nil =>
    simp only [not_holds_never, holds_oneOf_iff, false_iff, not_exists, not_and]
    intro v hv _
    have hmem := mem_dedup_iff.mpr hv
    rw [h] at hmem
    cases hmem
  | cons v rest =>
    cases rest with
    | nil =>
      simp only [holds_equals_iff, holds_oneOf_iff]
      constructor
      · intro heq
        refine ⟨v, mem_dedup_iff.mp (h ▸ List.mem_cons_self), heq⟩
      · rintro ⟨w, hw, heq⟩
        have hmem := mem_dedup_iff.mpr hw
        rw [h, List.mem_singleton] at hmem
        rwa [← hmem]
    | cons v₂ rest₂ =>
      simp only [holds_oneOf_iff]
      constructor
      · rintro ⟨w, hw, heq⟩
        exact ⟨w, mem_dedup_iff.mp (h ▸ hw), heq⟩
      · rintro ⟨w, hw, heq⟩
        exact ⟨w, h ▸ mem_dedup_iff.mpr hw, heq⟩

theorem fields_normOneOf_subset {name : String}
    (hmem : name ∈ (normOneOf field values).fields) : name ∈ (oneOf field values).fields := by
  unfold normOneOf at hmem
  cases h : dedup values with
  | nil => rw [h] at hmem; cases hmem
  | cons v rest =>
    cases rest with
    | nil => rw [h] at hmem; simpa [fields] using hmem
    | cons v₂ rest₂ => rw [h] at hmem; simpa [fields] using hmem

/-- Whether a list of conjuncts contains a direct contradiction. -/
def hasContradiction (cs : List Condition) : Bool :=
  cs.any fun c =>
    match c with
    | never => true
    | equals f v =>
      cs.any fun d =>
        match d with
        | equals f' v' => decide (f = f' ∧ v ≠ v')
        | not (present f') => decide (f = f')
        | oneOf f' vs => decide (f = f' ∧ v ∉ vs)
        | not inner => decide (inner = equals f v)
        | _ => false
    | other =>
      cs.any fun d =>
        match d with
        | not inner => decide (inner = other)
        | _ => false

theorem not_holds_of_hasContradiction {cs : List Condition}
    (hcontra : hasContradiction cs = true)
    (hall : ∀ c ∈ cs, c.Holds entity) : False := by
  obtain ⟨c, hc, hmatch⟩ := List.any_eq_true.mp hcontra
  have hhc := hall c hc
  cases c with
  | never => exact not_holds_never hhc
  | equals f v =>
    obtain ⟨d, hd, hdm⟩ := List.any_eq_true.mp hmatch
    have hhd := hall d hd
    have hfv := holds_equals_iff.mp hhc
    cases d with
    | equals f' v' =>
      obtain ⟨rfl, hne⟩ := of_decide_eq_true hdm
      exact hne (Option.some.inj (hfv.symm.trans (holds_equals_iff.mp hhd)))
    | oneOf f' vs =>
      obtain ⟨rfl, hnot⟩ := of_decide_eq_true hdm
      obtain ⟨w, hw, hfw⟩ := holds_oneOf_iff.mp hhd
      have heq : v = w := Option.some.inj (hfv.symm.trans hfw)
      exact hnot (heq ▸ hw)
    | not inner =>
      cases inner with
      | present f' =>
        have hf : f = f' := of_decide_eq_true hdm
        subst hf
        exact (holds_not_iff.mp hhd) (holds_present_iff.mpr ⟨v, hfv⟩)
      | _ =>
        have hin : _ = equals f v := of_decide_eq_true hdm
        rw [hin] at hhd
        exact (holds_not_iff.mp hhd) hhc
    | _ => cases hdm
  | always | oneOf _ _ | present _ | and _ _ | or _ _ | not _ =>
    obtain ⟨d, hd, hdm⟩ := List.any_eq_true.mp hmatch
    have hhd := hall d hd
    cases d with
    | not inner =>
      have hin : inner = _ := of_decide_eq_true hdm
      rw [hin] at hhd
      exact (holds_not_iff.mp hhd) hhc
    | _ => cases hdm

/-- Whether `present f` is implied by another conjunct already in `cs`. -/
def impliesPresent (cs : List Condition) (f : String) : Bool :=
  cs.any fun c =>
    match c with
    | equals f' _ => decide (f' = f)
    | oneOf f' (_ :: _) => decide (f' = f)
    | _ => false

theorem holds_present_of_impliesPresent {cs : List Condition}
    (himp : impliesPresent cs field = true) (hall : ∀ c ∈ cs, c.Holds entity) :
    (present field).Holds entity := by
  obtain ⟨c, hc, hmatch⟩ := List.any_eq_true.mp himp
  have hhc := hall c hc
  cases c with
  | equals f' v =>
    have hf : f' = field := of_decide_eq_true hmatch
    subst hf
    exact holds_present_iff.mpr ⟨v, holds_equals_iff.mp hhc⟩
  | oneOf f' vs =>
    cases vs with
    | nil => cases hmatch
    | cons _ _ =>
      have hf : f' = field := of_decide_eq_true hmatch
      subst hf
      obtain ⟨v, _, hv⟩ := holds_oneOf_iff.mp hhc
      exact holds_present_iff.mpr ⟨v, hv⟩
  | _ => cases hmatch

/-- Drop `present f` conjuncts when `cs` already contains an `equals` or non-empty `oneOf` on `f`. -/
def dropRedundantPresent (cs : List Condition) : List Condition :=
  cs.filter fun c =>
    match c with
    | present f => !impliesPresent cs f
    | _ => true

theorem holds_all_dropRedundantPresent_iff {cs : List Condition} :
    (∀ c ∈ dropRedundantPresent cs, c.Holds entity) ↔ ∀ c ∈ cs, c.Holds entity := by
  constructor
  · intro h c hc
    cases c with
    | present f =>
      by_cases himp : impliesPresent cs f = true
      · obtain ⟨d, hd, hdm⟩ := List.any_eq_true.mp himp
        have hhd : d.Holds entity := by
          apply h d
          refine List.mem_filter.mpr ⟨hd, ?_⟩
          cases d <;> simp at hdm ⊢
        cases d with
        | equals f' v =>
          have hf : f' = f := of_decide_eq_true hdm
          subst hf
          exact holds_present_iff.mpr ⟨v, holds_equals_iff.mp hhd⟩
        | oneOf f' vs =>
          cases vs with
          | nil => cases hdm
          | cons _ _ =>
            have hf : f' = f := of_decide_eq_true hdm
            subst hf
            obtain ⟨v, _, hv⟩ := holds_oneOf_iff.mp hhd
            exact holds_present_iff.mpr ⟨v, hv⟩
        | _ => cases hdm
      · apply h (present f)
        refine List.mem_filter.mpr ⟨hc, ?_⟩
        simp [himp]
    | always | never | equals _ _ | oneOf _ _ | and _ _ | or _ _ | not _ =>
      exact h _ (List.mem_filter.mpr ⟨hc, rfl⟩)
  · intro h c hc
    exact h c (List.mem_filter.mp hc).1

/-- Build an `and` from a list of conjuncts without trailing `always`. -/
def mkAnd : List Condition → Condition
  | [] => always
  | [c] => c
  | head :: tail => and head (mkAnd tail)

theorem holds_mkAnd_iff {cs : List Condition} :
    (mkAnd cs).Holds entity ↔ ∀ c ∈ cs, c.Holds entity := by
  induction cs with
  | nil => simp [mkAnd]
  | cons head tail ih =>
    cases tail with
    | nil => simp [mkAnd]
    | cons next rest => simp [mkAnd, ih]

theorem fields_mkAnd_subset {cs : List Condition} {name : String}
    (hmem : name ∈ (mkAnd cs).fields) : ∃ c ∈ cs, name ∈ c.fields := by
  induction cs with
  | nil => cases hmem
  | cons head tail ih =>
    cases tail with
    | nil => exact ⟨head, List.mem_cons_self, hmem⟩
    | cons next rest =>
      rcases List.mem_append.mp hmem with h | h
      · exact ⟨head, List.mem_cons_self, h⟩
      · obtain ⟨c, hc, hf⟩ := ih h
        exact ⟨c, List.mem_cons_of_mem _ hc, hf⟩

/-- Normalize a conjunction: flatten, deduplicate, drop redundant `present`, fold contradictions. -/
def normAnd (first second : Condition) : Condition :=
  let flat := dedup (first.conjuncts ++ second.conjuncts)
  if hasContradiction flat then never
  else mkAnd (dropRedundantPresent flat)

theorem holds_normAnd_iff :
    (normAnd first second).Holds entity ↔ (first.and second).Holds entity := by
  unfold normAnd
  dsimp only
  have hflat : (∀ c ∈ dedup (first.conjuncts ++ second.conjuncts), c.Holds entity) ↔
      (first.and second).Holds entity := by
    simp only [mem_dedup_iff, List.mem_append, or_imp, forall_and, holds_and_iff,
      ← holds_iff_conjuncts]
  split
  · rename_i hcontra
    simp only [not_holds_never, false_iff]
    intro h
    exact not_holds_of_hasContradiction hcontra (hflat.mpr h)
  · rw [holds_mkAnd_iff, holds_all_dropRedundantPresent_iff, hflat]

theorem fields_normAnd_subset {name : String}
    (hmem : name ∈ (normAnd first second).fields) : name ∈ (first.and second).fields := by
  unfold normAnd at hmem
  dsimp only at hmem
  split at hmem
  · cases hmem
  · obtain ⟨c, hc, hf⟩ := fields_mkAnd_subset hmem
    have hc' := mem_dedup_iff.mp (List.mem_filter.mp hc).1
    rcases List.mem_append.mp hc' with h | h
    · exact List.mem_append_left _ (fields_of_mem_conjuncts h hf)
    · exact List.mem_append_right _ (fields_of_mem_conjuncts h hf)

/-- Flatten top-level `or`s into a list of disjuncts, dropping `never`. -/
def disjuncts : Condition → List Condition
  | or first second => disjuncts first ++ disjuncts second
  | never => []
  | condition => [condition]

theorem holds_iff_disjuncts :
    condition.Holds entity ↔ ∃ d ∈ condition.disjuncts, d.Holds entity := by
  induction condition with
  | or _ _ ih₁ ih₂ => simp [disjuncts, ih₁, ih₂, or_and_right, exists_or]
  | _ => simp [disjuncts]

theorem fields_of_mem_disjuncts {d : Condition} {name : String}
    (hd : d ∈ condition.disjuncts) (hmem : name ∈ d.fields) : name ∈ condition.fields := by
  induction condition generalizing d with
  | or _ _ ih₁ ih₂ =>
    rcases List.mem_append.mp hd with h | h
    · exact List.mem_append_left _ (ih₁ h hmem)
    · exact List.mem_append_right _ (ih₂ h hmem)
  | never => cases hd
  | _ => rw [List.mem_singleton.mp hd] at hmem; exact hmem

/-- Whether disjunct `s` syntactically subsumes `d`: every conjunct of `s` is a conjunct of `d`. -/
def subsumes (s d : Condition) : Bool :=
  s.conjuncts.all fun c => decide (c ∈ d.conjuncts)

theorem holds_of_subsumes {s d : Condition} (hsub : subsumes s d = true)
    (hd : d.Holds entity) : s.Holds entity := by
  rw [holds_iff_conjuncts] at hd ⊢
  intro c hc
  exact hd c (of_decide_eq_true (List.all_eq_true.mp hsub c hc))

/-- Remove disjuncts that are subsumed by another distinct disjunct in the deduplicated list. -/
def dropSubsumed (ds : List Condition) : List Condition :=
  ds.filter fun d => !ds.any fun s => decide (s ≠ d) && subsumes s d

/-- Note: if `s` and `d` have the exact same conjuncts (e.g. `a ∧ b` and `b ∧ a`),
dropping both would be unsound! So `strictlySubsumes` requires `s.conjuncts.length < d.conjuncts.length`,
guaranteeing a strict well-founded order so no cycle can ever drop all elements. -/
def strictlySubsumes (s d : Condition) : Bool :=
  decide (s.conjuncts.length < d.conjuncts.length) && subsumes s d

def dropStrictlySubsumed (ds : List Condition) : List Condition :=
  ds.filter fun d => !ds.any fun s => strictlySubsumes s d

theorem exists_minimal_of_holds {ds : List Condition} {d : Condition}
    (hd : d ∈ ds) (hholds : d.Holds entity) :
    ∃ m ∈ dropStrictlySubsumed ds, m.Holds entity := by
  suffices h : ∀ n, ∀ d ∈ ds, d.conjuncts.length ≤ n → d.Holds entity →
      ∃ m ∈ dropStrictlySubsumed ds, m.Holds entity from
    h d.conjuncts.length d hd (Nat.le_refl _) hholds
  intro n
  induction n with
  | zero =>
    intro d hd hlen hh
    refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, hh⟩
    simp only [Bool.not_eq_true', List.any_eq_false, strictlySubsumes, Bool.and_eq_true,
      decide_eq_true_eq, not_and]
    intro s _ hlt
    omega
  | succ k ih =>
    intro d hd hlen hh
    by_cases hsub : ds.any (fun s => strictlySubsumes s d) = true
    · obtain ⟨s, hs, hss⟩ := List.any_eq_true.mp hsub
      simp only [strictlySubsumes, Bool.and_eq_true, decide_eq_true_eq] at hss
      exact ih s hs (by omega) (holds_of_subsumes hss.2 hh)
    · refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, hh⟩
      simp [hsub]

theorem holds_any_dropStrictlySubsumed_iff {ds : List Condition} :
    (∃ d ∈ dropStrictlySubsumed ds, d.Holds entity) ↔ ∃ d ∈ ds, d.Holds entity := by
  constructor
  · rintro ⟨d, hd, hh⟩
    exact ⟨d, (List.mem_filter.mp hd).1, hh⟩
  · rintro ⟨d, hd, hh⟩
    exact exists_minimal_of_holds hd hh

/-- Split a disjunct into `(commonPrefix, field, value)` when its last conjunct (or sole test)
is `equals field value`. Used to factor `(common ∧ f = v₁) ∨ (common ∧ f = v₂)` into
`common ∧ f ∈ [v₁, v₂]`, and `f = v₁ ∨ f = v₂` into `f ∈ [v₁, v₂]`. -/
def splitEquals : Condition → Option (List Condition × String × Value)
  | equals f v => some ([], f, v)
  | and first (equals f v) => some (first.conjuncts, f, v)
  | _ => none

theorem holds_of_splitEquals {d : Condition} {common : List Condition} {f : String} {v : Value}
    (hsplit : splitEquals d = some (common, f, v)) :
    d.Holds entity ↔ (∀ c ∈ common, c.Holds entity) ∧ (equals f v).Holds entity := by
  cases d with
  | equals f' v' =>
    simp only [splitEquals, Option.some.injEq, Prod.mk.injEq] at hsplit
    obtain ⟨rfl, rfl, rfl⟩ := hsplit
    simp
  | and first second =>
    cases second with
    | equals f' v' =>
      simp only [splitEquals, Option.some.injEq, Prod.mk.injEq] at hsplit
      obtain ⟨rfl, rfl, rfl⟩ := hsplit
      rw [holds_and_iff, holds_iff_conjuncts]
    | _ => cases hsplit
  | _ => cases hsplit

theorem fields_of_splitEquals {d : Condition} {common : List Condition} {f : String} {v : Value}
    (hsplit : splitEquals d = some (common, f, v)) :
    (∀ c ∈ common, ∀ name ∈ c.fields, name ∈ d.fields) ∧ f ∈ d.fields := by
  cases d with
  | equals f' v' =>
    simp only [splitEquals, Option.some.injEq, Prod.mk.injEq] at hsplit
    obtain ⟨rfl, rfl, rfl⟩ := hsplit
    simp [fields]
  | and first second =>
    cases second with
    | equals f' v' =>
      simp only [splitEquals, Option.some.injEq, Prod.mk.injEq] at hsplit
      obtain ⟨rfl, rfl, rfl⟩ := hsplit
      refine ⟨fun c hc name hn => List.mem_append_left _ (fields_of_mem_conjuncts hc hn),
        List.mem_append_right _ (by simp [fields])⟩
    | _ => cases hsplit
  | _ => cases hsplit

/-- Collect values from matching `(common, f, v)` disjuncts, returning `(matchedValues, remaining)`. -/
def collectGroup (common : List Condition) (f : String) :
    List Condition → List Value × List Condition
  | [] => ([], [])
  | head :: tail =>
    let (vs, rest) := collectGroup common f tail
    match splitEquals head with
    | some (c', f', v') =>
      if c' = common ∧ f' = f then (v' :: vs, rest)
      else (vs, head :: rest)
    | none => (vs, head :: rest)

theorem collectGroup_length_le (common : List Condition) (f : String) (ds : List Condition) :
    (collectGroup common f ds).2.length ≤ ds.length := by
  induction ds with
  | nil => simp [collectGroup]
  | cons head tail ih =>
    unfold collectGroup
    dsimp only
    cases hsp : splitEquals head with
    | none => simp [Nat.succ_le_succ ih]
    | some p =>
      rcases p with ⟨c', f', v'⟩
      dsimp only
      split
      · exact Nat.le_succ_of_le ih
      · exact Nat.succ_le_succ ih

theorem holds_collectGroup_iff (common : List Condition) (f : String) (ds : List Condition) :
    (∃ d ∈ ds, d.Holds entity) ↔
      ((∀ c ∈ common, c.Holds entity) ∧ ∃ v ∈ (collectGroup common f ds).1,
        (equals f v).Holds entity) ∨
      ∃ d ∈ (collectGroup common f ds).2, d.Holds entity := by
  induction ds with
  | nil => simp [collectGroup]
  | cons head tail ih =>
    unfold collectGroup
    dsimp only
    cases hsplit : splitEquals head with
    | none =>
      simp only [List.mem_cons, exists_eq_or_imp, ih]
      exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h),
        fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h)⟩
    | some p =>
      rcases p with ⟨c', f', v'⟩
      dsimp only
      split
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := heq
        have hhead := holds_of_splitEquals (entity := entity) hsplit
        simp only [List.mem_cons, exists_eq_or_imp, ih, hhead]
        constructor
        · rintro (⟨hc, hv⟩ | (⟨hc, v, hv, hev⟩ | hrest))
          · exact .inl ⟨hc, .inl hv⟩
          · exact .inl ⟨hc, .inr ⟨v, hv, hev⟩⟩
          · exact .inr hrest
        · rintro (⟨hc, hv | ⟨v, hv, hev⟩⟩ | hrest)
          · exact .inl ⟨hc, hv⟩
          · exact .inr (.inl ⟨hc, v, hv, hev⟩)
          · exact .inr (.inr hrest)
      · simp only [List.mem_cons, exists_eq_or_imp, ih]
        exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h),
          fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h)⟩

theorem fields_collectGroup_subset {common : List Condition} {f : String} {ds : List Condition}
    {d : Condition} {name : String}
    (hd : d ∈ (collectGroup common f ds).2) (hn : name ∈ d.fields) :
    ∃ orig ∈ ds, name ∈ orig.fields := by
  induction ds with
  | nil => simp [collectGroup] at hd
  | cons head tail ih =>
    unfold collectGroup at hd
    dsimp only at hd
    cases hsp : splitEquals head with
    | none =>
      rw [hsp] at hd
      rcases List.mem_cons.mp hd with rfl | ht
      · exact ⟨d, List.mem_cons_self, hn⟩
      · obtain ⟨o, ho, hf⟩ := ih ht
        exact ⟨o, List.mem_cons_of_mem _ ho, hf⟩
    | some p =>
      rcases p with ⟨c', f', v'⟩
      rw [hsp] at hd
      dsimp only at hd
      split at hd
      · obtain ⟨o, ho, hf⟩ := ih hd
        exact ⟨o, List.mem_cons_of_mem _ ho, hf⟩
      · rcases List.mem_cons.mp hd with rfl | ht
        · exact ⟨d, List.mem_cons_self, hn⟩
        · obtain ⟨o, ho, hf⟩ := ih ht
          exact ⟨o, List.mem_cons_of_mem _ ho, hf⟩

/-- Rebuild a grouped `(common, f, values)` disjunct into `normOneOf f values` or
`and (mkAnd common) (normOneOf f values)`. -/
def mkGroup (common : List Condition) (f : String) (values : List Value) : Condition :=
  match common with
  | [] => normOneOf f values
  | _ => and (mkAnd common) (normOneOf f values)

theorem holds_mkGroup_iff {common : List Condition} {f : String} {values : List Value} :
    (mkGroup common f values).Holds entity ↔
      (∀ c ∈ common, c.Holds entity) ∧ ∃ v ∈ values, (equals f v).Holds entity := by
  unfold mkGroup
  cases common with
  | nil => simp [holds_normOneOf_iff]
  | cons _ _ => simp [holds_mkAnd_iff, holds_normOneOf_iff]

/-- Group disjuncts that share a common prefix and differ only in `equals f v` into `oneOf`. -/
def groupOneOf : List Condition → List Condition
  | [] => []
  | head :: tail =>
    match splitEquals head with
    | none => head :: groupOneOf tail
    | some (common, f, v) =>
      let res := collectGroup common f tail
      have _ : res.2.length < (head :: tail).length :=
        Nat.lt_succ_of_le (collectGroup_length_le common f tail)
      match res.1 with
      | [] => head :: groupOneOf res.2
      | _ => mkGroup common f (v :: res.1) :: groupOneOf res.2
termination_by ds => ds.length

theorem holds_any_groupOneOf_iff (ds : List Condition) :
    (∃ d ∈ groupOneOf ds, d.Holds entity) ↔ ∃ d ∈ ds, d.Holds entity := by
  match ds with
  | [] => simp [groupOneOf]
  | head :: tail =>
    unfold groupOneOf
    cases hsplit : splitEquals head with
    | none =>
      have ih := holds_any_groupOneOf_iff tail
      simp only [List.mem_cons, exists_eq_or_imp, ih]
    | some p =>
      rcases p with ⟨common, f, v⟩
      dsimp only
      have _ : (collectGroup common f tail).2.length < (head :: tail).length :=
        Nat.lt_succ_of_le (collectGroup_length_le common f tail)
      have ih := holds_any_groupOneOf_iff (collectGroup common f tail).2
      have hcoll := holds_collectGroup_iff (entity := entity) common f tail
      have hhead := holds_of_splitEquals (entity := entity) hsplit
      cases hvs : (collectGroup common f tail).1 with
      | nil =>
        simp only [hvs, List.not_mem_nil, false_and, exists_false, and_false, false_or] at hcoll
        simp only [List.mem_cons, exists_eq_or_imp, ih, hcoll]
      | cons v₂ vs₂ =>
        have hrhs : (∃ d ∈ head :: tail, d.Holds entity) ↔
            ((∀ c ∈ common, c.Holds entity) ∧ (equals f v).Holds entity) ∨
            ((∀ c ∈ common, c.Holds entity) ∧ ∃ w ∈ v₂ :: vs₂, (equals f w).Holds entity) ∨
            ∃ d ∈ (collectGroup common f tail).2, d.Holds entity := by
          rw [exists_mem_cons_iff, hhead, hcoll, hvs]
        rw [exists_mem_cons_iff, hrhs]
        constructor
        · rintro (hmg | hrest)
          · obtain ⟨hc, w, hw, hew⟩ := holds_mkGroup_iff.mp hmg
            rcases List.mem_cons.mp hw with rfl | hw
            · exact .inl ⟨hc, hew⟩
            · exact .inr (.inl ⟨hc, w, hw, hew⟩)
          · exact .inr (.inr (ih.mp hrest))
        · rintro (⟨hc, hev⟩ | ⟨hc, w, hw, hew⟩ | hrest)
          · exact .inl (holds_mkGroup_iff.mpr ⟨hc, v, List.mem_cons_self, hev⟩)
          · exact .inl (holds_mkGroup_iff.mpr ⟨hc, w, List.mem_cons_of_mem _ hw, hew⟩)
          · exact .inr (ih.mpr hrest)
termination_by ds.length
where
  exists_mem_cons_iff {α : Type} {P : α → Prop} {a : α} {as : List α} :
      (∃ x ∈ a :: as, P x) ↔ P a ∨ ∃ x ∈ as, P x := by
    simp

theorem fields_groupOneOf_subset {ds : List Condition} {d : Condition} {name : String}
    (hd : d ∈ groupOneOf ds) (hn : name ∈ d.fields) :
    ∃ orig ∈ ds, name ∈ orig.fields := by
  match ds with
  | [] => simp [groupOneOf] at hd
  | head :: tail =>
    unfold groupOneOf at hd
    cases hsplit : splitEquals head with
    | none =>
      rw [hsplit] at hd
      rcases List.mem_cons.mp hd with rfl | ht
      · exact ⟨d, List.mem_cons_self, hn⟩
      · obtain ⟨o, ho, hf⟩ := fields_groupOneOf_subset ht hn
        exact ⟨o, List.mem_cons_of_mem _ ho, hf⟩
    | some p =>
      rcases p with ⟨common, f, v⟩
      rw [hsplit] at hd
      dsimp only at hd
      have _ : (collectGroup common f tail).2.length < (head :: tail).length :=
        Nat.lt_succ_of_le (collectGroup_length_le common f tail)
      have ⟨hcomm, hfhead⟩ := fields_of_splitEquals hsplit
      cases hvs : (collectGroup common f tail).1 with
      | nil =>
        rw [hvs] at hd
        rcases List.mem_cons.mp hd with rfl | ht
        · exact ⟨d, List.mem_cons_self, hn⟩
        · obtain ⟨o, ho, hf⟩ := fields_groupOneOf_subset ht hn
          obtain ⟨o', ho', hf'⟩ := fields_collectGroup_subset ho hf
          exact ⟨o', List.mem_cons_of_mem _ ho', hf'⟩
      | cons v₂ vs₂ =>
        rw [hvs] at hd
        rcases List.mem_cons.mp hd with rfl | ht
        · unfold mkGroup at hn
          cases common with
          | nil =>
            have hfn := fields_normOneOf_subset hn
            simp only [fields, List.mem_singleton] at hfn
            exact ⟨head, List.mem_cons_self, hfn ▸ hfhead⟩
          | cons c cs =>
            rcases List.mem_append.mp hn with h1 | h2
            · obtain ⟨c', hc', hfc'⟩ := fields_mkAnd_subset h1
              exact ⟨head, List.mem_cons_self, hcomm c' hc' name hfc'⟩
            · have hfn := fields_normOneOf_subset h2
              simp only [fields, List.mem_singleton] at hfn
              exact ⟨head, List.mem_cons_self, hfn ▸ hfhead⟩
        · obtain ⟨o, ho, hf⟩ := fields_groupOneOf_subset ht hn
          obtain ⟨o', ho', hf'⟩ := fields_collectGroup_subset ho hf
          exact ⟨o', List.mem_cons_of_mem _ ho', hf'⟩
termination_by ds.length

/-- Build an `or` from a list of disjuncts without trailing `never`. -/
def mkOr : List Condition → Condition
  | [] => never
  | [c] => c
  | head :: tail => or head (mkOr tail)

theorem holds_mkOr_iff {ds : List Condition} :
    (mkOr ds).Holds entity ↔ ∃ d ∈ ds, d.Holds entity := by
  induction ds with
  | nil => simp [mkOr]
  | cons head tail ih =>
    cases tail with
    | nil => simp [mkOr]
    | cons next rest => simp [mkOr, ih]

theorem fields_mkOr_subset {ds : List Condition} {name : String}
    (hmem : name ∈ (mkOr ds).fields) : ∃ d ∈ ds, name ∈ d.fields := by
  induction ds with
  | nil => cases hmem
  | cons head tail ih =>
    cases tail with
    | nil => exact ⟨head, List.mem_cons_self, hmem⟩
    | cons next rest =>
      rcases List.mem_append.mp hmem with h | h
      · exact ⟨head, List.mem_cons_self, h⟩
      · obtain ⟨d, hd, hf⟩ := ih h
        exact ⟨d, List.mem_cons_of_mem _ hd, hf⟩

/-- Normalize a disjunction: flatten, deduplicate, short-circuit `always`, drop strictly
subsumed disjuncts, and group equalities on a shared prefix into `oneOf`. -/
def normOr (first second : Condition) : Condition :=
  let flat := dedup (first.disjuncts ++ second.disjuncts)
  if flat.any (· == always) then always
  else mkOr (groupOneOf (dropStrictlySubsumed flat))

theorem holds_normOr_iff :
    (normOr first second).Holds entity ↔ (first.or second).Holds entity := by
  unfold normOr
  dsimp only
  have hflat : (∃ d ∈ dedup (first.disjuncts ++ second.disjuncts), d.Holds entity) ↔
      (first.or second).Holds entity := by
    simp only [mem_dedup_iff, List.mem_append, or_and_right, exists_or, holds_or_iff,
      ← holds_iff_disjuncts]
  split
  · rename_i halways
    simp only [holds_always, true_iff]
    obtain ⟨d, hd, hdeq⟩ := List.any_eq_true.mp halways
    have hda : d = always := by simpa using hdeq
    exact hflat.mp ⟨d, hd, hda ▸ holds_always⟩
  · rw [holds_mkOr_iff, holds_any_groupOneOf_iff, holds_any_dropStrictlySubsumed_iff, hflat]

theorem fields_normOr_subset {name : String}
    (hmem : name ∈ (normOr first second).fields) : name ∈ (first.or second).fields := by
  unfold normOr at hmem
  dsimp only at hmem
  split at hmem
  · cases hmem
  · obtain ⟨d, hd, hf⟩ := fields_mkOr_subset hmem
    obtain ⟨o, ho, hfo⟩ := fields_groupOneOf_subset hd hf
    have ho' := mem_dedup_iff.mp (List.mem_filter.mp ho).1
    rcases List.mem_append.mp ho' with h | h
    · exact List.mem_append_left _ (fields_of_mem_disjuncts h hfo)
    · exact List.mem_append_right _ (fields_of_mem_disjuncts h hfo)

/-- Normalize a negation: fold `always`, `never`, and double negation `¬¬c`. -/
def normNot : Condition → Condition
  | always => never
  | never => always
  | not inner => inner
  | inner => not inner

theorem holds_normNot_iff : (normNot condition).Holds entity ↔ (not condition).Holds entity := by
  cases condition <;> simp [normNot]

theorem fields_normNot_subset {name : String}
    (hmem : name ∈ (normNot condition).fields) : name ∈ (not condition).fields := by
  cases condition <;> simp [normNot, fields] at hmem ⊢ <;> exact hmem

/--
**Condition normalisation.** Bottom-up simplification that collapses empty and
singleton `oneOf`, eliminates contradictions and redundant `present` tests,
removes strictly subsumed disjuncts, and groups `OR`s of equalities on one
field into `oneOf` (`IN`).
-/
def normalize : Condition → Condition
  | always => always
  | never => never
  | equals field value => equals field value
  | oneOf field values => normOneOf field values
  | present field => present field
  | and first second => normAnd (normalize first) (normalize second)
  | or first second => normOr (normalize first) (normalize second)
  | not inner => normNot (normalize inner)

/-- **Normalising a condition changes no answer.** Every entity satisfies the
normalised condition exactly when it satisfies the original. -/
@[simp] theorem holds_normalize_iff :
    condition.normalize.Holds entity ↔ condition.Holds entity := by
  induction condition with
  | always | never | equals _ _ | present _ => rfl
  | oneOf _ _ => exact holds_normOneOf_iff
  | and _ _ ih₁ ih₂ => simp [normalize, holds_normAnd_iff, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [normalize, holds_normOr_iff, ih₁, ih₂]
  | not _ ih => simp [normalize, holds_normNot_iff, ih]

/-- A normalised condition names no field that the original did not. -/
theorem fields_normalize_subset {name : String}
    (hmem : name ∈ condition.normalize.fields) : name ∈ condition.fields := by
  induction condition with
  | always | never | equals _ _ | present _ => exact hmem
  | oneOf _ _ => exact fields_normOneOf_subset hmem
  | and _ _ ih₁ ih₂ =>
    rcases List.mem_append.mp (fields_normAnd_subset hmem) with h | h
    · exact List.mem_append_left _ (ih₁ h)
    · exact List.mem_append_right _ (ih₂ h)
  | or _ _ ih₁ ih₂ =>
    rcases List.mem_append.mp (fields_normOr_subset hmem) with h | h
    · exact List.mem_append_left _ (ih₁ h)
    · exact List.mem_append_right _ (ih₂ h)
  | not _ ih => exact ih (fields_normNot_subset hmem)

/-- **Normalising preserves stored-field naming.** -/
theorem WellNamed.normalize (hnamed : condition.WellNamed) : condition.normalize.WellNamed :=
  fun field hmem => hnamed field (fields_normalize_subset hmem)

/-- Normalising preserves soundness. -/
theorem Sound.normalize {allowed : Query → Prop} (hsound : condition.Sound allowed) :
    condition.normalize.Sound allowed :=
  fun entity hallowed => holds_normalize_iff.mpr (hsound entity hallowed)

/-- Normalising preserves soundness on a list of entities. -/
theorem SoundOn.normalize {allowed : Query → Prop} {entities : List Query}
    (hsound : condition.SoundOn allowed entities) :
    condition.normalize.SoundOn allowed entities :=
  fun entity hmem hallowed => holds_normalize_iff.mpr (hsound entity hmem hallowed)

/-- Normalising preserves exactness. -/
theorem Exact.normalize {allowed : Query → Prop} (hexact : condition.Exact allowed) :
    condition.normalize.Exact allowed :=
  fun entity => (hexact entity).trans holds_normalize_iff.symm

/-- Normalising preserves exactness on a list of entities. -/
theorem ExactOn.normalize {allowed : Query → Prop} {entities : List Query}
    (hexact : condition.ExactOn allowed entities) :
    condition.normalize.ExactOn allowed entities :=
  fun entity hmem => (hexact entity hmem).trans holds_normalize_iff.symm

end Condition

namespace Store

/-- **Reading with a normalised sound condition changes no list.** -/
theorem filter_read_normalize {store : Store} {entities : List Query} {condition : Condition}
    {check : Query → Bool} (hkeeps : store.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    (store.read entities condition.normalize).filter check = entities.filter check :=
  filter_read hkeeps hnamed.normalize hsound.normalize

end Store

/-! ## Part 2: SQL three-valued `NULL` semantics and compiler pass -/

/--
**SQL three-valued logic** (`Option Bool`):
- `some true` is SQL `TRUE`
- `some false` is SQL `FALSE`
- `none` is SQL `UNKNOWN` (produced by comparisons against `NULL` / absent fields).
-/
abbrev SqlVal := Option Bool

namespace SqlVal

/-- Three-valued Kleene `AND`. -/
def and3 : SqlVal → SqlVal → SqlVal
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Three-valued Kleene `OR`. -/
def or3 : SqlVal → SqlVal → SqlVal
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Three-valued Kleene `NOT`: `NOT UNKNOWN = UNKNOWN`. -/
def not3 : SqlVal → SqlVal
  | some b => some (!b)
  | none => none

@[simp] theorem and3_some (a b : Bool) : and3 (some a) (some b) = some (a && b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem and3_false_left (x : SqlVal) : and3 (some false) x = some false := rfl

@[simp] theorem or3_some (a b : Bool) : or3 (some a) (some b) = some (a || b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem or3_true_left (x : SqlVal) : or3 (some true) x = some true := rfl

@[simp] theorem not3_some (a : Bool) : not3 (some a) = some (!a) := rfl

end SqlVal

/--
**A SQL `WHERE` predicate** evaluated under SQL three-valued `NULL` semantics.
Comparisons (`eq`, `neq`, `inList`, `notInList`) return `UNKNOWN` (`none`) when
the field is absent (`NULL`), whereas `isNull` and `isNotNull` are always
two-valued.
-/
inductive SqlCondition where
  | true_
  | false_
  | eq (field : String) (value : Value)
  | neq (field : String) (value : Value)
  | inList (field : String) (values : List Value)
  | notInList (field : String) (values : List Value)
  | isNull (field : String)
  | isNotNull (field : String)
  | and (first second : SqlCondition)
  | or (first second : SqlCondition)
  | not (inner : SqlCondition)
deriving DecidableEq, Repr

namespace SqlCondition

variable {entity : Query} {field : String} {value : Value} {values : List Value}

/-- Three-valued SQL evaluation of a `SqlCondition` on an entity. -/
def eval3 (entity : Query) : SqlCondition → SqlVal
  | true_ => some true
  | false_ => some false
  | eq field value => (entity (markField field)).map (fun v => decide (v = value))
  | neq field value => (entity (markField field)).map (fun v => decide (v ≠ value))
  | inList field values => (entity (markField field)).map (fun v => decide (v ∈ values))
  | notInList field values => (entity (markField field)).map (fun v => decide (v ∉ values))
  | isNull field => some (entity (markField field)).isNone
  | isNotNull field => some (entity (markField field)).isSome
  | and first second => SqlVal.and3 (eval3 entity first) (eval3 entity second)
  | or first second => SqlVal.or3 (eval3 entity first) (eval3 entity second)
  | not inner => SqlVal.not3 (eval3 entity inner)

/-- A SQL `WHERE` clause keeps a row iff its three-valued result is `TRUE` (`some true`). -/
def holds (entity : Query) (sql : SqlCondition) : Bool :=
  sql.eval3 entity == some true

/-- Whether a SQL `WHERE` clause keeps an entity. -/
def Holds (sql : SqlCondition) (entity : Query) : Prop :=
  sql.holds entity = true

/-- The stored fields named by a `SqlCondition`. -/
def fields : SqlCondition → List String
  | true_ | false_ => []
  | eq f _ | neq f _ | inList f _ | notInList f _ | isNull f | isNotNull f => [f]
  | and a b | or a b => a.fields ++ b.fields
  | not inner => inner.fields

/-- Every field tested by the SQL predicate is a valid stored field name. -/
def WellNamed (sql : SqlCondition) : Prop :=
  ∀ f ∈ sql.fields, isFieldName f = true

/--
**Why naive SQL negation is unsound for exclusions.** When `field` is absent
(`NULL`), SQL `NOT (field = value)` evaluates to `UNKNOWN` (`none`), so `WHERE`
drops the entity even though `Condition.not (Condition.equals field value)`
holds.
-/
theorem not_holds_naive_not_of_none (hnone : entity (markField field) = none) :
    ¬ (SqlCondition.not (SqlCondition.eq field value)).Holds entity ∧
      (Condition.not (Condition.equals field value)).Holds entity := by
  simp [Holds, holds, eval3, SqlVal.not3, hnone]

/--
**Compiler pass from `Condition` to `SqlCondition`**, parameterized by polarity
(`pos = true` for positive, `pos = false` for negated). Pushing negation to the
leaves with explicit `IS NULL` guards ensures that missing fields never turn an
exclusion into `UNKNOWN`.
-/
def compile : Bool → Condition → SqlCondition
  | true, .always => .true_
  | false, .always => .false_
  | true, .never => .false_
  | false, .never => .true_
  | true, .equals f v => .and (.isNotNull f) (.eq f v)
  | false, .equals f v => .or (.isNull f) (.neq f v)
  | true, .oneOf f vs => .and (.isNotNull f) (.inList f vs)
  | false, .oneOf f vs => .or (.isNull f) (.notInList f vs)
  | true, .present f => .isNotNull f
  | false, .present f => .isNull f
  | true, .and a b => .and (compile true a) (compile true b)
  | false, .and a b => .or (compile false a) (compile false b)
  | true, .or a b => .or (compile true a) (compile true b)
  | false, .or a b => .and (compile false a) (compile false b)
  | pos, .not inner => compile (!pos) inner

/-- **Compile a `Condition` into a `NULL`-safe SQL `WHERE` predicate.** -/
def ofCondition (condition : Condition) : SqlCondition :=
  compile true condition

/-- **A compiled SQL predicate is always two-valued (`some`), never `UNKNOWN`.** -/
theorem eval3_compile (pos : Bool) (condition : Condition) (entity : Query) :
    (compile pos condition).eval3 entity =
      some (if pos then condition.holds entity else !condition.holds entity) := by
  induction condition generalizing pos with
  | always => cases pos <;> rfl
  | never => cases pos <;> rfl
  | equals f v =>
    cases pos <;> cases h : entity (markField f) <;>
      simp [compile, eval3, Condition.holds, h]
  | oneOf f vs =>
    cases pos <;> cases h : entity (markField f) <;>
      simp [compile, eval3, Condition.holds, h]
  | present f =>
    cases pos <;> cases h : entity (markField f) <;>
      simp [compile, eval3, Condition.holds, h]
  | and a b ih₁ ih₂ =>
    cases pos
    · simp [compile, eval3, Condition.holds, ih₁ false, ih₂ false, Bool.not_and]
    · simp [compile, eval3, Condition.holds, ih₁ true, ih₂ true]
  | or a b ih₁ ih₂ =>
    cases pos
    · simp [compile, eval3, Condition.holds, ih₁ false, ih₂ false, Bool.not_or]
    · simp [compile, eval3, Condition.holds, ih₁ true, ih₂ true]
  | not inner ih =>
    cases pos <;> simp [compile, Condition.holds, ih]

/-- **`SqlCondition.ofCondition` evaluates to `some (condition.holds entity)`.** -/
theorem eval3_ofCondition (condition : Condition) (entity : Query) :
    (ofCondition condition).eval3 entity = some (condition.holds entity) :=
  eval3_compile true condition entity

/-- **Exact equivalence under SQL three-valued `NULL` semantics.** A row passes
the compiled SQL `WHERE` predicate iff the entity satisfies the `Condition`. -/
@[simp] theorem holds_ofCondition_iff (condition : Condition) (entity : Query) :
    (ofCondition condition).Holds entity ↔ condition.Holds entity := by
  unfold Holds holds Condition.Holds
  rw [eval3_ofCondition]
  cases condition.holds entity <;> simp

theorem fields_compile_subset (pos : Bool) (condition : Condition) {name : String}
    (hmem : name ∈ (compile pos condition).fields) : name ∈ condition.fields := by
  induction condition generalizing pos with
  | always | never => cases pos <;> cases hmem
  | equals _ _ | oneOf _ _ | present _ =>
    cases pos <;> simp [compile, fields, Condition.fields] at hmem ⊢ <;> exact hmem
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    cases pos <;> (
      rcases List.mem_append.mp hmem with h | h
      · exact List.mem_append_left _ (ih₁ _ h)
      · exact List.mem_append_right _ (ih₂ _ h))
  | not _ ih =>
    exact ih (!pos) (by simpa [compile] using hmem)

/-- Compiling a condition of stored fields gives a SQL predicate of stored fields. -/
theorem WellNamed.ofCondition {condition : Condition} (hnamed : condition.WellNamed) :
    (ofCondition condition).WellNamed :=
  fun f hf => hnamed f (fields_compile_subset true condition hf)

end SqlCondition

/--
**A SQL store** that executes `SqlCondition` predicates under SQL three-valued
`NULL` semantics. It keeps the SQL contract when, for every well-named
`SqlCondition`, it returns every entity for which `eval3 = some true`.
-/
structure SqlStore where
  /-- Whether the SQL database returns an entity for a `WHERE` predicate. -/
  testSql : SqlCondition → Query → Bool

namespace SqlStore

/-- **The contract of a SQL store**: for every well-named `SqlCondition`, it
returns every entity that passes under three-valued `NULL` semantics. -/
def Keeps (sqlStore : SqlStore) : Prop :=
  ∀ sql : SqlCondition, sql.WellNamed → ∀ entity, sql.Holds entity →
    sqlStore.testSql sql entity = true

/-- **An exact SQL store** evaluates every well-named `SqlCondition` exactly
according to three-valued `NULL` semantics. -/
def Exact (sqlStore : SqlStore) : Prop :=
  ∀ sql : SqlCondition, sql.WellNamed → ∀ entity,
    sqlStore.testSql sql entity = sql.holds entity

/-- The reference SQL store executing exact three-valued `NULL` semantics. -/
def exact : SqlStore where
  testSql sql entity := sql.holds entity

theorem exact_exact : exact.Exact := fun _ _ _ => rfl

theorem Exact.keeps {sqlStore : SqlStore} (hexact : sqlStore.Exact) : sqlStore.Keeps := by
  intro sql hnamed entity hholds
  rw [hexact sql hnamed entity]
  exact hholds

/--
**Bridge a SQL store into `Store` via `SqlCondition.ofCondition`**, declaring
full abilities (`oneOf := true, or := true, not := true`) so exclusions are
pushed down into SQL `WHERE` rather than weakened away!
-/
def toStore (sqlStore : SqlStore) : Store where
  abilities := { oneOf := true, or := true, not := true }
  test condition entity := sqlStore.testSql (SqlCondition.ofCondition condition) entity

/-- **A SQL store that keeps the SQL contract keeps `Store.Keeps` with full
abilities (including `not`)** via `SqlCondition.ofCondition`. -/
theorem keeps_toStore {sqlStore : SqlStore} (hkeeps : sqlStore.Keeps) :
    sqlStore.toStore.Keeps := by
  intro condition hnamed _ entity hholds
  exact hkeeps (SqlCondition.ofCondition condition) (SqlCondition.WellNamed.ofCondition hnamed)
    entity ((SqlCondition.holds_ofCondition_iff condition entity).mpr hholds)

/-- **An exact SQL store evaluates every well-named `Condition` (including
exclusions) exactly as the specification does**, enabling exact SQL `COUNT`
and `LIMIT` pushdown! -/
theorem test_toStore_eq_holds {sqlStore : SqlStore} (hexact : sqlStore.Exact)
    {condition : Condition} (hnamed : condition.WellNamed) (entity : Query) :
    sqlStore.toStore.test condition entity = condition.holds entity := by
  show sqlStore.testSql (SqlCondition.ofCondition condition) entity = condition.holds entity
  rw [hexact _ (SqlCondition.WellNamed.ofCondition hnamed) entity]
  unfold SqlCondition.holds
  rw [SqlCondition.eval3_ofCondition]
  cases condition.holds entity <;> rfl

/-- **Reading from a SQL store with a normalised sound condition (including
exclusions) changes no list.** -/
theorem filter_read_toStore {sqlStore : SqlStore} {entities : List Query}
    {condition : Condition} {check : Query → Bool}
    (hkeeps : sqlStore.Keeps) (hnamed : condition.WellNamed)
    (hsound : condition.SoundOn (fun entity => check entity = true) entities) :
    (sqlStore.toStore.read entities condition.normalize).filter check = entities.filter check :=
  Store.filter_read_normalize (keeps_toStore hkeeps) hnamed hsound

end SqlStore

end SenecaAccess
