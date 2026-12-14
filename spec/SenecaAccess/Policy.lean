import SenecaAccess.Permission

/-!
# Policies

A permission only grants. A policy is what answers a call: it puts
permissions together, and it is where anything beyond granting lives.

* `grant permission` allows what the permission permits. A policy that is a
  single grant is a permission and nothing more.
* `union first second` allows what either one allows. This is how
  permissions from several sources are merged.
* `excluding base excluded` allows what `base` allows, apart from whatever
  the permission `excluded` permits.

A policy has no actor in it and looks nothing up. What a user holds is
worked out before the policy is asked. `SenecaAccess/Reach.lean` says
whose policies a user holds, and `SenecaAccess/Applies.lean` merges them.

Exclusions are the first thing a permission cannot do, and they change what
holds. A policy without exclusions is one permission
(`Policy.allows_iff_permits_grants`). With them, a value given to one more
key can turn an allowed call into a refused one, so a property left out of
a message, and so missing from its query, can escape an exclusion
(`Policy.exception_exists`).
-/

namespace SenecaAccess

open Patrun

/--
A policy: permissions put together to answer a call.

An exclusion is a permission, not a policy, so no exclusion is ever itself
excluded from.
-/
inductive Policy where
  /-- Allow what the permission permits. -/
  | grant (permission : Permission)
  /-- Allow what either policy allows. -/
  | union (first second : Policy)
  /-- Allow what `base` allows, apart from what the permission `excluded` permits. -/
  | excluding (base : Policy) (excluded : Permission)

namespace Policy

/--
**The access rule.** A call is allowed when the policy allows the query
its message is put as (see the module `SenecaAccess.Query`).

* A grant allows the queries its permission permits.
* A union allows the queries either part allows.
* An exclusion allows the queries its base allows that the excluded
  permission does not permit.
-/
def Allows : Policy → Query → Prop
  | .grant permission, query => permission.Permits query
  | .union first second, query => first.Allows query ∨ second.Allows query
  | .excluding base excluded, query => base.Allows query ∧ ¬ excluded.Permits query

/--
**Binary.** For every policy and query, whether the call is allowed can
be computed. The answer is yes or no, and there is no third outcome.
-/
instance decidableAllows :
    (policy : Policy) → (query : Query) → Decidable (policy.Allows query)
  | .grant permission, query => inferInstanceAs (Decidable (permission.Permits query))
  | .union first second, query =>
    have := decidableAllows first query
    have := decidableAllows second query
    inferInstanceAs (Decidable (first.Allows query ∨ second.Allows query))
  | .excluding base excluded, query =>
    have := decidableAllows base query
    inferInstanceAs (Decidable (base.Allows query ∧ ¬ excluded.Permits query))

/-- The patterns a policy grants: those of every grant in it. -/
def grants : Policy → Permission
  | .grant permission => permission
  | .union first second => first.grants ++ second.grants
  | .excluding base _ => base.grants

/-- The patterns a policy excludes: those of every exclusion in it. -/
def exclusions : Policy → Permission
  | .grant _ => []
  | .union first second => first.exclusions ++ second.exclusions
  | .excluding base excluded => base.exclusions ++ excluded

/-- Every pattern written in a policy, granted or excluded. -/
def patterns : Policy → List Pattern
  | .grant permission => permission
  | .union first second => first.patterns ++ second.patterns
  | .excluding base excluded => base.patterns ++ excluded

/--
The merge of a list of policies. It allows what any one of them allows, and
the merge of none allows nothing.
-/
def merge (policies : List Policy) : Policy :=
  policies.foldr union (grant [])

variable {policy first second third base : Policy}
variable {permission larger excluded again : Permission}
variable {query wider other : Query}

/-! ## The three ways to build a policy -/

/--
**A grant is the core rule.** A policy that is a single grant allows
exactly what its permission permits.
-/
theorem allows_grant : (grant permission).Allows query ↔ permission.Permits query :=
  Iff.rfl

/-- A union allows exactly what either part allows. -/
theorem allows_union :
    (first.union second).Allows query ↔ first.Allows query ∨ second.Allows query :=
  Iff.rfl

/--
An exclusion allows exactly what its base allows and the excluded
permission does not permit.
-/
theorem allows_excluding :
    (base.excluding excluded).Allows query ↔
      base.Allows query ∧ ¬ excluded.Permits query :=
  Iff.rfl

/-! ## Merging -/

/--
**Merging permissions is a union of grants.** Granting two permissions put
together is the same as merging a grant of each.
-/
theorem allows_grant_append :
    (grant (permission ++ larger)).Allows query ↔
      ((grant permission).union (grant larger)).Allows query :=
  Permission.permits_append

/-- A union does not depend on the order of its parts. -/
theorem allows_union_comm :
    (first.union second).Allows query ↔ (second.union first).Allows query :=
  Or.comm

/-- A union does not depend on how its parts are grouped. -/
theorem allows_union_assoc :
    ((first.union second).union third).Allows query ↔
      (first.union (second.union third)).Allows query :=
  or_assoc

/-- Merging a policy with itself changes nothing. -/
theorem allows_union_self : (policy.union policy).Allows query ↔ policy.Allows query :=
  or_self_iff

/--
**A merge allows what any one part allows.** This is the merge of the
permissions an actor holds, whatever number of sources they come from.
-/
theorem allows_merge {policies : List Policy} :
    (merge policies).Allows query ↔ ∃ policy ∈ policies, policy.Allows query := by
  induction policies with
  | nil =>
    exact ⟨fun h => absurd h Permission.not_permits_nil, fun ⟨_, hmem, _⟩ => nomatch hmem⟩
  | cons head tail ih =>
    show head.Allows query ∨ (merge tail).Allows query ↔ _
    rw [ih]
    constructor
    · intro h
      cases h with
      | inl h => exact ⟨head, List.mem_cons_self .., h⟩
      | inr h =>
        let ⟨policy, hmem, hallows⟩ := h
        exact ⟨policy, List.mem_cons_of_mem _ hmem, hallows⟩
    · intro ⟨policy, hmem, hallows⟩
      cases hmem with
      | head => exact .inl hallows
      | tail _ hmem => exact .inr ⟨policy, hmem, hallows⟩

/-- A union allows what its first part allows. -/
theorem Allows.union_left (h : first.Allows query) : (first.union second).Allows query :=
  .inl h

/-- A union allows what its second part allows. -/
theorem Allows.union_right (h : second.Allows query) : (first.union second).Allows query :=
  .inr h

/-- **Grants only add.** A grant of more patterns allows at least as much. -/
theorem Allows.grant_mono (h : (grant permission).Allows query) (hsub : permission ⊆ larger) :
    (grant larger).Allows query :=
  Permission.Permits.mono h hsub

/-! ## Exclusions -/

/-- **An exclusion only takes away.** What it allows, its base allowed already. -/
theorem Allows.of_excluding (h : (base.excluding excluded).Allows query) :
    base.Allows query :=
  h.1

/--
**An exclusion wins.** Whatever the excluded permission permits is refused,
and nothing granted in the base can override that.
-/
theorem not_allows_excluding_of_permits (hexcluded : excluded.Permits query) :
    ¬ (base.excluding excluded).Allows query :=
  fun h => h.2 hexcluded

/-- Excluding less allows at least as much. -/
theorem Allows.excluding_mono (h : (base.excluding larger).Allows query)
    (hsub : excluded ⊆ larger) : (base.excluding excluded).Allows query :=
  ⟨h.1, fun hexcluded => h.2 (hexcluded.mono hsub)⟩

/-- Excluding twice is excluding both at once, in either order. -/
theorem allows_excluding_excluding :
    ((base.excluding excluded).excluding again).Allows query ↔
      (base.excluding (excluded ++ again)).Allows query := by
  show (base.Allows query ∧ ¬ excluded.Permits query) ∧ ¬ again.Permits query ↔
    base.Allows query ∧ ¬ (excluded ++ again).Permits query
  rw [Permission.permits_append]
  constructor
  · intro ⟨⟨hbase, hfirst⟩, hsecond⟩
    exact ⟨hbase, fun h => h.elim hfirst hsecond⟩
  · intro ⟨hbase, hneither⟩
    exact ⟨⟨hbase, fun h => hneither (.inl h)⟩, fun h => hneither (.inr h)⟩

/--
**An exclusion around a merge applies to every part.** Excluding from the
whole is the same as excluding from each part and then merging.
-/
theorem allows_excluding_union :
    ((first.union second).excluding excluded).Allows query ↔
      ((first.excluding excluded).union (second.excluding excluded)).Allows query :=
  or_and_right

/--
**An exclusion on one part spares the others.** A call that passes an
exclusion around the whole also passes when the exclusion is on one part
only. The converse fails: the other part may allow what was excluded.
-/
theorem Allows.excluding_one (h : ((first.union second).excluding excluded).Allows query) :
    ((first.excluding excluded).union second).Allows query :=
  h.1.elim (fun hfirst => .inl ⟨hfirst, h.2⟩) .inr

/-! ## What a policy allows lies between two permissions -/

/--
**A policy allows nothing its grants do not permit.** No exclusion, and no
way of putting a policy together, adds to what was granted.
-/
theorem Allows.permits_grants (h : policy.Allows query) : policy.grants.Permits query := by
  induction policy with
  | grant permission => exact h
  | union first second ihFirst ihSecond =>
    exact Permission.permits_append.mpr
      ((allows_union.mp h).elim (fun h => .inl (ihFirst h)) (fun h => .inr (ihSecond h)))
  | excluding base excluded ih => exact ih h.1

/-- **Default deny.** A policy that grants no pattern allows nothing. -/
theorem not_allows_of_grants_eq_nil (hnone : policy.grants = []) : ¬ policy.Allows query :=
  fun h => Permission.not_permits_nil (hnone ▸ h.permits_grants)

/--
A query that the grants permit, and that no exclusion anywhere in the
policy touches, is allowed.
-/
theorem allows_of_permits_grants (hgrants : policy.grants.Permits query)
    (hclear : ¬ policy.exclusions.Permits query) : policy.Allows query := by
  induction policy with
  | grant permission => exact hgrants
  | union first second ihFirst ihSecond =>
    have hneither : ¬ (first.exclusions.Permits query ∨ second.exclusions.Permits query) :=
      fun h => hclear (Permission.permits_append.mpr h)
    exact (Permission.permits_append.mp hgrants).elim
      (fun h => .inl (ihFirst h fun hexcluded => hneither (.inl hexcluded)))
      (fun h => .inr (ihSecond h fun hexcluded => hneither (.inr hexcluded)))
  | excluding base excluded ih =>
    have hneither : ¬ (base.exclusions.Permits query ∨ excluded.Permits query) :=
      fun h => hclear (Permission.permits_append.mpr h)
    exact ⟨ih hgrants fun hexcluded => hneither (.inl hexcluded),
      fun hexcluded => hneither (.inr hexcluded)⟩

/--
**A policy without exclusions is one permission.** It allows exactly what
its grants, put together, permit.
-/
theorem allows_iff_permits_grants (hnone : policy.exclusions = []) :
    policy.Allows query ↔ policy.grants.Permits query :=
  ⟨Allows.permits_grants,
   fun h => allows_of_permits_grants h (hnone ▸ Permission.not_permits_nil)⟩

/--
**Only an exclusion can turn a yes into a no.** An allowed query stays
allowed when values are given to more keys, unless an exclusion of the policy
permits the result.
-/
theorem Allows.extend_of_not_excluded (h : policy.Allows query)
    (hmore : Within query wider) (hclear : ¬ policy.exclusions.Permits wider) :
    policy.Allows wider :=
  allows_of_permits_grants (h.permits_grants.extend hmore) hclear

/--
Extra values are ignored, while there are no exclusions. An allowed query
stays allowed when values are given to more keys.

With an exclusion this fails: see `Policy.exception_exists`.
-/
theorem Allows.extend (h : policy.Allows query) (hnone : policy.exclusions = [])
    (hmore : Within query wider) : policy.Allows wider :=
  h.extend_of_not_excluded hmore (hnone ▸ Permission.not_permits_nil)

/-! ## Every policy is a flat list -/

/--
The clauses of a policy. A clause is a pair: a permission to grant, and a
permission to exclude from that grant.

An exclusion around a merge is copied into the clause of every part.
-/
def clauses : Policy → List (Permission × Permission)
  | .grant permission => [(permission, [])]
  | .union first second => first.clauses ++ second.clauses
  | .excluding base excluded =>
    base.clauses.map fun clause => (clause.1, clause.2 ++ excluded)

/--
**Every policy is a flat list of clauses.** However a policy was put
together, it allows a query exactly when some clause grants the query
and does not exclude it. So nesting adds nothing: a list of pairs is all an
implementation has to keep.
-/
theorem allows_iff_clauses :
    policy.Allows query ↔
      ∃ clause ∈ policy.clauses, clause.1.Permits query ∧ ¬ clause.2.Permits query := by
  induction policy with
  | grant permission =>
    constructor
    · intro h
      exact ⟨(permission, []), List.mem_singleton.mpr rfl, h, Permission.not_permits_nil⟩
    · intro ⟨clause, hmem, hgranted, _⟩
      rw [List.mem_singleton.mp hmem] at hgranted
      exact hgranted
  | union first second ihFirst ihSecond =>
    show first.Allows query ∨ second.Allows query ↔ _
    rw [ihFirst, ihSecond]
    constructor
    · intro h
      cases h with
      | inl h =>
        let ⟨clause, hmem, hclause⟩ := h
        exact ⟨clause, List.mem_append.mpr (.inl hmem), hclause⟩
      | inr h =>
        let ⟨clause, hmem, hclause⟩ := h
        exact ⟨clause, List.mem_append.mpr (.inr hmem), hclause⟩
    · intro ⟨clause, hmem, hclause⟩
      cases List.mem_append.mp hmem with
      | inl hmem => exact .inl ⟨clause, hmem, hclause⟩
      | inr hmem => exact .inr ⟨clause, hmem, hclause⟩
  | excluding base excluded ih =>
    show base.Allows query ∧ ¬ excluded.Permits query ↔ _
    rw [ih]
    constructor
    · intro ⟨⟨clause, hmem, hgranted, hclear⟩, hexcluded⟩
      exact ⟨(clause.1, clause.2 ++ excluded), List.mem_map.mpr ⟨clause, hmem, rfl⟩, hgranted,
        fun h => (Permission.permits_append.mp h).elim hclear hexcluded⟩
    · intro ⟨clause, hmem, hgranted, hclear⟩
      obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hmem
      exact ⟨⟨source, hsource, hgranted,
          fun h => hclear (Permission.permits_append.mpr (.inl h))⟩,
        fun h => hclear (Permission.permits_append.mpr (.inr h))⟩

/-! ## A policy sees a query only through its patterns -/

/--
**A policy sees a query only through its patterns.** Two queries that
every pattern of the policy matches alike get the same answer.
-/
theorem allows_congr
    (hsame : ∀ pattern ∈ policy.patterns, Matches pattern query ↔ Matches pattern other) :
    policy.Allows query ↔ policy.Allows other := by
  induction policy with
  | grant permission => exact Permission.permits_congr_matches hsame
  | union first second ihFirst ihSecond =>
    exact or_congr
      (ihFirst fun pattern hmem => hsame pattern (List.mem_append.mpr (.inl hmem)))
      (ihSecond fun pattern hmem => hsame pattern (List.mem_append.mpr (.inr hmem)))
  | excluding base excluded ih =>
    exact and_congr
      (ih fun pattern hmem => hsame pattern (List.mem_append.mpr (.inl hmem)))
      (not_congr (Permission.permits_congr_matches
        fun pattern hmem => hsame pattern (List.mem_append.mpr (.inr hmem))))

end Policy

end SenecaAccess
