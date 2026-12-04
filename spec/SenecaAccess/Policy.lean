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

A policy has no actor in it and looks nothing up. What an actor holds is
worked out before the policy is asked, and how that is done is outside
this spec.

Exclusions are the first thing a permission cannot do, and they change what
holds. A policy without exclusions is one permission
(`Policy.allows_iff_permits_grants`). With them, an added fact can turn an
allowed call into a refused one, so a property left out of a message can
escape an exclusion (`Policy.exception_exists`).
-/

namespace SenecaAccess

/--
A policy: permissions put together to answer a call.

An exclusion is a permission, not a policy, so no exclusion is ever itself
excluded from.
-/
inductive Policy (Value : Type) where
  /-- Allow what the permission permits. -/
  | grant (permission : Permission Value)
  /-- Allow what either policy allows. -/
  | union (first second : Policy Value)
  /-- Allow what `base` allows, apart from what the permission `excluded` permits. -/
  | excluding (base : Policy Value) (excluded : Permission Value)

namespace Policy

variable {Value : Type}

/--
**The access rule.** A call is allowed when the policy allows its message.

* A grant allows the messages its permission permits.
* A union allows the messages either part allows.
* An exclusion allows the messages its base allows that the excluded
  permission does not permit.
-/
def Allows : Policy Value → Message Value → Prop
  | .grant permission, message => permission.Permits message
  | .union first second, message => first.Allows message ∨ second.Allows message
  | .excluding base excluded, message => base.Allows message ∧ ¬ excluded.Permits message

/--
**Binary.** For every policy and message, whether the call is allowed can
be computed. The answer is yes or no, and there is no third outcome.
-/
instance decidableAllows [DecidableEq Value] :
    (policy : Policy Value) → (message : Message Value) → Decidable (policy.Allows message)
  | .grant permission, message => inferInstanceAs (Decidable (permission.Permits message))
  | .union first second, message =>
    have := decidableAllows first message
    have := decidableAllows second message
    inferInstanceAs (Decidable (first.Allows message ∨ second.Allows message))
  | .excluding base excluded, message =>
    have := decidableAllows base message
    inferInstanceAs (Decidable (base.Allows message ∧ ¬ excluded.Permits message))

/-- The patterns a policy grants: those of every grant in it. -/
def grants : Policy Value → Permission Value
  | .grant permission => permission
  | .union first second => first.grants ++ second.grants
  | .excluding base _ => base.grants

/-- The patterns a policy excludes: those of every exclusion in it. -/
def exclusions : Policy Value → Permission Value
  | .grant _ => []
  | .union first second => first.exclusions ++ second.exclusions
  | .excluding base excluded => base.exclusions ++ excluded

/-- Every pattern written in a policy, granted or excluded. -/
def patterns : Policy Value → List (Pattern Value)
  | .grant permission => permission
  | .union first second => first.patterns ++ second.patterns
  | .excluding base excluded => base.patterns ++ excluded

/--
The merge of a list of policies. It allows what any one of them allows, and
the merge of none allows nothing.
-/
def merge (policies : List (Policy Value)) : Policy Value :=
  policies.foldr union (grant [])

variable {policy first second third base : Policy Value}
variable {permission larger excluded again : Permission Value}
variable {message wider other : Message Value}

/-! ## The three ways to build a policy -/

/--
**A grant is the core rule.** A policy that is a single grant allows
exactly what its permission permits.
-/
theorem allows_grant : (grant permission).Allows message ↔ permission.Permits message :=
  Iff.rfl

/-- A union allows exactly what either part allows. -/
theorem allows_union :
    (first.union second).Allows message ↔ first.Allows message ∨ second.Allows message :=
  Iff.rfl

/--
An exclusion allows exactly what its base allows and the excluded
permission does not permit.
-/
theorem allows_excluding :
    (base.excluding excluded).Allows message ↔
      base.Allows message ∧ ¬ excluded.Permits message :=
  Iff.rfl

/-! ## Merging -/

/--
**Merging permissions is a union of grants.** Granting two permissions put
together is the same as merging a grant of each.
-/
theorem allows_grant_append :
    (grant (permission ++ larger)).Allows message ↔
      ((grant permission).union (grant larger)).Allows message :=
  Permission.permits_append

/-- A union does not depend on the order of its parts. -/
theorem allows_union_comm :
    (first.union second).Allows message ↔ (second.union first).Allows message :=
  Or.comm

/-- A union does not depend on how its parts are grouped. -/
theorem allows_union_assoc :
    ((first.union second).union third).Allows message ↔
      (first.union (second.union third)).Allows message :=
  or_assoc

/-- Merging a policy with itself changes nothing. -/
theorem allows_union_self : (policy.union policy).Allows message ↔ policy.Allows message :=
  or_self_iff

/--
**A merge allows what any one part allows.** This is the merge of the
permissions an actor holds, whatever number of sources they come from.
-/
theorem allows_merge {policies : List (Policy Value)} :
    (merge policies).Allows message ↔ ∃ policy ∈ policies, policy.Allows message := by
  induction policies with
  | nil =>
    exact ⟨fun h => absurd h Permission.not_permits_nil, fun ⟨_, hmem, _⟩ => nomatch hmem⟩
  | cons head tail ih =>
    show head.Allows message ∨ (merge tail).Allows message ↔ _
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
theorem Allows.union_left (h : first.Allows message) : (first.union second).Allows message :=
  .inl h

/-- A union allows what its second part allows. -/
theorem Allows.union_right (h : second.Allows message) : (first.union second).Allows message :=
  .inr h

/-- **Grants only add.** A grant of more patterns allows at least as much. -/
theorem Allows.grant_mono (h : (grant permission).Allows message) (hsub : permission ⊆ larger) :
    (grant larger).Allows message :=
  Permission.Permits.mono h hsub

/-! ## Exclusions -/

/-- **An exclusion only takes away.** What it allows, its base allowed already. -/
theorem Allows.of_excluding (h : (base.excluding excluded).Allows message) :
    base.Allows message :=
  h.1

/--
**An exclusion wins.** Whatever the excluded permission permits is refused,
and nothing granted in the base can override that.
-/
theorem not_allows_excluding_of_permits (hexcluded : excluded.Permits message) :
    ¬ (base.excluding excluded).Allows message :=
  fun h => h.2 hexcluded

/-- Excluding less allows at least as much. -/
theorem Allows.excluding_mono (h : (base.excluding larger).Allows message)
    (hsub : excluded ⊆ larger) : (base.excluding excluded).Allows message :=
  ⟨h.1, fun hexcluded => h.2 (hexcluded.mono hsub)⟩

/-- Excluding twice is excluding both at once, in either order. -/
theorem allows_excluding_excluding :
    ((base.excluding excluded).excluding again).Allows message ↔
      (base.excluding (excluded ++ again)).Allows message := by
  show (base.Allows message ∧ ¬ excluded.Permits message) ∧ ¬ again.Permits message ↔
    base.Allows message ∧ ¬ (excluded ++ again).Permits message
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
    ((first.union second).excluding excluded).Allows message ↔
      ((first.excluding excluded).union (second.excluding excluded)).Allows message :=
  or_and_right

/--
**An exclusion on one part spares the others.** A call that passes an
exclusion around the whole also passes when the exclusion is on one part
only. The converse fails: the other part may allow what was excluded.
-/
theorem Allows.excluding_one (h : ((first.union second).excluding excluded).Allows message) :
    ((first.excluding excluded).union second).Allows message :=
  h.1.elim (fun hfirst => .inl ⟨hfirst, h.2⟩) .inr

/-! ## What a policy allows lies between two permissions -/

/--
**A policy allows nothing its grants do not permit.** No exclusion, and no
way of putting a policy together, adds to what was granted.
-/
theorem Allows.permits_grants (h : policy.Allows message) : policy.grants.Permits message := by
  induction policy with
  | grant permission => exact h
  | union first second ihFirst ihSecond =>
    exact Permission.permits_append.mpr
      ((allows_union.mp h).elim (fun h => .inl (ihFirst h)) (fun h => .inr (ihSecond h)))
  | excluding base excluded ih => exact ih h.1

/-- **Default deny.** A policy that grants no pattern allows nothing. -/
theorem not_allows_of_grants_eq_nil (hnone : policy.grants = []) : ¬ policy.Allows message :=
  fun h => Permission.not_permits_nil (hnone ▸ h.permits_grants)

/--
A message that the grants permit, and that no exclusion anywhere in the
policy touches, is allowed.
-/
theorem allows_of_permits_grants (hgrants : policy.grants.Permits message)
    (hclear : ¬ policy.exclusions.Permits message) : policy.Allows message := by
  induction policy with
  | grant permission => exact hgrants
  | union first second ihFirst ihSecond =>
    have hneither : ¬ (first.exclusions.Permits message ∨ second.exclusions.Permits message) :=
      fun h => hclear (Permission.permits_append.mpr h)
    exact (Permission.permits_append.mp hgrants).elim
      (fun h => .inl (ihFirst h fun hexcluded => hneither (.inl hexcluded)))
      (fun h => .inr (ihSecond h fun hexcluded => hneither (.inr hexcluded)))
  | excluding base excluded ih =>
    have hneither : ¬ (base.exclusions.Permits message ∨ excluded.Permits message) :=
      fun h => hclear (Permission.permits_append.mpr h)
    exact ⟨ih hgrants fun hexcluded => hneither (.inl hexcluded),
      fun hexcluded => hneither (.inr hexcluded)⟩

/--
**A policy without exclusions is one permission.** It allows exactly what
its grants, put together, permit.
-/
theorem allows_iff_permits_grants (hnone : policy.exclusions = []) :
    policy.Allows message ↔ policy.grants.Permits message :=
  ⟨Allows.permits_grants,
   fun h => allows_of_permits_grants h (hnone ▸ Permission.not_permits_nil)⟩

/--
**Only an exclusion can turn a yes into a no.** An allowed message stays
allowed when properties are added to it, unless an exclusion of the policy
permits the result.
-/
theorem Allows.extend_of_not_excluded (h : policy.Allows message)
    (hmore : message.Within wider) (hclear : ¬ policy.exclusions.Permits wider) :
    policy.Allows wider :=
  allows_of_permits_grants (h.permits_grants.extend hmore) hclear

/--
Extra properties are ignored, while there are no exclusions. An allowed
message stays allowed when properties are added to it.

With an exclusion this fails: see `Policy.exception_exists`.
-/
theorem Allows.extend (h : policy.Allows message) (hnone : policy.exclusions = [])
    (hmore : message.Within wider) : policy.Allows wider :=
  h.extend_of_not_excluded hmore (hnone ▸ Permission.not_permits_nil)

/-! ## Every policy is a flat list -/

/--
The clauses of a policy. A clause is a pair: a permission to grant, and a
permission to exclude from that grant.

An exclusion around a merge is copied into the clause of every part.
-/
def clauses : Policy Value → List (Permission Value × Permission Value)
  | .grant permission => [(permission, [])]
  | .union first second => first.clauses ++ second.clauses
  | .excluding base excluded =>
    base.clauses.map fun clause => (clause.1, clause.2 ++ excluded)

/--
**Every policy is a flat list of clauses.** However a policy was put
together, it allows a message exactly when some clause grants the message
and does not exclude it. So nesting adds nothing: a list of pairs is all an
implementation has to keep.
-/
theorem allows_iff_clauses :
    policy.Allows message ↔
      ∃ clause ∈ policy.clauses, clause.1.Permits message ∧ ¬ clause.2.Permits message := by
  induction policy with
  | grant permission =>
    constructor
    · intro h
      exact ⟨(permission, []), List.mem_singleton.mpr rfl, h, Permission.not_permits_nil⟩
    · intro ⟨clause, hmem, hgranted, _⟩
      rw [List.mem_singleton.mp hmem] at hgranted
      exact hgranted
  | union first second ihFirst ihSecond =>
    show first.Allows message ∨ second.Allows message ↔ _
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
    show base.Allows message ∧ ¬ excluded.Permits message ↔ _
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

/-! ## A policy sees a message only through its patterns -/

/--
**A policy sees a message only through its patterns.** Two messages that
every pattern of the policy matches alike get the same answer.
-/
theorem allows_congr
    (hsame : ∀ pattern ∈ policy.patterns, pattern.Matches message ↔ pattern.Matches other) :
    policy.Allows message ↔ policy.Allows other := by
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
