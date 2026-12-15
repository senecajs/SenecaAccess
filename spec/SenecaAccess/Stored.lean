import SenecaAccess.Message
import SenecaAccess.Join

/-!
# Stored policies

How a policy is kept, and how the policy that is asked is built from what
is kept.

**A stored policy is written here as a flat list of clauses.** A clause is
a pair: a permission to grant, and a permission to exclude from that grant.
Every policy is such a list (`Policy.allows_iff_clauses`), and the policy
built from a list of clauses allows what the clauses allow
(`Policy.ofClauses`, `Policy.allows_ofClauses`). So writing a policy as its
clauses loses nothing: not for the rule, for an entity, for a message that
names no entity, for an operation or for a list
(`Policy.allows_ofClauses_clauses` and the theorems after it). And the
policy built from the clauses of a policy can be defined exactly when the
policy can (`Policy.definable_ofClauses_clauses`). The form is this
specification's own. It does not say how a store lays a policy out.

**A stored pattern may leave a value open, for the acting user's id alone**
(`StoredValue.actingUser`). One stored policy then serves every user. A
grant such as "an issue assigned to the acting user" is stored once, with
the value of `@assignee_id` left open, and not once for each user. A
pattern may leave the value of more than one key open, and each is that
same id. A policy that is asked has no open value. Building fills each one
with the id of the acting user (`StoredPolicy.policy`), so the policy that
is asked holds a plain value, as every policy does. Nothing else can be
left open. An id is still a value, and never part of a key.

**A filled pattern matches** exactly where its other pairs match and each
key that was left open has the user's id
(`StoredPattern.matches_fill_iff`). That holds for every id but one. A
pattern reads the text `*` as the star, which takes any value. For a user
whose id is that text, the filled pattern asks only that each open key has
a value (`StoredPattern.matches_fill_star_iff`): "an issue assigned to the
acting user" would be every issue that is assigned to anyone. So a policy
that has an open value is not built for that user (`StoredPolicy.build`,
`BuildError.star`). A policy with no open value is built as for any user
(`StoredPolicy.policy_eq_of_hasOpen_eq_false`). Statement 56 of
`sketch/access-resolution/plan.md`, section 1, has since made an actor of
that id no actor. A directory that is read from records gives such a user
no record, and the rule then asks no policy for it
(`Directory.StarFree.applies_eq_nothing_of_user_star`). The build does not
read a directory: for that id it refuses a policy that has an open value,
and builds one that has none as for any other user.

**A value may be left open in an exclusion**, as in a grant: "any note but
the acting user's own". The filled exclusion is read as every exclusion
is. In the check of an entity, a pair of it that tests a fact which was
left out counts as met, whoever the user is
(`StoredPolicy.allowsEntity_policy_iff`). And the id is compared as a
value is, so a number is not a text. Where an entity holds the id in
another form than the one that the policy is built with, a grant with the
value left open gives nothing, and an exclusion with it left open does not
apply.

**A stored policy is defined when it is built** (`Policy.define`), and one
that cannot be defined is not built. Filling changes no key. So whether a
stored policy can be defined does not depend on the user, and nor does the
error with which `Policy.define` refuses it
(`StoredPolicy.definable_policy_congr`,
`StoredPolicy.define_policy_error_congr`). `StoredPolicy.build` makes that
check each time it builds. When an implementation makes it is not fixed
here.

**The id is given.** `StoredPolicy.build` takes the acting user's id as an
argument. The policy that applies to a user builds each stored policy with
the id of that user (`Directory.appliesStored`, in
`SenecaAccess/Applies.lean`). That this user is the one whose record a
check is given is not stated yet.
-/

namespace SenecaAccess

open Patrun

/-- A clause: a permission to grant, and a permission to exclude from that
grant. -/
abbrev Clause := Permission × Permission

namespace Policy

variable {clauses : List Clause} {query : Query} {policy : Policy}

/-- The policy of one clause: its grant, with its exclusions taken away. -/
def ofClause (clause : Clause) : Policy :=
  (grant clause.1).excluding clause.2

/-- **The policy built from a list of clauses**: the merge of the policies
of its clauses. -/
def ofClauses (clauses : List Clause) : Policy :=
  merge (clauses.map ofClause)

/-- **A built policy allows what its clauses allow.** It allows a query
exactly when some clause grants the query and does not exclude it. -/
theorem allows_ofClauses :
    (ofClauses clauses).Allows query ↔
      ∃ clause ∈ clauses, clause.1.Permits query ∧ ¬ clause.2.Permits query := by
  unfold ofClauses
  rw [allows_merge]
  constructor
  · rintro ⟨policy, hmem, hallows⟩
    obtain ⟨clause, hclause, rfl⟩ := List.mem_map.mp hmem
    exact ⟨clause, hclause, hallows⟩
  · rintro ⟨clause, hclause, hallows⟩
    exact ⟨ofClause clause, List.mem_map.mpr ⟨clause, hclause, rfl⟩, hallows⟩

/-- **Storing a policy as its clauses loses nothing.** The policy built
from the clauses of a policy allows exactly what the policy allows. -/
theorem allows_ofClauses_clauses :
    (ofClauses policy.clauses).Allows query ↔ policy.Allows query := by
  rw [allows_ofClauses, ← allows_iff_clauses]

/-- The clauses of a built policy are the clauses it was built from, and
one more that grants nothing. -/
theorem clauses_ofClauses : (ofClauses clauses).clauses = clauses ++ [([], [])] := by
  unfold ofClauses
  induction clauses with
  | nil => rfl
  | cons head tail ih =>
    show (ofClause head).clauses ++ (merge (tail.map ofClause)).clauses = _
    rw [ih]
    simp [ofClause, Policy.clauses]

/-- The patterns of a built policy are the patterns of its clauses, granted
and excluded. -/
theorem patterns_ofClauses :
    (ofClauses clauses).patterns = clauses.flatMap fun clause => clause.1 ++ clause.2 := by
  unfold ofClauses
  induction clauses with
  | nil => rfl
  | cons head tail ih =>
    show (ofClause head).patterns ++ (merge (tail.map ofClause)).patterns = _
    rw [ih]
    simp [ofClause, patterns]

variable {message actor entity : Query} {operation : EntityOperation} {entities : List Query}

/-- **The entity check of a built policy.** Some clause grants the gathered
query and, with each pair whose key was left out counted as met, does not
exclude it. -/
theorem allowsEntity_ofClauses :
    (ofClauses clauses).AllowsEntity message actor entity ↔
      ∃ clause ∈ clauses, clause.1.Permits (gather message actor entity) ∧
        ¬ Permission.Permits (clause.2.map (answerable (gather message actor entity)))
          (gather message actor entity) := by
  rw [allowsEntity_iff_clauses, clauses_ofClauses]
  constructor
  · rintro ⟨clause, hmem, hgranted, hclear⟩
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact ⟨clause, hmem, hgranted, hclear⟩
    · rw [List.mem_singleton.mp hmem] at hgranted
      exact absurd hgranted Permission.not_permits_nil
  · rintro ⟨clause, hmem, hboth⟩
    exact ⟨clause, List.mem_append_left _ hmem, hboth⟩

/-- Storing a policy as its clauses loses nothing of the entity check. -/
theorem allowsEntity_ofClauses_clauses :
    (ofClauses policy.clauses).AllowsEntity message actor entity ↔
      policy.AllowsEntity message actor entity := by
  rw [allowsEntity_ofClauses, ← allowsEntity_iff_clauses]

/-- Nor of the check of a message that names no entity. -/
theorem allowsMessage_ofClauses_clauses :
    (ofClauses policy.clauses).AllowsMessage message actor ↔
      policy.AllowsMessage message actor :=
  allows_ofClauses_clauses

/-- Nor of the check of an operation. -/
theorem allowsOperation_ofClauses_clauses :
    (ofClauses policy.clauses).AllowsOperation message actor operation ↔
      policy.AllowsOperation message actor operation :=
  ⟨fun hallows => hallows.mono fun _ => allowsEntity_ofClauses_clauses.mp,
    fun hallows => hallows.mono fun _ => allowsEntity_ofClauses_clauses.mpr⟩

/-- Nor of a list. -/
theorem visible_ofClauses_clauses :
    (ofClauses policy.clauses).visible message actor entities =
      policy.visible message actor entities := by
  unfold visible
  apply List.filter_congr
  intro entity _
  exact decide_eq_decide.mpr allowsOperation_ofClauses_clauses

/-- A policy has at least one clause. -/
theorem clauses_ne_nil : policy.clauses ≠ [] := by
  induction policy with
  | grant permission => simp [clauses]
  | union first second ihFirst _ => simp [clauses, ihFirst]
  | excluding base excluded ih => simpa [clauses] using ih

/-- The patterns of the clauses of a policy are the patterns of the policy. -/
theorem mem_clauses_iff_mem_patterns {pattern : Pattern} :
    (∃ clause ∈ policy.clauses, pattern ∈ clause.1 ∨ pattern ∈ clause.2) ↔
      pattern ∈ policy.patterns := by
  constructor
  · rintro ⟨clause, hclause, hmem⟩
    exact mem_patterns_of_mem_clauses hclause hmem
  · intro hmem
    induction policy with
    | grant permission => exact ⟨(permission, []), List.mem_singleton.mpr rfl, .inl hmem⟩
    | union first second ihFirst ihSecond =>
      rcases List.mem_append.mp hmem with hmem | hmem
      · obtain ⟨clause, hclause, hin⟩ := ihFirst hmem
        exact ⟨clause, List.mem_append_left _ hclause, hin⟩
      · obtain ⟨clause, hclause, hin⟩ := ihSecond hmem
        exact ⟨clause, List.mem_append_right _ hclause, hin⟩
    | excluding base excluded ih =>
      rcases List.mem_append.mp hmem with hmem | hmem
      · obtain ⟨clause, hclause, hin⟩ := ih hmem
        refine ⟨(clause.1, clause.2 ++ excluded), List.mem_map.mpr ⟨clause, hclause, rfl⟩, ?_⟩
        exact hin.imp_right fun hexcluded => List.mem_append_left _ hexcluded
      · obtain ⟨clause, hclause⟩ := List.exists_mem_of_ne_nil _ (clauses_ne_nil (policy := base))
        exact ⟨(clause.1, clause.2 ++ excluded), List.mem_map.mpr ⟨clause, hclause, rfl⟩,
          .inr (List.mem_append_right _ hmem)⟩

/-- The policy built from the clauses of a policy has the patterns of the
policy, and no other. -/
theorem mem_patterns_ofClauses_clauses {pattern : Pattern} :
    pattern ∈ (ofClauses policy.clauses).patterns ↔ pattern ∈ policy.patterns := by
  rw [patterns_ofClauses, ← mem_clauses_iff_mem_patterns]
  constructor
  · intro hmem
    obtain ⟨clause, hclause, hin⟩ := List.mem_flatMap.mp hmem
    exact ⟨clause, hclause, List.mem_append.mp hin⟩
  · rintro ⟨clause, hclause, hin⟩
    exact List.mem_flatMap.mpr ⟨clause, hclause, List.mem_append.mpr hin⟩

/-- **Storing a policy as its clauses keeps it one that can be defined.**
The policy built from the clauses of a policy can be defined exactly when
the policy can. -/
theorem definable_ofClauses_clauses :
    (ofClauses policy.clauses).Definable ↔ policy.Definable := by
  constructor
  · rintro ⟨hwell, honce⟩
    refine ⟨fun key hkey => ?_, fun pattern hmem =>
      honce pattern (mem_patterns_ofClauses_clauses.mpr hmem)⟩
    obtain ⟨pattern, hmem, hin⟩ := List.mem_flatMap.mp hkey
    exact hwell key
      (List.mem_flatMap.mpr ⟨pattern, mem_patterns_ofClauses_clauses.mpr hmem, hin⟩)
  · rintro ⟨hwell, honce⟩
    refine ⟨fun key hkey => ?_, fun pattern hmem =>
      honce pattern (mem_patterns_ofClauses_clauses.mp hmem)⟩
    obtain ⟨pattern, hmem, hin⟩ := List.mem_flatMap.mp hkey
    exact hwell key
      (List.mem_flatMap.mpr ⟨pattern, mem_patterns_ofClauses_clauses.mp hmem, hin⟩)

/--
**What can be wrong with a policy depends on its keys alone.** Two policies
whose patterns give the same keys, in the same order, are refused with the
same error when they are defined, whatever values the patterns hold.
-/
theorem define_error_congr {first second : Policy} {error : PolicyError}
    (hkeys : first.patterns.map Pattern.keys = second.patterns.map Pattern.keys) :
    first.define = .error error ↔ second.define = .error error := by
  have hnamed : first.keys = second.keys := by
    simp only [keys, List.flatMap_def, hkeys]
  have htwice : firstTwice first.patterns = firstTwice second.patterns := by
    have hmap : ∀ patterns : List Pattern,
        firstTwice patterns = (patterns.map Pattern.keys).findSome? firstRepeated := by
      intro patterns
      simp [firstTwice, List.findSome?_map, Function.comp_def]
    rw [hmap, hmap, hkeys]
  unfold define
  rw [hnamed, htwice]
  cases second.keys.find? (fun key => !isPolicyKey key) with
  | some key => exact Iff.rfl
  | none =>
    cases firstTwice second.patterns with
    | some key => exact Iff.rfl
    | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- Two policies whose patterns give the same keys can be defined, or
cannot, together. -/
theorem definable_congr {first second : Policy}
    (hkeys : first.patterns.map Pattern.keys = second.patterns.map Pattern.keys) :
    first.Definable ↔ second.Definable := by
  have hnot : ∀ {one other : Policy},
      one.patterns.map Pattern.keys = other.patterns.map Pattern.keys →
        ¬ one.Definable → ¬ other.Definable := by
    intro one other hsame hone hother
    cases hdefine : one.define with
    | ok given => exact hone (define_eq_ok_iff.mp hdefine).1
    | error raised =>
      have hraised := (define_error_congr hsame).mp hdefine
      rw [define_of_definable hother] at hraised
      cases hraised
  constructor
  · intro hfirst
    exact Classical.byContradiction fun hsecond => hnot hkeys.symm hsecond hfirst
  · intro hsecond
    exact Classical.byContradiction fun hfirst => hnot hkeys hfirst hsecond

end Policy

/-! ## Open values -/

/-- A value of a stored pattern: a value, or the mark that stands for the
acting user's id. -/
inductive StoredValue where
  /-- A value, as a pattern holds one. -/
  | value (value : Value)
  /-- The acting user's id, left open until the policy is built. -/
  | actingUser
  deriving DecidableEq, Repr

/-- A text or a boolean is written in a stored pattern as it is written in
a pattern, by this coercion, and a numeral or a decimal by the two
instances after it. A negative number is written with its constructors, as
`.value (.number (-3))`. -/
instance : Coe Value StoredValue := ⟨StoredValue.value⟩

/-- A whole number is written in a stored pattern as it is in a pattern. -/
instance (n : Nat) : OfNat StoredValue n := ⟨StoredValue.value (OfNat.ofNat n)⟩

/-- A decimal is written in a stored pattern as it is in a pattern. -/
instance : OfScientific StoredValue :=
  ⟨fun mantissa exponentSign decimalExponent =>
    StoredValue.value (OfScientific.ofScientific mantissa exponentSign decimalExponent)⟩

namespace StoredValue

/-- A stored value as it is asked: the value itself, or the acting user's
id where the value was left open. -/
def fill (user : Value) : StoredValue → Value
  | .value held => held
  | .actingUser => user

end StoredValue

/-- A stored pattern: pairs of a key and a stored value. -/
abbrev StoredPattern := List (Key × StoredValue)

namespace StoredPattern

/-- **A stored pattern, filled for an acting user**: each open value is the
user's id, and each other pair is as it was stored. -/
def fill (user : Value) (pattern : StoredPattern) : Pattern :=
  pattern.map fun pair => (pair.1, pair.2.fill user)

/-- A pattern as it is stored, with no value left open. -/
def ofPattern (pattern : Pattern) : StoredPattern :=
  pattern.map fun pair => (pair.1, .value pair.2)

/-- The pairs of a stored pattern that hold a value. -/
def closed : StoredPattern → Pattern
  | [] => []
  | (key, .value held) :: rest => (key, held) :: closed rest
  | (_, .actingUser) :: rest => closed rest

/-- The keys of a stored pattern whose value was left open. -/
def openKeys : StoredPattern → List Key
  | [] => []
  | (_, .value _) :: rest => openKeys rest
  | (key, .actingUser) :: rest => key :: openKeys rest

variable {pattern : StoredPattern} {user other : Value} {query : Query}

/-- **Filling changes no key.** The keys of a filled pattern are the keys
of the stored pattern, whoever the user is. -/
theorem keys_fill : Pattern.keys (pattern.fill user) = pattern.map (·.1) := by
  simp [fill, Pattern.keys]

/-- A pattern stored with no value left open is filled to itself. -/
theorem fill_ofPattern (plain : Pattern) : (ofPattern plain).fill user = plain := by
  induction plain with
  | nil => rfl
  | cons head tail ih =>
    show (head.1, head.2) :: (ofPattern tail).fill user = head :: tail
    rw [ih]

/-- A pattern stored as it is has no open key. -/
theorem openKeys_ofPattern (plain : Pattern) : (ofPattern plain).openKeys = [] := by
  induction plain with
  | nil => rfl
  | cons head tail ih => exact ih

/-- A stored pattern with no open key is filled alike for every user. -/
theorem fill_eq_of_openKeys_eq_nil (hclosed : pattern.openKeys = []) :
    pattern.fill user = pattern.fill other := by
  induction pattern with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨key, stored⟩ := head
    cases stored with
    | value held =>
      show (key, held) :: fill user tail = (key, held) :: fill other tail
      rw [ih hclosed]
    | actingUser => cases hclosed

/--
**A filled pattern matches** exactly when the pairs that hold a value
match, and each key that was left open has the acting user's id. The id is
not the text `*`.
-/
theorem matches_fill_iff (hstar : user ≠ star) :
    Matches (pattern.fill user) query ↔
      Matches pattern.closed query ∧ ∀ key ∈ pattern.openKeys, query key = some user := by
  induction pattern with
  | nil =>
    exact ⟨fun _ => ⟨matches_nil query, fun _ hmem => nomatch hmem⟩, fun _ => matches_nil query⟩
  | cons head tail ih =>
    obtain ⟨key, stored⟩ := head
    cases stored with
    | value held =>
      show Matches ((key, held) :: fill user tail) query ↔
        Matches ((key, held) :: closed tail) query ∧
          ∀ open_ ∈ openKeys tail, query open_ = some user
      rw [matches_cons_iff (rest := fill user tail), matches_cons_iff (rest := closed tail), ih,
        and_assoc]
    | actingUser =>
      show Matches ((key, user) :: fill user tail) query ↔
        Matches (closed tail) query ∧ ∀ open_ ∈ key :: openKeys tail, query open_ = some user
      rw [matches_cons_iff, ih, List.forall_mem_cons, matches_pair_iff]
      constructor
      · rintro ⟨⟨found, hfound, hvalue⟩, hclosed, hopen⟩
        rcases hvalue with hvalue | hvalue
        · exact absurd hvalue hstar
        · exact ⟨hclosed, by rw [hfound, ← hvalue], hopen⟩
      · rintro ⟨hclosed, hfound, hopen⟩
        exact ⟨⟨user, hfound, .inr rfl⟩, hclosed, hopen⟩

/--
**An open value filled with the text `*` takes every value.** Filled for a
user whose id is that text, a pattern asks only that each key that was left
open has a value.
-/
theorem matches_fill_star_iff :
    Matches (pattern.fill star) query ↔
      Matches pattern.closed query ∧ ∀ key ∈ pattern.openKeys, ∃ found, query key = some found := by
  induction pattern with
  | nil =>
    exact ⟨fun _ => ⟨matches_nil query, fun _ hmem => nomatch hmem⟩, fun _ => matches_nil query⟩
  | cons head tail ih =>
    obtain ⟨key, stored⟩ := head
    cases stored with
    | value held =>
      show Matches ((key, held) :: fill star tail) query ↔
        Matches ((key, held) :: closed tail) query ∧
          ∀ open_ ∈ openKeys tail, ∃ found, query open_ = some found
      rw [matches_cons_iff (rest := fill star tail), matches_cons_iff (rest := closed tail), ih,
        and_assoc]
    | actingUser =>
      show Matches ((key, star) :: fill star tail) query ↔
        Matches (closed tail) query ∧
          ∀ open_ ∈ key :: openKeys tail, ∃ found, query open_ = some found
      rw [matches_cons_iff, ih, List.forall_mem_cons, matches_star_iff]
      exact ⟨fun ⟨hfound, hclosed, hopen⟩ => ⟨hclosed, hfound, hopen⟩,
        fun ⟨hclosed, hfound, hopen⟩ => ⟨hfound, hclosed, hopen⟩⟩

end StoredPattern

/-! ## A stored policy -/

/-- A stored clause: the stored patterns it grants, and those it excludes
from that grant. -/
abbrev StoredClause := List StoredPattern × List StoredPattern

/-- **A stored policy**: a flat list of stored clauses. -/
abbrev StoredPolicy := List StoredClause

namespace StoredClause

/-- A stored clause, filled for an acting user. -/
def fill (user : Value) (clause : StoredClause) : Clause :=
  (clause.1.map (StoredPattern.fill user), clause.2.map (StoredPattern.fill user))

/-- The stored patterns of a clause, granted and excluded. -/
def patterns (clause : StoredClause) : List StoredPattern :=
  clause.1 ++ clause.2

end StoredClause

namespace StoredPolicy

variable {stored : StoredPolicy} {user other : Value} {query : Query}

/-- The stored patterns of a stored policy, granted and excluded. -/
def patterns (stored : StoredPolicy) : List StoredPattern :=
  stored.flatMap StoredClause.patterns

/-- **A stored policy has an open value** when one of its patterns leaves
a value open. -/
def hasOpen (stored : StoredPolicy) : Bool :=
  stored.patterns.any fun pattern => !pattern.openKeys.isEmpty

/--
**The policy of a stored policy, for an acting user**: the policy built
from its clauses, each filled for the user. It has no open value.
-/
def policy (stored : StoredPolicy) (user : Value) : Policy :=
  Policy.ofClauses (stored.map (StoredClause.fill user))

/-- **A policy as it is stored**: its clauses, with no value left open. -/
def ofPolicy (policy : Policy) : StoredPolicy :=
  policy.clauses.map fun clause =>
    (clause.1.map StoredPattern.ofPattern, clause.2.map StoredPattern.ofPattern)

/-- **The policy of a stored policy allows what its filled clauses allow.**
Some clause, filled for the user, grants the query and does not exclude
it. -/
theorem allows_policy_iff :
    (stored.policy user).Allows query ↔
      ∃ clause ∈ stored, (clause.fill user).1.Permits query ∧
        ¬ (clause.fill user).2.Permits query := by
  unfold policy
  rw [Policy.allows_ofClauses]
  constructor
  · rintro ⟨filled, hmem, hallows⟩
    obtain ⟨clause, hclause, rfl⟩ := List.mem_map.mp hmem
    exact ⟨clause, hclause, hallows⟩
  · rintro ⟨clause, hclause, hallows⟩
    exact ⟨clause.fill user, List.mem_map.mpr ⟨clause, hclause, rfl⟩, hallows⟩

/-- **The entity check of the policy of a stored policy.** Some clause,
filled for the user, grants the gathered query and, with each pair whose
key was left out counted as met, does not exclude it. -/
theorem allowsEntity_policy_iff {message actor entity : Query} :
    (stored.policy user).AllowsEntity message actor entity ↔
      ∃ clause ∈ stored,
        (clause.fill user).1.Permits (gather message actor entity) ∧
          ¬ Permission.Permits
            ((clause.fill user).2.map (answerable (gather message actor entity)))
            (gather message actor entity) := by
  unfold policy
  rw [Policy.allowsEntity_ofClauses]
  constructor
  · rintro ⟨filled, hmem, hallows⟩
    obtain ⟨clause, hclause, rfl⟩ := List.mem_map.mp hmem
    exact ⟨clause, hclause, hallows⟩
  · rintro ⟨clause, hclause, hallows⟩
    exact ⟨clause.fill user, List.mem_map.mpr ⟨clause, hclause, rfl⟩, hallows⟩

/-- The patterns of the policy of a stored policy are its stored patterns,
each filled for the user. -/
theorem patterns_policy :
    (stored.policy user).patterns = stored.patterns.map (StoredPattern.fill user) := by
  unfold policy patterns
  rw [Policy.patterns_ofClauses]
  induction stored with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append]
    rw [ih]
    simp [StoredClause.fill, StoredClause.patterns]

/-- **Filling changes no key of a policy.** The keys that the patterns of
the policy give are those of the stored patterns, whoever the user is. -/
theorem keys_patterns_policy :
    (stored.policy user).patterns.map Pattern.keys =
      stored.patterns.map fun pattern => pattern.map (·.1) := by
  rw [patterns_policy, List.map_map]
  exact List.map_congr_left fun pattern _ => StoredPattern.keys_fill

/-- **Whether a stored policy can be defined does not depend on the
user.** -/
theorem definable_policy_congr :
    (stored.policy user).Definable ↔ (stored.policy other).Definable :=
  Policy.definable_congr (by rw [keys_patterns_policy, keys_patterns_policy])

/-- Nor does the error with which it is refused. -/
theorem define_policy_error_congr {error : PolicyError} :
    (stored.policy user).define = .error error ↔
      (stored.policy other).define = .error error :=
  Policy.define_error_congr (by rw [keys_patterns_policy, keys_patterns_policy])

/-- **A stored policy with no open value has one policy, for every
user.** -/
theorem policy_eq_of_hasOpen_eq_false (hclosed : stored.hasOpen = false) :
    stored.policy user = stored.policy other := by
  have hall : ∀ pattern ∈ stored.patterns, pattern.openKeys = [] := by
    intro pattern hmem
    have hnone := List.any_eq_false.mp hclosed pattern hmem
    simpa using hnone
  unfold policy
  congr 1
  apply List.map_congr_left
  intro clause hclause
  have hin : ∀ pattern ∈ clause.1 ++ clause.2, pattern ∈ stored.patterns := fun pattern hmem =>
    List.mem_flatMap.mpr ⟨clause, hclause, hmem⟩
  unfold StoredClause.fill
  congr 1
  · exact List.map_congr_left fun pattern hmem =>
      StoredPattern.fill_eq_of_openKeys_eq_nil
        (hall pattern (hin pattern (List.mem_append_left _ hmem)))
  · exact List.map_congr_left fun pattern hmem =>
      StoredPattern.fill_eq_of_openKeys_eq_nil
        (hall pattern (hin pattern (List.mem_append_right _ hmem)))

/-- A policy as it is stored has no open value. -/
theorem hasOpen_ofPolicy (policy : Policy) : (ofPolicy policy).hasOpen = false := by
  refine List.any_eq_false.mpr fun pattern hmem => ?_
  obtain ⟨clause, hclause, hin⟩ := List.mem_flatMap.mp hmem
  obtain ⟨written, _, rfl⟩ := List.mem_map.mp hclause
  have hplain : ∃ plain : Pattern, pattern = StoredPattern.ofPattern plain := by
    rcases List.mem_append.mp hin with hin | hin
    · obtain ⟨plain, _, rfl⟩ := List.mem_map.mp hin
      exact ⟨plain, rfl⟩
    · obtain ⟨plain, _, rfl⟩ := List.mem_map.mp hin
      exact ⟨plain, rfl⟩
  obtain ⟨plain, rfl⟩ := hplain
  simp [StoredPattern.openKeys_ofPattern]

/-- **Every policy can be stored.** The policy of a policy as it is stored
is the policy built from its clauses, for every user, and allows what the
policy allows (`Policy.allows_ofClauses_clauses`). -/
theorem policy_ofPolicy (policy : Policy) :
    (ofPolicy policy).policy user = Policy.ofClauses policy.clauses := by
  unfold StoredPolicy.policy ofPolicy
  congr 1
  rw [List.map_map]
  conv => rhs; rw [← List.map_id policy.clauses]
  apply List.map_congr_left
  intro clause _
  simp only [Function.comp_apply, StoredClause.fill, List.map_map, id_eq]
  have hfill : (StoredPattern.fill user ∘ StoredPattern.ofPattern) = id := by
    funext plain
    exact StoredPattern.fill_ofPattern plain
  rw [hfill, List.map_id, List.map_id]

end StoredPolicy

/-! ## Building -/

/-- Why a stored policy is not built for a user. -/
inductive BuildError where
  /-- The policy, filled for the user, cannot be defined. -/
  | policy (error : PolicyError)
  /-- The policy has an open value, and the user's id is the text `*`. -/
  | star
  deriving DecidableEq, Repr

namespace BuildError

/--
**An error is true of a stored policy and a user.** `policy` is true when
its error is true of the policy filled for the user. `star` is true when
the stored policy has an open value and the user's id is the text `*`.
-/
def Holds (stored : StoredPolicy) (user : Value) : BuildError → Prop
  | .policy error => error.Holds (stored.policy user)
  | .star => stored.hasOpen = true ∧ user = Patrun.star

end BuildError

namespace StoredPolicy

variable {stored : StoredPolicy} {user other : Value} {built : Policy}

/--
**A stored policy as it is built for an acting user.** The policy filled
for the user, when that policy can be defined, and the user's id is not
the text `*` where the stored policy has an open value. Otherwise an error.

Which error an implementation reports, when several are true, is not
fixed. Any error that is true (`BuildError.Holds`) is a right one.
-/
def build (stored : StoredPolicy) (user : Value) : Except BuildError Policy :=
  if stored.hasOpen = true ∧ user = star then .error .star
  else
    match (stored.policy user).define with
    | .ok policy => .ok policy
    | .error error => .error (.policy error)

/--
**A stored policy is built exactly when** its policy for the user can be
defined, and the user's id is not the text `*` where it has an open value.
What is built is that policy.
-/
theorem build_eq_ok_iff :
    stored.build user = .ok built ↔
      (stored.hasOpen = true → user ≠ star) ∧ (stored.policy user).Definable ∧
        built = stored.policy user := by
  unfold build
  split
  · rename_i hstar
    simp only [reduceCtorEq, false_iff, not_and]
    intro hnot
    exact absurd hstar.2 (hnot hstar.1)
  · rename_i hstar
    have hfree : stored.hasOpen = true → user ≠ star := fun hopen hsame => hstar ⟨hopen, hsame⟩
    cases hdefine : (stored.policy user).define with
    | ok given =>
      obtain ⟨hdefinable, rfl⟩ := Policy.define_eq_ok_iff.mp hdefine
      constructor
      · intro hok
        cases hok
        exact ⟨hfree, hdefinable, rfl⟩
      · rintro ⟨_, _, rfl⟩
        rfl
    | error raised =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hdefinable
      rw [Policy.define_of_definable hdefinable] at hdefine
      cases hdefine

/-- **An error of the building is true.** -/
theorem holds_of_build {error : BuildError} (hbuild : stored.build user = .error error) :
    error.Holds stored user := by
  unfold build at hbuild
  split at hbuild
  · rename_i hstar
    cases hbuild
    exact hstar
  · cases hdefine : (stored.policy user).define with
    | ok given =>
      rw [hdefine] at hbuild
      cases hbuild
    | error raised =>
      rw [hdefine] at hbuild
      cases hbuild
      exact Policy.holds_of_define hdefine

/--
**There is an error to raise exactly when a stored policy is not built.**
Some error is true exactly when the policy for the user cannot be defined,
or the stored policy has an open value and the user's id is the text `*`.
-/
theorem exists_holds_iff_not_built :
    (∃ error : BuildError, error.Holds stored user) ↔
      ¬ ((stored.hasOpen = true → user ≠ star) ∧ (stored.policy user).Definable) := by
  constructor
  · rintro ⟨error, hholds⟩ ⟨hfree, hdefinable⟩
    cases error with
    | policy raised =>
      exact Policy.exists_holds_iff_not_definable.mp ⟨raised, hholds⟩ hdefinable
    | star => exact hfree hholds.1 hholds.2
  · intro hnot
    cases hbuild : stored.build user with
    | ok given =>
      obtain ⟨hfree, hdefinable, _⟩ := build_eq_ok_iff.mp hbuild
      exact absurd ⟨hfree, hdefinable⟩ hnot
    | error raised => exact ⟨raised, holds_of_build hbuild⟩

/-- **A stored policy that is built for one user is built for every user
whose id is not the text `*`.** -/
theorem build_of_build (hbuild : stored.build user = .ok built) (hother : other ≠ star) :
    stored.build other = .ok (stored.policy other) := by
  obtain ⟨_, hdefinable, _⟩ := build_eq_ok_iff.mp hbuild
  exact build_eq_ok_iff.mpr ⟨fun _ => hother, definable_policy_congr.mp hdefinable, rfl⟩

/-- **A stored policy with no open value is built alike for every user**,
the user whose id is the text `*` among them. -/
theorem build_eq_of_hasOpen_eq_false (hclosed : stored.hasOpen = false) :
    stored.build user = stored.build other := by
  unfold build
  rw [policy_eq_of_hasOpen_eq_false (user := user) (other := other) hclosed]
  simp [hclosed]

/-- **A policy as it is stored is built exactly when the policy can be
defined**, for every user. What is built is the policy built from its
clauses. -/
theorem build_ofPolicy_eq_ok_iff (policy : Policy) :
    (ofPolicy policy).build user = .ok built ↔
      policy.Definable ∧ built = Policy.ofClauses policy.clauses := by
  rw [build_eq_ok_iff, policy_ofPolicy, Policy.definable_ofClauses_clauses]
  simp [hasOpen_ofPolicy]

end StoredPolicy

end SenecaAccess
