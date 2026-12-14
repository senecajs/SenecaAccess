import SenecaAccess.Stored

/-!
# The prepared policy

How an implementation asks a policy without reading every pattern of it,
and what it has to get right.

The rule reads every pattern of a policy. An implementation keeps the
patterns in patrun routers, and asks the routers. What a router saves is
patrun's part, and is not stated here. Three forms are stated, and each is
proved to answer as the rule does. Each is for a policy that can be defined
(`Policy.Definable`), and holds for every key order.

The condition is needed. What a router finds is the rule's answer for
patterns that each give each key once and have no empty key
(`Permission.find_toRouter_isSome_iff`). With a pattern that gives a key
twice, or that has an empty key, a form can answer otherwise than the rule,
as the last examples of `PreparedExamples.lean` show. The proofs use no
more of `Policy.Definable` than those two things. So a policy is prepared
only once it can be defined, and one that cannot is not asked of a router.

**A router for each clause.** The granted patterns of a clause go in one
router, and its excluded patterns in another. The policy allows a query
exactly when, for some clause, the first router finds something and the
second finds nothing (`Policy.allows_iff_find`).

**The entity check asks an exclusion in its own way.** A pair of an
exclusion whose key was left out counts as met (`Policy.asked`). A router
that holds the exclusion as it was written does not do that. So an
exclusion is prepared without the keys that were left out
(`withoutKeys`, `answerable_eq_withoutKeys`): once for each set of the
policy's keys that is left out, and not once for each request
(`Policy.allowsEntity_iff_find`). A message that names no entity is asked
by the rule itself, so the first form serves it as it stands.

**One router for all the clauses.** Every granted pattern of a policy goes
in one router. A router keeps one data value for a pattern, and two clauses
can grant the same pattern, so the data of a pattern is the list of the
places of the clauses that grant it (`indexRouter`, `Policy.grantRouter`).
patrun's `collect` gives the data of every pattern that matches. The places
it gives are those of the clauses that grant the query
(`Policy.mem_collect_grantRouter`), and the policy allows the query exactly
when one of those clauses does not exclude it (`Policy.allows_iff_collect`,
`Policy.allowsEntity_iff_collect`).

**A stored policy is prepared once, for every user.** The router holds the
pairs of each granted pattern that have a value, and the data of a pattern
also lists the keys that were left open (`StoredPolicy.grantRouter`). What
`collect` gives is then tested for the user: each open key has the user's
id. What is built for a user allows a query exactly when some place that
passes that test names a clause that, filled for the user, does not exclude
the query (`StoredPolicy.allows_iff_collect_of_build`,
`StoredPolicy.allowsEntity_iff_collect_of_build`).
-/

namespace SenecaAccess

open Patrun

/-! ## A router for each clause -/

/-- A pattern without the pairs on some keys. -/
def withoutKeys (keys : List Key) (pattern : Pattern) : Pattern :=
  pattern.filter fun pair => !keys.contains pair.1

variable {query : Query} {pattern : Pattern} {keys : List Key}

/-- **An exclusion as it is asked, from the keys that were left out.** The
pairs of a pattern that a query can answer are the pattern without the keys
that the query left out. Any list of keys serves that agrees with `leftOut`
on the keys of the pattern. -/
theorem answerable_eq_withoutKeys
    (hkeys : ∀ key ∈ Pattern.keys pattern, key ∈ keys ↔ leftOut query key = true) :
    answerable query pattern = withoutKeys keys pattern := by
  unfold answerable withoutKeys
  apply List.filter_congr
  intro pair hpair
  have hiff := hkeys pair.1 (List.mem_map_of_mem hpair)
  by_cases hleft : leftOut query pair.1 = true
  · have hin : pair.1 ∈ keys := hiff.mpr hleft
    simp [hleft, hin]
  · have hout : pair.1 ∉ keys := fun hin => hleft (hiff.mp hin)
    have hfalse : leftOut query pair.1 = false := by simpa using hleft
    simp [hfalse, hout]

/-- A pattern without some keys still gives each key once, where it did. -/
theorem nodup_keys_withoutKeys (hnodup : (Pattern.keys pattern).Nodup) :
    (Pattern.keys (withoutKeys keys pattern)).Nodup :=
  hnodup.sublist (List.filter_sublist.map _)

/-- A pattern without some keys still has no empty key, where it had none. -/
theorem keyed_withoutKeys (hkeyed : keyed pattern = true) :
    keyed (withoutKeys keys pattern) = true :=
  keyed_iff.mpr fun pair hpair => keyed_iff.mp hkeyed pair (List.mem_filter.mp hpair).1

namespace Policy

variable {policy : Policy} {order : KeyOrder} {message actor entity : Query}

/-- The patterns that a clause of a policy grants, and those that it
excludes, are well keyed where the policy can be defined. -/
theorem Definable.wellKeyed_clause (hdefinable : policy.Definable)
    {clause : Clause} (hclause : clause ∈ policy.clauses) :
    Permission.WellKeyed clause.1 ∧ Permission.WellKeyed clause.2 :=
  ⟨fun pattern hmem => hdefinable.wellKeyed_patterns pattern
      (mem_patterns_of_mem_clauses hclause (.inl hmem)),
    fun pattern hmem => hdefinable.wellKeyed_patterns pattern
      (mem_patterns_of_mem_clauses hclause (.inr hmem))⟩

/--
**The rule, asked of a router for each clause.** A policy that can be
defined allows a query exactly when, for some clause of it, the router that
holds the granted patterns finds something, and the router that holds the
excluded patterns finds nothing. It holds for every key order.
-/
theorem allows_iff_find (hdefinable : policy.Definable) :
    policy.Allows query ↔ ∃ clause ∈ policy.clauses,
      ((clause.1.toRouter order).find query).isSome = true ∧
        ((clause.2.toRouter order).find query).isSome = false := by
  rw [allows_iff_clauses]
  constructor
  · rintro ⟨clause, hclause, hgranted, hclear⟩
    obtain ⟨hwellGranted, hwellExcluded⟩ := hdefinable.wellKeyed_clause hclause
    refine ⟨clause, hclause, (Permission.find_toRouter_isSome_iff hwellGranted).mpr hgranted, ?_⟩
    cases hfound : ((clause.2.toRouter order).find query).isSome with
    | false => rfl
    | true => exact absurd ((Permission.find_toRouter_isSome_iff hwellExcluded).mp hfound) hclear
  · rintro ⟨clause, hclause, hgranted, hclear⟩
    obtain ⟨hwellGranted, hwellExcluded⟩ := hdefinable.wellKeyed_clause hclause
    refine ⟨clause, hclause, (Permission.find_toRouter_isSome_iff hwellGranted).mp hgranted, ?_⟩
    intro hexcluded
    rw [(Permission.find_toRouter_isSome_iff hwellExcluded).mpr hexcluded] at hclear
    cases hclear

/-- The keys of a policy that a query left out. -/
def leftOutKeys (policy : Policy) (query : Query) : List Key :=
  policy.keys.filter (leftOut query)

/-- A key of a policy is among those a query left out exactly when the
query left it out. -/
theorem mem_leftOutKeys {key : Key} (hkey : key ∈ policy.keys) :
    key ∈ policy.leftOutKeys query ↔ leftOut query key = true := by
  simp [leftOutKeys, hkey]

/--
**The entity check, asked of a router for each clause.** A policy that can
be defined allows an entity exactly when, for some clause of it, the router
that holds the granted patterns finds something for the gathered query, and
the router that holds the excluded patterns without the keys that were left
out finds nothing. `keys` is any list that agrees with `leftOut` on the keys
of the policy, as `Policy.leftOutKeys` does. So an exclusion is prepared
once for each set of the policy's keys that is left out, and not once for
each request.
-/
theorem allowsEntity_iff_find (hdefinable : policy.Definable)
    (hkeys : ∀ key ∈ policy.keys,
      key ∈ keys ↔ leftOut (gather message actor entity) key = true) :
    policy.AllowsEntity message actor entity ↔ ∃ clause ∈ policy.clauses,
      ((clause.1.toRouter order).find (gather message actor entity)).isSome = true ∧
        ((Permission.toRouter order (clause.2.map (withoutKeys keys))).find
          (gather message actor entity)).isSome = false := by
  rw [allowsEntity_iff_clauses]
  have hasked : ∀ clause ∈ policy.clauses,
      clause.2.map (answerable (gather message actor entity)) =
        clause.2.map (withoutKeys keys) := by
    intro clause hclause
    apply List.map_congr_left
    intro pattern hmem
    apply answerable_eq_withoutKeys
    intro key hkey
    exact hkeys key (List.mem_flatMap.mpr
      ⟨pattern, mem_patterns_of_mem_clauses hclause (.inr hmem), hkey⟩)
  have hwell : ∀ clause ∈ policy.clauses,
      Permission.WellKeyed (clause.2.map (withoutKeys keys)) := by
    intro clause hclause pattern hmem
    obtain ⟨written, hwritten, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hkeyed, hnodup⟩ := (hdefinable.wellKeyed_clause hclause).2 written hwritten
    exact ⟨keyed_withoutKeys hkeyed, nodup_keys_withoutKeys hnodup⟩
  constructor
  · rintro ⟨clause, hclause, hgranted, hclear⟩
    refine ⟨clause, hclause, (Permission.find_toRouter_isSome_iff
      (hdefinable.wellKeyed_clause hclause).1).mpr hgranted, ?_⟩
    rw [hasked clause hclause] at hclear
    cases hfound : ((Permission.toRouter order (clause.2.map (withoutKeys keys))).find
        (gather message actor entity)).isSome with
    | false => rfl
    | true =>
      exact absurd ((Permission.find_toRouter_isSome_iff (hwell clause hclause)).mp hfound) hclear
  · rintro ⟨clause, hclause, hgranted, hclear⟩
    refine ⟨clause, hclause, (Permission.find_toRouter_isSome_iff
      (hdefinable.wellKeyed_clause hclause).1).mp hgranted, ?_⟩
    rw [hasked clause hclause]
    intro hexcluded
    rw [(Permission.find_toRouter_isSome_iff (hwell clause hclause)).mpr hexcluded] at hclear
    cases hclear

/-- The keys that a query left out serve the entity check of a router for
each clause. -/
theorem allowsEntity_iff_find_leftOutKeys (hdefinable : policy.Definable) :
    policy.AllowsEntity message actor entity ↔ ∃ clause ∈ policy.clauses,
      ((clause.1.toRouter order).find (gather message actor entity)).isSome = true ∧
        ((Permission.toRouter order (clause.2.map (withoutKeys
            (policy.leftOutKeys (gather message actor entity))))).find
          (gather message actor entity)).isSome = false :=
  allowsEntity_iff_find hdefinable fun _ hkey => mem_leftOutKeys hkey

end Policy


/-! ## One router for many patterns that share data -/

variable {α : Type} {query : Query}

/-- One step of `indexRouter`: a pattern is added with its mark put before
the marks that the router holds for it already. -/
def indexAdd (router : Router (List α)) (pair : Pattern × α) : Router (List α) :=
  router.add pair.1 (some (pair.2 :: (router.get pair.1).getD []))

/--
**The router that holds some patterns, each with every mark it was given
with.** A router keeps one data value for a pattern, and a list can give
one pattern more than once, each time with another mark. So the data of a
pattern is the list of its marks.
-/
def indexRouter (order : KeyOrder) (pairs : List (Pattern × α)) : Router (List α) :=
  pairs.foldl indexAdd (Router.empty order)

/-- Adding in turn keeps the key order. -/
private theorem order_foldl_indexAdd :
    ∀ (pairs : List (Pattern × α)) (start : Router (List α)),
      (pairs.foldl indexAdd start).order = start.order
  | [], _ => rfl
  | _ :: rest, start => by
    rw [List.foldl_cons, order_foldl_indexAdd rest]
    exact Router.add_order _ _ _

/-- Adding in turn keeps a router valid. -/
private theorem valid_foldl_indexAdd :
    ∀ (pairs : List (Pattern × α)) {start : Router (List α)}, start.Valid →
      (pairs.foldl indexAdd start).Valid
  | [], _, hvalid => hvalid
  | _ :: rest, _, hvalid => valid_foldl_indexAdd rest (Router.add_valid hvalid _ _)

/-- The marks held at a pattern after adding in turn: those held before, and
the mark of each pair whose stored form is that pattern. -/
private theorem mem_table_foldl_indexAdd :
    ∀ (pairs : List (Pattern × α)) (start : Router (List α)),
      (∀ pair ∈ pairs, keyed pair.1 = true) →
      ∀ (stored : Pattern) (mark : α),
        mark ∈ (((pairs.foldl indexAdd start).table stored).getD []) ↔
          mark ∈ ((start.table stored).getD []) ∨
            ∃ pair ∈ pairs, pair.2 = mark ∧ canon start.order pair.1 = stored
  | [], start, _, stored, mark => by simp
  | pair :: rest, start, hkeyed, stored, mark => by
    have hpair : keyed pair.1 = true := hkeyed pair List.mem_cons_self
    rw [List.foldl_cons, mem_table_foldl_indexAdd rest (indexAdd start pair)
      (fun other hmem => hkeyed other (List.mem_cons_of_mem _ hmem)) stored mark]
    have horder : (indexAdd start pair).order = start.order := Router.add_order _ _ _
    have htable : (indexAdd start pair).table stored =
        if stored = canon start.order pair.1 then
          some (pair.2 :: (start.table (canon start.order pair.1)).getD [])
        else start.table stored := by
      unfold indexAdd
      rw [Router.table_add _ _ hpair]
      simp [Table.add, Router.get, hpair]
    rw [htable, horder]
    by_cases hsame : stored = canon start.order pair.1
    · subst hsame
      simp only [↓reduceIte, Option.getD_some, List.mem_cons]
      constructor
      · rintro ((hmark | hold) | ⟨other, hother, hrest⟩)
        · exact .inr ⟨pair, .inl rfl, hmark.symm, rfl⟩
        · exact .inl hold
        · exact .inr ⟨other, .inr hother, hrest⟩
      · rintro (hold | ⟨other, hother | hother, hmark, hcanon⟩)
        · exact .inl (.inr hold)
        · subst hother
          exact .inl (.inl hmark.symm)
        · exact .inr ⟨other, hother, hmark, hcanon⟩
    · simp only [hsame, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (hold | ⟨other, hother, hrest⟩)
        · exact .inl hold
        · exact .inr ⟨other, .inr hother, hrest⟩
      · rintro (hold | ⟨other, hother | hother, hmark, hcanon⟩)
        · exact .inl hold
        · subst hother
          exact absurd hcanon.symm hsame
        · exact .inr ⟨other, hother, hmark, hcanon⟩

variable {order : KeyOrder} {pairs : List (Pattern × α)}

/-- The router that holds some patterns with their marks is valid. -/
theorem indexRouter_valid (order : KeyOrder) (pairs : List (Pattern × α)) :
    (indexRouter order pairs).Valid :=
  valid_foldl_indexAdd pairs (Router.empty_valid order)

/--
**`collect` gives the mark of every pattern that matches.** A mark is among
what `collect` gives for a query exactly when some pattern that was given
with that mark matches the query. Each pattern gives each key once, and has
no empty key.
-/
theorem mem_collect_indexRouter
    (hwell : ∀ pair ∈ pairs, keyed pair.1 = true ∧ (Pattern.keys pair.1).Nodup) {mark : α} :
    mark ∈ ((indexRouter order pairs).collect query).flatten ↔
      ∃ pair ∈ pairs, pair.2 = mark ∧ Matches pair.1 query := by
  have hvalid := indexRouter_valid order pairs
  have horder : (indexRouter order pairs).order = order :=
    order_foldl_indexAdd pairs (Router.empty order)
  have htable : ∀ stored : Pattern,
      mark ∈ (((indexRouter order pairs).table stored).getD []) ↔
        ∃ pair ∈ pairs, pair.2 = mark ∧ canon order pair.1 = stored := by
    intro stored
    have h := mem_table_foldl_indexAdd pairs (Router.empty order)
      (fun pair hmem => (hwell pair hmem).1) stored mark
    simpa [indexRouter, Router.empty, Router.table] using h
  obtain ⟨entries, hdata, hentries, _⟩ := Router.collect_spec hvalid query
  rw [horder] at hentries
  rw [← hdata, List.mem_flatten]
  constructor
  · rintro ⟨marks, hmarks, hmark⟩
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hmarks
    obtain ⟨_, hheld, hmatch⟩ := (hentries entry.1 entry.2).mp hentry
    have hin : mark ∈ (((indexRouter order pairs).table entry.1).getD []) := by
      rw [hheld]
      exact hmark
    obtain ⟨pair, hpair, hsame, hcanon⟩ := (htable entry.1).mp hin
    refine ⟨pair, hpair, hsame, ?_⟩
    rw [← hcanon] at hmatch
    exact (matches_canon_iff (hwell pair hpair).2).mp hmatch
  · rintro ⟨pair, hpair, hsame, hmatch⟩
    have hin : mark ∈ (((indexRouter order pairs).table (canon order pair.1)).getD []) :=
      (htable _).mpr ⟨pair, hpair, hsame, rfl⟩
    cases hheld : (indexRouter order pairs).table (canon order pair.1) with
    | none =>
      rw [hheld] at hin
      cases hin
    | some marks =>
      rw [hheld] at hin
      refine ⟨marks, List.mem_map.mpr ⟨(canon order pair.1, marks), ?_, rfl⟩, hin⟩
      exact (hentries _ _).mpr ⟨canon_canonical (hwell pair hpair).1, hheld,
        matches_canon_of_matches hmatch⟩


/-! ## One router for all the clauses of a policy -/

/-- The granted patterns of a list of clauses, each with the place of its
clause in the list. -/
def grantedAt (clauses : List Clause) : List (Pattern × Nat) :=
  clauses.zipIdx.flatMap fun clause => clause.1.1.map fun pattern => (pattern, clause.2)

/-- A pattern is granted at a place exactly when the clause at that place
grants it. -/
theorem mem_grantedAt {clauses : List Clause} {pattern : Pattern} {place : Nat} :
    (pattern, place) ∈ grantedAt clauses ↔
      ∃ clause, clauses[place]? = some clause ∧ pattern ∈ clause.1 := by
  unfold grantedAt
  constructor
  · intro hmem
    obtain ⟨entry, hentry, hin⟩ := List.mem_flatMap.mp hmem
    obtain ⟨granted, hgranted, hsame⟩ := List.mem_map.mp hin
    have hat := List.mem_zipIdx_iff_getElem?.mp hentry
    cases hsame
    exact ⟨entry.1, hat, hgranted⟩
  · rintro ⟨clause, hat, hgranted⟩
    exact List.mem_flatMap.mpr ⟨(clause, place), List.mem_zipIdx_iff_getElem?.mpr hat,
      List.mem_map.mpr ⟨pattern, hgranted, rfl⟩⟩

namespace Policy

variable {policy : Policy} {message actor entity : Query}

/-- **The router that holds every pattern that a policy grants.** The data
of a pattern is the list of the places of the clauses that grant it. -/
def grantRouter (order : KeyOrder) (policy : Policy) : Router (List Nat) :=
  indexRouter order (grantedAt policy.clauses)

/--
**`collect` names the clauses that grant.** For a policy that can be
defined, a place is among what `collect` gives for a query exactly when the
clause at that place grants the query.
-/
theorem mem_collect_grantRouter (hdefinable : policy.Definable) {place : Nat} :
    place ∈ ((policy.grantRouter order).collect query).flatten ↔
      ∃ clause, policy.clauses[place]? = some clause ∧ clause.1.Permits query := by
  have hwell : ∀ pair ∈ grantedAt policy.clauses,
      keyed pair.1 = true ∧ (Pattern.keys pair.1).Nodup := by
    intro pair hpair
    obtain ⟨clause, hat, hgranted⟩ := mem_grantedAt.mp (show (pair.1, pair.2) ∈ _ from hpair)
    exact hdefinable.wellKeyed_patterns pair.1
      (mem_patterns_of_mem_clauses (List.mem_of_getElem? hat) (.inl hgranted))
  unfold grantRouter
  rw [mem_collect_indexRouter hwell]
  constructor
  · rintro ⟨pair, hpair, rfl, hmatch⟩
    obtain ⟨clause, hat, hgranted⟩ := mem_grantedAt.mp (show (pair.1, pair.2) ∈ _ from hpair)
    exact ⟨clause, hat, pair.1, hgranted, hmatch⟩
  · rintro ⟨clause, hat, pattern, hgranted, hmatch⟩
    exact ⟨(pattern, place), mem_grantedAt.mpr ⟨clause, hat, hgranted⟩, rfl, hmatch⟩

/-- For a policy that can be defined, some clause grants a query and passes a
test exactly when `collect` names a clause that passes the test. -/
theorem exists_clause_iff_collect (hdefinable : policy.Definable) {passes : Clause → Prop} :
    (∃ clause ∈ policy.clauses, clause.1.Permits query ∧ passes clause) ↔
      ∃ place ∈ ((policy.grantRouter order).collect query).flatten,
        ∃ clause, policy.clauses[place]? = some clause ∧ passes clause := by
  constructor
  · rintro ⟨clause, hclause, hgranted, hpasses⟩
    obtain ⟨place, hat⟩ := List.mem_iff_getElem?.mp hclause
    exact ⟨place, (mem_collect_grantRouter hdefinable).mpr ⟨clause, hat, hgranted⟩,
      clause, hat, hpasses⟩
  · rintro ⟨place, hplace, clause, hat, hpasses⟩
    obtain ⟨granting, hgranting, hgranted⟩ := (mem_collect_grantRouter hdefinable).mp hplace
    rw [hat] at hgranting
    cases hgranting
    exact ⟨clause, List.mem_of_getElem? hat, hgranted, hpasses⟩

/--
**The rule, asked of one router.** A policy that can be defined allows a
query exactly when `collect` names a clause that does not exclude the
query. One router is asked, where a router for each clause asks one for
each.
-/
theorem allows_iff_collect (hdefinable : policy.Definable) :
    policy.Allows query ↔
      ∃ place ∈ ((policy.grantRouter order).collect query).flatten,
        ∃ clause, policy.clauses[place]? = some clause ∧ ¬ clause.2.Permits query := by
  rw [allows_iff_clauses]
  exact exists_clause_iff_collect hdefinable (passes := fun clause => ¬ clause.2.Permits query)

/--
**The entity check, asked of one router.** A policy that can be defined
allows an entity exactly when `collect` names, for the gathered query, a
clause that does not exclude it, with each pair whose key was left out
counted as met.
-/
theorem allowsEntity_iff_collect (hdefinable : policy.Definable) :
    policy.AllowsEntity message actor entity ↔
      ∃ place ∈ ((policy.grantRouter order).collect (gather message actor entity)).flatten,
        ∃ clause, policy.clauses[place]? = some clause ∧
          ¬ Permission.Permits (clause.2.map (answerable (gather message actor entity)))
            (gather message actor entity) := by
  rw [allowsEntity_iff_clauses]
  exact exists_clause_iff_collect hdefinable (passes := fun clause =>
    ¬ Permission.Permits (clause.2.map (answerable (gather message actor entity)))
      (gather message actor entity))

end Policy


/-! ## A stored policy, prepared once for every user -/

namespace StoredPattern

variable {pattern : StoredPattern} {user : Value}

/-- A stored pattern with no open key is filled to its pairs that hold a
value. -/
theorem fill_eq_closed (hclosed : pattern.openKeys = []) : pattern.fill user = pattern.closed := by
  induction pattern with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨key, stored⟩ := head
    cases stored with
    | value held =>
      show (key, held) :: fill user tail = (key, held) :: closed tail
      rw [ih hclosed]
    | actingUser => cases hclosed

/-- The pairs of a stored pattern that hold a value are pairs of the pattern
as it is filled, for any user. -/
theorem closed_sublist_fill : pattern.closed.Sublist (pattern.fill user) := by
  induction pattern with
  | nil => exact List.Sublist.slnil
  | cons head tail ih =>
    obtain ⟨key, stored⟩ := head
    cases stored with
    | value held => exact ih.cons_cons _
    | actingUser => exact ih.cons _

/--
**A filled pattern matches**, whoever the user is, where the pattern has no
open key or the user's id is not the text `*`: exactly when the pairs that
hold a value match, and each key that was left open has the user's id.
-/
theorem matches_fill_iff_of (hstar : pattern.openKeys ≠ [] → user ≠ star) {query : Query} :
    Matches (pattern.fill user) query ↔
      Matches pattern.closed query ∧ ∀ key ∈ pattern.openKeys, query key = some user := by
  by_cases hopen : pattern.openKeys = []
  · rw [fill_eq_closed hopen, hopen]
    exact ⟨fun hmatch => ⟨hmatch, fun _ hmem => nomatch hmem⟩, fun hboth => hboth.1⟩
  · exact matches_fill_iff (hstar hopen)

end StoredPattern

namespace StoredPolicy

variable {stored : StoredPolicy} {user : Value} {built : Policy}

/-- The granted patterns of a stored policy as a router holds them: the
pairs of each that hold a value, with the place of its clause and the keys
that it leaves open. -/
def grantedAt (stored : StoredPolicy) : List (Pattern × (Nat × List Key)) :=
  stored.zipIdx.flatMap fun clause =>
    clause.1.1.map fun pattern => (pattern.closed, (clause.2, pattern.openKeys))

/-- What is granted at a place, and with which open keys. -/
theorem mem_grantedAt {pairs : Pattern} {place : Nat} {opened : List Key} :
    (pairs, (place, opened)) ∈ stored.grantedAt ↔
      ∃ clause, stored[place]? = some clause ∧
        ∃ pattern ∈ clause.1, pattern.closed = pairs ∧ pattern.openKeys = opened := by
  unfold grantedAt
  constructor
  · intro hmem
    obtain ⟨entry, hentry, hin⟩ := List.mem_flatMap.mp hmem
    obtain ⟨granted, hgranted, hsame⟩ := List.mem_map.mp hin
    have hat := List.mem_zipIdx_iff_getElem?.mp hentry
    cases hsame
    exact ⟨entry.1, hat, granted, hgranted, rfl, rfl⟩
  · rintro ⟨clause, hat, pattern, hgranted, rfl, rfl⟩
    exact List.mem_flatMap.mpr ⟨(clause, place), List.mem_zipIdx_iff_getElem?.mpr hat,
      List.mem_map.mpr ⟨pattern, hgranted, rfl⟩⟩

/--
**The router that holds every pattern that a stored policy grants**, for
every user at once. It holds the pairs of each pattern that have a value.
The data of a pattern is a list: the place of each clause that grants it,
with the keys that the clause's pattern leaves open.
-/
def grantRouter (order : KeyOrder) (stored : StoredPolicy) : Router (List (Nat × List Key)) :=
  indexRouter order stored.grantedAt

/-- A stored pattern of a stored policy, filled, is a pattern of its
policy. -/
theorem fill_mem_patterns_policy {clause : StoredClause} {pattern : StoredPattern}
    (hclause : clause ∈ stored) (hmem : pattern ∈ clause.1 ∨ pattern ∈ clause.2) :
    pattern.fill user ∈ (stored.policy user).patterns := by
  rw [patterns_policy]
  exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨clause, hclause, List.mem_append.mpr hmem⟩)

/-- The pairs that hold a value, of a pattern that a stored policy grants,
are well keyed where the policy for some user can be defined. -/
theorem wellKeyed_grantedAt (hdefinable : (stored.policy user).Definable) :
    ∀ pair ∈ stored.grantedAt, keyed pair.1 = true ∧ (Pattern.keys pair.1).Nodup := by
  rintro ⟨pairs, place, opened⟩ hpair
  obtain ⟨clause, hat, pattern, hgranted, rfl, rfl⟩ := mem_grantedAt.mp hpair
  obtain ⟨hkeyed, hnodup⟩ := hdefinable.wellKeyed_patterns (pattern.fill user)
    (fill_mem_patterns_policy (List.mem_of_getElem? hat) (.inl hgranted))
  have hsub := StoredPattern.closed_sublist_fill (pattern := pattern) (user := user)
  exact ⟨keyed_iff.mpr fun pair hin => keyed_iff.mp hkeyed pair (hsub.subset hin),
    hnodup.sublist (hsub.map _)⟩

/--
**`collect` names the clauses that grant, for every user.** Where the
policy for a user can be defined, the clause at a place grants a query for
that user exactly when `collect` gives that place with open keys that each
have the user's id in the query. The user's id is not the text `*` where
the stored policy has an open value.
-/
theorem exists_collect_grantRouter_iff {order : KeyOrder}
    (hdefinable : (stored.policy user).Definable)
    (hstar : stored.hasOpen = true → user ≠ star) {place : Nat} :
    (∃ opened, (place, opened) ∈ ((stored.grantRouter order).collect query).flatten ∧
        ∀ key ∈ opened, query key = some user) ↔
      ∃ clause, stored[place]? = some clause ∧ (clause.fill user).1.Permits query := by
  have hfree : ∀ clause ∈ stored, ∀ pattern ∈ clause.1,
      pattern.openKeys ≠ [] → user ≠ star := by
    intro clause hclause pattern hgranted hopen
    apply hstar
    refine List.any_eq_true.mpr ⟨pattern, List.mem_flatMap.mpr
      ⟨clause, hclause, List.mem_append_left _ hgranted⟩, ?_⟩
    simpa using hopen
  unfold grantRouter
  constructor
  · rintro ⟨opened, hmem, hopen⟩
    obtain ⟨pair, hpair, hsame, hmatch⟩ :=
      (mem_collect_indexRouter (wellKeyed_grantedAt hdefinable)).mp hmem
    obtain ⟨pairs, found⟩ := pair
    cases hsame
    obtain ⟨clause, hat, pattern, hgranted, rfl, rfl⟩ := mem_grantedAt.mp hpair
    refine ⟨clause, hat, pattern.fill user, List.mem_map_of_mem hgranted, ?_⟩
    exact (StoredPattern.matches_fill_iff_of
      (hfree clause (List.mem_of_getElem? hat) pattern hgranted)).mpr ⟨hmatch, hopen⟩
  · rintro ⟨clause, hat, filled, hfilled, hmatch⟩
    obtain ⟨pattern, hgranted, rfl⟩ := List.mem_map.mp hfilled
    obtain ⟨hclosed, hopen⟩ := (StoredPattern.matches_fill_iff_of
      (hfree clause (List.mem_of_getElem? hat) pattern hgranted)).mp hmatch
    exact ⟨pattern.openKeys, (mem_collect_indexRouter (wellKeyed_grantedAt hdefinable)).mpr
      ⟨(pattern.closed, (place, pattern.openKeys)),
        mem_grantedAt.mpr ⟨clause, hat, pattern, hgranted, rfl, rfl⟩, rfl, hclosed⟩, hopen⟩

/-- Where the policy for a user can be defined, some clause, filled for the
user, grants a query and passes a test exactly when `collect` gives a place
whose open keys each have the user's id in the query, and the clause at
that place passes the test. The user's id is not the text `*` where the
stored policy has an open value. -/
theorem exists_clause_iff_collect {order : KeyOrder}
    (hdefinable : (stored.policy user).Definable)
    (hstar : stored.hasOpen = true → user ≠ star) {passes : StoredClause → Prop} :
    (∃ clause ∈ stored, (clause.fill user).1.Permits query ∧ passes clause) ↔
      ∃ place opened, (place, opened) ∈ ((stored.grantRouter order).collect query).flatten ∧
        (∀ key ∈ opened, query key = some user) ∧
          ∃ clause, stored[place]? = some clause ∧ passes clause := by
  constructor
  · rintro ⟨clause, hclause, hgranted, hpasses⟩
    obtain ⟨place, hat⟩ := List.mem_iff_getElem?.mp hclause
    obtain ⟨opened, hmem, hopen⟩ :=
      (exists_collect_grantRouter_iff hdefinable hstar).mpr ⟨clause, hat, hgranted⟩
    exact ⟨place, opened, hmem, hopen, clause, hat, hpasses⟩
  · rintro ⟨place, opened, hmem, hopen, clause, hat, hpasses⟩
    obtain ⟨granting, hgranting, hgranted⟩ :=
      (exists_collect_grantRouter_iff hdefinable hstar).mp ⟨opened, hmem, hopen⟩
    rw [hat] at hgranting
    cases hgranting
    exact ⟨clause, List.mem_of_getElem? hat, hgranted, hpasses⟩

/--
**What is built for a user, asked of the one router.** A stored policy is
prepared once, and serves every user it is built for. What is built for a
user allows a query exactly when `collect` gives a place whose open keys
each have the user's id in the query, and the clause at that place, filled
for the user, does not exclude the query.
-/
theorem allows_iff_collect_of_build {order : KeyOrder} (hbuilt : stored.build user = .ok built) :
    built.Allows query ↔
      ∃ place opened, (place, opened) ∈ ((stored.grantRouter order).collect query).flatten ∧
        (∀ key ∈ opened, query key = some user) ∧
          ∃ clause, stored[place]? = some clause ∧ ¬ (clause.fill user).2.Permits query := by
  obtain ⟨hstar, hdefinable, rfl⟩ := build_eq_ok_iff.mp hbuilt
  rw [allows_policy_iff]
  exact exists_clause_iff_collect hdefinable hstar
    (passes := fun clause => ¬ (clause.fill user).2.Permits query)

/--
**The entity check of what is built for a user, asked of the one router.**
As `allows_iff_collect_of_build`, for the gathered query, with each pair of
an exclusion whose key was left out counted as met.
-/
theorem allowsEntity_iff_collect_of_build {order : KeyOrder} {message actor entity : Query}
    (hbuilt : stored.build user = .ok built) :
    built.AllowsEntity message actor entity ↔
      ∃ place opened,
        (place, opened) ∈
          ((stored.grantRouter order).collect (gather message actor entity)).flatten ∧
        (∀ key ∈ opened, gather message actor entity key = some user) ∧
          ∃ clause, stored[place]? = some clause ∧
            ¬ Permission.Permits
              ((clause.fill user).2.map (answerable (gather message actor entity)))
              (gather message actor entity) := by
  obtain ⟨hstar, hdefinable, rfl⟩ := build_eq_ok_iff.mp hbuilt
  rw [allowsEntity_policy_iff]
  exact exists_clause_iff_collect hdefinable hstar (passes := fun clause =>
    ¬ Permission.Permits
      ((clause.fill user).2.map (answerable (gather message actor entity)))
      (gather message actor entity))

end StoredPolicy

end SenecaAccess
