import SenecaAccess.Permission

/-!
# The found value

In patrun a pattern holds data, and finding a pattern hands that data back.
A set of patterns that hold data is a patrun `Router`, each of its entries
(`Entry`) a pattern and its data, for example a note of where a permission
came from. The found value for a query is what the router's `find`
answers: by patrun's `Router.find_spec`, for a valid router that is the
answer of patrun's definition, `Find`. Every router made by `Router.empty`
and `Router.add` is valid (`Router.empty_valid`, `Router.add_valid`), so a
theorem here that asks for a valid router holds of every router built that
way. This file adds what the access rule needs, both ways between
permissions and routers:

* **From a router to a permission.** The patterns of a router, with their
  data set aside, are a permission (`Permission.ofRouter`), and something is
  found exactly when that permission permits the query
  (`find_isSome_iff`). So the found value never changes the yes or no
  answer.
* **From a permission to a router.** A permission can be held in a patrun
  router, with any key order (`Permission.toRouter`), when it is well keyed
  (`Permission.WellKeyed`): each of its patterns gives each key once, as an
  object's properties do, and has no empty key, which patrun's `add`
  refuses. The router stores each pattern in canonical form
  (`matches_canon_iff`), and finds something exactly when the permission
  permits the query (`Permission.find_toRouter_isSome_iff`).

Which pattern is found is patrun's to say, and patrun proves it:

* `Find` is what `find` answers: the data of the matching pattern that
  comes before every other matching pattern, in the order `Before`.
* `Before`: more pairs come first, and a pair with the star counts as a
  pair. Between patterns with as many pairs, the first pair at which they
  have different keys, or one an exact value and the other the star,
  decides (`Pattern.rank`): the pattern whose key there comes first in the
  router's key order is first, and with the same key there, the one with
  the exact value. Two exact values of one key are not told apart, and no
  two patterns that match one query have them.
* `Before.of_key_lt`: of two patterns with as many pairs that begin with the
  same pairs, the one whose next key comes first in the router's key order
  comes first.
* `Before.of_exact_star`: of two such patterns with the same next key, the
  one with an exact value for it comes before the one with the star.
* `Before.of_contains`: a pattern comes before every other pattern that it
  contains, so of two patterns that both match, the narrower comes first,
  whatever the key order.
* `Before.total`: two different patterns that match the same query are never
  level, so no tie is left for the order of adding to break.
* `Find.unique`: the found value is one answer, not a choice among several.
* `Router.find_spec`: the router's `find` gives the answer the definition
  gives.
* `Router.find_eq_of_table_eq`: two valid routers with the same key order
  that hold the same patterns with the same data find the same value, in
  whatever order the patterns were added.
* `Router.get_add_same` and `Router.get_add_other`: a pattern holds the data
  added to it last, whatever is added to other patterns. When two sources
  grant the same pattern, only the data added last is kept.
* `Router.get_remove_same`: a pattern that is removed (`Router.remove`)
  holds nothing.
* `Remove` is what `remove` answers in patrun's ports: whether the pattern
  held data. `Router.held` computes it (`Router.held_spec`), and for a
  pattern that was removed it answers that the pattern held none
  (`Router.held_remove`). Each of these three asks, as
  `Router.get_add_same` does, for pairs that can make a pattern: none has
  the empty string as its key (`keyed`).

The found value is one pattern's data. Every pattern that matches is
patrun's to give as well:

* `Matching` is what `matches` answers: every matching pattern that holds
  data, with its data, each once, in the order `Before`. So when the data
  is a note of where a permission came from, the note of every pattern
  that matches can be read, and not only that of the one that is found.
* `Matching.unique`: `matches` has one answer.
* `Router.matches_spec`: a valid router's `matches` gives the answer the
  definition gives.
* `Router.find_eq_matches_head`: for a valid router, the found value is
  the data of the first entry that `matches` answers, or nothing when
  `matches` answers none.
* `Router.matches_perm_collect`: for any router, the data that `matches`
  answers are those that `Router.collect` answers. `collect` gives the
  data alone, in an order of its own.

The found value is not used to refuse. A refusal carried as data would
depend on which pattern is found. An exclusion is a set of patterns in the
policy instead, and its answer does not depend on which pattern is found.
-/

namespace SenecaAccess

open Patrun

/--
The permission a router amounts to once its data is set aside: the
patterns of its entries.
-/
def Permission.ofRouter {α : Type} (router : Router α) : Permission :=
  router.entries.map (·.1)

variable {α : Type} {router : Router α} {query : Query} {data : α}

/--
What is found is the data of a pattern of the router that matches the
query.
-/
theorem exists_entry_of_find (hvalid : router.Valid) (hfound : router.find query = some data) :
    ∃ pattern, (pattern, data) ∈ router.entries ∧ Matches pattern query := by
  have hspec := Router.find_spec hvalid query
  rw [hfound] at hspec
  obtain ⟨pattern, ⟨_, htable, hmatch⟩, _⟩ := hspec
  exact ⟨pattern, lookup_mem htable, hmatch⟩

/--
Nothing is found exactly when no pattern of the router matches the query.
-/
theorem find_eq_none_iff (hvalid : router.Valid) :
    router.find query = none ↔
      ∀ pattern ∈ Permission.ofRouter router, ¬ Matches pattern query := by
  have hspec := Router.find_spec hvalid query
  constructor
  · intro hnone pattern hmem hmatch
    rw [hnone] at hspec
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hmem
    exact hspec entry.1 entry.2 ⟨hvalid.1 entry hentry, lookup_of_mem hvalid.2 hentry, hmatch⟩
  · intro hnone
    cases hfound : router.find query with
    | none => rfl
    | some data =>
      obtain ⟨pattern, hentry, hmatch⟩ := exists_entry_of_find hvalid hfound
      exact absurd hmatch (hnone pattern (List.mem_map.mpr ⟨(pattern, data), hentry, rfl⟩))

/--
**The found value never changes the answer.** For a valid router, something
is found for a query exactly when the router's patterns, taken as a
permission, permit the query. Every router made by `Router.empty` and
`Router.add` is valid (`Router.empty_valid`, `Router.add_valid`).
-/
theorem find_isSome_iff (hvalid : router.Valid) :
    (router.find query).isSome ↔ (Permission.ofRouter router).Permits query := by
  constructor
  · intro hsome
    cases hfound : router.find query with
    | none => rw [hfound] at hsome; cases hsome
    | some data =>
      obtain ⟨pattern, hentry, hmatch⟩ := exists_entry_of_find hvalid hfound
      exact ⟨pattern, List.mem_map.mpr ⟨(pattern, data), hentry, rfl⟩, hmatch⟩
  · intro ⟨pattern, hmem, hmatch⟩
    cases hfound : router.find query with
    | some _ => rfl
    | none => exact absurd hmatch ((find_eq_none_iff hvalid).mp hfound pattern hmem)

/--
Adding a pattern with data to a router adds exactly the queries that
pattern matches to what the router's patterns permit, when the pattern can
be added (`keyed`) and gives each key once. Any data the pattern held
before is replaced, and the pattern stays.
-/
theorem permits_ofRouter_add_iff {pairs : List (Key × Value)} (hkeyed : keyed pairs = true)
    (hnodup : (Pattern.keys pairs).Nodup) :
    (Permission.ofRouter (router.add pairs (some data))).Permits query ↔
      (Permission.ofRouter router).Permits query ∨ Matches pairs query := by
  simp only [Permission.ofRouter, Router.add, hkeyed, ↓reduceIte, Option.toList_some,
    List.map_cons, List.map_nil, List.map_append, Permission.Permits, List.mem_append,
    List.mem_map, List.mem_filter, List.mem_singleton]
  constructor
  · rintro ⟨pattern, hmem, hmatch⟩
    rcases hmem with ⟨entry, ⟨hentry, _⟩, rfl⟩ | rfl
    · exact .inl ⟨entry.1, ⟨entry, hentry, rfl⟩, hmatch⟩
    · exact .inr ((matches_canon_iff hnodup).mp hmatch)
  · rintro (⟨pattern, ⟨entry, hentry, rfl⟩, hmatch⟩ | hmatch)
    · by_cases hsame : entry.1 = canon router.order pairs
      · exact ⟨entry.1, .inr hsame, hmatch⟩
      · exact ⟨entry.1, .inl ⟨entry, ⟨hentry, by simpa using hsame⟩, rfl⟩, hmatch⟩
    · exact ⟨canon router.order pairs, .inr rfl, matches_canon_of_matches hmatch⟩

/--
A permission is well keyed when each of its patterns gives each key once, as
an object's properties do, and has no empty key, which patrun's `add`
refuses (`keyed`). A router then stores each pattern with exactly the pairs
it was given.
-/
def Permission.WellKeyed (permission : Permission) : Prop :=
  ∀ pattern ∈ permission, keyed pattern = true ∧ (Pattern.keys pattern).Nodup

/-- Whether a permission is well keyed can be computed. -/
instance Permission.decidableWellKeyed (permission : Permission) :
    Decidable permission.WellKeyed :=
  inferInstanceAs
    (Decidable (∀ pattern ∈ permission, keyed pattern = true ∧ (Pattern.keys pattern).Nodup))

/--
The router that holds a permission: each of its patterns added in turn,
with the data `()`, to a router with the given key order and no patterns.
-/
def Permission.toRouter (order : KeyOrder) (permission : Permission) : Router Unit :=
  permission.foldl (fun router pattern => router.add pattern (some ())) (Router.empty order)

/-- Adding patterns in turn to a valid router leaves it valid. -/
private theorem valid_foldl_add :
    ∀ (patterns : List Pattern) {start : Router Unit}, start.Valid →
      (patterns.foldl (fun router pattern => router.add pattern (some ())) start).Valid
  | [], _, hvalid => hvalid
  | pattern :: rest, _, hvalid => valid_foldl_add rest (Router.add_valid hvalid pattern (some ()))

/-- The router that holds a permission is valid, for every key order and
every permission. -/
theorem Permission.toRouter_valid (order : KeyOrder) (permission : Permission) :
    (permission.toRouter order).Valid :=
  valid_foldl_add permission (Router.empty_valid order)

/-- Adding the patterns of a permission in turn to a router adds exactly what
the permission permits, when the permission is well keyed. -/
private theorem permits_ofRouter_foldl_add_iff :
    ∀ {permission : Permission} {start : Router Unit},
      permission.WellKeyed →
      ((Permission.ofRouter
          (permission.foldl (fun router pattern => router.add pattern (some ())) start)).Permits
          query ↔
        (Permission.ofRouter start).Permits query ∨ permission.Permits query)
  | [], _, _ => ⟨.inl, fun h => h.elim id fun hnil => absurd hnil Permission.not_permits_nil⟩
  | pattern :: rest, start, hwell => by
    have hpattern := hwell pattern List.mem_cons_self
    rw [List.foldl_cons,
      permits_ofRouter_foldl_add_iff fun other hmem => hwell other (List.mem_cons_of_mem _ hmem),
      permits_ofRouter_add_iff hpattern.1 hpattern.2, Permission.permits_cons, or_assoc]

/--
The patterns of the router that holds a permission permit exactly what the
permission permits, when the permission is well keyed.
-/
theorem Permission.permits_ofRouter_toRouter_iff {order : KeyOrder} {permission : Permission}
    (hwell : permission.WellKeyed) :
    (Permission.ofRouter (permission.toRouter order)).Permits query ↔ permission.Permits query :=
  (permits_ofRouter_foldl_add_iff hwell).trans
    ⟨fun h => h.elim (fun hnil => absurd hnil Permission.not_permits_nil) id, .inr⟩

/--
**A permission can be held in a patrun router.** With any key order, the
router that holds a permission finds something for a query exactly when the
permission permits the query, when the permission is well keyed: each of
its patterns gives each key once, as an object's properties do, and has no
empty key, which patrun's `add` refuses. This is the statement an
implementation that keeps its permissions in a patrun router relies on.
-/
theorem Permission.find_toRouter_isSome_iff {order : KeyOrder} {permission : Permission}
    (hwell : permission.WellKeyed) :
    ((permission.toRouter order).find query).isSome ↔ permission.Permits query :=
  (find_isSome_iff (Permission.toRouter_valid order permission)).trans
    (Permission.permits_ofRouter_toRouter_iff hwell)

end SenecaAccess
