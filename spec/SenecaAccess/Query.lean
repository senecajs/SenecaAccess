import Patrun

/-!
# Queries and matching

The patterns of SenecaAccess are patrun's patterns, and what is put to them
is a patrun query. Everything in this file is proved from patrun's
definition, imported as `Patrun`. Nothing here defines a pattern, a query or
what it is for a pattern to match: those are patrun's `Pattern`, `Query` and
`Matches`.

**A message as a query.** A Seneca message is put to a permission as a
`Query`: a function that gives each key a value or none. A key is a string.
A value (`Patrun.Value`) is a string, a number or a boolean, and it keeps
its type: a value is the same as another only when both have the same type
and are equal in it. The Lean calls a string value a text (`Value.text`).
patrun's own description of how its ports map onto its definition (the
section "How the ports map onto it" of patrun's `spec/README.md`, and the
reference page "What patterns and queries hold",
https://rjrodger.github.io/patrun/reference/values.html) says which
properties of an object give values. A key has a value when it is the
message's own property, enumerable or not, at the top level, and holds a
string, a number or a boolean. Nothing the object inherits gives a value.
So `{ id: 7 }` gives `id` the number `7`, which is not the string `"7"`,
and `{ ok: true }` gives `ok` the boolean `true`, which is not the string
`"true"`. Any other value, such as `null`, `NaN`, an infinity, an object or
an array, is no value: the key has none in the query. Nested properties are
not seen. The facts gathered for an entity (see the module
`SenecaAccess.Entity`) are put to a permission in the same way. What a
policy is asked about is the query gathered from the message and those
facts, and not the message alone (see the modules `SenecaAccess.Entity`
and `SenecaAccess.Message`).

patrun 10.0.0 reads a number or a boolean as the string it converts to, as
each earlier release of the npm package that `docs/models.md` names does,
so there `7` and `"7"` are one value. The definition this file imports
keeps them apart, as patrun does from 11.0.0 on npm and from 0.6.0 of the
Go module.

**Matching.** A pattern is a list of key/value pairs, and it matches a
query when the query has a value for the key of every pair, and that value
is the pair's, unless the pair's value is the star `*` (`Patrun.star`). The
star is the string `*`, and a pair with it asks only that the query has a
value for the key, of any type. Keys of the query that the pattern does not
name make no difference. Whether a pattern matches a query can be computed
(patrun's `isMatch` and `isMatch_iff`).

**Any list, and the pattern a router holds.** `Matches` gives every list of
pairs a meaning. A list that gives one key two different exact values asks
for both, and so matches no query. A pattern as a router holds it is canonical
(`Pattern.Canonical`): it gives each key once, in the router's key order,
and has no empty key. A router stores the canonical form of the pairs it is
given (`canon`), in which a key given twice keeps the value given last. An
object cannot give a key twice. For a list that gives each key once the
canonical form matches the same queries (`matches_canon_iff`), which is what
lets a well keyed permission (`Permission.WellKeyed`) be held in a router
(`Permission.find_toRouter_isSome_iff`, in `SenecaAccess.Found`).

**Asking for less matches more.** This is patrun's `Matches.of_contains`. A
query that matches a pattern also matches every pattern which that pattern
contains (`Pattern.Contains`): every pattern each of whose pairs the first
has, where for a pair with the star it is enough that the first has the key.

The examples write a finite query with patrun's `queryOf`, from its pairs.
A key listed twice there takes its first value, while a pattern's canonical
form keeps the value given last. The examples list each key once.
-/

namespace SenecaAccess

open Patrun

/--
`Within part whole` says that every value of `part` is a value of `whole`,
at the same key. `whole` may have values for further keys besides.
-/
def Within (part whole : Query) : Prop :=
  ∀ (key : Key) (value : Value), part key = some value → whole key = some value

variable {part middle whole query wider other : Query}
variable {pattern reordered : Pattern} {key : Key} {value : Value}

/-- Every query is within itself. -/
theorem Within.refl (query : Query) : Within query query :=
  fun _ _ hget => hget

/-- Being within is transitive. -/
theorem Within.trans (hfirst : Within part middle) (hsecond : Within middle whole) :
    Within part whole :=
  fun key value hget => hsecond key value (hfirst key value hget)

/--
Two queries that are each within the other are the same query. A query is
nothing more than the value it gives each key.
-/
theorem Within.antisymm (hfirst : Within part whole) (hsecond : Within whole part) :
    part = whole := by
  funext key
  cases hpart : part key with
  | some value => exact (hfirst key value hpart).symm
  | none =>
    cases hwhole : whole key with
    | none => rfl
    | some value =>
      rw [hsecond key value hwhole] at hpart
      cases hpart

/-- The empty pair list gives the empty query. -/
@[simp] theorem queryOf_nil (key : Key) : queryOf [] key = none := rfl

/-- Looking up a key in `queryOf ((k, v) :: rest)`. -/
@[simp] theorem queryOf_cons (k : Key) (v : Value) (rest : List (Key × Value)) (key : Key) :
    queryOf ((k, v) :: rest) key = if key = k then some v else queryOf rest key := by
  by_cases h : key = k
  · simp [queryOf, h]
  · simp [queryOf, List.lookup_cons, h, beq_eq_false_iff_ne.mpr h]

/-- Looking up a key in a single-pair query. -/
@[simp] theorem queryOf_singleton (k : Key) (v : Value) (key : Key) :
    queryOf [(k, v)] key = if key = k then some v else none := by
  simp

/-- The query with no values, `queryOf []`, is within every query. -/
theorem queryOf_nil_within (whole : Query) : Within (queryOf []) whole :=
  fun _ _ hget => nomatch hget

/-- The empty pattern asks for nothing, so it matches every query. -/
@[simp] theorem matches_nil (query : Query) : Matches [] query :=
  fun _ hpair => nomatch hpair

/--
Extra values are ignored. If a pattern matches a query, it matches every
query that the first is within.
-/
theorem matches_of_within (hmatch : Matches pattern query) (hmore : Within query wider) :
    Matches pattern wider := by
  intro pair hpair
  obtain ⟨found, hfound, hvalue⟩ := hmatch pair hpair
  exact ⟨found, hmore pair.1 found hfound, hvalue⟩

/--
A pattern looks only at its own keys. Two queries that give the same value,
or none, at every key of the pattern are matched alike, however they
differ elsewhere.
-/
theorem matches_congr (hagree : ∀ key ∈ pattern.keys, query key = other key) :
    Matches pattern query ↔ Matches pattern other := by
  constructor
  · intro hmatch pair hpair
    rw [← hagree pair.1 (List.mem_map_of_mem hpair)]
    exact hmatch pair hpair
  · intro hmatch pair hpair
    rw [hagree pair.1 (List.mem_map_of_mem hpair)]
    exact hmatch pair hpair

/--
The order of a pattern's pairs, and any pair written twice, make no
difference. Two patterns with the same pairs match the same queries.
-/
theorem matches_congr_pairs (hsame : ∀ pair, pair ∈ pattern ↔ pair ∈ reordered) :
    Matches pattern query ↔ Matches reordered query :=
  ⟨fun hmatch pair hpair => hmatch pair ((hsame pair).mpr hpair),
   fun hmatch pair hpair => hmatch pair ((hsame pair).mp hpair)⟩

/--
A pattern of one pair matches a query exactly when the query has a value
for the pair's key, and that value is the pair's or the pair's is the star.
-/
@[simp] theorem matches_pair_iff :
    Matches [(key, value)] query ↔
      ∃ found, query key = some found ∧ (value = star ∨ value = found) :=
  ⟨fun h => h (key, value) (List.mem_singleton_self _),
   fun h _ hpair => (List.mem_singleton.mp hpair) ▸ h⟩

/--
**The star asks for presence.** The pattern of one pair with the star
matches a query exactly when the query has a value for the key, whatever
that value is.
-/
@[simp] theorem matches_star_iff :
    Matches [(key, star)] query ↔ ∃ found, query key = some found := by
  rw [matches_pair_iff]
  exact ⟨fun ⟨found, hfound, _⟩ => ⟨found, hfound⟩,
    fun ⟨found, hfound⟩ => ⟨found, hfound, .inl rfl⟩⟩

/--
**An exact value asks for that value.** The pattern of one pair whose value
is not the star matches a query exactly when the query has that value for
the key.
-/
theorem matches_single_iff (hvalue : value ≠ star) :
    Matches [(key, value)] query ↔ query key = some value := by
  rw [matches_pair_iff]
  constructor
  · intro ⟨found, hfound, hor⟩
    rcases hor with hstar | hsame
    · exact absurd hstar hvalue
    · rw [hsame]
      exact hfound
  · intro hget
    exact ⟨value, hget, .inr rfl⟩

/-! ## The pattern a router stores -/

/-- Inserting a pair keeps it: the pair is in the pattern it is inserted into. -/
private theorem mem_insertPair_self (order : KeyOrder) (pair : Key × Value)
    (pattern : Pattern) :
    pair ∈ insertPair order pair pattern := by
  induction pattern with
  | nil => exact List.mem_singleton_self _
  | cons first rest ih =>
    unfold insertPair
    split
    · exact List.mem_cons_self
    · split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ih

/-- Inserting a pair keeps every pair of another key. -/
private theorem mem_insertPair_of_ne {order : KeyOrder} {pair other : Key × Value}
    {pattern : Pattern}
    (hmem : other ∈ pattern) (hkey : other.1 ≠ pair.1) :
    other ∈ insertPair order pair pattern := by
  induction pattern with
  | nil => cases hmem
  | cons first rest ih =>
    unfold insertPair
    split
    · exact List.mem_cons_of_mem _ hmem
    · split
      · rename_i hsame
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact absurd hsame.symm hkey
        · exact List.mem_cons_of_mem _ hrest
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest)

/-- Every pair of a pattern built by inserting pairs in turn is one of the
pairs inserted or one of the pattern it started from. -/
private theorem mem_of_mem_foldl_insertPair {order : KeyOrder} {pair : Key × Value} :
    ∀ {pairs : List (Key × Value)} {start : Pattern},
      pair ∈ pairs.foldl (fun pattern kv => insertPair order kv pattern) start →
        pair ∈ start ∨ pair ∈ pairs
  | [], _, hmem => .inl hmem
  | kv :: rest, start, hmem => by
    rcases mem_of_mem_foldl_insertPair (pairs := rest) hmem with hstart | hrest
    · rcases mem_insertPair hstart with rfl | hstart
      · exact .inr List.mem_cons_self
      · exact .inl hstart
    · exact .inr (List.mem_cons_of_mem _ hrest)

/-- Inserting pairs in turn keeps every pair of the starting pattern whose
key none of them gives. -/
private theorem mem_foldl_insertPair_of_mem_start {order : KeyOrder} {pair : Key × Value} :
    ∀ {pairs : List (Key × Value)} {start : Pattern}, pair ∈ start →
      pair.1 ∉ Pattern.keys pairs →
        pair ∈ pairs.foldl (fun pattern kv => insertPair order kv pattern) start
  | [], _, hmem, _ => hmem
  | kv :: rest, _, hmem, hkey => by
    simp only [Pattern.keys, List.map_cons, List.mem_cons, not_or] at hkey
    exact mem_foldl_insertPair_of_mem_start (pairs := rest)
      (mem_insertPair_of_ne hmem hkey.1) hkey.2

/-- Inserting pairs that give each key once keeps every one of them. -/
private theorem mem_foldl_insertPair_of_mem {order : KeyOrder} {pair : Key × Value} :
    ∀ {pairs : List (Key × Value)} {start : Pattern}, (Pattern.keys pairs).Nodup →
      pair ∈ pairs → pair ∈ pairs.foldl (fun pattern kv => insertPair order kv pattern) start
  | [], _, _, hmem => nomatch hmem
  | kv :: rest, start, hnodup, hmem => by
    simp only [Pattern.keys, List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact mem_foldl_insertPair_of_mem_start (pairs := rest)
        (mem_insertPair_self order pair start) hnodup.1
    · exact mem_foldl_insertPair_of_mem (pairs := rest) hnodup.2 hrest

/-- Every pair of the canonical form of some pairs is one of those pairs. -/
theorem mem_of_mem_canon {order : KeyOrder} {pairs : List (Key × Value)} {pair : Key × Value}
    (hmem : pair ∈ canon order pairs) : pair ∈ pairs :=
  (mem_of_mem_foldl_insertPair hmem).elim (fun hnil => nomatch hnil) id

/-- When some pairs give each key once, every one of them is a pair of their
canonical form. -/
theorem mem_canon_of_mem {order : KeyOrder} {pairs : List (Key × Value)} {pair : Key × Value}
    (hnodup : (Pattern.keys pairs).Nodup) (hmem : pair ∈ pairs) : pair ∈ canon order pairs :=
  mem_foldl_insertPair_of_mem hnodup hmem

/--
A query that matches some pairs matches the pattern a router stores for
them, their canonical form, in every key order. The canonical form has only
pairs that were given.
-/
theorem matches_canon_of_matches {order : KeyOrder} {pairs : List (Key × Value)}
    (hmatch : Matches pairs query) : Matches (canon order pairs) query :=
  fun pair hpair => hmatch pair (mem_of_mem_canon hpair)

/--
**The stored form matches the same queries.** A router stores a pattern in
canonical form (`canon`). For a pattern that gives each key once, as an
object does, the stored form matches exactly the queries the pattern
matches, in every key order.
-/
theorem matches_canon_iff {order : KeyOrder} {pairs : List (Key × Value)}
    (hnodup : (Pattern.keys pairs).Nodup) :
    Matches (canon order pairs) query ↔ Matches pairs query :=
  ⟨fun hmatch pair hpair => hmatch pair (mem_canon_of_mem hnodup hpair),
   matches_canon_of_matches⟩

end SenecaAccess
