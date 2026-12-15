import SenecaAccess.Key

/-!
# Two patterns as one

A policy that is defined gives each key once in each of its patterns
(`Policy.KeyedOnce`, `Policy.define`). Two patterns put end to end say what
both match (`matches_append`), but where the two name one key the result
gives that key twice, and a policy that holds it is refused.

`joinPattern` puts the pairs of the second pattern with the first, one at a
time, and adds no key that is named already. So the one pattern gives each
key once where the first pattern does. For a first pattern that gives each
key once:

* Where one pattern asks a key for a value and the other asks the same key
  with the star, the value is kept: a value is there, and it is that one.
* Where both ask a key for the same value, or both with the star, the pair
  is kept once.
* Where the two ask one key for two different values, neither of them the
  star, no query matches both. Nothing is given, and there is no pattern to
  keep.

A first pattern that gives a key twice keeps it twice (`keys_joinPattern`).
So one that by itself asks a key for two different values, neither of them
the star, can still give a pattern, which no query matches.

What is given matches exactly the queries that both patterns match
(`matches_joinPattern_iff`), whatever either repeats. It gives each key
once where the first pattern does, whatever the second repeats
(`nodup_keys_joinPattern`). Its keys begin with the keys of the first
pattern, in their order (`keys_joinPattern`), and it names no key that the
two do not name (`keys_joinPattern_subset`).

`Permission.both` and `Policy.both` are built on it, in
`SenecaAccess.Both`.
-/

namespace SenecaAccess

open Patrun

variable {pattern joined left right : Pattern} {pair : Key × Value} {query : Query}

/-- Two patterns put end to end match a query exactly when each of them
matches it. -/
theorem matches_append {first second : Pattern} :
    Matches (first ++ second) query ↔ Matches first query ∧ Matches second query := by
  constructor
  · intro h
    exact ⟨fun pair hmem => h pair (List.mem_append.mpr (.inl hmem)),
      fun pair hmem => h pair (List.mem_append.mpr (.inr hmem))⟩
  · intro ⟨hfirst, hsecond⟩ pair hmem
    exact (List.mem_append.mp hmem).elim (hfirst pair) (hsecond pair)

/-- A pattern with one more pair in front matches a query exactly when the
pair matches it and the rest does. -/
theorem matches_cons_iff {rest : Pattern} :
    Matches (pair :: rest) query ↔ Matches [pair] query ∧ Matches rest query :=
  matches_append (first := [pair])

/-- A pattern that matches a query names only keys that the query has a
value for. -/
theorem exists_of_matches_of_mem_keys {key : Key} (hmatch : Matches pattern query)
    (hkey : key ∈ Pattern.keys pattern) : ∃ found, query key = some found := by
  obtain ⟨held, hheld, rfl⟩ := List.mem_map.mp hkey
  obtain ⟨found, hfound, _⟩ := hmatch held hheld
  exact ⟨found, hfound⟩

/--
**A pattern and one more pair, with no key added that the pattern names.**

* Where the pattern does not name the pair's key, the pair is added at the
  end.
* Where it does, a pair with the star changes nothing: it asks only that
  the key has a value, and the pattern asks that already.
* Where it does, a pair with a value takes the place of each pair of the
  pattern on its key, where each of those has the star or the same value.
  Where one of them has another value, no query matches both, and nothing
  is given.
-/
def joinPair (pattern : Pattern) (pair : Key × Value) : Option Pattern :=
  if pair.1 ∈ Pattern.keys pattern then
    if pair.2 = star then some pattern
    else if pattern.all (fun held => held.1 != pair.1 || held.2 == star || held.2 == pair.2) then
      some (pattern.map fun held => if held.1 = pair.1 then pair else held)
    else none
  else some (pattern ++ [pair])

/--
**A pattern and one more pair match what both match.** Some pattern is
given, and it matches the query, exactly when the pattern matches the query
and the pair does.
-/
theorem matches_joinPair_iff :
    (∃ joined, joinPair pattern pair = some joined ∧ Matches joined query) ↔
      Matches pattern query ∧ Matches [pair] query := by
  unfold joinPair
  split
  · rename_i hkey
    split
    · rename_i hstar
      constructor
      · rintro ⟨joined, hsome, hmatch⟩
        cases hsome
        obtain ⟨found, hfound⟩ := exists_of_matches_of_mem_keys hmatch hkey
        exact ⟨hmatch, matches_pair_iff.mpr ⟨found, hfound, .inl hstar⟩⟩
      · rintro ⟨hmatch, _⟩
        exact ⟨pattern, rfl, hmatch⟩
    · rename_i hstar
      split
      · rename_i hall
        have hall' :
            ∀ held ∈ pattern, held.1 ≠ pair.1 ∨ held.2 = star ∨ held.2 = pair.2 := by
          intro held hheld
          have h := List.all_eq_true.mp hall held hheld
          simpa [or_assoc] using h
        constructor
        · rintro ⟨joined, hsome, hmatch⟩
          cases hsome
          obtain ⟨first, hfirst, hfirstKey⟩ := List.mem_map.mp hkey
          have hpair : Matches [pair] query := by
            intro found hfound
            rw [List.mem_singleton.mp hfound]
            exact hmatch pair (List.mem_map.mpr ⟨first, hfirst, by simp [hfirstKey]⟩)
          refine ⟨fun held hheld => ?_, hpair⟩
          by_cases hsame : held.1 = pair.1
          · obtain ⟨found, hfound, hor⟩ := matches_pair_iff.mp hpair
            have hvalue : pair.2 = found := hor.resolve_left hstar
            refine ⟨found, hsame ▸ hfound, ?_⟩
            rcases hall' held hheld with hne | hheldStar | hheldSame
            · exact absurd hsame hne
            · exact .inl hheldStar
            · exact .inr (hheldSame.trans hvalue)
          · exact hmatch held (List.mem_map.mpr ⟨held, hheld, by simp [hsame]⟩)
        · rintro ⟨hmatch, hpair⟩
          refine ⟨_, rfl, fun found hfound => ?_⟩
          obtain ⟨held, hheld, rfl⟩ := List.mem_map.mp hfound
          by_cases hsame : held.1 = pair.1
          · simpa [hsame] using hpair pair (List.mem_singleton_self _)
          · simpa [hsame] using hmatch held hheld
      · rename_i hall
        constructor
        · rintro ⟨joined, hsome, _⟩
          cases hsome
        · rintro ⟨hmatch, hpair⟩
          exfalso
          apply hall
          refine List.all_eq_true.mpr fun held hheld => ?_
          by_cases hsame : held.1 = pair.1
          · obtain ⟨found, hfound, hor⟩ := matches_pair_iff.mp hpair
            have hvalue : pair.2 = found := hor.resolve_left hstar
            obtain ⟨other, hother, hheldOr⟩ := hmatch held hheld
            rw [hsame, hfound] at hother
            cases hother
            rcases hheldOr with hheldStar | hheldSame
            · simp [hheldStar]
            · simp [hheldSame, hvalue]
          · simp [hsame]
  · constructor
    · rintro ⟨joined, hsome, hmatch⟩
      cases hsome
      exact matches_append.mp hmatch
    · rintro hboth
      exact ⟨_, rfl, matches_append.mpr hboth⟩

/--
The keys of a pattern and one more pair are the pattern's keys, in their
order, with the pair's key at the end where the pattern did not name it.
-/
theorem keys_joinPair (hsome : joinPair pattern pair = some joined) :
    Pattern.keys joined =
      if pair.1 ∈ Pattern.keys pattern then Pattern.keys pattern
      else Pattern.keys pattern ++ [pair.1] := by
  unfold joinPair at hsome
  split at hsome
  · rename_i hkey
    simp only [hkey, ↓reduceIte]
    split at hsome
    · cases hsome
      rfl
    · split at hsome
      · cases hsome
        simp only [Pattern.keys, List.map_map]
        refine List.map_congr_left fun held _ => ?_
        by_cases hsame : held.1 = pair.1
        · simp [hsame]
        · simp [hsame]
      · cases hsome
  · rename_i hkey
    simp only [hkey, ↓reduceIte]
    cases hsome
    simp [Pattern.keys]

/-- A pattern and one more pair name the pattern's keys and the pair's, and
no other. -/
theorem keys_joinPair_subset (hsome : joinPair pattern pair = some joined) :
    ∀ key ∈ Pattern.keys joined, key ∈ Pattern.keys pattern ∨ key = pair.1 := by
  intro key hkey
  rw [keys_joinPair hsome] at hkey
  split at hkey
  · exact .inl hkey
  · simpa using hkey

/-- **A pattern that gives each key once still does with one more pair.** -/
theorem nodup_keys_joinPair (hnodup : (Pattern.keys pattern).Nodup)
    (hsome : joinPair pattern pair = some joined) : (Pattern.keys joined).Nodup := by
  rw [keys_joinPair hsome]
  split
  · exact hnodup
  · rename_i hkey
    refine List.nodup_append.mpr ⟨hnodup, List.pairwise_singleton _ _, ?_⟩
    intro key hin other hother
    rw [List.mem_singleton.mp hother]
    rintro rfl
    exact hkey hin

/--
**Two patterns as one.** The pairs of the second are put with the first one
at a time (`joinPair`), so the one pattern gives each key once where the
first does (`nodup_keys_joinPattern`). Nothing is given where a pair of the
second asks a key for one value, and the pattern that it is put with asks
that key for another.
-/
def joinPattern (left : Pattern) : Pattern → Option Pattern
  | [] => some left
  | pair :: rest => (joinPair left pair).bind fun joined => joinPattern joined rest

/--
**Two patterns as one match what both match.** Some pattern is given, and
it matches the query, exactly when each of the two patterns matches the
query. So where nothing is given, no query matches both.
-/
theorem matches_joinPattern_iff :
    (∃ joined, joinPattern left right = some joined ∧ Matches joined query) ↔
      Matches left query ∧ Matches right query := by
  induction right generalizing left with
  | nil =>
    constructor
    · rintro ⟨joined, hsome, hmatch⟩
      cases hsome
      exact ⟨hmatch, matches_nil query⟩
    · rintro ⟨hmatch, _⟩
      exact ⟨left, rfl, hmatch⟩
  | cons pair rest ih =>
    constructor
    · rintro ⟨joined, hsome, hmatch⟩
      obtain ⟨first, hfirst, hrest⟩ := Option.bind_eq_some_iff.mp hsome
      obtain ⟨hfirstMatch, hrestMatch⟩ := ih.mp ⟨joined, hrest, hmatch⟩
      obtain ⟨hleft, hpair⟩ := matches_joinPair_iff.mp ⟨first, hfirst, hfirstMatch⟩
      exact ⟨hleft, matches_cons_iff.mpr ⟨hpair, hrestMatch⟩⟩
    · rintro ⟨hleft, hright⟩
      obtain ⟨hpair, hrest⟩ := matches_cons_iff.mp hright
      obtain ⟨first, hfirst, hfirstMatch⟩ := matches_joinPair_iff.mpr ⟨hleft, hpair⟩
      obtain ⟨joined, hsome, hmatch⟩ := ih.mpr ⟨hfirstMatch, hrest⟩
      exact ⟨joined, Option.bind_eq_some_iff.mpr ⟨first, hfirst, hsome⟩, hmatch⟩

/-- Where nothing is given, no query matches both patterns. -/
theorem not_matches_of_joinPattern_eq_none (hnone : joinPattern left right = none) :
    ¬ (Matches left query ∧ Matches right query) := by
  intro hboth
  obtain ⟨joined, hsome, _⟩ := matches_joinPattern_iff.mpr hboth
  rw [hnone] at hsome
  cases hsome

/--
**Two patterns as one give each key once where the first does.** The second
may give a key twice: each of its pairs is put in so that its key is given
once.
-/
theorem nodup_keys_joinPattern (hnodup : (Pattern.keys left).Nodup)
    (hsome : joinPattern left right = some joined) : (Pattern.keys joined).Nodup := by
  induction right generalizing left with
  | nil =>
    cases hsome
    exact hnodup
  | cons pair rest ih =>
    obtain ⟨first, hfirst, hrest⟩ := Option.bind_eq_some_iff.mp hsome
    exact ih (nodup_keys_joinPair hnodup hfirst) hrest

/-- The keys of two patterns as one begin with the keys of the first, in
their order. So a first pattern that gives a key twice keeps it twice. -/
theorem keys_joinPattern (hsome : joinPattern left right = some joined) :
    ∃ added, Pattern.keys joined = Pattern.keys left ++ added := by
  induction right generalizing left with
  | nil =>
    cases hsome
    exact ⟨[], (List.append_nil _).symm⟩
  | cons pair rest ih =>
    obtain ⟨first, hfirst, hrest⟩ := Option.bind_eq_some_iff.mp hsome
    obtain ⟨added, hadded⟩ := ih hrest
    rw [keys_joinPair hfirst] at hadded
    split at hadded
    · exact ⟨added, hadded⟩
    · exact ⟨pair.1 :: added, by rw [hadded, List.append_assoc]; rfl⟩

/-- Two patterns as one name keys of the two, and no other. -/
theorem keys_joinPattern_subset (hsome : joinPattern left right = some joined) :
    ∀ key ∈ Pattern.keys joined, key ∈ Pattern.keys left ∨ key ∈ Pattern.keys right := by
  induction right generalizing left with
  | nil =>
    cases hsome
    exact fun key hkey => .inl hkey
  | cons pair rest ih =>
    obtain ⟨first, hfirst, hrest⟩ := Option.bind_eq_some_iff.mp hsome
    intro key hkey
    rcases ih hrest key hkey with hin | hin
    · rcases keys_joinPair_subset hfirst key hin with hleft | hpair
      · exact .inl hleft
      · exact .inr (by simp [Pattern.keys, hpair])
    · exact .inr (by
        simp only [Pattern.keys, List.map_cons, List.mem_cons]
        exact .inr hin)

end SenecaAccess
