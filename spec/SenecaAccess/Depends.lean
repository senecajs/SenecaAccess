import SenecaAccess.Message

/-!
# What an answer reads of a query

The rule reads a query only at the keys that the policy names
(`Policy.allows_congr_keys`).

The entity check reads one thing more. It leaves a pair out of an exclusion
where the pair's key was left out (`leftOut`): the query has no value for
it, and the key is a derived value, a system value, or a field of a named
record that was not passed. So two queries get the same answer from the
entity check where they agree on every key that the policy names, and leave
each of those keys out alike (`Policy.allows_asked_congr`). Two queries
leave a key out alike where they agree on the key, and on whether its
record was passed (`leftOut_congr`).
-/

namespace SenecaAccess

open Patrun

/-- Two queries that agree on a key, and on whether its record was passed,
leave the key out alike. -/
theorem leftOut_congr {query other : Query} {key : Key} (hkey : query key = other key)
    (hrecord : ∀ record, recordOf key = some record →
      query (markRecord record) = other (markRecord record)) :
    leftOut query key = leftOut other key := by
  unfold leftOut
  rw [hkey]
  cases hsource : sourceOf key with
  | message => rfl
  | stored =>
    cases hfound : recordOf key with
    | none => rfl
    | some record =>
      simp only
      rw [hrecord record hfound]
  | derived => rfl
  | system => rfl

namespace Policy

variable {policy : Policy} {query other : Query}

/--
**What the entity check reads of a query.** Two queries get the same answer
from a policy, each asked as the entity check asks it, where they agree on
every key that the policy names and leave each of those keys out alike.
-/
theorem allows_asked_congr
    (hsame : ∀ key ∈ policy.keys, query key = other key)
    (hleft : ∀ key ∈ policy.keys, leftOut query key = leftOut other key) :
    (policy.asked query).Allows query ↔ (policy.asked other).Allows other := by
  induction policy with
  | grant permission =>
    exact Permission.permits_congr_matches fun pattern hmem =>
      matches_congr fun key hkey => hsame key (List.mem_flatMap.mpr ⟨pattern, hmem, hkey⟩)
  | union first second ihFirst ihSecond =>
    have hkeys : ∀ key, key ∈ first.keys ∨ key ∈ second.keys →
        key ∈ (first.union second).keys := fun key h => by
      unfold keys patterns
      rw [List.flatMap_append]
      exact List.mem_append.mpr h
    exact or_congr
      (ihFirst (fun key h => hsame key (hkeys key (.inl h)))
        (fun key h => hleft key (hkeys key (.inl h))))
      (ihSecond (fun key h => hsame key (hkeys key (.inr h)))
        (fun key h => hleft key (hkeys key (.inr h))))
  | excluding base excluded ih =>
    have hkeys : ∀ key, key ∈ base.keys ∨ key ∈ excluded.flatMap Pattern.keys →
        key ∈ (base.excluding excluded).keys := fun key h => by
      unfold keys patterns
      rw [List.flatMap_append]
      exact List.mem_append.mpr h
    refine and_congr
      (ih (fun key h => hsame key (hkeys key (.inl h)))
        (fun key h => hleft key (hkeys key (.inl h)))) (not_congr ?_)
    have hpattern : ∀ pattern ∈ excluded, answerable query pattern = answerable other pattern := by
      intro pattern hmem
      unfold answerable
      apply List.filter_congr
      intro pair hpair
      rw [hleft pair.1 (hkeys pair.1 (.inr (List.mem_flatMap.mpr
        ⟨pattern, hmem, List.mem_map.mpr ⟨pair, hpair, rfl⟩⟩)))]
    constructor
    · rintro ⟨asked, hasked, hmatch⟩
      obtain ⟨pattern, hmem, rfl⟩ := List.mem_map.mp hasked
      refine ⟨answerable other pattern, List.mem_map.mpr ⟨pattern, hmem, rfl⟩, ?_⟩
      rw [← hpattern pattern hmem]
      refine (matches_congr fun key hkey => ?_).mp hmatch
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hkey
      exact hsame pair.1 (hkeys pair.1 (.inr (List.mem_flatMap.mpr
        ⟨pattern, hmem, List.mem_map.mpr ⟨pair, (mem_answerable_iff.mp hpair).1, rfl⟩⟩)))
    · rintro ⟨asked, hasked, hmatch⟩
      obtain ⟨pattern, hmem, rfl⟩ := List.mem_map.mp hasked
      refine ⟨answerable query pattern, List.mem_map.mpr ⟨pattern, hmem, rfl⟩, ?_⟩
      rw [hpattern pattern hmem]
      refine (matches_congr fun key hkey => ?_).mpr hmatch
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hkey
      exact hsame pair.1 (hkeys pair.1 (.inr (List.mem_flatMap.mpr
        ⟨pattern, hmem, List.mem_map.mpr ⟨pair, (mem_answerable_iff.mp hpair).1, rfl⟩⟩)))

/-- **The rule reads a query only at the keys that the policy names.** -/
theorem allows_congr_keys (hsame : ∀ key ∈ policy.keys, query key = other key) :
    policy.Allows query ↔ policy.Allows other :=
  allows_congr fun pattern hmem =>
    matches_congr fun key hkey => hsame key (List.mem_flatMap.mpr ⟨pattern, hmem, hkey⟩)

end Policy

end SenecaAccess
