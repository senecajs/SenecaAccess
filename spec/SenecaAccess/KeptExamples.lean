import SenecaAccess.Kept
import SenecaAccess.BoundsExamples

/-!
# Worked examples of kept copies

Uses the directory, policies, and issues of `ContextExamples`, and the limits of
`BoundsExamples`, to check cached policies, memberships, bounds, immutable
versions, monotonic stamps, and cached answer keys.
-/

namespace SenecaAccess.KeptExamples

open Patrun ContextExamples BoundsExamples

/-! ## Kept policies -/

/-- Kept policies stale only for `admins` (not in alice's reach). -/
def staleElsewhere (actor : Actor) : Policy :=
  if actor = admins then Policy.nothing else forAlice actor

/-- Kept policies stale for `acmeMembers` (in alice's reach). -/
def staleMembers (actor : Actor) : Policy :=
  if actor = acmeMembers then Policy.nothing else forAlice actor

/-- The issues that the lists below are of. -/
def issues : List Query := [websiteIssue, apiIssue, initechIssue]

example : ¬ Directory.Reaches dir alice admins ∧ Directory.Reaches dir alice acmeMembers := by
  decide +kernel

/-- `staleElsewhere` agrees with `forAlice` on every actor alice reaches. -/
theorem staleElsewhere_reach (actor : Actor) (hreaches : Directory.Reaches dir asAlice.user actor) :
    staleElsewhere actor = forAlice actor := by
  unfold staleElsewhere
  split
  · next hadmins => exact absurd (hadmins ▸ hreaches) (by decide +kernel)
  · rfl

example :
    dir.AllowsEntityBounded kinds staleElsewhere noLimits asAlice [] issue loading facts
        apiIssue ↔
      dir.AllowsEntityBounded kinds forAlice noLimits asAlice [] issue loading facts apiIssue :=
  Directory.allowsEntityBounded_congr_owned staleElsewhere_reach
example :
    dir.AllowsOperationBounded kinds staleElsewhere noLimits asAlice [] issue saving facts
        (.create websiteIssue) ↔
      dir.AllowsOperationBounded kinds forAlice noLimits asAlice [] issue saving facts
        (.create websiteIssue) :=
  Directory.allowsOperationBounded_congr_owned staleElsewhere_reach
example :
    dir.visibleBounded kinds staleElsewhere noLimits asAlice [] issue loading facts issues =
      dir.visibleBounded kinds forAlice noLimits asAlice [] issue loading facts issues :=
  Directory.visibleBounded_congr_owned staleElsewhere_reach

example :
    dir.AllowsEntityBounded kinds forAlice noLimits asAlice [] issue loading facts apiIssue ∧
    ¬ dir.AllowsEntityBounded kinds staleMembers noLimits asAlice [] issue loading facts
      apiIssue := by decide +kernel

/-! ## Kept memberships -/

example : dir.Covers alice (Directory.keptCopy memberships alice) :=
  Directory.covers_of_keptCopy (dir := dir) fun _ => Iff.rfl

/-- The directory after alice leaves `acmeMembers`. -/
def afterLeaving : Directory := dir.withMemberships (memberships.erase (alice, acmeMembers))

example :
    ¬ afterLeaving.Covers alice (Directory.keptCopy memberships alice) ∧
    ¬ afterLeaving.AllowsEntityBounded kinds forAlice noLimits asAlice [] issue loading facts
      apiIssue ∧
    (afterLeaving.withMemberships (Directory.keptCopy memberships alice)).AllowsEntityBounded
      kinds forAlice noLimits asAlice [] issue loading facts apiIssue := by decide +kernel

/-! ## Kept policies and kept memberships together -/

/-- Kept directory for alice: fresh scopes and a kept copy of her memberships. -/
def keptDir : Directory := dir.withMemberships (Directory.keptCopy memberships alice)

/-- `keptDir` and `staleElsewhere` are fresh for alice. -/
theorem keptDir_fresh : dir.FreshFor forAlice asAlice.user keptDir staleElsewhere :=
  ⟨rfl, Directory.covers_of_keptCopy (dir := dir) fun _ => Iff.rfl, staleElsewhere_reach⟩

example :
    keptDir.visibleBounded kinds staleElsewhere noLimits asAlice [] issue loading facts issues =
      dir.visibleBounded kinds forAlice noLimits asAlice [] issue loading facts issues :=
  Directory.visibleBounded_of_kept keptDir_fresh
example :
    keptDir.AllowsOperationBounded kinds staleElsewhere noLimits asAlice [] issue saving facts
        (.create websiteIssue) ↔
      dir.AllowsOperationBounded kinds forAlice noLimits asAlice [] issue saving facts
        (.create websiteIssue) :=
  Directory.allowsOperationBounded_of_kept keptDir_fresh
example : ids (keptDir.visibleBounded kinds staleElsewhere noLimits asAlice [] issue loading
    facts issues) = (["i1", "i2"] : List (Option Value)) := by decide +kernel

/-! ## Kept bounds -/

/-- Kept limits stale only for `initech`. -/
def staleBounds : Limits :=
  { bound := fun actor =>
      if actor = website then some noWrites
      else if actor = initech then some Policy.nothing else none }

example : dir.entityPlaces kinds issue websiteIssue = [acme, website] ∧
    dir.entityPlaces kinds settings initechSettings = [initech] := by decide

theorem staleBounds_websiteIssue :
    dir.AllowsEntityBounded kinds forAlice staleBounds asAlice [] issue saving facts
        websiteIssue ↔
      dir.AllowsEntityBounded kinds forAlice frozen asAlice [] issue saving facts websiteIssue :=
  Directory.allowsEntityBounded_congr_bound rfl
    (fun place hplace => by
      have hplaces : dir.entityPlaces kinds issue websiteIssue = [acme, website] := by decide
      rw [hplaces] at hplace
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hplace
      rcases hplace with rfl | rfl <;> decide)
    (by decide) (fun _ hmember => by cases hmember)

example :
    keptDir.AllowsEntityBounded kinds staleElsewhere staleBounds asAlice [] issue saving facts
        websiteIssue ↔
      dir.AllowsEntityBounded kinds forAlice frozen asAlice [] issue saving facts websiteIssue :=
  (Directory.allowsEntityBounded_of_kept keptDir_fresh).trans staleBounds_websiteIssue

example :
    dir.AllowsEntityBounded kinds forAlice frozen asAlice [] settings loading facts
      initechSettings ∧
    ¬ dir.AllowsEntityBounded kinds forAlice staleBounds asAlice [] settings loading facts
      initechSettings := by decide +kernel

/-! ## The actors in force, kept -/

example : dir.inForce kinds alice [] issue websiteIssue =
    dir.inForce kinds alice [] issue secondIssue :=
  Directory.inForce_congr_completed (fun _ _ => Iff.rfl) (by decide)
example : dir.inForce kinds alice [] issue websiteIssue = [acmeMembers, websiteDevelopers] := by
  decide +kernel

/-! ## A version is fixed once it is written -/

def one : Kept.Versions String :=
  { version := fun number => if number = 1 then some "members load" else none,
    head := some 1 }

def two : Kept.Versions String :=
  { version := fun number =>
      if number = 1 then some "members load"
      else if number = 2 then some "members load and save" else none,
    head := some 2 }

def overwritten : Kept.Versions String :=
  { version := fun number => if number = 1 then some "members load and save" else none,
    head := some 1 }

theorem fixed_one_two : Kept.Versions.Fixed one two := by
  intro number value hkept
  by_cases hnumber : number = 1 <;> simp_all [one, two]

example : two.current = some "members load and save" :=
  Kept.Versions.Fixed.current_eq Kept.Versions.Fixed.refl (number := 2) rfl rfl
example : two.version 1 = some "members load" := fixed_one_two 1 "members load" rfl
example : ¬ Kept.Versions.Fixed one overwritten :=
  fun hfixed => absurd (hfixed 1 "members load" rfl) (by decide)
example : two.current ≠ one.version 1 ∧ overwritten.head = one.head ∧
    overwritten.current ≠ one.version 1 := by decide

/-! ## Stamps -/

/-- One change written at moment 2 and counted from moment 3. -/
def steady : Kept.History String :=
  { states := fun changes => if changes = 0 then "before" else "after",
    written := fun moment => if 2 ≤ moment then 1 else 0,
    counted := fun moment => if 3 ≤ moment then 1 else 0 }

theorem steady_dataFirst : steady.DataFirst := by
  intro _; dsimp [steady]; split <;> split <;> omega
theorem steady_neverBack : steady.NeverBack := by
  intro _ _ _; dsimp [steady]; split <;> split <;> omega
theorem steady_neverFalls : steady.NeverFalls := by
  intro _ _ _; dsimp [steady]; split <;> split <;> omega

example : steady.Holds 1 2 :=
  Kept.History.holds_of_numbered (numbered := 0) steady_dataFirst steady_neverBack (by decide)
    (by decide)

example (fresh : Nat) (hfresh : 2 ≤ fresh) : steady.stored 1 ≠ steady.stored fresh := by
  have hwritten : steady.written fresh = 1 := by dsimp [steady]; split <;> omega
  unfold Kept.History.stored; rw [hwritten]; decide

example : ∃ fresh, 1 ≤ fresh ∧ fresh ≤ 5 ∧ steady.stored 0 = steady.stored fresh :=
  Kept.History.exists_stored_eq_of_holds (read := 0) (moment := 1) (use := 5) steady_neverBack
    (by decide) (by decide) (by decide)
    (fun changes _ hto => by rw [Nat.le_antisymm hto (Nat.zero_le changes)])

example : steady.Holds 2 1 :=
  Kept.History.Holds.earlier steady_neverFalls (by decide) (show steady.Holds 2 4 by decide)

example :
    steady.counted 2 ≤ steady.counted 0 ∧
    steady.counted 2 < steady.written 2 ∧
    steady.stored 1 = "before" ∧
    ¬ steady.counted 3 ≤ steady.counted 0 ∧
    steady.counted 1 = steady.written 1 ∧
    steady.stored 0 ≠ steady.stored 5 ∧
    steady.stored 2 ≠ steady.stored 1 ∧
    steady.counted 4 ≤ steady.counted 3 ∧
    ¬ steady.Holds 1 4 ∧
    steady.Holds 2 5 ∧
    ¬ steady.counted 5 ≤ steady.counted 1 := by decide

/-- Change counted at moment 1 before being written at moment 2 (violates `DataFirst`). -/
def numberFirst : Kept.History String :=
  { states := fun changes => if changes = 0 then "before" else "after",
    written := fun moment => if 2 ≤ moment then 1 else 0,
    counted := fun moment => if 1 ≤ moment then 1 else 0 }

example : ¬ numberFirst.DataFirst := fun hfirst => absurd (hfirst 1) (by decide)
example : numberFirst.counted 9 ≤ numberFirst.counted 1 ∧ ¬ numberFirst.Holds 1 9 := by decide

/-- Writer that stops between data write (moment 2) and counter bump. -/
def stopped : Kept.History String :=
  { states := fun changes => if changes = 0 then "before" else "after",
    written := fun moment => if 2 ≤ moment then 1 else 0,
    counted := fun _ => 0 }

theorem stopped_neverBack : stopped.NeverBack := by
  intro _ _ _; dsimp [stopped]; split <;> split <;> omega

example : stopped.counted 60 ≤ stopped.counted 0 ∧ stopped.stored 1 ≠ stopped.stored 60 := by
  decide
example (read : Nat) (hage : 60 ≤ read + 5) : 1 ≤ stopped.written read :=
  Kept.History.written_le_of_age stopped_neverBack hage

/-- Two writes: new data at moment 2, old data restored at moment 4. -/
def putBack : Kept.History String :=
  { states := fun changes => if changes = 1 then "new" else "old",
    written := fun moment => if 4 ≤ moment then 2 else if 2 ≤ moment then 1 else 0,
    counted := fun moment => if 5 ≤ moment then 2 else if 3 ≤ moment then 1 else 0 }

example : putBack.DataFirst ∧ putBack.NeverBack ∧ putBack.NeverFalls := by
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    (dsimp [putBack]; repeat' split) <;> omega
example : putBack.counted 5 = 2 ∧ putBack.stored 5 = putBack.stored 0 := by decide

/-- Installation counter that rises from 40 to 41 when `steady` counts its change. -/
def installation (moment : Nat) : Nat := if 3 ≤ moment then 41 else 40

theorem installation_rises : steady.Rises installation := by
  intro _ _ _ hless
  dsimp [steady] at hless; dsimp [installation]
  split at hless <;> split at hless <;> repeat' split
  all_goals omega

example : installation 5 ≤ installation 3 := by decide
example : steady.Holds 4 5 :=
  Kept.History.holds_of_numbered (numbered := 3) steady_dataFirst steady_neverBack (by decide)
    (installation_rises.counted_le steady_neverFalls (by decide))
example : ¬ steady.Rises fun _ => 40 :=
  fun hrises => absurd (hrises 2 3 (by decide) (by decide)) (by decide)

/-! ## From a stamp to an answer -/

/-- Records history where only `admins`'s policy changes at moment 2. -/
def recordsHistory : Kept.History Kept.Records :=
  { states := fun changes =>
      if changes = 0 then ⟨dir.scope, staleElsewhere⟩ else ⟨dir.scope, forAlice⟩,
    written := steady.written,
    counted := steady.counted }

/-- Unchanging stored copy of alice's reach. -/
def reachHistory : Kept.History (List (Actor × Actor)) :=
  { states := fun _ => Directory.keptCopy memberships alice,
    written := fun _ => 0,
    counted := fun _ => 0 }

theorem stamped_fresh :
    dir.FreshFor forAlice asAlice.user
      ⟨fun actor => (recordsHistory.stored 1).scope actor, reachHistory.stored 0⟩
      (fun actor => (recordsHistory.stored 1).owned actor) :=
  Kept.freshFor_of_stamped (reach := reachHistory) (records := recordsHistory)
    (memberships := memberships) (readRecord := fun _ => 1) (reachStamp := 1) (recordsStamp := 1)
    (use := 5)
    (fun _ _ _ => Nat.le_refl _) (by decide) (by decide) (fun _ _ _ => rfl) (fun _ => Iff.rfl)
    steady_neverBack (fun _ => by decide) (fun _ => by decide)
    (fun actor changes _ _ => by show (recordsHistory.states changes).scope actor = _; dsimp [recordsHistory]; split <;> rfl)
    (fun actor hreaches changes _ _ => by
      show (recordsHistory.states changes).owned actor = _
      dsimp [recordsHistory]
      split
      · exact staleElsewhere_reach actor hreaches
      · rfl)

example :
    (⟨fun actor => (recordsHistory.stored 1).scope actor, reachHistory.stored 0⟩ :
        Directory).AllowsEntityBounded kinds (fun actor => (recordsHistory.stored 1).owned actor)
        noLimits asAlice [] issue loading facts apiIssue ↔
      dir.AllowsEntityBounded kinds forAlice noLimits asAlice [] issue loading facts apiIssue :=
  Directory.allowsEntityBounded_of_kept stamped_fresh

example : (recordsHistory.stored 1).owned admins ≠ (recordsHistory.stored 5).owned admins := by
  decide

/-- Scopes with bob's record removed. -/
def withoutBob (actor : Actor) : Option Scope := if actor = bob then none else dir.scope actor

/-- Records history where bob's record is removed at moment 2. -/
def bobHistory : Kept.History Kept.Records :=
  { states := fun changes =>
      if changes = 0 then ⟨dir.scope, forAlice⟩ else ⟨withoutBob, forAlice⟩,
    written := steady.written,
    counted := steady.counted }

example : ¬ (bobHistory.map fun state : Kept.Records => state.scope bob).Unchanged 1 5 :=
  fun hsame => absurd (hsame 0 (by decide) (by decide)) (by decide +kernel)
example :
    ¬ Directory.FreshFor ⟨(bobHistory.stored 5).scope, memberships⟩ (bobHistory.stored 5).owned
      asAlice.user
      ⟨fun actor => (bobHistory.stored 1).scope actor, Directory.keptCopy memberships alice⟩
      (fun actor => (bobHistory.stored 1).owned actor) :=
  fun hfresh => absurd (congrFun hfresh.sameScope bob) (by decide +kernel)
example :
    ¬ Directory.Reaches dir alice bob ∧
    ((⟨fun actor => (bobHistory.stored 1).scope actor, Directory.keptCopy memberships alice⟩ :
        Directory).AllowsEntityBounded kinds (fun actor => (bobHistory.stored 1).owned actor)
        noLimits asAlice [] issue loading facts apiIssue ↔
      (⟨(bobHistory.stored 5).scope, memberships⟩ : Directory).AllowsEntityBounded kinds
        (bobHistory.stored 5).owned noLimits asAlice [] issue loading facts apiIssue) := by
  decide +kernel

/-- Records history where `acmeMembers`'s policy is revoked at moment 2. -/
def revokeHistory : Kept.History Kept.Records :=
  { states := fun changes =>
      if changes = 0 then ⟨dir.scope, forAlice⟩ else ⟨dir.scope, staleMembers⟩,
    written := steady.written,
    counted := steady.counted }

example : revokeHistory.counted 2 < revokeHistory.written 2 ∧ revokeHistory.Holds 1 2 := by decide
example :
    ¬ (revokeHistory.map fun state : Kept.Records => state.owned acmeMembers).Unchanged 2 5 :=
  fun hsame => absurd (hsame 0 (by decide) (by decide)) (by decide +kernel)
example :
    (⟨fun actor => (revokeHistory.stored 1).scope actor, Directory.keptCopy memberships alice⟩ :
        Directory).AllowsEntityBounded kinds (fun actor => (revokeHistory.stored 1).owned actor)
      noLimits asAlice [] issue loading facts apiIssue ∧
    (⟨(revokeHistory.stored 1).scope, memberships⟩ : Directory).AllowsEntityBounded kinds
      (revokeHistory.stored 1).owned noLimits asAlice [] issue loading facts apiIssue := by
  decide +kernel
example (fresh : Nat) (hfresh : 2 ≤ fresh) :
    ¬ (⟨(revokeHistory.stored fresh).scope, memberships⟩ : Directory).AllowsEntityBounded kinds
      (revokeHistory.stored fresh).owned noLimits asAlice [] issue loading facts apiIssue := by
  have hwritten : revokeHistory.written fresh = 1 := by dsimp [revokeHistory, steady]; split <;> omega
  unfold Kept.History.stored; rw [hwritten]; decide +kernel

/-- Memberships with alice leaving `acmeMembers` at moment 2. -/
def membershipsAt (moment : Nat) : List (Actor × Actor) :=
  if 2 ≤ moment then memberships.erase (alice, acmeMembers) else memberships

/-- Stored reach copy updated at moment 2 and counted from moment 3. -/
def leavingReach : Kept.History (List (Actor × Actor)) :=
  { states := fun changes =>
      if changes = 0 then Directory.keptCopy memberships alice
      else Directory.keptCopy (memberships.erase (alice, acmeMembers)) alice,
    written := fun moment => if 2 ≤ moment then 1 else 0,
    counted := fun moment => if 3 ≤ moment then 1 else 0 }

/-- Records history where `acmeMembers` gains its policy at moment 4 (counted at 5). -/
def grantHistory : Kept.History Kept.Records :=
  { states := fun changes =>
      if changes = 0 then ⟨dir.scope, staleMembers⟩ else ⟨dir.scope, forAlice⟩,
    written := fun moment => if 4 ≤ moment then 1 else 0,
    counted := fun moment => if 5 ≤ moment then 1 else 0 }

example : leavingReach.DataFirst ∧ leavingReach.NeverBack ∧ leavingReach.NeverFalls := by
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    (dsimp [leavingReach]; repeat' split) <;> omega
example : grantHistory.DataFirst ∧ grantHistory.NeverBack ∧ grantHistory.NeverFalls := by
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    (dsimp [grantHistory]; repeat' split) <;> omega
example (moment : Nat) :
    leavingReach.stored moment = Directory.keptCopy (membershipsAt moment) alice := by
  unfold Kept.History.stored; dsimp [leavingReach, membershipsAt]; split <;> rfl

-- At every moment the plain check refuses: either alice already left (≥ 2) or policy not yet granted (< 4).
example (moment : Nat) :
    ¬ (⟨(grantHistory.stored moment).scope, membershipsAt moment⟩ :
        Directory).AllowsEntityBounded kinds (grantHistory.stored moment).owned noLimits asAlice
      [] issue loading facts apiIssue := by
  by_cases h1 : 2 ≤ moment <;> by_cases h2 : 4 ≤ moment
  all_goals simp only [Kept.History.stored, membershipsAt, grantHistory, h1, h2, ↓reduceIte]
  · decide +kernel
  · decide +kernel
  · omega
  · decide +kernel

-- Mixing stale reach (moment 1) with newer policy (moment 5) allows a load that no single moment allowed.
example : leavingReach.counted 1 = 0 ∧ grantHistory.counted 1 = 0 := by decide
example (read : Nat) : leavingReach.Holds read 1 ∧ grantHistory.Holds read 1 :=
  ⟨Nat.zero_le _, Nat.zero_le _⟩
example :
    (⟨fun actor => (grantHistory.stored 5).scope actor, leavingReach.stored 1⟩ :
        Directory).AllowsEntityBounded kinds (fun actor => (grantHistory.stored 5).owned actor)
      noLimits asAlice [] issue loading facts apiIssue := by decide +kernel
example : ¬ leavingReach.Unchanged 1 6 :=
  fun hsame => absurd (hsame 0 (by decide) (by decide)) (by decide +kernel)

example (moment : Nat) :
    ¬ (leavingReach.stored moment = leavingReach.stored 1 ∧
      (grantHistory.stored moment).owned acmeMembers =
        (grantHistory.stored 5).owned acmeMembers) := by
  intro ⟨hreach, howned⟩
  unfold Kept.History.stored at hreach howned
  dsimp only [leavingReach, grantHistory] at hreach howned
  split at hreach
  · exact absurd hreach (by decide +kernel)
  · split at howned
    · omega
    · exact absurd howned (by decide +kernel)

/-! ## Kept answers -/

def noFree : Policy := (Policy.grant [[("cmd", "load")]]).excluding [[("@org.plan", "free")]]
def first := queryOf [("@id", "a"), ("@org.", true)]
def second := queryOf [("@id", "b")]
def third := queryOf [("@id", "c"), ("@org.", true), ("@note", "late")]

example : noFree.AllowsEntity loading facts first ↔ noFree.AllowsEntity loading facts third :=
  Policy.allowsEntity_congr_entityKey (by decide)

example :
    noFree.entityKey loading facts first = noFree.entityKey loading facts third ∧
    (noFree.entityKey loading facts first).1 = (noFree.entityKey loading facts second).1 ∧
    (noFree.entityKey loading facts first).2 ≠ (noFree.entityKey loading facts second).2 ∧
    noFree.AllowsEntity loading facts first ∧
    ¬ noFree.AllowsEntity loading facts second := by decide

def greetings : Policy := .grant [[("cmd", "greet")]]
def plain := queryOf [("cmd", "greet")]
def noted := queryOf [("cmd", "greet"), ("note", "hello")]
example : greetings.AllowsMessage plain facts ↔ greetings.AllowsMessage noted facts :=
  Policy.allowsMessage_congr_messageKey (by decide)

end SenecaAccess.KeptExamples
