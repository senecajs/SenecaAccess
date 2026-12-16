import SenecaAccess.Kept
import SenecaAccess.BoundsExamples

/-!
# Worked examples of kept copies

The examples use the directory, the policies and the issues of
`ContextExamples.lean`, and the limits of `BoundsExamples.lean`.
-/

namespace SenecaAccess.KeptExamples

open Patrun ContextExamples BoundsExamples

/-! ## Kept policies -/

/-- Kept policies that are out of date for the site administrators alone:
they give that group no policy. -/
def staleElsewhere (actor : Actor) : Policy :=
  if actor = admins then Policy.nothing else forAlice actor

/-- Kept policies that are out of date for the members of `acme` alone. -/
def staleMembers (actor : Actor) : Policy :=
  if actor = acmeMembers then Policy.nothing else forAlice actor

/-- The issues that the lists below are of. -/
def issues : List Query := [websiteIssue, apiIssue, initechIssue]

/-- Alice does not reach the site administrators, and reaches the members
of `acme`. -/
example : ¬ Directory.Reaches dir alice admins := by decide +kernel
example : Directory.Reaches dir alice acmeMembers := by decide +kernel

/-- The first kept policies are the fresh ones for every actor that alice
reaches. -/
theorem staleElsewhere_reach (actor : Actor) (hreaches : Directory.Reaches dir asAlice.user actor) :
    staleElsewhere actor = forAlice actor := by
  unfold staleElsewhere
  split
  · rename_i hadmins
    rw [hadmins] at hreaches
    exact absurd hreaches (by decide +kernel)
  · rfl

/-- So they answer alice as the fresh ones do: a load, a save, and a
list. -/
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

/-- The second kept policies are out of date for an actor that alice
reaches, and they refuse a load that the fresh ones allow. -/
example : dir.AllowsEntityBounded kinds forAlice noLimits asAlice [] issue loading facts
    apiIssue := by decide +kernel
example : ¬ dir.AllowsEntityBounded kinds staleMembers noLimits asAlice [] issue loading facts
    apiIssue := by decide +kernel

/-! ## Kept memberships -/

/-- A kept copy that holds the pairs which a fresh read of the memberships
gives covers alice's reach. -/
example : dir.Covers alice (Directory.keptCopy memberships alice) :=
  Directory.covers_of_keptCopy (dir := dir) fun _ => Iff.rfl

/-- The directory after alice has left the members of `acme`. -/
def afterLeaving : Directory := dir.withMemberships (memberships.erase (alice, acmeMembers))

/-- A copy that was kept from before she left does not cover her reach
after it. What is worked out from that copy allows a load that a fresh read
refuses. -/
example : ¬ afterLeaving.Covers alice (Directory.keptCopy memberships alice) := by
  decide +kernel
example : ¬ afterLeaving.AllowsEntityBounded kinds forAlice noLimits asAlice [] issue loading
    facts apiIssue := by decide +kernel
example : (afterLeaving.withMemberships (Directory.keptCopy memberships alice)).AllowsEntityBounded
    kinds forAlice noLimits asAlice [] issue loading facts apiIssue := by decide +kernel

/-! ## Kept policies and kept memberships together -/

/-- What a process keeps for alice: the records as they are, and the
memberships of a kept copy. -/
def keptDir : Directory := dir.withMemberships (Directory.keptCopy memberships alice)

/-- With the first kept policies it is a fresh read for alice. -/
theorem keptDir_fresh : dir.FreshFor forAlice asAlice.user keptDir staleElsewhere :=
  ⟨rfl, Directory.covers_of_keptCopy (dir := dir) fun _ => Iff.rfl, staleElsewhere_reach⟩

/-- So it gives the list that a fresh read gives, and the same answer for a
save. -/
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

/-- The list is the two issues of `acme`. The third issue names a project
that has no record, and is refused. -/
example : ids (keptDir.visibleBounded kinds staleElsewhere noLimits asAlice [] issue loading
    facts issues) = (["i1", "i2"] : List (Option Value)) := by decide +kernel

/-! ## Kept bounds -/

/-- Kept limits that are out of date for the organisation `initech` alone:
they hold a bound for it that grants nothing. The fresh limits are `frozen`,
which bound the project `website` alone. -/
def staleBounds : Limits :=
  { bound := fun actor =>
      if actor = website then some noWrites
      else if actor = initech then some Policy.nothing else none }

/-- The places of an issue of the project `website` are the project and its
organisation. The kept limits give each the bound that the fresh ones give,
and so they answer alike for the issue. -/
example : dir.entityPlaces kinds issue websiteIssue = [acme, website] := by decide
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

/-- All that is kept, taken together: the kept directory, the first kept
policies and the kept limits answer as a fresh read does for the issue. -/
example :
    keptDir.AllowsEntityBounded kinds staleElsewhere staleBounds asAlice [] issue saving facts
        websiteIssue ↔
      dir.AllowsEntityBounded kinds forAlice frozen asAlice [] issue saving facts websiteIssue :=
  (Directory.allowsEntityBounded_of_kept keptDir_fresh).trans staleBounds_websiteIssue

/-- The settings of `initech` name that organisation as their place, and
there the kept limits refuse a load that the fresh ones allow. -/
example : dir.entityPlaces kinds settings initechSettings = [initech] := by decide
example : dir.AllowsEntityBounded kinds forAlice frozen asAlice [] settings loading facts
    initechSettings := by decide +kernel
example : ¬ dir.AllowsEntityBounded kinds forAlice staleBounds asAlice [] settings loading facts
    initechSettings := by decide +kernel

/-! ## The actors in force, kept -/

/-- Two issues of the project `website` carry the same ownership fields, so
the same actors are in force for both. -/
example : dir.inForce kinds alice [] issue websiteIssue =
    dir.inForce kinds alice [] issue secondIssue :=
  Directory.inForce_congr_completed (fun _ _ => Iff.rfl) (by decide)
example : dir.inForce kinds alice [] issue websiteIssue = [acmeMembers, websiteDevelopers] := by
  decide +kernel

/-! ## A version is fixed once it is written -/

/-- A policy with one version, which its head names. -/
def one : Kept.Versions String :=
  { version := fun number => if number = 1 then some "members load" else none,
    head := some 1 }

/-- The policy after a change: a second version, and the head moved to
it. -/
def two : Kept.Versions String :=
  { version := fun number =>
      if number = 1 then some "members load"
      else if number = 2 then some "members load and save" else none,
    head := some 2 }

/-- The policy after a write that overwrites the first version. -/
def overwritten : Kept.Versions String :=
  { version := fun number => if number = 1 then some "members load and save" else none,
    head := some 1 }

/-- Every version is fixed from the first state to the second. -/
theorem fixed_one_two : Kept.Versions.Fixed one two := by
  intro number value hkept
  by_cases hnumber : number = 1 <;> simp_all [one, two]

/-- A copy of the second version, kept from the second state, is what the
policy currently is there, as the head names it. -/
example : two.current = some "members load and save" :=
  Kept.Versions.Fixed.current_eq Kept.Versions.Fixed.refl (number := 2) rfl rfl

/-- A copy of the first version, kept from the first state, is still what
the second state holds under that number. It is not what the policy
currently is there, as the head has moved. -/
example : two.version 1 = some "members load" := fixed_one_two 1 "members load" rfl
example : two.current ≠ one.version 1 := by decide

/-- The overwrite does not leave the first version fixed. The head still
names that version, and a copy of it that was kept from before is not what
the policy currently is. -/
example : ¬ Kept.Versions.Fixed one overwritten :=
  fun hfixed => absurd (hfixed 1 "members load" rfl) (by decide)
example : overwritten.head = one.head := by decide
example : overwritten.current ≠ one.version 1 := by decide

/-! ## Stamps -/

/-- One change of a kept thing. It is written at moment 2, and the number
counts it from moment 3. -/
def steady : Kept.History String :=
  { states := fun changes => if changes = 0 then "before" else "after",
    written := fun moment => if 2 ≤ moment then 1 else 0,
    counted := fun moment => if 3 ≤ moment then 1 else 0 }

/-- In it the data is written first, what is stored never goes back, and
the number never falls. -/
theorem steady_dataFirst : steady.DataFirst := by
  intro moment
  simp only [steady]
  split <;> split <;> omega
theorem steady_neverBack : steady.NeverBack := by
  intro earlier later hle
  simp only [steady]
  split <;> split <;> omega
theorem steady_neverFalls : steady.NeverFalls := by
  intro earlier later hle
  simp only [steady]
  split <;> split <;> omega

/-- A copy that was read at moment 1, under the number as it stood at
moment 0, is as new as the stamp of moment 2, and holds every change that
the stamp counts. -/
example : steady.counted 2 ≤ steady.counted 0 := by decide
example : steady.Holds 1 2 :=
  Kept.History.holds_of_numbered (numbered := 0) steady_dataFirst steady_neverBack (by decide)
    (by decide)

/-- The change is under way at moment 2: it is written, and the number does
not count it yet. The copy is the state before the change, and no fresh
read from that moment on gives that state. -/
example : steady.counted 2 < steady.written 2 := by decide
example : steady.stored 1 = "before" := by decide
example (fresh : Nat) (hfresh : 2 ≤ fresh) : steady.stored 1 ≠ steady.stored fresh := by
  have hwritten : steady.written fresh = 1 := by
    simp only [steady]
    split <;> omega
  unfold Kept.History.stored
  rw [hwritten]
  decide

/-- Once the number counts the change, the copy is not as new as the
stamp. -/
example : ¬ steady.counted 3 ≤ steady.counted 0 := by decide

/-- No change is under way at moment 1. A copy that was read at moment 0
and is used at moment 5, for a request whose numbers were read at moment 1,
is what a fresh read gives at some moment from 1 to 5. It is not what a
fresh read gives at moment 5, as the change was made while the request was
handled. -/
example : steady.counted 1 = steady.written 1 := by decide
example : ∃ fresh, 1 ≤ fresh ∧ fresh ≤ 5 ∧ steady.stored 0 = steady.stored fresh :=
  Kept.History.exists_stored_eq_of_holds (read := 0) (moment := 1) (use := 5) steady_neverBack
    (by decide) (by decide) (by decide)
    (fun changes _ hto => by
      have hzero : changes = 0 := Nat.le_antisymm hto (Nat.zero_le changes)
      rw [hzero]
      rfl)
example : steady.stored 0 ≠ steady.stored 5 := by decide

/-- A copy that holds what a stamp counts holds what the number counted at
an earlier moment. A copy that was read at moment 2 holds what the stamp of
moment 1 counts so. It is not what was stored when that stamp was read: it
holds a change that was made after. -/
example : steady.Holds 2 1 :=
  Kept.History.Holds.earlier steady_neverFalls (by decide)
    (show steady.Holds 2 4 by decide)
example : steady.stored 2 ≠ steady.stored 1 := by decide

/-- A copy whose data was read before the number that it is kept under is
as new as the stamp of moment 4 by that number, and does not hold the
change that the stamp counts. -/
example : steady.counted 4 ≤ steady.counted 3 := by decide
example : ¬ steady.Holds 1 4 := by decide

/-- A copy that holds the change, and that is kept under a number which was
read before the number counted it, is not as new as a later stamp. -/
example : steady.Holds 2 5 := by decide
example : ¬ steady.counted 5 ≤ steady.counted 1 := by decide

/-- The same change with the number first. The number counts it from moment
1, and it is written at moment 2. -/
def numberFirst : Kept.History String :=
  { states := fun changes => if changes = 0 then "before" else "after",
    written := fun moment => if 2 ≤ moment then 1 else 0,
    counted := fun moment => if 1 ≤ moment then 1 else 0 }

/-- The data is not written first in it. A copy that was read at moment 1,
under the number as it stood then, is as new as the stamp of moment 9, and
does not hold the change that the stamp counts. -/
example : ¬ numberFirst.DataFirst := fun hfirst => absurd (hfirst 1) (by decide)
example : numberFirst.counted 9 ≤ numberFirst.counted 1 := by decide
example : ¬ numberFirst.Holds 1 9 := by decide

/-- A writer that stops between the data and the number. The change is
written at moment 2, and the number never counts it. -/
def stopped : Kept.History String :=
  { states := fun changes => if changes = 0 then "before" else "after",
    written := fun moment => if 2 ≤ moment then 1 else 0,
    counted := fun _ => 0 }

/-- What is stored never goes back in it. -/
theorem stopped_neverBack : stopped.NeverBack := by
  intro earlier later hle
  simp only [stopped]
  split <;> split <;> omega

/-- A copy that is kept under the number as it stood at moment 0, and that
was read at moment 1, is as new as the stamp of moment 60 by that number. It
is not what is stored then. -/
example : stopped.counted 60 ≤ stopped.counted 0 := by decide
example : stopped.stored 1 ≠ stopped.stored 60 := by decide

/-- With a greatest age of five moments, a copy that is used at moment 60
holds the change. -/
example (read : Nat) (hage : 60 ≤ read + 5) : 1 ≤ stopped.written read :=
  Kept.History.written_le_of_age stopped_neverBack hage

/-- Two writes of one kept thing. The first puts new data, at moment 2.
The second puts the old data back, at moment 4. The number counts each from
the moment after it is written. -/
def putBack : Kept.History String :=
  { states := fun changes => if changes = 1 then "new" else "old",
    written := fun moment => if 4 ≤ moment then 2 else if 2 ≤ moment then 1 else 0,
    counted := fun moment => if 5 ≤ moment then 2 else if 3 ≤ moment then 1 else 0 }

/-- The data is written first in it, what is stored never goes back, and
the number never falls. The model takes the second write as one more
change: at moment 5 the number counts two changes, and what is stored is
what was stored before either. -/
example : putBack.DataFirst ∧ putBack.NeverBack ∧ putBack.NeverFalls := by
  refine ⟨fun moment => ?_, fun earlier later hle => ?_, fun earlier later hle => ?_⟩
  all_goals simp only [putBack]
  all_goals repeat' split
  all_goals omega
example : putBack.counted 5 = 2 := by decide
example : putBack.stored 5 = putBack.stored 0 := by decide

/-- One number for an installation, as it stands at each moment: 40, and 41
from the moment when it counts the change of `steady`. It rises with what
it counts there. -/
def installation (moment : Nat) : Nat := if 3 ≤ moment then 41 else 40

theorem installation_rises : steady.Rises installation := by
  intro earlier later _ hless
  simp only [steady] at hless
  simp only [installation]
  split at hless <;> split at hless <;> repeat' split
  all_goals omega

/-- A copy that is kept under the number as it stood at moment 3, and whose
data was read at moment 4, is under a number no lower than the stamp of
moment 5 reads. So it holds every change that the stamp counts. -/
example : installation 5 ≤ installation 3 := by decide
example : steady.Holds 4 5 :=
  Kept.History.holds_of_numbered (numbered := 3) steady_dataFirst steady_neverBack (by decide)
    (installation_rises.counted_le steady_neverFalls (by decide))

/-- A number that the change does not raise does not rise with what it
counts. -/
example : ¬ steady.Rises fun _ => 40 :=
  fun hrises => absurd (hrises 2 3 (by decide) (by decide)) (by decide)

/-! ## From a stamp to an answer -/

/-- What the records give, with the moments of `steady`. The one change
gives the site administrators their policy: before it the records give the
first kept policies, and after it the fresh ones. The scopes are the same
throughout. -/
def recordsHistory : Kept.History Kept.Records :=
  { states := fun changes =>
      if changes = 0 then ⟨dir.scope, staleElsewhere⟩ else ⟨dir.scope, forAlice⟩,
    written := steady.written,
    counted := steady.counted }

/-- The stored copy of alice's reach, which does not change. -/
def reachHistory : Kept.History (List (Actor × Actor)) :=
  { states := fun _ => Directory.keptCopy memberships alice,
    written := fun _ => 0,
    counted := fun _ => 0 }

/-- A process reads the records at moment 1, and the copy of the reach at
moment 0. It uses both at moment 5, for a request whose numbers were read at
moment 1. The change of the records is made while the request is handled.
It is of the policy of an actor that alice does not reach, and no scope
changes. The copies are a fresh read for her of moment 5. -/
theorem stamped_fresh :
    dir.FreshFor forAlice asAlice.user
      ⟨fun actor => (recordsHistory.stored 1).scope actor, reachHistory.stored 0⟩
      (fun actor => (recordsHistory.stored 1).owned actor) :=
  Kept.freshFor_of_stamped (reach := reachHistory) (records := recordsHistory)
    (memberships := memberships) (readRecord := fun _ => 1) (reachStamp := 1) (recordsStamp := 1)
    (use := 5)
    (fun _ _ _ => Nat.le_refl _) (by decide) (by decide) (fun _ _ _ => rfl) (fun _ => Iff.rfl)
    steady_neverBack (fun _ => by decide) (fun _ => by decide)
    (fun actor changes _ _ => by
      show (recordsHistory.states changes).scope actor = _
      simp only [recordsHistory]
      split <;> rfl)
    (fun actor hreaches changes _ _ => by
      show (recordsHistory.states changes).owned actor = _
      simp only [recordsHistory]
      split
      · exact staleElsewhere_reach actor hreaches
      · rfl)

/-- So the request is answered from the copies as the plain check answers
on what is stored at moment 5. -/
example :
    (⟨fun actor => (recordsHistory.stored 1).scope actor, reachHistory.stored 0⟩ :
        Directory).AllowsEntityBounded kinds (fun actor => (recordsHistory.stored 1).owned actor)
        noLimits asAlice [] issue loading facts apiIssue ↔
      dir.AllowsEntityBounded kinds forAlice noLimits asAlice [] issue loading facts apiIssue :=
  Directory.allowsEntityBounded_of_kept stamped_fresh

/-- The policy that the records give the site administrators does change
beyond what the stamp counts: the copy is not what is stored at moment 5. -/
example : (recordsHistory.stored 1).owned admins ≠ (recordsHistory.stored 5).owned admins := by
  decide

/-- The scopes once the record of bob is removed. -/
def withoutBob (actor : Actor) : Option Scope := if actor = bob then none else dir.scope actor

/-- What the records give, with the moments of `steady`. The one change
removes the record of bob. The policies are the same throughout. -/
def bobHistory : Kept.History Kept.Records :=
  { states := fun changes =>
      if changes = 0 then ⟨dir.scope, forAlice⟩ else ⟨withoutBob, forAlice⟩,
    written := steady.written,
    counted := steady.counted }

/-- Alice does not reach bob. The scope that the records give him changes
beyond what the stamp of moment 1 counts, up to moment 5. So the copies that
were read at moment 1 are not a fresh read for her of moment 5. Her load is
answered from them as the plain check answers on what is stored then. -/
example : ¬ Directory.Reaches dir alice bob := by decide +kernel
example : ¬ (bobHistory.map fun state : Kept.Records => state.scope bob).Unchanged 1 5 :=
  fun hsame => absurd (hsame 0 (by decide) (by decide)) (by decide +kernel)
example :
    ¬ Directory.FreshFor ⟨(bobHistory.stored 5).scope, memberships⟩ (bobHistory.stored 5).owned
      asAlice.user
      ⟨fun actor => (bobHistory.stored 1).scope actor, Directory.keptCopy memberships alice⟩
      (fun actor => (bobHistory.stored 1).owned actor) :=
  fun hfresh => absurd (congrFun hfresh.sameScope bob) (by decide +kernel)
example :
    (⟨fun actor => (bobHistory.stored 1).scope actor, Directory.keptCopy memberships alice⟩ :
        Directory).AllowsEntityBounded kinds (fun actor => (bobHistory.stored 1).owned actor)
        noLimits asAlice [] issue loading facts apiIssue ↔
      (⟨(bobHistory.stored 5).scope, memberships⟩ : Directory).AllowsEntityBounded kinds
        (bobHistory.stored 5).owned noLimits asAlice [] issue loading facts apiIssue := by
  decide +kernel

/-- What the records give, with the moments of `steady`. The one change
takes the policy of the members of `acme` away: before it the records give
the fresh policies, and after it the second kept policies. -/
def revokeHistory : Kept.History Kept.Records :=
  { states := fun changes =>
      if changes = 0 then ⟨dir.scope, forAlice⟩ else ⟨dir.scope, staleMembers⟩,
    written := steady.written,
    counted := steady.counted }

/-- The change is under way at moment 2, when the numbers of a request of
alice are read. Records that were read at moment 1 hold every change that
the stamp counts. The policy that the records give the members of `acme`
changes beyond what the stamp counts, up to moment 5. A load is allowed from
the records that were read, as the plain check allows it on what is stored
at moment 1. On what is stored at any moment from 2 on, the plain check
refuses it. -/
example : revokeHistory.counted 2 < revokeHistory.written 2 := by decide
example : revokeHistory.Holds 1 2 := by decide
example :
    ¬ (revokeHistory.map fun state : Kept.Records => state.owned acmeMembers).Unchanged 2 5 :=
  fun hsame => absurd (hsame 0 (by decide) (by decide)) (by decide +kernel)
example :
    (⟨fun actor => (revokeHistory.stored 1).scope actor, Directory.keptCopy memberships alice⟩ :
        Directory).AllowsEntityBounded kinds (fun actor => (revokeHistory.stored 1).owned actor)
      noLimits asAlice [] issue loading facts apiIssue := by decide +kernel
example :
    (⟨(revokeHistory.stored 1).scope, memberships⟩ : Directory).AllowsEntityBounded kinds
      (revokeHistory.stored 1).owned noLimits asAlice [] issue loading facts apiIssue := by
  decide +kernel
example (fresh : Nat) (hfresh : 2 ≤ fresh) :
    ¬ (⟨(revokeHistory.stored fresh).scope, memberships⟩ : Directory).AllowsEntityBounded kinds
      (revokeHistory.stored fresh).owned noLimits asAlice [] issue loading facts apiIssue := by
  have hwritten : revokeHistory.written fresh = 1 := by
    simp only [revokeHistory, steady]
    split <;> omega
  unfold Kept.History.stored
  rw [hwritten]
  decide +kernel

/-- The memberships at each moment: alice leaves the members of `acme` at
moment 2. -/
def membershipsAt (moment : Nat) : List (Actor × Actor) :=
  if 2 ≤ moment then memberships.erase (alice, acmeMembers) else memberships

/-- The stored copy of alice's reach. It is written again at moment 2, as
she leaves, and its version counts that from moment 3. -/
def leavingReach : Kept.History (List (Actor × Actor)) :=
  { states := fun changes =>
      if changes = 0 then Directory.keptCopy memberships alice
      else Directory.keptCopy (memberships.erase (alice, acmeMembers)) alice,
    written := fun moment => if 2 ≤ moment then 1 else 0,
    counted := fun moment => if 3 ≤ moment then 1 else 0 }

/-- What the records give. The one change gives the members of `acme` their
policy. It is written at moment 4, and the number counts it from moment
5. -/
def grantHistory : Kept.History Kept.Records :=
  { states := fun changes =>
      if changes = 0 then ⟨dir.scope, staleMembers⟩ else ⟨dir.scope, forAlice⟩,
    written := fun moment => if 4 ≤ moment then 1 else 0,
    counted := fun moment => if 5 ≤ moment then 1 else 0 }

/-- In both histories the data is written first, what is stored never goes
back, and the number never falls. At each moment the stored copy of the
reach is what `Directory.keptCopy` gives of the memberships. -/
example : leavingReach.DataFirst ∧ leavingReach.NeverBack ∧ leavingReach.NeverFalls := by
  refine ⟨fun moment => ?_, fun earlier later hle => ?_, fun earlier later hle => ?_⟩
  all_goals simp only [leavingReach]
  all_goals repeat' split
  all_goals omega
example : grantHistory.DataFirst ∧ grantHistory.NeverBack ∧ grantHistory.NeverFalls := by
  refine ⟨fun moment => ?_, fun earlier later hle => ?_, fun earlier later hle => ?_⟩
  all_goals simp only [grantHistory]
  all_goals repeat' split
  all_goals omega
example (moment : Nat) :
    leavingReach.stored moment = Directory.keptCopy (membershipsAt moment) alice := by
  unfold Kept.History.stored
  simp only [leavingReach, membershipsAt]
  split <;> rfl

/-- **The plain check refuses the load at every moment**, on the records
and the memberships as they are stored then. Before moment 4 the members of
`acme` hold no policy, and from moment 2 alice is not one of them. -/
example (moment : Nat) :
    ¬ (⟨(grantHistory.stored moment).scope, membershipsAt moment⟩ :
        Directory).AllowsEntityBounded kinds (grantHistory.stored moment).owned noLimits asAlice
      [] issue loading facts apiIssue := by
  by_cases hleft : 2 ≤ moment
  · have hmembers : membershipsAt moment = memberships.erase (alice, acmeMembers) := by
      simp only [membershipsAt]
      split <;> first | rfl | omega
    by_cases hgranted : 4 ≤ moment
    · have hwritten : grantHistory.written moment = 1 := by
        simp only [grantHistory]
        split <;> omega
      unfold Kept.History.stored
      rw [hmembers, hwritten]
      decide +kernel
    · have hwritten : grantHistory.written moment = 0 := by
        simp only [grantHistory]
        split <;> omega
      unfold Kept.History.stored
      rw [hmembers, hwritten]
      decide +kernel
  · have hmembers : membershipsAt moment = memberships := by
      simp only [membershipsAt]
      split <;> first | rfl | omega
    have hwritten : grantHistory.written moment = 0 := by
      simp only [grantHistory]
      split <;> omega
    unfold Kept.History.stored
    rw [hmembers, hwritten]
    decide +kernel

/-- The numbers of a request of alice are read at moment 1, before either
change, and count neither. So a copy holds every change that its stamp
counts, whenever it is read. A process reads the copy of her reach at moment
1, and the records at moment 5. The load is allowed from the two: the reach
is from before she left, and the policy from after the group was given it.
The stored copy of the reach changes beyond what its stamp counts, up to a
use at moment 6. -/
example : leavingReach.counted 1 = 0 ∧ grantHistory.counted 1 = 0 := by decide
example (read : Nat) : leavingReach.Holds read 1 ∧ grantHistory.Holds read 1 :=
  ⟨Nat.zero_le _, Nat.zero_le _⟩
example :
    (⟨fun actor => (grantHistory.stored 5).scope actor, leavingReach.stored 1⟩ :
        Directory).AllowsEntityBounded kinds (fun actor => (grantHistory.stored 5).owned actor)
      noLimits asAlice [] issue loading facts apiIssue := by decide +kernel
example : ¬ leavingReach.Unchanged 1 6 :=
  fun hsame => absurd (hsame 0 (by decide) (by decide)) (by decide +kernel)

/-- The two were never stored together: at no moment is the stored copy of
the reach the copy that the process read, while the members of `acme` hold
the policy that it read. -/
example (moment : Nat) :
    ¬ (leavingReach.stored moment = leavingReach.stored 1 ∧
      (grantHistory.stored moment).owned acmeMembers =
        (grantHistory.stored 5).owned acmeMembers) := by
  intro hboth
  by_cases hleft : 2 ≤ moment
  · have hwritten : leavingReach.written moment = 1 := by
      simp only [leavingReach]
      split <;> omega
    have hreach := hboth.1
    unfold Kept.History.stored at hreach
    rw [hwritten] at hreach
    exact absurd hreach (by decide +kernel)
  · have hwritten : grantHistory.written moment = 0 := by
      simp only [grantHistory]
      split <;> omega
    have howned := hboth.2
    unfold Kept.History.stored at howned
    rw [hwritten] at howned
    exact absurd howned (by decide +kernel)

/-! ## Kept answers -/

/-- A policy that grants a load, and excludes an entity whose organisation
is on the free plan. -/
def noFree : Policy := (Policy.grant [[("cmd", "load")]]).excluding [[("@org.plan", "free")]]

/-- An entity that is passed with the record of its organisation, which has
no plan. A second that is passed with no such record. A third that is as
the first is, with another id and one more field. -/
def first := queryOf [("@id", "a"), ("@org.", true)]
def second := queryOf [("@id", "b")]
def third := queryOf [("@id", "c"), ("@org.", true), ("@note", "late")]

/-- The first and the third are kept under the same key, and so get the
same answer. -/
example : noFree.entityKey loading facts first = noFree.entityKey loading facts third := by
  decide
example : noFree.AllowsEntity loading facts first ↔ noFree.AllowsEntity loading facts third :=
  Policy.allowsEntity_congr_entityKey (by decide)

/-- The first and the second have the same value at each key that the
policy names. They differ in whether the record was passed, and they get
different answers. -/
example : (noFree.entityKey loading facts first).1 = (noFree.entityKey loading facts second).1 := by
  decide
example : (noFree.entityKey loading facts first).2 ≠ (noFree.entityKey loading facts second).2 := by
  decide
example : noFree.AllowsEntity loading facts first := by decide
example : ¬ noFree.AllowsEntity loading facts second := by decide

/-- Two messages that differ at a key which the policy does not name are
kept under the same key, and get the same answer. -/
def greetings : Policy := .grant [[("cmd", "greet")]]
def plain := queryOf [("cmd", "greet")]
def noted := queryOf [("cmd", "greet"), ("note", "hello")]
example : greetings.AllowsMessage plain facts ↔ greetings.AllowsMessage noted facts :=
  Policy.allowsMessage_congr_messageKey (by decide)

end SenecaAccess.KeptExamples
