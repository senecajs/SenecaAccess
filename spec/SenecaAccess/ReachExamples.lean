import SenecaAccess.Applies

/-!
# Worked examples: actors, scopes and a reach

Two organisations, a project, three roles, three groups and two users. The
configuration names five kinds. The build checks every example, so it fails
if any of them is false. Most are proofs by `decide` or by `decide +kernel`,
and a few apply a theorem.
-/

namespace SenecaAccess.ReachExamples

open Patrun

/-! ## The kinds, and the scope of an actor -/

/-- The kinds. Entities carry `org_id`, `project_id` and `user_id`. The
record of a project and the record of a role must each carry `org_id`. -/
def kinds : Kinds :=
  [{ name := "org", sort := .carried "org_id" },
   { name := "project", sort := .carried "project_id", requires := ["org"] },
   { name := "user", sort := .carried "user_id" },
   { name := "role", sort := .plain, requires := ["org"] },
   { name := "group", sort := .plain }]

/-- An organisation is its own scope. -/
example : kinds.scope ⟨"org", "acme"⟩ [] = some ([("org", "acme")] : Scope) := by decide

/-- A project lies in its organisation, by the `org_id` of its record. -/
example : kinds.scope ⟨"project", "website"⟩ [("org_id", "acme")] =
    some ([("org", "acme"), ("project", "website")] : Scope) := by decide

/-- A role for the members of an organisation. Its own kind is plain, so
its scope is the organisation alone. -/
example : kinds.scope ⟨"role", "members"⟩ [("org_id", "acme")] =
    some ([("org", "acme")] : Scope) := by decide

/-- A role for the developers of a project. -/
example : kinds.scope ⟨"role", "developers"⟩ [("org_id", "acme"), ("project_id", "website")] =
    some ([("org", "acme"), ("project", "website")] : Scope) := by decide

/-- A user is its own scope. -/
example : kinds.scope ⟨"user", "alice"⟩ [] = some ([("user", "alice")] : Scope) := by decide

/-- A group has the empty scope. -/
example : kinds.scope ⟨"group", "admins"⟩ [] = some ([] : Scope) := by decide

/-- Every ownership field on a record counts. A role whose record holds the
`user_id` of the user who created it is held only where that user is. -/
example : kinds.scope ⟨"role", "members"⟩ [("org_id", "acme"), ("user_id", "alice")] =
    some ([("org", "acme"), ("user", "alice")] : Scope) := by decide

/-- A role whose record has lost its `org_id` has no scope. It is held
nowhere, and not everywhere. -/
example : kinds.scope ⟨"role", "members"⟩ [] = none := by decide

/-- A project whose record has no `org_id` has no scope. -/
example : kinds.scope ⟨"project", "website"⟩ [] = none := by decide

/-- An actor of a kind that the configuration does not name has no scope. -/
example : kinds.scope ⟨"team", "blue"⟩ [("org_id", "acme")] = none := by decide

/-- A configuration that requires what no record gives: a team must be
given a group, and the kind `group` is plain. -/
def teams : Kinds :=
  [{ name := "team", sort := .plain, requires := ["group"] },
   { name := "group", sort := .plain }]

/-- So no team has a scope, whatever its record holds. -/
example : teams.scope ⟨"team", "blue"⟩ [("group_id", "helpers")] = none := by decide

/-- A configuration that names the kind `org` twice. -/
def twice : Kinds :=
  [{ name := "org", sort := .carried "org_id" },
   { name := "org", sort := .carried "owner_id" },
   { name := "project", sort := .carried "project_id" }]

/-- The configuration is not checked, and this one gives a project two
organisations. -/
example : twice.scope ⟨"project", "website"⟩ [("org_id", "acme"), ("owner_id", "initech")] =
    some ([("org", "acme"), ("org", "initech"), ("project", "website")] : Scope) := by decide

/-- **An id that is the text `*`** (statement 56 of
`sketch/access-resolution/plan.md`, section 1). An actor whose id is that
text is no actor. It has no scope, whatever its record holds, though a
record with another id gives one. -/
example : kinds.NoActor ⟨"group", "*"⟩ [] := by decide
example : kinds.scope ⟨"group", "*"⟩ [] = none := by decide
example : kinds.scope ⟨"user", "*"⟩ [] = none := by decide

/-- Neither has an actor whose record gives a kind that text as its id: a
project whose record holds it as its `org_id`. The record alone would give
the project an organisation of that id. -/
example : kinds.recordScope ⟨"project", "website"⟩ [("org_id", "*")] =
    some ([("org", "*"), ("project", "website")] : Scope) := by decide
example : kinds.NoActor ⟨"project", "website"⟩ [("org_id", "*")] := by decide
example : kinds.scope ⟨"project", "website"⟩ [("org_id", "*")] = none := by decide

/-- A role is of a plain kind, and its record gives it an organisation. A
role whose record holds the text as its `org_id` has no scope either. -/
example : kinds.scope ⟨"role", "members"⟩ [("org_id", "*")] = none := by decide

/-- The text is compared as a value. An id that only holds a `*` is an id
as any other. -/
example : kinds.scope ⟨"org", "a*"⟩ [] = some ([("org", "a*")] : Scope) := by decide

/-! ## The actors, their records and the memberships -/

def alice : Actor := ⟨"user", "alice"⟩
def bob : Actor := ⟨"user", "bob"⟩
def acme : Actor := ⟨"org", "acme"⟩
def initech : Actor := ⟨"org", "initech"⟩
def acmeMembers : Actor := ⟨"role", "acme-members"⟩
def initechGuests : Actor := ⟨"role", "initech-guests"⟩
def lost : Actor := ⟨"role", "lost"⟩
def support : Actor := ⟨"group", "support"⟩
def helpers : Actor := ⟨"group", "helpers"⟩
def admins : Actor := ⟨"group", "admins"⟩

/-- The records. The record of the role `lost` has no `org_id`. -/
def records (actor : Actor) : Option (List (String × Value)) :=
  ([(alice, []), (bob, []), (acme, []), (initech, []),
    (acmeMembers, [("org_id", "acme")]),
    (initechGuests, [("org_id", "initech")]),
    (lost, []),
    (support, []), (helpers, []), (admins, [])] :
      List (Actor × List (String × Value))).lookup actor

/--
The memberships. Alice holds a role in each organisation. The role that she
holds in `acme` is a member of that organisation. Both roles are members of
the group `support`. The groups `support` and `helpers` are members of each
other. Alice is a member of the group `admins` directly, and of the role
`lost`, which is a member of the organisation `initech`.
-/
def memberships : List (Actor × Actor) :=
  [(alice, acmeMembers), (acmeMembers, acme), (alice, initechGuests),
   (acmeMembers, support), (initechGuests, support),
   (support, helpers), (helpers, support),
   (alice, admins), (alice, lost), (lost, initech),
   (bob, initechGuests)]

/-- What the records and the memberships give. -/
def dir : Directory := Directory.ofRecords kinds records memberships

/-! ## The reach -/

/-- The reach of alice, as the walk lists it. -/
example : dir.reach alice =
    ([(alice, [("user", "alice")]),
      (acmeMembers, [("org", "acme")]),
      (initechGuests, [("org", "initech")]),
      (admins, []),
      (acme, [("org", "acme")]),
      (support, [("org", "acme")]),
      (support, [("org", "initech")]),
      (helpers, [("org", "acme")]),
      (helpers, [("org", "initech")])] : List (Actor × Scope)) := by decide +kernel

/-- The reach of alice names each pair once, though two paths lead to the
group `support` in each organisation. -/
example : (dir.reach alice).Nodup := Directory.nodup_reach

/-- A role is held in the organisation of its record. -/
example : Directory.HeldIn dir alice acmeMembers [("org", "acme")] := by decide +kernel

/-- An organisation that a role is a member of is reached, in two steps. -/
example : Directory.Reaches dir alice acme := by decide +kernel

/-- A group reached through a role of an organisation is held in that
organisation. -/
example : Directory.HeldIn dir alice support [("org", "acme")] := by decide +kernel

/-- The same group, reached through a role of another organisation, is
held there as well. -/
example : Directory.HeldIn dir alice support [("org", "initech")] := by decide +kernel

/-- It is not held everywhere. -/
example : ¬ Directory.HeldIn dir alice support [] := by decide +kernel

/-- A group that the user is a member of directly is held everywhere. -/
example : Directory.HeldIn dir alice admins [] := by decide +kernel

/-- The groups `support` and `helpers` are members of each other, and the
walk ends. The group `helpers` is held where `support` is. -/
example : Directory.HeldIn dir alice helpers [("org", "initech")] := by decide +kernel

/-- A role whose record has no `org_id` is not reached. -/
example : ¬ Directory.Reaches dir alice lost := by decide +kernel

/-- Nothing is reached through it. Alice reaches the organisation `acme`
and not the organisation `initech`. -/
example : ¬ Directory.Reaches dir alice initech := by decide +kernel

/-- Bob holds one role, in `initech`. -/
example : dir.reach bob =
    ([(bob, [("user", "bob")]),
      (initechGuests, [("org", "initech")]),
      (support, [("org", "initech")]),
      (helpers, [("org", "initech")])] : List (Actor × Scope)) := by decide +kernel

/-- A user with no record has an empty reach. -/
example : dir.reach ⟨"user", "carol"⟩ = [] := by decide

/-! ## Memberships that lead back to the user -/

/-- The directory with one more membership: the group `support` is a member
of alice. A chain now leads from alice back to alice. -/
def looped : Directory := dir.addMembership support alice

/-- No step of a chain leads to the user, so the reach of alice is as it
was. -/
example : looped.reach alice = dir.reach alice := by decide +kernel

/-- Alice is held in her own scope, and not where the group is held. -/
example : ¬ Directory.HeldIn looped alice alice [("org", "acme")] := by decide +kernel

/-- Alice hands on the empty scope and no other. The group `admins`, which
she is a member of directly, is held in the empty scope alone. -/
example : (looped.reach alice).filter (·.1 = admins) = [(admins, [])] := by decide +kernel

/-- Bob reaches alice through the group, and holds her policy in her own
scope. The step to alice is left out of her own reach alone. -/
example : Directory.HeldIn looped bob alice [("user", "alice")] := by decide +kernel

/-! ## The kept copy -/

/-- The faithful copy for bob: the memberships of the actors that the
memberships lead to from bob. It holds nothing of alice. -/
example : Directory.keptCopy memberships bob =
    [(initechGuests, support), (support, helpers), (helpers, support),
     (bob, initechGuests)] := by decide +kernel

/-- The faithful copy for alice holds the membership of the role `lost`,
which has no scope. The copy holds nothing of any record. -/
example : (lost, initech) ∈ Directory.keptCopy memberships alice := by decide +kernel

/-- The copy gives the reach that the memberships give. -/
example : (dir.withMemberships (Directory.keptCopy memberships bob)).reach bob = dir.reach bob := by
  decide +kernel

/-- A faithful copy covers the reach, whatever the records are. -/
example : dir.Covers alice (Directory.keptCopy memberships alice) :=
  Directory.Faithful.covers (dir := dir) Directory.faithful_keptCopy

/-- A smaller copy for alice. It leaves out the membership of the role
`lost`, which alice does not reach. -/
def smaller : List (Actor × Actor) :=
  [(alice, acmeMembers), (acmeMembers, acme), (alice, initechGuests),
   (acmeMembers, support), (initechGuests, support),
   (support, helpers), (helpers, support),
   (alice, admins), (alice, lost)]

/-- The smaller copy covers the reach of alice, and gives the same reach. -/
example : dir.Covers alice smaller := by decide +kernel
example : (dir.withMemberships smaller).reach alice = dir.reach alice := by decide +kernel

/-- It is not the faithful copy. It leaves out the membership of the role
`lost`, which the faithful copy holds, as an example above shows. -/
example : (lost, initech) ∉ smaller := by decide

/-- To cover a reach is enough for a copy to give it, and is not needed. A
copy without alice's membership of the role `lost`, which has no scope,
does not cover her reach, and gives the same reach. -/
example : ¬ dir.Covers alice (smaller.erase (alice, lost)) := by decide +kernel
example : (dir.withMemberships (smaller.erase (alice, lost))).reach alice = dir.reach alice := by
  decide +kernel

/-- The records with the `org_id` of the role `lost` put back. -/
def mendedRecords (actor : Actor) : Option (List (String × Value)) :=
  if actor = lost then some [("org_id", "initech")] else records actor

/-- What the mended records and the same memberships give. -/
def mended : Directory := Directory.ofRecords kinds mendedRecords memberships

/-- Which copies cover a reach depends on the records. With the role
mended, alice reaches the organisation `initech` through it. The smaller
copy no longer covers her reach, and by it she does not reach `initech`. -/
example : Directory.Reaches mended alice initech := by decide +kernel
example : ¬ mended.Covers alice smaller := by decide +kernel
example : ¬ Directory.Reaches (mended.withMemberships smaller) alice initech := by decide +kernel

/-- The faithful copy is the same list, and still gives her reach. -/
example : (mended.withMemberships (Directory.keptCopy memberships alice)).reach alice =
    mended.reach alice := by decide +kernel

/-- The memberships after alice leaves the organisation `acme`: her
membership of its role is removed. -/
def left : Directory :=
  Directory.ofRecords kinds records (memberships.filter (· ≠ (alice, acmeMembers)))

/-- A copy that was made before the membership was removed no longer covers
her reach, for it holds a membership that is gone. By the memberships she
no longer reaches the organisation, and by the copy she still does. -/
example : ¬ Directory.Reaches left alice acme := by decide +kernel
example : ¬ left.Covers alice (Directory.keptCopy memberships alice) := by decide +kernel
example : Directory.Reaches (left.withMemberships (Directory.keptCopy memberships alice))
    alice acme := by decide +kernel

/-! ## An actor whose id is the text `*` -/

/-- A group whose id is the text `*`, and a group with another id. -/
def starGroup : Actor := ⟨"group", "*"⟩
def extraGroup : Actor := ⟨"group", "extra"⟩

/-- The records, with a record for each of the two groups. -/
def starRecords (actor : Actor) : Option (List (String × Value)) :=
  if actor = starGroup ∨ actor = extraGroup then some [] else records actor

/-- What those records give, where bob is a member of the group `*`, and
that group is a member of the organisation `acme`. -/
def withStar : Directory :=
  Directory.ofRecords kinds starRecords ((bob, starGroup) :: (starGroup, acme) :: memberships)

/-- The same with the other group in its place. -/
def withExtra : Directory :=
  Directory.ofRecords kinds starRecords ((bob, extraGroup) :: (extraGroup, acme) :: memberships)

/-- **The group `*` is no actor** (statement 56). It counts as having no
record, and it is in no reach. -/
example : withStar.scope starGroup = none := by decide
example : ¬ Directory.Reaches withStar bob starGroup :=
  Directory.starFree_ofRecords.not_reaches_of_star rfl

/-- **Nothing is reached through it.** Bob's reach is as it was without the
group, and he does not reach the organisation `acme`. Through the group
with another id he does. -/
example : withStar.reach bob = dir.reach bob := by decide +kernel
example : ¬ Directory.Reaches withStar bob acme := by decide +kernel
example : Directory.Reaches withExtra bob acme := by decide +kernel

/-- A user whose id is the text `*`, with a record, and a member of the
group `admins`. -/
def starUser : Actor := ⟨"user", "*"⟩
def userRecords (actor : Actor) : Option (List (String × Value)) :=
  if actor = starUser then some [] else records actor
def withStarUser : Directory :=
  Directory.ofRecords kinds userRecords ((starUser, admins) :: memberships)

/-- **Such a user reaches nothing**, not even itself. -/
example : withStarUser.reach starUser = [] := by decide
example : ¬ Directory.Reaches withStarUser starUser admins :=
  Directory.starFree_ofRecords.not_reaches_of_user_star rfl

/-- A directory that is read from records holds no actor with that id. A
directory that is written by hand may. -/
example : withStarUser.StarFree := Directory.starFree_ofRecords
example : ¬ (Directory.mk (fun _ => some []) []).StarFree :=
  fun hfree => (hfree starUser [] rfl).1 rfl

/-! ## The policy that applies -/

/--
The stored policy of each actor that has one. The members of `acme` load
its notes, and each saves the notes that they wrote: the author is left
open. The guests of `initech` load its notes. The stored policy of the
group `admins` names a key that a policy may not name.
-/
def stored (actor : Actor) : Option StoredPolicy :=
  ([(acmeMembers,
      [([[("cmd", "load"), ("@org_id", "acme")],
         [("cmd", "save"), ("@org_id", "acme"), ("@author_id", .actingUser)]], [])]),
    (initechGuests, [([[("cmd", "load"), ("@org_id", "initech")]], [])]),
    (admins, [([[("userId", "u1")]], [])])] : List (Actor × StoredPolicy)).lookup actor

/-- The policy that each actor owns, for alice. -/
def owned : Actor → Policy := Policy.ownedBy stored alice.id

/-- A note of `acme` that alice wrote, and one that bob wrote. -/
def aliceNote := queryOf [("@org_id", "acme"), ("@author_id", "alice")]
def bobNote := queryOf [("@org_id", "acme"), ("@author_id", "bob")]

/-- The messages that load and that save a note. -/
def loading := queryOf [("cmd", "load")]
def saving := queryOf [("cmd", "save")]

/-- The role of `acme` owns its stored policy as built for alice. -/
example : owned acmeMembers = Policy.ofClauses
    [([[("cmd", "load"), ("@org_id", "acme")],
       [("cmd", "save"), ("@org_id", "acme"), ("@author_id", "alice")]], [])] := by decide

/-- An actor with no stored policy owns the policy that grants nothing. -/
example : owned support = Policy.nothing := by decide

/-- The stored policy of `admins` cannot be defined, so the group owns the
policy that grants nothing. -/
example : (stored admins).map (·.build alice.id) =
    some (.error (.policy (.key "userId"))) := by decide
example : owned admins = Policy.nothing := by decide

/-- The policy that applies to alice lets her load a note of `acme`, and
save one that she wrote. The other policies still count beside the one
that was not built. -/
example : (dir.appliesStored stored alice).AllowsEntity loading (queryOf []) bobNote := by
  decide +kernel
example : (dir.appliesStored stored alice).AllowsEntity saving (queryOf []) aliceNote := by
  decide +kernel
example : ¬ (dir.appliesStored stored alice).AllowsEntity saving (queryOf []) bobNote := by
  decide +kernel

/-- Bob holds no role in `acme`, and the policy that applies to him allows
none of it. -/
example : ¬ (dir.appliesStored stored bob).AllowsEntity loading (queryOf []) bobNote := by
  decide +kernel

/-- With one more membership bob loads the notes of `acme`, and saves the
note that he wrote: the one stored policy is built for him. -/
example : ((dir.addMembership bob acmeMembers).appliesStored stored bob).AllowsEntity saving
    (queryOf []) bobNote := by decide +kernel

/-- The policy that applies can be defined, whatever is stored. -/
example : (dir.appliesStored stored alice).Definable := Directory.definable_appliesStored

end SenecaAccess.ReachExamples
