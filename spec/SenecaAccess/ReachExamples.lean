import SenecaAccess.Applies

/-!
# Worked examples: actors, scopes and a reach

Checks `Kinds.scope`, `NoActor`/`StarFree`, `Directory.reach`/`HeldIn`/`Reaches`,
cycles back to the acting user, `keptCopy`/`Covers`/`Faithful`, and
`appliesStored`.
-/

namespace SenecaAccess.ReachExamples

open Patrun

/-! ## The kinds, and the scope of an actor -/

def kinds : Kinds :=
  [{ name := "org", sort := .carried "org_id" },
   { name := "project", sort := .carried "project_id", requires := ["org"] },
   { name := "user", sort := .carried "user_id" },
   { name := "role", sort := .plain, requires := ["org"] },
   { name := "group", sort := .plain }]

def teams : Kinds :=
  [{ name := "team", sort := .plain, requires := ["group"] },
   { name := "group", sort := .plain }]

def twice : Kinds :=
  [{ name := "org", sort := .carried "org_id" },
   { name := "org", sort := .carried "owner_id" },
   { name := "project", sort := .carried "project_id" }]

example :
    kinds.scope ⟨"org", "acme"⟩ [] = some ([("org", "acme")] : Scope) ∧
    kinds.scope ⟨"project", "website"⟩ [("org_id", "acme")] =
      some ([("org", "acme"), ("project", "website")] : Scope) ∧
    kinds.scope ⟨"role", "members"⟩ [("org_id", "acme")] = some ([("org", "acme")] : Scope) ∧
    kinds.scope ⟨"role", "developers"⟩ [("org_id", "acme"), ("project_id", "website")] =
      some ([("org", "acme"), ("project", "website")] : Scope) ∧
    kinds.scope ⟨"user", "alice"⟩ [] = some ([("user", "alice")] : Scope) ∧
    kinds.scope ⟨"group", "admins"⟩ [] = some ([] : Scope) ∧
    kinds.scope ⟨"role", "members"⟩ [("org_id", "acme"), ("user_id", "alice")] =
      some ([("org", "acme"), ("user", "alice")] : Scope) ∧
    kinds.scope ⟨"role", "members"⟩ [] = none ∧
    kinds.scope ⟨"project", "website"⟩ [] = none ∧
    kinds.scope ⟨"team", "blue"⟩ [("org_id", "acme")] = none := by decide

example :
    teams.scope ⟨"team", "blue"⟩ [("group_id", "helpers")] = none ∧
    twice.scope ⟨"project", "website"⟩ [("org_id", "acme"), ("owner_id", "initech")] =
      some ([("org", "acme"), ("org", "initech"), ("project", "website")] : Scope) ∧
    kinds.NoActor ⟨"group", "*"⟩ [] ∧
    kinds.scope ⟨"group", "*"⟩ [] = none ∧
    kinds.scope ⟨"user", "*"⟩ [] = none ∧
    kinds.recordScope ⟨"project", "website"⟩ [("org_id", "*")] =
      some ([("org", "*"), ("project", "website")] : Scope) ∧
    kinds.NoActor ⟨"project", "website"⟩ [("org_id", "*")] ∧
    kinds.scope ⟨"project", "website"⟩ [("org_id", "*")] = none ∧
    kinds.scope ⟨"role", "members"⟩ [("org_id", "*")] = none ∧
    kinds.scope ⟨"org", "a*"⟩ [] = some ([("org", "a*")] : Scope) := by decide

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

def records (actor : Actor) : Option (List (String × Value)) :=
  ([(alice, []), (bob, []), (acme, []), (initech, []),
    (acmeMembers, [("org_id", "acme")]),
    (initechGuests, [("org_id", "initech")]),
    (lost, []),
    (support, []), (helpers, []), (admins, [])] :
      List (Actor × List (String × Value))).lookup actor

def memberships : List (Actor × Actor) :=
  [(alice, acmeMembers), (acmeMembers, acme), (alice, initechGuests),
   (acmeMembers, support), (initechGuests, support),
   (support, helpers), (helpers, support),
   (alice, admins), (alice, lost), (lost, initech),
   (bob, initechGuests)]

def dir : Directory := Directory.ofRecords kinds records memberships
def looped : Directory := dir.addMembership support alice

def smaller : List (Actor × Actor) :=
  [(alice, acmeMembers), (acmeMembers, acme), (alice, initechGuests),
   (acmeMembers, support), (initechGuests, support),
   (support, helpers), (helpers, support),
   (alice, admins), (alice, lost)]

def mendedRecords (actor : Actor) : Option (List (String × Value)) :=
  if actor = lost then some [("org_id", "initech")] else records actor
def mended : Directory := Directory.ofRecords kinds mendedRecords memberships
def left : Directory :=
  Directory.ofRecords kinds records (memberships.filter (· ≠ (alice, acmeMembers)))

/-! ## The reach, loops, and kept copies -/

example : (dir.reach alice).Nodup := Directory.nodup_reach
example : dir.Covers alice (Directory.keptCopy memberships alice) :=
  Directory.Faithful.covers (dir := dir) Directory.faithful_keptCopy
example : dir.reach ⟨"user", "carol"⟩ = [] ∧ (lost, initech) ∉ smaller := by decide

example :
    dir.reach alice =
      ([(alice, [("user", "alice")]),
        (acmeMembers, [("org", "acme")]),
        (initechGuests, [("org", "initech")]),
        (admins, []),
        (acme, [("org", "acme")]),
        (support, [("org", "acme")]),
        (support, [("org", "initech")]),
        (helpers, [("org", "acme")]),
        (helpers, [("org", "initech")])] : List (Actor × Scope)) ∧
    Directory.HeldIn dir alice acmeMembers [("org", "acme")] ∧
    Directory.Reaches dir alice acme ∧
    Directory.HeldIn dir alice support [("org", "acme")] ∧
    Directory.HeldIn dir alice support [("org", "initech")] ∧
    ¬ Directory.HeldIn dir alice support [] ∧
    Directory.HeldIn dir alice admins [] ∧
    Directory.HeldIn dir alice helpers [("org", "initech")] ∧
    ¬ Directory.Reaches dir alice lost ∧
    ¬ Directory.Reaches dir alice initech ∧
    dir.reach bob =
      ([(bob, [("user", "bob")]),
        (initechGuests, [("org", "initech")]),
        (support, [("org", "initech")]),
        (helpers, [("org", "initech")])] : List (Actor × Scope)) := by decide +kernel

example :
    looped.reach alice = dir.reach alice ∧
    ¬ Directory.HeldIn looped alice alice [("org", "acme")] ∧
    (looped.reach alice).filter (·.1 = admins) = [(admins, [])] ∧
    Directory.HeldIn looped bob alice [("user", "alice")] ∧
    Directory.keptCopy memberships bob =
      [(initechGuests, support), (support, helpers), (helpers, support), (bob, initechGuests)] ∧
    (lost, initech) ∈ Directory.keptCopy memberships alice ∧
    (dir.withMemberships (Directory.keptCopy memberships bob)).reach bob = dir.reach bob := by
  decide +kernel

example :
    dir.Covers alice smaller ∧
    (dir.withMemberships smaller).reach alice = dir.reach alice ∧
    ¬ dir.Covers alice (smaller.erase (alice, lost)) ∧
    (dir.withMemberships (smaller.erase (alice, lost))).reach alice = dir.reach alice ∧
    Directory.Reaches mended alice initech ∧
    ¬ mended.Covers alice smaller ∧
    ¬ Directory.Reaches (mended.withMemberships smaller) alice initech ∧
    (mended.withMemberships (Directory.keptCopy memberships alice)).reach alice =
      mended.reach alice ∧
    ¬ Directory.Reaches left alice acme ∧
    ¬ left.Covers alice (Directory.keptCopy memberships alice) ∧
    Directory.Reaches (left.withMemberships (Directory.keptCopy memberships alice)) alice acme := by
  decide +kernel

/-! ## An actor whose id is the text `*` -/

def starGroup : Actor := ⟨"group", "*"⟩
def extraGroup : Actor := ⟨"group", "extra"⟩
def starRecords (actor : Actor) : Option (List (String × Value)) :=
  if actor = starGroup ∨ actor = extraGroup then some [] else records actor
def withStar : Directory :=
  Directory.ofRecords kinds starRecords ((bob, starGroup) :: (starGroup, acme) :: memberships)
def withExtra : Directory :=
  Directory.ofRecords kinds starRecords ((bob, extraGroup) :: (extraGroup, acme) :: memberships)

def starUser : Actor := ⟨"user", "*"⟩
def userRecords (actor : Actor) : Option (List (String × Value)) :=
  if actor = starUser then some [] else records actor
def withStarUser : Directory :=
  Directory.ofRecords kinds userRecords ((starUser, admins) :: memberships)

example : withStar.scope starGroup = none ∧ withStarUser.reach starUser = [] := by decide
example : ¬ Directory.Reaches withStar bob starGroup :=
  Directory.starFree_ofRecords.not_reaches_of_star rfl
example : ¬ Directory.Reaches withStarUser starUser admins :=
  Directory.starFree_ofRecords.not_reaches_of_user_star rfl
example : withStarUser.StarFree := Directory.starFree_ofRecords
example : ¬ (Directory.mk (fun _ => some []) []).StarFree :=
  fun hfree => (hfree starUser [] rfl).1 rfl

example :
    withStar.reach bob = dir.reach bob ∧
    ¬ Directory.Reaches withStar bob acme ∧
    Directory.Reaches withExtra bob acme := by decide +kernel

/-! ## The policy that applies -/

def stored (actor : Actor) : Option StoredPolicy :=
  ([(acmeMembers,
      [([[("cmd", "load"), ("@org_id", "acme")],
         [("cmd", "save"), ("@org_id", "acme"), ("@author_id", .actingUser)]], [])]),
    (initechGuests, [([[("cmd", "load"), ("@org_id", "initech")]], [])]),
    (admins, [([[("userId", "u1")]], [])])] : List (Actor × StoredPolicy)).lookup actor

def owned : Actor → Policy := Policy.ownedBy stored alice.id
def aliceNote := queryOf [("@org_id", "acme"), ("@author_id", "alice")]
def bobNote := queryOf [("@org_id", "acme"), ("@author_id", "bob")]
def loading := queryOf [("cmd", "load")]
def saving := queryOf [("cmd", "save")]

example : (dir.appliesStored stored alice).Definable := Directory.definable_appliesStored

example :
    owned acmeMembers = Policy.ofClauses
      [([[("cmd", "load"), ("@org_id", "acme")],
         [("cmd", "save"), ("@org_id", "acme"), ("@author_id", "alice")]], [])] ∧
    owned support = Policy.nothing ∧
    (stored admins).map (·.build alice.id) = some (.error (.policy (.key "userId"))) ∧
    owned admins = Policy.nothing := by decide

example :
    (dir.appliesStored stored alice).AllowsEntity loading (queryOf []) bobNote ∧
    (dir.appliesStored stored alice).AllowsEntity saving (queryOf []) aliceNote ∧
    ¬ (dir.appliesStored stored alice).AllowsEntity saving (queryOf []) bobNote ∧
    ¬ (dir.appliesStored stored bob).AllowsEntity loading (queryOf []) bobNote ∧
    ((dir.addMembership bob acmeMembers).appliesStored stored bob).AllowsEntity saving
      (queryOf []) bobNote := by decide +kernel

end SenecaAccess.ReachExamples
