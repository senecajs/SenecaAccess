import SenecaAccess.Stored
import SenecaAccess.EntityExamples

namespace SenecaAccess.EntityExamples

open Patrun

/-! ## Stored policies -/

/-- A stored policy with two clauses. A member loads the notes of `acme`. And a member
saves a note that they own, unless it is locked: the owner is left open, so the one stored
policy serves every user. -/
def members : StoredPolicy :=
  [ ([[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]], []),
    ([[("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@owner", .actingUser)]],
      [[("@locked", true)]]) ]

-- It has an open value.
example : members.hasOpen = true := by decide

-- Built for alice, it is the policy with her id where the value was left open.
example : members.build "alice" = .ok (members.policy "alice") := by decide
example : members.policy "alice" = Policy.ofClauses
    [ ([[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]], []),
      ([[("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@owner", "alice")]],
        [[("@locked", true)]]) ] := by decide

/-- What is known about bob. -/
def bob := queryOf [("@actor.user", "bob")]

-- Alice saves her own note, and not a colleague's. Bob saves his, by the policy that
-- the same stored policy gives for him.
example : (members.policy "alice").AllowsEntity saving alice own := by decide
example : ¬ (members.policy "alice").AllowsEntity saving alice colleague := by decide
example : (members.policy "bob").AllowsEntity saving bob colleague := by decide

-- An id that is a number is filled as a number, and matches no text.
example : (members.policy 7).AllowsEntity saving alice
    (queryOf [("@id", "n4"), ("@owner", 7)]) := by decide
example : ¬ (members.policy 7).AllowsEntity saving alice
    (queryOf [("@id", "n4"), ("@owner", "7")]) := by decide

-- For a user whose id is the text `*`, the filled pattern would take every owner. So
-- the stored policy is not built for that user.
example : (members.policy "*").AllowsEntity saving alice colleague := by decide
example : members.build "*" = .error .star := by decide

-- A stored policy with no open value is built for that user as for any other.
def readers : StoredPolicy :=
  [([[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]], [])]

example : readers.hasOpen = false := by decide
example : readers.build "*" = .ok (readers.policy "*") := by decide
example : readers.policy "*" = readers.policy "alice" := by decide

-- A stored policy that cannot be defined is not built, for any user: one that names a
-- key a policy may not name, or one whose pattern gives a key twice, an open value
-- included.
example : StoredPolicy.build [([[("userId", .actingUser)]], [])] "alice" =
    .error (.policy (.key "userId")) := by decide
example : StoredPolicy.build [([[("@owner", .actingUser), ("@owner", "bob")]], [])] "alice" =
    .error (.policy (.twice "@owner")) := by decide

-- Every policy can be stored, with no value left open, and what is built from it answers
-- as the policy does.
example : (StoredPolicy.ofPolicy careful).hasOpen = false := by decide
example : ((StoredPolicy.ofPolicy careful).policy "alice").AllowsEntity reading alice own ↔
    careful.AllowsEntity reading alice own := by decide

end SenecaAccess.EntityExamples
