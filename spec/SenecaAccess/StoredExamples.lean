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

-- Built for alice, it is the policy with her id where the value was left open. It is
-- built for bob in the same way.
example : members.build "alice" = .ok (members.policy "alice") := by decide
example : members.build "bob" = .ok (members.policy "bob") := by decide
example : members.policy "alice" = Policy.ofClauses
    [ ([[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]], []),
      ([[("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@owner", "alice")]],
        [[("@locked", true)]]) ] := by decide

/-- What is known about bob. -/
def bob := queryOf [("@actor.user", "bob")]

-- Alice loads a note of `acme`, whoever owns it. She saves her own note, and not a
-- colleague's. Bob saves his, by the policy that the same stored policy gives for him.
example : (members.policy "alice").AllowsEntity reading alice colleague := by decide
example : (members.policy "alice").AllowsEntity saving alice own := by decide
example : ¬ (members.policy "alice").AllowsEntity saving alice colleague := by decide
example : (members.policy "bob").AllowsEntity saving bob colleague := by decide

-- A locked note is not saved, by its owner or by anyone.
example : ¬ (members.policy "alice").AllowsEntity saving alice
    (queryOf [("@id", "n1"), ("@owner", "alice"), ("@locked", true)]) := by decide

/-- What is known about a user whose id is the number 7. -/
def seven := queryOf [("@actor.user", 7)]

-- An id that is a number is filled as a number, and matches no text.
example : (members.policy 7).AllowsEntity saving seven
    (queryOf [("@id", "n4"), ("@owner", 7)]) := by decide
example : ¬ (members.policy 7).AllowsEntity saving seven
    (queryOf [("@id", "n4"), ("@owner", "7")]) := by decide

-- The id is an argument of the building, and nothing here ties it to the actor of the
-- check. The policy built for alice, asked with bob's facts, answers as it does for her.
example : (members.policy "alice").AllowsEntity saving bob own := by decide

-- The empty text is an id like any other.
example : members.build "" = .ok (members.policy "") := by decide
example : (members.policy "").AllowsEntity saving alice
    (queryOf [("@id", "n6"), ("@owner", "")]) := by decide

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
example : readers.build "*" = readers.build "alice" := by decide

/-- A stored policy with an open value in an exclusion: a member saves any note of
`acme` but their own. -/
def reviewers : StoredPolicy :=
  [([[("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@org", "acme")]],
    [[("@owner", .actingUser)]])]

-- Alice saves a colleague's note, and not her own.
example : (reviewers.policy "alice").AllowsEntity saving alice colleague := by decide
example : ¬ (reviewers.policy "alice").AllowsEntity saving alice own := by decide

-- The id is compared as a value. Built for the number 7, the exclusion does not apply
-- to a note that holds its owner as the text `7`: that user saves their own note.
example : (reviewers.policy 7).AllowsEntity saving seven
    (queryOf [("@id", "n4"), ("@owner", "7"), ("@org", "acme")]) := by decide
example : ¬ (reviewers.policy 7).AllowsEntity saving seven
    (queryOf [("@id", "n4"), ("@owner", 7), ("@org", "acme")]) := by decide

/-- An exclusion that leaves a derived value open: a member saves any note of `acme`
that they did not submit. -/
def checkers : StoredPolicy :=
  [([[("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@org", "acme")]],
    [[("%submitter", .actingUser)]])]

-- Where the calling code passes the derived value, the exclusion applies to the
-- submitter alone. Where it leaves the value out, the pair counts as met, and every
-- user is refused.
example : (checkers.policy "alice").AllowsEntity saving alice
    (queryOf [("@id", "n2"), ("@org", "acme"), ("%submitter", "bob")]) := by decide
example : ¬ (checkers.policy "alice").AllowsEntity saving alice
    (queryOf [("@id", "n2"), ("@org", "acme"), ("%submitter", "alice")]) := by decide
example : ¬ (checkers.policy "alice").AllowsEntity saving alice colleague := by decide
example : ¬ (checkers.policy "bob").AllowsEntity saving bob colleague := by decide

-- A numeral or a decimal is written in a stored pattern as it is in a pattern. A
-- negative number is written with its constructors.
example : StoredPattern.fill "alice"
      ([("@priority", 3), ("@weight", 2.5), ("@owner", .actingUser)] : StoredPattern) =
    ([("@priority", 3), ("@weight", 2.5), ("@owner", "alice")] : Pattern) := by decide
example : StoredPattern.fill "alice" ([("@balance", .value (.number (-3)))] : StoredPattern) =
    ([("@balance", .number (-3))] : Pattern) := by decide

-- A stored policy that cannot be defined is not built, for alice or for bob: one that
-- names a key a policy may not name, or one whose pattern gives a key twice, an open
-- value included. It is so for every user (`StoredPolicy.build_eq_ok_iff`,
-- `StoredPolicy.definable_policy_congr`).
example : StoredPolicy.build [([[("userId", .actingUser)]], [])] "alice" =
    .error (.policy (.key "userId")) := by decide
example : StoredPolicy.build [([[("userId", .actingUser)]], [])] "bob" =
    .error (.policy (.key "userId")) := by decide
example : StoredPolicy.build [([[("@owner", .actingUser), ("@owner", "bob")]], [])] "alice" =
    .error (.policy (.twice "@owner")) := by decide
example : StoredPolicy.build [([[("@owner", .actingUser), ("@owner", "bob")]], [])] "bob" =
    .error (.policy (.twice "@owner")) := by decide

-- Every policy can be stored, with no value left open. Its policy for a user answers as
-- the policy does, and it is built, since `careful` can be defined.
example : (StoredPolicy.ofPolicy careful).hasOpen = false := by decide
example : ((StoredPolicy.ofPolicy careful).policy "alice").AllowsEntity reading alice own ↔
    careful.AllowsEntity reading alice own := by decide
example : (StoredPolicy.ofPolicy careful).build "alice" =
    .ok (Policy.ofClauses careful.clauses) := by decide

-- A policy that cannot be defined is stored all the same, and is then not built.
example : (StoredPolicy.ofPolicy (.grant [[("userId", "u1")]])).build "alice" =
    .error (.policy (.key "userId")) := by decide

end SenecaAccess.EntityExamples
