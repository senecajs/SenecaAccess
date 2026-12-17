import SenecaAccess.Stored
import SenecaAccess.EntityExamples

namespace SenecaAccess.EntityExamples

open Patrun

/-! ## Stored policies -/

/-- Loads notes of `acme`, and saves own unlocked notes (owner left open as `.actingUser`). -/
def members : StoredPolicy :=
  [ ([[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]], []),
    ([[("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@owner", .actingUser)]],
      [[("@locked", true)]]) ]

def bob := queryOf [("@actor.user", "bob")]
def seven := queryOf [("@actor.user", 7)]

def readers : StoredPolicy :=
  [([[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]], [])]

/-- Saves any note of `acme` except the acting user's own. -/
def reviewers : StoredPolicy :=
  [([[("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@org", "acme")]],
    [[("@owner", .actingUser)]])]

/-- Saves any note of `acme` whose `%submitter` is not the acting user. -/
def checkers : StoredPolicy :=
  [([[("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@org", "acme")]],
    [[("%submitter", .actingUser)]])]

example :
    members.hasOpen = true ∧
    members.build "alice" = .ok (members.policy "alice") ∧
    members.build "bob" = .ok (members.policy "bob") ∧
    members.policy "alice" = Policy.ofClauses
      [ ([[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]], []),
        ([[("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@owner", "alice")]],
          [[("@locked", true)]]) ] ∧
    (members.policy "alice").AllowsEntity reading alice colleague ∧
    (members.policy "alice").AllowsEntity saving alice own ∧
    ¬ (members.policy "alice").AllowsEntity saving alice colleague ∧
    (members.policy "bob").AllowsEntity saving bob colleague ∧
    ¬ (members.policy "alice").AllowsEntity saving alice
      (queryOf [("@id", "n1"), ("@owner", "alice"), ("@locked", true)]) := by decide

example :
    (members.policy 7).AllowsEntity saving seven (queryOf [("@id", "n4"), ("@owner", 7)]) ∧
    ¬ (members.policy 7).AllowsEntity saving seven (queryOf [("@id", "n4"), ("@owner", "7")]) ∧
    (members.policy "alice").AllowsEntity saving bob own ∧
    members.build "" = .ok (members.policy "") ∧
    (members.policy "").AllowsEntity saving alice (queryOf [("@id", "n6"), ("@owner", "")]) ∧
    (members.policy "*").AllowsEntity saving alice colleague ∧
    members.build "*" = .error .star ∧
    readers.hasOpen = false ∧
    readers.build "*" = .ok (readers.policy "*") ∧
    readers.policy "*" = readers.policy "alice" ∧
    readers.build "*" = readers.build "alice" := by decide

example :
    (reviewers.policy "alice").AllowsEntity saving alice colleague ∧
    ¬ (reviewers.policy "alice").AllowsEntity saving alice own ∧
    (reviewers.policy 7).AllowsEntity saving seven
      (queryOf [("@id", "n4"), ("@owner", "7"), ("@org", "acme")]) ∧
    ¬ (reviewers.policy 7).AllowsEntity saving seven
      (queryOf [("@id", "n4"), ("@owner", 7), ("@org", "acme")]) ∧
    (checkers.policy "alice").AllowsEntity saving alice
      (queryOf [("@id", "n2"), ("@org", "acme"), ("%submitter", "bob")]) ∧
    ¬ (checkers.policy "alice").AllowsEntity saving alice
      (queryOf [("@id", "n2"), ("@org", "acme"), ("%submitter", "alice")]) ∧
    ¬ (checkers.policy "alice").AllowsEntity saving alice colleague ∧
    ¬ (checkers.policy "bob").AllowsEntity saving bob colleague := by decide

example :
    StoredPattern.fill "alice"
      ([("@priority", 3), ("@weight", 2.5), ("@owner", .actingUser)] : StoredPattern) =
      ([("@priority", 3), ("@weight", 2.5), ("@owner", "alice")] : Pattern) ∧
    StoredPattern.fill "alice" ([("@balance", .value (.number (-3)))] : StoredPattern) =
      ([("@balance", .number (-3))] : Pattern) ∧
    StoredPolicy.build [([[("userId", .actingUser)]], [])] "alice" =
      .error (.policy (.key "userId")) ∧
    StoredPolicy.build [([[("userId", .actingUser)]], [])] "bob" =
      .error (.policy (.key "userId")) ∧
    StoredPolicy.build [([[("@owner", .actingUser), ("@owner", "bob")]], [])] "alice" =
      .error (.policy (.twice "@owner")) ∧
    StoredPolicy.build [([[("@owner", .actingUser), ("@owner", "bob")]], [])] "bob" =
      .error (.policy (.twice "@owner")) ∧
    (StoredPolicy.ofPolicy careful).hasOpen = false ∧
    (((StoredPolicy.ofPolicy careful).policy "alice").AllowsEntity reading alice own ↔
      careful.AllowsEntity reading alice own) ∧
    (StoredPolicy.ofPolicy careful).build "alice" = .ok (Policy.ofClauses careful.clauses) ∧
    (StoredPolicy.ofPolicy (.grant [[("userId", "u1")]])).build "alice" =
      .error (.policy (.key "userId")) := by decide

end SenecaAccess.EntityExamples
