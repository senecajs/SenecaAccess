import SenecaAccess.Prepared
import SenecaAccess.StoredExamples

namespace SenecaAccess.EntityExamples

open Patrun

/-! ## The prepared policy -/

/-- Two clauses sharing a granted pattern (`load note`). -/
def shared : Policy :=
  (Policy.grant [[("cmd", "load"), ("name", "note")]]).union
    ((Policy.grant [[("cmd", "load"), ("name", "note")],
        [("cmd", "save"), ("name", "note"), ("@org", "acme")]]).excluding
      [[("@locked", true)]])

def emptyKey : Policy := (Policy.grant [[("a", "1")]]).excluding [[("", "x")]]
def keyTwice : Policy := Policy.grant [[("a", "1"), ("a", "2")]]

example :
    shared.Definable ∧
    shared.clauses =
      ([ ([[("cmd", "load"), ("name", "note")]], []),
        ([[("cmd", "load"), ("name", "note")],
            [("cmd", "save"), ("name", "note"), ("@org", "acme")]],
          [[("@locked", true)]]) ] : List Clause) ∧
    (shared.grantRouter []).entries.length = 2 ∧
    gather saving alice own "@owner" = some ("alice" : Value) ∧
    gather saving alice colleague "@owner" = some ("bob" : Value) ∧
    (members.policy "alice").AllowsEntity saving alice own ∧
    ¬ (members.policy "alice").AllowsEntity saving alice colleague ∧
    (checkers.policy "alice").leftOutKeys (gather saving alice colleague) = ["%submitter"] ∧
    withoutKeys ["%submitter"] ([("%submitter", "alice")] : Pattern) = [] ∧
    ((Permission.toRouter [] [withoutKeys ["%submitter"] [("%submitter", "alice")]]).find
      (gather saving alice colleague)).isSome = true ∧
    ¬ (checkers.policy "alice").AllowsEntity saving alice colleague := by decide

example :
    ¬ emptyKey.Definable ∧
    ¬ emptyKey.Allows (queryOf [("a", "1"), ("", "x")]) ∧
    ((Permission.toRouter [] [[("a", "1")]]).find
      (queryOf [("a", "1"), ("", "x")])).isSome = true ∧
    ((Permission.toRouter [] [[("", "x")]]).find
      (queryOf [("a", "1"), ("", "x")])).isSome = false ∧
    ¬ keyTwice.Definable ∧
    ¬ keyTwice.Allows (queryOf [("a", "2")]) := by decide

example :
    (shared.grantRouter []).collect (queryOf [("cmd", "load"), ("name", "note")]) = [[1, 0]] ∧
    (shared.grantRouter []).collect
      (queryOf [("cmd", "save"), ("name", "note"), ("@org", "acme")]) = [[1]] ∧
    (shared.grantRouter []).collect (queryOf [("cmd", "remove"), ("name", "note")]) = [] ∧
    (members.grantRouter []).collect (gather saving alice own) = [[(1, ["@owner"])]] ∧
    (members.grantRouter []).collect (gather reading alice own) = [[(0, [])]] ∧
    (members.grantRouter []).collect (gather saving alice colleague) = [[(1, ["@owner"])]] ∧
    (keyTwice.grantRouter []).collect (queryOf [("a", "2")]) = [[0]] := by decide +kernel

end SenecaAccess.EntityExamples
