import SenecaAccess.Prepared
import SenecaAccess.StoredExamples

namespace SenecaAccess.EntityExamples

open Patrun

/-! ## The prepared policy -/

/-- A policy of two clauses that grant one pattern between them twice. Anyone loads a
note. And unless it is locked, a note is loaded, and a note of `acme` is saved. -/
def shared : Policy :=
  (Policy.grant [[("cmd", "load"), ("name", "note")]]).union
    ((Policy.grant [[("cmd", "load"), ("name", "note")],
        [("cmd", "save"), ("name", "note"), ("@org", "acme")]]).excluding
      [[("@locked", true)]])

example : shared.Definable := by decide
example : shared.clauses =
    ([ ([[("cmd", "load"), ("name", "note")]], []),
      ([[("cmd", "load"), ("name", "note")],
          [("cmd", "save"), ("name", "note"), ("@org", "acme")]],
        [[("@locked", true)]]) ] : List Clause) := by decide

-- One router holds every granted pattern. The pattern that both clauses grant is held
-- once, with both places.
example : (shared.grantRouter []).entries.length = 2 := by decide
example : (shared.grantRouter []).collect (queryOf [("cmd", "load"), ("name", "note")]) =
    [[1, 0]] := by decide +kernel
example : (shared.grantRouter []).collect
    (queryOf [("cmd", "save"), ("name", "note"), ("@org", "acme")]) = [[1]] := by decide +kernel
example : (shared.grantRouter []).collect (queryOf [("cmd", "remove"), ("name", "note")]) =
    [] := by decide +kernel

-- A stored policy is prepared once, for every user: here `members`, of the stored
-- examples. The router holds the pairs of each granted pattern that have a value, and
-- the data lists the keys left open.
example : (members.grantRouter []).collect (gather saving alice own) =
    [[(1, ["@owner"])]] := by decide +kernel
example : (members.grantRouter []).collect (gather reading alice own) =
    [[(0, [])]] := by decide +kernel

-- `collect` gives the same for a colleague's note. The test of the open key tells the
-- two apart: the note's owner is alice in the one, and bob in the other.
example : (members.grantRouter []).collect (gather saving alice colleague) =
    [[(1, ["@owner"])]] := by decide +kernel
example : gather saving alice own "@owner" = some ("alice" : Value) := by decide
example : gather saving alice colleague "@owner" = some ("bob" : Value) := by decide
example : (members.policy "alice").AllowsEntity saving alice own := by decide
example : ¬ (members.policy "alice").AllowsEntity saving alice colleague := by decide

-- An exclusion is prepared without the keys that were left out. No submitter is passed
-- with the colleague's note, so the exclusion of `checkers`, filled for alice, is held
-- as the empty pattern. Every query matches that, and the save is refused.
example : ((checkers.policy "alice").leftOutKeys (gather saving alice colleague)) =
    ["%submitter"] := by decide
example : withoutKeys ["%submitter"] ([("%submitter", "alice")] : Pattern) = [] := by decide
example : ((Permission.toRouter [] [withoutKeys ["%submitter"] [("%submitter", "alice")]]).find
    (gather saving alice colleague)).isSome = true := by decide
example : ¬ (checkers.policy "alice").AllowsEntity saving alice colleague := by decide

-- The forms are for a policy that can be defined, and the condition is needed. This
-- policy cannot be defined: its exclusion has the empty key. The rule excludes the
-- query. The router of the exclusion finds nothing, so a router for each clause would
-- allow the query.
/-- A policy whose exclusion has the empty key. -/
def emptyKey : Policy := (Policy.grant [[("a", "1")]]).excluding [[("", "x")]]

example : ¬ emptyKey.Definable := by decide
example : ¬ emptyKey.Allows (queryOf [("a", "1"), ("", "x")]) := by decide
example : ((Permission.toRouter [] [[("a", "1")]]).find
    (queryOf [("a", "1"), ("", "x")])).isSome = true := by decide
example : ((Permission.toRouter [] [[("", "x")]]).find
    (queryOf [("a", "1"), ("", "x")])).isSome = false := by decide

-- Nor can this one be defined: its granted pattern gives one key twice, and matches no
-- query. The one router names its clause all the same, for a query that the clause
-- does not grant.
/-- A policy whose granted pattern gives one key twice. -/
def keyTwice : Policy := Policy.grant [[("a", "1"), ("a", "2")]]

example : ¬ keyTwice.Definable := by decide
example : ¬ keyTwice.Allows (queryOf [("a", "2")]) := by decide
example : (keyTwice.grantRouter []).collect (queryOf [("a", "2")]) = [[0]] := by decide +kernel

end SenecaAccess.EntityExamples
