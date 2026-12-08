import SenecaAccess.Policy
import SenecaAccess.Found

/-!
# Worked examples

The rule applied to concrete queries. A query is written with patrun's
`queryOf`, from its pairs, and a pattern as its list of pairs, each key
given once (see the module doc of `SenecaAccess.Query` for any other list).
The pattern value `"*"` is the star (`Patrun.star`).

Each example is a proof by `decide`. Lean runs the rule's decision
procedure in its kernel and accepts the example only if the answer comes
out as stated, so the build fails if any example is false.
-/

namespace SenecaAccess.Examples

open Patrun

/-!
## Queries from pairs
-/

-- A key that is not listed has no value.
example : queryOf [("cmd", "load")] "name" = none := by decide

-- `queryOf` takes the first listing of a key. The examples list each key once, as a
-- message has each property once.
example : queryOf [("cmd", "load"), ("cmd", "save")] "cmd" = some "load" := by decide

-- By patrun's reading of an object, the message `{ id: 7, ok: true }` is this query: `id`
-- holds the number and `ok` the boolean. A pattern asks for each as what it is.
example : Permission.Permits [[("id", 7), ("ok", true)]]
    (queryOf [("id", 7), ("ok", true)]) := by decide

-- A value keeps its type. A pattern that asks for the string `"7"`, or for the string
-- `"true"`, does not match that message, and a pattern with the number does not match a
-- message that holds the string.
example : ¬ Permission.Permits [[("id", "7")]] (queryOf [("id", 7), ("ok", true)]) := by decide
example : ¬ Permission.Permits [[("ok", "true")]] (queryOf [("id", 7), ("ok", true)]) := by
  decide
example : ¬ Permission.Permits [[("id", 7)]] (queryOf [("id", "7")]) := by decide

-- One number is one value, however it is written: `7.0` is `7`.
example : Permission.Permits [[("id", 7.0)]] (queryOf [("id", 7)]) := by decide

-- The star is the string `*`, and it takes a value of any type.
example : Permission.Permits [[("id", "*"), ("ok", "*")]]
    (queryOf [("id", 7), ("ok", true)]) := by decide

/-!
## The core rule: what a permission permits
-/

/-- Alice's permission. She may load any entity, and may save notes. -/
def alice : Permission :=
  [ [("sys", "entity"), ("cmd", "load")],
    [("sys", "entity"), ("cmd", "save"), ("name", "note")] ]

/-- Root's permission. It holds the empty pattern, and so permits anything. -/
def root : Permission := [ [] ]

/-- Mallory's permission. It holds no pattern. -/
def mallory : Permission := []

-- A query with exactly the pairs of a pattern alice holds is permitted.
example : alice.Permits (queryOf [("sys", "entity"), ("cmd", "load")]) := by decide

-- Values for keys beyond those the pattern names are ignored.
example : alice.Permits (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "order")]) := by
  decide

-- The order in which a query lists its pairs makes no difference.
example : alice.Permits (queryOf [("name", "order"), ("cmd", "load"), ("sys", "entity")]) := by
  decide

-- Alice's second pattern asks for `name` to be `note`, and nothing else will do.
example : alice.Permits (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")]) := by
  decide
example : ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "order")]) := by
  decide
example : ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "save")]) := by decide

-- No pattern alice holds is met by a `remove`.
example : ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) := by
  decide

-- Values are compared exactly.
example : ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "LOAD")]) := by decide

-- A query that lacks a value every pattern asks for is not permitted.
example : ¬ alice.Permits (queryOf [("sys", "entity")]) := by decide
example : ¬ alice.Permits (queryOf []) := by decide

-- The empty pattern matches every query, the query with no values included.
example : root.Permits (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) := by
  decide
example : root.Permits (queryOf []) := by decide

-- Default deny: a permission with no patterns permits nothing.
example : ¬ mallory.Permits (queryOf [("sys", "entity"), ("cmd", "load")]) := by decide
example : ¬ mallory.Permits (queryOf []) := by decide

/-!
## The star: a grant that asks for presence
-/

/-- A permission to load an entity of any name, as long as the name is given. -/
def anyName : Permission := [ [("sys", "entity"), ("cmd", "load"), ("name", "*")] ]

-- The star takes any value.
example : anyName.Permits (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note")]) := by
  decide
example : anyName.Permits (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "order")]) := by
  decide

-- The star does not take a missing value: the key must be present.
example : ¬ anyName.Permits (queryOf [("sys", "entity"), ("cmd", "load")]) := by decide

-- The text `*` is a value like any other, and the star takes it too. No pattern can ask
-- for that text alone: written in a pattern, `*` is the star.
example : anyName.Permits (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "*")]) := by
  decide

-- An exact value is not the star: alice's save pattern does not take the text `*`.
example : ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "*")]) := by
  decide

/-!
## Policies: one grant
-/

-- A policy that is one grant answers as its permission does.
example : (Policy.grant alice).Allows (queryOf [("sys", "entity"), ("cmd", "load")]) := by decide
example : ¬ (Policy.grant alice).Allows (queryOf [("sys", "entity"), ("cmd", "remove")]) := by
  decide
example : ¬ (Policy.grant mallory).Allows (queryOf []) := by decide

/-!
## Policies: merging and excluding

Two roles. An editor may load and save any entity, apart from the audit
log. An admin may do anything.
-/

/-- What an editor is granted: loading and saving any entity. -/
def editing : Permission :=
  [ [("sys", "entity"), ("cmd", "load")],
    [("sys", "entity"), ("cmd", "save")] ]

/-- What an editor is kept from: the audit log. -/
def auditLog : Permission := [ [("name", "audit")] ]

/-- The editor role: its grants, apart from the audit log. -/
def editor : Policy := (Policy.grant editing).excluding auditLog

/-- The admin role: everything. -/
def admin : Policy := Policy.grant root

-- An editor may save a note, and may not save to the audit log.
example : editor.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")]) := by
  decide
example : ¬ editor.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by
  decide

-- An exclusion takes away. It grants nothing: a `remove` is still refused.
example : ¬ editor.Allows (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) := by
  decide

/-- An actor who holds both roles: the merge of the two. -/
def editorAndAdmin : Policy := editor.union admin

-- The exclusion belongs to the editor role alone. The admin role still allows the audit log.
example : editorAndAdmin.Allows
    (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by decide

-- The order of a merge makes no difference.
example : (admin.union editor).Allows
    (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by decide

/-- The same two roles, under a rule for everybody: audit entries are never removed. -/
def guarded : Policy :=
  editorAndAdmin.excluding [ [("name", "audit"), ("cmd", "remove")] ]

-- An exclusion around a merge applies to every part of it, the admin role included.
example : ¬ guarded.Allows
    (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "audit")]) := by decide
example : guarded.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by
  decide
example : guarded.Allows (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) := by
  decide

-- Nesting adds nothing. The same policy is a flat list of two clauses. These are the
-- grants of the two clauses, and then what is excluded from each.
example : guarded.clauses.map (·.1) = [editing, root] := by decide
example : guarded.clauses.map (·.2) =
    ([ [ [("name", "audit")], [("name", "audit"), ("cmd", "remove")] ],
      [ [("name", "audit"), ("cmd", "remove")] ] ] : List Permission) := by decide

/-!
## Policies: an exclusion needs the facts it tests
-/

-- A query that does not say which entity it is for is not caught by the exclusion.
-- With an exclusion, leaving a property out can turn a refusal into a yes.
example : editor.Allows (queryOf [("sys", "entity"), ("cmd", "save")]) := by decide
example : ¬ editor.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by
  decide

/-!
## Policies: an exclusion with the star requires absence
-/

/-- Saving any entity, as long as it has no `private` key at all. -/
def unflagged : Policy :=
  (Policy.grant [ [("sys", "entity"), ("cmd", "save")] ]).excluding [ [("private", "*")] ]

-- With no `private` key, the save is allowed.
example : unflagged.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")]) := by
  decide

-- With a `private` key, whatever its value, it is refused.
example : ¬ unflagged.Allows
    (queryOf [("sys", "entity"), ("cmd", "save"), ("private", "yes")]) := by decide
example : ¬ unflagged.Allows
    (queryOf [("sys", "entity"), ("cmd", "save"), ("private", "no")]) := by decide
example : ¬ unflagged.Allows
    (queryOf [("sys", "entity"), ("cmd", "save"), ("private", "")]) := by decide

/-!
## The found value: a router

Patterns that hold data are a patrun router. Here each pattern holds the
source of a grant. The found value is what the router's `find` answers.
-/

/-- Three grants, each with its source, added to a router with no key order. -/
def sources : Router String :=
  (((Router.empty [] : Router String)
    |>.add [("sys", "entity"), ("cmd", "load")] (some "role reader"))
    |>.add [("sys", "entity"), ("cmd", "save"), ("name", "note")] (some "role author"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "*")] (some "named load")

-- Only the two-pair pattern matches a load with no name.
example : sources.find (queryOf [("sys", "entity"), ("cmd", "load")]) = some "role reader" := by
  decide

-- With a name, the three-pair pattern with the star matches too, and it has more pairs.
example : sources.find (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "order")]) =
    some "named load" := by decide

-- Nothing is found exactly when the router's patterns, as a permission, do not permit
-- the query.
example : sources.find (queryOf [("sys", "entity"), ("cmd", "remove")]) = none := by decide
example : ¬ (Permission.ofRouter sources).Permits
    (queryOf [("sys", "entity"), ("cmd", "remove")]) := by decide

-- The same pattern added twice keeps the data added last.
example : (sources.add [("cmd", "load"), ("sys", "entity")] (some "role auditor")).find
    (queryOf [("sys", "entity"), ("cmd", "load")]) = some "role auditor" := by decide

-- An earlier pair decides before a later one. At `a` the exact value comes before the
-- star, though `b` comes before `c`, so `a: 1, c: x` is found, in either order of adding.
example : Before [] [("a", "1"), ("c", "x")] [("a", "*"), ("b", "x")] := by decide
example : (((Router.empty [] : Router String)
    |>.add [("a", "*"), ("b", "x")] (some "any a, b x"))
    |>.add [("a", "1"), ("c", "x")] (some "a 1, c x")).find
      (queryOf [("a", "1"), ("b", "x"), ("c", "x")]) = some "a 1, c x" := by decide
example : (((Router.empty [] : Router String)
    |>.add [("a", "1"), ("c", "x")] (some "a 1, c x"))
    |>.add [("a", "*"), ("b", "x")] (some "any a, b x")).find
      (queryOf [("a", "1"), ("b", "x"), ("c", "x")]) = some "a 1, c x" := by decide

-- Removing a pattern leaves it holding nothing, so nothing is found for a query that
-- only it matched. `held` is what `remove` answers in patrun's ports: whether the
-- pattern held data.
example : (sources.remove [("sys", "entity"), ("cmd", "load")]).find
    (queryOf [("sys", "entity"), ("cmd", "load")]) = none := by decide
example : sources.held [("sys", "entity"), ("cmd", "load")] = true := by decide
example : (sources.remove [("sys", "entity"), ("cmd", "load")]).held
    [("sys", "entity"), ("cmd", "load")] = false := by decide

/-!
## A permission held in a router

A router stores a pattern in canonical form (`canon`). An object cannot give
a key twice, and the permissions in these examples give each key once, so the
stored form matches the same queries.
-/

-- A list that gives a key two different exact values asks for both, and so matches no
-- query.
example : ¬ Matches [("a", "1"), ("a", "2")] (queryOf [("a", "2")]) := by decide

-- With the star as the second value, the list asks only for the exact one.
example : Matches [("a", "1"), ("a", "*")] (queryOf [("a", "1")]) := by decide

-- Stored by a router, it is the pattern with the value given last, which does match.
example : canon [] [("a", "1"), ("a", "2")] = ([("a", "2")] : Pattern) := by decide
example : Matches (canon [] [("a", "1"), ("a", "2")]) (queryOf [("a", "2")]) := by decide

-- A router stores the keys of a pattern in its key order, given in any order.
example : canon [] [("sys", "entity"), ("cmd", "load")] =
    ([("cmd", "load"), ("sys", "entity")] : Pattern) := by decide

-- Alice's permission is well keyed. A permission with a pattern that gives a key twice
-- is not.
example : alice.WellKeyed := by decide
example : ¬ Permission.WellKeyed [[("a", "1"), ("a", "2")]] := by decide

-- Alice's permission held in a router finds something for a query she is permitted, and
-- nothing for one she is not.
example : ((alice.toRouter []).find
    (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")])).isSome := by decide
example : (alice.toRouter []).find
    (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "order")]) = none := by decide

-- The key order makes no difference to whether something is found.
example : ((alice.toRouter ["name"]).find
    (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "order")])).isSome := by decide

end SenecaAccess.Examples
