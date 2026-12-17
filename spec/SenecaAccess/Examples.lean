import SenecaAccess.Policy
import SenecaAccess.Found

/-!
# Worked examples

Checks `queryOf`, typed values, `Permission.Permits`, `Patrun.star`, `Policy`
(`grant`, `union`, `excluding`, `clauses`), `Router` (`find`, `Before`, `remove`,
`held`), and canonical patterns (`canon`, `WellKeyed`, `toRouter`).
-/

namespace SenecaAccess.Examples

open Patrun

/-! ## Queries from pairs -/

example :
    queryOf [("cmd", "load")] "name" = none ∧
    queryOf [("cmd", "load"), ("cmd", "save")] "cmd" = some "load" ∧
    Permission.Permits [[("id", 7), ("ok", true)]] (queryOf [("id", 7), ("ok", true)]) ∧
    ¬ Permission.Permits [[("id", "7")]] (queryOf [("id", 7), ("ok", true)]) ∧
    ¬ Permission.Permits [[("ok", "true")]] (queryOf [("id", 7), ("ok", true)]) ∧
    ¬ Permission.Permits [[("id", 7)]] (queryOf [("id", "7")]) ∧
    Permission.Permits [[("id", 7.0)]] (queryOf [("id", 7)]) ∧
    Permission.Permits [[("id", "*"), ("ok", "*")]] (queryOf [("id", 7), ("ok", true)]) := by
  decide

/-! ## The core rule and the star -/

def alice : Permission :=
  [ [("sys", "entity"), ("cmd", "load")],
    [("sys", "entity"), ("cmd", "save"), ("name", "note")] ]
def root : Permission := [ [] ]
def mallory : Permission := []
def anyName : Permission := [ [("sys", "entity"), ("cmd", "load"), ("name", "*")] ]

example :
    alice.Permits (queryOf [("sys", "entity"), ("cmd", "load")]) ∧
    alice.Permits (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "order")]) ∧
    alice.Permits (queryOf [("name", "order"), ("cmd", "load"), ("sys", "entity")]) ∧
    alice.Permits (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")]) ∧
    ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "order")]) ∧
    ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "save")]) ∧
    ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) ∧
    ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "LOAD")]) ∧
    ¬ alice.Permits (queryOf [("sys", "entity")]) ∧
    ¬ alice.Permits (queryOf []) := by decide

example :
    root.Permits (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) ∧
    root.Permits (queryOf []) ∧
    ¬ mallory.Permits (queryOf [("sys", "entity"), ("cmd", "load")]) ∧
    ¬ mallory.Permits (queryOf []) ∧
    anyName.Permits (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note")]) ∧
    anyName.Permits (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "order")]) ∧
    ¬ anyName.Permits (queryOf [("sys", "entity"), ("cmd", "load")]) ∧
    anyName.Permits (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "*")]) ∧
    ¬ alice.Permits (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "*")]) := by decide

/-! ## Policies: grant, union, and excluding -/

def editing : Permission :=
  [ [("sys", "entity"), ("cmd", "load")],
    [("sys", "entity"), ("cmd", "save")] ]
def auditLog : Permission := [ [("name", "audit")] ]
def editor : Policy := (Policy.grant editing).excluding auditLog
def admin : Policy := Policy.grant root
def editorAndAdmin : Policy := editor.union admin
def guarded : Policy := editorAndAdmin.excluding [ [("name", "audit"), ("cmd", "remove")] ]
def unflagged : Policy :=
  (Policy.grant [ [("sys", "entity"), ("cmd", "save")] ]).excluding [ [("private", "*")] ]

example :
    (Policy.grant alice).Allows (queryOf [("sys", "entity"), ("cmd", "load")]) ∧
    ¬ (Policy.grant alice).Allows (queryOf [("sys", "entity"), ("cmd", "remove")]) ∧
    ¬ (Policy.grant mallory).Allows (queryOf []) ∧
    editor.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")]) ∧
    ¬ editor.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) ∧
    ¬ editor.Allows (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) ∧
    editorAndAdmin.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) ∧
    (admin.union editor).Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) ∧
    ¬ guarded.Allows (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "audit")]) ∧
    guarded.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) ∧
    guarded.Allows (queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) := by decide

example :
    guarded.clauses.map (·.1) = [editing, root] ∧
    guarded.clauses.map (·.2) =
      ([ [ [("name", "audit")], [("name", "audit"), ("cmd", "remove")] ],
        [ [("name", "audit"), ("cmd", "remove")] ] ] : List Permission) ∧
    -- Exclusions only catch facts present in the query; `*` excludes any presence.
    editor.Allows (queryOf [("sys", "entity"), ("cmd", "save")]) ∧
    ¬ editor.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) ∧
    unflagged.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")]) ∧
    ¬ unflagged.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("private", "yes")]) ∧
    ¬ unflagged.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("private", "no")]) ∧
    ¬ unflagged.Allows (queryOf [("sys", "entity"), ("cmd", "save"), ("private", "")]) := by decide

/-! ## The found value: routers and canonical patterns -/

def sources : Router String :=
  (((Router.empty [] : Router String)
    |>.add [("sys", "entity"), ("cmd", "load")] (some "role reader"))
    |>.add [("sys", "entity"), ("cmd", "save"), ("name", "note")] (some "role author"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "*")] (some "named load")

example :
    sources.find (queryOf [("sys", "entity"), ("cmd", "load")]) = some "role reader" ∧
    sources.find (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "order")]) =
      some "named load" ∧
    sources.find (queryOf [("sys", "entity"), ("cmd", "remove")]) = none ∧
    ¬ (Permission.ofRouter sources).Permits (queryOf [("sys", "entity"), ("cmd", "remove")]) ∧
    (sources.add [("cmd", "load"), ("sys", "entity")] (some "role auditor")).find
      (queryOf [("sys", "entity"), ("cmd", "load")]) = some "role auditor" ∧
    Before [] [("a", "1"), ("c", "x")] [("a", "*"), ("b", "x")] ∧
    (((Router.empty [] : Router String)
      |>.add [("a", "*"), ("b", "x")] (some "any a, b x"))
      |>.add [("a", "1"), ("c", "x")] (some "a 1, c x")).find
        (queryOf [("a", "1"), ("b", "x"), ("c", "x")]) = some "a 1, c x" ∧
    (((Router.empty [] : Router String)
      |>.add [("a", "1"), ("c", "x")] (some "a 1, c x"))
      |>.add [("a", "*"), ("b", "x")] (some "any a, b x")).find
        (queryOf [("a", "1"), ("b", "x"), ("c", "x")]) = some "a 1, c x" ∧
    (sources.remove [("sys", "entity"), ("cmd", "load")]).find
      (queryOf [("sys", "entity"), ("cmd", "load")]) = none ∧
    sources.held [("sys", "entity"), ("cmd", "load")] = true ∧
    (sources.remove [("sys", "entity"), ("cmd", "load")]).held
      [("sys", "entity"), ("cmd", "load")] = false := by decide

example :
    ¬ Matches [("a", "1"), ("a", "2")] (queryOf [("a", "2")]) ∧
    Matches [("a", "1"), ("a", "*")] (queryOf [("a", "1")]) ∧
    canon [] [("a", "1"), ("a", "2")] = ([("a", "2")] : Pattern) ∧
    Matches (canon [] [("a", "1"), ("a", "2")]) (queryOf [("a", "2")]) ∧
    canon [] [("sys", "entity"), ("cmd", "load")] =
      ([("cmd", "load"), ("sys", "entity")] : Pattern) ∧
    alice.WellKeyed ∧
    ¬ Permission.WellKeyed [[("a", "1"), ("a", "2")]] ∧
    ((alice.toRouter []).find
      (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")])).isSome ∧
    (alice.toRouter []).find
      (queryOf [("sys", "entity"), ("cmd", "save"), ("name", "order")]) = none ∧
    ((alice.toRouter ["name"]).find
      (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "order")])).isSome := by decide

end SenecaAccess.Examples
