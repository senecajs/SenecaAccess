import SenecaAccess.Policy

/-!
# Worked examples

The rule applied to concrete messages, with string values.

Each example is a proof by `decide`. Lean runs the rule's decision
procedure in its kernel and accepts the example only if the answer comes
out as stated, so the build fails if any example is false.
-/

namespace SenecaAccess.Examples

/-- A message, written as its properties. -/
def msg (properties : List (String × String)) : Message String :=
  Message.ofList properties

/-- A pattern, written as the properties it asks for. -/
def pat (properties : List (String × String)) : Pattern String :=
  Message.ofList properties

/-!
## Messages are maps
-/

-- A key has one value. Written twice, the last one counts, as in JavaScript.
example : (msg [("cmd", "load"), ("cmd", "save")])["cmd"]? = some "save" := by decide

-- A key that is not there has no value.
example : (msg [("cmd", "load")])["name"]? = none := by decide

-- The order in which properties are written makes no difference: this is one message.
example : msg [("sys", "entity"), ("cmd", "load")] = msg [("cmd", "load"), ("sys", "entity")] := by
  decide

-- Keys are kept in alphabetical order, the order patrun checks them in.
example : (msg [("sys", "entity"), ("name", "note"), ("cmd", "load")]).keys
    = ["cmd", "name", "sys"] := by decide

/-!
## The core rule: what a permission permits
-/

/-- Alice's permission. She may load any entity, and may save notes. -/
def alice : Permission String :=
  [ pat [("sys", "entity"), ("cmd", "load")],
    pat [("sys", "entity"), ("cmd", "save"), ("name", "note")] ]

/-- Root's permission. It holds the empty pattern, and so permits anything. -/
def root : Permission String := [ pat [] ]

/-- Mallory's permission. It holds no pattern. -/
def mallory : Permission String := []

-- A message with exactly the properties of a pattern alice holds is permitted.
example : alice.Permits (msg [("sys", "entity"), ("cmd", "load")]) := by decide

-- Properties beyond those the pattern names are ignored.
example : alice.Permits (msg [("sys", "entity"), ("cmd", "load"), ("name", "order")]) := by
  decide

-- The order in which a message lists its properties makes no difference.
example : alice.Permits (msg [("name", "order"), ("cmd", "load"), ("sys", "entity")]) := by
  decide

-- Alice's second pattern asks for `name` to be `note`, and nothing else will do.
example : alice.Permits (msg [("sys", "entity"), ("cmd", "save"), ("name", "note")]) := by
  decide
example : ¬ alice.Permits (msg [("sys", "entity"), ("cmd", "save"), ("name", "order")]) := by
  decide
example : ¬ alice.Permits (msg [("sys", "entity"), ("cmd", "save")]) := by decide

-- No pattern alice holds is met by a `remove`.
example : ¬ alice.Permits (msg [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) := by
  decide

-- Values are compared exactly.
example : ¬ alice.Permits (msg [("sys", "entity"), ("cmd", "LOAD")]) := by decide

-- A message that lacks a property every pattern asks for is not permitted.
example : ¬ alice.Permits (msg [("sys", "entity")]) := by decide
example : ¬ alice.Permits (msg []) := by decide

-- The empty pattern matches every message, the empty message included.
example : root.Permits (msg [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) := by
  decide
example : root.Permits (msg []) := by decide

-- Default deny: a permission with no patterns permits nothing.
example : ¬ mallory.Permits (msg [("sys", "entity"), ("cmd", "load")]) := by decide
example : ¬ mallory.Permits (msg []) := by decide

/-!
## Policies: one grant
-/

-- A policy that is one grant answers as its permission does.
example : (Policy.grant alice).Allows (msg [("sys", "entity"), ("cmd", "load")]) := by decide
example : ¬ (Policy.grant alice).Allows (msg [("sys", "entity"), ("cmd", "remove")]) := by
  decide
example : ¬ (Policy.grant mallory).Allows (msg []) := by decide

/-!
## Policies: merging and excluding

Two roles. An editor may load and save any entity, apart from the audit
log. An admin may do anything.
-/

/-- What an editor is granted: loading and saving any entity. -/
def editing : Permission String :=
  [ pat [("sys", "entity"), ("cmd", "load")],
    pat [("sys", "entity"), ("cmd", "save")] ]

/-- What an editor is kept from: the audit log. -/
def auditLog : Permission String := [ pat [("name", "audit")] ]

/-- The editor role: its grants, apart from the audit log. -/
def editor : Policy String := (Policy.grant editing).excluding auditLog

/-- The admin role: everything. -/
def admin : Policy String := Policy.grant root

-- An editor may save a note, and may not save to the audit log.
example : editor.Allows (msg [("sys", "entity"), ("cmd", "save"), ("name", "note")]) := by
  decide
example : ¬ editor.Allows (msg [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by
  decide

-- An exclusion takes away. It grants nothing: a `remove` is still refused.
example : ¬ editor.Allows (msg [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) := by
  decide

/-- An actor who holds both roles: the merge of the two. -/
def editorAndAdmin : Policy String := editor.union admin

-- The exclusion belongs to the editor role alone. The admin role still allows the audit log.
example : editorAndAdmin.Allows
    (msg [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by decide

-- The order of a merge makes no difference.
example : (admin.union editor).Allows
    (msg [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by decide

/-- The same two roles, under a rule for everybody: audit entries are never removed. -/
def guarded : Policy String :=
  editorAndAdmin.excluding [ pat [("name", "audit"), ("cmd", "remove")] ]

-- An exclusion around a merge applies to every part of it, the admin role included.
example : ¬ guarded.Allows (msg [("sys", "entity"), ("cmd", "remove"), ("name", "audit")]) := by
  decide
example : guarded.Allows (msg [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by
  decide
example : guarded.Allows (msg [("sys", "entity"), ("cmd", "remove"), ("name", "note")]) := by
  decide

-- Nesting adds nothing. The same policy is a flat list of two clauses. These are the
-- grants of the two clauses, and then what is excluded from each.
example : guarded.clauses.map (·.1) = [editing, root] := by decide
example : guarded.clauses.map (·.2) =
    [ [ pat [("name", "audit")], pat [("name", "audit"), ("cmd", "remove")] ],
      [ pat [("name", "audit"), ("cmd", "remove")] ] ] := by decide

/-!
## Policies: an exclusion needs the facts it tests
-/

-- A message that does not say which entity it is for is not caught by the exclusion.
-- With an exclusion, leaving a property out can turn a refusal into a yes.
example : editor.Allows (msg [("sys", "entity"), ("cmd", "save")]) := by decide
example : ¬ editor.Allows (msg [("sys", "entity"), ("cmd", "save"), ("name", "audit")]) := by
  decide

end SenecaAccess.Examples
