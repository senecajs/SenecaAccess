import SenecaAccess.Expressiveness

/-!
# Worked examples: entities

Notes are entities with an `id`, an `owner` and an `org`. Each example is a
proof by `decide`, so the build fails if any of them is false.
-/

namespace SenecaAccess.EntityExamples

/-- A set of key and value pairs: a context, an actor, an entity or a pattern. -/
def props (properties : List (String × String)) : Message String :=
  Message.ofList properties

/-! ## Contexts, actor and entities -/

/-- The context of reading a note. -/
def reading := props [("sys", "entity"), ("cmd", "load"), ("name", "note")]

/-- The context of saving a note. -/
def saving := props [("sys", "entity"), ("cmd", "save"), ("name", "note")]

/-- The context of removing a note. -/
def removing := props [("sys", "entity"), ("cmd", "remove"), ("name", "note")]

/-- What is known about the actor. -/
def alice := props [("user", "alice")]

/-- A note alice owns. -/
def own := props [("id", "n1"), ("owner", "alice"), ("org", "acme")]

/-- A note in alice's organisation that bob owns. -/
def colleague := props [("id", "n2"), ("owner", "bob"), ("org", "acme")]

/-- A note in another organisation. -/
def outside := props [("id", "n3"), ("owner", "carol"), ("org", "zeta")]

/--
Alice's permission.

* She may read any note in the organisation `acme`.
* She may save a note she owns.
-/
def permission : Permission String :=
  [ props [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("org", "acme")],
    props [("sys", "entity"), ("cmd", "save"), ("name", "note"), ("owner", "alice")] ]

/-- Alice's policy: a grant of that permission, and nothing more. -/
def policy : Policy String := .grant permission

/-! ## Load: checked on the stored entity -/

example : policy.AllowsOperation reading alice (.load own) := by decide
example : policy.AllowsOperation reading alice (.load colleague) := by decide
example : ¬ policy.AllowsOperation reading alice (.load outside) := by decide

-- No pattern alice holds is for removing.
example : ¬ policy.AllowsOperation removing alice (.remove own) := by decide

/-! ## List: the readable entities, and no others -/

example : policy.visible reading alice [own, colleague, outside] = [own, colleague] := by
  decide
example : policy.visible reading alice [outside] = [] := by decide

/-! ## Save: the stored entity and the new one must both be allowed -/

/-- Alice's own note with its organisation changed. -/
def ownMoved := props [("id", "n1"), ("owner", "alice"), ("org", "zeta")]

/-- Alice's own note handed to bob. -/
def ownGivenAway := props [("id", "n1"), ("owner", "bob"), ("org", "acme")]

/-- Bob's note rewritten to name alice as its owner. -/
def colleagueTaken := props [("id", "n2"), ("owner", "alice"), ("org", "acme")]

-- She may change a note she owns, while she still owns the result.
example : policy.AllowsOperation saving alice (.update own ownMoved) := by decide

-- Taking over: the new values name her as owner, but the stored note is bob's.
example : ¬ policy.AllowsOperation saving alice (.update colleague colleagueTaken) := by
  decide

-- Giving away: the stored note is hers, but the result would not be.
example : ¬ policy.AllowsOperation saving alice (.update own ownGivenAway) := by decide

-- Creating: only the new entity is checked.
example : policy.AllowsOperation saving alice (.create own) := by decide
example : ¬ policy.AllowsOperation saving alice (.create colleague) := by decide

/-! ## Exclusions: what a policy keeps out of reach -/

/-- A note of bob's in alice's organisation, marked private. -/
def colleaguePrivate :=
  props [("id", "n4"), ("owner", "bob"), ("org", "acme"), ("private", "yes")]

/-- A note of alice's own, marked private. -/
def ownPrivate := props [("id", "n5"), ("owner", "alice"), ("org", "acme"), ("private", "yes")]

/--
Alice's policy once notes can be private.

* She may read any note in the organisation `acme`, apart from private notes.
* She may read and save a note she owns, private or not.
-/
def careful : Policy String :=
  ((Policy.grant
        [props [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("org", "acme")]]).excluding
      [props [("private", "yes")]]).union
    (.grant
      [ props [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("owner", "alice")],
        props [("sys", "entity"), ("cmd", "save"), ("name", "note"), ("owner", "alice")] ])

-- Bob's private note is out of reach. His other note is not.
example : careful.AllowsOperation reading alice (.load colleague) := by decide
example : ¬ careful.AllowsOperation reading alice (.load colleaguePrivate) := by decide

-- The exclusion is on the organisation grant alone. Her own private note is hers to read.
example : careful.AllowsOperation reading alice (.load ownPrivate) := by decide

-- A list leaves out what is excluded.
example : careful.visible reading alice [own, colleague, colleaguePrivate, ownPrivate, outside]
    = [own, colleague, ownPrivate] := by decide

/-- Alice's own note, locked. -/
def ownLocked := props [("id", "n1"), ("owner", "alice"), ("org", "acme"), ("locked", "yes")]

/-- The same policy under a rule for every part of it: a locked note is not saved. -/
def locking : Policy String := careful.excluding [props [("cmd", "save"), ("locked", "yes")]]

-- The exclusion is for saving. She may still read a locked note.
example : locking.AllowsOperation reading alice (.load ownLocked) := by decide

-- She may not change a locked note, even to unlock it: the stored note is excluded.
example : ¬ locking.AllowsOperation saving alice (.update ownLocked own) := by decide

-- Nor may she lock a note by saving it: the note she would leave behind is excluded.
example : ¬ locking.AllowsOperation saving alice (.update own ownLocked) := by decide

/-- A context that uses a key the entity also uses. -/
def clashing := props [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("private", "no")]

-- Key clashes are not addressed. The context's value is taken first, so here it hides
-- the field the exclusion tests, and bob's private note is allowed.
example : careful.AllowsEntity clashing alice colleaguePrivate := by decide

/-! ## The found value: where a permission came from -/

/-- Allowances for reading notes, each recording its source. -/
def allowances : Allowances String String :=
  [ ⟨props [("sys", "entity"), ("cmd", "load"), ("name", "note")], "role reader"⟩,
    ⟨props [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("org", "acme")], "org acme"⟩,
    ⟨props [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("id", "n1")], "share n1"⟩ ]

/-- The source found for reading an entity. -/
def source (entity : Entity String) : Option String :=
  (allowances.findEntity? reading alice entity).map (·.data)

-- Only the three-key pattern matches.
example : source outside = some "role reader" := by decide

-- Two patterns match. The longer one is found.
example : source colleague = some "org acme" := by decide

-- All three match, and two have four keys. Their keys are `cmd, id, name, sys` and
-- `cmd, name, org, sys`, and `id` comes before `name`.
example : source own = some "share n1" := by decide

/-! ## Where patrun 7.3.0 gives a different value

These are the answers the rule requires. The comments give what patrun
7.3.0 returns for the same patterns and facts.
-/

/-- The data found among patterns written with their data. -/
def found (stored : List (List (String × String) × String)) (facts : List (String × String)) :
    Option String :=
  let allowances : Allowances String String := stored.map fun entry => ⟨props entry.1, entry.2⟩
  (Allowances.find? allowances (props facts)).map (·.data)

-- patrun 7.3.0 returns `A`: it follows the alphabetically first key and stops.
example : found [([("a", "1")], "A"), ([("b", "1"), ("c", "1")], "BC")]
    [("a", "1"), ("b", "1"), ("c", "1")] = some "BC" := by decide

-- patrun 7.3.0 returns `ROOT`: the pattern `{a:1, b:1}` does not match, yet it stops
-- the search from reaching `{c:1}`.
example : found [([], "ROOT"), ([("c", "1")], "C"), ([("a", "1"), ("b", "1")], "AB")]
    [("a", "1"), ("c", "1")] = some "C" := by decide

-- Here patrun 7.3.0 agrees: patterns of the same size, decided alphabetically.
example : found [([("c", "1")], "C"), ([("a", "1")], "A")]
    [("a", "1"), ("c", "1")] = some "A" := by decide

/-! ## Roles -/

/-- The policy of each role. -/
def roleOf : String → Policy String
  | "reader" => .grant [props [("sys", "entity"), ("cmd", "load"), ("name", "note")]]
  | "author" => .grant [props [("sys", "entity"), ("cmd", "save"), ("name", "note")]]
  | _ => .grant []

-- Which roles an actor holds is worked out beforehand. Alice holds two, and may save.
example : (Policy.ofRoles ["reader", "author"] roleOf).Allows saving := by decide

-- Bob holds one, and may read but not save.
example : (Policy.ofRoles ["reader"] roleOf).Allows reading := by decide
example : ¬ (Policy.ofRoles ["reader"] roleOf).Allows saving := by decide

-- An actor with no roles may do nothing.
example : ¬ (Policy.ofRoles [] roleOf).Allows reading := by decide

/-! ## Allow and deny rules -/

/-- Rules for notes, in order. The first rule that matches decides. -/
def rules : List (Policy.Rule String) :=
  [ ⟨props [("name", "note"), ("cmd", "remove")], .deny⟩,
    ⟨props [("name", "note")], .allow⟩ ]

example : (Policy.ofRules rules).Allows reading := by decide
example : ¬ (Policy.ofRules rules).Allows removing := by decide

-- In a rule list the order matters. With the allowing rule first, the denying rule is
-- never reached.
example : (Policy.ofRules rules.reverse).Allows removing := by decide

end SenecaAccess.EntityExamples
