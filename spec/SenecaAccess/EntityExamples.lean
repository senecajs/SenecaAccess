import SenecaAccess.Expressiveness

/-!
# Worked examples: entities

Notes are entities with an `id`, an `owner` and an `org`. The context, the
actor and each entity are written as queries with patrun's `queryOf`. Each
example is a proof by `decide`, so the build fails if any of them is false.
-/

namespace SenecaAccess.EntityExamples

open Patrun

/-! ## Contexts, actor and entities -/

/-- The context of reading a note. -/
def reading := queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note")]

/-- The context of saving a note. -/
def saving := queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")]

/-- The context of removing a note. -/
def removing := queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]

/-- What is known about the actor. -/
def alice := queryOf [("user", "alice")]

/-- A note alice owns. -/
def own := queryOf [("id", "n1"), ("owner", "alice"), ("org", "acme")]

/-- A note in alice's organisation that bob owns. -/
def colleague := queryOf [("id", "n2"), ("owner", "bob"), ("org", "acme")]

/-- A note in another organisation. -/
def outside := queryOf [("id", "n3"), ("owner", "carol"), ("org", "zeta")]

/-- The ids of a list of entities. A query is a function, so a list of
entities is compared by the ids of its entities. -/
def ids (entities : List Query) : List (Option Value) :=
  entities.map (· "id")

/--
Alice's permission.

* She may read any note in the organisation `acme`.
* She may save a note she owns.
-/
def permission : Permission :=
  [ [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("org", "acme")],
    [("sys", "entity"), ("cmd", "save"), ("name", "note"), ("owner", "alice")] ]

/-- Alice's policy: a grant of that permission, and nothing more. -/
def policy : Policy := .grant permission

/-! ## Load: checked on the stored entity -/

example : policy.AllowsOperation reading alice (.load own) := by decide
example : policy.AllowsOperation reading alice (.load colleague) := by decide
example : ¬ policy.AllowsOperation reading alice (.load outside) := by decide

-- No pattern alice holds is for removing.
example : ¬ policy.AllowsOperation removing alice (.remove own) := by decide

/-! ## List: the readable entities, and no others -/

example : ids (policy.visible reading alice [own, colleague, outside]) = ids [own, colleague] := by
  decide
example : policy.visible reading alice [outside] = [] := by decide

/-! ## Save: the stored entity and the new one must both be allowed -/

/-- Alice's own note with its organisation changed. -/
def ownMoved := queryOf [("id", "n1"), ("owner", "alice"), ("org", "zeta")]

/-- Alice's own note handed to bob. -/
def ownGivenAway := queryOf [("id", "n1"), ("owner", "bob"), ("org", "acme")]

/-- Bob's note rewritten to name alice as its owner. -/
def colleagueTaken := queryOf [("id", "n2"), ("owner", "alice"), ("org", "acme")]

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
  queryOf [("id", "n4"), ("owner", "bob"), ("org", "acme"), ("private", "yes")]

/-- A note of alice's own, marked private. -/
def ownPrivate := queryOf [("id", "n5"), ("owner", "alice"), ("org", "acme"), ("private", "yes")]

/--
Alice's policy once notes can be private.

* She may read any note in the organisation `acme`, apart from private notes.
* She may read and save a note she owns, private or not.
-/
def careful : Policy :=
  ((Policy.grant
        [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("org", "acme")]]).excluding
      [[("private", "yes")]]).union
    (.grant
      [ [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("owner", "alice")],
        [("sys", "entity"), ("cmd", "save"), ("name", "note"), ("owner", "alice")] ])

-- Bob's private note is out of reach. His other note is not.
example : careful.AllowsOperation reading alice (.load colleague) := by decide
example : ¬ careful.AllowsOperation reading alice (.load colleaguePrivate) := by decide

-- The exclusion is on the organisation grant alone. Her own private note is hers to read.
example : careful.AllowsOperation reading alice (.load ownPrivate) := by decide

-- A list leaves out what is excluded.
example : ids (careful.visible reading alice
      [own, colleague, colleaguePrivate, ownPrivate, outside]) =
    ids [own, colleague, ownPrivate] := by decide

/-- Alice's own note, locked. -/
def ownLocked := queryOf [("id", "n1"), ("owner", "alice"), ("org", "acme"), ("locked", "yes")]

/-- The same policy under a rule for every part of it: a locked note is not saved. -/
def locking : Policy := careful.excluding [[("cmd", "save"), ("locked", "yes")]]

-- The exclusion is for saving. She may still read a locked note.
example : locking.AllowsOperation reading alice (.load ownLocked) := by decide

-- She may not change a locked note, even to unlock it: the stored note is excluded.
example : ¬ locking.AllowsOperation saving alice (.update ownLocked own) := by decide

-- Nor may she lock a note by saving it: the note she would leave behind is excluded.
example : ¬ locking.AllowsOperation saving alice (.update own ownLocked) := by decide

/-! ## Exclusions with the star -/

/--
Alice's policy when any mark of privacy keeps a colleague's note out of
reach: the exclusion `private: *` refuses a note that has the key at all.
-/
def strict : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("org", "acme")]]).excluding
    [[("private", "*")]]

/-- A note of bob's marked as not private. -/
def colleagueOpen :=
  queryOf [("id", "n6"), ("owner", "bob"), ("org", "acme"), ("private", "no")]

-- Only a note with no `private` key is shown: the exclusion asks for its absence.
example : ids (strict.visible reading alice [colleague, colleaguePrivate, colleagueOpen]) =
    ids [colleague] := by decide

/-! ## Key clashes -/

/-- A context that uses a key the entity also uses. -/
def clashing := queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("private", "no")]

-- Key clashes are not addressed. The context's value is taken first, so here it hides
-- the field the exclusion tests, and bob's private note is allowed.
example : careful.AllowsEntity clashing alice colleaguePrivate := by decide

-- Gathering takes the context's value first, then the actor's, then the entity's.
example : gather clashing alice colleaguePrivate "private" = some "no" := by decide
example : gather reading alice colleaguePrivate "private" = some "yes" := by decide

/-! ## The found value: where a permission came from -/

/-- Grants for reading notes, each holding its source, in a router with no key order. -/
def sources : Router String :=
  (((Router.empty [] : Router String)
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note")] (some "role reader"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("org", "acme")]
      (some "org acme"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("id", "n1")] (some "share n1")

/-- The source found for reading an entity. -/
def source (entity : Query) : Option String :=
  sources.find (gather reading alice entity)

-- These three answers are what the published patrun 7.3.0, 8.0.0, 8.1.0, 9.0.0 and
-- 10.0.0 answer for the same router. The one for a router told that `org` comes first is
-- what each release from 8.0.0 answers: the `order` option exists from 8.0.0, and 7.3.0
-- takes no notice of it and answers `share n1`.

-- Only the three-pair pattern matches.
example : source outside = some "role reader" := by decide

-- Two patterns match. The one with more pairs is found.
example : source colleague = some "org acme" := by decide

-- All three match, and two have four pairs. With no key order, keys come in the order
-- of their text: their keys are `cmd, id, name, sys` and `cmd, name, org, sys`, and `id`
-- comes before `name`.
example : source own = some "share n1" := by decide

-- A router told that `org` comes first finds the organisation's grant instead.
example : (((Router.empty ["org"] : Router String)
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("org", "acme")]
      (some "org acme"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("id", "n1")]
      (some "share n1")).find (gather reading alice own) = some "org acme" := by decide

-- Something is found exactly when a grant of the router's patterns allows the entity.
example : (Policy.grant (Permission.ofRouter sources)).AllowsEntity reading alice own := by
  decide
example : source own ≠ none := by decide

/-! ## The found value across patrun's releases

These are the answers patrun's definition gives. The comments give what the
released patrun answers for the same patterns and query. The values are
numbers, as in `{a:1}`, except the star, and except in the last three
cases, which are about a value's type.
-/

/-- The data found among patterns added with their data, in the order given. -/
def found (stored : List (Pattern × String)) (pairs : List (Key × Value)) : Option String :=
  (stored.foldl (fun router entry => router.add entry.1 (some entry.2))
    (Router.empty [] : Router String)).find (queryOf pairs)

-- patrun 7.3.0 answers `A`. patrun 8.0.0, 8.1.0, 9.0.0 and 10.0.0 answer `BC`, as the
-- definition does.
example : found [([("a", 1)], "A"), ([("b", 1), ("c", 1)], "BC")]
    [("a", 1), ("b", 1), ("c", 1)] = some "BC" := by decide

-- patrun 7.3.0 answers `ROOT`. patrun 8.0.0, 8.1.0, 9.0.0 and 10.0.0 answer `C`, as the
-- definition does.
example : found [([], "ROOT"), ([("c", 1)], "C"), ([("a", 1), ("b", 1)], "AB")]
    [("a", 1), ("c", 1)] = some "C" := by decide

-- Patterns with as many pairs: with no key order, the key that comes first in the order
-- of their text decides. patrun 7.3.0, 8.0.0, 8.1.0, 9.0.0 and 10.0.0 all answer `A`.
example : found [([("c", 1)], "C"), ([("a", 1)], "A")]
    [("a", 1), ("c", 1)] = some "A" := by decide

-- At the same key, an exact value is found before the star, in whatever order they
-- were added. patrun 8.0.0, 8.1.0, 9.0.0 and 10.0.0 answer `ONE`, `ONE` and `STAR`, as
-- the definition does. patrun 7.3.0 reads the star as an exact value, and answers
-- nothing for the third.
example : found [([("a", "*")], "STAR"), ([("a", 1)], "ONE")] [("a", 1)] = some "ONE" := by
  decide
example : found [([("a", 1)], "ONE"), ([("a", "*")], "STAR")] [("a", 1)] = some "ONE" := by
  decide
example : found [([("a", 1)], "ONE"), ([("a", "*")], "STAR")] [("a", 2)] = some "STAR" := by
  decide

-- A value keeps its type: the number `1` is not the string `"1"`, and `true` is not the
-- string `"true"`. So the definition answers nothing for the first two of these, and
-- `A` for the third, where the router holds two patterns. patrun 7.3.0, 8.0.0, 8.1.0,
-- 9.0.0 and 10.0.0 read a number or a boolean as its text: they answer `A`, `T` and
-- `B`, and hold one pattern in the third.
example : found [([("a", 1)], "A")] [("a", "1")] = none := by decide
example : found [([("a", true)], "T")] [("a", "true")] = none := by decide
example : found [([("a", 1)], "A"), ([("a", "1")], "B")] [("a", 1)] = some "A" := by decide

/-! ## Roles -/

/-- The policy of each role. -/
def roleOf : String → Policy
  | "reader" => .grant [[("sys", "entity"), ("cmd", "load"), ("name", "note")]]
  | "author" => .grant [[("sys", "entity"), ("cmd", "save"), ("name", "note")]]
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
def rules : List Policy.Rule :=
  [ ⟨[("name", "note"), ("cmd", "remove")], .deny⟩,
    ⟨[("name", "note")], .allow⟩ ]

example : (Policy.ofRules rules).Allows reading := by decide
example : ¬ (Policy.ofRules rules).Allows removing := by decide

-- In a rule list the order matters. With the allowing rule first, the denying rule is
-- never reached.
example : (Policy.ofRules rules.reverse).Allows removing := by decide

end SenecaAccess.EntityExamples
