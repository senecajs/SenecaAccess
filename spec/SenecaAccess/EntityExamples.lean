import SenecaAccess.Entity
import SenecaAccess.Message
import SenecaAccess.Expressiveness
import SenecaAccess.Join

/-!
# Worked examples: entities, and a message that names none

Notes with `id`, `owner`, and `org`, checking marked keys, `WellNamed`/`checkNames`,
`define`, `joinPattern`, entity operations (`load`, `list`, `create`, `update`, `remove`),
exclusions, named records, system and derived values, `AllowsMessage`/`checkMessage`,
routers, roles, and ordered allow/deny rules.
-/

namespace SenecaAccess.EntityExamples

open Patrun

/-! ## Messages, actor and entities -/

def reading := queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note")]
def saving := queryOf [("sys", "entity"), ("cmd", "save"), ("name", "note")]
def removing := queryOf [("sys", "entity"), ("cmd", "remove"), ("name", "note")]
def alice := queryOf [("@actor.user", "alice")]
def own := queryOf [("@id", "n1"), ("@owner", "alice"), ("@org", "acme")]
def colleague := queryOf [("@id", "n2"), ("@owner", "bob"), ("@org", "acme")]
def outside := queryOf [("@id", "n3"), ("@owner", "carol"), ("@org", "zeta")]

def ids (entities : List Query) : List (Option Value) := entities.map (· "@id")

def permission : Permission :=
  [ [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")],
    [("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@owner", "alice")] ]

def policy : Policy := .grant permission

/-! ## Keys, well-formedness, joining, and name checks -/

example :
    sourceOf "cmd" = .message ∧
    sourceOf "@owner" = .stored ∧
    sourceOf "@actor.user" = .stored ∧
    sourceOf "%member" = .derived ∧
    sourceOf "$sign_in" = .system ∧
    entityFacts [("owner", "alice"), ("version", 3)] =
      ([("@owner", "alice"), ("@version", 3)] : List (Key × Value)) ∧
    recordFacts "actor" [("two_factor", true)] =
      ([("@actor.two_factor", true)] : List (Key × Value)) ∧
    derivedFacts [("member", true)] = ([("%member", true)] : List (Key × Value)) ∧
    systemFacts [("sign_in", "sso")] = ([("$sign_in", "sso")] : List (Key × Value)) ∧
    actorFacts [("user", "alice")] = ([("@actor.user", "alice")] : List (Key × Value)) := by
  decide

example :
    requestFacts [("sign_in", "sso")] [("user", "alice")] =
      ([("$sign_in", "sso"), ("@actor.user", "alice")] : List (Key × Value)) ∧
    checkedFacts [("owner", "bob"), ("org", "acme")] [("org", [("plan", "team")])]
        [("member", true)] =
      ([("@owner", "bob"), ("@org", "acme"), ("@org.", true), ("@org.plan", "team"),
          ("%member", true)] : List (Key × Value)) ∧
    checkedFacts [("owner", "bob")] [("org", [])] [] =
      ([("@owner", "bob"), ("@org.", true)] : List (Key × Value)) ∧
    markRecord "org" = "@org." ∧
    policy.WellFormed ∧
    ¬ (Policy.grant [[("userId", "u1")]]).WellFormed ∧
    ¬ (Policy.grant [[("@org.owner.name", "x")]]).WellFormed ∧
    ¬ (Policy.grant [[("@org.", true)]]).WellFormed ∧
    (Policy.grant [[("$sign_in", "sso")]]).WellFormed ∧
    policy.define = .ok policy := by decide

example :
    (Policy.grant [[("$sign_in", "sso")]]).define =
      .ok (Policy.grant [[("$sign_in", "sso")]]) ∧
    (Policy.grant [[("@org.", true)]]).define = .error (.key "@org.") ∧
    (Policy.grant [[("@org", "acme")], [("userId", "u1")]]).define = .error (.key "userId") ∧
    ((Policy.grant [[("@owner", "alice")]]).excluding
      [[("@org.owner.name", "x")]]).define = .error (.key "@org.owner.name") ∧
    policy.Definable ∧
    (Policy.grant [[("@org", "acme"), ("@org", "zeta")]]).define = .error (.twice "@org") ∧
    (Policy.grant [[("cmd", "load"), ("name", "note"), ("cmd", "load")]]).define =
      .error (.twice "cmd") ∧
    ((Policy.grant [[("@owner", "alice")]]).excluding
      [[("@state", "*"), ("@state", "closed")]]).define = .error (.twice "@state") ∧
    (policy.excluding [[("%checked", true), ("%checked", false)]]).define =
      .error (.twice "%checked") ∧
    (policy.excluding [[("%checked", true), ("%checked", false)]]).Allows
      (gather reading alice own) ∧
    ¬ (policy.excluding [[("%checked", true), ("%checked", false)]]).AllowsEntity
      reading alice own ∧
    (policy.excluding [[("%checked", true), ("%checked", false)]]).AllowsEntity
      reading alice (queryOf [("@org", "acme"), ("%checked", false)]) := by decide

example :
    joinPattern [("cmd", "load"), ("@org", "*")] [("@org", "acme"), ("cmd", "load")] =
      some ([("cmd", "load"), ("@org", "acme")] : Pattern) ∧
    joinPattern [("cmd", "load")] [("@org", "acme"), ("$sign_in", "*")] =
      some ([("cmd", "load"), ("@org", "acme"), ("$sign_in", "*")] : Pattern) ∧
    joinPattern [("cmd", "load"), ("@org", "acme")] [("@org", "zeta")] = none ∧
    joinPattern [("cmd", "load")] [("@org", "*"), ("@org", "acme")] =
      some ([("cmd", "load"), ("@org", "acme")] : Pattern) ∧
    joinPattern [("@org", "*"), ("@org", "*")] [("@org", "acme")] =
      some ([("@org", "acme"), ("@org", "acme")] : Pattern) ∧
    joinPattern [("@org", "acme"), ("@org", "zeta")] [("cmd", "load")] =
      some ([("@org", "acme"), ("@org", "zeta"), ("cmd", "load")] : Pattern) ∧
    isAccessKey "@a.b.c" = true ∧ isPolicyKey "@a.b.c" = false ∧
    isAccessKey "@a." = true ∧ isPolicyKey "@a." = false ∧
    recordOf "@org.plan" = some "org" ∧
    recordOf "@org." = some "org" ∧
    recordOf "@status" = none := by decide

example :
    isFieldName "two_factor" = true ∧
    isFieldName "org.plan" = false ∧
    isFieldName "ownerId" = false ∧
    markField "org.plan" = markRecordField "org" "plan" ∧
    WellNamed [("user", "alice")] [("owner", "bob"), ("org", "acme")]
      [("org", [("plan", "team")])] [("member", true), ("team.lead", true)] ∧
    ¬ WellNamed [] [("org.plan", "team")] [] [] ∧
    ¬ WellNamed [] [] [("org", [("plan", "team")]), ("org", [("plan", "free")])] [] ∧
    ¬ WellNamed [] [] [("actor", [("two_factor", true)])] [] ∧
    ¬ WellNamed [("Suspended", true)] [] [] [] ∧
    ¬ WellNamed [] [] [("org", [("Plan", "team")])] [] ∧
    ¬ WellNamed [] [] [] [("Hold", true)] := by decide

example :
    gather (queryOf []) (queryOf (actorFacts [("user", "alice")]))
      (queryOf (checkedFacts [("org.two_factor", false)] [("org", [("two_factor", true)])] []))
      "@org.two_factor" = some false ∧
    gather (queryOf []) (queryOf (actorFacts [("user", "alice")]))
      (queryOf (checkedFacts [("org", "acme")] [("actor", [("two_factor", true)])] []))
      "@actor.two_factor" = some true ∧
    checkNames [("user", "alice")] [("owner", "bob"), ("org", "acme")]
      [("org", [("plan", "team")])] [("member", true)] = .ok () ∧
    checkNames [] [("org.plan", "team")] [] [] = .error (.field "org.plan") ∧
    checkNames [] [] [("Org", [("plan", "team")])] [] = .error (.record "Org") ∧
    checkNames [] [] [("org", [("plan", "team")]), ("org", [("plan", "free")])] [] =
      .error (.twice "org") ∧
    checkNames [] [] [("actor", [("two_factor", true)])] [] = .error .actor ∧
    checkNames [("Suspended", true)] [] [] [] = .error (.actorField "Suspended") ∧
    checkNames [] [] [("org", [("plan", "team")]), ("team", [("Lead", "bob")])] [] =
      .error (.recordField "team" "Lead") ∧
    checkNames [] [] [] [("member", true), ("Hold", true)] = .error (.derived "Hold") ∧
    (NameError.twice "org").name = "org" ∧ NameError.actor.name = "actor" ∧
    (NameError.recordField "team" "Lead").name = "Lead" := by decide

example :
    (Policy.grant [[("@org", "acme")]]).check (queryOf []) [] [("user", "alice")]
      [("owner", "alice"), ("org", "acme")] [] [] = .ok true ∧
    (Policy.grant [[("@org", "acme")]]).check (queryOf []) [] [("user", "alice")]
      [("owner", "alice"), ("org", "zeta")] [] [] = .ok false ∧
    (Policy.grant [[("@org", "acme")]]).check (queryOf []) [] [("user", "alice")]
      [("owner", "alice"), ("org", "acme"), ("org.plan", "team")] [] [] =
      .error (.field "org.plan") ∧
    (Policy.grant [[("@org", "acme")]]).check (queryOf []) [] [("user", "alice")]
      [("owner", "alice"), ("org", "acme")] [("actor", [("two_factor", true)])] [] =
      .error .actor ∧
    isPolicyKey (markRecordField "org" "Plan") = false ∧
    (Policy.grant [[("@org.plan", "team")]]).check (queryOf []) [] [("user", "alice")]
      [("owner", "alice")] [("org", [("plan", "team")])] [] = .ok true ∧
    (Policy.grant [[("@org.plan", "team")]]).check (queryOf []) [] [("user", "alice")]
      [("owner", "alice")] [("org", [("Plan", "team")])] [] =
      .error (.recordField "org" "Plan") := by decide

example :
    ((Policy.grant [[("@owner", "alice")]]).excluding
      [[("@actor.suspended", true)]]).check (queryOf []) []
      [("user", "alice"), ("suspended", true)] [("owner", "alice")] [] [] = .ok false ∧
    ((Policy.grant [[("@owner", "alice")]]).excluding
      [[("@actor.suspended", true)]]).check (queryOf []) []
      [("user", "alice"), ("Suspended", true)] [("owner", "alice")] [] [] =
      .error (.actorField "Suspended") ∧
    ((Policy.grant [[("@owner", "alice")]]).excluding [[("%hold", true)]]).check
      (queryOf []) [] [("user", "alice")] [("owner", "alice")] [] [("hold", false)] = .ok true ∧
    ((Policy.grant [[("@owner", "alice")]]).excluding [[("%hold", true)]]).check
      (queryOf []) [] [("user", "alice")] [("owner", "alice")] [] [("Hold", false)] =
      .error (.derived "Hold") ∧
    ((Policy.grant [[("@owner", "alice")]]).excluding [[("$sign_in", "password")]]).check
      (queryOf []) [("sign_in", "sso")] [("user", "alice")] [("owner", "alice")] [] [] =
      .ok true ∧
    ((Policy.grant [[("@owner", "alice")]]).excluding [[("$sign_in", "password")]]).check
      (queryOf []) [("Sign_in", "sso")] [("user", "alice")] [("owner", "alice")] [] [] =
      .ok false ∧
    (Policy.grant [[("@org.", true)]]).check (queryOf []) [] [] [] [("org", [])] [] = .ok true ∧
    (Policy.grant [[("@org.", true)]]).check (queryOf []) [] [] [] [] [] = .ok false := by decide

/-! ## Load, list, save, exclusions, and source separation -/

def ownMoved := queryOf [("@id", "n1"), ("@owner", "alice"), ("@org", "zeta")]
def ownGivenAway := queryOf [("@id", "n1"), ("@owner", "bob"), ("@org", "acme")]
def colleagueTaken := queryOf [("@id", "n2"), ("@owner", "alice"), ("@org", "acme")]
def colleaguePrivate :=
  queryOf [("@id", "n4"), ("@owner", "bob"), ("@org", "acme"), ("@private", true)]
def ownPrivate :=
  queryOf [("@id", "n5"), ("@owner", "alice"), ("@org", "acme"), ("@private", true)]
def ownLocked :=
  queryOf [("@id", "n1"), ("@owner", "alice"), ("@org", "acme"), ("@locked", true)]
def colleagueOpen :=
  queryOf [("@id", "n6"), ("@owner", "bob"), ("@org", "acme"), ("@private", false)]

def careful : Policy :=
  ((Policy.grant
        [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]]).excluding
      [[("@private", true)]]).union
    (.grant
      [ [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@owner", "alice")],
        [("sys", "entity"), ("cmd", "save"), ("name", "note"), ("@owner", "alice")] ])

def locking : Policy := careful.excluding [[("cmd", "save"), ("@locked", true)]]

def strict : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]]).excluding
    [[("@private", "*")]]

def naming :=
  queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("private", false)]
def forging :=
  queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
    ("@private", false)]
def unmarked := queryOf [("id", "n1"), ("owner", "alice"), ("org", "acme")]

example :
    policy.AllowsOperation reading alice (.load own) ∧
    policy.AllowsOperation reading alice (.load colleague) ∧
    ¬ policy.AllowsOperation reading alice (.load outside) ∧
    ¬ policy.AllowsOperation removing alice (.remove own) ∧
    ids (policy.visible reading alice [own, colleague, outside]) = ids [own, colleague] ∧
    policy.visible reading alice [outside] = [] ∧
    policy.AllowsOperation saving alice (.update own ownMoved) ∧
    ¬ policy.AllowsOperation saving alice (.update colleague colleagueTaken) ∧
    ¬ policy.AllowsOperation saving alice (.update own ownGivenAway) ∧
    policy.AllowsOperation saving alice (.create own) ∧
    ¬ policy.AllowsOperation saving alice (.create colleague) := by decide

example :
    careful.AllowsOperation reading alice (.load colleague) ∧
    ¬ careful.AllowsOperation reading alice (.load colleaguePrivate) ∧
    careful.AllowsOperation reading alice (.load ownPrivate) ∧
    ids (careful.visible reading alice
      [own, colleague, colleaguePrivate, ownPrivate, outside]) =
      ids [own, colleague, ownPrivate] ∧
    locking.AllowsOperation reading alice (.load ownLocked) ∧
    ¬ locking.AllowsOperation saving alice (.update ownLocked own) ∧
    ¬ locking.AllowsOperation saving alice (.update own ownLocked) ∧
    careful.Definable ∧ locking.Definable ∧
    ids (strict.visible reading alice [colleague, colleaguePrivate, colleagueOpen]) =
      ids [colleague] := by decide

example :
    ¬ careful.AllowsEntity naming alice colleaguePrivate ∧
    gather naming alice colleaguePrivate "@private" = some true ∧
    gather naming alice colleaguePrivate "private" = some false ∧
    ¬ policy.AllowsOperation forging alice (.load outside) ∧
    ¬ careful.AllowsEntity forging alice colleaguePrivate ∧
    gather forging alice outside "@org" = some "zeta" ∧
    ¬ policy.AllowsOperation reading alice (.load unmarked) ∧
    gather reading alice unmarked "org" = none ∧
    gather (queryOf [("$sign_in", "sso")]) alice (queryOf [("$sign_in", "sso")])
      "$sign_in" = none ∧
    gather reading (queryOf (requestFacts [("sign_in", "sso")] [("user", "alice")])) own
      "$sign_in" = some "sso" ∧
    actorFacts [("$sign_in", "sso")] = ([("@actor.$sign_in", "sso")] : List (Key × Value)) ∧
    gather reading (queryOf (requestFacts [] [("$sign_in", "sso")])) own "$sign_in" = none := by
  decide

/-! ## Named records, system values, and derived values -/

def aliceSecure := queryOf [("@actor.user", "alice"), ("@actor.two_factor", true)]
def guarded :=
  queryOf [("@id", "n8"), ("@owner", "bob"), ("@org", "acme"), ("@org.", true),
    ("@org.two_factor", true)]
def unguarded :=
  queryOf [("@id", "n7"), ("@owner", "bob"), ("@org", "acme"), ("@org.", true),
    ("@org.two_factor", false)]
def unset := queryOf [("@id", "n12"), ("@owner", "bob"), ("@org", "acme"), ("@org.", true)]

def secure : Policy :=
  ((Policy.grant
        [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]]).excluding
      [[("@org.two_factor", true)]]).union
    (.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
        ("@actor.two_factor", true)]])

def secureGrant : Policy :=
  .grant
    [ [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
        ("@org.two_factor", false)],
      [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
        ("@actor.two_factor", true)] ]

def secureStar : Policy :=
  ((Policy.grant
        [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
          ("@org.two_factor", "*")]]).excluding
      [[("@org.two_factor", true)]]).union
    (.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme"),
        ("@actor.two_factor", true)]])

example :
    secure.AllowsEntity reading alice unguarded ∧
    ¬ secure.AllowsEntity reading alice guarded ∧
    secure.AllowsEntity reading aliceSecure guarded ∧
    secure.AllowsEntity reading aliceSecure unguarded ∧
    secure.Definable ∧
    secure.excludedRecords = ["org"] ∧
    gather reading alice colleague "@org.two_factor" = none ∧
    gather reading alice colleague "@org." = none ∧
    leftOut (gather reading alice colleague) "@org.two_factor" = true ∧
    ¬ secure.AllowsEntity reading alice colleague ∧
    secure.AllowsEntity reading aliceSecure colleague ∧
    leftOut (gather reading alice unset) "@org.two_factor" = false ∧
    secure.AllowsEntity reading alice unset := by decide

example :
    ((Policy.grant [[("sys", "entity"), ("cmd", "load"), ("name", "note")]]).excluding
      [[("@org.two_factor", true)]]).AllowsEntity reading alice
      (queryOf (checkedFacts [("id", "n13"), ("owner", "bob")] [("org", [])] [])) ∧
    ¬ ((Policy.grant [[("sys", "entity"), ("cmd", "load"), ("name", "note")]]).excluding
      [[("@org.two_factor", true)]]).AllowsEntity reading alice
      (queryOf (checkedFacts [("id", "n13"), ("owner", "bob")] [] [])) ∧
    leftOut (gather reading alice colleague) "@private" = false ∧
    leftOut (gather reading alice colleague) "@actor.two_factor" = false ∧
    secureGrant.AllowsEntity reading alice unguarded ∧
    ¬ secureGrant.AllowsEntity reading alice guarded ∧
    secureGrant.AllowsEntity reading aliceSecure guarded ∧
    ¬ secureGrant.AllowsEntity reading alice colleague ∧
    ¬ secureGrant.AllowsEntity reading alice unset ∧
    secureGrant.Definable := by decide

example :
    secureStar.AllowsEntity reading alice unguarded ∧
    ¬ secureStar.AllowsEntity reading alice guarded ∧
    secureStar.AllowsEntity reading aliceSecure guarded ∧
    ¬ secureStar.AllowsEntity reading alice colleague ∧
    ¬ secureStar.AllowsEntity reading alice unset ∧
    secureStar.Definable := by decide

def signedIn : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]]).excluding
    [[("$sign_in", "password")]]
def aliceSso := queryOf [("$sign_in", "sso"), ("@actor.user", "alice")]
def alicePassword := queryOf [("$sign_in", "password"), ("@actor.user", "alice")]

def derived : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("%member", true)]]).excluding
    [[("%hold", true)]]
def teamNote := queryOf [("@id", "n9"), ("@team", "t1"), ("%member", true), ("%hold", false)]
def otherTeamNote :=
  queryOf [("@id", "n10"), ("@team", "t2"), ("%member", false), ("%hold", false)]
def heldNote := queryOf [("@id", "n11"), ("@team", "t1"), ("%member", true), ("%hold", true)]
def holdMissing := queryOf [("@id", "n9"), ("@team", "t1"), ("%member", true)]
def memberMissing := queryOf [("@id", "n9"), ("@team", "t1"), ("%hold", false)]

def heldPrivate : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("%member", true)]]).excluding
    [[("@private", true), ("%hold", true)]]
def anyHold : Policy :=
  (Policy.grant
      [[("sys", "entity"), ("cmd", "load"), ("name", "note"), ("%member", true)]]).excluding
    [[("%hold", "*")]]
def nested : Policy := (derived.union policy).excluding [[("%frozen", true)]]
def clearNote :=
  queryOf [("@id", "n9"), ("@team", "t1"), ("%member", true), ("%hold", false),
    ("%frozen", false)]

example :
    signedIn.AllowsEntity reading aliceSso colleague ∧
    ¬ signedIn.AllowsEntity reading alicePassword colleague ∧
    leftOut (gather reading alice colleague) "$sign_in" = true ∧
    ¬ signedIn.AllowsEntity reading alice colleague ∧
    ¬ (Policy.grant [[("cmd", "load"), ("$sign_in", "sso")]]).AllowsEntity reading alice
      colleague ∧
    (Policy.grant [[("cmd", "load"), ("$sign_in", "sso")]]).AllowsEntity reading aliceSso
      colleague ∧
    ¬ signedIn.AllowsEntity
      (queryOf [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("$sign_in", "sso")]) alice
      (queryOf [("@org", "acme"), ("$sign_in", "sso")]) ∧
    signedIn.Definable := by decide

example :
    derived.AllowsEntity reading alice teamNote ∧
    ¬ derived.AllowsEntity reading alice otherTeamNote ∧
    ¬ derived.AllowsEntity reading alice heldNote ∧
    ¬ derived.AllowsEntity reading alice memberMissing ∧
    ¬ derived.AllowsEntity reading alice holdMissing ∧
    derived.Allows (gather reading alice holdMissing) ∧
    derived.Definable ∧
    gather reading (queryOf [("@actor.user", "alice"), ("%hold", false)]) holdMissing
      "%hold" = none ∧
    ¬ derived.AllowsEntity reading (queryOf [("@actor.user", "alice"), ("%hold", false)])
      holdMissing := by decide

example :
    ¬ heldPrivate.AllowsEntity reading alice (queryOf [("@private", true), ("%member", true)]) ∧
    heldPrivate.AllowsEntity reading alice (queryOf [("@private", false), ("%member", true)]) ∧
    heldPrivate.AllowsEntity reading alice (queryOf [("%member", true), ("%hold", true)]) ∧
    ¬ anyHold.AllowsEntity reading alice teamNote ∧
    ¬ anyHold.AllowsEntity reading alice heldNote ∧
    ¬ anyHold.AllowsEntity reading alice holdMissing ∧
    nested.AllowsEntity reading alice clearNote ∧
    ¬ nested.AllowsEntity reading alice teamNote ∧
    ¬ nested.AllowsEntity reading alice
      (queryOf [("@id", "n9"), ("@team", "t1"), ("%member", true), ("%frozen", false)]) ∧
    heldPrivate.Definable ∧ anyHold.Definable ∧ nested.Definable := by decide

/-! ## A message that names no entity -/

def reporting := queryOf [("role", "report"), ("cmd", "monthly")]
def staffReports : Policy :=
  (Policy.grant [[("role", "report"), ("@actor.staff", true)]]).excluding
    [[("$sign_in", "password")]]
def staffReportsBySso : Policy :=
  .grant [[("role", "report"), ("@actor.staff", true), ("$sign_in", "sso")]]
def staffReportsFilled : Policy :=
  (Policy.grant [[("role", "report"), ("@actor.staff", true), ("$sign_in", "*")]]).excluding
    [[("$sign_in", "password")]]
def auditors : Policy := .grant [[("role", "report"), ("@actor.auditor", true)]]
def reportsMerged : Policy :=
  (staffReportsBySso.union auditors).excluding [[("$sign_in", "password")]]
def readerNotHeld : Policy :=
  (Policy.grant [[("sys", "entity"), ("cmd", "load"), ("name", "note")]]).excluding
    [[("%hold", true)]]

example :
    staffReports.checkMessage reporting [("sign_in", "sso")] [("staff", true)] = .ok true ∧
    staffReports.checkMessage reporting [("sign_in", "password")] [("staff", true)] = .ok false ∧
    staffReports.checkMessage reporting [("sign_in", "sso")] [("staff", false)] = .ok false ∧
    staffReports.checkMessage reporting [] [("staff", true)] = .ok true ∧
    staffReports.check reporting [] [("staff", true)] [] [] [] = .ok false ∧
    staffReports.check reporting [("sign_in", "sso")] [("staff", true)] [] [] [] = .ok true ∧
    staffReports.check reporting [("sign_in", "password")] [("staff", true)] [] [] [] =
      .ok false ∧
    staffReportsBySso.checkMessage reporting [("sign_in", "sso")] [("staff", true)] = .ok true ∧
    staffReportsBySso.checkMessage reporting [("sign_in", "password")] [("staff", true)] =
      .ok false ∧
    staffReportsBySso.checkMessage reporting [] [("staff", true)] = .ok false ∧
    staffReports.checkMessage reporting [("sign_in", "passkey")] [("staff", true)] = .ok true ∧
    staffReportsBySso.checkMessage reporting [("sign_in", "passkey")] [("staff", true)] =
      .ok false := by decide

example :
    staffReportsFilled.checkMessage reporting [("sign_in", "sso")] [("staff", true)] = .ok true ∧
    staffReportsFilled.checkMessage reporting [("sign_in", "password")] [("staff", true)] =
      .ok false ∧
    staffReportsFilled.checkMessage reporting [] [("staff", true)] = .ok false ∧
    staffReportsFilled.checkMessage reporting [("sign_in", "passkey")] [("staff", true)] =
      .ok true ∧
    reportsMerged.checkMessage reporting [("sign_in", "password")] [("auditor", true)] =
      .ok false ∧
    reportsMerged.checkMessage reporting [] [("auditor", true)] = .ok true ∧
    reportsMerged.check reporting [] [("auditor", true)] [] [] [] = .ok false ∧
    staffReportsBySso.checkMessage
      (queryOf [("role", "report"), ("cmd", "monthly"), ("$sign_in", "sso")]) []
      [("staff", true)] = .ok false ∧
    (Policy.grant [[("role", "report"), ("@owner", "*")]]).checkMessage reporting []
      [("user", "alice")] = .ok false ∧
    (Policy.grant [[("role", "report"), ("@org.plan", "*")]]).checkMessage reporting []
      [("user", "alice")] = .ok false ∧
    (Policy.grant [[("role", "report"), ("%member", "*")]]).checkMessage reporting []
      [("user", "alice")] = .ok false := by decide

example :
    ((Policy.grant [[("role", "report")]]).excluding
      [[("@org.suspended", true)]]).checkMessage reporting [] [("user", "alice")] = .ok true ∧
    ((Policy.grant [[("role", "report")]]).excluding
      [[("%hold", true)]]).checkMessage reporting [] [("user", "alice")] = .ok true ∧
    ((Policy.grant [[("role", "report")]]).excluding
      [[("@org.suspended", true)]]).check reporting [] [("user", "alice")] [] [] [] = .ok false ∧
    ((Policy.grant [[("role", "report")]]).excluding
      [[("%hold", true)]]).check reporting [] [("user", "alice")] [] [] [] = .ok false ∧
    (Policy.grant [[("role", "report"), ("@owner", "*")]]).AllowsMessage reporting
      (queryOf [("@owner", "x")]) ∧
    ¬ readerNotHeld.AllowsEntity reading alice heldNote ∧
    readerNotHeld.checkMessage reading [] [("user", "alice")] = .ok true ∧
    (Policy.grant [[("role", "report"), ("@actor.staff", true)]]).Allows
      (queryOf [("role", "report"), ("@actor.staff", true)]) ∧
    (Policy.grant [[("role", "report"), ("@actor.staff", true)]]).checkMessage
      (queryOf [("role", "report"), ("@actor.staff", true)]) [("sign_in", "sso")] [] = .ok false ∧
    staffReports.checkMessage reporting [("sign_in", "sso")] [("Staff", true)] =
      .error (.actorField "Staff") := by decide

/-! ## Found values, patrun releases, roles, and allow/deny rules -/

def sources : Router String :=
  (((Router.empty [] : Router String)
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note")] (some "role reader"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]
      (some "org acme"))
    |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@id", "n1")]
      (some "share n1")

def source (entity : Query) : Option String := sources.find (gather reading alice entity)

def found (stored : List (Pattern × String)) (pairs : List (Key × Value)) : Option String :=
  (stored.foldl (fun router entry => router.add entry.1 (some entry.2))
    (Router.empty [] : Router String)).find (queryOf pairs)

def roleOf : String → Policy
  | "reader" => .grant [[("sys", "entity"), ("cmd", "load"), ("name", "note")]]
  | "author" => .grant [[("sys", "entity"), ("cmd", "save"), ("name", "note")]]
  | _ => .grant []

def rules : List Policy.Rule :=
  [ ⟨[("name", "note"), ("cmd", "remove")], .deny⟩,
    ⟨[("name", "note")], .allow⟩ ]

example :
    source outside = some "role reader" ∧
    source colleague = some "org acme" ∧
    source own = some "share n1" ∧
    (((Router.empty ["@org"] : Router String)
      |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@org", "acme")]
        (some "org acme"))
      |>.add [("sys", "entity"), ("cmd", "load"), ("name", "note"), ("@id", "n1")]
        (some "share n1")).find (gather reading alice own) = some "org acme" ∧
    (Policy.grant (Permission.ofRouter sources)).AllowsEntity reading alice own ∧
    source own ≠ none ∧
    -- patrun 8–11 vs 7.3 / 11 typed-value comparisons
    found [([("a", 1)], "A"), ([("b", 1), ("c", 1)], "BC")]
      [("a", 1), ("b", 1), ("c", 1)] = some "BC" ∧
    found [([], "ROOT"), ([("c", 1)], "C"), ([("a", 1), ("b", 1)], "AB")]
      [("a", 1), ("c", 1)] = some "C" ∧
    found [([("c", 1)], "C"), ([("a", 1)], "A")] [("a", 1), ("c", 1)] = some "A" ∧
    found [([("cmd", "load")], "message"), ([("@id", "n1")], "stored"),
      ([("%member", true)], "derived")]
      [("cmd", "load"), ("@id", "n1"), ("%member", true)] = some "derived" ∧
    found [([("cmd", "load")], "message"), ([("@id", "n1")], "stored")]
      [("cmd", "load"), ("@id", "n1"), ("%member", true)] = some "stored" := by decide

example :
    found [([("a", "*")], "STAR"), ([("a", 1)], "ONE")] [("a", 1)] = some "ONE" ∧
    found [([("a", 1)], "ONE"), ([("a", "*")], "STAR")] [("a", 1)] = some "ONE" ∧
    found [([("a", 1)], "ONE"), ([("a", "*")], "STAR")] [("a", 2)] = some "STAR" ∧
    found [([("a", 1)], "A")] [("a", "1")] = none ∧
    found [([("a", true)], "T")] [("a", "true")] = none ∧
    found [([("a", 1)], "A"), ([("a", "1")], "B")] [("a", 1)] = some "A" ∧
    (Policy.ofRoles ["reader", "author"] roleOf).Allows saving ∧
    (Policy.ofRoles ["reader"] roleOf).Allows reading ∧
    ¬ (Policy.ofRoles ["reader"] roleOf).Allows saving ∧
    ¬ (Policy.ofRoles [] roleOf).Allows reading ∧
    (Policy.ofRules rules).Allows reading ∧
    ¬ (Policy.ofRules rules).Allows removing ∧
    (Policy.ofRules rules.reverse).Allows removing := by decide

end SenecaAccess.EntityExamples
