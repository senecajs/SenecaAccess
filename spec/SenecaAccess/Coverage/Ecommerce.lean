import SenecaAccess.Coverage.Basic

/-!
# Coverage: an online shop

The permission model of a standard online shop that sells to consumers:
visitors who browse, guests who check out without an account, registered
customers, staff in the roles support, fulfilment and catalogue, and
admins who run the shop. `docs/coverage/ecommerce.md` states the reading
taken, and the rules.

**The world.** One shop. Alice and Bob are customers. A visitor browses
in the session `s1`, and a guest who checked out in the session `s3`
holds the tokens of the orders `o7` and `o16`. Sam and Sue are in
support, Fran is in fulfilment, Carl in catalogue, and Ada and Ana are
admins. Sue and Carl also shop, each with an account of their own. Alice
has allowed Sam to act for her.

**The policy of an actor** is built by `policyOf` from the records the
actor holds (`Record`): a browser session, a customer account, a
purchase, a review written, an open return, an order token, a staff
role, and the consents of customers who allowed a member of support to
act for them (`Assist`). Each record gives patterns fixed by its kind,
with its values written in. A review and an open return take away: each
gives an exclusion. A role gives the table of each role it includes. The
policy is put together from three parts:

* the shopper part: what anyone may do, and what the session, account,
  purchase and token records give, apart from anything while the shop
  is closed for maintenance, the staff part of an order, and what the
  review and open return records take away;
* the staff part: the tables of the roles held, apart from card details,
  and apart from deciding the actor's own case as a customer: refunds,
  returns, reviews and coupons;
* the assist part: for each consent, what both the customer and the
  assist table allow.

Around the whole, three exclusions: a disabled account, any write to the
audit log, and any change to a role grant of the actor's own.

**Reading the file.** Each check is put as three `queryOf` queries, each
key under its mark. The message holds the keys with no mark: `sys`,
`cmd`, `name`, and where the sender names them, `part`, `report` and the
`email` a guest types. The actor's query holds the actor's record and
nothing else: `@actor.id` and `@actor.status`. They are fields of the
record the actor acts under, the account's or for a visitor the session's,
so they stay under `@actor.`. Which of the two the call was made by
decides whose policy is checked, as each is an actor with records of its
own (`policyOf`). No pattern tests a fact about the request that the
system establishes, so the analysis takes the core to fill no system
value, and no policy names a `$` key. The third query
holds the fields of the entity that is checked, as `@status`; the records
passed with it, each with the key that says it was passed, as `@shop.`;
and the derived values of the check, under `%`. The records are the
shop's settings, named `shop`, and the order a return is for, named
`order`, which are passed at every check, `order` with no fields where
the entity is not a return; and for an entity of a customer whom a member
of support acts for, that customer's record, named `customer`.
`passedRecords` names the records that the exclusions test, and the file
checks it against the policy of every actor. A list checks each entity it
returns with the message that loads one entity. Each rule has a section,
in the order of the page, with cases allowed and refused, proved
`by decide`. Each derived value is named in its section's doc comment,
with what it is worked out from.
-/

set_option maxRecDepth 8192

namespace SenecaAccess.Coverage.Ecommerce

open Patrun

/-- Facts, each under its marked key. -/
abbrev Facts := List (Key × Value)

/-! ## Patterns -/

/-- A pattern for an action on an entity of one kind, with more pairs. -/
def onEntity (cmd name : Value) (pairs : Facts) : Pattern :=
  ("sys", "entity") :: ("cmd", cmd) :: ("name", name) :: pairs

/-- The patterns for several actions on an entity of one kind, with the same pairs. -/
def onEach (cmds : List Value) (name : Value) (pairs : Facts) : Permission :=
  cmds.map fun cmd => onEntity cmd name pairs

/-- The patterns for several actions on entities of several kinds, with the same pairs. -/
def onKinds (cmds names : List Value) (pairs : Facts) : Permission :=
  names.flatMap fun name => onEach cmds name pairs

/-- The four operations on an entity. -/
def everyOperation : List Value := ["load", "create", "update", "remove"]

/-- The exclusion of every entity that has a value for the key: what is left asks
for the key to be absent. -/
def without (key : Key) : Permission := [[(key, "*")]]

/-! ## Records -/

/-- The roles of staff. An admin is staff too. -/
inductive StaffRole where
  /-- Answers customers: reads their records, refunds, decides returns. -/
  | support
  /-- Ships orders and keeps stock. -/
  | fulfilment
  /-- Keeps the catalogue: products, categories, prices, coupons, reviews. -/
  | catalogue
  /-- Runs the shop. -/
  | admin

/-- A record that says what an actor holds. -/
inductive Record where
  /-- A browser session, with its id, held by whoever has its cookie. -/
  | session (session : Value)
  /-- A customer account, with the customer's id, verified email address, and `true`
  when it is the account of a member of staff. -/
  | account (customer email : Value) (staff : Bool)
  /-- A product the customer has received, from a delivered order. -/
  | purchase (customer product : Value)
  /-- A review the customer has written of a product, with the review's id. It gives
  the editing of that review, and it takes away: one review of a product is the limit. -/
  | review (id customer product : Value)
  /-- A return of the customer's that is open, for an order. It takes away: one open
  return of an order is the limit. -/
  | openReturn (order : Value)
  /-- The token emailed to a guest for one order, which names the order. -/
  | orderToken (order : Value)
  /-- A staff role. -/
  | role (role : StaffRole)

/--
A customer's consent that a member of support may act for them. The link
to the customer is followed to the customer's own records.
-/
structure Assist where
  /-- The records of the customer who gave the consent. -/
  records : List Record

/-- An actor: who they are, what is stored about their account, and what they hold. -/
structure Actor where
  /-- The id of the actor: an account, or for a visitor their session. -/
  id : Value
  /-- The state of the account: `active`, `disabled`, or `anonymous` for a visitor. -/
  status : Value
  /-- The records the actor holds. -/
  records : List Record
  /-- The consents of customers the actor may act for. -/
  assists : List Assist := []

/-- The facts about an actor: the fields of the record named `actor`, which is the
account's, or for a visitor the session's. The analysis takes the core to fill no
system value, so no `$` key stands beside them. -/
def Actor.query (actor : Actor) : Query :=
  queryOf [("@actor.id", actor.id), ("@actor.status", actor.status)]

/-! ## The fixed tables -/

/-- What anyone may do, a visitor included. -/
def publicGrants : Permission :=
  [ onEntity "load" "product" [("@status", "published")],
    onEntity "load" "category" [("@status", "published")],
    onEntity "load" "review" [("@status", "approved")],
    onEntity "load" "wishlist" [("@visibility", "shared")],
    onEntity "add_to_cart" "product" [("@status", "published"), ("@age_limit", 0)] ]

/-- What anyone may do: the public grants, and reading a guest order once the
email typed for it is found to be the order's. -/
def publicPolicy : Policy :=
  Policy.merge
    [ .grant publicGrants,
      (Policy.grant [onEntity "load" "order" [("%email_matches", true)]]).excluding
        (without "@customer") ]

/-- The redeeming of a coupon with uses left, overall and for this customer, and
within its dates, with more pairs. -/
def redeemPattern (pairs : Facts) : Pattern :=
  onEntity "redeem" "coupon"
    (pairs ++ ([("%uses", "left"), ("%dates", "valid"), ("%customer_uses", "left")] : Facts))

/-- What a customer account gives that names its customer, apart from carts and
records shared with a session. -/
def accountGrants (customer email : Value) (staff : Bool) : Permission :=
  [ onEntity "load" "profile" [("@customer", customer)],
    onEntity "export" "profile" [("@customer", customer)],
    onEntity "erase" "profile" [("@customer", customer), ("@staff_account", false)],
    onEntity "update" "profile"
      [("@customer", customer), ("@email", email), ("@staff_account", staff)],
    onEntity "load" "order" [("@customer", customer)],
    onEntity "load" "payment" [("@customer", customer)],
    onEntity "create" "order" [("@customer", customer), ("@status", "pending")],
    onEntity "update" "order"
      [("@customer", customer), ("@status", "pending"), ("%changes", "delivery")],
    onEntity "update" "order"
      [("@customer", customer), ("@status", "paid"), ("%changes", "delivery")],
    onEntity "cancel" "order" [("@customer", customer), ("@status", "pending")],
    onEntity "cancel" "order" [("@customer", customer), ("@status", "paid")],
    redeemPattern [("@audience", "public")],
    redeemPattern [("@customer", customer)],
    onEntity "add_to_cart" "product"
      [("@status", "published"), ("@age_limit", 18), ("%of_age", true)],
    onEntity "create" "return"
      [("@customer", customer), ("@order.customer", customer),
        ("@order.status", "delivered"), ("@status", "requested"),
        ("%return_window", "open")],
    onEntity "load" "return" [("@customer", customer)],
    onEntity "load" "review" [("@customer", customer)],
    onEntity "remove" "review" [("@customer", customer)] ]

/-- What a record gives, outside the staff roles. -/
def recordPolicy : Record → Policy
  | .session session =>
    (Policy.grant
      (onEach everyOperation "cart" [("@session", session)] ++
        [ onEntity "create" "order"
            [("@session", session), ("@status", "pending"), ("@shop.guest_checkout", true)],
          redeemPattern [("@audience", "public")] ])).excluding
      (without "@customer")
  | .account customer email staff =>
    Policy.merge
      [ (Policy.grant
          (onKinds everyOperation ["address", "payment_method", "cart", "wishlist"]
            [("@customer", customer)])).excluding (without "@session"),
        (Policy.grant [onEntity "load" "order" [("@email", email)]]).excluding
          (without "@customer"),
        .grant (accountGrants customer email staff) ]
  | .purchase customer product =>
    .grant
      [ onEntity "create" "review"
          [("@customer", customer), ("@product", product), ("@status", "pending")] ]
  | .review id customer product =>
    .grant
      [ onEntity "update" "review"
          [("@id", id), ("@customer", customer), ("@product", product),
            ("@status", "pending")] ]
  | .orderToken order =>
    (Policy.grant
      [ onEntity "load" "order" [("@id", order), ("%token_valid", true)],
        onEntity "cancel" "order"
          [("@id", order), ("@status", "pending"), ("%token_valid", true)],
        onEntity "cancel" "order"
          [("@id", order), ("@status", "paid"), ("%token_valid", true)],
        onEntity "create" "return"
          [("@order", order), ("@order.status", "delivered"), ("@status", "requested"),
            ("%return_window", "open"), ("%token_valid", true)] ]).excluding
      (without "@customer")
  | _ => .grant []

/-- What a record takes away, outside the staff roles. -/
def recordExclusions : Record → Permission
  | .review _ customer product =>
    [onEntity "create" "review" [("@customer", customer), ("@product", product)]]
  | .openReturn order => [onEntity "create" "return" [("@order", order)]]
  | _ => []

/-- What each staff role gives of its own. A decision on a return asks for the record
of the order, by its `@order.email` with the star: every order has an email, so a return
that is checked without its order is refused. -/
def roleTable : StaffRole → Permission
  | .support =>
    onKinds ["load"]
      ["profile", "address", "payment_method", "cart", "order", "payment", "return"] [] ++
    onEach ["disable", "enable"] "profile" [("@staff_account", false)] ++
    [ onEntity "cancel" "order" [("@status", "pending")],
      onEntity "cancel" "order" [("@status", "paid")],
      onEntity "refund" "order" [("@status", "paid"), ("%refund_size", "small")],
      onEntity "refund" "order" [("@status", "delivered"), ("%refund_size", "small")] ] ++
    onEach ["approve", "reject"] "return" [("@status", "requested"), ("@order.email", "*")]
  | .fulfilment =>
    [ onEntity "load" "order" [("@status", "paid")],
      onEntity "load" "order" [("@status", "shipped")],
      onEntity "ship" "order" [("@status", "paid")],
      onEntity "deliver" "order" [("@status", "shipped")] ] ++
    onEach ["load", "update"] "stock" []
  | .catalogue =>
    onKinds everyOperation ["product", "category", "coupon"] [] ++
    [onEntity "load" "stock" []] ++
    onEach ["approve", "reject"] "review" [("@status", "pending")] ++
    ([[("sys", "report"), ("cmd", "view"), ("report", "products")]] : Permission)
  | .admin =>
    [ onEntity "refund" "order" [("@status", "paid")],
      onEntity "refund" "order" [("@status", "delivered")] ] ++
    onEach ["load", "create"] "staff" [] ++
    onEach ["update", "remove"] "staff" [("%admin_remains", true)] ++
    onEach ["disable", "enable"] "profile"
      [("@staff_account", true), ("%admin_remains", true)] ++
    [ onEntity "create" "role_grant" [],
      onEntity "remove" "role_grant" [("%admin_remains", true)] ] ++
    onEach ["load", "update"] "settings" [] ++
    ([ [("sys", "report"), ("cmd", "view"), ("report", "*")],
      onEntity "load" "audit" [] ] : Permission)

/-- The roles a role includes, itself among them. An admin has the reach of every role. -/
def includes : StaffRole → List StaffRole
  | .admin => [.support, .fulfilment, .catalogue, .admin]
  | role => [role]

/-- The roles a record gives, with the roles they include. -/
def rolesOf : Record → List StaffRole
  | .role role => includes role
  | _ => []

/-- What a member of staff may not do as staff about their own account as a customer:
refund its orders, decide its returns or reviews, or make it a coupon. An order or
return is theirs by the account, or by the verified email of a guest order. -/
def ownCases : Record → Permission
  | .account customer email _ =>
    [ onEntity "refund" "order" [("@customer", customer)],
      onEntity "refund" "order" [("@email", email)] ] ++
    onEach ["approve", "reject"] "return" [("@order.customer", customer)] ++
    onEach ["approve", "reject"] "return" [("@order.email", email)] ++
    onEach ["approve", "reject"] "review" [("@customer", customer)] ++
    onEach ["create", "update"] "coupon" [("@customer", customer)]
  | _ => []

/-- What a member of support may do while acting for a customer, while that
customer's account is active. -/
def assistTable : Permission :=
  onKinds ["load"] ["profile", "address", "cart", "order"] [("@customer.status", "active")] ++
  onKinds ["create", "update"] ["cart", "order"] [("@customer.status", "active")]

/-! ## The policy of an actor -/

/-- What any actor may do outside the staff roles: what anyone may, and what the
records give. Nothing of it while the shop is closed for maintenance, nothing of the
staff part of an order, and nothing the records take away. -/
def shopperPolicy (records : List Record) : Policy :=
  (Policy.merge (publicPolicy :: records.map recordPolicy)).excluding
    ([("@shop.maintenance", true)] :: [("name", "order"), ("part", "internal")] ::
      records.flatMap recordExclusions)

/-- What the staff roles held allow. No role reads card details, and none decides
the actor's own case as a customer. -/
def staffPolicy (records : List Record) : Policy :=
  (Policy.grant ((records.flatMap rolesOf).flatMap roleTable)).excluding
    ([("part", "card")] :: records.flatMap ownCases)

/-- Acting for a customer: what both the customer and the assist table allow. -/
def assistPolicy (assist : Assist) : Policy :=
  Policy.both (shopperPolicy assist.records) (.grant assistTable)

/-- What no actor may do: anything at all while the account is disabled, any write to
the audit log, and any change to a role grant of the actor's own. -/
def everywhere (id : Value) : Permission :=
  [ [("@actor.status", "disabled")],
    onEntity "create" "audit" [],
    onEntity "update" "audit" [],
    onEntity "remove" "audit" [],
    [("name", "role_grant"), ("@staff", id)] ]

/-- **The policy of an actor**, built from the records the actor holds. -/
def policyOf (actor : Actor) : Policy :=
  (Policy.merge
      ([shopperPolicy actor.records, staffPolicy actor.records] ++
        actor.assists.map assistPolicy)).excluding
    (everywhere actor.id)

/-! ## The world: actors -/

/-- Alice's records. She has received the products `p1` and `p4`, has reviewed `p4`,
and has a return open for the order `o17`. -/
def aliceRecords : List Record :=
  [ .account "alice" "alice@example.com" false, .purchase "alice" "p1",
    .purchase "alice" "p4", .review "r8" "alice" "p4", .openReturn "o17" ]

/-- A visitor, browsing in the session `s1`. -/
def visitor : Actor := ⟨"s1", "anonymous", [.session "s1"], []⟩

/-- A guest who checked out in the session `s3`, and holds the tokens of the orders `o7`
and `o16`. -/
def guest : Actor :=
  ⟨"s3", "anonymous", [.session "s3", .orderToken "o7", .orderToken "o16"], []⟩

/-- The guest once a return of the order `o16` is open. The application follows the
stored link from the token to its order, and gives the record of the open return. -/
def guestWithOpenReturn : Actor :=
  ⟨"s3", "anonymous",
    [.session "s3", .orderToken "o7", .orderToken "o16", .openReturn "o16"], []⟩

/-- Alice, a customer. -/
def alice : Actor := ⟨"alice", "active", aliceRecords, []⟩

/-- Alice with her account disabled. She holds the same records. -/
def aliceDisabled : Actor := ⟨"alice", "disabled", aliceRecords, []⟩

/-- Bob, a customer. -/
def bob : Actor := ⟨"bob", "active", [.account "bob" "bob@example.com" false], []⟩

/-- Sam, in support, whom Alice has allowed to act for her. -/
def sam : Actor := ⟨"sam", "active", [.role .support], [⟨aliceRecords⟩]⟩

/-- Sue, in support, who also shops with an account of her own. No customer has
allowed her to act for them. -/
def sue : Actor :=
  ⟨"sue", "active", [.role .support, .account "sue" "sue@example.com" true], []⟩

/-- Fran, in fulfilment. -/
def fran : Actor := ⟨"fran", "active", [.role .fulfilment], []⟩

/-- Carl, in catalogue, who also shops with an account of his own. -/
def carl : Actor :=
  ⟨"carl", "active", [.role .catalogue, .account "carl" "carl@example.com" true], []⟩

/-- Ada, an admin. -/
def ada : Actor := ⟨"ada", "active", [.role .admin], []⟩

/-! ## Every policy can be defined

Every key that the policy of each actor of the world names is one a policy
may name, and each pattern of it gives each key once. So each policy can be
defined (`Policy.Definable`), and an implementation is given it back when
it defines it (`Policy.define`). The larger policies list more keys than
the elaborator's `decide` walks within its depth of recursion, so the
kernel checks each policy (`decide +kernel`).
-/

example : (policyOf visitor).Definable := by decide +kernel
example : (policyOf guest).Definable := by decide +kernel
example : (policyOf guestWithOpenReturn).Definable := by decide +kernel
example : (policyOf alice).Definable := by decide +kernel
example : (policyOf aliceDisabled).Definable := by decide +kernel
example : (policyOf bob).Definable := by decide +kernel
example : (policyOf sam).Definable := by decide +kernel
example : (policyOf sue).Definable := by decide +kernel
example : (policyOf fran).Definable := by decide +kernel
example : (policyOf carl).Definable := by decide +kernel
example : (policyOf ada).Definable := by decide +kernel

/-! ## The records every check is passed

A record that is not passed counts as left out, and a pair of an
exclusion that tests one of its fields counts as met. So every check
passes each record that an exclusion of some policy tests, with no fields
where the entity has none. The exclusions test two: `shop`, for
`@shop.maintenance`, and `order`, for `@order.customer` and
`@order.email`. The actor's record is never left out, and `customer` is
tested by a grant alone.
-/

/-- The records that every check passes, as the exclusions of every policy need. -/
def passedRecords : List String := ["shop", "order"]

/-- The actors of the world. Among them they hold each staff role, an account with a
role and without, a session, order tokens and an open return. -/
def actors : List Actor :=
  [visitor, guest, guestWithOpenReturn, alice, aliceDisabled, bob, sam, sue, fran, carl, ada]

/-- **Every record an exclusion tests is passed.** For the policy of every actor of
the world, each record of `Policy.excludedRecords` is one of `passedRecords`. -/
example : ∀ actor ∈ actors, ∀ record ∈ (policyOf actor).excludedRecords,
    record ∈ passedRecords := by decide +kernel

/-! ## The world: messages and the shop -/

/-- The message of an action on an entity of one kind, with more keys the sender
writes. -/
def request (cmd name : Value) (more : Facts := []) : Query :=
  queryOf (([("sys", "entity"), ("cmd", cmd), ("name", name)] : Facts) ++ more)

/-- The record of the shop's settings, named `shop`: the key that says it was passed,
whether the shop is closed for maintenance, and whether guests may check out. -/
def shop (maintenance guestCheckout : Bool) : Facts :=
  [("@shop.", true), ("@shop.maintenance", maintenance),
    ("@shop.guest_checkout", guestCheckout)]

/-- The record of the shop's settings passed with no fields: the key that says it was
passed, alone. The application does not pass it so, as the shop's record always has
both fields. -/
def emptyShop : Facts := [("@shop.", true)]

/-- The key that says the record named `order` was passed. Every check passes the
record. With a return, the fields of the order it is for come with the return's
facts. With any other entity the record has no fields, and this key is all of it. -/
def orderPassed : Facts := [("@order.", true)]

/-- The facts passed with an entity: its fields, the records as given, and the values
derived for this check. -/
def passed (records entity derived : Facts) : Query :=
  queryOf (entity ++ records ++ derived)

/-- The facts passed with an entity while the shop is open, with guest checkout on: the
records `shop` and `order` are both passed. -/
def inShop (entity : Facts) (derived : Facts := []) : Query :=
  passed (shop false true ++ orderPassed) entity derived

/-- The facts passed with an entity while the shop is closed for maintenance. -/
def inClosedShop (entity : Facts) (derived : Facts := []) : Query :=
  passed (shop true true ++ orderPassed) entity derived

-- `inShop` passes every record of `passedRecords`.
example : ∀ record ∈ passedRecords,
    inShop [] [] (markRecord record) = some (.boolean true) := by decide

/-- The ids of a list of entities. -/
def ids (entities : List Query) : List (Option Value) :=
  entities.map (· "@id")

/-! ## The world: entities -/

/-- A published product. -/
def shirt : Facts := [("@id", "p1"), ("@status", "published"), ("@age_limit", 0)]

/-- A draft product. -/
def draftShirt : Facts := [("@id", "p2"), ("@status", "draft"), ("@age_limit", 0)]

/-- A published product sold only to customers of 18 or over. -/
def wine : Facts := [("@id", "p3"), ("@status", "published"), ("@age_limit", 18)]

/-- A published category. -/
def shirts : Facts := [("@id", "c1"), ("@status", "published")]

/-- A draft category. -/
def newCategory : Facts := [("@id", "c2"), ("@status", "draft")]

/-- Alice's address. -/
def aliceAddress : Facts := [("@id", "a1"), ("@customer", "alice")]

/-- Bob's address. -/
def bobAddress : Facts := [("@id", "a2"), ("@customer", "bob")]

/-- Alice's address, rewritten to name Bob. -/
def aliceAddressGiven : Facts := [("@id", "a1"), ("@customer", "bob")]

/-- A profile, with its customer, the verified email, a display name, and whether
it is the account of a member of staff. -/
def profile (customer email name : Value) (staff : Bool) : Facts :=
  [("@id", customer), ("@customer", customer), ("@email", email), ("@display", name),
    ("@staff_account", staff)]

/-- Alice's profile. -/
def aliceProfile := profile "alice" "alice@example.com" "Alice" false

/-- Alice's profile with a new display name. -/
def aliceProfileRenamed := profile "alice" "alice@example.com" "Alice B" false

/-- Alice's profile rewritten with Bob's email. -/
def aliceProfileBobEmail := profile "alice" "bob@example.com" "Alice" false

/-- Alice's profile rewritten as a staff account. -/
def aliceProfileStaff := profile "alice" "alice@example.com" "Alice" true

/-- Bob's profile. -/
def bobProfile := profile "bob" "bob@example.com" "Bob" false

/-- Sue's profile, the account of a member of staff. -/
def sueProfile := profile "sue" "sue@example.com" "Sue" true

/-- The profile of an admin who shops. -/
def adaProfile := profile "ada" "ada@example.com" "Ada" true

/-- The cart of the session `s1`. -/
def sessionCart : Facts := [("@id", "k1"), ("@session", "s1")]

/-- The cart of the session `s2`. -/
def otherSessionCart : Facts := [("@id", "k2"), ("@session", "s2")]

/-- A cart in the session `s1` that names Bob as its customer. -/
def sessionCartForBob : Facts := [("@id", "k3"), ("@session", "s1"), ("@customer", "bob")]

/-- A cart of Alice's that names the visitor's session `s1`. -/
def aliceCartInSession : Facts := [("@id", "k4"), ("@customer", "alice"), ("@session", "s1")]

/-- Bob's wishlist, shared by link. -/
def bobShared : Facts := [("@id", "w1"), ("@customer", "bob"), ("@visibility", "shared")]

/-- Bob's private wishlist. -/
def bobPrivate : Facts := [("@id", "w2"), ("@customer", "bob"), ("@visibility", "private")]

/-- Alice's saved payment method. -/
def aliceCard : Facts := [("@id", "m1"), ("@customer", "alice")]

/-- The payment for Alice's paid order. -/
def alicePayment : Facts := [("@id", "y1"), ("@customer", "alice"), ("@order", "o2")]

/-- The payment for Bob's paid order. -/
def bobPayment : Facts := [("@id", "y2"), ("@customer", "bob"), ("@order", "o5")]

/-- An order with its id, customer, state and email, and a total of 50. -/
def order (id customer status email : Value) : Facts :=
  [("@id", id), ("@customer", customer), ("@status", status), ("@email", email),
    ("@total", 50)]

/-- Alice's pending order. -/
def alicePending := order "o1" "alice" "pending" "alice@example.com"

/-- Alice's paid order. -/
def alicePaid := order "o2" "alice" "paid" "alice@example.com"

/-- Alice's shipped order. -/
def aliceShipped := order "o3" "alice" "shipped" "alice@example.com"

/-- Alice's delivered order. -/
def aliceDelivered := order "o4" "alice" "delivered" "alice@example.com"

/-- Alice's cancelled order. -/
def aliceCancelled := order "o6" "alice" "cancelled" "alice@example.com"

/-- Bob's paid order. -/
def bobPaid := order "o5" "bob" "paid" "bob@example.com"

/-- An account order of Bob's, placed with Alice's email. -/
def bobOrderAliceEmail := order "o14" "bob" "paid" "alice@example.com"

/-- Sue's own delivered order, as a customer. -/
def sueDelivered := order "o15" "sue" "delivered" "sue@example.com"

/-- A guest order, with its id, session, state and email. It names no customer. -/
def guestOrderOf (id session status email : Value) : Facts :=
  [("@id", id), ("@session", session), ("@status", status), ("@email", email)]

/-- A guest order Sue placed with her verified email. -/
def sueGuestOrder := guestOrderOf "o30" "s9" "delivered" "sue@example.com"

/-- A guest order placed in the session `s3`, whose token the guest holds. -/
def guestOrder := guestOrderOf "o7" "s3" "pending" "guest@example.com"

/-- Another guest order, placed with another email. -/
def otherGuestOrder := guestOrderOf "o8" "s4" "pending" "other@example.com"

/-- A guest order placed with Alice's email before she had an account. -/
def aliceGuestOrder := guestOrderOf "o9" "s5" "delivered" "alice@example.com"

/-- The guest's delivered order, whose token they hold. -/
def guestDelivered := guestOrderOf "o16" "s3" "delivered" "guest@example.com"

/-- A new order the visitor places as a guest. -/
def newGuestOrder : Facts := [("@id", "o10"), ("@session", "s1"), ("@status", "pending")]

/-- A new order in the visitor's session that names Bob as its customer. -/
def guestOrderForBob : Facts :=
  [("@id", "o20"), ("@session", "s1"), ("@status", "pending"), ("@customer", "bob")]

/-- A public coupon. -/
def publicCoupon : Facts := [("@id", "q1"), ("@audience", "public")]

/-- A coupon tied to Alice. -/
def aliceCoupon : Facts := [("@id", "q2"), ("@customer", "alice")]

/-- A coupon tied to Bob. -/
def bobCoupon : Facts := [("@id", "q3"), ("@customer", "bob")]

/-- The stock of the shirt. -/
def shirtStock : Facts := [("@id", "t1"), ("@product", "p1")]

/-- A return, with its id, author, the order, the record of that order passed under
the name `order` with its customer, email and state as stored, and its own state. The
key that says the record was passed is written by `inShop`. -/
def returnOf (id customer order orderCustomer orderEmail orderStatus status : Value) :
    Facts :=
  [("@id", id), ("@customer", customer), ("@order", order),
    ("@order.customer", orderCustomer), ("@order.email", orderEmail),
    ("@order.status", orderStatus), ("@status", status)]

/-- A return of a guest order, with its id, the order, and the record of that order
with its email and state as stored. Neither the return nor the order names a
customer. -/
def guestReturnOf (id order orderEmail orderStatus : Value) : Facts :=
  [("@id", id), ("@order", order), ("@order.email", orderEmail),
    ("@order.status", orderStatus), ("@status", "requested")]

/-- A return Alice opens for her delivered order. -/
def aliceReturn :=
  returnOf "u1" "alice" "o4" "alice" "alice@example.com" "delivered" "requested"

/-- A return Alice would open for her shipped order. -/
def aliceEarlyReturn :=
  returnOf "u2" "alice" "o3" "alice" "alice@example.com" "shipped" "requested"

/-- A return Alice would open for Bob's delivered order. -/
def aliceReturnOnBobs :=
  returnOf "u9" "alice" "o13" "bob" "bob@example.com" "delivered" "requested"

/-- A return Alice would open already approved. -/
def aliceReturnApproved :=
  returnOf "u1" "alice" "o4" "alice" "alice@example.com" "delivered" "approved"

/-- A second return Alice would open for the order `o17`, whose return is open. -/
def aliceSecondReturn :=
  returnOf "u7" "alice" "o17" "alice" "alice@example.com" "delivered" "requested"

/-- A return already approved. -/
def approvedReturn :=
  returnOf "u3" "bob" "o11" "bob" "bob@example.com" "delivered" "approved"

/-- Sue's own return, as a customer. -/
def sueReturn := returnOf "u4" "sue" "o15" "sue" "sue@example.com" "delivered" "requested"

/-- A return of the guest order Sue placed with her email. -/
def sueGuestReturn := guestReturnOf "u5" "o30" "sue@example.com" "delivered"

/-- Alice's return, its own fields alone, with no field of its order. -/
def aliceReturnFields : Facts :=
  [("@id", "u1"), ("@customer", "alice"), ("@order", "o4"), ("@status", "requested")]

/-- Sue's own return, its own fields alone, with no field of its order. -/
def sueReturnFields : Facts :=
  [("@id", "u4"), ("@customer", "sue"), ("@order", "o15"), ("@status", "requested")]

/-- Sue's own return, checked with the state of its order and nothing else of it. -/
def sueReturnWithStateAlone : Facts :=
  sueReturnFields ++ ([("@order.status", "delivered")] : Facts)

/-- A return of Sue's of an order she placed from her account with another email, whose
record is passed without its `customer`. -/
def sueReturnOtherEmail : Facts :=
  [("@id", "u12"), ("@customer", "sue"), ("@order", "o18"),
    ("@order.email", "sue.work@example.com"), ("@order.status", "delivered"),
    ("@status", "requested")]

/-- The same return, with the order's `customer` passed. -/
def sueReturnOtherEmailWhole : Facts :=
  sueReturnOtherEmail ++ ([("@order.customer", "sue")] : Facts)

/-- The guest's return of their delivered order. -/
def guestReturn := guestReturnOf "u6" "o16" "guest@example.com" "delivered"

/-- A second return the guest would open of the order `o16`, whose return is open. -/
def guestSecondReturn := guestReturnOf "u11" "o16" "guest@example.com" "delivered"

/-- A return the guest would open of their pending order. -/
def guestEarlyReturn := guestReturnOf "u8" "o7" "guest@example.com" "pending"

/-- A return the guest would open of another guest's delivered order. -/
def otherGuestReturn := guestReturnOf "u10" "o8" "other@example.com" "delivered"

/-- A review with its id, author, product and state. -/
def review (id customer product status : Value) : Facts :=
  [("@id", id), ("@customer", customer), ("@product", product), ("@status", status)]

/-- A pending order as support sees it while acting for a customer: with the record of
that customer passed under the name `customer`, the key that says so, and the state of
their account. -/
def assisted (id customer accountStatus : Value) : Facts :=
  [("@id", id), ("@customer", customer), ("@status", "pending"), ("@total", 50),
    ("@customer.", true), ("@customer.status", accountStatus)]

/-- A cart of a customer as support sees it while acting for them, with the record of
that customer passed under the name `customer`. -/
def assistedCart (id customer accountStatus : Value) : Facts :=
  [("@id", id), ("@customer", customer), ("@customer.", true),
    ("@customer.status", accountStatus)]

/-! ## The world: staff entities -/

/-- Sam's staff account. -/
def samAccount : Facts := [("@id", "sam")]

/-- A role grant, with its id, the member of staff and the role. -/
def roleGrant (id staff role : Value) : Facts :=
  [("@id", id), ("@staff", staff), ("@role", role)]

/-- The shop's settings, as an entity. -/
def settings : Facts := [("@id", "shop")]

/-- An entry of the audit log. -/
def auditEntry : Facts := [("@id", "e1")]

/-! ## Accounts and the shop -/

/-! ### Rule 1: A disabled account is refused everything, whatever it holds (Covered)

The state is a field of the actor's record, `@actor.status`, which the
application passes at every check.
-/

example : (policyOf alice).AllowsOperation (request "load" "address") alice.query
    (.load (inShop aliceAddress)) := by decide
example : ¬ (policyOf aliceDisabled).AllowsOperation (request "load" "address")
    aliceDisabled.query (.load (inShop aliceAddress)) := by decide
example : ¬ (policyOf aliceDisabled).AllowsOperation (request "load" "product")
    aliceDisabled.query (.load (inShop shirt)) := by decide
example : ¬ (policyOf aliceDisabled).AllowsEntity (request "export" "profile")
    aliceDisabled.query (inShop aliceProfile) := by decide

/-- The exclusion of a disabled account matches a gathered query whose actor's
record says the account is disabled. -/
theorem matches_disabled {message facts entity : Query}
    (hdisabled : facts "@actor.status" = some "disabled") :
    Matches [("@actor.status", "disabled")] (gather message facts entity) := by
  refine (matches_single_iff (by decide)).mpr ?_
  rw [gather_of_stored (key := "@actor.status") (by decide), hdisabled]
  rfl

/--
**No disabled account is allowed anything**, for every actor, message and
entity. The exclusion is around the whole policy, so no record, role or
consent reaches past it.
-/
theorem policyOf_refuses_disabled (actor : Actor) {message facts entity : Query}
    (hdisabled : facts "@actor.status" = some "disabled") :
    ¬ (policyOf actor).AllowsEntity message facts entity := fun h =>
  Policy.not_allows_excluding_of_permits
    ⟨_, List.mem_cons_self, matches_disabled hdisabled⟩ h.allows

/-! ### Rule 2: While the shop is closed for maintenance, only staff reach it (Covered)

The setting is a field of the shop's record, `@shop.maintenance`, which
the application passes at every check, as `true` or `false`.

The shop's record is one that an exclusion tests. When it is not passed,
the pair counts as met, and the exclusion has nothing else to test: the
whole shopper part is refused, as though the shop were closed. When it is
passed with no fields, the field is absent and the pair is not met: the
exclusion does not apply, so the application passes the field at every
check.
-/

example : (policyOf visitor).AllowsOperation (request "load" "product") visitor.query
    (.load (inShop shirt)) := by decide
example : ¬ (policyOf visitor).AllowsOperation (request "load" "product") visitor.query
    (.load (inClosedShop shirt)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "load" "address") alice.query
    (.load (inClosedShop aliceAddress)) := by decide
example : (policyOf carl).AllowsOperation (request "load" "product") carl.query
    (.load (inClosedShop draftShirt)) := by decide
-- With the shop's record not passed, `@shop.maintenance` is left out, and the visitor is
-- refused. The staff part does not test the record, so Carl still reaches the catalogue.
example : leftOut (gather (request "load" "product") visitor.query (passed orderPassed shirt []))
    "@shop.maintenance" = true := by decide
example : ¬ (policyOf visitor).AllowsOperation (request "load" "product") visitor.query
    (.load (passed orderPassed shirt [])) := by decide
example : (policyOf carl).AllowsOperation (request "load" "product") carl.query
    (.load (passed orderPassed draftShirt [])) := by decide
-- With the shop's record passed with no fields, `@shop.maintenance` is absent and not
-- left out. The exclusion does not apply, and the visitor reads the product.
example : leftOut (gather (request "load" "product") visitor.query
    (passed (emptyShop ++ orderPassed) shirt [])) "@shop.maintenance" = false := by decide
example : (policyOf visitor).AllowsOperation (request "load" "product") visitor.query
    (.load (passed (emptyShop ++ orderPassed) shirt [])) := by decide

/-! ### Rule 3: A customer reads and changes their own records, and nobody else's (Covered)

The records are addresses, saved payment methods, carts and wishlists. A
customer's own record cannot name a browser session, so that no customer
puts a record in a visitor's reach.
-/

example : (policyOf alice).AllowsOperation (request "load" "address") alice.query
    (.load (inShop aliceAddress)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "load" "address") alice.query
    (.load (inShop bobAddress)) := by decide
-- An update cannot hand an address to someone else: the written address is not hers.
example : ¬ (policyOf alice).AllowsOperation (request "update" "address") alice.query
    (.update (inShop aliceAddress) (inShop aliceAddressGiven)) := by decide
-- A cart of hers that names the visitor's session is refused.
example : ¬ (policyOf alice).AllowsOperation (request "create" "cart") alice.query
    (.create (inShop aliceCartInSession)) := by decide

/-! ### Rule 4: A customer changes their profile, but not its email or staff status (Covered)

The verified email, and whether the account is a member of staff's, are
written into the grant from the account record. The grant is checked on
the stored and the written profile, so both must hold them. The email is
changed by verifying a new address, outside the rule.
-/

example : (policyOf alice).AllowsOperation (request "update" "profile") alice.query
    (.update (inShop aliceProfile) (inShop aliceProfileRenamed)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "update" "profile") alice.query
    (.update (inShop aliceProfile) (inShop aliceProfileBobEmail)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "update" "profile") alice.query
    (.update (inShop aliceProfile) (inShop aliceProfileStaff)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "update" "profile") alice.query
    (.update (inShop bobProfile) (inShop bobProfile)) := by decide

/-! ### Rule 5: A customer exports and erases their own data (Covered)

Both are actions on the stored profile, whose `@customer` decides. The
message names the profile asked for, and says nothing that is trusted.
-/

example : (policyOf alice).AllowsEntity (request "export" "profile") alice.query
    (inShop aliceProfile) := by decide
example : ¬ (policyOf alice).AllowsEntity (request "export" "profile") alice.query
    (inShop bobProfile) := by decide
example : (policyOf alice).AllowsEntity (request "erase" "profile") alice.query
    (inShop aliceProfile) := by decide
example : ¬ (policyOf alice).AllowsEntity (request "erase" "profile") alice.query
    (inShop bobProfile) := by decide

/-! ### Rule 6: Support staff and admins disable and enable a customer's account (Covered) -/

example : (policyOf sue).AllowsEntity (request "disable" "profile") sue.query
    (inShop bobProfile) := by decide
example : (policyOf ada).AllowsEntity (request "enable" "profile") ada.query
    (inShop bobProfile) := by decide
example : ¬ (policyOf carl).AllowsEntity (request "disable" "profile") carl.query
    (inShop bobProfile) := by decide
example : ¬ (policyOf alice).AllowsEntity (request "disable" "profile") alice.query
    (inShop aliceProfile) := by decide

/-! ### Rule 7: Only an admin disables or enables a staff account; none erases their own (Covered)

The profile stores `@staff_account: true` when it is the account of a
member of staff. Support's grant asks for `@staff_account: false`, so a
missing field refuses. The admin's grant asks for the derived value of
rule 51. The customer's `erase` grant of rule 5 asks for
`@staff_account: false` as well, so a member of staff does not take their
own account away, and rule 51 is not passed by.
-/

example : (policyOf ada).AllowsEntity (request "disable" "profile") ada.query
    (inShop sueProfile [("%admin_remains", true)]) := by decide
example : ¬ (policyOf sam).AllowsEntity (request "disable" "profile") sam.query
    (inShop adaProfile) := by decide
example : ¬ (policyOf sam).AllowsEntity (request "disable" "profile") sam.query
    (inShop sueProfile) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "erase" "profile") sue.query
    (inShop sueProfile) := by decide

/-! ### Rule 8: A visitor reads and changes the cart of their own browser session (Covered)

A record in a session cannot name a customer, so that no visitor puts a
record in a customer's reach.
-/

example : (policyOf visitor).AllowsOperation (request "update" "cart") visitor.query
    (.update (inShop sessionCart) (inShop sessionCart)) := by decide
example : ¬ (policyOf visitor).AllowsOperation (request "load" "cart") visitor.query
    (.load (inShop otherSessionCart)) := by decide
example : ¬ (policyOf visitor).AllowsOperation (request "create" "cart") visitor.query
    (.create (inShop sessionCartForBob)) := by decide

/-! ## The catalogue -/

/-! ### Rule 9: Anyone reads a published product or category, and an approved review (Covered) -/

example : (policyOf visitor).AllowsOperation (request "load" "category") visitor.query
    (.load (inShop shirts)) := by decide
example : ¬ (policyOf visitor).AllowsOperation (request "load" "category") visitor.query
    (.load (inShop newCategory)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "load" "product") alice.query
    (.load (inShop draftShirt)) := by decide
example : (policyOf visitor).AllowsOperation (request "load" "review") visitor.query
    (.load (inShop (review "r1" "bob" "p1" "approved"))) := by decide
example : ¬ (policyOf visitor).AllowsOperation (request "load" "review") visitor.query
    (.load (inShop (review "r3" "bob" "p1" "pending"))) := by decide

-- A list of products shows a visitor the published ones. Each product it returns is
-- checked with the message that loads one product, not the message that asked for the
-- list (`Policy.visible`).
example : ids ((policyOf visitor).visible (request "load" "product") visitor.query
    [inShop shirt, inShop draftShirt, inShop wine]) = ids [inShop shirt, inShop wine] := by
  decide

/-! ### Rule 10: Anyone reads a wishlist its owner has shared (Covered) -/

example : (policyOf visitor).AllowsOperation (request "load" "wishlist") visitor.query
    (.load (inShop bobShared)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "load" "wishlist") alice.query
    (.load (inShop bobPrivate)) := by decide

/-! ### Rule 11: Catalogue staff manage products, categories, prices and coupons (Covered) -/

example : (policyOf carl).AllowsOperation (request "update" "product") carl.query
    (.update (inShop draftShirt) (inShop shirt)) := by decide
example : (policyOf carl).AllowsOperation (request "create" "coupon") carl.query
    (.create (inShop publicCoupon)) := by decide
example : ¬ (policyOf sue).AllowsOperation (request "update" "product") sue.query
    (.update (inShop draftShirt) (inShop shirt)) := by decide

/-! ### Rule 12: Fulfilment staff change stock levels, and catalogue staff read them (Covered) -/

example : (policyOf fran).AllowsOperation (request "update" "stock") fran.query
    (.update (inShop shirtStock) (inShop shirtStock)) := by decide
example : (policyOf carl).AllowsOperation (request "load" "stock") carl.query
    (.load (inShop shirtStock)) := by decide
example : ¬ (policyOf carl).AllowsOperation (request "update" "stock") carl.query
    (.update (inShop shirtStock) (inShop shirtStock)) := by decide

/-! ### Rule 13: A product restricted by age is sold only to a customer of age (Derived value)

The derived value is `%of_age`: `true` when the customer's date of birth,
stored on their account, the day's date and the product's `@age_limit` put
the customer at or over the limit. The policy asks for `%of_age: true` on
a product whose `@age_limit` is `18`. A product with no limit stores
`@age_limit: 0`. Working the value out reads the clock and compares two
numbers, which no policy does (`Policy.no_policy_orders_two_keys`, applied
in `no_policy_checks_age`).
-/

example : (policyOf alice).AllowsEntity (request "add_to_cart" "product") alice.query
    (inShop wine [("%of_age", true)]) := by decide
example : ¬ (policyOf alice).AllowsEntity (request "add_to_cart" "product") alice.query
    (inShop wine [("%of_age", false)]) := by decide
-- With the derived value left out, the grant gives nothing.
example : ¬ (policyOf alice).AllowsEntity (request "add_to_cart" "product") alice.query
    (inShop wine) := by decide
-- Without a customer account there is no date of birth, and nothing restricted is sold.
example : ¬ (policyOf visitor).AllowsEntity (request "add_to_cart" "product") visitor.query
    (inShop wine [("%of_age", true)]) := by decide
example : (policyOf visitor).AllowsEntity (request "add_to_cart" "product") visitor.query
    (inShop shirt) := by decide

/-- **No policy checks an age.** No policy allows exactly the queries in which the
age limit of the product is below the customer's age, both as numbers, even were the
age stored on the actor's record. -/
theorem no_policy_checks_age (write : Nat → Value)
    (hwrite : ∀ low high, write low = write high → low = high) :
    ¬ ∃ policy : Policy, ∀ low high : Nat,
        policy.Allows (queryOf [("@age_limit", write low), ("@actor.age", write high)]) ↔
          low < high :=
  Policy.no_policy_orders_two_keys (by decide) write hwrite

/-! ## Coupons -/

/-- The derived values of a coupon that has uses left, overall and for this customer,
and is within its dates. -/
def redeemable : Facts :=
  [("%uses", "left"), ("%dates", "valid"), ("%customer_uses", "left")]

/-- The message that redeems a coupon. -/
def redeeming := request "redeem" "coupon"

/-! ### Rule 14: Any customer redeems a public coupon, only its customer a tied one (Covered) -/

example : (policyOf alice).AllowsEntity redeeming alice.query
    (inShop publicCoupon redeemable) := by decide
example : (policyOf alice).AllowsEntity redeeming alice.query
    (inShop aliceCoupon redeemable) := by decide
example : ¬ (policyOf alice).AllowsEntity redeeming alice.query
    (inShop bobCoupon redeemable) := by decide

/-! ### Rule 15: A guest redeems a public coupon at checkout (Covered) -/

example : (policyOf visitor).AllowsEntity redeeming visitor.query
    (inShop publicCoupon redeemable) := by decide
example : ¬ (policyOf visitor).AllowsEntity redeeming visitor.query
    (inShop aliceCoupon redeemable) := by decide

/-! ### Rule 16: A coupon is refused once its uses, by everyone, are used up (Derived value)

The derived value is `%uses`: `left` while the coupon has been used fewer
times than its limit, and `used_up` after. Working it out counts the orders
that used the coupon and compares the count with the limit
(`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf alice).AllowsEntity redeeming alice.query
    (inShop publicCoupon redeemable) := by decide
example : ¬ (policyOf alice).AllowsEntity redeeming alice.query
    (inShop publicCoupon
      [("%uses", "used_up"), ("%dates", "valid"), ("%customer_uses", "left")]) := by decide
-- With `%uses` left out, the grant gives nothing.
example : ¬ (policyOf alice).AllowsEntity redeeming alice.query
    (inShop publicCoupon [("%dates", "valid"), ("%customer_uses", "left")]) := by decide

/-! ### Rule 17: A customer is refused a coupon once they have used up their share (Derived value)

The derived value is `%customer_uses`: `left` while this customer, or for a
guest this checkout's email, has used the coupon fewer times than its
limit for one customer, and `used_up` after. Working it out counts and
compares (`Policy.no_policy_orders_two_keys`). Where the limit is one use
for each customer, the record of that use would give an exclusion, and no
count would be needed.
-/

example : (policyOf alice).AllowsEntity redeeming alice.query
    (inShop aliceCoupon redeemable) := by decide
example : ¬ (policyOf alice).AllowsEntity redeeming alice.query
    (inShop aliceCoupon
      [("%uses", "left"), ("%dates", "valid"), ("%customer_uses", "used_up")]) := by decide
example : ¬ (policyOf visitor).AllowsEntity redeeming visitor.query
    (inShop publicCoupon
      [("%uses", "left"), ("%dates", "valid"), ("%customer_uses", "used_up")]) := by decide
-- With `%customer_uses` left out, the grant gives nothing.
example : ¬ (policyOf visitor).AllowsEntity redeeming visitor.query
    (inShop publicCoupon [("%uses", "left"), ("%dates", "valid")]) := by decide

/-! ### Rule 18: A coupon is redeemed only between its start and end dates (Derived value)

The derived value is `%dates`: `valid` when the day's date is within the
coupon's dates, `expired` or `early` when it is not. Working it out reads
the clock and puts times in order (`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf alice).AllowsEntity redeeming alice.query
    (inShop aliceCoupon redeemable) := by decide
example : ¬ (policyOf alice).AllowsEntity redeeming alice.query
    (inShop aliceCoupon
      [("%uses", "left"), ("%dates", "expired"), ("%customer_uses", "left")]) := by decide
-- With `%dates` left out, the grant gives nothing.
example : ¬ (policyOf alice).AllowsEntity redeeming alice.query
    (inShop aliceCoupon [("%uses", "left"), ("%customer_uses", "left")]) := by decide

/-! ## Checkout and orders -/

/-! ### Rule 19: A visitor checks out as a guest, while guest checkout is on (Covered)

The setting is a field of the shop's record, `@shop.guest_checkout`. The
grant asks for `true`, so a record left out, or passed without the field,
refuses. A guest order names no customer: the session's grants exclude
any entity with a `@customer`.
-/

example : (policyOf visitor).AllowsOperation (request "create" "order") visitor.query
    (.create (inShop newGuestOrder)) := by decide
example : ¬ (policyOf visitor).AllowsOperation (request "create" "order") visitor.query
    (.create (passed (shop false false ++ orderPassed) newGuestOrder [])) := by decide
-- The shop's record passed with no fields has no `guest_checkout`, and the grant gives
-- nothing.
example : ¬ (policyOf visitor).AllowsOperation (request "create" "order") visitor.query
    (.create (passed (emptyShop ++ orderPassed) newGuestOrder [])) := by decide
example : ¬ (policyOf visitor).AllowsOperation (request "create" "order") visitor.query
    (.create (inShop guestOrderForBob)) := by decide

/-! ### Rule 20: A customer places an order for themselves, as pending (Covered) -/

example : (policyOf alice).AllowsOperation (request "create" "order") alice.query
    (.create (inShop alicePending)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "create" "order") alice.query
    (.create (inShop (order "o12" "bob" "pending" "bob@example.com"))) := by decide
-- An order is not placed as paid: payment moves it there.
example : ¬ (policyOf alice).AllowsOperation (request "create" "order") alice.query
    (.create (inShop alicePaid)) := by decide

/-! ### Rule 21: A customer reads their own orders, and a list shows them no other (Covered)

A list checks each order it returns with the message that loads one order,
`request "load" "order"`, and not the message that asked for the list.
-/

example : (policyOf alice).AllowsOperation (request "load" "order") alice.query
    (.load (inShop aliceShipped)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "load" "order") alice.query
    (.load (inShop bobPaid)) := by decide
example : ids ((policyOf alice).visible (request "load" "order") alice.query
    [inShop alicePending, inShop bobPaid, inShop aliceDelivered, inShop otherGuestOrder]) =
    ids [inShop alicePending, inShop aliceDelivered] := by decide

/-! ### Rule 22: A customer reads their own payments (Covered) -/

example : (policyOf alice).AllowsOperation (request "load" "payment") alice.query
    (.load (inShop alicePayment)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "load" "payment") alice.query
    (.load (inShop bobPayment)) := by decide

/-! ### Rule 23: A guest reaches the one order whose token they hold (Covered)

The token the guest presents is checked by the application, which gives
the guest the token's record. The record names its order, and the grant
asks for that order's `@id`. The derived value of rule 24 is passed.
-/

/-- The derived value of a token that is still within its period. -/
def tokenValid : Facts := [("%token_valid", true)]

example : (policyOf guest).AllowsOperation (request "load" "order") guest.query
    (.load (inShop guestOrder tokenValid)) := by decide
example : ¬ (policyOf guest).AllowsOperation (request "load" "order") guest.query
    (.load (inShop otherGuestOrder tokenValid)) := by decide

/-! ### Rule 24: A guest's order token stops working after a period (Derived value)

The derived value is `%token_valid`: `true` while the day's date is within
the period from when the token was issued, `false` after. Working it out
reads the clock and puts times in order (`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf guest).AllowsOperation (request "load" "order") guest.query
    (.load (inShop guestOrder tokenValid)) := by decide
example : ¬ (policyOf guest).AllowsOperation (request "load" "order") guest.query
    (.load (inShop guestOrder [("%token_valid", false)])) := by decide
-- With `%token_valid` left out, the grant gives nothing.
example : ¬ (policyOf guest).AllowsOperation (request "load" "order") guest.query
    (.load (inShop guestOrder)) := by decide

/-! ### Rule 25: A guest finds their order by its number and email, to read it (Derived value)

The guest holds no record: they name the order and type an email address,
which the message carries as `email`. The derived value is
`%email_matches`: `true` when the typed email is the `@email` of the order
named. No policy relates the two values (`Policy.no_policy_relates_two_keys`,
applied in `no_policy_finds_order_by_email`). With the value given, the
policy decides the rest: the lookup only reads, reaches only guest orders,
and is refused in maintenance and to a disabled account.
-/

/-- **No policy matches a typed email with the order's.** -/
theorem no_policy_finds_order_by_email :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query "email" = some value ∧ query "@email" = some value :=
  Policy.no_policy_relates_two_keys (by decide)

/-- The message of a guest's lookup, with the email they typed. -/
def lookup (cmd email : Value) : Query :=
  request cmd "order" [("email", email)]

example : (policyOf visitor).AllowsEntity (lookup "load" "other@example.com") visitor.query
    (inShop otherGuestOrder [("%email_matches", true)]) := by decide
example : ¬ (policyOf visitor).AllowsEntity (lookup "load" "guest@example.com") visitor.query
    (inShop otherGuestOrder [("%email_matches", false)]) := by decide
-- With `%email_matches` left out, the grant gives nothing.
example : ¬ (policyOf visitor).AllowsEntity (lookup "load" "other@example.com") visitor.query
    (inShop otherGuestOrder) := by decide
example : ¬ (policyOf visitor).AllowsEntity (lookup "cancel" "other@example.com")
    visitor.query (inShop otherGuestOrder [("%email_matches", true)]) := by decide
example : ¬ (policyOf visitor).AllowsEntity (lookup "load" "bob@example.com") visitor.query
    (inShop bobPaid [("%email_matches", true)]) := by decide
example : ¬ (policyOf visitor).AllowsEntity (lookup "load" "other@example.com") visitor.query
    (inClosedShop otherGuestOrder [("%email_matches", true)]) := by decide

/-! ### Rule 26: A customer reads the guest orders placed with their verified email (Covered)

The grant on `@email` excludes any order with a `@customer`, so it reaches
guest orders only.
-/

example : (policyOf alice).AllowsOperation (request "load" "order") alice.query
    (.load (inShop aliceGuestOrder)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "load" "order") alice.query
    (.load (inShop otherGuestOrder)) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "load" "order") alice.query
    (.load (inShop bobOrderAliceEmail)) := by decide

/-! ### Rule 27: A customer, or a guest by token, cancels an order before it ships (Covered) -/

example : (policyOf alice).AllowsEntity (request "cancel" "order") alice.query
    (inShop alicePaid) := by decide
example : ¬ (policyOf alice).AllowsEntity (request "cancel" "order") alice.query
    (inShop aliceShipped) := by decide
example : ¬ (policyOf alice).AllowsEntity (request "cancel" "order") alice.query
    (inShop bobPaid) := by decide
example : (policyOf guest).AllowsEntity (request "cancel" "order") guest.query
    (inShop guestOrder tokenValid) := by decide
example : ¬ (policyOf guest).AllowsEntity (request "cancel" "order") guest.query
    (inShop otherGuestOrder tokenValid) := by decide

/-! ### Rule 28: Support staff cancel a customer's order before it ships (Covered) -/

example : (policyOf sue).AllowsEntity (request "cancel" "order") sue.query
    (inShop bobPaid) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "cancel" "order") sue.query
    (inShop aliceShipped) := by decide
example : ¬ (policyOf fran).AllowsEntity (request "cancel" "order") fran.query
    (inShop bobPaid) := by decide

/-! ### Rule 29: A customer changes the delivery of their own order before it ships (Covered)

The update carries the derived value of rule 30, `%changes: delivery`, on
both sides. What this rule adds is the state: the stored order and the
written order must both be pending or paid.
-/

/-- The derived value of an update that changes only delivery details. -/
def deliveryOnly : Facts := [("%changes", "delivery")]

/-- Alice's pending order with a new delivery note. -/
def alicePendingNoted : Facts :=
  [("@id", "o1"), ("@customer", "alice"), ("@status", "pending"),
    ("@email", "alice@example.com"), ("@total", 50), ("@note", "leave at door")]

/-- Alice's shipped order with a new delivery note. -/
def aliceShippedNoted : Facts :=
  [("@id", "o3"), ("@customer", "alice"), ("@status", "shipped"),
    ("@email", "alice@example.com"), ("@total", 50), ("@note", "leave at door")]

example : (policyOf alice).AllowsOperation (request "update" "order") alice.query
    (.update (inShop alicePending deliveryOnly) (inShop alicePendingNoted deliveryOnly)) := by
  decide
example : ¬ (policyOf alice).AllowsOperation (request "update" "order") alice.query
    (.update (inShop aliceShipped deliveryOnly) (inShop aliceShippedNoted deliveryOnly)) := by
  decide

/-! ### Rule 30: A customer's update of an order changes no total, price or state (Derived value)

The derived value is `%changes`: `delivery` when the written order differs
from the stored one only in its delivery details, and another value, such
as `total`, when it does not. It is worked out from the stored order and
the written one, and passed with each. The rule checks the stored and the
written order each on its own, so it cannot hold a field to its value
(`Policy.AllowsOperation.update_mix`, applied in `update_cannot_hold_total`).
The first case below shows the policy cannot see the total: given the
value, a change of total passes, so the working out is all in the value.
-/

/-- Alice's pending order with its total changed. -/
def alicePendingCheap : Facts :=
  [("@id", "o1"), ("@customer", "alice"), ("@status", "pending"),
    ("@email", "alice@example.com"), ("@total", 1)]

/-- Alice's pending order, written as paid. -/
def alicePendingMarkedPaid : Facts :=
  [("@id", "o1"), ("@customer", "alice"), ("@status", "paid"),
    ("@email", "alice@example.com"), ("@total", 50)]

example : (policyOf alice).AllowsOperation (request "update" "order") alice.query
    (.update (inShop alicePending deliveryOnly) (inShop alicePendingCheap deliveryOnly)) := by
  decide
example : ¬ (policyOf alice).AllowsOperation (request "update" "order") alice.query
    (.update (inShop alicePending [("%changes", "total")])
      (inShop alicePendingCheap [("%changes", "total")])) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "update" "order") alice.query
    (.update (inShop alicePending [("%changes", "status")])
      (inShop alicePendingMarkedPaid [("%changes", "status")])) := by decide
-- With `%changes` left out, the grant gives nothing.
example : ¬ (policyOf alice).AllowsOperation (request "update" "order") alice.query
    (.update (inShop alicePending) (inShop alicePendingNoted)) := by decide

/--
**An update cannot hold the total.** Whatever policy lets Alice note her
pending order, and lets her write her noted order with a total of 1, lets
her write the pending order over with that total, for the same message and
the same derived values.
-/
theorem update_cannot_hold_total {policy : Policy} {message : Query} {derived : Facts}
    (hnote : policy.AllowsOperation message alice.query
      (.update (inShop alicePending derived) (inShop alicePendingNoted derived)))
    (hcheap : policy.AllowsOperation message alice.query
      (.update (inShop alicePendingNoted derived) (inShop alicePendingCheap derived))) :
    policy.AllowsOperation message alice.query
      (.update (inShop alicePending derived) (inShop alicePendingCheap derived)) :=
  hnote.update_mix hcheap

/-! ### Rule 31: Fulfilment staff read orders to ship, with their delivery address (Covered)

The delivery address is the order's own part, named in the message as
`part: delivery_address`, a copy made when the order is placed. Fulfilment
reads no address book.
-/

example : (policyOf fran).AllowsOperation (request "load" "order") fran.query
    (.load (inShop alicePaid)) := by decide
example : (policyOf fran).AllowsOperation
    (request "load" "order" [("part", "delivery_address")]) fran.query
    (.load (inShop aliceShipped)) := by decide
example : ¬ (policyOf fran).AllowsOperation
    (request "load" "order" [("part", "delivery_address")]) fran.query
    (.load (inShop alicePending)) := by decide
example : ¬ (policyOf fran).AllowsOperation (request "load" "address") fran.query
    (.load (inShop bobAddress)) := by decide

/-! ### Rule 32: Fulfilment staff ship a paid order, and mark a shipped order delivered (Covered) -/

example : (policyOf fran).AllowsEntity (request "ship" "order") fran.query
    (inShop alicePaid) := by decide
example : ¬ (policyOf fran).AllowsEntity (request "ship" "order") fran.query
    (inShop alicePending) := by decide
example : (policyOf fran).AllowsEntity (request "deliver" "order") fran.query
    (inShop aliceShipped) := by decide
example : ¬ (policyOf fran).AllowsEntity (request "deliver" "order") fran.query
    (inShop aliceCancelled) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "ship" "order") sue.query
    (inShop alicePaid) := by decide

/-! ### Rule 33: Support staff read any customer's records, orders and payments (Covered) -/

example : (policyOf sue).AllowsOperation (request "load" "payment") sue.query
    (.load (inShop alicePayment)) := by decide
example : (policyOf sue).AllowsOperation (request "load" "profile") sue.query
    (.load (inShop bobProfile)) := by decide
example : ¬ (policyOf fran).AllowsOperation (request "load" "payment") fran.query
    (.load (inShop alicePayment)) := by decide

/-! ### Rule 34: Staff read the staff part of an order, and no customer or guest does (Covered)

The staff part, named in the message as `part: internal`, holds notes and
the fraud check. The shopper part excludes it, so no record a customer or
a guest holds, and no consent, reaches it. A read that names no part is
served without the staff part.
-/

/-- The message of reading the staff part of an order. -/
def internalPart : Query := request "load" "order" [("part", "internal")]

example : (policyOf sue).AllowsOperation internalPart sue.query
    (.load (inShop alicePaid)) := by decide
example : ¬ (policyOf alice).AllowsOperation internalPart alice.query
    (.load (inShop alicePaid)) := by decide
example : ¬ (policyOf guest).AllowsOperation internalPart guest.query
    (.load (inShop guestOrder tokenValid)) := by decide
example : (policyOf guest).AllowsOperation (request "load" "order") guest.query
    (.load (inShop guestOrder tokenValid)) := by decide

/-! ### Rule 35: No staff role, the admin's included, gives a customer's card details (Covered)

Card details are a part, named in the message as `part: card`, and served
only to a message that names it. The exclusion is around the staff part,
so it holds whatever roles are held (`staffPolicy_refuses_card`). A member
of staff who shops reads the card details of their own payment method as
any customer does, through their account record, and nobody else's.
-/

/-- A message that asks for the card details of an entity of one kind. -/
def cardOf (name : Value) : Query := request "load" name [("part", "card")]

example : ¬ (policyOf sue).AllowsOperation (cardOf "payment") sue.query
    (.load (inShop alicePayment)) := by decide
example : (policyOf alice).AllowsOperation (cardOf "payment_method") alice.query
    (.load (inShop aliceCard)) := by decide
example : (policyOf sue).AllowsOperation (cardOf "payment_method") sue.query
    (.load (inShop [("@id", "m7"), ("@customer", "sue")])) := by decide
example : ¬ (policyOf ada).AllowsOperation (cardOf "payment_method") ada.query
    (.load (inShop aliceCard)) := by decide
example : (policyOf ada).AllowsOperation (request "load" "payment_method") ada.query
    (.load (inShop aliceCard)) := by decide

/-- A pattern of the part, written in a query, matches it. -/
theorem matches_card {query : Query} (hcard : query "part" = some "card") :
    Matches [("part", "card")] query :=
  (matches_single_iff (by decide)).mpr hcard

/-- **No staff role reads card details**, whatever roles are held, for every
message that names that part, and whatever facts are passed. -/
theorem staffPolicy_refuses_card (records : List Record) {message facts entity : Query}
    (hcard : message "part" = some "card") :
    ¬ (staffPolicy records).AllowsEntity message facts entity := fun h =>
  Policy.not_allows_excluding_of_permits
    ⟨_, List.mem_cons_self,
      matches_card (by rw [gather_of_message (key := "part") (by decide), hcard])⟩ h.allows

/-! ### Rule 36: Support staff refund an order that is paid or delivered (Covered) -/

/-- The derived value of a refund at or below the limit for support. -/
def smallRefund : Facts := [("%refund_size", "small")]

/-- The message that refunds an order. -/
def refunding := request "refund" "order"

example : (policyOf sue).AllowsEntity refunding sue.query
    (inShop aliceDelivered smallRefund) := by decide
example : ¬ (policyOf sue).AllowsEntity refunding sue.query
    (inShop aliceCancelled smallRefund) := by decide
example : ¬ (policyOf sue).AllowsEntity refunding sue.query
    (inShop alicePending smallRefund) := by decide
example : ¬ (policyOf fran).AllowsEntity refunding fran.query
    (inShop aliceDelivered smallRefund) := by decide

/-! ### Rule 37: A refund above the limit for support needs an admin (Derived value)

The derived value is `%refund_size`: `small` when the amount of the refund
is at or below the shop's limit for support, `large` above it. Working it
out puts two amounts in order (`Policy.no_policy_orders_two_keys`). The
support grant asks for `small`, so a missing value refuses. The admin
grant does not ask.
-/

/-- The derived value of a refund above the limit for support. -/
def largeRefund : Facts := [("%refund_size", "large")]

example : (policyOf ada).AllowsEntity refunding ada.query
    (inShop aliceDelivered largeRefund) := by decide
example : ¬ (policyOf sue).AllowsEntity refunding sue.query
    (inShop aliceDelivered largeRefund) := by decide
-- With `%refund_size` left out, support's grant gives nothing.
example : ¬ (policyOf sue).AllowsEntity refunding sue.query
    (inShop aliceDelivered) := by decide

/-! ## Returns -/

/-- The message that opens a return. -/
def openingReturn := request "create" "return"

/-- The derived value of a return opened within the period. -/
def windowOpen : Facts := [("%return_window", "open")]

/-- The derived values of a return opened within the period, by a valid token. -/
def windowOpenByToken : Facts := [("%return_window", "open"), ("%token_valid", true)]

/-! ### Rule 38: A customer opens a return, as requested, for their own delivered order (Covered)

The customer, the email and the state of the order are stored on the order
the return points to, which is passed as the record named `order`:
`@order.customer`, `@order.email` and `@order.status`. The grant asks for
the customer and the state, so the `@customer` the return names, which the
customer writes, decides nothing alone. A return is opened as `requested`.
The facts carry the derived value of rule 41.
-/

example : (policyOf alice).AllowsOperation openingReturn alice.query
    (.create (inShop aliceReturn windowOpen)) := by decide
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create (inShop aliceEarlyReturn windowOpen)) := by decide
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create (inShop aliceReturnOnBobs windowOpen)) := by decide
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create (inShop aliceReturnApproved windowOpen)) := by decide
example : ¬ (policyOf bob).AllowsOperation openingReturn bob.query
    (.create (inShop aliceReturn windowOpen)) := by decide

/-! ### Rule 39: A guest opens a return of their delivered order by its token (Covered) -/

example : (policyOf guest).AllowsOperation openingReturn guest.query
    (.create (inShop guestReturn windowOpenByToken)) := by decide
example : ¬ (policyOf guest).AllowsOperation openingReturn guest.query
    (.create (inShop guestEarlyReturn windowOpenByToken)) := by decide
example : ¬ (policyOf guest).AllowsOperation openingReturn guest.query
    (.create (inShop otherGuestReturn windowOpenByToken)) := by decide

/-! ### Rule 40: An order has one open return at a time (Covered)

An open return is a record the actor holds, and it takes away: it gives an
exclusion of opening a return of the same order. A customer holds the
record by their account. A guest holds it by the token of the order: the
application follows the stored link from the token to its order. A limit
of one is not a count.
-/

example : (policyOf alice).AllowsOperation openingReturn alice.query
    (.create (inShop aliceReturn windowOpen)) := by decide
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create (inShop aliceSecondReturn windowOpen)) := by decide
example : (policyOf guest).AllowsOperation openingReturn guest.query
    (.create (inShop guestReturn windowOpenByToken)) := by decide
example : ¬ (policyOf guestWithOpenReturn).AllowsOperation openingReturn
    guestWithOpenReturn.query (.create (inShop guestSecondReturn windowOpenByToken)) := by
  decide

/-! ### Rule 41: A return is opened only within 30 days of delivery (Derived value)

The derived value is `%return_window`: `open` when the day's date is within
30 days of the order's delivery, `closed` after. Working it out reads the
clock and puts times in order (`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf alice).AllowsOperation openingReturn alice.query
    (.create (inShop aliceReturn windowOpen)) := by decide
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create (inShop aliceReturn [("%return_window", "closed")])) := by decide
example : ¬ (policyOf guest).AllowsOperation openingReturn guest.query
    (.create (inShop guestReturn [("%return_window", "closed"), ("%token_valid", true)])) := by
  decide
-- With `%return_window` left out, the grant gives nothing.
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create (inShop aliceReturn)) := by decide

/-! ### Rule 42: Support staff approve or reject a return that is requested (Covered)

The grant asks for the record of the order as well, by its `@order.email`
with the star, for rule 52.
-/

example : (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (inShop aliceReturn) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "reject" "return") sue.query
    (inShop approvedReturn) := by decide
example : ¬ (policyOf fran).AllowsEntity (request "approve" "return") fran.query
    (inShop aliceReturn) := by decide
-- A return whose order's record is passed with no fields is refused, whoever asks: the
-- grant asks for the order's email.
example : ¬ (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (inShop aliceReturnFields) := by decide

/-! ## Reviews -/

/-- The message that writes a review. -/
def writingReview := request "create" "review"

/-! ### Rule 43: A customer writes a review only of a product they have received (Covered)

A purchase record is kept for each product of a delivered order. It is a
record the customer holds, and names the product.
-/

example : (policyOf alice).AllowsOperation writingReview alice.query
    (.create (inShop (review "r2" "alice" "p1" "pending"))) := by decide
example : ¬ (policyOf alice).AllowsOperation writingReview alice.query
    (.create (inShop (review "r4" "alice" "p3" "pending"))) := by decide
example : ¬ (policyOf bob).AllowsOperation writingReview bob.query
    (.create (inShop (review "r5" "bob" "p1" "pending"))) := by decide

/-! ### Rule 44: A customer writes one review of a product, and no more (Covered)

A review the customer has written is a record they hold, and it takes
away: it gives an exclusion of writing a review of the same product. A
limit of one is not a count. Alice has received `p1` and `p4`, and has
reviewed `p4`.
-/

example : (policyOf alice).AllowsOperation writingReview alice.query
    (.create (inShop (review "r2" "alice" "p1" "pending"))) := by decide
example : ¬ (policyOf alice).AllowsOperation writingReview alice.query
    (.create (inShop (review "r7" "alice" "p4" "pending"))) := by decide

/-! ### Rule 45: A customer edits their own waiting review, not its state or product (Covered)

The review record gives the editing of that one review, with its id and
its product written in, on both sides. So an edit cannot approve the
review, nor make it a review of another product, even one the customer has
received. The purchase record gives the writing only. Alice's review of
`p4` is `r8`.
-/

/-- The message that edits a review. -/
def editingReview := request "update" "review"

example : (policyOf alice).AllowsOperation editingReview alice.query
    (.update (inShop (review "r8" "alice" "p4" "pending"))
      (inShop (review "r8" "alice" "p4" "pending"))) := by decide
example : ¬ (policyOf alice).AllowsOperation editingReview alice.query
    (.update (inShop (review "r8" "alice" "p4" "pending"))
      (inShop (review "r8" "alice" "p4" "approved"))) := by decide
example : ¬ (policyOf alice).AllowsOperation editingReview alice.query
    (.update (inShop (review "r8" "alice" "p4" "approved"))
      (inShop (review "r8" "alice" "p4" "pending"))) := by decide
example : ¬ (policyOf alice).AllowsOperation editingReview alice.query
    (.update (inShop (review "r8" "alice" "p4" "pending"))
      (inShop (review "r8" "alice" "p1" "pending"))) := by decide
example : ¬ (policyOf alice).AllowsOperation editingReview alice.query
    (.update (inShop (review "r2" "alice" "p1" "pending"))
      (inShop (review "r2" "alice" "p4" "pending"))) := by decide

/-! ### Rule 46: A customer removes their own review (Covered) -/

example : (policyOf alice).AllowsOperation (request "remove" "review") alice.query
    (.remove (inShop (review "r6" "alice" "p1" "approved"))) := by decide
example : ¬ (policyOf alice).AllowsOperation (request "remove" "review") alice.query
    (.remove (inShop (review "r1" "bob" "p1" "approved"))) := by decide

/-! ### Rule 47: Catalogue staff approve or reject a review that waits (Covered) -/

example : (policyOf carl).AllowsEntity (request "approve" "review") carl.query
    (inShop (review "r2" "alice" "p1" "pending")) := by decide
example : ¬ (policyOf carl).AllowsEntity (request "approve" "review") carl.query
    (inShop (review "r1" "bob" "p1" "approved")) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "approve" "review") sue.query
    (inShop (review "r2" "alice" "p1" "pending")) := by decide

/-! ## Staff and the running of the shop -/

/-! ### Rule 48: An admin may do whatever any staff role may (Covered) -/

example : (policyOf ada).AllowsEntity (request "ship" "order") ada.query
    (inShop alicePaid) := by decide
example : (policyOf ada).AllowsEntity (request "approve" "review") ada.query
    (inShop (review "r2" "alice" "p1" "pending")) := by decide
example : ¬ (policyOf carl).AllowsEntity (request "ship" "order") carl.query
    (inShop alicePaid) := by decide

/-! ### Rule 49: Only an admin manages staff accounts, role grants and settings (Covered) -/

/-- The derived value of a change to staff after which an admin remains. -/
def adminRemains : Facts := [("%admin_remains", true)]

example : (policyOf ada).AllowsOperation (request "create" "role_grant") ada.query
    (.create (inShop (roleGrant "g1" "sam" "support"))) := by decide
example : (policyOf ada).AllowsOperation (request "update" "staff") ada.query
    (.update (inShop samAccount adminRemains) (inShop samAccount adminRemains)) := by decide
example : (policyOf ada).AllowsOperation (request "update" "settings") ada.query
    (.update (inShop settings) (inShop settings)) := by decide
example : ¬ (policyOf sue).AllowsOperation (request "create" "role_grant") sue.query
    (.create (inShop (roleGrant "g1" "sam" "support"))) := by decide
example : ¬ (policyOf carl).AllowsOperation (request "update" "settings") carl.query
    (.update (inShop settings) (inShop settings)) := by decide

/-! ### Rule 50: No member of staff changes a role grant of their own (Covered)

The exclusion names the actor's id under `@staff`, the field of the role
grant that names its member of staff.
-/

example : (policyOf ada).AllowsOperation (request "remove" "role_grant") ada.query
    (.remove (inShop (roleGrant "g2" "ana" "admin") adminRemains)) := by decide
example : ¬ (policyOf ada).AllowsOperation (request "remove" "role_grant") ada.query
    (.remove (inShop (roleGrant "g3" "ada" "admin") adminRemains)) := by decide
example : ¬ (policyOf ada).AllowsOperation (request "create" "role_grant") ada.query
    (.create (inShop (roleGrant "g4" "ada" "support"))) := by decide

/-- The exclusion of an actor's own role grants, in a query that names them, matches it. -/
theorem matches_own_role {id : Value} {query : Query}
    (hname : query "name" = some "role_grant") (hstaff : query "@staff" = some id) :
    Matches [("name", "role_grant"), ("@staff", id)] query := by
  intro pair hpair
  rcases List.mem_cons.mp hpair with rfl | hpair
  · exact ⟨_, hname, .inr rfl⟩
  · rcases List.mem_singleton.mp hpair with rfl
    exact ⟨_, hstaff, .inr rfl⟩

/-- **No actor changes a role grant of their own**, whatever records they hold: not
when the role grant's `@staff` is the actor's id, and the actor's facts do not give
`@staff` a value of their own. -/
theorem policyOf_refuses_own_role (actor : Actor) {message facts entity : Query}
    (hname : message "name" = some "role_grant") (hfacts : facts "@staff" = none)
    (hstaff : entity "@staff" = some actor.id) :
    ¬ (policyOf actor).AllowsEntity message facts entity := fun h =>
  Policy.not_allows_excluding_of_permits
    ⟨[("name", "role_grant"), ("@staff", actor.id)], by simp [everywhere],
      matches_own_role (by rw [gather_of_message (key := "name") (by decide), hname])
        (by rw [gather_of_stored (key := "@staff") (by decide), hfacts, hstaff]; rfl)⟩
    h.allows

/-! ### Rule 51: An admin is taken away only while another admin remains (Derived value)

The derived value is `%admin_remains`: `true` when, after the change, at
least one account that is active and holds the admin role remains, and
`false` when none would. It is worked out from the role grants and the
staff accounts. Working it out counts the admins, and a policy tests one
stored value at a time. The admin's grants to remove a role grant, to
change or remove a staff account, and to disable or enable the account of
a member of staff, ask for `%admin_remains: true`.

Only an admin acts on a staff account or a role grant (rules 7 and 49),
and none on a role grant of their own (rule 50). So when an admin acts on
another person, the acting admin remains, and the value is always `true`.
The count matters only when an admin changes, disables or removes their
own staff account. A shop that forbids acting on one's own staff account
needs no count: an exclusion naming the actor says it.
-/

example : (policyOf ada).AllowsOperation (request "remove" "role_grant") ada.query
    (.remove (inShop (roleGrant "g2" "ana" "admin") adminRemains)) := by decide
-- Ada removing her own staff account turns on the count.
example : (policyOf ada).AllowsOperation (request "remove" "staff") ada.query
    (.remove (inShop [("@id", "ada")] adminRemains)) := by decide
example : ¬ (policyOf ada).AllowsOperation (request "remove" "staff") ada.query
    (.remove (inShop [("@id", "ada")] [("%admin_remains", false)])) := by decide
-- With `%admin_remains` left out, the grant gives nothing.
example : ¬ (policyOf ada).AllowsOperation (request "remove" "staff") ada.query
    (.remove (inShop [("@id", "ada")])) := by decide

/-! ### Rule 52: No member of staff decides their own case as a customer (Covered)

For each customer account the actor holds, the staff part excludes: a
refund of its orders, by `@customer` or by the `@email` of a guest order;
a decision on its returns, the same, by `@order.customer` or
`@order.email` of the order's record; a decision on its reviews; and
making or changing a coupon tied to it. The account is a record of the
actor's own, so the exclusion names it.

The exclusions on a return test the record named `order`, so every check
passes it. When it is not passed, its fields count as left out, the pairs
that test them count as met, and the exclusions apply to every decision on
a return: Sue decides none, her own or another's. When it is passed with
no fields, or without a field tested, the field is absent and the pair is
not met. So the grant of a decision on a return asks for `@order.email`
with the star, and a return whose order is passed without its email is
refused. The grant cannot ask for the order's `customer`, as a guest
order rightly has none, and a return of it is caught by the email. So the
application passes the order's `customer` whenever the order has one. An
order placed from an account with another email, passed without its
`customer`, escapes the exclusions.
-/

example : (policyOf sue).AllowsEntity refunding sue.query
    (inShop aliceDelivered smallRefund) := by decide
example : ¬ (policyOf sue).AllowsEntity refunding sue.query
    (inShop sueDelivered smallRefund) := by decide
example : ¬ (policyOf sue).AllowsEntity refunding sue.query
    (inShop sueGuestOrder smallRefund) := by decide
example : (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (inShop aliceReturn) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (inShop sueReturn) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "reject" "return") sue.query
    (inShop sueGuestReturn) := by decide
-- With the record of the order not passed, `@order.customer` and `@order.email` are left
-- out. The exclusions count as met, and refuse Sue her own return and Alice's alike.
example : leftOut (gather (request "approve" "return") sue.query
    (passed (shop false true) sueReturnFields [])) "@order.customer" = true := by decide
example : ¬ (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (passed (shop false true) sueReturnFields []) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (passed (shop false true) aliceReturnFields []) := by decide
-- With the record passed with no fields, or with its state alone, the fields tested are
-- absent and no exclusion is met. The grant asks for the order's email, so Sue's own
-- return is refused all the same.
example : leftOut (gather (request "approve" "return") sue.query (inShop sueReturnFields))
    "@order.customer" = false := by decide
example : ¬ (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (inShop sueReturnFields) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (inShop sueReturnWithStateAlone) := by decide
-- A field missing from a record that was passed is absent. Sue's order placed with
-- another email, passed without its `customer`, meets no exclusion, and she approves
-- her own return. Passed with its `customer`, it is refused.
example : (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (inShop sueReturnOtherEmail) := by decide
example : ¬ (policyOf sue).AllowsEntity (request "approve" "return") sue.query
    (inShop sueReturnOtherEmailWhole) := by decide
example : ¬ (policyOf carl).AllowsEntity (request "approve" "review") carl.query
    (inShop (review "r9" "carl" "p1" "pending")) := by decide
example : ¬ (policyOf carl).AllowsOperation (request "create" "coupon") carl.query
    (.create (inShop [("@id", "q9"), ("@customer", "carl")])) := by decide
example : (policyOf carl).AllowsOperation (request "create" "coupon") carl.query
    (.create (inShop aliceCoupon)) := by decide

/-! ### Rule 53: An admin views every report, and catalogue staff the product report (Covered)

A report is a message of its own, which names the report in `report`. No
entity is stored for it, so the facts are the shop's record alone.
-/

/-- The message that asks for a report. -/
def report (name : Value) : Query :=
  queryOf [("sys", "report"), ("cmd", "view"), ("report", name)]

example : (policyOf ada).AllowsEntity (report "sales") ada.query (inShop []) := by decide
example : (policyOf carl).AllowsEntity (report "products") carl.query (inShop []) := by
  decide
example : ¬ (policyOf carl).AllowsEntity (report "sales") carl.query (inShop []) := by decide
example : ¬ (policyOf sue).AllowsEntity (report "products") sue.query (inShop []) := by
  decide

/-! ### Rule 54: An admin reads the audit log, and no one changes it (Covered) -/

example : (policyOf ada).AllowsOperation (request "load" "audit") ada.query
    (.load (inShop auditEntry)) := by decide
example : ¬ (policyOf ada).AllowsOperation (request "remove" "audit") ada.query
    (.remove (inShop auditEntry)) := by decide
example : ¬ (policyOf carl).AllowsOperation (request "load" "audit") carl.query
    (.load (inShop auditEntry)) := by decide

/-- The exclusion of a write to the audit log, in a query of that write, matches it. -/
theorem matches_audit {cmd : Value} {query : Query}
    (hsys : query "sys" = some "entity") (hcmd : query "cmd" = some cmd)
    (hname : query "name" = some "audit") :
    Matches (onEntity cmd "audit" []) query := by
  intro pair hpair
  simp only [onEntity, List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl
  · exact ⟨_, hsys, .inr rfl⟩
  · exact ⟨_, hcmd, .inr rfl⟩
  · exact ⟨_, hname, .inr rfl⟩

/-- **No actor writes to the audit log**: not to create, change or remove an entry,
whatever facts are passed. -/
theorem policyOf_refuses_audit_write (actor : Actor) {cmd : Value}
    {message facts entity : Query}
    (hcmd : cmd = "create" ∨ cmd = "update" ∨ cmd = "remove")
    (hsys : message "sys" = some "entity") (hcmdMessage : message "cmd" = some cmd)
    (hname : message "name" = some "audit") :
    ¬ (policyOf actor).AllowsEntity message facts entity := by
  intro h
  refine Policy.not_allows_excluding_of_permits
    ⟨onEntity cmd "audit" [], ?_, matches_audit ?_ ?_ ?_⟩ h.allows
  · rcases hcmd with rfl | rfl | rfl <;> simp [everywhere]
  · rw [gather_of_message (key := "sys") (by decide), hsys]
  · rw [gather_of_message (key := "cmd") (by decide), hcmdMessage]
  · rw [gather_of_message (key := "name") (by decide), hname]

/-! ### Rule 55: Support acts for a customer who allowed it, within both reaches (Covered)

Each entity of the customer that support acts on carries the state of the
customer's account, from the record of that customer, passed under the
name `customer`, for rule 56.
-/

example : (policyOf sam).AllowsOperation (request "create" "order") sam.query
    (.create (inShop (assisted "o1" "alice" "active"))) := by decide
example : (policyOf sam).AllowsOperation (request "create" "cart") sam.query
    (.create (inShop (assistedCart "k9" "alice" "active"))) := by decide
example : ¬ (policyOf sam).AllowsOperation (request "create" "cart") sam.query
    (.create (inShop (assistedCart "k10" "bob" "active"))) := by decide
-- The customer may erase her account, but assisting does not reach it.
example : ¬ (policyOf sam).AllowsEntity (request "erase" "profile") sam.query
    (inShop aliceProfile) := by decide
-- Assisting reaches orders, but only the customer's own.
example : ¬ (policyOf sam).AllowsOperation (request "create" "order") sam.query
    (.create (inShop (assisted "o12" "bob" "active"))) := by decide
-- Without the customer's consent, support places no order for her.
example : ¬ (policyOf sue).AllowsOperation (request "create" "order") sue.query
    (.create (inShop (assisted "o1" "alice" "active"))) := by decide

/-! ### Rule 56: Assisting a customer stops while that customer's account is disabled (Covered)

The assist table asks for `@customer.status: active`, a field of the
record of the customer the entity points to. A grant asks for the safe
value, so a record left out refuses.
-/

example : (policyOf sam).AllowsOperation (request "create" "order") sam.query
    (.create (inShop (assisted "o1" "alice" "active"))) := by decide
example : ¬ (policyOf sam).AllowsOperation (request "create" "order") sam.query
    (.create (inShop (assisted "o1" "alice" "disabled"))) := by decide
example : ¬ (policyOf sam).AllowsOperation (request "create" "order") sam.query
    (.create (inShop alicePending)) := by decide

/-! ## The names a check is passed

The application passes the fields of the actor's record, the fields of the
entity under their own names, three records with their fields (`shop` and
`order` at every check, and `customer` while a member of support acts for a
customer), and the derived values. The check tests every one of those
names, on seven conditions (`WellNamed`): each field of the actor's record,
of an entity and of each record has a field name, each record is passed
under a field name, no two records are passed under one name, none is named
`actor`, and each derived value's name is a name. The names the analysis
passes meet them, taken together, so the check answers (`Policy.check`).
Were a record passed under the name `actor`, it would give no answer, and
an error that names it. The check does not test the names of the system
values, which the core fills. The analysis takes the core to fill none.
-/

/-- Names, each with a value, for a check of the names alone: the values are not
read. -/
def named (names : List String) : List (String × Value) :=
  names.map fun name => (name, .boolean true)

/-- The facts about Sue on a request: the fields of her record, and no system value. -/
def sueFields : List (String × Value) := [("id", "sue"), ("status", "active")]

/-- The shop's record as the application passes it, open and with guest checkout on. -/
def shopRecord : String × List (String × Value) :=
  ("shop", [("maintenance", false), ("guest_checkout", true)])

/-- The fields of Sue's own return, as the application passes them. -/
def sueReturnNamed : List (String × Value) :=
  [("id", "u4"), ("customer", "sue"), ("order", "o15"), ("status", "requested")]

/-- The records passed with Sue's own return. -/
def sueReturnRecords : List (String × List (String × Value)) :=
  [shopRecord,
    ("order", [("customer", "sue"), ("email", "sue@example.com"), ("status", "delivered")])]

/-- The fields of Alice's return, as the application passes them. -/
def aliceReturnNamed : List (String × Value) :=
  [("id", "u1"), ("customer", "alice"), ("order", "o4"), ("status", "requested")]

/-- The records passed with Alice's return. -/
def aliceReturnRecords : List (String × List (String × Value)) :=
  [shopRecord,
    ("order",
      [("customer", "alice"), ("email", "alice@example.com"), ("status", "delivered")])]

example : checkNames sueFields sueReturnNamed sueReturnRecords [] = .ok () := by decide

-- The seven conditions hold of every name the analysis passes, taken together: the
-- fields of the actor's record, the fields of an entity, each record with its fields,
-- and the derived values.
example : WellNamed (named ["id", "status"])
    (named ["age_limit", "audience", "customer", "display", "email", "id", "note", "order",
      "product", "role", "session", "staff", "staff_account", "status", "total", "visibility"])
    [("shop", named ["guest_checkout", "maintenance"]),
      ("order", named ["customer", "email", "status"]),
      ("customer", named ["status"])]
    (named ["admin_remains", "changes", "customer_uses", "dates", "email_matches", "of_age",
      "refund_size", "return_window", "token_valid", "uses"]) := by decide

example : (policyOf sue).check (request "approve" "return") [] sueFields aliceReturnNamed
    aliceReturnRecords [] = .ok true := by decide
example : (policyOf sue).check (request "approve" "return") [] sueFields sueReturnNamed
    sueReturnRecords [] = .ok false := by decide
-- A record passed under the name `actor` gives an error, and no answer.
example : (policyOf sue).check (request "approve" "return") [] sueFields sueReturnNamed
    (("actor", [("status", "active")]) :: sueReturnRecords) [] = .error .actor := by decide

end SenecaAccess.Coverage.Ecommerce
