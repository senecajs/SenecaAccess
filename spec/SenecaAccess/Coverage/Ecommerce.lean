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

/-! ## Every policy can be defined, and every excluded record is passed -/

/-- The records that every check passes, as the exclusions of every policy need. -/
def passedRecords : List String := ["shop", "order"]

/-- The actors of the world. -/
def actors : List Actor :=
  [visitor, guest, guestWithOpenReturn, alice, aliceDisabled, bob, sam, sue, fran, carl, ada]

example : ∀ actor ∈ actors, (policyOf actor).Definable := by decide +kernel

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

private abbrev may (a : Actor) (msg entity : Query) : Prop :=
  (policyOf a).AllowsEntity msg a.query entity

private abbrev mayOp (a : Actor) (msg : Query) (op : EntityOperation) : Prop :=
  (policyOf a).AllowsOperation msg a.query op

/-! ## Accounts and the shop (Rules 1–8) -/

/-- The exclusion of a disabled account matches a gathered query whose actor is disabled. -/
theorem matches_disabled {message facts entity : Query}
    (hdisabled : facts "@actor.status" = some "disabled") :
    Matches [("@actor.status", "disabled")] (gather message facts entity) := by
  refine (matches_single_iff (by decide)).mpr ?_
  rw [gather_of_stored (key := "@actor.status") (by decide), hdisabled]; rfl

/-- **No disabled account is allowed anything**, for every actor, message and entity. -/
theorem policyOf_refuses_disabled (actor : Actor) {message facts entity : Query}
    (hdisabled : facts "@actor.status" = some "disabled") :
    ¬ (policyOf actor).AllowsEntity message facts entity := fun h =>
  Policy.not_allows_excluding_of_permits
    ⟨_, List.mem_cons_self, matches_disabled hdisabled⟩ h.allows

-- Rule 1 (disabled) & Rule 2 (maintenance + missing/empty shop record)
example :
    mayOp alice (request "load" "address") (.load (inShop aliceAddress)) ∧
    ¬ mayOp aliceDisabled (request "load" "address") (.load (inShop aliceAddress)) ∧
    ¬ mayOp aliceDisabled (request "load" "product") (.load (inShop shirt)) ∧
    ¬ may aliceDisabled (request "export" "profile") (inShop aliceProfile) ∧
    mayOp visitor (request "load" "product") (.load (inShop shirt)) ∧
    ¬ mayOp visitor (request "load" "product") (.load (inClosedShop shirt)) ∧
    ¬ mayOp alice (request "load" "address") (.load (inClosedShop aliceAddress)) ∧
    mayOp carl (request "load" "product") (.load (inClosedShop draftShirt)) ∧
    leftOut (gather (request "load" "product") visitor.query (passed orderPassed shirt []))
      "@shop.maintenance" = true ∧
    ¬ mayOp visitor (request "load" "product") (.load (passed orderPassed shirt [])) ∧
    mayOp carl (request "load" "product") (.load (passed orderPassed draftShirt [])) ∧
    leftOut (gather (request "load" "product") visitor.query
      (passed (emptyShop ++ orderPassed) shirt [])) "@shop.maintenance" = false ∧
    mayOp visitor (request "load" "product")
      (.load (passed (emptyShop ++ orderPassed) shirt [])) := by decide

-- Rules 3–5 (own records, profile update invariants, export/erase)
example :
    mayOp alice (request "load" "address") (.load (inShop aliceAddress)) ∧
    ¬ mayOp alice (request "load" "address") (.load (inShop bobAddress)) ∧
    ¬ mayOp alice (request "update" "address")
      (.update (inShop aliceAddress) (inShop aliceAddressGiven)) ∧
    ¬ mayOp alice (request "create" "cart") (.create (inShop aliceCartInSession)) ∧
    mayOp alice (request "update" "profile")
      (.update (inShop aliceProfile) (inShop aliceProfileRenamed)) ∧
    ¬ mayOp alice (request "update" "profile")
      (.update (inShop aliceProfile) (inShop aliceProfileBobEmail)) ∧
    ¬ mayOp alice (request "update" "profile")
      (.update (inShop aliceProfile) (inShop aliceProfileStaff)) ∧
    ¬ mayOp alice (request "update" "profile")
      (.update (inShop bobProfile) (inShop bobProfile)) ∧
    may alice (request "export" "profile") (inShop aliceProfile) ∧
    ¬ may alice (request "export" "profile") (inShop bobProfile) ∧
    may alice (request "erase" "profile") (inShop aliceProfile) ∧
    ¬ may alice (request "erase" "profile") (inShop bobProfile) := by decide

-- Rules 6–8 (disable/enable customer & staff accounts, visitor session cart)
example :
    may sue (request "disable" "profile") (inShop bobProfile) ∧
    may ada (request "enable" "profile") (inShop bobProfile) ∧
    ¬ may carl (request "disable" "profile") (inShop bobProfile) ∧
    ¬ may alice (request "disable" "profile") (inShop aliceProfile) ∧
    may ada (request "disable" "profile") (inShop sueProfile [("%admin_remains", true)]) ∧
    ¬ may sam (request "disable" "profile") (inShop adaProfile) ∧
    ¬ may sam (request "disable" "profile") (inShop sueProfile) ∧
    ¬ may sue (request "erase" "profile") (inShop sueProfile) ∧
    mayOp visitor (request "update" "cart")
      (.update (inShop sessionCart) (inShop sessionCart)) ∧
    ¬ mayOp visitor (request "load" "cart") (.load (inShop otherSessionCart)) ∧
    ¬ mayOp visitor (request "create" "cart") (.create (inShop sessionCartForBob)) := by decide

/-! ## The catalogue (Rules 9–13) -/

/-- **No policy checks an age.** -/
theorem no_policy_checks_age (write : Nat → Value)
    (hwrite : ∀ low high, write low = write high → low = high) :
    ¬ ∃ policy : Policy, ∀ low high : Nat,
        policy.Allows (queryOf [("@age_limit", write low), ("@actor.age", write high)]) ↔
          low < high :=
  Policy.no_policy_orders_two_keys (by decide) write hwrite

-- Rules 9–12 (public catalogue, shared wishlist, catalogue & fulfilment staff)
example :
    mayOp visitor (request "load" "category") (.load (inShop shirts)) ∧
    ¬ mayOp visitor (request "load" "category") (.load (inShop newCategory)) ∧
    ¬ mayOp alice (request "load" "product") (.load (inShop draftShirt)) ∧
    mayOp visitor (request "load" "review")
      (.load (inShop (review "r1" "bob" "p1" "approved"))) ∧
    ¬ mayOp visitor (request "load" "review")
      (.load (inShop (review "r3" "bob" "p1" "pending"))) ∧
    ids ((policyOf visitor).visible (request "load" "product") visitor.query
      [inShop shirt, inShop draftShirt, inShop wine]) = ids [inShop shirt, inShop wine] ∧
    mayOp visitor (request "load" "wishlist") (.load (inShop bobShared)) ∧
    ¬ mayOp alice (request "load" "wishlist") (.load (inShop bobPrivate)) ∧
    mayOp carl (request "update" "product") (.update (inShop draftShirt) (inShop shirt)) ∧
    mayOp carl (request "create" "coupon") (.create (inShop publicCoupon)) ∧
    ¬ mayOp sue (request "update" "product") (.update (inShop draftShirt) (inShop shirt)) ∧
    mayOp fran (request "update" "stock") (.update (inShop shirtStock) (inShop shirtStock)) ∧
    mayOp carl (request "load" "stock") (.load (inShop shirtStock)) ∧
    ¬ mayOp carl (request "update" "stock") (.update (inShop shirtStock) (inShop shirtStock)) := by
  decide

-- Rule 13 (age-restricted product via `%of_age`)
example :
    may alice (request "add_to_cart" "product") (inShop wine [("%of_age", true)]) ∧
    ¬ may alice (request "add_to_cart" "product") (inShop wine [("%of_age", false)]) ∧
    ¬ may alice (request "add_to_cart" "product") (inShop wine) ∧
    ¬ may visitor (request "add_to_cart" "product") (inShop wine [("%of_age", true)]) ∧
    may visitor (request "add_to_cart" "product") (inShop shirt) := by decide

/-! ## Coupons (Rules 14–18) -/

def redeemable : Facts :=
  [("%uses", "left"), ("%dates", "valid"), ("%customer_uses", "left")]
def redeeming := request "redeem" "coupon"

example :
    may alice redeeming (inShop publicCoupon redeemable) ∧
    may alice redeeming (inShop aliceCoupon redeemable) ∧
    ¬ may alice redeeming (inShop bobCoupon redeemable) ∧
    may visitor redeeming (inShop publicCoupon redeemable) ∧
    ¬ may visitor redeeming (inShop aliceCoupon redeemable) ∧
    ¬ may alice redeeming
      (inShop publicCoupon [("%uses", "used_up"), ("%dates", "valid"), ("%customer_uses", "left")]) ∧
    ¬ may alice redeeming
      (inShop publicCoupon [("%dates", "valid"), ("%customer_uses", "left")]) ∧
    ¬ may alice redeeming
      (inShop aliceCoupon [("%uses", "left"), ("%dates", "valid"), ("%customer_uses", "used_up")]) ∧
    ¬ may visitor redeeming
      (inShop publicCoupon [("%uses", "left"), ("%dates", "valid"), ("%customer_uses", "used_up")]) ∧
    ¬ may visitor redeeming
      (inShop publicCoupon [("%uses", "left"), ("%dates", "valid")]) ∧
    ¬ may alice redeeming
      (inShop aliceCoupon [("%uses", "left"), ("%dates", "expired"), ("%customer_uses", "left")]) ∧
    ¬ may alice redeeming
      (inShop aliceCoupon [("%uses", "left"), ("%customer_uses", "left")]) := by decide

/-! ## Checkout and orders (Rules 19–37) -/

def tokenValid : Facts := [("%token_valid", true)]

/-- **No policy matches a typed email with the order's.** -/
theorem no_policy_finds_order_by_email :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query "email" = some value ∧ query "@email" = some value :=
  Policy.no_policy_relates_two_keys (by decide)

def lookup (cmd email : Value) : Query := request cmd "order" [("email", email)]

-- Rules 19–24 (guest checkout, customer orders/payments, order token & expiry)
example :
    mayOp visitor (request "create" "order") (.create (inShop newGuestOrder)) ∧
    ¬ mayOp visitor (request "create" "order")
      (.create (passed (shop false false ++ orderPassed) newGuestOrder [])) ∧
    ¬ mayOp visitor (request "create" "order")
      (.create (passed (emptyShop ++ orderPassed) newGuestOrder [])) ∧
    ¬ mayOp visitor (request "create" "order") (.create (inShop guestOrderForBob)) ∧
    mayOp alice (request "create" "order") (.create (inShop alicePending)) ∧
    ¬ mayOp alice (request "create" "order")
      (.create (inShop (order "o12" "bob" "pending" "bob@example.com"))) ∧
    ¬ mayOp alice (request "create" "order") (.create (inShop alicePaid)) ∧
    mayOp alice (request "load" "order") (.load (inShop aliceShipped)) ∧
    ¬ mayOp alice (request "load" "order") (.load (inShop bobPaid)) ∧
    ids ((policyOf alice).visible (request "load" "order") alice.query
      [inShop alicePending, inShop bobPaid, inShop aliceDelivered, inShop otherGuestOrder]) =
      ids [inShop alicePending, inShop aliceDelivered] ∧
    mayOp alice (request "load" "payment") (.load (inShop alicePayment)) ∧
    ¬ mayOp alice (request "load" "payment") (.load (inShop bobPayment)) ∧
    mayOp guest (request "load" "order") (.load (inShop guestOrder tokenValid)) ∧
    ¬ mayOp guest (request "load" "order") (.load (inShop otherGuestOrder tokenValid)) ∧
    ¬ mayOp guest (request "load" "order")
      (.load (inShop guestOrder [("%token_valid", false)])) ∧
    ¬ mayOp guest (request "load" "order") (.load (inShop guestOrder)) := by decide

-- Rules 25–28 (guest email lookup, customer verified-email orders, cancellations)
example :
    may visitor (lookup "load" "other@example.com")
      (inShop otherGuestOrder [("%email_matches", true)]) ∧
    ¬ may visitor (lookup "load" "guest@example.com")
      (inShop otherGuestOrder [("%email_matches", false)]) ∧
    ¬ may visitor (lookup "load" "other@example.com") (inShop otherGuestOrder) ∧
    ¬ may visitor (lookup "cancel" "other@example.com")
      (inShop otherGuestOrder [("%email_matches", true)]) ∧
    ¬ may visitor (lookup "load" "bob@example.com") (inShop bobPaid [("%email_matches", true)]) ∧
    ¬ may visitor (lookup "load" "other@example.com")
      (inClosedShop otherGuestOrder [("%email_matches", true)]) ∧
    mayOp alice (request "load" "order") (.load (inShop aliceGuestOrder)) ∧
    ¬ mayOp alice (request "load" "order") (.load (inShop otherGuestOrder)) ∧
    ¬ mayOp alice (request "load" "order") (.load (inShop bobOrderAliceEmail)) ∧
    may alice (request "cancel" "order") (inShop alicePaid) ∧
    ¬ may alice (request "cancel" "order") (inShop aliceShipped) ∧
    ¬ may alice (request "cancel" "order") (inShop bobPaid) ∧
    may guest (request "cancel" "order") (inShop guestOrder tokenValid) ∧
    ¬ may guest (request "cancel" "order") (inShop otherGuestOrder tokenValid) ∧
    may sue (request "cancel" "order") (inShop bobPaid) ∧
    ¬ may sue (request "cancel" "order") (inShop aliceShipped) ∧
    ¬ may fran (request "cancel" "order") (inShop bobPaid) := by decide

def deliveryOnly : Facts := [("%changes", "delivery")]
def alicePendingNoted : Facts :=
  [("@id", "o1"), ("@customer", "alice"), ("@status", "pending"),
    ("@email", "alice@example.com"), ("@total", 50), ("@note", "leave at door")]
def aliceShippedNoted : Facts :=
  [("@id", "o3"), ("@customer", "alice"), ("@status", "shipped"),
    ("@email", "alice@example.com"), ("@total", 50), ("@note", "leave at door")]
def alicePendingCheap : Facts :=
  [("@id", "o1"), ("@customer", "alice"), ("@status", "pending"),
    ("@email", "alice@example.com"), ("@total", 1)]
def alicePendingMarkedPaid : Facts :=
  [("@id", "o1"), ("@customer", "alice"), ("@status", "paid"),
    ("@email", "alice@example.com"), ("@total", 50)]

/-- **An update cannot hold the total.** -/
theorem update_cannot_hold_total {policy : Policy} {message : Query} {derived : Facts}
    (hnote : policy.AllowsOperation message alice.query
      (.update (inShop alicePending derived) (inShop alicePendingNoted derived)))
    (hcheap : policy.AllowsOperation message alice.query
      (.update (inShop alicePendingNoted derived) (inShop alicePendingCheap derived))) :
    policy.AllowsOperation message alice.query
      (.update (inShop alicePending derived) (inShop alicePendingCheap derived)) :=
  hnote.update_mix hcheap

def internalPart : Query := request "load" "order" [("part", "internal")]
def cardOf (name : Value) : Query := request "load" name [("part", "card")]

theorem matches_card {query : Query} (hcard : query "part" = some "card") :
    Matches [("part", "card")] query :=
  (matches_single_iff (by decide)).mpr hcard

/-- **No staff role reads card details**, whatever roles are held. -/
theorem staffPolicy_refuses_card (records : List Record) {message facts entity : Query}
    (hcard : message "part" = some "card") :
    ¬ (staffPolicy records).AllowsEntity message facts entity := fun h =>
  Policy.not_allows_excluding_of_permits
    ⟨_, List.mem_cons_self,
      matches_card (by rw [gather_of_message (key := "part") (by decide), hcard])⟩ h.allows

def smallRefund : Facts := [("%refund_size", "small")]
def refunding := request "refund" "order"
def largeRefund : Facts := [("%refund_size", "large")]

-- Rules 29–33 (delivery updates, fulfilment & support reads/transitions)
example :
    mayOp alice (request "update" "order")
      (.update (inShop alicePending deliveryOnly) (inShop alicePendingNoted deliveryOnly)) ∧
    ¬ mayOp alice (request "update" "order")
      (.update (inShop aliceShipped deliveryOnly) (inShop aliceShippedNoted deliveryOnly)) ∧
    mayOp alice (request "update" "order")
      (.update (inShop alicePending deliveryOnly) (inShop alicePendingCheap deliveryOnly)) ∧
    ¬ mayOp alice (request "update" "order")
      (.update (inShop alicePending [("%changes", "total")])
        (inShop alicePendingCheap [("%changes", "total")])) ∧
    ¬ mayOp alice (request "update" "order")
      (.update (inShop alicePending [("%changes", "status")])
        (inShop alicePendingMarkedPaid [("%changes", "status")])) ∧
    ¬ mayOp alice (request "update" "order")
      (.update (inShop alicePending) (inShop alicePendingNoted)) ∧
    mayOp fran (request "load" "order") (.load (inShop alicePaid)) ∧
    mayOp fran (request "load" "order" [("part", "delivery_address")])
      (.load (inShop aliceShipped)) ∧
    ¬ mayOp fran (request "load" "order" [("part", "delivery_address")])
      (.load (inShop alicePending)) ∧
    ¬ mayOp fran (request "load" "address") (.load (inShop bobAddress)) ∧
    may fran (request "ship" "order") (inShop alicePaid) ∧
    ¬ may fran (request "ship" "order") (inShop alicePending) ∧
    may fran (request "deliver" "order") (inShop aliceShipped) ∧
    ¬ may fran (request "deliver" "order") (inShop aliceCancelled) ∧
    ¬ may sue (request "ship" "order") (inShop alicePaid) ∧
    mayOp sue (request "load" "payment") (.load (inShop alicePayment)) ∧
    mayOp sue (request "load" "profile") (.load (inShop bobProfile)) ∧
    ¬ mayOp fran (request "load" "payment") (.load (inShop alicePayment)) := by decide

-- Rules 34–37 (internal part, card details exclusion, refunds & limit)
example :
    mayOp sue internalPart (.load (inShop alicePaid)) ∧
    ¬ mayOp alice internalPart (.load (inShop alicePaid)) ∧
    ¬ mayOp guest internalPart (.load (inShop guestOrder tokenValid)) ∧
    mayOp guest (request "load" "order") (.load (inShop guestOrder tokenValid)) ∧
    ¬ mayOp sue (cardOf "payment") (.load (inShop alicePayment)) ∧
    mayOp alice (cardOf "payment_method") (.load (inShop aliceCard)) ∧
    mayOp sue (cardOf "payment_method") (.load (inShop [("@id", "m7"), ("@customer", "sue")])) ∧
    ¬ mayOp ada (cardOf "payment_method") (.load (inShop aliceCard)) ∧
    mayOp ada (request "load" "payment_method") (.load (inShop aliceCard)) ∧
    may sue refunding (inShop aliceDelivered smallRefund) ∧
    ¬ may sue refunding (inShop aliceCancelled smallRefund) ∧
    ¬ may sue refunding (inShop alicePending smallRefund) ∧
    ¬ may fran refunding (inShop aliceDelivered smallRefund) ∧
    may ada refunding (inShop aliceDelivered largeRefund) ∧
    ¬ may sue refunding (inShop aliceDelivered largeRefund) ∧
    ¬ may sue refunding (inShop aliceDelivered) := by decide

/-! ## Returns and reviews (Rules 38–47) -/

def openingReturn := request "create" "return"
def windowOpen : Facts := [("%return_window", "open")]
def windowOpenByToken : Facts := [("%return_window", "open"), ("%token_valid", true)]
def writingReview := request "create" "review"
def editingReview := request "update" "review"

-- Rules 38–42 (returns: customer, guest token, one-open-return limit, 30-day window, approval)
example :
    mayOp alice openingReturn (.create (inShop aliceReturn windowOpen)) ∧
    ¬ mayOp alice openingReturn (.create (inShop aliceEarlyReturn windowOpen)) ∧
    ¬ mayOp alice openingReturn (.create (inShop aliceReturnOnBobs windowOpen)) ∧
    ¬ mayOp alice openingReturn (.create (inShop aliceReturnApproved windowOpen)) ∧
    ¬ mayOp bob openingReturn (.create (inShop aliceReturn windowOpen)) ∧
    mayOp guest openingReturn (.create (inShop guestReturn windowOpenByToken)) ∧
    ¬ mayOp guest openingReturn (.create (inShop guestEarlyReturn windowOpenByToken)) ∧
    ¬ mayOp guest openingReturn (.create (inShop otherGuestReturn windowOpenByToken)) ∧
    ¬ mayOp alice openingReturn (.create (inShop aliceSecondReturn windowOpen)) ∧
    ¬ mayOp guestWithOpenReturn openingReturn
      (.create (inShop guestSecondReturn windowOpenByToken)) ∧
    ¬ mayOp alice openingReturn (.create (inShop aliceReturn [("%return_window", "closed")])) ∧
    ¬ mayOp guest openingReturn
      (.create (inShop guestReturn [("%return_window", "closed"), ("%token_valid", true)])) ∧
    ¬ mayOp alice openingReturn (.create (inShop aliceReturn)) ∧
    may sue (request "approve" "return") (inShop aliceReturn) ∧
    ¬ may sue (request "reject" "return") (inShop approvedReturn) ∧
    ¬ may fran (request "approve" "return") (inShop aliceReturn) ∧
    ¬ may sue (request "approve" "return") (inShop aliceReturnFields) := by decide

-- Rules 43–47 (reviews: verified purchase, one review per product, edit invariants, remove, approve)
example :
    mayOp alice writingReview (.create (inShop (review "r2" "alice" "p1" "pending"))) ∧
    ¬ mayOp alice writingReview (.create (inShop (review "r4" "alice" "p3" "pending"))) ∧
    ¬ mayOp bob writingReview (.create (inShop (review "r5" "bob" "p1" "pending"))) ∧
    ¬ mayOp alice writingReview (.create (inShop (review "r7" "alice" "p4" "pending"))) ∧
    mayOp alice editingReview
      (.update (inShop (review "r8" "alice" "p4" "pending"))
        (inShop (review "r8" "alice" "p4" "pending"))) ∧
    ¬ mayOp alice editingReview
      (.update (inShop (review "r8" "alice" "p4" "pending"))
        (inShop (review "r8" "alice" "p4" "approved"))) ∧
    ¬ mayOp alice editingReview
      (.update (inShop (review "r8" "alice" "p4" "approved"))
        (inShop (review "r8" "alice" "p4" "pending"))) ∧
    ¬ mayOp alice editingReview
      (.update (inShop (review "r8" "alice" "p4" "pending"))
        (inShop (review "r8" "alice" "p1" "pending"))) ∧
    ¬ mayOp alice editingReview
      (.update (inShop (review "r2" "alice" "p1" "pending"))
        (inShop (review "r2" "alice" "p4" "pending"))) ∧
    mayOp alice (request "remove" "review")
      (.remove (inShop (review "r6" "alice" "p1" "approved"))) ∧
    ¬ mayOp alice (request "remove" "review")
      (.remove (inShop (review "r1" "bob" "p1" "approved"))) ∧
    may carl (request "approve" "review") (inShop (review "r2" "alice" "p1" "pending")) ∧
    ¬ may carl (request "approve" "review") (inShop (review "r1" "bob" "p1" "approved")) ∧
    ¬ may sue (request "approve" "review") (inShop (review "r2" "alice" "p1" "pending")) := by
  decide

/-! ## Staff, running the shop, and assisting customers (Rules 48–56) -/

def adminRemains : Facts := [("%admin_remains", true)]

theorem matches_own_role {id : Value} {query : Query}
    (hname : query "name" = some "role_grant") (hstaff : query "@staff" = some id) :
    Matches [("name", "role_grant"), ("@staff", id)] query :=
  Policy.matches_of_values fun pair hpair => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl <;> assumption

/-- **No actor changes a role grant of their own.** -/
theorem policyOf_refuses_own_role (actor : Actor) {message facts entity : Query}
    (hname : message "name" = some "role_grant") (hfacts : facts "@staff" = none)
    (hstaff : entity "@staff" = some actor.id) :
    ¬ (policyOf actor).AllowsEntity message facts entity := fun h =>
  Policy.not_allows_excluding_of_permits
    ⟨[("name", "role_grant"), ("@staff", actor.id)], by simp [everywhere],
      matches_own_role (by rw [gather_of_message (key := "name") (by decide), hname])
        (by rw [gather_of_stored (key := "@staff") (by decide), hfacts, hstaff]; rfl)⟩
    h.allows

def report (name : Value) : Query :=
  queryOf [("sys", "report"), ("cmd", "view"), ("report", name)]

theorem matches_audit {cmd : Value} {query : Query}
    (hsys : query "sys" = some "entity") (hcmd : query "cmd" = some cmd)
    (hname : query "name" = some "audit") :
    Matches (onEntity cmd "audit" []) query :=
  Policy.matches_of_values fun pair hpair => by
    simp only [onEntity, List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl <;> assumption

/-- **No actor writes to the audit log.** -/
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

-- Rules 48–51 (admin powers, own role grant exclusion, last-admin guard)
example :
    may ada (request "ship" "order") (inShop alicePaid) ∧
    may ada (request "approve" "review") (inShop (review "r2" "alice" "p1" "pending")) ∧
    ¬ may carl (request "ship" "order") (inShop alicePaid) ∧
    mayOp ada (request "create" "role_grant") (.create (inShop (roleGrant "g1" "sam" "support"))) ∧
    mayOp ada (request "update" "staff")
      (.update (inShop samAccount adminRemains) (inShop samAccount adminRemains)) ∧
    mayOp ada (request "update" "settings") (.update (inShop settings) (inShop settings)) ∧
    ¬ mayOp sue (request "create" "role_grant")
      (.create (inShop (roleGrant "g1" "sam" "support"))) ∧
    ¬ mayOp carl (request "update" "settings") (.update (inShop settings) (inShop settings)) ∧
    mayOp ada (request "remove" "role_grant")
      (.remove (inShop (roleGrant "g2" "ana" "admin") adminRemains)) ∧
    ¬ mayOp ada (request "remove" "role_grant")
      (.remove (inShop (roleGrant "g3" "ada" "admin") adminRemains)) ∧
    ¬ mayOp ada (request "create" "role_grant")
      (.create (inShop (roleGrant "g4" "ada" "support"))) ∧
    mayOp ada (request "remove" "staff") (.remove (inShop [("@id", "ada")] adminRemains)) ∧
    ¬ mayOp ada (request "remove" "staff")
      (.remove (inShop [("@id", "ada")] [("%admin_remains", false)])) ∧
    ¬ mayOp ada (request "remove" "staff") (.remove (inShop [("@id", "ada")])) := by decide

-- Rule 52 (no staff decides own customer case, plus missing/empty `order` record edge cases)
example :
    may sue refunding (inShop aliceDelivered smallRefund) ∧
    ¬ may sue refunding (inShop sueDelivered smallRefund) ∧
    ¬ may sue refunding (inShop sueGuestOrder smallRefund) ∧
    may sue (request "approve" "return") (inShop aliceReturn) ∧
    ¬ may sue (request "approve" "return") (inShop sueReturn) ∧
    ¬ may sue (request "reject" "return") (inShop sueGuestReturn) ∧
    leftOut (gather (request "approve" "return") sue.query
      (passed (shop false true) sueReturnFields [])) "@order.customer" = true ∧
    ¬ may sue (request "approve" "return") (passed (shop false true) sueReturnFields []) ∧
    ¬ may sue (request "approve" "return") (passed (shop false true) aliceReturnFields []) ∧
    leftOut (gather (request "approve" "return") sue.query (inShop sueReturnFields))
      "@order.customer" = false ∧
    ¬ may sue (request "approve" "return") (inShop sueReturnFields) ∧
    ¬ may sue (request "approve" "return") (inShop sueReturnWithStateAlone) ∧
    may sue (request "approve" "return") (inShop sueReturnOtherEmail) ∧
    ¬ may sue (request "approve" "return") (inShop sueReturnOtherEmailWhole) ∧
    ¬ may carl (request "approve" "review") (inShop (review "r9" "carl" "p1" "pending")) ∧
    ¬ mayOp carl (request "create" "coupon")
      (.create (inShop [("@id", "q9"), ("@customer", "carl")])) ∧
    mayOp carl (request "create" "coupon") (.create (inShop aliceCoupon)) := by decide

-- Rules 53–56 (reports, audit log, support assisting customers & disabled customer guard)
example :
    may ada (report "sales") (inShop []) ∧
    may carl (report "products") (inShop []) ∧
    ¬ may carl (report "sales") (inShop []) ∧
    ¬ may sue (report "products") (inShop []) ∧
    mayOp ada (request "load" "audit") (.load (inShop auditEntry)) ∧
    ¬ mayOp ada (request "remove" "audit") (.remove (inShop auditEntry)) ∧
    ¬ mayOp carl (request "load" "audit") (.load (inShop auditEntry)) ∧
    mayOp sam (request "create" "order") (.create (inShop (assisted "o1" "alice" "active"))) ∧
    mayOp sam (request "create" "cart") (.create (inShop (assistedCart "k9" "alice" "active"))) ∧
    ¬ mayOp sam (request "create" "cart")
      (.create (inShop (assistedCart "k10" "bob" "active"))) ∧
    ¬ may sam (request "erase" "profile") (inShop aliceProfile) ∧
    ¬ mayOp sam (request "create" "order") (.create (inShop (assisted "o12" "bob" "active"))) ∧
    ¬ mayOp sue (request "create" "order") (.create (inShop (assisted "o1" "alice" "active"))) ∧
    ¬ mayOp sam (request "create" "order")
      (.create (inShop (assisted "o1" "alice" "disabled"))) ∧
    ¬ mayOp sam (request "create" "order") (.create (inShop alicePending)) := by decide

/-! ## The names a check is passed -/

def named (names : List String) : List (String × Value) :=
  names.map fun name => (name, .boolean true)
def sueFields : List (String × Value) := [("id", "sue"), ("status", "active")]
def shopRecord : String × List (String × Value) :=
  ("shop", [("maintenance", false), ("guest_checkout", true)])
def sueReturnNamed : List (String × Value) :=
  [("id", "u4"), ("customer", "sue"), ("order", "o15"), ("status", "requested")]
def sueReturnRecords : List (String × List (String × Value)) :=
  [shopRecord,
    ("order", [("customer", "sue"), ("email", "sue@example.com"), ("status", "delivered")])]
def aliceReturnNamed : List (String × Value) :=
  [("id", "u1"), ("customer", "alice"), ("order", "o4"), ("status", "requested")]
def aliceReturnRecords : List (String × List (String × Value)) :=
  [shopRecord,
    ("order", [("customer", "alice"), ("email", "alice@example.com"), ("status", "delivered")])]

example :
    checkNames sueFields sueReturnNamed sueReturnRecords [] = .ok () ∧
    WellNamed (named ["id", "status"])
      (named ["age_limit", "audience", "customer", "display", "email", "id", "note", "order",
        "product", "role", "session", "staff", "staff_account", "status", "total", "visibility"])
      [("shop", named ["guest_checkout", "maintenance"]),
        ("order", named ["customer", "email", "status"]),
        ("customer", named ["status"])]
      (named ["admin_remains", "changes", "customer_uses", "dates", "email_matches", "of_age",
        "refund_size", "return_window", "token_valid", "uses"]) ∧
    (policyOf sue).check (request "approve" "return") [] sueFields aliceReturnNamed
      aliceReturnRecords [] = .ok true ∧
    (policyOf sue).check (request "approve" "return") [] sueFields sueReturnNamed
      sueReturnRecords [] = .ok false ∧
    (policyOf sue).check (request "approve" "return") [] sueFields sueReturnNamed
      (("actor", [("status", "active")]) :: sueReturnRecords) [] = .error .actor := by decide

end SenecaAccess.Coverage.Ecommerce
