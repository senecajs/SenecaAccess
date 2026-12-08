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
gives an exclusion. A role gives the table of each role it includes. The policy is put together
from three parts:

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

**Reading the file.** The context, the actor and the entity are each a
`queryOf` query, with different keys. Each rule has a section, in the
order of the page, with cases allowed and refused, proved `by decide`. A
computed fact is a key of the context, named in the section's doc comment.
-/

set_option maxRecDepth 8192

namespace SenecaAccess.Coverage.Ecommerce

open Patrun

/-! ## Patterns -/

/-- A pattern for an action on an entity of one kind, with more pairs. -/
def onEntity (cmd name : Value) (pairs : List (Key × Value)) : Pattern :=
  ("sys", "entity") :: ("cmd", cmd) :: ("name", name) :: pairs

/-- The patterns for several actions on an entity of one kind, with the same pairs. -/
def onEach (cmds : List Value) (name : Value) (pairs : List (Key × Value)) : Permission :=
  cmds.map fun cmd => onEntity cmd name pairs

/-- The patterns for several actions on entities of several kinds, with the same pairs. -/
def onKinds (cmds names : List Value) (pairs : List (Key × Value)) : Permission :=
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
  /-- A customer account, with the customer's id, verified email address, and `yes`
  when it is the account of a member of staff. -/
  | account (customer email staff : Value)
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

/-- The facts about an actor, as stored. -/
def Actor.query (actor : Actor) : Query :=
  queryOf [("actor", actor.id), ("actor_status", actor.status)]

/-! ## The fixed tables -/

/-- What anyone may do, a visitor included. -/
def publicGrants : Permission :=
  [ onEntity "load" "product" [("status", "published")],
    onEntity "load" "category" [("status", "published")],
    onEntity "load" "review" [("status", "approved")],
    onEntity "load" "wishlist" [("visibility", "shared")],
    onEntity "add_to_cart" "product" [("status", "published"), ("age_limit", "none")] ]

/-- What anyone may do: the public grants, and reading a guest order once the
email typed for it is found to be the order's. -/
def publicPolicy : Policy :=
  Policy.merge
    [ .grant publicGrants,
      (Policy.grant [onEntity "load" "order" [("email_matches", "yes")]]).excluding
        (without "customer") ]

/-- What a customer account gives that names its customer, apart from carts and
records shared with a session. -/
def accountGrants (customer email staff : Value) : Permission :=
  [ onEntity "load" "profile" [("customer", customer)],
    onEntity "erase" "profile" [("customer", customer), ("staff_account", "no")],
    onEntity "update" "profile"
      [("customer", customer), ("email", email), ("staff_account", staff)],
    [("sys", "account"), ("cmd", "export"), ("account_id", customer)],
    onEntity "load" "order" [("customer", customer)],
    onEntity "load" "payment" [("customer", customer)],
    onEntity "create" "order" [("customer", customer), ("status", "pending")],
    onEntity "update" "order"
      [("customer", customer), ("status", "pending"), ("changes", "delivery")],
    onEntity "update" "order"
      [("customer", customer), ("status", "paid"), ("changes", "delivery")],
    onEntity "cancel" "order" [("customer", customer), ("status", "pending")],
    onEntity "cancel" "order" [("customer", customer), ("status", "paid")],
    onEntity "redeem" "coupon"
      [("audience", "public"), ("uses", "left"), ("dates", "valid"),
        ("customer_uses", "left")],
    onEntity "redeem" "coupon"
      [("customer", customer), ("uses", "left"), ("dates", "valid"),
        ("customer_uses", "left")],
    onEntity "add_to_cart" "product"
      [("status", "published"), ("age_limit", "18"), ("of_age", "yes")],
    onEntity "create" "return"
      [("customer", customer), ("order_customer", customer),
        ("order_status", "delivered"), ("status", "requested"), ("return_window", "open")],
    onEntity "load" "return" [("customer", customer)],
    onEntity "load" "review" [("customer", customer)],
    onEntity "remove" "review" [("customer", customer)] ]

/-- What a record gives, outside the staff roles. -/
def recordPolicy : Record → Policy
  | .session session =>
    (Policy.grant
      (onEach everyOperation "cart" [("session", session)] ++
        [ onEntity "create" "order"
            [("session", session), ("status", "pending"), ("guest_checkout", "on")],
          onEntity "redeem" "coupon"
            [("audience", "public"), ("uses", "left"), ("dates", "valid"),
              ("customer_uses", "left")] ])).excluding
      (without "customer")
  | .account customer email staff =>
    Policy.merge
      [ (Policy.grant
          (onKinds everyOperation ["address", "payment_method", "cart", "wishlist"]
            [("customer", customer)])).excluding (without "session"),
        (Policy.grant [onEntity "load" "order" [("email", email)]]).excluding
          (without "customer"),
        .grant (accountGrants customer email staff) ]
  | .purchase customer product =>
    .grant
      [ onEntity "create" "review"
          [("customer", customer), ("product", product), ("status", "pending")] ]
  | .review id customer product =>
    .grant
      [ onEntity "update" "review"
          [("id", id), ("customer", customer), ("product", product),
            ("status", "pending")] ]
  | .orderToken order =>
    (Policy.grant
      [ onEntity "load" "order" [("id", order), ("token_valid", "yes")],
        onEntity "cancel" "order" [("id", order), ("status", "pending"), ("token_valid", "yes")],
        onEntity "cancel" "order" [("id", order), ("status", "paid"), ("token_valid", "yes")],
        onEntity "create" "return"
          [("order", order), ("order_status", "delivered"), ("status", "requested"),
            ("return_window", "open"), ("token_valid", "yes")] ]).excluding
      (without "customer")
  | _ => .grant []

/-- What a record takes away, outside the staff roles. -/
def recordExclusions : Record → Permission
  | .review _ customer product =>
    [onEntity "create" "review" [("customer", customer), ("product", product)]]
  | .openReturn order => [onEntity "create" "return" [("order", order)]]
  | _ => []

/-- What each staff role gives of its own. -/
def roleTable : StaffRole → Permission
  | .support =>
    onKinds ["load"]
      ["profile", "address", "payment_method", "cart", "order", "payment", "return"] [] ++
    onEach ["disable", "enable"] "profile" [("staff_account", "no")] ++
    [ onEntity "cancel" "order" [("status", "pending")],
      onEntity "cancel" "order" [("status", "paid")],
      onEntity "refund" "order" [("status", "paid"), ("refund_size", "small")],
      onEntity "refund" "order" [("status", "delivered"), ("refund_size", "small")] ] ++
    onEach ["approve", "reject"] "return" [("status", "requested")]
  | .fulfilment =>
    [ onEntity "load" "order" [("status", "paid")],
      onEntity "load" "order" [("status", "shipped")],
      onEntity "ship" "order" [("status", "paid")],
      onEntity "deliver" "order" [("status", "shipped")] ] ++
    onEach ["load", "update"] "stock" []
  | .catalogue =>
    onKinds everyOperation ["product", "category", "coupon"] [] ++
    [onEntity "load" "stock" []] ++
    onEach ["approve", "reject"] "review" [("status", "pending")] ++
    ([[("sys", "report"), ("cmd", "view"), ("report", "products")]] : Permission)
  | .admin =>
    [ onEntity "refund" "order" [("status", "paid")],
      onEntity "refund" "order" [("status", "delivered")] ] ++
    onEach ["load", "create"] "staff" [] ++
    onEach ["update", "remove"] "staff" [("admin_remains", "yes")] ++
    onEach ["disable", "enable"] "profile" [("staff_account", "yes"), ("admin_remains", "yes")] ++
    [ onEntity "create" "role_grant" [],
      onEntity "remove" "role_grant" [("admin_remains", "yes")] ] ++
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
    [ onEntity "refund" "order" [("customer", customer)],
      onEntity "refund" "order" [("email", email)] ] ++
    onEach ["approve", "reject"] "return" [("order_customer", customer)] ++
    onEach ["approve", "reject"] "return" [("order_email", email)] ++
    onEach ["approve", "reject"] "review" [("customer", customer)] ++
    onEach ["create", "update"] "coupon" [("customer", customer)]
  | _ => []

/-- What a member of support may do while acting for a customer, while that
customer's account is active. -/
def assistTable : Permission :=
  onKinds ["load"] ["profile", "address", "cart", "order"] [("customer_status", "active")] ++
  onKinds ["create", "update"] ["cart", "order"] [("customer_status", "active")]

/-! ## The policy of an actor -/

/-- What any actor may do outside the staff roles: what anyone may, and what the
records give. Nothing of it while the shop is closed for maintenance, nothing of the
staff part of an order, and nothing the records take away. -/
def shopperPolicy (records : List Record) : Policy :=
  (Policy.merge (publicPolicy :: records.map recordPolicy)).excluding
    ([("maintenance", "on")] :: [("name", "order"), ("part", "internal")] ::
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
  [ [("actor_status", "disabled")],
    onEntity "create" "audit" [],
    onEntity "update" "audit" [],
    onEntity "remove" "audit" [],
    [("name", "role_grant"), ("staff", id)] ]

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
  [ .account "alice" "alice@example.com" "no", .purchase "alice" "p1",
    .purchase "alice" "p4", .review "r8" "alice" "p4", .openReturn "o17" ]

/-- A visitor, browsing in the session `s1`. -/
def visitor : Actor := ⟨"s1", "anonymous", [.session "s1"], []⟩

/-- A guest who checked out in the session `s3`, and holds the tokens of the orders `o7`
and `o16`. -/
def guest : Actor :=
  ⟨"s3", "anonymous", [.session "s3", .orderToken "o7", .orderToken "o16"], []⟩

/-- Alice, a customer. -/
def alice : Actor := ⟨"alice", "active", aliceRecords, []⟩

/-- Alice with her account disabled. She holds the same records. -/
def aliceDisabled : Actor := ⟨"alice", "disabled", aliceRecords, []⟩

/-- Bob, a customer. -/
def bob : Actor := ⟨"bob", "active", [.account "bob" "bob@example.com" "no"], []⟩

/-- Sam, in support, whom Alice has allowed to act for her. -/
def sam : Actor := ⟨"sam", "active", [.role .support], [⟨aliceRecords⟩]⟩

/-- Sue, in support, who also shops with an account of her own. No customer has
allowed her to act for them. -/
def sue : Actor :=
  ⟨"sue", "active", [.role .support, .account "sue" "sue@example.com" "yes"], []⟩

/-- Fran, in fulfilment. -/
def fran : Actor := ⟨"fran", "active", [.role .fulfilment], []⟩

/-- Carl, in catalogue, who also shops with an account of his own. -/
def carl : Actor :=
  ⟨"carl", "active", [.role .catalogue, .account "carl" "carl@example.com" "yes"], []⟩

/-- Ada, an admin. -/
def ada : Actor := ⟨"ada", "active", [.role .admin], []⟩

/-! ## The world: contexts -/

/-- The context of an action on an entity of one kind, with the shop open and more
facts given. -/
def context (cmd name : Value) (more : List (Key × Value) := []) : Query :=
  queryOf (([("sys", "entity"), ("cmd", cmd), ("name", name), ("maintenance", "off")] :
    List (Key × Value)) ++ more)

/-- The context of an action while the shop is closed for maintenance. -/
def closed (cmd name : Value) (more : List (Key × Value) := []) : Query :=
  queryOf (([("sys", "entity"), ("cmd", cmd), ("name", name), ("maintenance", "on")] :
    List (Key × Value)) ++ more)

/-- A message that is not about an entity, put with the facts of the actor. -/
def message (pairs : List (Key × Value)) (actor : Actor) : Query :=
  gather (queryOf pairs) actor.query (queryOf [])

/-- The message that asks to export the data of an account. -/
def exportOf (account : Value) (actor : Actor) : Query :=
  message [("sys", "account"), ("cmd", "export"), ("account_id", account)] actor

/-- The ids of a list of entities. -/
def ids (entities : List Query) : List (Option Value) :=
  entities.map (· "id")

/-! ## The world: entities -/

/-- A published product. -/
def shirt := queryOf [("id", "p1"), ("status", "published"), ("age_limit", "none")]

/-- A draft product. -/
def draftShirt := queryOf [("id", "p2"), ("status", "draft"), ("age_limit", "none")]

/-- A published product sold only to customers of 18 or over. -/
def wine := queryOf [("id", "p3"), ("status", "published"), ("age_limit", "18")]

/-- A published category. -/
def shirts := queryOf [("id", "c1"), ("status", "published")]

/-- A draft category. -/
def newCategory := queryOf [("id", "c2"), ("status", "draft")]

/-- Alice's address. -/
def aliceAddress := queryOf [("id", "a1"), ("customer", "alice")]

/-- Bob's address. -/
def bobAddress := queryOf [("id", "a2"), ("customer", "bob")]

/-- Alice's address, rewritten to name Bob. -/
def aliceAddressGiven := queryOf [("id", "a1"), ("customer", "bob")]

/-- A profile, with its customer, the verified email, a display name, and whether
it is the account of a member of staff. -/
def profile (customer email name staff : Value) : Query :=
  queryOf [("id", customer), ("customer", customer), ("email", email), ("display", name),
    ("staff_account", staff)]

/-- Alice's profile. -/
def aliceProfile := profile "alice" "alice@example.com" "Alice" "no"

/-- Alice's profile with a new display name. -/
def aliceProfileRenamed := profile "alice" "alice@example.com" "Alice B" "no"

/-- Alice's profile rewritten with Bob's email. -/
def aliceProfileBobEmail := profile "alice" "bob@example.com" "Alice" "no"

/-- Alice's profile rewritten as a staff account. -/
def aliceProfileStaff := profile "alice" "alice@example.com" "Alice" "yes"

/-- Bob's profile. -/
def bobProfile := profile "bob" "bob@example.com" "Bob" "no"

/-- Sue's profile, the account of a member of staff. -/
def sueProfile := profile "sue" "sue@example.com" "Sue" "yes"

/-- The profile of an admin who shops. -/
def adaProfile := profile "ada" "ada@example.com" "Ada" "yes"

/-- The cart of the session `s1`. -/
def sessionCart := queryOf [("id", "k1"), ("session", "s1")]

/-- The cart of the session `s2`. -/
def otherSessionCart := queryOf [("id", "k2"), ("session", "s2")]

/-- A cart in the session `s1` that names Bob as its customer. -/
def sessionCartForBob := queryOf [("id", "k3"), ("session", "s1"), ("customer", "bob")]

/-- A cart of Alice's that names the visitor's session `s1`. -/
def aliceCartInSession := queryOf [("id", "k4"), ("customer", "alice"), ("session", "s1")]

/-- Bob's wishlist, shared by link. -/
def bobShared := queryOf [("id", "w1"), ("customer", "bob"), ("visibility", "shared")]

/-- Bob's private wishlist. -/
def bobPrivate := queryOf [("id", "w2"), ("customer", "bob"), ("visibility", "private")]

/-- Alice's saved payment method. -/
def aliceCard := queryOf [("id", "m1"), ("customer", "alice")]

/-- The payment for Alice's paid order. -/
def alicePayment := queryOf [("id", "y1"), ("customer", "alice"), ("order", "o2")]

/-- The payment for Bob's paid order. -/
def bobPayment := queryOf [("id", "y2"), ("customer", "bob"), ("order", "o5")]

/-- An order with its id, customer, state and email. -/
def order (id customer status email : Value) : Query :=
  queryOf [("id", id), ("customer", customer), ("status", status), ("email", email),
    ("total", "50")]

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

/-- A guest order Sue placed with her verified email. -/
def sueGuestOrder :=
  queryOf [("id", "o30"), ("session", "s9"), ("status", "delivered"),
    ("email", "sue@example.com")]

/-- A guest order placed in the session `s3`, whose token the guest holds. -/
def guestOrder :=
  queryOf [("id", "o7"), ("session", "s3"), ("status", "pending"),
    ("email", "guest@example.com")]

/-- Another guest order, placed with another email. -/
def otherGuestOrder :=
  queryOf [("id", "o8"), ("session", "s4"), ("status", "pending"),
    ("email", "other@example.com")]

/-- A guest order placed with Alice's email before she had an account. -/
def aliceGuestOrder :=
  queryOf [("id", "o9"), ("session", "s5"), ("status", "delivered"),
    ("email", "alice@example.com")]

/-- The guest's delivered order, whose token they hold. -/
def guestDelivered :=
  queryOf [("id", "o16"), ("session", "s3"), ("status", "delivered"),
    ("email", "guest@example.com")]

/-- A new order the visitor places as a guest. -/
def newGuestOrder := queryOf [("id", "o10"), ("session", "s1"), ("status", "pending")]

/-- A new order in the visitor's session that names Bob as its customer. -/
def guestOrderForBob :=
  queryOf [("id", "o20"), ("session", "s1"), ("status", "pending"), ("customer", "bob")]

/-- A public coupon. -/
def publicCoupon := queryOf [("id", "q1"), ("audience", "public")]

/-- A coupon tied to Alice. -/
def aliceCoupon := queryOf [("id", "q2"), ("customer", "alice")]

/-- A coupon tied to Bob. -/
def bobCoupon := queryOf [("id", "q3"), ("customer", "bob")]

/-- The stock of the shirt. -/
def shirtStock := queryOf [("id", "t1"), ("product", "p1")]

/-- A return, with its id, author, the order and that order's customer, email and
state as stored, and its own state. -/
def returnOf (id customer order orderCustomer orderEmail orderStatus status : Value) :
    Query :=
  queryOf [("id", id), ("customer", customer), ("order", order),
    ("order_customer", orderCustomer), ("order_email", orderEmail),
    ("order_status", orderStatus), ("status", status)]

/-- A return of a guest order, with its id, the order and that order's email and state
as stored. It names no customer. -/
def guestReturnOf (id order orderEmail orderStatus : Value) : Query :=
  queryOf [("id", id), ("order", order), ("order_email", orderEmail),
    ("order_status", orderStatus), ("status", "requested")]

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

/-- The guest's return of their delivered order. -/
def guestReturn := guestReturnOf "u6" "o16" "guest@example.com" "delivered"

/-- A return the guest would open of their pending order. -/
def guestEarlyReturn := guestReturnOf "u8" "o7" "guest@example.com" "pending"

/-- A return the guest would open of another guest's delivered order. -/
def otherGuestReturn := guestReturnOf "u10" "o8" "other@example.com" "delivered"

/-- A review with its id, author, product and state. -/
def review (id customer product status : Value) : Query :=
  queryOf [("id", id), ("customer", customer), ("product", product), ("status", status)]

/-- A pending order as support sees it while acting for a customer: with the state of
their account, stored on their customer record, passed with it. -/
def assisted (id customer accountStatus : Value) : Query :=
  queryOf [("id", id), ("customer", customer), ("status", "pending"), ("total", "50"),
    ("customer_status", accountStatus)]

/-! ## The world: staff entities -/

/-- Sam's staff account. -/
def samAccount := queryOf [("id", "sam")]

/-- A role grant, with its id, the member of staff and the role. -/
def roleGrant (id staff role : Value) : Query :=
  queryOf [("id", id), ("staff", staff), ("role", role)]

/-- The shop's settings. -/
def settings := queryOf [("id", "shop")]

/-- An entry of the audit log. -/
def auditEntry := queryOf [("id", "e1")]

/-! ## Accounts and the shop -/

/-! ### Rule 1: A disabled account is refused everything, whatever it holds (Covered) -/

example : (policyOf alice).AllowsOperation (context "load" "address") alice.query
    (.load aliceAddress) := by decide
example : ¬ (policyOf aliceDisabled).AllowsOperation (context "load" "address")
    aliceDisabled.query (.load aliceAddress) := by decide
example : ¬ (policyOf aliceDisabled).AllowsOperation (context "load" "product")
    aliceDisabled.query (.load shirt) := by decide
example : ¬ (policyOf aliceDisabled).Allows (exportOf "alice" aliceDisabled) := by decide

/-- A pattern of the actor's state, written in a query, matches it. -/
theorem matches_disabled {query : Query} (hdisabled : query "actor_status" = some "disabled") :
    Matches [("actor_status", "disabled")] query :=
  (matches_single_iff (by decide)).mpr hdisabled

/--
**No disabled account is allowed anything**, for every actor and every query.
The exclusion is around the whole policy, so no record, role or consent
reaches past it.
-/
theorem policyOf_refuses_disabled (actor : Actor) {query : Query}
    (hdisabled : query "actor_status" = some "disabled") : ¬ (policyOf actor).Allows query :=
  Policy.not_allows_excluding_of_permits
    ⟨_, List.mem_cons_self, matches_disabled hdisabled⟩

/-! ### Rule 2: While the shop is closed for maintenance, only staff reach it (Covered) -/

example : (policyOf visitor).AllowsOperation (context "load" "product") visitor.query
    (.load shirt) := by decide
example : ¬ (policyOf visitor).AllowsOperation (closed "load" "product") visitor.query
    (.load shirt) := by decide
example : ¬ (policyOf alice).AllowsOperation (closed "load" "address") alice.query
    (.load aliceAddress) := by decide
example : (policyOf carl).AllowsOperation (closed "load" "product") carl.query
    (.load draftShirt) := by decide

/-! ### Rule 3: A customer reads and changes their own records, and nobody else's (Covered)

The records are addresses, saved payment methods, carts and wishlists. A
customer's own record cannot name a browser session, so that no customer
puts a record in a visitor's reach.
-/

example : (policyOf alice).AllowsOperation (context "load" "address") alice.query
    (.load aliceAddress) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "load" "address") alice.query
    (.load bobAddress) := by decide
-- An update cannot hand an address to someone else: the written address is not hers.
example : ¬ (policyOf alice).AllowsOperation (context "update" "address") alice.query
    (.update aliceAddress aliceAddressGiven) := by decide
-- A cart of hers that names the visitor's session is refused.
example : ¬ (policyOf alice).AllowsOperation (context "create" "cart") alice.query
    (.create aliceCartInSession) := by decide

/-! ### Rule 4: A customer changes their profile, but not its email or staff mark (Covered)

The verified email, and whether the account is a member of staff's, are
written into the grant from the account record. The grant is checked on
the stored and the written profile, so both must hold them. The email is
changed by verifying a new address, outside the rule.
-/

example : (policyOf alice).AllowsOperation (context "update" "profile") alice.query
    (.update aliceProfile aliceProfileRenamed) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "update" "profile") alice.query
    (.update aliceProfile aliceProfileBobEmail) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "update" "profile") alice.query
    (.update aliceProfile aliceProfileStaff) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "update" "profile") alice.query
    (.update bobProfile bobProfile) := by decide

/-! ### Rule 5: A customer exports and erases their own data (Covered) -/

example : (policyOf alice).Allows (exportOf "alice" alice) := by decide
example : ¬ (policyOf alice).Allows (exportOf "bob" alice) := by decide
example : (policyOf alice).AllowsEntity (context "erase" "profile") alice.query
    aliceProfile := by decide
example : ¬ (policyOf alice).AllowsEntity (context "erase" "profile") alice.query
    bobProfile := by decide

/-! ### Rule 6: Support staff and admins disable and enable a customer's account (Covered) -/

example : (policyOf sue).AllowsEntity (context "disable" "profile") sue.query
    bobProfile := by decide
example : (policyOf ada).AllowsEntity (context "enable" "profile") ada.query
    bobProfile := by decide
example : ¬ (policyOf carl).AllowsEntity (context "disable" "profile") carl.query
    bobProfile := by decide
example : ¬ (policyOf alice).AllowsEntity (context "disable" "profile") alice.query
    aliceProfile := by decide

/-! ### Rule 7: Only an admin disables or enables a staff account; none erases their own (Covered)

The profile stores `staff_account: yes` when it is the account of a member
of staff. Support's grant asks for `staff_account: no`, so a missing mark
refuses. The admin's grant asks for the fact of rule 51. The customer's
`erase` grant of rule 5 asks for `staff_account: no` as well, so a member of
staff does not take their own account away, and rule 51 is not passed by.
-/

example : (policyOf ada).AllowsEntity
    (context "disable" "profile" [("admin_remains", "yes")]) ada.query sueProfile := by
  decide
example : ¬ (policyOf sam).AllowsEntity (context "disable" "profile") sam.query
    adaProfile := by decide
example : ¬ (policyOf sam).AllowsEntity (context "disable" "profile") sam.query
    sueProfile := by decide
example : ¬ (policyOf sue).AllowsEntity (context "erase" "profile") sue.query
    sueProfile := by decide

/-! ### Rule 8: A visitor reads and changes the cart of their own browser session (Covered)

A record in a session cannot name a customer, so that no visitor puts a
record in a customer's reach.
-/

example : (policyOf visitor).AllowsOperation (context "update" "cart") visitor.query
    (.update sessionCart sessionCart) := by decide
example : ¬ (policyOf visitor).AllowsOperation (context "load" "cart") visitor.query
    (.load otherSessionCart) := by decide
example : ¬ (policyOf visitor).AllowsOperation (context "create" "cart") visitor.query
    (.create sessionCartForBob) := by decide

/-! ## The catalogue -/

/-! ### Rule 9: Anyone reads a published product or category, and an approved review (Covered) -/

example : (policyOf visitor).AllowsOperation (context "load" "category") visitor.query
    (.load shirts) := by decide
example : ¬ (policyOf visitor).AllowsOperation (context "load" "category") visitor.query
    (.load newCategory) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "load" "product") alice.query
    (.load draftShirt) := by decide
example : (policyOf visitor).AllowsOperation (context "load" "review") visitor.query
    (.load (review "r1" "bob" "p1" "approved")) := by decide
example : ¬ (policyOf visitor).AllowsOperation (context "load" "review") visitor.query
    (.load (review "r3" "bob" "p1" "pending")) := by decide

-- A list of products shows a visitor the published ones.
example : ids ((policyOf visitor).visible (context "load" "product") visitor.query
    [shirt, draftShirt, wine]) = ids [shirt, wine] := by decide

/-! ### Rule 10: Anyone reads a wishlist its owner has shared (Covered) -/

example : (policyOf visitor).AllowsOperation (context "load" "wishlist") visitor.query
    (.load bobShared) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "load" "wishlist") alice.query
    (.load bobPrivate) := by decide

/-! ### Rule 11: Catalogue staff manage products, categories, prices and coupons (Covered) -/

example : (policyOf carl).AllowsOperation (context "update" "product") carl.query
    (.update draftShirt shirt) := by decide
example : (policyOf carl).AllowsOperation (context "create" "coupon") carl.query
    (.create publicCoupon) := by decide
example : ¬ (policyOf sue).AllowsOperation (context "update" "product") sue.query
    (.update draftShirt shirt) := by decide

/-! ### Rule 12: Fulfilment staff change stock levels, and catalogue staff read them (Covered) -/

example : (policyOf fran).AllowsOperation (context "update" "stock") fran.query
    (.update shirtStock shirtStock) := by decide
example : (policyOf carl).AllowsOperation (context "load" "stock") carl.query
    (.load shirtStock) := by decide
example : ¬ (policyOf carl).AllowsOperation (context "update" "stock") carl.query
    (.update shirtStock shirtStock) := by decide

/-! ### Rule 13: A product restricted by age is sold only to a customer of age (Computed fact)

The computed fact is `of_age`: `yes` when the customer's date of birth, the
day's date and the product's `age_limit` put the customer at or over the
limit. The policy asks for `of_age: yes` on a restricted product. Working it
out compares two numbers, which no policy does
(`Policy.no_policy_orders_two_keys`, applied in `no_policy_checks_age`).
-/

example : (policyOf alice).AllowsEntity (context "add_to_cart" "product" [("of_age", "yes")])
    alice.query wine := by decide
example : ¬ (policyOf alice).AllowsEntity (context "add_to_cart" "product" [("of_age", "no")])
    alice.query wine := by decide
-- Without a customer account there is no date of birth, and nothing restricted is sold.
example : ¬ (policyOf visitor).AllowsEntity
    (context "add_to_cart" "product" [("of_age", "yes")]) visitor.query wine := by decide
example : (policyOf visitor).AllowsEntity (context "add_to_cart" "product") visitor.query
    shirt := by decide

/-- **No policy checks an age.** No policy allows exactly the queries in which the
age limit of the product is below the customer's age, both as stored numbers. -/
theorem no_policy_checks_age (write : Nat → Value)
    (hwrite : ∀ low high, write low = write high → low = high) :
    ¬ ∃ policy : Policy, ∀ low high : Nat,
        policy.Allows (queryOf [("age_limit", write low), ("age", write high)]) ↔
          low < high :=
  Policy.no_policy_orders_two_keys (by decide) write hwrite

/-! ## Coupons -/

/-- The context of redeeming a coupon that has uses left, overall and for this
customer, and is within its dates. -/
def redeeming :=
  context "redeem" "coupon" [("uses", "left"), ("dates", "valid"), ("customer_uses", "left")]

/-! ### Rule 14: Any customer redeems a public coupon, only its customer a tied one (Covered) -/

example : (policyOf alice).AllowsEntity redeeming alice.query publicCoupon := by decide
example : (policyOf alice).AllowsEntity redeeming alice.query aliceCoupon := by decide
example : ¬ (policyOf alice).AllowsEntity redeeming alice.query bobCoupon := by decide

/-! ### Rule 15: A guest redeems a public coupon at checkout (Covered) -/

example : (policyOf visitor).AllowsEntity redeeming visitor.query publicCoupon := by decide
example : ¬ (policyOf visitor).AllowsEntity redeeming visitor.query aliceCoupon := by decide

/-! ### Rule 16: A coupon is refused once its uses, by everyone, are used up (Computed fact)

The computed fact is `uses`: `left` while the coupon has been used fewer
times than its limit, and `used_up` after. Working it out counts the orders
that used the coupon and compares the count with the limit
(`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf alice).AllowsEntity redeeming alice.query publicCoupon := by decide
example : ¬ (policyOf alice).AllowsEntity
    (context "redeem" "coupon"
      [("uses", "used_up"), ("dates", "valid"), ("customer_uses", "left")])
    alice.query publicCoupon := by decide

/-! ### Rule 17: A customer is refused a coupon once they have used up their share (Computed fact)

The computed fact is `customer_uses`: `left` while this customer, or for a
guest this checkout's email, has used the coupon fewer times than its
limit for one customer, and `used_up` after. Working it out counts and
compares (`Policy.no_policy_orders_two_keys`). Where the limit is one use
for each customer, the record of that use would give an exclusion, and no
count would be needed.
-/

example : (policyOf alice).AllowsEntity redeeming alice.query aliceCoupon := by decide
example : ¬ (policyOf alice).AllowsEntity
    (context "redeem" "coupon"
      [("uses", "left"), ("dates", "valid"), ("customer_uses", "used_up")])
    alice.query aliceCoupon := by decide
example : ¬ (policyOf visitor).AllowsEntity
    (context "redeem" "coupon"
      [("uses", "left"), ("dates", "valid"), ("customer_uses", "used_up")])
    visitor.query publicCoupon := by decide

/-! ### Rule 18: A coupon is redeemed only between its start and end dates (Computed fact)

The computed fact is `dates`: `valid` when the day's date is within the
coupon's dates, `expired` or `early` when it is not. Working it out reads
the clock and puts times in order (`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf alice).AllowsEntity redeeming alice.query aliceCoupon := by decide
example : ¬ (policyOf alice).AllowsEntity
    (context "redeem" "coupon"
      [("uses", "left"), ("dates", "expired"), ("customer_uses", "left")])
    alice.query aliceCoupon := by decide

/-! ## Checkout and orders -/

/-! ### Rule 19: A visitor checks out as a guest, while guest checkout is on (Covered)

A guest order names no customer: the session's grants exclude any entity
with a `customer`.
-/

example : (policyOf visitor).AllowsOperation
    (context "create" "order" [("guest_checkout", "on")]) visitor.query
    (.create newGuestOrder) := by decide
example : ¬ (policyOf visitor).AllowsOperation
    (context "create" "order" [("guest_checkout", "off")]) visitor.query
    (.create newGuestOrder) := by decide
example : ¬ (policyOf visitor).AllowsOperation
    (context "create" "order" [("guest_checkout", "on")]) visitor.query
    (.create guestOrderForBob) := by decide

/-! ### Rule 20: A customer places an order for themselves, as pending (Covered) -/

example : (policyOf alice).AllowsOperation (context "create" "order") alice.query
    (.create alicePending) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "create" "order") alice.query
    (.create (order "o12" "bob" "pending" "bob@example.com")) := by decide
-- An order is not placed as paid: payment moves it there.
example : ¬ (policyOf alice).AllowsOperation (context "create" "order") alice.query
    (.create alicePaid) := by decide

/-! ### Rule 21: A customer reads their own orders, and a list shows them no other (Covered) -/

example : (policyOf alice).AllowsOperation (context "load" "order") alice.query
    (.load aliceShipped) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "load" "order") alice.query
    (.load bobPaid) := by decide
example : ids ((policyOf alice).visible (context "load" "order") alice.query
    [alicePending, bobPaid, aliceDelivered, otherGuestOrder]) =
    ids [alicePending, aliceDelivered] := by decide

/-! ### Rule 22: A customer reads their own payments (Covered) -/

example : (policyOf alice).AllowsOperation (context "load" "payment") alice.query
    (.load alicePayment) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "load" "payment") alice.query
    (.load bobPayment) := by decide

/-! ### Rule 23: A guest reaches the one order whose token they hold (Covered) -/

/-- The context of an action on an order by a token that is still valid. -/
def byToken (cmd : Value) : Query := context cmd "order" [("token_valid", "yes")]

example : (policyOf guest).AllowsOperation (byToken "load") guest.query
    (.load guestOrder) := by decide
example : ¬ (policyOf guest).AllowsOperation (byToken "load") guest.query
    (.load otherGuestOrder) := by decide

/-! ### Rule 24: A guest's order token stops working after a period (Computed fact)

The computed fact is `token_valid`: `yes` while the day's date is within
the period from when the token was issued, `no` after. Working it out reads
the clock and puts times in order (`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf guest).AllowsOperation (byToken "load") guest.query
    (.load guestOrder) := by decide
example : ¬ (policyOf guest).AllowsOperation
    (context "load" "order" [("token_valid", "no")]) guest.query (.load guestOrder) := by
  decide

/-! ### Rule 25: A guest finds their order by its number and email, to read it (Computed fact)

The guest holds no record: they type the order number and an email
address. The computed fact is `email_matches`: `yes` when the typed email
is the email of the order with that number. No policy relates the two
values (`Policy.no_policy_relates_two_keys`, applied in
`no_policy_finds_order_by_email`). With the fact given, the policy decides
the rest: the lookup only reads, reaches only guest orders, and is refused
in maintenance and to a disabled account.
-/

/-- **No policy matches a typed email with the order's.** -/
theorem no_policy_finds_order_by_email :
    ¬ ∃ policy : Policy, ∀ query : Query,
        policy.Allows query ↔
          ∃ value, query "given_email" = some value ∧ query "email" = some value :=
  Policy.no_policy_relates_two_keys (by decide)

/-- The context of a guest's lookup, with whether the typed email is the order's. -/
def lookup (cmd answer : Value) : Query :=
  context cmd "order" [("email_matches", answer)]

example : (policyOf visitor).AllowsEntity (lookup "load" "yes") visitor.query
    otherGuestOrder := by decide
example : ¬ (policyOf visitor).AllowsEntity (lookup "load" "no") visitor.query
    otherGuestOrder := by decide
example : ¬ (policyOf visitor).AllowsEntity (lookup "cancel" "yes") visitor.query
    otherGuestOrder := by decide
example : ¬ (policyOf visitor).AllowsEntity (lookup "load" "yes") visitor.query
    bobPaid := by decide
example : ¬ (policyOf visitor).AllowsEntity (closed "load" "order" [("email_matches", "yes")])
    visitor.query otherGuestOrder := by decide

/-! ### Rule 26: A customer reads the guest orders placed with their verified email (Covered)

The grant on `email` excludes any order with a `customer`, so it reaches
guest orders only.
-/

example : (policyOf alice).AllowsOperation (context "load" "order") alice.query
    (.load aliceGuestOrder) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "load" "order") alice.query
    (.load otherGuestOrder) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "load" "order") alice.query
    (.load bobOrderAliceEmail) := by decide

/-! ### Rule 27: A customer, or a guest by token, cancels an order before it ships (Covered) -/

example : (policyOf alice).AllowsEntity (context "cancel" "order") alice.query
    alicePaid := by decide
example : ¬ (policyOf alice).AllowsEntity (context "cancel" "order") alice.query
    aliceShipped := by decide
example : ¬ (policyOf alice).AllowsEntity (context "cancel" "order") alice.query
    bobPaid := by decide
example : (policyOf guest).AllowsEntity (byToken "cancel") guest.query guestOrder := by
  decide
example : ¬ (policyOf guest).AllowsEntity (byToken "cancel") guest.query
    otherGuestOrder := by decide

/-! ### Rule 28: Support staff cancel a customer's order before it ships (Covered) -/

example : (policyOf sue).AllowsEntity (context "cancel" "order") sue.query bobPaid := by
  decide
example : ¬ (policyOf sue).AllowsEntity (context "cancel" "order") sue.query
    aliceShipped := by decide
example : ¬ (policyOf fran).AllowsEntity (context "cancel" "order") fran.query bobPaid := by
  decide

/-! ### Rule 29: A customer changes the delivery of their own order before it ships (Covered)

The update carries the fact of rule 30, `changes: delivery`. What this
rule adds is the state: the stored order and the written order must both
be pending or paid.
-/

/-- The context of an update that changes only delivery details. -/
def deliveryChange := context "update" "order" [("changes", "delivery")]

/-- Alice's pending order with a new delivery note. -/
def alicePendingNoted :=
  queryOf [("id", "o1"), ("customer", "alice"), ("status", "pending"),
    ("email", "alice@example.com"), ("total", "50"), ("note", "leave at door")]

/-- Alice's shipped order with a new delivery note. -/
def aliceShippedNoted :=
  queryOf [("id", "o3"), ("customer", "alice"), ("status", "shipped"),
    ("email", "alice@example.com"), ("total", "50"), ("note", "leave at door")]

example : (policyOf alice).AllowsOperation deliveryChange alice.query
    (.update alicePending alicePendingNoted) := by decide
example : ¬ (policyOf alice).AllowsOperation deliveryChange alice.query
    (.update aliceShipped aliceShippedNoted) := by decide

/-! ### Rule 30: A customer's update of an order changes no total, price or state (Computed fact)

The computed fact is `changes`: `delivery` when the written order differs
from the stored one only in its delivery details, and another value, such
as `total`, when it does not. The rule checks the stored and the written
order each on its own, so it cannot hold a field to its value
(`Policy.AllowsOperation.update_mix`). The first case below shows the
policy cannot see the total: given the fact, a change of total passes, so
the working out is all in the fact.
-/

/-- Alice's pending order with its total changed. -/
def alicePendingCheap :=
  queryOf [("id", "o1"), ("customer", "alice"), ("status", "pending"),
    ("email", "alice@example.com"), ("total", "1")]

/-- Alice's pending order, written as paid. -/
def alicePendingMarkedPaid :=
  queryOf [("id", "o1"), ("customer", "alice"), ("status", "paid"),
    ("email", "alice@example.com"), ("total", "50")]

example : (policyOf alice).AllowsOperation deliveryChange alice.query
    (.update alicePending alicePendingCheap) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "update" "order" [("changes", "total")])
    alice.query (.update alicePending alicePendingCheap) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "update" "order" [("changes", "status")])
    alice.query (.update alicePending alicePendingMarkedPaid) := by decide

/--
**An update cannot hold the total.** Whatever policy lets Alice note her
pending order, and lets her write her order with a total of 1, lets her
write the noted order over with that total, for the same context.
-/
theorem update_cannot_hold_total {policy : Policy} {context : Query}
    (hnote : policy.AllowsOperation context alice.query
      (.update alicePending alicePendingNoted))
    (hcheap : policy.AllowsOperation context alice.query
      (.update alicePendingNoted alicePendingCheap)) :
    policy.AllowsOperation context alice.query (.update alicePending alicePendingCheap) :=
  hnote.update_mix hcheap

/-! ### Rule 31: Fulfilment staff read orders to ship, with their delivery address (Covered)

The delivery address is the order's own part, `part: delivery_address`, a
copy made when the order is placed. Fulfilment reads no address book.
-/

example : (policyOf fran).AllowsOperation (context "load" "order") fran.query
    (.load alicePaid) := by decide
example : (policyOf fran).AllowsOperation
    (context "load" "order" [("part", "delivery_address")]) fran.query
    (.load aliceShipped) := by decide
example : ¬ (policyOf fran).AllowsOperation
    (context "load" "order" [("part", "delivery_address")]) fran.query
    (.load alicePending) := by decide
example : ¬ (policyOf fran).AllowsOperation (context "load" "address") fran.query
    (.load bobAddress) := by decide

/-! ### Rule 32: Fulfilment staff ship a paid order, and mark a shipped order delivered (Covered) -/

example : (policyOf fran).AllowsEntity (context "ship" "order") fran.query alicePaid := by
  decide
example : ¬ (policyOf fran).AllowsEntity (context "ship" "order") fran.query alicePending := by
  decide
example : (policyOf fran).AllowsEntity (context "deliver" "order") fran.query
    aliceShipped := by decide
example : ¬ (policyOf fran).AllowsEntity (context "deliver" "order") fran.query
    aliceCancelled := by decide
example : ¬ (policyOf sue).AllowsEntity (context "ship" "order") sue.query alicePaid := by
  decide

/-! ### Rule 33: Support staff read any customer's records, orders and payments (Covered) -/

example : (policyOf sue).AllowsOperation (context "load" "payment") sue.query
    (.load alicePayment) := by decide
example : (policyOf sue).AllowsOperation (context "load" "profile") sue.query
    (.load bobProfile) := by decide
example : ¬ (policyOf fran).AllowsOperation (context "load" "payment") fran.query
    (.load alicePayment) := by decide

/-! ### Rule 34: Staff read the staff part of an order, and no customer or guest does (Covered)

The staff part, `part: internal`, holds notes and the fraud check. The
shopper part excludes it, so no record a customer or a guest holds, and
no consent, reaches it.
-/

/-- The context of reading the staff part of an order. -/
def internalPart (actorFacts : List (Key × Value) := []) : Query :=
  context "load" "order" (([("part", "internal")] : List (Key × Value)) ++ actorFacts)

example : (policyOf sue).AllowsOperation (internalPart) sue.query (.load alicePaid) := by
  decide
example : ¬ (policyOf alice).AllowsOperation (internalPart) alice.query
    (.load alicePaid) := by decide
example : ¬ (policyOf guest).AllowsOperation (internalPart [("token_valid", "yes")])
    guest.query (.load guestOrder) := by decide
example : (policyOf guest).AllowsOperation (byToken "load") guest.query
    (.load guestOrder) := by decide

/-! ### Rule 35: No staff role, the admin's included, gives a customer's card details (Covered)

The exclusion is around the staff part, so it holds whatever roles are
held (`staffPolicy_refuses_card`). A member of staff who shops reads the
card details of their own payment method as any customer does, through
their account record, and nobody else's.
-/

example : ¬ (policyOf sue).AllowsOperation (context "load" "payment" [("part", "card")])
    sue.query (.load alicePayment) := by decide
example : (policyOf alice).AllowsOperation
    (context "load" "payment_method" [("part", "card")]) alice.query (.load aliceCard) := by
  decide
example : (policyOf sue).AllowsOperation
    (context "load" "payment_method" [("part", "card")]) sue.query
    (.load (queryOf [("id", "m7"), ("customer", "sue")])) := by decide
example : ¬ (policyOf ada).AllowsOperation
    (context "load" "payment_method" [("part", "card")]) ada.query (.load aliceCard) := by
  decide
example : (policyOf ada).AllowsOperation (context "load" "payment_method") ada.query
    (.load aliceCard) := by decide

/-- A pattern of the part, written in a query, matches it. -/
theorem matches_card {query : Query} (hcard : query "part" = some "card") :
    Matches [("part", "card")] query :=
  (matches_single_iff (by decide)).mpr hcard

/-- **No staff role reads card details**, whatever roles are held. -/
theorem staffPolicy_refuses_card (records : List Record) {query : Query}
    (hcard : query "part" = some "card") : ¬ (staffPolicy records).Allows query :=
  Policy.not_allows_excluding_of_permits ⟨_, List.mem_cons_self, matches_card hcard⟩

/-! ### Rule 36: Support staff refund an order that is paid or delivered (Covered) -/

/-- The context of a refund below the limit for support. -/
def smallRefund := context "refund" "order" [("refund_size", "small")]

example : (policyOf sue).AllowsEntity smallRefund sue.query aliceDelivered := by decide
example : ¬ (policyOf sue).AllowsEntity smallRefund sue.query aliceCancelled := by decide
example : ¬ (policyOf sue).AllowsEntity smallRefund sue.query alicePending := by decide
example : ¬ (policyOf fran).AllowsEntity smallRefund fran.query aliceDelivered := by decide

/-! ### Rule 37: A refund above the limit for support needs an admin (Computed fact)

The computed fact is `refund_size`: `small` when the amount of the refund
is at or below the shop's limit for support, `large` above it. Working it
out puts two amounts in order (`Policy.no_policy_orders_two_keys`). The
support grant asks for `small`, so a missing fact refuses. The admin grant
does not ask.
-/

/-- The context of a refund above the limit for support. -/
def largeRefund := context "refund" "order" [("refund_size", "large")]

example : (policyOf ada).AllowsEntity largeRefund ada.query aliceDelivered := by decide
example : ¬ (policyOf sue).AllowsEntity largeRefund sue.query aliceDelivered := by decide

/-! ## Returns -/

/-- The context of opening a return within the period. -/
def openingReturn := context "create" "return" [("return_window", "open")]

/-- The context of opening a return within the period, by a valid token. -/
def openingByToken :=
  context "create" "return" [("return_window", "open"), ("token_valid", "yes")]

/-! ### Rule 38: A customer opens a return, as requested, for their own delivered order (Covered)

The customer, the email and the state of the order are stored on the order
the return points to, and passed as stored, as `order_customer`,
`order_email` and `order_status`. The grant asks for the customer and the
state, so the customer the return names, which the customer writes,
decides nothing alone. A return is opened as `requested`. The context
carries the fact of rule 41.
-/

example : (policyOf alice).AllowsOperation openingReturn alice.query
    (.create aliceReturn) := by decide
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create aliceEarlyReturn) := by decide
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create aliceReturnOnBobs) := by decide
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create aliceReturnApproved) := by decide
example : ¬ (policyOf bob).AllowsOperation openingReturn bob.query
    (.create aliceReturn) := by decide

/-! ### Rule 39: A guest opens a return of their delivered order by its token (Covered) -/

example : (policyOf guest).AllowsOperation openingByToken guest.query
    (.create guestReturn) := by decide
example : ¬ (policyOf guest).AllowsOperation openingByToken guest.query
    (.create guestEarlyReturn) := by decide
example : ¬ (policyOf guest).AllowsOperation openingByToken guest.query
    (.create otherGuestReturn) := by decide

/-! ### Rule 40: An order has one open return at a time (Covered)

A customer's open return is a record they hold, and it takes away: it
gives an exclusion of opening a return of the same order. A limit of one
is not a count.
-/

example : (policyOf alice).AllowsOperation openingReturn alice.query
    (.create aliceReturn) := by decide
example : ¬ (policyOf alice).AllowsOperation openingReturn alice.query
    (.create aliceSecondReturn) := by decide

/-! ### Rule 41: A return is opened only within 30 days of delivery (Computed fact)

The computed fact is `return_window`: `open` when the day's date is within
30 days of the order's delivery, `closed` after. Working it out reads the
clock and puts times in order (`Policy.no_policy_orders_two_keys`).
-/

example : (policyOf alice).AllowsOperation openingReturn alice.query
    (.create aliceReturn) := by decide
example : ¬ (policyOf alice).AllowsOperation
    (context "create" "return" [("return_window", "closed")]) alice.query
    (.create aliceReturn) := by decide
example : ¬ (policyOf guest).AllowsOperation
    (context "create" "return" [("return_window", "closed"), ("token_valid", "yes")])
    guest.query (.create guestReturn) := by decide

/-! ### Rule 42: Support staff approve or reject a return that is requested (Covered) -/

example : (policyOf sue).AllowsEntity (context "approve" "return") sue.query
    aliceReturn := by decide
example : ¬ (policyOf sue).AllowsEntity (context "reject" "return") sue.query
    approvedReturn := by decide
example : ¬ (policyOf fran).AllowsEntity (context "approve" "return") fran.query
    aliceReturn := by decide

/-! ## Reviews -/

/-- The context of writing a review. -/
def writingReview := context "create" "review"

/-! ### Rule 43: A customer writes a review only of a product they have received (Covered)

A purchase record is kept for each product of a delivered order. It is a
record the customer holds, and names the product.
-/

example : (policyOf alice).AllowsOperation writingReview alice.query
    (.create (review "r2" "alice" "p1" "pending")) := by decide
example : ¬ (policyOf alice).AllowsOperation writingReview alice.query
    (.create (review "r4" "alice" "p3" "pending")) := by decide
example : ¬ (policyOf bob).AllowsOperation writingReview bob.query
    (.create (review "r5" "bob" "p1" "pending")) := by decide

/-! ### Rule 44: A customer writes one review of a product, and no more (Covered)

A review the customer has written is a record they hold, and it takes
away: it gives an exclusion of writing a review of the same product. A
limit of one is not a count. Alice has received `p1` and `p4`, and has
reviewed `p4`.
-/

example : (policyOf alice).AllowsOperation writingReview alice.query
    (.create (review "r2" "alice" "p1" "pending")) := by decide
example : ¬ (policyOf alice).AllowsOperation writingReview alice.query
    (.create (review "r7" "alice" "p4" "pending")) := by decide

/-! ### Rule 45: A customer edits their own waiting review, not its state or product (Covered)

The review record gives the editing of that one review, with its id and
its product written in, on both sides. So an edit cannot approve the
review, nor make it a review of another product, even one the customer has
received. The purchase record gives the writing only. Alice's review of
`p4` is `r8`.
-/

example : (policyOf alice).AllowsOperation (context "update" "review") alice.query
    (.update (review "r8" "alice" "p4" "pending") (review "r8" "alice" "p4" "pending")) := by
  decide
example : ¬ (policyOf alice).AllowsOperation (context "update" "review") alice.query
    (.update (review "r8" "alice" "p4" "pending") (review "r8" "alice" "p4" "approved")) := by
  decide
example : ¬ (policyOf alice).AllowsOperation (context "update" "review") alice.query
    (.update (review "r8" "alice" "p4" "approved") (review "r8" "alice" "p4" "pending")) := by
  decide
example : ¬ (policyOf alice).AllowsOperation (context "update" "review") alice.query
    (.update (review "r8" "alice" "p4" "pending") (review "r8" "alice" "p1" "pending")) := by
  decide
example : ¬ (policyOf alice).AllowsOperation (context "update" "review") alice.query
    (.update (review "r2" "alice" "p1" "pending") (review "r2" "alice" "p4" "pending")) := by
  decide

/-! ### Rule 46: A customer removes their own review (Covered) -/

example : (policyOf alice).AllowsOperation (context "remove" "review") alice.query
    (.remove (review "r6" "alice" "p1" "approved")) := by decide
example : ¬ (policyOf alice).AllowsOperation (context "remove" "review") alice.query
    (.remove (review "r1" "bob" "p1" "approved")) := by decide

/-! ### Rule 47: Catalogue staff approve or reject a review that waits (Covered) -/

example : (policyOf carl).AllowsEntity (context "approve" "review") carl.query
    (review "r2" "alice" "p1" "pending") := by decide
example : ¬ (policyOf carl).AllowsEntity (context "approve" "review") carl.query
    (review "r1" "bob" "p1" "approved") := by decide
example : ¬ (policyOf sue).AllowsEntity (context "approve" "review") sue.query
    (review "r2" "alice" "p1" "pending") := by decide

/-! ## Staff and the running of the shop -/

/-! ### Rule 48: An admin may do whatever any staff role may (Covered) -/

example : (policyOf ada).AllowsEntity (context "ship" "order") ada.query alicePaid := by
  decide
example : (policyOf ada).AllowsEntity (context "approve" "review") ada.query
    (review "r2" "alice" "p1" "pending") := by decide
example : ¬ (policyOf carl).AllowsEntity (context "ship" "order") carl.query alicePaid := by
  decide

/-! ### Rule 49: Only an admin manages staff accounts, role grants and settings (Covered) -/

/-- The context of a change to staff after which an admin remains. -/
def staffChange (cmd name : Value) : Query :=
  context cmd name [("admin_remains", "yes")]

example : (policyOf ada).AllowsOperation (context "create" "role_grant") ada.query
    (.create (roleGrant "g1" "sam" "support")) := by decide
example : (policyOf ada).AllowsOperation (staffChange "update" "staff") ada.query
    (.update samAccount samAccount) := by decide
example : (policyOf ada).AllowsOperation (context "update" "settings") ada.query
    (.update settings settings) := by decide
example : ¬ (policyOf sue).AllowsOperation (context "create" "role_grant") sue.query
    (.create (roleGrant "g1" "sam" "support")) := by decide
example : ¬ (policyOf carl).AllowsOperation (context "update" "settings") carl.query
    (.update settings settings) := by decide

/-! ### Rule 50: No member of staff changes a role grant of their own (Covered) -/

example : (policyOf ada).AllowsOperation (staffChange "remove" "role_grant") ada.query
    (.remove (roleGrant "g2" "ana" "admin")) := by decide
example : ¬ (policyOf ada).AllowsOperation (staffChange "remove" "role_grant") ada.query
    (.remove (roleGrant "g3" "ada" "admin")) := by decide
example : ¬ (policyOf ada).AllowsOperation (context "create" "role_grant") ada.query
    (.create (roleGrant "g4" "ada" "support")) := by decide

/-- The exclusion of an actor's own role grants, in a query that names them, matches it. -/
theorem matches_own_role {id : Value} {query : Query}
    (hname : query "name" = some "role_grant") (hstaff : query "staff" = some id) :
    Matches [("name", "role_grant"), ("staff", id)] query := by
  intro pair hpair
  rcases List.mem_cons.mp hpair with rfl | hpair
  · exact ⟨_, hname, .inr rfl⟩
  · rcases List.mem_singleton.mp hpair with rfl
    exact ⟨_, hstaff, .inr rfl⟩

/-- **No actor changes a role grant of their own**, whatever records they hold. -/
theorem policyOf_refuses_own_role (actor : Actor) {query : Query}
    (hname : query "name" = some "role_grant") (hstaff : query "staff" = some actor.id) :
    ¬ (policyOf actor).Allows query :=
  Policy.not_allows_excluding_of_permits
    ⟨_, by simp [everywhere], matches_own_role hname hstaff⟩

/-! ### Rule 51: An admin is taken away only while another admin remains (Computed fact)

The computed fact is `admin_remains`: `yes` when, after the change, at
least one account that is active and holds the admin role remains, and
`no` when none would. Working it out counts the admins, and a policy tests
one stored value at a time. The admin's grants to remove a role grant, to
change or remove a staff account, and to disable or enable the account of
a member of staff, ask for `admin_remains: yes`.

Only an admin acts on a staff account or a role grant (rules 7 and 49),
and none on a role grant of their own (rule 50). So when an admin acts on
another person, the acting admin remains, and the fact is always `yes`.
The count matters only when an admin changes, disables or removes their
own staff account. A shop that forbids acting on one's own staff account
needs no count: an exclusion naming the actor says it.
-/

example : (policyOf ada).AllowsOperation (staffChange "remove" "role_grant") ada.query
    (.remove (roleGrant "g2" "ana" "admin")) := by decide
-- Ada removing her own staff account turns on the count.
example : (policyOf ada).AllowsOperation (staffChange "remove" "staff") ada.query
    (.remove (queryOf [("id", "ada")])) := by decide
example : ¬ (policyOf ada).AllowsOperation
    (context "remove" "staff" [("admin_remains", "no")]) ada.query
    (.remove (queryOf [("id", "ada")])) := by decide

/-! ### Rule 52: No member of staff decides their own case as a customer (Covered)

For each customer account the actor holds, the staff part excludes: a
refund of its orders, by the account or by the verified email of a guest
order; a decision on its returns, the same; a decision on its reviews; and
making or changing a coupon tied to it. The account is a record of the
actor's own, so the exclusion names it.
-/

example : (policyOf sue).AllowsEntity smallRefund sue.query aliceDelivered := by decide
example : ¬ (policyOf sue).AllowsEntity smallRefund sue.query sueDelivered := by decide
example : ¬ (policyOf sue).AllowsEntity smallRefund sue.query sueGuestOrder := by decide
example : (policyOf sue).AllowsEntity (context "approve" "return") sue.query
    aliceReturn := by decide
example : ¬ (policyOf sue).AllowsEntity (context "approve" "return") sue.query
    sueReturn := by decide
example : ¬ (policyOf sue).AllowsEntity (context "reject" "return") sue.query
    sueGuestReturn := by decide
example : ¬ (policyOf carl).AllowsEntity (context "approve" "review") carl.query
    (review "r9" "carl" "p1" "pending") := by decide
example : ¬ (policyOf carl).AllowsOperation (context "create" "coupon") carl.query
    (.create (queryOf [("id", "q9"), ("customer", "carl")])) := by decide
example : (policyOf carl).AllowsOperation (context "create" "coupon") carl.query
    (.create aliceCoupon) := by decide

/-! ### Rule 53: An admin views every report, and catalogue staff the product report (Covered) -/

/-- The message that asks for a report. -/
def report (name : Value) (actor : Actor) : Query :=
  message [("sys", "report"), ("cmd", "view"), ("report", name)] actor

example : (policyOf ada).Allows (report "sales" ada) := by decide
example : (policyOf carl).Allows (report "products" carl) := by decide
example : ¬ (policyOf carl).Allows (report "sales" carl) := by decide
example : ¬ (policyOf sue).Allows (report "products" sue) := by decide

/-! ### Rule 54: An admin reads the audit log, and no one changes it (Covered) -/

example : (policyOf ada).AllowsOperation (context "load" "audit") ada.query
    (.load auditEntry) := by decide
example : ¬ (policyOf ada).AllowsOperation (context "remove" "audit") ada.query
    (.remove auditEntry) := by decide
example : ¬ (policyOf carl).AllowsOperation (context "load" "audit") carl.query
    (.load auditEntry) := by decide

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

/-- **No actor writes to the audit log**: not to create, change or remove an entry. -/
theorem policyOf_refuses_audit_write (actor : Actor) {cmd : Value} {query : Query}
    (hcmd : cmd = "create" ∨ cmd = "update" ∨ cmd = "remove")
    (hsys : query "sys" = some "entity") (hcmdQuery : query "cmd" = some cmd)
    (hname : query "name" = some "audit") : ¬ (policyOf actor).Allows query := by
  refine Policy.not_allows_excluding_of_permits
    ⟨onEntity cmd "audit" [], ?_, matches_audit hsys hcmdQuery hname⟩
  rcases hcmd with rfl | rfl | rfl <;> simp [everywhere]

/-! ### Rule 55: Support acts for a customer who allowed it, within both reaches (Covered)

The entity carries the state of the customer's account, stored on the
customer record it points to, as `customer_status`, for rule 56.
-/

example : (policyOf sam).AllowsOperation (context "create" "order") sam.query
    (.create (assisted "o1" "alice" "active")) := by decide
-- The customer may erase her account, but assisting does not reach it.
example : ¬ (policyOf sam).AllowsEntity (context "erase" "profile") sam.query
    aliceProfile := by decide
-- Assisting reaches orders, but only the customer's own.
example : ¬ (policyOf sam).AllowsOperation (context "create" "order") sam.query
    (.create (assisted "o12" "bob" "active")) := by decide
-- Without the customer's consent, support places no order for her.
example : ¬ (policyOf sue).AllowsOperation (context "create" "order") sue.query
    (.create (assisted "o1" "alice" "active")) := by decide

/-! ### Rule 56: Assisting a customer stops while that customer's account is disabled (Covered)

The assist table asks for `customer_status: active`, a fact stored on the
customer record the entity points to. A grant asks for the safe value, so
a missing fact refuses.
-/

example : (policyOf sam).AllowsOperation (context "create" "order") sam.query
    (.create (assisted "o1" "alice" "active")) := by decide
example : ¬ (policyOf sam).AllowsOperation (context "create" "order") sam.query
    (.create (assisted "o1" "alice" "disabled")) := by decide
example : ¬ (policyOf sam).AllowsOperation (context "create" "order") sam.query
    (.create alicePending) := by decide

end SenecaAccess.Coverage.Ecommerce
