# Coverage: an online shop

The permission model of a standard online shop that sells to consumers,
with visitors, guests, registered customers, staff and admins, is put as
56 rules and built with the access rule as it stands. 46 rules are
covered: 82%. With derived values, 56 of 56: 100%.

The classes, and what the application may do before the rule is asked,
are set out in [the method](README.md).

## Scope

In scope is who may do what in the shop: browsing the catalogue, carts,
checkout as a customer or a guest, orders and their states, payments,
refunds, returns, reviews, coupons, wishlists, customer accounts, staff
roles, the shop's settings, reports and the audit log.

The hard rules of a shop are taken as rules of access where they decide
whether one actor may do one thing to one entity:

- a guest reaching one order by the token emailed to them, while the
  token holds, or by its number and email (rules 23 to 25), and opening a
  return by the token (rule 39);
- cancelling or changing an order only before it ships (rules 27 to 29);
- a return only for the customer's own delivered order, opened as
  requested, one open return of an order at a time, and only within a
  period after delivery (rules 38 to 41);
- a review only of a product the customer received, and one review of
  each product (rules 43, 44);
- a refund above an amount needing a higher role (rule 37);
- parts of an entity: staff not reading customers' card details (rule
  35), and customers and guests not reading the staff part of an order
  (rule 34);
- a customer not changing the total, prices or state of their own order
  through an update (rule 30), nor the verified email of their profile,
  nor whether it is a staff account (rule 4);
- staff not changing their own role (rule 50), and not deciding their own
  case as a customer (rule 52);
- only an admin disabling the account of a member of staff (rule 7), and
  the last admin not taken away (rule 51);
- a disabled account refused everything (rule 1), and support no longer
  acting for a customer whose account is disabled (rule 56);
- a coupon tied to one customer, with a limit on its uses overall and for
  one customer, or with dates (rules 14 to 18): redeeming a coupon is an
  action on the coupon, so who may redeem it, and while it holds, is a
  rule of access;
- a product restricted by age (rule 13);
- a customer exporting or erasing their own data (rule 5).

Left out, as business rules or outside access:

- What an order costs: prices, totals, tax, shipping, and how discounts
  are reckoned and combined. The shop works out the total of an order
  when it is placed. Rule 30 is the part of this that is about access:
  that a customer's own update does not change it.
- Stock that must not fall below zero, and a refund that must not exceed
  what was paid. These are checks on amounts, not on who acts.
- Payment itself. The payment provider holds full card numbers, and a
  payment moves an order from `pending` to `paid` outside the rule.
- Signing in, passwords, verifying a new email address, checking the
  token a guest presents, and limits on how often a guest may try a
  lookup.
- What a screen shows, such as a masked card number, and what is sent by
  email, such as the token.
- What erasing an account keeps for the law, such as invoices, and what
  happens to a visitor's cart when they sign in.
- What a guest writes on their own order. Any visitor may place a guest
  order with any email, and the customer with that verified email then
  reads it (rule 26). It is the guest's order, and what it shows is what
  the guest wrote.

## Sources

The model is a kind of application, so the rules are the reading taken
of a standard online shop that sells to consumers.

- **Actors.** A visitor is anonymous and browses, in a browser session. A
  guest checks out without an account, and reaches their order afterwards
  by a token emailed to them, or by typing its number and their email. A
  customer has an account: a profile with a verified email, addresses,
  saved payment methods, carts, orders, payments, returns, a wishlist and
  reviews. Staff hold named roles: support answers customers, reads their
  records, cancels and refunds orders, decides returns, and disables
  customers' accounts; fulfilment ships orders and keeps stock; catalogue
  keeps products, categories, prices, coupons and reviews. An admin runs
  the shop, has the reach of every role, and alone acts on staff
  accounts. A member of staff may also shop with a customer account of
  their own, which is recorded as a staff account.
- **Orders** are `pending`, `paid`, `shipped`, `delivered`, `cancelled`
  or `refunded`. A customer places an order as `pending`. Payment makes it
  `paid`. Fulfilment ships it and records it as delivered. An order keeps a
  copy of its delivery address, made when it is placed, and a staff part
  with internal notes and the fraud check.
- **Products and categories** are `draft` or `published`. Reviews are
  `pending` until catalogue staff approve them. A customer writes one
  review of a product. Returns are `requested` until support approves or
  rejects them, and an order has one open return at a time.
- **Assisting a customer.** A member of support may act for a customer
  who has allowed it, as some shop platforms offer, and then does only
  what the customer could, within what assisting allows.
- **The limits** a shop sets are its own: the age on a product, the
  period for returns (here 30 days), how long a guest's token holds, the
  uses of a coupon, and the amount a member of support may refund.

## The facts

Each check is put as three queries: the message, the actor's record, and
the facts passed with the entity. The actor's query holds the keys of
the record named `actor` and nothing else. The third query holds the
fields of the entity that is checked, the named records the check needs,
each with the key that says it was passed, and the derived values. A
report, which has no stored entity, is checked with the records `shop`
and `order` alone as the third query, `order` with no fields.

No pattern of this model tests a fact about the request that the system
establishes. Signing in is outside the scope. A guest's token is checked
by the application, which gives the guest the token's record: the token
is a record the actor holds, and no pattern tests how the call was made.
`@actor.id` and `@actor.status` are fields of the record the actor acts
under, which is the account's, or for a visitor the session's: its id,
and its state, which is `anonymous` for a session. They stay under
`@actor.`, and the one pattern that tests either is the exclusion of a
disabled account. So the analysis takes the core to fill no system value,
and no policy names a `$` key.

How the call was made bears on an answer in one way all the same.
Whether it was made signed in to an account or from a visitor's session
decides whose policy is checked. Each is an actor with records of its
own, and the policy is built from those (`Actor`, `policyOf`), so a
visitor is held to what a session gives because the policy checked is
the session's.

| Key | Source | Means |
| --- | ------ | ----- |
| `sys` | message | `entity` for an action on an entity, `report` for a report |
| `cmd` | message | the operation (`load`, `create`, `update`, `remove`), or a named action: `cancel`, `ship`, `deliver`, `refund`, `redeem`, `add_to_cart`, `approve`, `reject`, `export`, `erase`, `disable`, `enable`; `view` for a report |
| `name` | message | the kind of entity |
| `part` | message | the part of the entity asked for: `card` for card details, `delivery_address` for an order's delivery address, `internal` for an order's staff part |
| `report` | message | in a message for a report, which report |
| `email` | message | the email a guest types to find their order |
| `@actor.id` | stored, the record `actor` | the account, or for a visitor the session |
| `@actor.status` | stored, the record `actor` | `active`, `disabled`, or `anonymous` for a visitor |
| `@shop.maintenance` | stored, the record `shop` | `true` while the shop is closed for maintenance |
| `@shop.guest_checkout` | stored, the record `shop` | `true` while guests may check out |
| `@order.customer` | stored, the record `order`, the order a return is for | the customer of that order; absent on a guest order |
| `@order.email` | stored, the record `order` | the email of that order |
| `@order.status` | stored, the record `order` | the state of that order |
| `@customer.status` | stored, the record `customer`, the customer whom a member of support acts for | the state of that customer's account |
| `@id` | stored, the entity | the entity's id |
| `@customer` | stored, the entity | the customer it belongs to, or a coupon is tied to; absent on a guest order and on what a session holds |
| `@session` | stored, the entity | the browser session a cart or guest order belongs to |
| `@status` | stored, the entity | its state: of a product, category, order, review or return |
| `@email` | stored, the entity | the email of a profile, which is the verified email, or the email an order was placed with |
| `@display` | stored, the entity | the name a profile shows |
| `@staff_account` | stored, the entity | of a profile: `true` when it is the account of a member of staff, else `false` |
| `@total` | stored, the entity | the total of an order, a number |
| `@note` | stored, the entity | a delivery note on an order |
| `@visibility` | stored, the entity | of a wishlist: `shared` or `private` |
| `@age_limit` | stored, the entity | of a product: the number `18`, or `0` for no limit |
| `@audience` | stored, the entity | of a coupon: `public` when any shopper may use it |
| `@product` | stored, the entity | the product a review or stock level is for |
| `@order` | stored, the entity | the order a payment or return is for |
| `@staff`, `@role` | stored, the entity | of a role grant: the member of staff and the role |
| `%of_age` | derived | `true` when the customer is at or over the product's age limit: from the date of birth on their account, the day's date and `@age_limit` |
| `%uses` | derived | `left` while a coupon has uses left overall, else `used_up`: from a count of the orders that used it and its limit |
| `%customer_uses` | derived | `left` while this customer, or this checkout's email, has uses of the coupon left, else `used_up`: from a count of their orders that used it and the limit for one customer |
| `%dates` | derived | `valid` while the day is within the coupon's dates, else `expired` or `early`: from the day's date and the coupon's dates |
| `%token_valid` | derived | `true` while a guest's token is within its period: from the day's date and when the token was issued |
| `%email_matches` | derived | `true` when the email a guest types is the order's: from the message's `email` and the order's `@email` |
| `%changes` | derived | `delivery` when an update changes delivery details and nothing else. Any other value says that it changes something more: the examples write `total` or `status`. A policy asks for `delivery` alone. Worked out from the stored order and the written one |
| `%refund_size` | derived | `small` at or below the limit for support, else `large`: from the amount of the refund and the shop's limit |
| `%return_window` | derived | `open` within 30 days of delivery, else `closed`: from the day's date and the order's delivery date |
| `%admin_remains` | derived | `true` when an active admin remains after the change: from a count of the active accounts that hold the admin role |
| `@actor.age` | stored, the record `actor`; in the theorem `no_policy_checks_age` only | the customer's age, which no policy puts in order with `@age_limit` |

The application passes four records under names of their own: `actor`
at every check; `shop` at every check; `order` at every check, with the
fields of the order a return is for, and with no fields where the entity
is not a return; and `customer` with every check of a customer's entity
by a member of support who acts for that customer. For each record passed
with the entity, the core writes the key that says it was passed, as
`@shop.: true` (`markRecord`), and the Lean writes that key with the
record. A yes or no is passed as the boolean `true` or `false`, and a
number as a number.

The names follow the grammar. The check tests every name the calling code
passes, on seven conditions (`WellNamed`), and the analysis meets them:
each field of the actor's record, of an entity and of each of these
records has a field name, each record is passed under a field name, no two
records are passed under one name, no record passed with the entity is
named `actor`, and each derived value's name is a name by the grammar.
Where a name breaks one of those conditions, the check gives no answer,
and an error that names the offending name (`Policy.check`). The check
does not test the names of the system values, which the core fills, and
the analysis takes the core to fill none. The Lean checks the seven
conditions for every name the analysis passes, taken together: the fields
of the actor's record, the fields of an entity, each record with its
fields, and the derived values. It shows the answer and the error on Sue's
own return.

Besides the actor's record, which is never left out, two records are
tested by exclusions: `shop` and `order`. A record that is not passed
counts as left out. A pair of an exclusion that tests one of its fields
counts as met, so the exclusion applies wherever the rest of its pattern
matches. So every check passes both records (`passedRecords`), and the
Lean checks that list against `Policy.excludedRecords` for the policy of
every actor. A field missing from a record that was passed is absent, and
a pair that tests it is not met. So each record is also passed with a
value for each field tested:

- **`actor`**, for `@actor.status`, at every check.
- **`shop`**, for `@shop.maintenance`, at every check. Not passed, it
  refuses the whole shopper part, as though the shop were closed, while
  staff still reach what their roles give. Passed with no fields, the
  exclusion does not apply. Every example in the Lean passes the record
  with both fields, apart from the cases of rules 2 and 19 that show
  these two.
- **`order`**, for `@order.customer` and `@order.email`, which the
  exclusions of rule 52 test. Every check passes it: with the order a
  return is for, and with no fields for any other entity. Not passed, the
  exclusions of rule 52 apply to every decision on a return by a member
  of staff who shops, their own or another's. Passed, its `email` is
  always given, and its `customer` whenever the order has one. Here the
  policy does not rest on the application alone: the grant of a decision
  on a return asks for `@order.email` with the star, so a return whose
  order is passed without its email is refused, whoever asks. A guest
  order has no customer, by design, and a return of it is caught by the
  email. What the policy cannot ask for is the `customer` of an order
  that has one, since a guest order rightly lacks it. So rule 52 rests on
  the application passing that field: an order placed from an account
  with an email that is not the actor's verified one, passed without its
  `customer`, escapes, as a case in the Lean shows.

The record `customer` is tested only by a grant, on the safe value
`active`, so a record left out refuses, and so does one passed without
the field.

Some exclusions test a field of the entity that an entity lacks by
design. The exclusion `@customer: *` keeps the session's grants, the
token's grants and the guest lookup off any entity that names a
customer, and does not apply to a guest order or a session's cart, which
have none. The exclusion `@session: *` keeps a customer's own records
off any record of a session. The application passes the entity's fields
as they are stored, so these rest on no field it might forget.

Two exclusions test a key of the message: `part: card` and
`part: internal`. The application serves card details, and the staff
part of an order, only to a message that names that part. A read that
names no part is served without them. It puts neither part in a list, in
an export, or in the answer to a message about another kind of entity.
The staff part is served only to a message with `name: order` as well,
since the exclusion asks for both keys.

## The policy of an actor

`policyOf` builds the policy from the records the actor holds. It never
looks at the entity being checked.

| Record | Gives |
| ------ | ----- |
| none | what anyone may: read products and categories with `@status: published`, reviews with `@status: approved` and wishlists with `@visibility: shared`; put a product with `@age_limit: 0` in a cart; read a guest order with `%email_matches: true`, none with a `@customer` |
| `session s` | the carts with `@session` `s`, placing an order with `@session` `s` and `@status: pending` while `@shop.guest_checkout: true`, and redeeming a coupon with `@audience: public`; none of it on an entity with a `@customer` |
| `account c e s` | the addresses, payment methods, carts and wishlists with `@customer` `c`, none of them with a `@session`; the profile with `@customer` `c`: reading and exporting it, erasing it with `@staff_account: false`, and updating it with `@email` `e` and `@staff_account` `s` held; reading orders, payments, returns and reviews, and removing reviews, with `@customer` `c`; placing an order with `@customer` `c` and `@status: pending`; updating an order with `@status` `pending` or `paid` and `%changes: delivery`; cancelling one with `@status` `pending` or `paid`; reading the guest orders with `@email` `e`, none with a `@customer`; redeeming a coupon with `@audience: public` or `@customer` `c`, with `%uses: left`, `%dates: valid` and `%customer_uses: left`; a product with `@age_limit: 18` and `%of_age: true`; a return with `@customer` `c`, `@order.customer` `c`, `@order.status: delivered`, `@status: requested` and `%return_window: open` |
| `purchase c p` | writing a review with `@customer` `c`, `@product` `p` and `@status: pending` |
| `review r c p` | editing review `r` of product `p` with `@status: pending`, on both sides; takes away: writing another review with `@customer` `c` and `@product` `p` |
| `openReturn o` | takes away: opening another return with `@order` `o`. A customer holds it by their account, and a guest by the token of the order, which the application follows to its open return |
| `orderToken o` | reading the order with `@id` `o`, cancelling it with `@status` `pending` or `paid`, and opening a return with `@order` `o`, `@order.status: delivered`, `@status: requested` and `%return_window: open`, each with `%token_valid: true`; none of it on an entity with a `@customer` |
| `role r` | the table of each role `r` includes: an admin includes all four |
| `Assist` | for a customer's consent, followed to that customer's records: what both the customer's records and the assist table allow (`Policy.both`); the assist table asks for `@customer.status: active` |

The role tables test `@status` for the states of orders, returns and
reviews, and `@staff_account` for the accounts support and an admin may
disable. A decision on a return also asks for `@order.email` with the
star, so that the record of the order must be passed with its email.
Support refunds with `%refund_size: small`. An admin's grants to change
or remove a staff account, to disable or enable a staff account, and to
remove a role grant ask for `%admin_remains: true`.

Where a grant must reach an entity that lacks a key, an exclusion with the
star asks for its absence: `@customer: *` for guest orders and session
records, and `@session: *` for a customer's own records.

The parts are put together in three layers:

- **The shopper part**: what anyone may and the records give, excluding
  `@shop.maintenance: true`, the staff part of an order
  (`name: order` with `part: internal`), and what the review and open
  return records take away.
- **The staff part**: the role tables, excluding `part: card`, and for
  each account the actor holds, the actor's own case: a refund of its
  orders, by `@customer` or by `@email`; a decision on its returns, by
  `@order.customer` or by `@order.email`; a decision on its reviews, by
  `@customer`; and a coupon with that `@customer`.
- **The assist part**: one `Policy.both` for each consent.

Around the whole, three exclusions: `@actor.status: disabled`, any
`create`, `update` or `remove` of the audit log, and a role grant whose
`@staff` is the actor's id. Theorems in the Lean show these hold for
every actor, message and entity (`policyOf_refuses_disabled`,
`policyOf_refuses_audit_write`, `policyOf_refuses_own_role`), and that no
staff role reads card details (`staffPolicy_refuses_card`). The Lean
proves that the policy of each actor of its world can be defined
(`Policy.Definable`).

The builder writes values from the actor's records into patterns: the ids
of customers, sessions, products, reviews and orders, and a customer's
verified email among them. None is the text `*`, which a pattern would
read as the star (`matches_star_iff`). Keeping it so is the application's
part: see
[Escaping the star](../../README.md#escaping-the-star).

## Rules

### Accounts and the shop

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 1 | A disabled account is refused everything, whatever it holds. | Covered | exclusion of `@actor.status: disabled` around the whole |
| 2 | While the shop is closed for maintenance, only staff reach it. | Covered | exclusion of `@shop.maintenance: true` around the shopper part |
| 3 | A customer reads and changes their own addresses, payment methods, carts and wishlists, and nobody else's. | Covered | grants with `@customer` written in, on both sides of an update; no `@session` |
| 4 | A customer changes their profile, but not its verified email, nor whether it is a staff account. | Covered | `update` grant with `@email` and `@staff_account` written in, on both sides |
| 5 | A customer exports and erases their own data. | Covered | `export` and `erase` actions on the profile with `@customer` written in; `erase` on `@staff_account: false` |
| 6 | Support staff and admins disable and enable a customer's account. | Covered | `disable` and `enable` in the support table, on `@staff_account: false` |
| 7 | Only an admin disables or enables the account of a member of staff, and no member of staff erases their own. | Covered | `disable` and `enable` on `@staff_account: true` in the admin table alone; the `erase` grant of rule 5 asks for `@staff_account: false` |
| 8 | A visitor reads and changes the cart of their own browser session. | Covered | session record: grants with `@session` written in; no `@customer` |

### The catalogue

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 9 | Anyone reads a published product or category, and an approved review. | Covered | grants for everyone on `@status: published` and `@status: approved` |
| 10 | Anyone reads a wishlist its owner has shared. | Covered | grant for everyone on `@visibility: shared` |
| 11 | Catalogue staff manage products, categories, prices and coupons, drafts included. | Covered | catalogue table |
| 12 | Fulfilment staff change stock levels, and catalogue staff read them. | Covered | fulfilment and catalogue tables |
| 13 | A product restricted by age is sold only to a customer of age. | Derived value | `%of_age`: date of birth against the clock and the limit |

### Coupons

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 14 | Any customer redeems a public coupon, and only its customer a coupon tied to one customer. | Covered | grants on `@audience: public`, and on `@customer` written in |
| 15 | A guest redeems a public coupon at checkout. | Covered | session grant on `@audience: public` |
| 16 | A coupon is refused once its uses, by everyone, are used up. | Derived value | `%uses`: a count against the limit |
| 17 | A customer is refused a coupon once they have used up their share of it. | Derived value | `%customer_uses`: a count against the limit for one customer |
| 18 | A coupon is redeemed only between its start and end dates. | Derived value | `%dates`: the clock against the dates |

Rule 17 needs a count because the limit for one customer is a number.
Where it is one use for each customer, the record of that use gives an
exclusion, as a review does in rule 44, and no count is needed.

### Checkout and orders

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 19 | A visitor checks out as a guest while guest checkout is on, and the order names no customer. | Covered | session grant asks for `@shop.guest_checkout: true`; exclusion of `@customer: *` |
| 20 | A customer places an order for themselves, as pending. | Covered | `create` grant on `@customer` written in and `@status: pending` |
| 21 | A customer reads their own orders, and a list shows them no other. | Covered | `load` grant on `@customer` written in; `Policy.visible`, which checks each order returned as the load of that order |
| 22 | A customer reads their own payments. | Covered | `load` grant on `@customer` written in |
| 23 | A guest reaches the one order whose token they hold. | Covered | token record: grant on the order's `@id` |
| 24 | A guest's order token stops working after a period. | Derived value | `%token_valid`: the clock against the token's period |
| 25 | A guest finds their order by its number and email, and may then read it. | Derived value | `%email_matches`: the typed `email` against the order's `@email` |
| 26 | A customer reads the guest orders placed with their verified email. | Covered | account record: grant on `@email` written in, excluding `@customer: *` |
| 27 | A customer, or a guest by their token, cancels an order only before it ships. | Covered | `cancel` grants on `@status: pending` and `@status: paid` |
| 28 | Support staff cancel a customer's order before it ships. | Covered | `cancel` in the support table on `pending` and `paid` |
| 29 | A customer changes the delivery details of their own order only before it ships. | Covered | `update` grants on `@status` `pending` and `paid`, both sides, with the derived value of rule 30 |
| 30 | A customer's update of their own order changes no total, price or state. | Derived value | `%changes`: which fields the update changes |
| 31 | Fulfilment staff read the orders to be shipped or delivered, with their delivery address. | Covered | fulfilment table on `@status` `paid` and `shipped`; the address is a part of the order |
| 32 | Fulfilment staff ship a paid order, and mark a shipped order delivered. | Covered | `ship` and `deliver` actions on the stored `@status` |
| 33 | Support staff read any customer's profile, addresses, carts, orders, payments and returns. | Covered | support table |
| 34 | Staff read the staff part of an order, and no customer or guest does. | Covered | exclusion of `part: internal` on orders around the shopper part |
| 35 | No staff role, the admin's included, gives the card details of a customer's payment or payment method. A member of staff who shops reads their own, as any customer does. | Covered | exclusion of `part: card` around the staff part |
| 36 | Support staff refund an order that is paid or delivered. | Covered | `refund` grants on `@status` `paid` and `delivered` |
| 37 | A refund above the limit for support needs an admin. | Derived value | `%refund_size`: the amount against the limit |

### Returns

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 38 | A customer opens a return, as requested, only for their own order once it is delivered. | Covered | grant on `@order.customer` and `@order.status: delivered`, from the record `order`, and `@status: requested` |
| 39 | A guest opens a return of their delivered order by its token. | Covered | token grant on `@order`, `@order.status: delivered` and `@status: requested`; no `@customer` |
| 40 | An order has one open return at a time. | Covered | open return record, held by the account or by the token of the order: exclusion of another return with that `@order` |
| 41 | A return is opened only within 30 days of delivery. | Derived value | `%return_window`: the clock against the delivery date |
| 42 | Support staff approve or reject a return that is requested. | Covered | `approve` and `reject` on `@status: requested`, with the record `order` asked for by `@order.email: *` |

### Reviews

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 43 | A customer writes a review only of a product they have received. | Covered | purchase record: grant on `@product` written in |
| 44 | A customer writes one review of a product, and no more. | Covered | review record: exclusion of another review of the product |
| 45 | A customer edits their own review while it waits, and cannot approve it or make it a review of another product. | Covered | review record: `update` grant with the review's `@id` and `@product` written in and `@status: pending`, both sides |
| 46 | A customer removes their own review. | Covered | `remove` grant on `@customer` written in |
| 47 | Catalogue staff approve or reject a review that waits. | Covered | catalogue table on `@status: pending` |

### Staff and the running of the shop

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 48 | An admin may do whatever any staff role may. | Covered | the admin role includes every role's table |
| 49 | Only an admin manages staff accounts, role grants and the shop's settings. | Covered | admin table |
| 50 | No member of staff grants, changes or removes a role of their own, an admin included. | Covered | exclusion of `@staff` written in around the whole |
| 51 | The admin role is taken from someone, or a staff account disabled or removed, only while another admin remains. | Derived value | `%admin_remains`: a count of admins, needed only for an admin's own account |
| 52 | No member of staff decides their own case as a customer: refunds, returns, reviews and coupons. | Covered | exclusions in the staff part, with the actor's own customer and email written in; for a return they test the record `order`, which the grant asks for |
| 53 | An admin views every report, and catalogue staff the product report. | Covered | report messages in the admin and catalogue tables |
| 54 | An admin reads the audit log, and no one, an admin included, changes it. | Covered | `load` in the admin table; exclusion of writes around the whole |
| 55 | A member of support acts for a customer who has allowed it, and then does only what both the customer and assisting allow. | Covered | consent record followed to the customer: `Policy.both` |
| 56 | Assisting a customer stops while that customer's account is disabled. | Covered | assist table asks for `@customer.status: active`, from the record `customer` |

Rule 51 keeps its count for one case. Only an admin acts on a staff
account or a role grant (rules 7 and 49), and none on a role grant of
their own (rule 50). So when an admin acts on another person, the acting
admin remains, and `%admin_remains` is always `true`. The count matters
only when an admin changes, disables or removes their own staff account.
A shop that forbids acting on one's own staff account needs no count: an
exclusion naming the actor says it, and the rule would be covered.

A rule is classed by its own condition, as ruled. Rule 29 asks of the
state of the order, and is covered, though its grant also asks for the
derived value of rule 30. Rule 42 is covered, though its grant also asks
for the order's email, for rule 52.

A list checks each entity it returns as the load of that entity. The
lists of rules 9 and 21 are each checked with the message that loads one
entity, `cmd: load` with the kind, and not with the message that asked
for the list (`Policy.visible`).

The Lean headings put some rules in fewer words. The numbers are the
same.

## Failings

**Order: a number or a time against another** (rules 13, 18, 24, 37,
41). The rule would have to say that an age is at or over a limit, that
the day is within a coupon's dates, a token's period or 30 days of
delivery, or that a refund is at or below an amount. No policy puts two
numbers in order (`Policy.no_policy_orders_two_keys`; for age,
`no_policy_checks_age`). The way round is a derived value: the
application works out `%of_age`, `%dates`, `%token_valid`,
`%return_window` or `%refund_size`, and the grant asks for the safe
value, so a missing value refuses.

**Counting** (rules 16, 17, 51). The rule would have to count the orders
that used a coupon, overall or by one customer, or the admins who would
remain. A record the actor holds can take away, so a limit of one is said
by an exclusion (rules 40, 44). A limit above one is a number, and a
policy writes no count. The way round is a derived value, `%uses`,
`%customer_uses` or `%admin_remains`.

**An update cannot hold a field** (rule 30). The rule would have to say
that the written order keeps the stored order's total, prices and state.
The stored and the written entity are checked each on its own
(`Policy.AllowsOperation.update_mix`, applied in
`update_cannot_hold_total`), and grants that allow both `pending` and
`paid` allow a move from one to the other. The way round is a derived
value, `%changes`, naming which fields the update changes. A move of
state is covered as a named action instead (rules 27, 28, 32, 36). Where
the value to hold is one the actor's own record gives, such as the
verified email of a profile or the product of a review, writing it into
the grant holds it (rules 4 and 45).

**A value the sender gives against a stored one** (rule 25). The rule
would have to say that the `email` the guest types in the message is the
order's `@email`. No policy relates two values
(`Policy.no_policy_relates_two_keys`, applied in
`no_policy_finds_order_by_email`). The way round is a derived value,
`%email_matches`. With it the policy decides the rest of the rule: the
lookup only reads, reaches only guest orders, and is refused while the
shop is closed.

No rule of this model needs a list. Each list the actor holds is a set
of records, each of which gives patterns that name its own value: the
products a customer has received, the reviews written, the open returns,
the order tokens, the roles and the consents. A consent names the member
of support it allows, and is a record that member holds: a listing that
names the actor is a record the actor holds, as ruled. No list is held
by an entity, so no rule needs a derived value for that reason.

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1 to 12, 14, 15, 19 to 23, 26 to 29, 31 to 36, 38 to 40, 42 to 50, 52 to 56 | 46 |
| Derived value | 13, 16, 17, 18, 24, 25, 30, 37, 41, 51 | 10 |
| Not covered | none | 0 |

46 of 56 rules are covered: 46 / 56 = 0.821, 82%. With derived values,
46 + 10 = 56 of 56: 100%.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.Ecommerce
```

The Lean is
[`SenecaAccess/Coverage/Ecommerce.lean`](../../SenecaAccess/Coverage/Ecommerce.lean).
