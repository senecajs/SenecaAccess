# Coverage: an online shop

The permission model of a standard online shop that sells to consumers,
with visitors, guests, registered customers, staff and admins, is put as
56 rules and built with the access rule as it stands. 46 rules are
covered: 82%. With computed facts, 56 of 56: 100%.

The classes, and what the application may do before the rule is asked,
are set out in [the method](README.md).

This analysis was made on [the earlier method](README.md#the-earlier-method),
before a key said which source it reads, and is to be redone. Until it is,
the keys of its facts have no marks, and what the method now calls a
derived value is called a computed fact here.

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
- parts of an entity: staff not reading customers' card details (rule 35), and
  customers and guests not reading the staff part of an order (rule 34);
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
- Signing in, passwords, verifying a new email address, and limits on how
  often a guest may try a lookup.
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
  customers' accounts; fulfilment ships orders and keeps stock; catalogue keeps
  products, categories, prices, coupons and reviews. An admin runs the
  shop, has the reach of every role, and alone acts on staff accounts. A
  member of staff may also shop with a customer account of their own,
  which is marked as a staff account.
- **Orders** are `pending`, `paid`, `shipped`, `delivered`, `cancelled`
  or `refunded`. A customer places an order as `pending`. Payment makes it
  `paid`. Fulfilment ships it and marks it delivered. An order keeps a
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

A message that is not about an entity, such as a report, is put as the
context, with the actor's facts and no entity.

| Key | From | Means |
| --- | ---- | ----- |
| `sys` | context | `entity` for an action on an entity, `account` or `report` for a message |
| `cmd` | context | the operation (`load`, `create`, `update`, `remove`), or a named action: `cancel`, `ship`, `deliver`, `refund`, `redeem`, `add_to_cart`, `approve`, `reject`, `erase`, `disable`, `enable`; `export` or `view` for a message |
| `name` | context | the kind of entity |
| `part` | context | the part of the entity asked for: `card` for card details, `delivery_address` for an order's delivery address, `internal` for an order's staff part |
| `maintenance` | context | the setting in force: `on` while the shop is closed for maintenance |
| `guest_checkout` | context | the setting in force: `on` while guests may check out |
| `account_id` | context | in a message to export data, whose data |
| `report` | context | in a message for a report, which report |
| `of_age` | context, computed | `yes` when the customer is at or over the product's age limit |
| `uses` | context, computed | `left` while a coupon has uses left overall, else `used_up` |
| `customer_uses` | context, computed | `left` while this customer, or this checkout's email, has uses of the coupon left, else `used_up` |
| `dates` | context, computed | `valid` while the day is within the coupon's dates |
| `token_valid` | context, computed | `yes` while a guest's token is within its period |
| `email_matches` | context, computed | `yes` when the email a guest types is the order's |
| `changes` | context, computed | `delivery` when an update changes only delivery details |
| `refund_size` | context, computed | `small` at or below the limit for support, else `large` |
| `return_window` | context, computed | `open` within 30 days of delivery, else `closed` |
| `admin_remains` | context, computed | `yes` when an active admin remains after the change |
| `given_email` | none: the theorem of rule 25 only | the email a guest types, which no policy relates to `email` |
| `age` | none: the theorem of rule 13 only | the customer's age, which no policy puts in order with `age_limit` |
| `actor` | actor | the account, or for a visitor the session |
| `actor_status` | actor | `active`, `disabled`, or `anonymous` for a visitor |
| `id` | entity | the entity's id |
| `customer` | entity | the customer it belongs to, or a coupon is tied to; absent on a guest order |
| `session` | entity | the browser session a cart or guest order belongs to |
| `status` | entity | its state: of a product, category, order, review or return |
| `email` | entity | the email of a profile, which is the verified email, or the email an order was placed with |
| `display` | entity | the name a profile shows |
| `staff_account` | entity | of a profile: `yes` when it is the account of a member of staff |
| `total` | entity | the total of an order |
| `note` | entity | a delivery note on an order |
| `visibility` | entity | of a wishlist: `shared` or `private` |
| `age_limit` | entity | of a product: `none` or `18` |
| `audience` | entity | of a coupon: `public` when any shopper may use it |
| `product` | entity | the product a review or stock level is for |
| `order` | entity | the order a payment or return is for |
| `order_customer` | the order a return points to | the customer of that order, as stored |
| `order_email` | the order a return points to | the email of that order, as stored |
| `order_status` | the order a return points to | the state of that order, as stored |
| `customer_status` | the customer record an entity points to | the state of that customer's account, as stored |
| `staff`, `role` | entity | of a role grant: the member of staff and the role |

## The policy of an actor

`policyOf` builds the policy from the records the actor holds. It never
looks at the entity being checked.

| Record | Gives |
| ------ | ----- |
| none | what anyone may: read published products and categories, approved reviews and shared wishlists; put a product with no age limit in a cart; read a guest order with `email_matches: yes` |
| `session s` | the cart of session `s`, placing a guest order in it while guest checkout is on, and redeeming a public coupon; none of it on an entity that names a customer |
| `account c e s` | customer `c`'s addresses, payment methods, carts and wishlists, none of them in a session; the profile, with the verified email `e` and the staff mark `s` held on update; exporting and erasing; orders, payments, returns, reviews and coupons of `c`; the guest orders placed with `e`; a product restricted by age with `of_age: yes`; updates of an order before it ships with `changes: delivery`; a return, as requested, of a delivered order of `c` with `return_window: open` |
| `purchase c p` | writing a review of product `p` |
| `review r c p` | editing review `r` of product `p` while it waits; takes away: writing another review of product `p` |
| `openReturn o` | takes away: opening another return of order `o` |
| `orderToken o` | reading order `o`, cancelling it before it ships, and opening a return of it once delivered, with `token_valid: yes`; none of it on an entity that names a customer |
| `role r` | the table of each role `r` includes: an admin includes all four |
| `Assist` | for a customer's consent, followed to that customer's records: what both the customer's records and the assist table allow (`Policy.both`); the assist table asks for `customer_status: active` |

Where a grant must reach an entity that lacks a key, an exclusion with the
star asks for its absence: `customer: *` for guest orders and session
records, and `session: *` for a customer's own records.

The parts are put together in three layers:

- **The shopper part**: what anyone may and the records give, excluding
  `maintenance: on`, the staff part of an order (`part: internal`), and
  what the review and open return records take away.
- **The staff part**: the role tables, excluding `part: card`, and for
  each account the actor holds, the actor's own case: a refund of its
  orders and a decision on its returns, by the account or by its email;
  a decision on its reviews; and a coupon tied to it.
- **The assist part**: one `Policy.both` for each consent.

Around the whole, three exclusions: `actor_status: disabled`, any
`create`, `update` or `remove` of the audit log, and a role grant whose
`staff` is the actor. Theorems in the Lean show these hold for every
actor (`policyOf_refuses_disabled`, `policyOf_refuses_audit_write`,
`policyOf_refuses_own_role`), and that no staff role reads card details
(`staffPolicy_refuses_card`).

Three exclusions test a fact that could be missing: `actor_status`,
`maintenance` and `part`. An exclusion fails open, so the application
gathers the first two at every check, from the account and from the
settings, and names the part whenever card details are served. The
exclusions with the star fail the other way: an entity that has the key
is refused.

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
| 1 | A disabled account is refused everything, whatever it holds. | Covered | exclusion of `actor_status: disabled` around the whole |
| 2 | While the shop is closed for maintenance, only staff reach it. | Covered | exclusion of `maintenance: on` around the shopper part |
| 3 | A customer reads and changes their own addresses, payment methods, carts and wishlists, and nobody else's. | Covered | grants with `customer` written in, on both sides of an update; no `session` |
| 4 | A customer changes their profile, but not its verified email, nor whether it is a staff account. | Covered | `update` grant with `email` and `staff_account` written in, on both sides |
| 5 | A customer exports and erases their own data. | Covered | `export` message, and `erase` action on `staff_account: no`, with the customer written in |
| 6 | Support staff and admins disable and enable a customer's account. | Covered | `disable` and `enable` in the support table, on `staff_account: no` |
| 7 | Only an admin disables or enables the account of a member of staff, and no member of staff erases their own. | Covered | `disable` and `enable` on `staff_account: yes` in the admin table alone; the `erase` grant of rule 5 asks for `staff_account: no` |
| 8 | A visitor reads and changes the cart of their own browser session. | Covered | session record: grants with `session` written in; no `customer` |

### The catalogue

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 9 | Anyone reads a published product or category, and an approved review. | Covered | grants for everyone on `status: published` and `status: approved` |
| 10 | Anyone reads a wishlist its owner has shared. | Covered | grant for everyone on `visibility: shared` |
| 11 | Catalogue staff manage products, categories, prices and coupons, drafts included. | Covered | catalogue table |
| 12 | Fulfilment staff change stock levels, and catalogue staff read them. | Covered | fulfilment and catalogue tables |
| 13 | A product restricted by age is sold only to a customer of age. | Computed fact | `of_age`: date of birth against the clock and the limit |

### Coupons

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 14 | Any customer redeems a public coupon, and only its customer a coupon tied to one customer. | Covered | grants on `audience: public`, and on `customer` written in |
| 15 | A guest redeems a public coupon at checkout. | Covered | session grant on `audience: public` |
| 16 | A coupon is refused once its uses, by everyone, are used up. | Computed fact | `uses`: a count against the limit |
| 17 | A customer is refused a coupon once they have used up their share of it. | Computed fact | `customer_uses`: a count against the limit for one customer |
| 18 | A coupon is redeemed only between its start and end dates. | Computed fact | `dates`: the clock against the dates |

Rule 17 needs a count because the limit for one customer is a number.
Where it is one use for each customer, the record of that use gives an
exclusion, as a review does in rule 44, and no count is needed.

### Checkout and orders

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 19 | A visitor checks out as a guest while guest checkout is on, and the order names no customer. | Covered | session grant asks for `guest_checkout: on`; exclusion of `customer: *` |
| 20 | A customer places an order for themselves, as pending. | Covered | `create` grant on `customer` written in and `status: pending` |
| 21 | A customer reads their own orders, and a list shows them no other. | Covered | `load` grant on `customer` written in; `Policy.visible` |
| 22 | A customer reads their own payments. | Covered | `load` grant on `customer` written in |
| 23 | A guest reaches the one order whose token they hold. | Covered | token record: grant on the order's `id` |
| 24 | A guest's order token stops working after a period. | Computed fact | `token_valid`: the clock against the token's period |
| 25 | A guest finds their order by its number and email, and may then read it. | Computed fact | `email_matches`: the typed email against the order's |
| 26 | A customer reads the guest orders placed with their verified email. | Covered | account record: grant on `email` written in, excluding `customer: *` |
| 27 | A customer, or a guest by their token, cancels an order only before it ships. | Covered | `cancel` grants on `status: pending` and `status: paid` |
| 28 | Support staff cancel a customer's order before it ships. | Covered | `cancel` in the support table on `pending` and `paid` |
| 29 | A customer changes the delivery details of their own order only before it ships. | Covered | `update` grants on `status: pending` and `paid`, both sides, with the fact of rule 30 |
| 30 | A customer's update of their own order changes no total, price or state. | Computed fact | `changes`: which fields the update changes |
| 31 | Fulfilment staff read the orders to be shipped or delivered, with their delivery address. | Covered | fulfilment table on `status: paid` and `shipped`; the address is a part of the order |
| 32 | Fulfilment staff ship a paid order, and mark a shipped order delivered. | Covered | `ship` and `deliver` actions on the stored state |
| 33 | Support staff read any customer's profile, addresses, carts, orders, payments and returns. | Covered | support table |
| 34 | Staff read the staff part of an order, and no customer or guest does. | Covered | exclusion of `part: internal` on orders around the shopper part |
| 35 | No staff role, the admin's included, gives the card details of a customer's payment or payment method. A member of staff who shops reads their own, as any customer does. | Covered | exclusion of `part: card` around the staff part |
| 36 | Support staff refund an order that is paid or delivered. | Covered | `refund` grants on `status: paid` and `delivered` |
| 37 | A refund above the limit for support needs an admin. | Computed fact | `refund_size`: the amount against the limit |

### Returns

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 38 | A customer opens a return, as requested, only for their own order once it is delivered. | Covered | grant on `order_customer` and `order_status: delivered`, from the order pointed to, and `status: requested` |
| 39 | A guest opens a return of their delivered order by its token. | Covered | token grant on `order`, `order_status: delivered` and `status: requested`; no `customer` |
| 40 | An order has one open return at a time. | Covered | open return record: exclusion of another return of the order |
| 41 | A return is opened only within 30 days of delivery. | Computed fact | `return_window`: the clock against the delivery date |
| 42 | Support staff approve or reject a return that is requested. | Covered | `approve` and `reject` on `status: requested` |

### Reviews

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 43 | A customer writes a review only of a product they have received. | Covered | purchase record: grant on `product` written in |
| 44 | A customer writes one review of a product, and no more. | Covered | review record: exclusion of another review of the product |
| 45 | A customer edits their own review while it waits, and cannot approve it or make it a review of another product. | Covered | review record: `update` grant with the review's `id` and `product` written in and `status: pending`, both sides |
| 46 | A customer removes their own review. | Covered | `remove` grant on `customer` written in |
| 47 | Catalogue staff approve or reject a review that waits. | Covered | catalogue table on `status: pending` |

### Staff and the running of the shop

| # | Rule | Class | How it is decided |
| - | ---- | ----- | ----------------- |
| 48 | An admin may do whatever any staff role may. | Covered | the admin role includes every role's table |
| 49 | Only an admin manages staff accounts, role grants and the shop's settings. | Covered | admin table |
| 50 | No member of staff grants, changes or removes a role of their own, an admin included. | Covered | exclusion of `staff` written in around the whole |
| 51 | The admin role is taken from someone, or a staff account disabled or removed, only while another admin remains. | Computed fact | `admin_remains`: a count of admins, needed only for an admin's own account |
| 52 | No member of staff decides their own case as a customer: refunds, returns, reviews and coupons. | Covered | exclusions in the staff part, with the actor's own customer and email written in |
| 53 | An admin views every report, and catalogue staff the product report. | Covered | report messages in the admin and catalogue tables |
| 54 | An admin reads the audit log, and no one, an admin included, changes it. | Covered | `load` in the admin table; exclusion of writes around the whole |
| 55 | A member of support acts for a customer who has allowed it, and then does only what both the customer and assisting allow. | Covered | consent record followed to the customer: `Policy.both` |
| 56 | Assisting a customer stops while that customer's account is disabled. | Covered | assist table asks for `customer_status: active`, from the customer record |

Rule 51 keeps its count for one case. Only an admin acts on a staff
account or a role grant (rules 7 and 49), and none on a role grant of
their own (rule 50). So when an admin acts on another person, the acting
admin remains, and `admin_remains` is always `yes`. The count matters
only when an admin changes, disables or removes their own staff account.
A shop that forbids acting on one's own staff account needs no count: an
exclusion naming the actor says it, and the rule would be covered.

The Lean headings put some rules in fewer words. The numbers are the
same.

## Failings

**Order: a number or a time against another** (rules 13, 18, 24, 37,
41). The rule would have to say that an age is at or over a limit, that
the day is within a coupon's dates, a token's period or 30 days of
delivery, or that a refund is at or below an amount. No policy puts two
numbers in order (`Policy.no_policy_orders_two_keys`; for age,
`no_policy_checks_age`). The way round is a computed fact: the
application works out `of_age`, `dates`, `token_valid`, `return_window`
or `refund_size`, and the grant asks for the safe value, so a missing
fact refuses.

**Counting** (rules 16, 17, 51). The rule would have to count the orders
that used a coupon, overall or by one customer, or the admins who would
remain. A record the actor holds can take away, so a limit of one is said
by an exclusion (rules 40, 44). A limit above one is a number, and a
policy writes no count. The way round is a computed fact, `uses`,
`customer_uses` or `admin_remains`.

**An update cannot hold a field** (rule 30). The rule would have to say
that the written order keeps the stored order's total, prices and state.
The stored and the written entity are checked each on its own
(`Policy.AllowsOperation.update_mix`, applied in
`update_cannot_hold_total`), and grants that allow both `pending` and
`paid` allow a move from one to the other. The way round is a computed
fact, `changes`, naming which fields the update changes. A move of state
is covered as a named action instead (rules 27, 28, 32, 36). Where the
value to hold is one the actor's own record gives, such as the verified
email of a profile or the product of a review, writing it into the grant
holds it (rules 4 and 45).

**A value the caller gives against a stored one** (rule 25). The rule
would have to say that the email the guest types is the order's. No
policy relates two values (`Policy.no_policy_relates_two_keys`, applied in
`no_policy_finds_order_by_email`). The way round is a computed fact,
`email_matches`. With it the policy decides the rest of the rule: the
lookup only reads, reaches only guest orders, and is refused while the
shop is closed.

## The share

| Class | Rules | Count |
| ----- | ----- | ----- |
| Covered | 1 to 12, 14, 15, 19 to 23, 26 to 29, 31 to 36, 38 to 40, 42 to 50, 52 to 56 | 46 |
| Computed fact | 13, 16, 17, 18, 24, 25, 30, 37, 41, 51 | 10 |
| Not covered | none | 0 |

46 of 56 rules are covered: 82%. With computed facts, 56 of 56: 100%.

## Checking

```bash
cd spec
lake build --wfail SenecaAccess.Coverage.Ecommerce
```

The Lean is
[`SenecaAccess/Coverage/Ecommerce.lean`](../../SenecaAccess/Coverage/Ecommerce.lean).
