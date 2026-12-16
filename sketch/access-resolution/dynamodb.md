# DynamoDB: lists by key, and never a scan

This is a working paper. Nothing in it is adopted until the maintainer rules
on it. It adds detail to [plan.md](plan.md) sections 6 and 7, on a point the
maintainer raised: the plan has to run on DynamoDB, with every list answered
from keys and indexes, and no scan of a table. It writes no Lean.

**Rulings of 2026-12-11, 2026-12-14 and 2026-12-16.** The maintainer ruled
on seven of this page's questions, and [section
14](#14-questions-this-raises) marks them.

- A list that cannot be planned as Queries on declared keys is refused
  before anything is read. The caller is told that it cannot be answered,
  and the operator which index is missing (question 1).
- Each request reads within a budget and returns a cursor, so a page may be
  short or empty without being the end. The end of a list is a reply with no
  cursor, and a number of rows to skip is refused (question 3).
- A filtered read is allowed, within the budget of the request: a number of
  read units and a largest number of Queries, both set in the configuration
  (question 2, 2026-12-14).
- The plugin writes a helper attribute where the configuration declares one
  for a kind of entity (question 7, 2026-12-14).
- A list may be as out of date as the index that it is read from, and parity
  is stated against what the index shows. A setting, for a kind of entity
  that needs it, reads each item again from the table before it is checked
  (question 4, 2026-12-16).
- The configuration may declare an attribute required for a kind of entity,
  and the plugin refuses a save that lacks it. An index whose key holds the
  attribute can then serve a list that does not test it, once every stored
  item has been checked to carry it (question 8, 2026-12-16).
- The cursor is sealed: encrypted under a key of the service, and tied to
  the user's id and to a digest of the query and of the plan. One that does
  not fit the request it comes back with is refused (question 9,
  2026-12-16).

Three rulings of 2026-12-14 on the plan's own questions bear on this page
as well. A store that reads by key declares its keys and indexes, with the
attributes that each requires, and may refuse a request that none of them
serves. Helper fields are written where the configuration declares them.
And the application may declare a condition for a derived value. A ruling
of 2026-12-15 on the plan's question 12 bears on it too: a limit means the
first entities, in the order asked for, that the user may load, a count
counts only those, and on every store a page goes on from a cursor.

The scope rule of [contexts.md](contexts.md), which supplies most of the
keys, is ruled as well. So is the point that an entity which an organisation
owns does not carry the kind `user`. The worked requests of section 9 are as
they were written, with the reporter of an issue under `user_id`. By the
ruling the reporter is a plain field, and the index `by_reporter` is on
`org_id` and that field, at the same cost. What these rule is adopted. Where
a passage below still says "proposed" of one of them, the ruling stands. The
rest of the page is proposed.

## 1. The answer

DynamoDB can serve the plan, on three conditions. All three are ruled
(2026-12-11). Section 5 has the rule in full, and its detail is proposed.

- **Every list is planned as Queries on declared keys.** A Query reads the
  items of one partition key value. Nothing but the key narrows what it
  reads and what it costs. Every other test is a filter, made after the read
  and charged as if absent.
- **A request that cannot be planned so is refused before the store is
  read.** The other course is a scan, or a filter over a whole tenant, which
  is a scan under another name.
- **Each request reads within a budget, and returns a cursor.** A list may
  then give a short page, or an empty one, and neither is the end.

Five findings shape the rest. They were read in Amazon's pages and run on
DynamoDB Local. Nothing was run on the service itself, and section 12 says
what that leaves open.

- **"Or" is one Query for each clause.** A key condition takes no "or". The
  plugin merges the results and drops duplicates.
- **The scope rule supplies most of the keys.** Under
  [contexts.md](contexts.md) each clause that a scoped actor adds to a
  list's condition begins with the ids of its scope. Those are the partition
  attributes. Since November 2025 an index can take up to four attributes
  for its partition key and four for its sort key, which fits ownership
  fields. A clause from an actor that is held everywhere gets no key from
  its scope.
- **DynamoDB's tests agree with the specification's.** They are typed, and
  "not" passes a missing field. So exclusions are sent as they are written.
  One test differs: a stored null, a list and a set count as present.
- **A boolean and a list cannot be a key.** A pattern such as `@public:
  true` can filter and cannot key, unless the entity also carries a string
  or a number that stands for it. plan.md's helper tokens, held as a list,
  cannot be indexed at all.
- **An index trails the table.** A list read from an index can be out of
  date by a moment.

seneca-dynamo-store as it stands scans by default, reads every page into
memory and ignores a limit. Section 10 lists what the plan needs of it.

## 2. What was read and run

- Amazon's pages for DynamoDB, read on 2026-12-10. Each fact below links its
  page.
- DynamoDB Local 3.3.2, run in memory with the AWS SDK for JavaScript,
  version 3, and nine scripts. No AWS account was used. Local is not the
  service, and section 12 says where it is known to differ.
- seneca-dynamo-store at commit `c681d24`, read, and run unchanged against
  Local with a stand-in for Seneca that logged each call.

## 3. What a request can do

"Ran" says what a script confirmed on Local. Where it says no, the
documentation is the only source.

| Fact | Source | Ran |
|---|---|---|
| A Query's key condition is an equality on the partition key, and one test at most on the sort key: equal, less, greater, between, or begins with. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | yes |
| "Not equal", "one of", "or", "not" and "contains" are refused in a key condition. | not stated on the page | yes |
| A filter is made after the read. A Query "consumes the same amount of read capacity, regardless of whether a filter expression is present". | [filter expressions](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Query.FilterExpression.html) | yes: 24 units both ways |
| One page reads 1 MB at most, counted before the filter. A page can be empty and still carry a key to continue from. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | Local differs on the 1 MB |
| `Limit` counts the items read, and not the items returned. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | yes: 10 read, 1 returned |
| A Query that finds nothing is charged the least that a read of its kind costs. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | no: Local charges nothing |
| A filter can test equal, not equal, ranges, "one of" up to 100 values, "and", "or", "not", present, missing, a type, "begins with" and "contains". An expression holds 300 operators and 4 KB at most. | [operators](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Expressions.OperatorsAndFunctions.html), [limits](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Constraints.html) | yes |
| A filter may not name a key attribute: "You cannot define a filter expression based on a partition key or a sort key." | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | on Local a Query on an index refused its own key attributes in a filter, and accepted the table's sort key |
| A key attribute is a string, a number or a binary. A boolean, a null, a list and a set are refused. | [indexes](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/GSI.html) | a boolean and a null |
| Once an attribute is a key of an index, a write that gives it another type is refused. | not stated on a page that was read | yes |
| A table has 20 global secondary indexes by default. | [quotas](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/ServiceQuotas.html) | no |
| A read of an index is eventually consistent, and no other kind is offered. | [consistency](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/HowItWorks.ReadConsistency.html) | yes: a consistent read is refused |
| An index holds an item only where every key attribute of the index is present. | [indexes](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/GSI.html) | yes |
| An index projects its keys, some attributes or all of them. A Query on it cannot fetch what it does not project. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | yes |
| An index key can hold several attributes: four for the partition key and four for the sort key. Every partition attribute is given by equality. Sort attributes are given left to right, with a range last. | [multi-attribute keys](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/GSI.DesignPattern.MultiAttributeKeys.html), [announced 2025-11-19](https://aws.amazon.com/about-aws/whats-new/2025/11/amazon-dynamodb-multi-attribute-composite-keys-global-secondary-indexes) | yes, on Local |
| There is no offset. A page continues from the key of the last item read. | [paging](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Query.Pagination.html) | yes |
| A count costs what reading the items costs. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | yes: 24 units |
| A strongly consistent read costs one unit for each 4 KB, and an eventually consistent read half. A Query adds the sizes and then rounds. A batch read by key rounds each item, and takes 100 items. | [capacity](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/read-write-operations.html), [batch read](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_BatchGetItem.html) | yes |
| An item holds 400 KB at most. | [limits](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Constraints.html) | no |
| A write can carry a condition on the stored item, in the grammar of a filter. On refusal it can return the stored item. An update with no condition, of an id that is not stored, creates the item. | [UpdateItem](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_UpdateItem.html) | yes |
| A write whose condition fails is still charged. | [capacity](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/read-write-operations.html) | no |
| A write in a transaction costs two write units for each item of 1 KB or less, and is charged where the transaction is cancelled. | [capacity](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/read-write-operations.html) | on Local |
| An update can add to a stored number in one step: "ADD" is "mathematically added to the existing attribute". | [UpdateItem](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_UpdateItem.html) | no |
| A write to the table also writes each index that holds the item: once where only a projected attribute changes, and twice where a key attribute of the index changes. | [indexes](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/GSI.html) | no |
| A Scan "reads every item in a table or a secondary index", and a filter does not reduce its charge. An IAM policy can deny the action `dynamodb:Scan`. | [Scan](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Scan.html), [IAM actions](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazondynamodb.html) | no |
| A PartiQL select "can result in a full table scan if an equality or IN condition with a partition key is not provided". An IAM policy can deny that case. | [PartiQL select](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/ql-reference.select.html), [PartiQL and IAM](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/ql-iam.html) | no |
| On demand, a million read units cost $0.125 and a million write units $0.625. | [pricing](https://aws.amazon.com/dynamodb/pricing/on-demand/), from its worked examples | no |
| One partition key value takes about 3,000 read units and 1,000 write units a second. | [capacity of a partition](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/burst-adaptive-capacity.html) | no |

## 4. What "no scan" has to mean

Take an organisation with 100,000 issues of 1 KB each, and a user who is
assigned 40 of them.

- A Query on the organisation, with "assigned to this user" as a filter,
  reads all 100,000. That is 12,500 read units and about a hundred pages, to
  return 40 issues.
- A Query on an index keyed by organisation and assignee reads the 40. That
  is 5 read units and one page.

Both are a Query, and neither is a Scan. So the rule cannot be "use Query".
It has to speak of what a Query reads.

- A Query is **keyed** by the table or an index when the request gives every
  partition attribute by equality.
- A keyed Query is **unfiltered** when its key condition holds the whole of
  its condition. Every item it reads is returned.
- Otherwise it is **filtered**. It reads the whole of its key range and
  returns part.

A filtered Query is cheap where its key range is small, and DynamoDB keeps
no figures that would say so. So the plugin cannot tell a cheap filter from
a dear one before the read. A budget for each request is what bounds the
cost. Ruled on 2026-12-14 (question 2): a filtered read is allowed, within
that budget.

## 5. The planning rule

Proposed. Everything it needs is known before the store is read: the keys
and indexes declared for each kind of entity, with the attributes declared
required and the helper attributes; the application's query; the completed
context; and the policy's condition as plan.md section 6 works it out. That
condition is an "or" of clauses. Each clause is an "and" of pairs on stored
fields, with its exclusions. The list to give is what the application's
query matches, within the context, where some clause allows it.

1. **Fixed pairs, and the tests of the query.** A clause is joined with the
   context's pairs and with the equality pairs of the application's query. A
   pair with a string or a number as its value is a fixed pair. Every other
   test of the application's query is kept beside the clause as a **test of
   the query**: a range, "not equal", "one of". Where a "one of" is on an
   attribute that some index has in its key, it is split into a clause for
   each value, up to a number set in the configuration. Any other "one of"
   stays a test.
2. **Helper attributes.** Where the kind of entity declares a helper
   attribute for a set of pairs, and a clause holds those pairs, the clause
   gains a fixed pair on the helper. A clause with `@public: true` gains one
   on `public_k` in this way. Section 6 says what a helper is.
3. **A read by id.** A clause or a query that fixes the table's own key, as
   one id or as a list of ids, is read by key in a batch.
4. **The indexes that can serve a clause.** An index can serve a clause when
   the clause fixes every partition attribute, and every other key attribute
   of the index is either fixed by the clause or declared required for the
   kind of entity. The second half is for soundness. An index holds an item
   only where all its key attributes are present, so an index on an optional
   attribute misses the entities that lack it. The plugin enforces a
   required attribute on every save. Items saved before the declaration, or
   written by other code, can still lack it. So a required attribute, or a
   helper attribute, serves no plan until every stored item has been checked
   to carry it, as plan.md section 6 says of helper fields. That check reads
   the whole table. An operator runs it once, and no request does.
5. **The choice.** Among the indexes that can serve a clause, the one whose
   key holds the most pairs of the application's query is chosen, then the
   one whose key holds the most fixed pairs, then the one declared first.
   The application may name the index instead, and step 4 still applies to
   it. The rule cannot know how many items a key range holds, so its choice
   can be a dear one. Step 9 bounds what that costs.
6. **The key condition, the filter, and what is left to memory.** The key
   condition takes every partition attribute, then the sort attributes from
   the left for as long as each is fixed, then one range from the
   application's query on the next. Everything else is tested after the
   read: the clause's other pairs, its exclusions, and the tests of the
   query. Each goes in the filter where DynamoDB takes it there. It is
   tested in memory where it names a key attribute of the chosen index, or
   an attribute that the index does not project, or where the filter would
   pass DynamoDB's limits: 300 operators, 4 KB, and 100 values in a "one
   of". An exclusion goes whole or not at all, since a part of an exclusion
   refuses more than the policy does. A pair on a derived value, or on a
   record that hangs off the entity, is left to the final check. A test of
   the query that the store did not make is made by the plugin on each item,
   because the final check tests access and not the query.
7. **No key, no read.** Where a clause has no index that can serve it, the
   request is refused, and nothing is read. The caller is told the kind of
   entity. The fields that would need an index are reported to the operator
   alone, since they show the shape of a policy.
8. **Shared and merged Queries.** Clauses with the same index and the same
   key condition share a Query, and their filters are joined by "or". A
   joined filter that would pass DynamoDB's limits is not sent, and its
   tests are made in memory. The Queries of a plan give one list, in which
   each entity appears once.
   - **With an order,** each Query has to return its items in the order
     asked for: the attribute of the order is the sort attribute that
     follows those fixed by equality. The plugin merges the streams by that
     attribute. Items that tie on it are taken together: every Query is read
     to the end of the tie, duplicates are dropped by id, and the items are
     given in order of id. So the list has one order, by the attribute and
     then the id, whatever order the store gives to a tie. No item of a tie
     is given before every Query has been read to the end of that tie. Where
     the budget is spent first, the page ends before the tie. A page that
     begins at a tie, or inside one, has a whole budget for it. Where that
     budget cannot read the tie to its end in every Query, counting every
     read that the tie needs, the order is refused. The plugin reads next
     the Query that is furthest behind, so that every Query moves on within
     a budget. Where no index gives the order, the ranges are read whole and
     sorted in memory where the budget allows, and the order is refused
     where it does not.
   - **With no order,** the Queries are read one after another. An item is
     dropped from a later Query where it meets the key condition and the
     tests of an earlier one, so it is given once, from the first Query that
     holds it.
9. **A budget.** A request has a budget of read units, counted as the store
   reports them, and a largest number of Queries. Both are configuration, as
   ruled on 2026-12-14 (question 2). A list reads until it has the number
   asked for, or its key ranges end, or the budget is spent. It then returns
   what it has, with a cursor. A page that gives nothing can still move the
   place on, as step 10 says. A list whose page has a whole budget and
   cannot move the place on is refused, since the next page would do the
   same. The end of a list is a reply with no cursor. Each call sets
   `Limit`, since a call reads up to 1 MB without one. `Limit` counts the
   items read, so it is the number still wanted with a margin for what the
   filter and the check will drop. A number of rows to skip is refused,
   since DynamoDB has no offset.
10. **The cursor.** It holds the place in the list after which the next page
    begins. Everything before the place has been dealt with: given, refused
    by the check, dropped as a duplicate, or dropped by the store's filter.
    Where the page filled first, the place is the last item that the plugin
    dealt with. A call can read past what the page had room for, and those
    items are read again. Where the budget was spent first, and nothing that
    the store returned is left over, the place is where the store stopped
    reading, which each call reports. A call whose items the filter all
    dropped returns none, and still moves the place on. Without that, a list
    never passes a run of items that the filter drops and that costs more
    than one budget to read. With an order the place is a value of the order
    and an id. It can lie inside a tie, since the tie was read whole before
    any of it was given. To go on from there, every Query is read again from
    that value, and the items at or before the place are dropped in memory.
    So a page that begins inside a tie reads the whole tie again. The store
    promises no order inside a tie, so a Query cannot be told to go on from
    an id. Where the place is the end of a tie, the cursor says so, and
    every Query goes on from the next value. Where the budget was spent
    first, the place is the lowest value at which any Query stopped, and
    every Query goes on from the start of that value. With no order the
    place is the Query being read and a key in it. The place can be the key
    of an item that the check refused or the filter dropped, so the cursor
    is encrypted under a key of the service. It is sealed with the user's id
    and a digest of the query and of the plan. A cursor that does not fit
    the request it comes back with is refused, and the caller starts the
    list again. So a change of policy between two pages cannot point a place
    into another plan.
11. **A count.** A count is given by the store only where one Query holds
    the whole of the condition, in its key condition and its filter, so that
    nothing is left to memory or to the final check. It costs what reading
    the items costs, and it is as fresh as its index. Otherwise the items
    are read and counted. A count that the budget cuts short is refused, and
    never given as a part.
12. **The final check stays.** Every item returned is checked, as plan.md
    requires. The index projects the fields that the check and the tests in
    memory read, ownership fields among them, or the items are read from the
    table by key in a batch.

**Where the keys come from.** The scope rule of contexts.md is what makes
step 4 work for most clauses. A clause from a scoped actor begins with the
ids of the scope that the actor is held in. An index on `org_id`, and one on
`org_id` with `project_id`, then key every clause of an organisation's role
and of a project's role. Three sorts of clause get no key from their scope.

- A clause of a user's own policy begins with `user_id`. A kind of entity
  that users own needs an index whose partition key is `user_id` alone.
- A chosen kind is pinned on the context, and not on a stored field, so it
  gives no key.
- A clause from an actor that is held everywhere, such as a group of support
  staff, begins with no id. It is keyed only by the context or by the
  application's query. So a list of every issue in every organisation is
  refused, and support staff name an organisation first. That is the outcome
  wanted here.

A bound adds no key either. It is one more "and" over the whole condition.
The final check applies it, and its pairs on stored fields can also go into
each filter.

**Many clauses.** A user with roles in 500 projects brings 500 clauses to a
list in the context of the organisation alone. Where the application's query
fixes a key, the clauses share it. "Assigned to me" is one Query on an index
of `assignee_id` with `org_id`, and the 500 project ids are tested in memory
after the read, as steps 6 and 8 say, since a filter takes 100 values and
300 operators at most. Where the query fixes none, the plan is 500 Queries
on `org_id` with `project_id`, each charged at least the least that a read
costs. The largest number of Queries in step 9 refuses such a plan, and the
error says to name a project.

**Parity.** The plain check has the same limit on this store. It reads every
entity that the application's query matches, and where that query gives no
key, the read is a scan. So on DynamoDB a store may refuse, and parity is
stated so: wherever the planned read answers, it gives the list that the
plain check gives. Its pages, taken in turn, are that list in parts: no
entity is given twice and none is passed over. A page that the budget cuts
short is the next part, and is shorter or empty.

## 6. Where the tests agree with the specification

Fourteen items were stored with one attribute as, in turn: missing, a null,
the numbers 1, 2 and 1.0, the string "1", true, false, the string "true",
another string, two lists and two sets. Each test was run as a filter and as
the condition of a write. The two always agreed.

| Test | True for |
|---|---|
| equals the number 1 | the numbers 1 and 1.0 alone |
| not equal to 1, and "not" of equals 1 | all the rest: the missing field, the null, the string "1", the lists, the sets |
| one of 1, 2 | the numbers 1, 1.0 and 2 alone |
| equals true | the boolean true alone, and never the string "true" |
| is present | all but the missing field: **the null, the lists and the sets as well** |

- **Equality and "one of" are as strict as the specification.** A value of
  one type never equals a value of another, and a missing field fails the
  test.
- **"Not" is as the specification has it.** It passes a missing field, a
  null, a list and a value of another type. So an exclusion goes into a
  filter as it is written. DynamoDB is neither the store that compares
  loosely nor the one where a null fails every test, which are the two cases
  plan.md section 7 guards against.
- **"Is present" differs.** The specification counts a string, a number and
  a boolean as a value. DynamoDB also counts a stored null, a list and a set
  as present. A map was not run. Proposed: "is present" is sent as a test of
  the attribute's type: a string, a number or a boolean.
- **A boolean cannot key.** `@confidential: true` and `@public: true` filter
  and key nothing. To key such a pattern, the entity carries a **helper
  attribute**: a string or a number that the plugin writes when the entity
  is saved, present only where the pattern's pairs hold. An index on it then
  holds those entities alone.
- **A list cannot key.** "`watcher_ids` contains the actor's id" filters and
  keys nothing. To key it, the application keeps one item for each watcher,
  in a collection of the actor's own.
- **Helper tokens as a list do not work here.** plan.md section 6 has one
  list of tokens on each entity, for a store that can index a list. DynamoDB
  cannot. Each set of fields needs its own helper attribute and its own
  index, out of the 20 that a table has.

## 7. An index trails the table

A read of an index is eventually consistent. Amazon says a change reaches
the index "within a fraction of a second, under normal conditions", and
gives no upper bound.

So a list read from an index can miss an entity saved a moment ago, and can
show an entity as it was. The final check then runs on what the index
showed. An issue made confidential a moment ago can still be listed until
the index catches up.

- **Accept it.** The store's contract says that a list is as fresh as its
  index. Parity is stated against the state that the index shows.
- **Read again.** Each item the index returns is read from the table by key,
  with a consistent read, before it is checked. That costs one read unit
  more for each item of 4 KB or less. An entity that the index has not yet
  received is still missed.

Ruled, on 2026-12-16: the first, with the second as a setting for a kind of
entity that needs it. A load by id, and every write, go to the table and are
not affected.

## 8. One entity

| Way | Calls | Cost for 1 KB | What it checks |
|---|---|---|---|
| Read by key, check in memory | one read | 0.5 units, or 1 if consistent | everything, derived values too |
| Read, check, then write on the condition that a version is unchanged | one read, one write | 0.5 read units and 1 write unit | everything, and nothing changes in between |
| A write that carries the access condition | one write | 1 write unit, charged on refusal too | pairs on the entity's own fields alone |
| A transaction that also tests another record | one transaction | 2 units for each item | adds a pair such as `@project.archived` |

The write units are for the table alone. Each index that holds the item adds
one, or two where its key changes.

- Proposed: an update and a remove read first, check, and write on a
  version. This closes the gap between the check and the write that plan.md
  section 10 names, and a store that can do it is asked to.
- A condition tests the stored item alone. Proposed: the updated entity is
  checked in memory, on the values about to be written.
- Proposed: every update carries the condition that the id is stored.
  Without it, an update of an id that is not there creates an item.
- A write that carries the access condition saves the read. It suits a
  remove of every match, where the keys come from an index and nothing else
  is wanted of the items. On refusal the stored item can be returned, which
  tells "refused" from "not found".

## 9. The eleven requests

These are the requests of [queries.md](queries.md), planned by the rule. The
figures were worked out from Amazon's rules and not measured on the service.
They assume the following.

- Issues of 1 KB, and eventually consistent reads.
- Project `p0` has 2,000 issues, 1,500 of them closed. Project `p1` has
  2,000, 500 of them open. About one issue in eight is confidential.
- `u0` is assigned 40 issues in `o0` and 10 in `o1`, and reported about 40
  in `o0`. `o1` has 200 public issues, none of them among the 10.
- `state` and `created` are declared required for an issue, so every index
  below holds every issue that has its partition attributes.
- `public_k` is a helper attribute, written only where `public` is true.
- The four indexes below each project every attribute.

| Index | Partition attributes | Sort attributes |
|---|---|---|
| `by_project` | `org_id`, `project_id` | `state`, `created` |
| `by_reporter` | `org_id`, `user_id` | `created` |
| `by_assignee` | `assignee_id` | `org_id`, `created` |
| `public_in_org` | `org_id`, `public_k` | `created` |

| Request | Plan | Units |
|---|---|---|
| 1. Assigned, this project | `by_assignee` on `u0` and `o0`; filter on `project_id` | 40 read: 5 |
| 2. Mine, all projects | `by_reporter` on `o0` and `u0`; filter "not confidential, or in `p0`" | about 40 read: 5 |
| 3. Open, paged | `by_project` on `o0`, `p1` and `open`, newest first; filter "not confidential" | about 23 read for 20: 3 a page |
| 4. Count of open | the Query of 3, as a count | 500 read: 62.5 |
| 5. Load by id | a read by key | 0.5 |
| 6. Assigned, every organisation | two Queries on `by_assignee`, for `o0` with a filter and for `o1`, merged by `created` | 40 and 10 read: 6.5 |
| 7. Guest in `o1` | `public_in_org` on `o1`, and `by_assignee` on `u0` and `o1`, merged | about 4 a page; 26.5 for all 210 |
| 8. Derived value decides | `by_project` on `o0` and `p1`, every issue checked in memory | 2,000 read: 250 |
| 9. Update and move | a batch read of the issue and its project, then a write on a version | 1 read unit, and 5 or 6 write units |
| 10. Remove closed | `by_project` on `o0`, `p0` and `closed`, then a conditional remove of each | 1,500 read: 187.5, and about 4 write units for each remove |
| 11. Project report | none | 0 |

- **Requests 1 and 2** show step 5. `by_project` can serve request 1 too,
  and one of the two clauses of request 2, and would read all 2,000 issues
  of the project. The index whose key holds the query's own pair is chosen,
  and reads 40.
- **Requests 3 and 7** are paged. Their figures for a page assume that each
  call sets `Limit` as step 9 says. In request 7 an issue that is public and
  assigned to `u0` is held by both Queries, and step 8 gives it once.
- **Request 4** shows what a count costs. Proposed: an application that
  shows counts keeps a counter.
- **Request 6** is two Queries. `org_id` is a sort attribute of
  `by_assignee`, so a Query takes one value of it, and a filter may not name
  it.
- **Request 7** needs step 2. Without the helper, the clause for public
  issues fixes `org_id` alone, no index serves it, and the request is
  refused.
- **Request 8** is the dear one, as it was in queries.md. A grant on a
  derived value with no declared condition reads the whole project, and a
  budget has to allow 250 units for it. Kept as one item for each watcher,
  the same list is one small Query.
- **Request 9** writes the table once, `by_assignee` twice because its key
  changes, and each other index that holds the issue once.
- **Request 10** reads each issue whole because the index projects every
  attribute. An index that projects keys alone would be read for less, where
  the remove carries its condition in the write.

seneca-dynamo-store cannot declare these indexes today, since it takes one
attribute for each key. With the nearest indexes it can declare, a run
showed a list by `org_id`, `project_id` and `state` sent as a Query, and a
list by `org_id` alone, or by `org_id` as one of two values, sent as a Scan.
So requests 6 and 7 would be Scans of the whole table.

## 10. seneca-dynamo-store today

Read at commit `c681d24`, and run.

- **A list is a Scan by default.** It is a Query on the table's own key only
  where the table has a sort key, the query gives `id`, and `sort$` names
  that sort key. A list by `id` alone was sent as a Scan with a filter. It
  is a Query on an index where some declared index has its partition
  attribute in the query and its sort attribute in the query, absent, or
  named in `sort$`. The first such index is used. A list by `org_id`, with
  an index on `org_id` and `project_id` declared, was sent as a Scan.
- **A limit and a skip are ignored.** Every page is followed, and every item
  is held in memory. The caller gets no cursor.
- **The table is keyed by `id`,** and an index is declared with one
  attribute for each key.
- **`ne$` fails.** It is sent as an operator that DynamoDB does not have.
  There is no "one of" beside an array of values, no "or" across fields and
  no "not".
- **A write takes no condition from its caller,** and no read asks for
  consistency.
- **A remove with an empty query removes an item.** It replies with an
  error, and then goes on to remove the first item of the table. Three items
  became two.
- **A date is stored as an empty map,** unless its field is declared as a
  date. Once `created` is a key of an index, a save with such a date is
  refused, because a key attribute takes one type. A null in an indexed
  attribute is refused in the same way.

What the plan needs of a store for DynamoDB:

1. keys and indexes declared with several attributes, with the attributes
   that each requires, all checked against the table when the service
   starts;
2. a list that is given planned Queries: an index, a key condition, a filter
   with "or", "not", "one of", present and missing, an order, a limit and a
   cursor;
3. no Scan, unless a setting allows one for a named kind of entity;
4. a budget for each request, counted in the read units that the store
   reports, and a sealed cursor in the reply;
5. a write on a condition, and the id tested on every update;
6. a consistent read where it is asked for, and a batch read by key.

The entity API leaves this to each store. Its reference says: "Which
conditions and directives a store supports is up to the store". A query
object cannot state a plan. So this is a new interface between the plugin
and a store, which seneca-dynamo-store would implement, or it is a new
store.

## 11. The plugin's own records

[loading.md](loading.md) says what is stored, and in what order it is
written and read. On DynamoDB the records fit one small table. The sizes
below assume 0.15 KB for each actor in a reach.

- **The reach of a user, as one item.** For a user who reaches 19 actors it
  is about 3 KB: one read by key, 1 read unit where the read is strongly
  consistent, and one round trip. One item is written whole, so no reader
  sees a reach half written. Walking the memberships level by level is a
  Query for each actor: about twenty times as much, in three round trips.
- **The records of a reach's actors.** The reach copies memberships alone,
  as loading.md section 1 has it, which is ruled. A process that keeps none
  of the records reads them by key in one batch: 19 read units, strongly
  consistent, for 19 small records. The records are shared by every user
  who reaches the same actors, and are kept under the policy number. Each
  time that number grows, a process reads again the records and heads that
  its next requests need.
- **The limit of a reach.** An item holds 400 KB, which is a reach of about
  2,500 actors. A user who reaches more is refused, as loading.md section 7
  has it.
- **What the kept copy costs.** A membership written high up changes the
  reach of every user below it. A role of 10,000 users that joins a group is
  10,000 reaches. For each user the writer reads the head and walks the
  user's memberships in about 20 Queries. It then writes the reach, of about
  3 KB, and its head, in one transaction with the test of the lease. That is
  about 21 read units and 10 write units for a user: 210,000 and 100,000 in
  all, under ten cents. The time it takes depends on how many of those calls
  run side by side. Each reach is written on the condition that its version
  is still the one that was read, and each head on the condition that it
  moves to a higher number, as loading.md section 5 requires. A write whose
  condition fails is still charged.
- **A membership, as two items.** One lies under the member and one under
  the actor joined. One transaction writes or removes both, with the test of
  the lease: 6 write units. A writer walks up from a user by the first, and
  down from an actor to its users by the second. Both walks have to be
  strongly consistent, as loading.md section 5 requires, and a read of an
  index is not. So an index keyed by the actor joined does not serve the
  walk down.
- **Policies.** One item for each version of a stored policy, and one for
  its head. A head names the version to read. So a process that keeps
  neither reads the heads in one batch, and then the versions in another. A
  version is written on the condition that no item is stored under its id
  and number. A process keeps each version, so it reads each once.
- **The record of a change of membership.** One write before the change, a
  renewal while it runs and one delete after it, as loading.md section 5
  proposes, and a Query at a stated interval for the records left behind.
  Every write of the change is a transaction that also tests this record,
  and a process that finds a record left behind takes it by a write with a
  condition. Changes are few beside requests.
- **The greatest age of a kept copy.** A process reads again each reach,
  record and head that it uses, once in the stated time, a minute by
  default. That is 1 read unit for each 4 KB, so 1 for a reach of 19 actors
  and 100 for one of 400 KB. Each process that keeps the copy pays it. So
  the sum grows with the number of processes and with the users active in
  each.
- **The read at the gateway.** The head of the reach and the policy number:
  one batch read of two small items, and no data. Read strongly consistent,
  as loading.md section 5 needs, that is 2 read units for each request, or
  about $0.25 for a million requests. Eventually consistent reads would
  halve it, and a request made a moment after a change could then be
  answered on the old state. The records of the actors that the context
  names are read by the service that checks, and kept under the policy
  number. A batch read promises no order among its items, so the gateway
  cannot read them beside the numbers, as loading.md section 6 explains.
- **The policy number is a hot key.** Every request reads it. It is raised
  by UpdateItem's `ADD`, which adds to a stored number in one step. One key
  takes about 3,000 read units a second, which is about 3,000 such requests
  a second. Ruled, on 2026-12-16, with question 7 of loading.md: the number
  is kept in several copies where the rate of requests needs it. That is
  above the rate just given. Still proposed: a request reads one copy, and a
  writer raises them all. Two copies can stand at the same number for
  different changes. So a stamp says which copy it was read from, and a
  service compares it only with what it keeps for that copy. The change is
  in force for every reader once the last copy is written. Until then, two
  requests of one user that read different copies would meet the change and
  then not meet it. So the copy is chosen from the user's id, and the
  requests of one user read one copy. One caller that alone makes more than
  that rate reads one copy, and the copies do not relieve it.
- **Change notices.** A stream of the table's changes arrives in order for
  each item, in what Amazon calls near-real time, with no figure given. It
  can carry change notices, with a bounded delay as the guard.

## 12. Checks, and what was not verified

**At start-up.** Proposed: the plugin describes each table and compares it
with what is declared: the type of each key attribute, the keys and the
projection of each index, and that each index is active. It then tries each
stored policy against the declared indexes, and reports a pattern that no
index can key.

**Outside the code.** Proposed: the role that the service runs as is denied
`dynamodb:Scan` on the tables and their indexes, and denied a PartiQL select
that would scan. A scan is then a failed call, and not a bill. Local does
not apply IAM, so this was not run.

**Not verified.**

- Every figure for read and write units on the service itself. Local does
  not cut a page at 1 MB read before a filter, and charges nothing for a
  Query that finds nothing.
- Multi-attribute keys on the service, as against Local and the
  documentation.
- Which key attributes a filter may name on the service. Amazon's page
  forbids every key attribute, and Local accepted the table's sort key in a
  Query on an index. The table's partition key was not tried alone.
- How far an index or a stream trails the table. No figure is published.
- The charge for a refused condition, and the writes to each index, which
  are from the documentation alone.
- The prices, which were read from worked examples on the pricing pages.
- The order of strings that hold characters outside the Basic Multilingual
  Plane. It matters only for a range in the application's own query.
- Whether one transaction that writes a change and raises its number
  together keeps the order of loading.md section 5 for every reader. It
  would leave no gap between the data and the number. It was not tried.
- The order that an index gives to items with equal key values. Step 8
  relies on none.
- What a transaction charges for a record that it tests and does not write.
  The figures of section 11 count it as an item written.
- A change of membership under a lease, with two writers and a writer that
  stops. It was reasoned through and not run.

## 13. What this changes in the plan

- **plan.md section 6, limits.** "Reads on until it has enough" has no
  bound. On this store a list reads within a budget and may return a short
  page with a cursor. A page is then the next part of the list that the
  limit means, and can be shorter than the limit.
- **plan.md section 6, helper fields.** A list of tokens cannot be indexed
  here. A helper is one string or number for each set of fields, with its
  own index.
- **plan.md section 7, the store's contract.** A store may refuse a request
  it cannot answer from a key. A store's index may trail its table. An index
  serves a clause only where it holds every entity that the clause can
  match.
- **plan.md section 8, the Lean.** The model of a store gains declared keys,
  required attributes, a plan as a list of keyed reads, and "refused" as an
  outcome. The theorem: where a plan answers, its merged and checked list is
  the plain check's list, or the next part of it. A second theorem says when
  a plan exists, in terms of the declared keys and the fixed pairs, so that
  a policy can be tested against a store's indexes before it is used.
  Both are stated, for a whole list (`Keys.list_eq_some`,
  `Keys.plan_isSome_iff`, `SenecaAccess/Keyed.lean`). The next part of a
  list is stated of entities that are given in the order asked for
  (`Listing.page_append_rest`, `SenecaAccess/Limited.lean`). A page of a
  list by key is not stated: a place in each read of a plan, and how the
  pages of several reads are joined in one order, are left out. An index
  that trails its table is not stated: a table and its indexes are one state
  in the Lean.

## 14. Questions this raises

These add to the questions of [README.md](README.md). Seven are ruled: 1 and
3 on 2026-12-11, 2 and 7 on 2026-12-14, and 4, 8 and 9 on 2026-12-16. The
other two are open: 5 and 6.

1. **Is a list that cannot be keyed refused?** Ruled: yes, before the store
   is read. The caller is told that the list cannot be answered, and the
   operator which index it lacks.
2. **Is a filtered read allowed, and within what budget?** Ruled, on
   2026-12-14: yes, within a budget of read units and a largest number of
   Queries for each request, both set in the configuration. A filter that
   reads much gives short pages, and a list whose page spends a whole
   budget and cannot move its place on is refused. The other choices were
   to allow only a read that returns every item it reads, and to allow a
   filtered read only for the kinds of entity that the configuration
   names.
3. **May a page be short?** Ruled: yes. Each request reads within a budget
   and returns a cursor, so a page may be short or empty without being the
   end. The end of a list is a reply with no cursor, and a number of rows to
   skip is refused on this store.
4. **May a list be as out of date as an index?** Ruled, on 2026-12-16: yes.
   A list is as fresh as its index, and parity is stated against what the
   index shows. A setting, for a kind of entity that needs it, reads each
   item again from the table before it is checked, at one read unit more for
   each item. The other choices were to read every item again always, and to
   accept the index with no setting.
5. **Is seneca-dynamo-store changed, or is a new store written?** Proposed:
   a new interface for planned reads, which that store then implements.
6. **One table for each kind of entity, or one for all?** Proposed: one for
   each kind, as now. Each kind then has 20 indexes of its own.
7. **Does the plugin write helper attributes?** Ruled, on 2026-12-14, with
   the plan's question 17: yes, where the configuration declares one for a
   kind of entity. Each costs an index, and the writes to it on each save
   that changes it.
8. **May the plugin require an attribute on every entity of a kind?** Ruled,
   on 2026-12-16: yes, where the configuration declares it. The plugin
   refuses a save that lacks the attribute. An index whose key holds it can
   then serve a list that does not test it. The attribute counts for a plan
   only once every stored item has been checked to carry it. The other
   choice was to require nothing, so that an index serves a clause only
   where the clause fixes every key attribute of the index.
9. **Is the cursor sealed?** Ruled, on 2026-12-16: yes. It is encrypted
   under a key of the service, and tied to the user's id and to a digest of
   the query and of the plan. A cursor that does not fit the request it
   comes back with is refused, and the caller starts the list again. A
   caller learns no key from it, and a change of policy between two pages
   cannot point a place into another plan. The other choices were a cursor
   that is signed and can be read, and the store's own place as it is. Still
   proposed: the cursor marks the place before which every item has been
   dealt with. That is the last item read only where nothing returned is
   left over.
