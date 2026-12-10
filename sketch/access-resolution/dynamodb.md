# DynamoDB: lists by key, and never a scan

This is a working paper. Nothing in it is adopted until the maintainer rules
on it. It adds detail to [plan.md](plan.md) sections 6 and 7, on a point the
maintainer raised: the plan has to run on DynamoDB, with every list answered
from keys and indexes, and no scan of a table. It writes no Lean.

## 1. The answer

DynamoDB can serve the plan, on three conditions.

- **Every list is planned as Queries on declared keys.** A Query reads the
  items of one partition key value. Nothing but the key narrows what it
  reads and what it costs. Every other test is a filter, made after the read
  and charged as if absent.
- **A request that cannot be planned so is refused before the store is
  read.** The other course is a scan, or a filter over a whole tenant, which
  is a scan under another name.
- **Each request reads within a budget, and returns a cursor.** A list may
  then give a short page, and a short page is not the end.

Five findings shape the rest.

- **"Or" is one Query for each clause.** A key condition takes no "or". The
  plugin merges the results and drops duplicates.
- **The scope rule supplies the keys.** Under [contexts.md](contexts.md)
  every clause of a list's condition begins with the ids of a scope. Those
  are the partition attributes. Since November 2025 an index can take up to
  four attributes for its partition key and four for its sort key, which
  fits ownership fields.
- **DynamoDB's tests agree with the specification's.** They are typed, and
  "not" passes a missing field. So exclusions are sent exactly. One test
  differs: a stored null counts as present.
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
  version 3, and ten scripts. No AWS account was used. Local is not the
  service, and section 12 says where it is known to differ.
- seneca-dynamo-store at commit `c681d24`, read, and run unchanged against
  Local with a stand-in for Seneca that logged each call.

## 3. What a request can do

"Ran" means a script confirmed the fact on Local. Otherwise the
documentation is the only source.

| Fact | Source | Ran |
|---|---|---|
| A Query's key condition is an equality on the partition key, and one test at most on the sort key: equal, less, greater, between, or begins with. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | yes |
| "Not equal", "one of", "or", "not" and "contains" are refused in a key condition. | not stated on the page | yes |
| A filter is made after the read. A Query "consumes the same amount of read capacity, regardless of whether a filter expression is present". | [filter expressions](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Query.FilterExpression.html) | yes: 24 units both ways |
| One page reads 1 MB at most, counted before the filter. A page can be empty and still carry a key to continue from. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | Local differs on the 1 MB |
| `Limit` counts the items read, and not the items returned. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | yes: 10 read, 1 returned |
| A filter can test equal, not equal, ranges, "one of" up to 100 values, "and", "or", "not", present, missing, a type, "begins with" and "contains". An expression holds 300 operators and 4 KB at most. | [operators](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Expressions.OperatorsAndFunctions.html), [limits](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Constraints.html) | yes |
| The filter of a Query on an index may not name that index's own key attributes. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | yes |
| A key attribute is a string, a number or a binary. A boolean, a null, a list and a set are refused. | [indexes](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/GSI.html) | yes |
| A table has 20 global secondary indexes by default. A read of one is eventually consistent, and no other kind is offered. | [quotas](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/ServiceQuotas.html), [consistency](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/HowItWorks.ReadConsistency.html) | yes |
| An index holds an item only where every key attribute of the index is present. | [indexes](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/GSI.html) | yes |
| An index projects its keys, some attributes or all of them. A Query on it cannot fetch what it does not project. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | yes |
| An index key can hold several attributes: four for the partition key and four for the sort key. Every partition attribute is given by equality. Sort attributes are given left to right, with a range last. | [multi-attribute keys](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/GSI.DesignPattern.MultiAttributeKeys.html), [announced 2025-11-19](https://aws.amazon.com/about-aws/whats-new/2025/11/amazon-dynamodb-multi-attribute-composite-keys-global-secondary-indexes) | yes, on Local |
| There is no offset. A page continues from the key of the last item read. | [paging](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Query.Pagination.html) | yes |
| A count costs what reading the items costs. | [Query](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_Query.html) | yes: 24 units |
| A strongly consistent read costs one unit for each 4 KB, and an eventually consistent read half. A Query adds the sizes and then rounds. A batch read by key rounds each item, and takes 100 items. | [capacity](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/read-write-operations.html), [batch read](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_BatchGetItem.html) | yes |
| A write can carry a condition on the stored item, in the grammar of a filter. On refusal it can return the stored item. An update with no condition, of an id that is not stored, creates the item. | the runs alone | yes |
| A write whose condition fails is still charged. | [capacity](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/read-write-operations.html) | no |
| A Scan "reads every item in a table or a secondary index", and a filter does not reduce its charge. An IAM policy can deny the action `dynamodb:Scan`. | [Scan](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Scan.html), [IAM actions](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazondynamodb.html) | no |
| A PartiQL select scans where it gives no equality or "one of" on the partition key. An IAM policy can deny that case. | [PartiQL and IAM](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/ql-iam.html) | no |
| On demand in us-east-1, a million read units cost $0.125 and a million write units $0.625. | [pricing](https://aws.amazon.com/dynamodb/pricing/on-demand/), from its worked examples | no |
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
- A keyed Query is **exact** when its key condition holds the whole of its
  condition. Every item it reads is returned.
- Otherwise it is **filtered**. It reads the whole of its key range and
  returns part.

A filtered Query is cheap where its key range is small, and DynamoDB keeps
no figures that would say so. So the plugin cannot tell a cheap filter from
a dear one before the read. A budget for each request is what bounds the
cost.

## 5. The planning rule

Proposed. Everything it needs is known before the store is read: the keys
and indexes declared for each kind of entity, the application's query, the
completed context, and the policy's condition as plan.md section 6 works it
out. That condition is an "or" of clauses. Each clause is an "and" of pairs
on stored fields, with its exclusions.

1. **Fixed pairs.** A clause is joined with the context's pairs and with the
   equality pairs of the application's query. A pair with a string or a
   number as its value is a fixed pair.
2. **A key for each clause.** A clause is planned on the table, or on an
   index, whose every partition attribute has a fixed pair. Among those, the
   one whose sort attributes take the most fixed pairs is chosen, and
   declaration order breaks a tie. The application may name the index in its
   place.
3. **The filter.** What the key condition does not hold goes into the filter
   of that Query: the other pairs, "one of", and the exclusions. A pair on a
   derived value, or on a record that hangs off the entity, is left to the
   final check, as now.
4. **No key, no read.** Where a clause has no table or index that it can be
   planned on, the request is refused. The error names the kind of entity
   and the fields that would need an index. Nothing is read.
5. **Clauses that share a key share a Query.** Their conditions are joined
   by "or" in its filter.
6. **Several Queries are merged.** Duplicates are dropped by id. An ordered
   list needs every Query of the plan to end in the same sort attribute, and
   the plugin then merges sorted streams. Without that, an order is refused.
7. **A budget and a cursor.** A request has a budget of read units, from the
   configuration. A list reads until it has the number asked for, or its key
   ranges end, or the budget is spent. It then returns what it has, with a
   cursor that holds one key for each Query. The end of a list is a reply
   with no cursor. A number of rows to skip is refused, since DynamoDB has
   no offset.
8. **A count.** A count is given by the store only where one exact Query
   answers it. Otherwise the keys are read and counted within the budget, or
   the count is refused.
9. **The final check stays.** Every item returned is checked, as plan.md
   requires. The index projects the fields that the check reads, or the
   items are read from the table by key in a batch.

The scope rule of contexts.md is what makes step 2 work. Each clause comes
from one actor, and begins with the ids of the scope that the actor is held
in. An index on `org_id`, and one on `org_id` with `project_id`, then key
every clause of an organisation's role and of a project's role.

A clause from an actor that is held everywhere, such as a group of support
staff, begins with no id. It is keyed only by the context or by the
application's query. So a list of every issue in every organisation is
refused, and support staff name an organisation first. That is the outcome
wanted here.

The plain check has the same limit on this store. It reads every entity that
the application's query matches, and where that query gives no key, the read
is a scan. So on DynamoDB a store may refuse, and parity is stated so:
wherever the planned read answers, it gives the list that the plain check
gives.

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
| is present | all but the missing field: **the null as well** |

- **Equality and "one of" are as strict as the specification.** A value of
  one type never equals a value of another, and a missing field fails the
  test.
- **"Not" is as the specification has it.** It passes a missing field, a
  null, a list and a value of another type. So an exclusion goes into a
  filter exactly. DynamoDB is neither the store that compares loosely nor
  the one where a null fails every test, which are the two cases plan.md
  section 7 guards against.
- **"Is present" differs.** The specification counts a string, a number and
  a boolean as a value. DynamoDB counts a stored null, a list and a map as
  present. So "is present" is sent as a test of the attribute's type: a
  string, a number or a boolean.
- **A boolean cannot key.** `@confidential: true` and `@public: true` filter
  exactly and key nothing. To key such a pattern, the entity carries a
  **helper attribute**: a string or a number that the plugin writes when the
  entity is saved, present only where the pattern's pairs hold. An index on
  it then holds those entities alone.
- **A list cannot key.** "`watcher_ids` contains the actor's id" filters
  exactly and keys nothing. To key it, the application keeps one item for
  each watcher, in a collection of the actor's own.
- **Helper tokens as a list do not work here.** plan.md section 6 proposed
  one list of tokens on each entity. DynamoDB cannot index a list. Each set
  of fields needs its own helper attribute and its own index, out of the 20
  that a table has.

## 7. An index trails the table

A read of an index is eventually consistent. Amazon says a change reaches
the index "within a fraction of a second, under normal conditions", and
gives no upper bound.

So a list read from an index can miss an entity saved a moment ago, and can
show an entity as it was. The final check then runs on what the index
showed. An issue made confidential a moment ago can still be listed, once.

- **Accept it.** The store's contract says that a list is as fresh as its
  index. Parity is stated against the state that the index shows.
- **Read again.** Each item the index returns is read from the table by key,
  with a consistent read, before it is checked. That costs one read unit
  more for each item of 4 KB or less. An entity that the index has not yet
  received is still missed.

Proposed: the first, with the second as a setting for a kind of entity that
needs it. A load by id, and every write, go to the table and are not
affected.

## 8. One entity

| Way | Calls | Cost for 1 KB | What it checks |
|---|---|---|---|
| Read by key, check in memory | one read | 0.5 units, or 1 if consistent | everything, derived values too |
| Read, check, then write on the condition that a version is unchanged | one read, one write | 0.5 read units and 1 write unit | everything, and nothing changes in between |
| A write that carries the access condition | one write | 1 write unit, charged on refusal too | pairs on the entity's own fields alone |
| A transaction that also tests another record | one transaction | 2 units for each item | adds a pair such as `@project.archived` |

- Proposed: an update and a remove read first, check, and write on a
  version. This closes the gap between the check and the write that plan.md
  section 10 names, and a store that can do it is asked to.
- A condition tests the stored item alone. The updated entity is checked in
  memory, on the values about to be written.
- Every update carries the condition that the id is stored. Without it, an
  update of an id that is not there creates an item.
- A write that carries the access condition saves the read. It suits a
  remove of every match, where the keys come from an index and nothing else
  is wanted of the items. On refusal the stored item can be returned, which
  tells "refused" from "not found".

## 9. The eleven requests

These are the requests of [queries.md](queries.md), planned by the rule. The
figures assume issues of 1 KB, eventually consistent reads, a project of
2,000 issues, and the four indexes below, each projecting every attribute.
`public_k` is a helper attribute, written only where `public` is true.

| Index | Partition attributes | Sort attributes |
|---|---|---|
| `by_project` | `org_id`, `project_id` | `state`, `created` |
| `by_reporter` | `org_id`, `user_id` | `created` |
| `by_assignee` | `assignee_id` | `org_id`, `created` |
| `public_in_org` | `org_id`, `public_k` | `created` |

| Request | Plan | Read units |
|---|---|---|
| 1. Assigned, this project | `by_assignee` on `u0` and `o0`; filter on `project_id` | 40 read: 5 |
| 2. Mine, all projects | `by_reporter` on `o0` and `u0`; filter "not confidential, or in `p0`" | about 40 read: 5 |
| 3. Open, paged | `by_project` on `o0`, `p1` and `open`, newest first; filter "not confidential" | about 23 read for 20: 3 a page |
| 4. Count of open | the Query of 3, as a count | 500 read: 62.5 |
| 5. Load by id | a read by key | 0.5 |
| 6. Assigned, every organisation | two Queries on `by_assignee`, for `o0` with a filter and for `o1`, merged by `created` | 40 and 10 read: 6.5 |
| 7. Guest in `o1` | `public_in_org` on `o1`, and `by_assignee` on `u0` and `o1`, merged | about 4 a page; 26.5 for all 210 |
| 8. Derived value decides | `by_project` on `o0` and `p1`, every issue checked in memory | 2,000 read: 250, within the budget |
| 9. Update and move | a batch read of the issue and its project, then a write on a version | 1, and 1 write unit, and 2 more for each index whose key changes |
| 10. Remove closed | `by_project` on `o0`, `p0` and `closed`, then a conditional remove of each | 1,500 read: 187.5, and the write units |
| 11. Project report | none | 0 |

- **Request 4** shows what a count costs. An application that shows counts
  keeps a counter.
- **Request 6** cannot be one Query with `org_id` in a filter. `org_id` is a
  key of that index, and a filter may not name it.
- **Request 8** is the dear one, as it was in queries.md. A grant on a
  derived value with no declared condition reads the whole project. Kept as
  one item for each watcher, the same list is one small Query.
- **Request 10** would read a fifth as much from an index that projects keys
  alone.

As the store stands, requests 2, 3, 4, 6, 7, 8 and 10 would each be a Scan
of the whole table.

## 10. seneca-dynamo-store today

Read at commit `c681d24`, and run.

- **A list is a Scan by default.** It is a Query only where the first
  declared index whose partition key is in the query also has its sort key
  in the query, or has none, or has it named in `sort$`. A list by `org_id`,
  with an index on `org_id` and `project_id` declared, was sent as a Scan.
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
  date.

What the plan needs of a store for DynamoDB:

1. keys and indexes declared with several attributes, and checked against
   the table when the service starts;
2. a list that is given planned Queries: an index, a key condition, a filter
   with "or", "not", "one of", present and missing, an order, a limit and a
   cursor;
3. no Scan, unless a setting allows one for a named kind of entity;
4. a budget for each request, and a cursor in the reply;
5. a write on a condition, and the id tested on every update;
6. a consistent read where it is asked for, and a batch read by key.

The entity API leaves this to each store. Its reference says: "Which
conditions and directives a store supports is up to the store". A query
object cannot state a plan. So this is a new interface between the plugin
and a store, which seneca-dynamo-store would implement, or it is a new
store.

## 11. The plugin's own records

[loading.md](loading.md) says what is stored. On DynamoDB the records fit
one small table.

- **The reach of a user, flat.** One item for each actor reached, under the
  user's id as the partition key. For a user who reaches 19 actors, one
  Query reads about 3 KB: 0.5 read units and one round trip. Walking the
  memberships level by level costs about 10 units and three round trips.
- **What the flat copy costs.** A membership written high up changes the
  reach of every user below it. A role of 10,000 users that joins a group is
  10,000 writes: about 10,000 write units, under a cent, and some seconds of
  work. Proposed: the items are written first and the version of each reach
  last, so a reach is never read half written.
- **Policies.** One item for each version of a stored policy, read by key in
  a batch. A process keeps each version, so it reads each once.
- **The read at the gateway.** The version of the reach, the number that
  changes when a policy is published, and the records of the actors that the
  context names: one batch read of about four small items. That is 2 read
  units for each request, or about $0.25 for a million requests.
- **One number for all policies is a hot key.** Every request reads the same
  item, and one key takes about 3,000 read units a second. Above that rate
  the number is kept for each organisation, or each gateway process reads it
  once a second at most.
- **Change notices.** A stream of the table's changes arrives in order for
  each item, in what Amazon calls near-real time, with no figure given. It
  can carry change notices, with a bounded delay as the guard.

## 12. Checks, and what was not verified

**At start-up.** The plugin describes each table and compares it with what
is declared: the type of each key attribute, the keys and the projection of
each index, and that each index is active. It then tries each stored policy
against the declared indexes, and reports a pattern that no index can key.

**Outside the code.** The role that the service runs as is denied
`dynamodb:Scan` on the tables and their indexes, and denied a PartiQL select
that would scan. A scan is then a failed call, and not a bill. Local does
not apply IAM, so this was not run.

**Not verified.**

- Every figure for read units on the service itself. Local does not cut a
  page at 1 MB read before a filter, and charges nothing for a Query that
  finds nothing.
- Multi-attribute keys on the service, as against Local and the
  documentation.
- How far an index or a stream trails the table. No figure is published.
- The charge for a refused condition, which is from the documentation alone.
- The prices, which were read from worked examples on the pricing pages.
- The order of strings that hold characters outside the Basic Multilingual
  Plane. It matters only for a range in the application's own query.

## 13. What this changes in the plan

- **plan.md section 6, limits.** "Reads on until it has enough" has no
  bound. On this store a list reads within a budget and may return a short
  page with a cursor.
- **plan.md section 6, helper fields.** A list of tokens cannot be indexed
  here. A helper is one string or number for each set of fields, with its
  own index.
- **plan.md section 7, the store's contract.** A store may refuse a request
  it cannot answer from a key. A store's index may trail its table.
- **plan.md section 8, the Lean.** The model of a store gains declared keys,
  a plan as a list of keyed reads, and "refused" as an outcome. The theorem:
  where a plan answers, its merged and checked list is the plain check's
  list. A second theorem says when a plan exists, in terms of the declared
  keys and the fixed pairs, so that a policy can be tested against a store's
  indexes before it is used.

## 14. Questions this raises

These add to the questions of [README.md](README.md). All stay open.

1. **Is a list that cannot be keyed refused?** Proposed: yes, before the
   store is read, with an error that names the index it lacks.
2. **Is a filtered read allowed, and within what budget?** Proposed: yes,
   within a budget of read units for each request, set in the configuration.
3. **May a page be short?** Proposed: yes. The end of a list is a reply with
   no cursor, and a number of rows to skip is refused on this store.
4. **May a list be as out of date as an index?** Proposed: yes by default,
   with a second read from the table as a setting.
5. **Is seneca-dynamo-store changed, or is a new store written?** Proposed:
   a new interface for planned reads, which that store then implements.
6. **One table for each kind of entity, or one for all?** Proposed: one for
   each kind, as now. Each kind then has 20 indexes of its own.
7. **Does the plugin write helper attributes?** Proposed: yes, where the
   configuration declares one for a kind of entity. Each costs an index, and
   a write unit on a save that changes it.
