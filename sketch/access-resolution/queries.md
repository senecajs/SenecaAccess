# Queries: a worked example of the plan

This is a working paper. It illustrates [plan.md](plan.md) with a small
issue tracker and eleven requests, each taken through the plan's steps.
Nothing in it is adopted. Where the plan says "proposed", this paper follows
the proposal as it was first written: every policy is merged in every
context, and each pattern names the ids of where it holds. The maintainer
has since set the direction that an operation context adds policies. [The
same requests under the scope rule](#the-same-requests-under-the-scope-rule)
says what that changes here: the set-up, and none of the answers.
[dynamodb.md](dynamodb.md) section 9 plans each request on DynamoDB.

## Set-up

The kinds of actor are `user`, which is built in, and `org`, `project` and
`team`. Their ownership fields are `user_id`, `org_id`, `project_id` and
`team_id`.

The entity `issue` carries `org_id`, `project_id` and `user_id`, the
reporter. Its plain fields are `assignee_id`, `state`, `confidential`, a
boolean, `public`, a boolean, and `created`. The entity `comment` carries
`org_id`, `project_id` and `user_id`, and has the plain field `issue_id`.

User `u0` is a member of team `t0` and of org `o0`. It is also a member of
`g1`, an actor of kind `team` that stands for the guests of org `o1`. `g1`
is a member of `o1`, so `u0` reaches `o1` and can work in it. `o1` itself
owns the policy that grants nothing. What its members may do is owned by
another actor, which `u0` does not reach. Org `o0` is a member of each of
its projects, `p0`, `p1` and `p2`, so everyone who reaches `o0` can work in
them, and the projects own the policy that grants nothing. The actor context
of `u0` is `u0`, `t0`, `o0`, `g1`, `o1` and the three projects, so every
context below is valid. The policy that applies is the merge of what each
owns, whatever the operation context is (`Policy.merge`).

| Owner | Name | Pattern |
|---|---|---|
| `o0` | A1 | `{ sys: 'entity', cmd: 'load', name: 'issue', @org_id: 'o0' }`, excluding `{ @confidential: true }` |
| `t0` | T1 | `{ sys: 'entity', cmd: 'load', name: 'issue', @org_id: 'o0', @project_id: 'p0' }` |
| `t0` | T2 | `{ sys: 'entity', cmd: 'save', name: 'issue', @org_id: 'o0', @project_id: 'p0', @project.archived: false }` |
| `t0` | T3 | `{ sys: 'entity', cmd: 'remove', name: 'issue', @org_id: 'o0', @project_id: 'p0', @state: 'closed', @project.archived: false }` |
| `t0` | T4 | `{ role: 'report', cmd: 'project', $org: 'o0', $project: 'p0' }` |
| `g1` | G1 | `{ sys: 'entity', cmd: 'load', name: 'issue', @org_id: 'o1', @public: true }` |
| `g1` | G2 | `{ sys: 'entity', cmd: 'load', name: 'issue', @org_id: 'o1', %assignee: true }` |

The exclusion of A1 sits inside the policy of `o0`. It takes nothing away
from T1, so the team sees the confidential issues of `p0`. `u0` owns the
policy that grants nothing. The application declares one condition:
`%assignee: true` holds only where `assignee_id` equals the actor's id.
`$org` and `$project` are the system values the plan proposes.

For a list, each entity is checked as a load, with the load message and not
the list message (`Policy.mem_visible_iff_load`). So the known message pairs
are `sys: 'entity'`, `cmd: 'load'` and `name: 'issue'`, and every pattern
for another command drops out of a list at once.

## The requests

### 1. My assigned issues in this project

- **Request.** `u0`; context `org: o0`, `project: p0`; a list of issues;
  query `assignee_id: 'u0'`.
- **Patterns left.** A1 and T1. G1 and G2 contradict the context's org.
- **Context's condition.** `org_id` equals `o0` and `project_id` equals
  `p0`.
- **Policy's condition.** The context settles every pair of T1 on the
  issue's own fields. T1 is left as a pattern with no pair, so the policy's
  part is true of every issue.
- **Sent.** `assignee_id: 'u0'`, `org_id: 'o0'`, `project_id: 'p0'`.
- **Final check.** Runs on each issue, and passes each through T1.
- **Exact.** Yes. Every issue within the context is allowed by T1.
- **Limit, order, count.** The store may apply all three.

The query on `assignee_id` comes from the application and grants nothing. An
index on `org_id`, `project_id` and `assignee_id` makes this cheap.

### 2. My issues over all projects

- **Request.** `u0`; context `org: o0`; a list; query `user_id: 'u0'`.
- **Patterns left.** A1 and T1.
- **Context's condition.** `org_id` equals `o0`.
- **Policy's condition.** `confidential` is not `true`, or `project_id`
  equals `p0`.
- **Sent.** `user_id: 'u0'`, `org_id: 'o0'`, and the policy's condition.
- **Final check.** Runs on each issue.
- **Exact.** Yes, on a store with "or" and "not". A store without "not" is
  sent `user_id` and `org_id` alone, which is sound and not exact.
- **Limit, order, count.** The store applies them only where exact.

A confidential issue that `u0` reported in project `p1` is not listed.
`user_id` names the reporter, and the reporter's ownership grants nothing.
An index on `org_id` and `user_id` makes this cheap.

### 3. Open issues of project p1, 20 to a page, newest first

Team `t0` has no grant on `p1`.

- **Request.** `u0`; context `org: o0`, `project: p1`; a list; query `state:
  'open'`, ordered by `created` descending, limit 20.
- **Patterns left.** A1. T1 contradicts the context's project.
- **Context's condition.** `org_id` equals `o0` and `project_id` equals
  `p1`.
- **Policy's condition.** Not (`confidential` equals `true`). A1's exclusion
  has every pair on the entity's own fields, so it takes out the entities it
  matches.
- **Sent.** `state: 'open'`, `org_id: 'o0'`, `project_id: 'p1'`, and the
  exclusion.
- **Final check.** Runs on each of the 20 issues.
- **Exact.** Yes, on a store that makes the test under "not" exactly as the
  specification does. An issue with no `confidential` field is allowed,
  because an exclusion on an absent field is not met. So is one whose
  `confidential` holds the string `'true'`. A store that would drop the
  first is sent "is missing, or is not". A store that would drop the second
  compares loosely, and is sent the condition without the exclusion, which
  is sound and not exact.
- **Limit, order, count.** The store sorts and limits. The next page
  continues from the last issue returned, by `created` and id, as SpiceDB
  advises for its own lists, in place of a count of rows to skip.

An index on `org_id`, `project_id`, `state` and `created` makes this cheap.

### 4. A count of the open issues of p1

- **Request.** As in 3, asking for a count.
- **Patterns left, conditions and sent.** As in 3.
- **Final check.** None runs, because the count reads no entity. The count
  rests on the condition being exact.
- **Exact.** Yes, as in 3.
- **Limit, order, count.** A count from the store is safe here. Where the
  condition is not exact, the store's count includes confidential issues,
  and tells `u0` how many it may not see. Then every issue is read and
  checked, and the passing ones are counted.

The index of request 3 serves the count.

### 5. Load one issue by id

- **Request.** `u0`; context `org: o0`, `project: p0`; a load of issue `i7`.
- **Patterns left.** A1 and T1. G1 and G2 contradict the context, so they
  cannot match an entity within it. Some patterns can still match, so there
  is no answer before the read. A load of a comment leaves no pattern, and
  is refused without reading the store.
- **Context's condition and policy's condition.** Not used: the store is
  read by id.
- **Sent.** A read of `i7`. The check uses its ownership fields `org_id` and
  `project_id`, and `confidential`, the one other field that the patterns
  left name.
- **Final check.** `i7` lies in project `p2`. It is not within the context,
  and is refused although A1 would allow it.
- **Exact.** Not a list.
- **Limit, order, count.** None.

The store's index on id makes this cheap. A kept entity saves the read.

### 6. My assigned issues across every organisation

- **Request.** `u0`; context names no org and no project; a list; query
  `assignee_id: 'u0'`.
- **Patterns left.** A1, T1, G1 and G2.
- **Context's condition.** None.
- **Policy's condition.** The "or" of four clauses: `org_id` is `o0` and
  `confidential` is not `true`; `org_id` is `o0` and `project_id` is `p0`;
  `org_id` is `o1` and `public` is `true`; `org_id` is `o1` and, from the
  declared condition, `assignee_id` is `u0`. With the query, the last clause
  comes to `org_id` is `o1`.
- **Sent.** A store with "or" takes the query and the condition at once. A
  store without "or" takes one query for each clause, and the results are
  merged by id. A store with "one of" alone can be sent `org_id` one of
  `o0`, `o1`, which every clause implies.
- **Final check.** Runs on each issue, and works out `%assignee` for the
  issues of `o1`.
- **Exact.** No. The declared condition holds one way only.
- **Limit, order, count.** The implementation reads on until it has enough.
  Each query for a clause is sorted, and the results are merged in order.

An index on `assignee_id` and `org_id` makes this cheap.

### 7. A guest lists the issues of o1

- **Request.** `u0` as a guest; context `org: o1`; a list; no query.
- **Patterns left.** G1 and G2. A1 and T1 contradict the context's
  condition, and drop out. The policy of `o0` is still merged, but its pins
  keep it out of `o1`.
- **Context's condition.** `org_id` equals `o1`.
- **Policy's condition.** `public` equals `true`, or `assignee_id` equals
  `u0` from the declared condition.
- **Sent.** The context's condition and the "or". Without "or", two queries,
  or `org_id: 'o1'` alone.
- **Final check.** Runs on each issue.
- **Exact.** No, for the same reason as in 6.
- **Limit, order, count.** Read on. No count from the store.

Indexes on `org_id` with `public`, and on `org_id` with `assignee_id`, make
this cheap. A helper token for the set `org_id`, `public` serves G1 as one
value.

### 8. A list that a derived value decides

Here the policy of `o0` gains A2, `{ sys: 'entity', cmd: 'load', name:
'issue', @org_id: 'o0', %watcher: true }`. It is merged beside A1, and
outside A1's exclusion, so a watcher of a confidential issue sees it. No
condition is declared for `%watcher`.

- **Request.** `u0`; context `org: o0`, `project: p1`; a list of issues; no
  query.
- **Patterns left.** A1 and A2.
- **Context's condition.** `org_id` equals `o0` and `project_id` equals
  `p1`.
- **Policy's condition.** A2's pair on `%watcher` gives no condition, and
  the context settles its pair on `org_id`. A2 is left as a pattern with no
  pair, so the policy's part is true of every issue.
- **Sent.** The context's condition alone.
- **Final check.** Works out `%watcher` for every confidential issue of
  `p1`.
- **Exact.** No.
- **Limit, order, count.** Read on. A count needs every issue checked.

A2 would make requests 2, 3 and 4 the same: one grant on a derived value
with no declared condition widens every list to the context. A declared
condition narrows only where a stored field of the issue limits the derived
value. If the application keeps a field `watched`, true while any actor
watches, it can declare that `%watcher: true` holds only where `watched` is
`true`. The condition becomes "not confidential, or watched", which is sound
and not exact. A helper field cannot help. It is worked out from the issue's
own fields, and says nothing about any actor. A list that the application
keeps on the issue can. If the issue holds `watcher_ids`, the application
can declare that `%watcher: true` holds exactly where that list contains the
actor's id. The condition is then exact on a store that can test it. Without
such a field, a list of the issues `u0` watches is narrowed by the
application's own query, `id` one of the ids it holds, and each issue is
still checked.

### 9. Change the assignee, and move an issue

- **Request.** `u0`; context `org: o0`, `project: p0`; `{ sys: 'entity',
  cmd: 'save', name: 'issue' }` on issue `i3`, which is stored, so the save
  is an update.
- **Patterns left.** T2.
- **Context's condition and policy's condition.** Not used: `i3` is read by
  id.
- **Sent.** A read of `i3`, and of the record of its project.
- **Final check.** Both the stored and the updated issue are checked
  (`Policy.allowsEntity_stored_of_update`,
  `Policy.allowsEntity_updated_of_update`). Each must be within the context,
  and T2 must allow each, with `@project.archived` false. A new
  `assignee_id` changes neither, so the update passes. A derived value would
  be worked out for each of the two.
- **The move.** An update that sets `project_id: 'p3'` is refused: the
  updated issue is not within the context. In a context that names only
  `o0`, it is refused too, because T2 pins `project_id` to `p0`.
- **Limit, order, count.** None.

The store's index on id makes this cheap.

### 10. Remove every closed issue of p0

- **Request.** `u0`; context `org: o0`, `project: p0`; a remove of every
  issue matching `state: 'closed'`. It becomes a list, a check of each issue
  as a remove, and a remove of each that passes.
- **Patterns left.** T3, on the remove message.
- **Context's condition.** `org_id` equals `o0` and `project_id` equals
  `p0`.
- **Policy's condition.** `state` equals `closed`. The pair
  `@project.archived: false` is on a record that hangs off the issue, and
  gives no condition.
- **Sent.** `state: 'closed'`, `org_id: 'o0'`, `project_id: 'p0'`.
- **Final check.** Reads the record of `p0` once for the whole list, and
  checks each issue. If `p0` is archived, every remove is refused.
- **Exact.** No, because the record's pair is unread. Where the application
  passes the record of `p0` once for the whole request, as it would with
  every issue, the pair is known before the store is read. An archived
  project then leaves no pattern, and the store is not read. Where the
  project is not archived, the condition is exact.
- **Limit, order, count.** None asked.

An index on `org_id`, `project_id` and `state` makes this cheap.

### 11. Run the project report

- **Request.** `u0`; context `org: o0`, `project: p0`; `{ role: 'report',
  cmd: 'project' }`. The message names no entity.
- **Patterns left.** T4, with `$org` as `o0` and `$project` as `p0`.
- **Context's condition and policy's condition.** None: nothing is listed.
- **Sent.** Nothing to the store for the check.
- **Final check.** The message check, which T4 allows.
- **Exact.** Not a list.
- **Limit, order, count.** None.

When `u0` works as a guest in `o1`, the core fills `$org` as `o1`, and T4
refuses. Without the system values, T4 would be `{ role: 'report', cmd:
'project' }`. The policy of `t0` is merged in every context, so `u0` could
run the report while working in `o1`, and the action would report on the
context's project. A message key such as `project: 'p0'` pins what the
sender wrote, and not the context that the action works in. A prepared
router for each actor answers this request without the store.

## Summary

| Request | Narrowing from | Exact | Store must support |
|---|---|---|---|
| 1. Assigned, this project | context, query | yes | equality |
| 2. Mine, all projects | context, policy | yes | equality, "or", "not" |
| 3. Open, paged | context, exclusion | yes, where "not" is exact | equality, "not" |
| 4. Count of open | context, exclusion | yes, where "not" is exact | equality, "not", count |
| 5. Load by id | id | not a list | equality |
| 6. Assigned, every org | policy, declared condition | no | "or", or "one of" |
| 7. Guest in o1 | context, declared condition | no | equality, "or" |
| 8. Derived value decides | context only | no | equality |
| 9. Update and move | id | not a list | equality |
| 10. Remove closed | context, policy | no | equality |
| 11. Project report | system values | not a list | nothing |

## The same requests under the scope rule

[contexts.md](contexts.md) proposes that a policy holds only inside the
scope of the actor that owns it. The set-up then reads as follows. The kind
`team` is plain here: no entity carries `team_id`, so `t0` and `g1` are
placed by their records alone. The organisations `o0` and `o1` have records,
and the records of `p0`, `p1` and `p2` hold `org_id: 'o0'`.

| Actor | Its record holds | Its scope | Stored patterns |
|---|---|---|---|
| `o0` | | org `o0` | A1: `{ sys: 'entity', cmd: 'load', name: 'issue' }`, excluding `{ @confidential: true }` |
| `t0` | `org_id: 'o0'`, `project_id: 'p0'` | org `o0`, project `p0` | T1 to T4 with no `@org_id`, `@project_id`, `$org` or `$project` |
| `g1` | `org_id: 'o1'` | org `o1` | G1 and G2 with no `@org_id` |

- **No pattern names an id.** The ids come from the record of each owner,
  when its policy is built.
- **Two memberships go.** The scope of `g1` is org `o1`, from its record, so
  `g1` need not be a member of `o1`. `o0` need not be a member of its
  projects. Each context above is consistent, by the records of the
  organisations and the projects.
- **Every condition and every answer is the same.** The clauses of requests
  2, 6 and 7 are the ones written above, since building adds the ids that
  the patterns there name.
- **Request 7.** The policies of `o0` and `t0` are not in force in `o1`, and
  are not loaded.
- **The reporter moves to a plain field.** By the ruling of 2026-12-11 on
  the kind `user`, an entity that an organisation owns does not carry
  `user_id`. An issue and a comment then hold their reporter in a plain
  field. Request 2 asks for that field, and its index is on `org_id` and
  that field. Its answer and its cost are the same, since the reporter's
  ownership granted nothing. The set-up above is as it was first written.
- **Request 9.** In a context that names only `o0`, the move to `p3` is
  refused because T2 is in force for an issue of `p0` alone. The stored
  issue passes and the updated one does not.
- **Request 11.** T4 is `{ role: 'report', cmd: 'project' }`. The message
  lies in the scope of `t0` only where the completed context gives `o0` and
  `p0`. A context that names `p0` alone is completed with `o0`, and the
  report is allowed there too.

The specification works this set-up and the eleven requests as examples, in
[`spec/SenecaAccess/TrackerExamples.lean`](../../spec/SenecaAccess/TrackerExamples.lean).
Its README says what they show, under [A worked example: an issue
tracker](../../spec/README.md#a-worked-example-an-issue-tracker). Each
condition and each answer there is the one written above, and the conditions
of requests 1, 2 and 3 are shown exact for every issue of the request. The
examples differ in five places. They make the two points of request 9 with a
move to `p1`: the set-up keeps no record of a project `p3`, and by statement
37 of plan.md section 1 a save that names an actor with no record is
refused. They add a project `q0` of `o1` for the issues of `o1` to lie in.
They name the reporter's plain field `reporter_id`. They take a limit of two
where request 3 has a page of twenty. And they have the application work out
`%assignee` for an issue that is open and is assigned to `u0`, where this
paper does not say for which issues it does. The README also says what of
this paper the examples do not work.

## What the examples show

- The operation context alone makes a list cheap where one grant covers the
  whole context, as T1 covers `p0` in request 1.
- The policy's condition is needed where an exclusion applies or the context
  names less, as in requests 2, 3, 6 and 7.
- A grant on a derived value narrows nothing without a declared condition,
  and one such grant widens every list to the context. A helper field cannot
  carry a fact about an actor. A list that the application keeps on the
  entity can, through a declared condition.
- A declared condition gives soundness and not exactness, so those lists
  read on for a limit and check every entity for a count.
- In the first draft, pins on ownership fields and on `$org` and `$project`
  keep the policy of one context out of another. Under the scope rule the
  building of a policy adds them. Being within the context only refuses, as
  in requests 5 and 9.
- No request skips the final check on an entity it reads. A count from the
  store is the one answer that reads no entity, so it rests wholly on
  exactness.
