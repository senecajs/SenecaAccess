# Coverage: the access rule tried on permission models

Each analysis here takes a permission model from outside, builds it with
the access rule as it stands, and says how much of the model the rule
decides. The Lean is under `SenecaAccess/Coverage/`. Every example in it is
a proof, so the build fails if a claimed answer is wrong.

## What is tested

The rule is the one [this specification](../../README.md) states,
unchanged:

- A pattern asks for exact values, or with the star, for a key to have a
  value at all.
- A permission is a set of patterns. A policy grants permissions, merges
  them, and excludes from them.
- The entity check gathers the message, the facts about the actor and the
  facts about the entity into one query, and puts it to the policy. It is
  made for `load`, `remove`, `create` and `update`, and for any other
  message about an entity. A list is the read check on each entity.
- A key says which source it reads by its mark
  ([Keys](../../README.md#keys)): no mark for a key of the message, `@`
  for a field of a stored record, and `%` for a value the application
  derives. No analysis uses a `$` key, as none is defined.

No analysis changes the rule. Where the rule falls short, the failing is
stated, and it is not fixed.

Coverage is what is measured, and not cost. A check is made fresh each time
it is needed, with nothing cached, and for one entity at a time.

The five analyses listed at the end of this page were made before a key
said which source it reads. Each is redone on this method by a change of
its own. [The analyses](#the-analyses) says which method each is on, and
how the earlier method differs.

## What the application does

The rule answers one question: does this policy allow this query? The
specification leaves to the application what comes before the question,
and which questions are asked. An analysis may use that only as far as this
section allows.

**It builds the policy of the actor.** The policy is built from the records
that say what the actor holds: roles, memberships, shares, grants, tokens.

- Each record gives patterns that are fixed by the kind of record, with the
  values of that record written in. A membership of an organisation gives
  patterns that name that organisation. This is how "their own" is said:
  the rule cannot relate two facts (`Policy.no_policy_relates_two_keys`),
  so the policy of each actor names the actor. The same holds of two
  fields of one entity. A policy cannot check that the folder an entity
  names is in the project it names, so a pattern that turns on both
  writes both values in, from the record that gives it.
- A key is fixed by the kind of record, and holds no data. The id of an
  organisation, a channel or a person is a value, and is never part of a
  key. Every key follows the grammar, so each policy is well formed
  (`Policy.WellFormed`), and an analysis proves that of the policies its
  examples use.
- A value written in from a record is never the text `*`, which a pattern
  reads as the star. The application sees to that, by a mechanism of its
  own choice: see
  [Escaping the star](../../README.md#escaping-the-star).
- A record may take away as well as give. A suspension gives an exclusion,
  and so does a review the actor has already written, where the model
  allows one review of a product.
- A stored link may be followed from one record to the next: from a team to
  its parent team, from a role to the roles it includes.
- The entity being checked is never used to build the policy.

Because the policy is built fresh at each check, a change of membership
takes effect at the next check.

**It gathers the facts.** The message, the facts about the actor and the
facts about the entity are each put as a query.

- **The message** is the Seneca message: the operation, the kind of
  entity, and whatever else the sender names, such as the workspace they
  act in. Its keys have no mark. Nothing in it is taken as a fact about a
  stored record. One key of it is true of the entity all the same: the
  kind of entity, as the store loads and writes the entity of the kind
  the message names.
- **Stored facts** are under `@`. The fields of the entity that is checked
  are under their own names, as `@status` is. The actor's record is under
  the name `actor`, as in `@actor.two_factor`. Any other record the check
  needs is under a name of its own: the organisation an entity belongs to,
  the channel a message is in, the membership the actor acts under, the
  settings in force. The application looks each one up and passes it as it
  is stored. It may follow a stored link from that record in turn, as from
  a project to the organisation it is in. A record reached that way is
  passed under a flat name of its own: the organisation's plan is
  `@org.plan`, and never `@project.org.plan`.
- **A fact about the request is passed with the actor.** How the actor
  signed in, whether with a second factor, which kind of credential made
  the call, and the address it came from, are facts the system
  establishes when it authenticates the call. The sender does not state
  them, so none is a key of the message. The application puts each among
  the fields of the actor's record for this check, as in
  `@actor.sign_in: sso`.
- **Each name is as the grammar says.** Each field of the entity that is
  checked has a field name, and so has each field of a record. The name
  of a record is a field name as well. No two records are passed under
  one name in one check, and no record passed with the entity is named
  `actor`. On those conditions the check reads each fact as it was passed
  (`gather_markField`, `gather_markRecordField`), and they can be checked
  from the names alone (`WellNamed`). An analysis lists the records it
  passes, with their names.
- **A stored fact has one value**: a string, a number or a boolean, of the
  type it is stored in. A field that holds a list is not a fact, and a
  list is not passed as one fact for each member.
- **A record that an exclusion tests is always passed.** A stored fact
  that is left out does not count as met. A pattern of an exclusion that
  tests a field of a named record does not match when the record is not
  passed, so it keeps nothing out. So wherever an exclusion tests a field
  of a record, the application passes that record with a value for the
  field. A yes or no field is passed as `true` or `false`, and is not left
  out to mean no. An analysis names each record its exclusions test. A
  grant may also ask with the star that the tested field has a value, and
  a check made without the record is then refused. Some records rightly
  lack a field, as an order placed by a guest has no customer. The grant
  then asks for another field of the record, one that every such record
  has. A check made without the record is still refused, and the
  exclusion rests on the application for the tested field alone.
- **Derived values** are under `%`. The application works each one out for
  this check and passes it under a name, with the facts about the entity
  that is checked. The specification says nothing of how. It may work one
  out from the message as well as from what is stored, as whether the
  email a guest types is the one on an order.

**It meets a list through one member.** A key has one value and holds no
data, so neither a list nor its members are facts.

- A list the actor holds is the actor's records. Each record gives
  patterns that name its own value, as each channel a person is in gives a
  pattern with `@channel: c1`.
- Whether a value is in a list the entity holds, or in one reached from
  the entity, is a derived value.
- A choice among a small fixed set is not a list of data. A setting that
  says which role types may archive a channel is stored as one yes or no
  field for each role type, as in `@workspace.archive_member: true`. The
  role types are fixed by the model, so each key is fixed when the policy
  is written.
- Where the actor holds several records of one kind, such as a membership
  of each of several workspaces, the message names the one acted under, as
  in `workspace: w2`. The patterns that membership gives ask for that
  value. A record passed for it is that one, and each derived value is a
  yes or a no about that one. So there is one question and one answer, and
  an actor who acts under the wrong one is refused.

**It asks, and may ask more than once.**

- An action the model names, such as archiving a channel, is a message of
  its own, checked against the stored entity. An ordinary update must not
  make the same change, and a policy cannot keep a field as it is stored
  (`Policy.AllowsOperation.update_mix`). So one of three things keeps it.
  No ordinary update of that entity is granted to the actor. Or the grant
  of the update writes the value of the field in, and so holds it on both
  sides. Or a derived value says that the update leaves the field as it
  is. Where none of these is so, the application writes the field on the
  named action alone, and the analysis says that the rule rests on it.
- A question about part of an entity is a question of its own, with the
  part named in the message. The application serves a part, and writes
  it, only on a message that names it. A policy that keeps a part out by
  an exclusion on that key rests on this.
- One action can bear on several records: an update on the stored entity
  and on the written one, a push on each set of rules of the repository,
  where a derived value says whether the set applies to the branch. One
  action can also be two at once, as a force push is a push that also
  rewrites the branch's history. Each is a question of its own, with
  derived values of its own, and the action goes ahead only when every
  answer is yes. Answers are not combined in any other way outside the
  rule.

Building the policy and passing stored facts compares no two values,
counts nothing, does no arithmetic, matches no part of a text, reads no
clock and searches no list. A rule that needs one of those needs a derived
value.

## Rules

Each model is put as a numbered list of rules. A rule is one statement of
who may do what to what, and on what condition.

- For a product, the rules are taken from its public documentation. The
  pages are listed, with the day they were read.
- For a kind of application, the analysis states the reading it takes.
- Rows of a table that differ only in the action named, and are decided the
  same way, are one rule, which says what it stands for. Every condition
  that changes an answer has a rule of its own, and so does every failing.
- A rule is not left out because it is hard.
- What is not about access is left out, and named: billing, plan limits,
  what a screen shows.

## Classes

Each rule is put in one class.

| Class | Meaning | In the Lean |
| ----- | ------- | ----------- |
| Covered | A policy decides the rule from the message and stored facts alone. | At least one case allowed and one refused, each proved. |
| Derived value | A policy decides the rule only with a value the application derives, which a pattern tests under a `%` key. | The same, with the derived value named, and what it is worked out from. Where a theorem shows the rule cannot do the working out, the theorem is cited. |
| Not covered | The rule does not decide it, even so. | The reason, and the theorem that shows it where there is one. |

A derived value is about the data, and is not itself an answer about
access: whether one number or time is before another, a count, whether two
records hold the same value, whether a name fits a wildcard, which fields
an update changes, whether a value is one of a list. This class is a
failing with a way round it, because the working out is outside the rule.

A rule is not covered when what the application would have to work out is
the answer itself, so that the policy would only repeat it. It is not
covered either when the answer wanted is not a yes or a no about one
message.

Five conventions keep the classes the same from one analysis to the next.

- **A small fixed set is written out.** The roles of a model, or the states
  of an order, are listed value by value, and a rule that needs that is
  covered.
- **A number or a time is not written out.** A threshold on a number could
  be listed when it is small. It is classed as needing a derived value all
  the same.
- **A limit of one is not a count.** "One review of a product" is said by
  the record the actor already holds, which gives an exclusion, and a rule
  that needs that is covered. A limit above one is a count, and needs a
  derived value.
- **A derived value may be left out.** The application might not supply
  one. A grant that tests it then gives nothing, and an exclusion that
  tests it still applies, so a rule's class does not turn on every value
  being there (`Policy.AllowsEntity.supply`).
- **A rule is classed by its own condition.** A grant may ask for more
  than the rule it decides: a save may also ask that the organisation is
  left unchanged, which is another rule. A rule needs a derived value
  when what the rule itself states cannot be decided without one.

## The share

Each analysis gives two numbers, each a share of its rules as a whole
percentage:

- **Covered**: the rules in the first class.
- **With derived values**: the rules in the first two classes.

Every rule counts once, so a share depends on how the rules are cut. The
list is there to be checked.

## What the analyses share

[`SenecaAccess/Coverage/Basic.lean`](../../SenecaAccess/Coverage/Basic.lean)
has what more than one analysis uses, on the entity check as it now is. An
analysis that is not yet redone uses
[`Earlier/Basic.lean`](../../SenecaAccess/Earlier/Basic.lean), which has
the same on the check as it was. Neither adds anything to the rule.

- **Both.** A token may do only what its own grants and its owner's both
  allow. A policy has no constructor for that, and needs none:
  `Policy.both` builds the policy from the three constructors there are
  (`Policy.allows_both_iff`). In the entity check it allows an entity
  exactly when both do, with a missing derived value counted as met in
  each (`Policy.allowsEntity_both_iff`).
- **An update is two separate checks.** The stored entity and the written
  entity are each checked on their own. So whatever change the rule allows,
  it allows the change back (`Policy.allowsOperation_update_comm`). And a
  policy that lets a field hold either of two values lets an update change
  the one into the other (`Policy.AllowsOperation.update_mix`): no policy
  says that a field keeps the value it has. A move from one state to
  another is covered when it is a message of its own, checked against the
  stored entity. It is not covered as one update among others.
- **A value is tested for equality, and for nothing else.** A policy cannot
  tell apart two values that none of its patterns writes. So no policy
  decides a property that some unwritten value has and another lacks
  (`Policy.no_policy_tests_property`), such as starting with given text
  (`Policy.no_policy_tests_prefix`).
- **No order.** No policy allows exactly the queries in which one number is
  less than another (`Policy.no_policy_orders_two_numbers`). That holds
  however the numbers are written as values, as long as no two are written
  alike (`Policy.no_policy_orders_two_keys`). So none says that a time is
  past, or that an amount is within a limit.
- **The star is not a value.** Written into a pattern, the text `*` asks
  only that the key has a value, so no policy asks for that text itself
  (`Policy.no_policy_asks_for_star`). A stored value of `*`, such as the
  name of a file or a rule for every branch, is read as the star in a
  pattern built from it. The rule is left as it is: the application
  escapes the values it writes into patterns, by a mechanism of its own
  choice ([Escaping the star](../../README.md#escaping-the-star)). The
  analyses use two. Where a stored value may be `*`, the application
  writes an id instead, or puts a fixed prefix before every value of that
  key, the same way in the query and in the pattern. Neither works
  anything out: it compares, counts and matches nothing. So neither is a
  derived value, and a rule that needs one stays covered.

## Reading an analysis

Each page has the same parts: the scope and the sources; the facts, and how
the policy of an actor is built; the rules, each with its class and where
the Lean shows it; the failings; and the share.

## The analyses

Each of the five analyses was made before a key said which source it
reads, and is redone on the method above by a change of its own. The
Method column says which method an analysis is on: "As above" for one that
is redone, and "Earlier" for one that is not. Until an analysis is redone,
its page and its Lean are as they were made, and its numbers are those of
the earlier method. For an analysis on the earlier method, the last column
is its share with computed facts, which is what that method calls derived
values.

| Model | Analysis | Lean | Method | Rules | Covered | With derived values |
| ----- | -------- | ---- | ------ | ----- | ------- | ------------------- |
| An online shop | [ecommerce.md](ecommerce.md) | [`Coverage/Ecommerce.lean`](../../SenecaAccess/Coverage/Ecommerce.lean) | As above | 56 | 82% | 100% |
| A B2B SaaS of closed organisations | [saas.md](saas.md) | [`Coverage/Saas.lean`](../../SenecaAccess/Coverage/Saas.lean) | As above | 49 | 78% | 100% |
| Slack | [slack.md](slack.md) | [`Coverage/Slack.lean`](../../SenecaAccess/Coverage/Slack.lean) | Earlier | 71 | 89% | 100% |
| GitHub | [github.md](github.md) | [`Coverage/GitHub.lean`](../../SenecaAccess/Coverage/GitHub.lean) | As above | 57 | 74% | 100% |
| Cloudflare | [cloudflare.md](cloudflare.md) | [`Coverage/Cloudflare.lean`](../../SenecaAccess/Coverage/Cloudflare.lean) | As above | 66 | 88% | 100% |

### The earlier method

An analysis on the earlier method differs from the method above in five
ways.

- **One set of keys.** The context of the operation, the actor and the
  entity are three queries whose keys have no marks. Where two of them
  give a key, the context's value is taken first, then the actor's, then
  the entity's. The Lean is built on that check, which
  [`SenecaAccess/Earlier/`](../../SenecaAccess/Earlier/Entity.lean) keeps,
  with what the analyses share in
  [`Earlier/Basic.lean`](../../SenecaAccess/Earlier/Basic.lean).
- **Computed facts.** What the method above calls a derived value is
  called a computed fact, and is passed under a key with no mark. The
  class is named Computed fact, and the second share is given as "with
  computed facts".
- **A list as keys.** A list is passed as one fact for each member, with
  the member named in the key, as in `inOrg_acme: yes` for each
  organisation a person is in. Every analysis but the shop's does this.
  The method above does not allow it. A rule decided that way was classed
  as covered. Redone, it is decided another way, and its class may change.
- **A missing fact meets nothing.** An exclusion that tests a computed
  fact the application leaves out is not met. So leaving the fact out can
  let a request through.
- **Every value is a string.** A fact is passed as a string, as in
  `private: yes`. Redone, a value has the type it is stored in.

So a share in the table may change when its analysis is redone.

## Sessions

- [The access rule tried on five permission models. The method on keys that say which source they read](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
