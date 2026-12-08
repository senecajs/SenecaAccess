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
- The entity check gathers the context, the actor and the entity into one
  query, and puts it to the policy. It is made for `load`, `remove`,
  `create` and `update`, and for any other message about an entity. A list
  is the read check on each entity.

No analysis changes the rule. Where the rule falls short, the failing is
stated, and it is not fixed.

Coverage is what is measured, and not cost. A check is made fresh each time
it is needed, with nothing cached, and for one entity at a time.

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
  so the policy of each actor names the actor.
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

**It gathers the facts.** The context, the actor and the entity are each
put as a query.

- The context has the operation, the kind of entity, and any setting in
  force.
- A fact may be one stored on a record the entity points to, such as the
  visibility of the channel a message is in. The application looks it up
  and passes it on as it is stored. It may follow a stored link from that
  record in turn, as from a folder to the folder it is in.
- A key has one value, so a list is passed as one fact for each member,
  with the member named in the key: `in_channel_c1: yes` for each channel a
  person is in. The records that point to an entity may be passed this way,
  as a person's memberships are.
- The three queries use different keys. `gather` takes the context's value
  for a key first, then the actor's, then the entity's.

**It asks, and may ask more than once.**

- An action the model names, such as archiving a channel, is a message of
  its own, checked against the stored entity.
- A question about part of an entity is a question of its own, with the
  part named in the context.
- One action can bear on several records: an update on the stored entity
  and on the written one, a push on each set of rules that applies to the
  branch. One action can also be two at once, as a force push is a push
  that also rewrites the branch's history. Each is a question of its own,
  and the action goes ahead only when every answer is yes. Answers are not
  combined in any other way outside the rule.

None of these steps compares two values, counts, does arithmetic, matches
part of a text, or reads the clock. A rule that needs one of those needs a
computed fact.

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
| Covered | A policy decides the rule from facts as they are stored. | At least one case allowed and one refused, each proved. |
| Computed fact | A policy decides the rule only once the application has worked out something that is not stored, and passes the result as a fact. | The same, with the computed fact named. Where a theorem shows the rule cannot do the working out, the theorem is cited. |
| Not covered | The rule does not decide it, even so. | The reason, and the theorem that shows it where there is one. |

A computed fact is about the data, and is not itself an answer about
access: whether one number or time is before another, a count, whether two
records hold the same value, whether a name fits a wildcard, which fields
an update changes. This class is a failing with a way round it, because the
working out is outside the rule.

A rule is not covered when what the application would have to work out is
the answer itself, so that the policy would only repeat it. It is not
covered either when the answer wanted is not a yes or a no about one
message.

Three conventions keep the classes the same from one analysis to the next.

- **A small fixed set is written out.** The roles of a model, or the states
  of an order, are listed value by value, and a rule that needs that is
  covered.
- **A number or a time is not written out.** A threshold on a number could
  be listed when it is small. It is classed as needing a computed fact all
  the same.
- **A limit of one is not a count.** "One review of a product" is said by
  the record the actor already holds, which gives an exclusion, and a rule
  that needs that is covered. A limit above one is a count, and needs a
  computed fact.

## The share

Each analysis gives two numbers, each a share of its rules as a whole
percentage:

- **Covered**: the rules in the first class.
- **With computed facts**: the rules in the first two classes.

Every rule counts once, so a share depends on how the rules are cut. The
list is there to be checked.

## What the analyses share

[`SenecaAccess/Coverage/Basic.lean`](../../SenecaAccess/Coverage/Basic.lean)
has what more than one analysis uses. It adds nothing to the rule.

- **Both.** A token may do only what its own grants and its owner's both
  allow. A policy has no constructor for that, and needs none:
  `Policy.both` builds the policy from the three constructors there are
  (`Policy.allows_both_iff`).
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
  writes an id instead, or puts a fixed mark before every value of that
  key, the same way in the query and in the pattern. Neither works
  anything out: it compares, counts and matches nothing. So neither is a
  computed fact, and a rule that needs one stays covered.

## Reading an analysis

Each page has the same parts: the scope and the sources; the facts, and how
the policy of an actor is built; the rules, each with its class and where
the Lean shows it; the failings; and the share.

## The analyses

| Model | Analysis | Lean | Rules | Covered | With computed facts |
| ----- | -------- | ---- | ----- | ------- | ------------------- |
| An online shop | [ecommerce.md](ecommerce.md) | [`Coverage/Ecommerce.lean`](../../SenecaAccess/Coverage/Ecommerce.lean) | 56 | 82% | 100% |
| A B2B SaaS of closed organisations | [saas.md](saas.md) | [`Coverage/Saas.lean`](../../SenecaAccess/Coverage/Saas.lean) | 49 | 80% | 100% |
| Slack | [slack.md](slack.md) | [`Coverage/Slack.lean`](../../SenecaAccess/Coverage/Slack.lean) | 71 | 89% | 100% |
| GitHub | [github.md](github.md) | [`Coverage/GitHub.lean`](../../SenecaAccess/Coverage/GitHub.lean) | 57 | 77% | 100% |
| Cloudflare | [cloudflare.md](cloudflare.md) | [`Coverage/Cloudflare.lean`](../../SenecaAccess/Coverage/Cloudflare.lean) | 66 | 88% | 100% |

## Sessions

- [The access rule tried on five permission models](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
