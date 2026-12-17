import SenecaAccess.Query
import SenecaAccess.Permission
import SenecaAccess.Policy
import SenecaAccess.Found
import SenecaAccess.Examples
import SenecaAccess.Key
import SenecaAccess.Join
import SenecaAccess.Entity
import SenecaAccess.Message
import SenecaAccess.Both
import SenecaAccess.Stored
import SenecaAccess.Prepared
import SenecaAccess.Reach
import SenecaAccess.Applies
import SenecaAccess.Context
import SenecaAccess.Naming
import SenecaAccess.Depends
import SenecaAccess.Placed
import SenecaAccess.Pinned
import SenecaAccess.Bounds
import SenecaAccess.Saves
import SenecaAccess.Reads
import SenecaAccess.Condition
import SenecaAccess.Keyed
import SenecaAccess.Known
import SenecaAccess.Declared
import SenecaAccess.Limited
import SenecaAccess.Kept
import SenecaAccess.Normalize
import SenecaAccess.Pushdown
import SenecaAccess.SpecialFields
import SenecaAccess.PagedPlan
import SenecaAccess.FastPath
import SenecaAccess.Expressiveness
import SenecaAccess.EntityExamples
import SenecaAccess.StoredExamples
import SenecaAccess.PreparedExamples
import SenecaAccess.ReachExamples
import SenecaAccess.ContextExamples
import SenecaAccess.PinnedExamples
import SenecaAccess.BoundsExamples
import SenecaAccess.SavesExamples
import SenecaAccess.ReadsExamples
import SenecaAccess.ConditionExamples
import SenecaAccess.KeyedExamples
import SenecaAccess.KnownExamples
import SenecaAccess.DeclaredExamples
import SenecaAccess.LimitedExamples
import SenecaAccess.KeptExamples
import SenecaAccess.TrackerExamples
import SenecaAccess.OptimisationExamples
import SenecaAccess.Coverage.Basic
import SenecaAccess.Coverage.Ecommerce
import SenecaAccess.Coverage.Saas
import SenecaAccess.Coverage.Cloudflare
import SenecaAccess.Coverage.GitHub
import SenecaAccess.Coverage.Slack

/-!
# SenecaAccess specification

The core engine: a query is checked against sets of patrun patterns.

patrun is the source of truth. Patterns, the star, queries, what it is for
a pattern to match a query, and which pattern a router finds, are patrun's
definition, imported as `Patrun`, and used here under patrun's names. This
specification adds what patrun does not define: permissions, policies, and
the checks made for entities and for messages that name none.

An actor may call a message only with permission, and the answer is always
yes or no. The rule is asked about a patrun query. A permission is a set of
patterns, and permits a query that matches at least one of them. A policy
answers the call: it merges the permissions an actor holds and takes
exclusions away. The query is gathered from the message and from facts
that the sender cannot state. A message is its own query only for a policy
that names no marked key.

Entities extend this. The query for an entity is gathered from the
message, the facts about the actor, and the facts about the entity as
loaded from the store, and is put to the policy in the same way. Each
source has its own keys: a key says by its mark where it is read from, so
no source can state a fact that belongs to another.

A message that names no entity is checked by the rule itself. Its query is
gathered from the message and the facts about the request, and is put to
the policy as the policy is written. A pair of an exclusion is then met
only by a fact that is there.

A pattern can hold data. A set of patterns that hold data is a patrun
router, and the found value is what the router's `find` answers. It never
changes the yes or no answer.

The modules, in reading order:

* `SenecaAccess.Query`: a message as a patrun query, and what the rule needs of patrun's matching.
* `SenecaAccess.Permission`: a set of patterns, and what it permits.
* `SenecaAccess.Policy`: permissions merged and excluded from, and the access rule.
* `SenecaAccess.Found`: the found value, as patrun's `find`, and why it never changes the answer.
* `SenecaAccess.Examples`: the rule applied to concrete queries, the star and a router among them.
* `SenecaAccess.Key`: the keys of an access pattern, the source each reads, the marks the
  core writes, and the policy that can be defined.
* `SenecaAccess.Join`: two patterns as one, which gives each key once where the first does.
* `SenecaAccess.Entity`: the gathered query, what a check reads of what it is passed, a
  derived value that is missing, entity operations, and what each operation checks.
* `SenecaAccess.Message`: the check of a message that names no entity, which is the rule
  itself, and where it parts from the entity check.
* `SenecaAccess.Both`: what two policies both allow, as one policy.
* `SenecaAccess.Stored`: a policy as it is stored, a value left open for the acting user's
  id, and the policy that is built for a user.
* `SenecaAccess.Prepared`: a policy kept in patrun routers, for the rule, for an entity and
  for a stored policy, and why each form answers as the rule does.
* `SenecaAccess.Reach`: actors, memberships and scopes, the reach of a user, and a kept
  copy of it.
* `SenecaAccess.Applies`: the policy that an actor owns, and the policy that applies to a
  user.
* `SenecaAccess.Context`: the operation context, where an entity or a message lies, and the
  policies in force for a request.
* `SenecaAccess.Naming`: what a context names, and what naming more changes.
* `SenecaAccess.Depends`: what an answer reads of a query, what the entity check reads of a
  message, of the actor's facts and of an entity, and the check that is passed shorter lists.
* `SenecaAccess.Placed`: where a request is, as the core writes it, and why no stored pattern
  tests it.
* `SenecaAccess.Pinned`: a policy with the ids of a scope, and the rule as one policy.
* `SenecaAccess.Bounds`: the identification of a request, the guard list, the bounds of a
  place, a user and a credential, and the system's own messages.
* `SenecaAccess.Saves`: what a save stores, the record of an actor set from above, the
  policy that a record may name, and memberships.
* `SenecaAccess.Reads`: what a request in a context reads of an entity, with the guard list
  and the bounds, the entity cut down to those keys for an entity, an operation and a list,
  and what the check of an update reads of the stored entity.
* `SenecaAccess.Condition`: a condition of one entity, sound and exact, the condition that a
  store is sent, and the store's contract for conditions of stored fields.
* `SenecaAccess.Keyed`: a store that reads by key, its declared keys, the plan of a list,
  and the list that is refused.
* `SenecaAccess.Known`: what is known before a store is read, the condition of a pattern
  and of a policy, the three outcomes, the answer before a read, and the smallest condition.
* `SenecaAccess.Declared`: a condition that the application declares for a derived value,
  the policy's condition with such declarations, and a helper field with the pair that a
  clause gains from it.
* `SenecaAccess.Limited`: the list that a limit means, a count and the first match, what a
  store may take of them, reading on, a page as the next part of the list, and a remove of
  every match.
* `SenecaAccess.Kept`: what a process keeps between requests. The policies and the bounds that a
  request reads, what is kept beside a fresh read, a version that is fixed once it is written, what
  a copy that is as new as a stamp holds, when copies that hold what their stamps count are a
  fresh read, and what an answer is kept under.
* `SenecaAccess.Normalize`: condition normalisation (deduplication, contradiction folding,
  subsumption, and `OR`-to-`oneOf` factoring) and polarity-aware SQL three-valued `NULL`
  compilation (`SqlCondition.ofCondition`, `SqlStore.toStore`).
* `SenecaAccess.Pushdown`: application query conjunction for index planning (`Condition.withQuery`,
  `Keys.listWithQuery`), request-known and context-known bounds pushdown (`Directory.conditionBounded`,
  zero-read short-circuiting, exact `COUNT`/`LIMIT`/`FIRST` under `Kinds.ContextFixesPlaces`),
  and static column projection under bounds (`Directory.staticBoundedKeys`).
* `SenecaAccess.SpecialFields`: save-side helper overwrite and `Keys.required` enforcement
  (`Directory.toStoreWithHelpers`, `Directory.AllowsSaveWithHelpers`), exact/injective helpers
  and `FlagHelper` for exclusions (`not`), `oneOf`, and `present`, denormalized multi-valued
  ACL token fields (`TokenStore`, `entityScopeTokens`, `requestScopeTokens`), and cross-record
  mirrored helper fields (`Mirror`, `Directory.mirroredConditionBounded`).
* `SenecaAccess.PagedPlan`: k-way ordered merge with deduplication (`mergeMany`,
  `mergeMany_readPlan`), entity ID deduplication (`dedupById`), multi-branch keyed-plan
  pagination and early-stopping `LIMIT` (`readPlanPage`, `limitedPlan`, `pageLoop`), and
  raw-item store lifting (`RawStore`).
* `SenecaAccess.FastPath`: composite bounded cache key (`Directory.boundedEntityKey`),
  prepared patrun-router bounded checks (`Directory.checkEntityBoundedPrepared`), and
  switchable end-to-end fast-path pipelines (`Directory.fastVisibleBounded`,
  `Directory.fastLimitedBounded`, `Directory.fastKeyedLimitedBounded`).
* `SenecaAccess.Expressiveness`: what can be expressed, and where it stops.
* `SenecaAccess.EntityExamples`: the engine applied to concrete entities, and to a message
  that names no entity.
* `SenecaAccess.StoredExamples`: a stored policy, built for one user and for another.
* `SenecaAccess.PreparedExamples`: one router for a policy and for a stored policy, asked
  for two notes.
* `SenecaAccess.ReachExamples`: two organisations, their roles and groups, and the reach of
  two users.
* `SenecaAccess.ContextExamples`: requests in a context, for two organisations, their
  projects and roles, and two users.
* `SenecaAccess.PinnedExamples`: the same organisations, with each policy pinned to the scope
  that its actor is held in.
* `SenecaAccess.BoundsExamples`: the same organisations, with a frozen project, a token, a
  member of staff who acts as a user, and a guard list.
* `SenecaAccess.SavesExamples`: the same organisations, with saves that are filled, records
  that name a policy, and memberships.
* `SenecaAccess.ReadsExamples`: a policy that names a field and a record, issues cut down to
  the keys that it reads, shorter lists, and the stored record of an update cut down.
* `SenecaAccess.ConditionExamples`: conditions on four issues, the condition that a store
  with fewer abilities is sent, the list after the final check, and stores that do not keep
  the contract.
* `SenecaAccess.KeyedExamples`: a table of issues with its indexes, the plan of a list, a
  list that is refused, and a list with the application's query.
* `SenecaAccess.KnownExamples`: the condition of a policy on the four issues, the three
  outcomes, a request in a context, and two policies whose condition is not the smallest.
* `SenecaAccess.DeclaredExamples`: a declaration that holds one way, the same said "exactly
  when", a declaration that is wrong, an exclusion on a derived value, a request in a context,
  a helper field with an index of its own, and a helper under "not".
* `SenecaAccess.LimitedExamples`: five issues in an order, with a limit, a count and the
  first match, a store that takes them, a store that gives every entity, a condition that is
  sound and not exact, pages, a page that is cut to a limit, a skip of rows, and a remove of
  every match.
* `SenecaAccess.KeptExamples`: kept policies and a kept copy of a reach that are out of date, a
  version that is overwritten, a change that is under way when the numbers are read, the number
  written first, a writer that stops, a write that puts old data back, one number for an
  installation, requests that are answered from copies while the records and a reach change, and
  two entities under one key.
* `SenecaAccess.TrackerExamples`: an issue tracker and eleven requests of one user, each with
  what the plain check answers, and each list with its condition and what a store gives for
  it.
* `SenecaAccess.OptimisationExamples`: concrete permission-model validations of condition
  normalisation, SQL three-valued `NULL` compilation, app-query index planning, bounds pushdown,
  save-side helper overwrite and `Keys.required`, exact/flag exclusion helpers, ACL token
  indexes, cross-record mirrors, k-way merge and keyed paging, and the switchable fast path.

The modules under `SenecaAccess.Coverage` try the rule on permission models
from outside, and say how much of each it decides:

* `SenecaAccess.Coverage.Basic`: what the analyses share, and the limits they meet.
* `SenecaAccess.Coverage.Ecommerce`: an online shop, with visitors, guests, customers, staff
  and admins.
* `SenecaAccess.Coverage.Saas`: a B2B SaaS of closed organisations, with members and invited guests.
* `SenecaAccess.Coverage.Cloudflare`: Cloudflare's members, roles, Organizations and tokens.
* `SenecaAccess.Coverage.GitHub`: GitHub's repositories, organisations, teams, branch rules
  and tokens.
* `SenecaAccess.Coverage.Slack`: Slack's workspace, channels, guests, Slack Connect and apps.
-/
