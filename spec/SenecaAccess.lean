import SenecaAccess.Query
import SenecaAccess.Permission
import SenecaAccess.Policy
import SenecaAccess.Found
import SenecaAccess.Examples
import SenecaAccess.Key
import SenecaAccess.Entity
import SenecaAccess.Expressiveness
import SenecaAccess.EntityExamples
import SenecaAccess.Coverage.Basic
import SenecaAccess.Coverage.Ecommerce
import SenecaAccess.Coverage.Saas
import SenecaAccess.Coverage.Cloudflare
import SenecaAccess.Coverage.GitHub

/-!
# SenecaAccess specification

The core engine: a query is checked against sets of patrun patterns.

patrun is the source of truth. Patterns, the star, queries, what it is for
a pattern to match a query, and which pattern a router finds, are patrun's
definition, imported as `Patrun`, and used here under patrun's names. This
specification adds what patrun does not define: permissions, policies, and
the checks made for entities.

An actor may call a message only with permission, and the answer is always
yes or no. The message is put as a patrun query. A permission is a set of
patterns, and permits a query that matches at least one of them. A policy
answers the call: it merges the permissions an actor holds and takes
exclusions away.

Entities extend this. The query for an entity is gathered from the
message, the facts about the actor, and the facts about the entity as
loaded from the store, and is put to the policy in the same way. Each
source has its own keys: a key says by its mark where it is read from, so
no source can state a fact that belongs to another.

A pattern can hold data. A set of patterns that hold data is a patrun
router, and the found value is what the router's `find` answers. It never
changes the yes or no answer.

The modules, in reading order:

* `SenecaAccess.Query`: a message as a patrun query, and what the rule needs of patrun's matching.
* `SenecaAccess.Permission`: a set of patterns, and what it permits.
* `SenecaAccess.Policy`: permissions merged and excluded from, and the access rule.
* `SenecaAccess.Found`: the found value, as patrun's `find`, and why it never changes the answer.
* `SenecaAccess.Examples`: the rule applied to concrete queries, the star and a router among them.
* `SenecaAccess.Key`: the keys of an access pattern, the source each reads, and the marks the
  core writes.
* `SenecaAccess.Entity`: the gathered query, what a check reads of what it is passed, a
  derived value that is missing, entity operations, and what each operation checks.
* `SenecaAccess.Expressiveness`: what can be expressed, and where it stops.
* `SenecaAccess.EntityExamples`: the engine applied to concrete entities.

The modules under `SenecaAccess.Coverage` try the rule on permission models
from outside, and say how much of each it decides:

* `SenecaAccess.Coverage.Basic`: what the analyses share, and the limits they meet.
* `SenecaAccess.Coverage.Ecommerce`: an online shop, with visitors, guests, customers, staff
  and admins.
* `SenecaAccess.Coverage.Saas`: a B2B SaaS of closed organisations, with members and invited guests.
* `SenecaAccess.Coverage.Cloudflare`: Cloudflare's members, roles, Organizations and tokens.
* `SenecaAccess.Coverage.GitHub`: GitHub's repositories, organisations, teams, branch rules
  and tokens.

The analyses were written before a key said which source it reads. One
that is not yet redone is built from the root `Earlier`, on the entity
check as it was (`SenecaAccess.Earlier.Entity`, with what such analyses
share in `SenecaAccess.Earlier.Basic`):

* `SenecaAccess.Coverage.Slack`: Slack's workspace, channels, guests, Slack Connect and apps.
-/
