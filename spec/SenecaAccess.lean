import SenecaAccess.Message
import SenecaAccess.Pattern
import SenecaAccess.Permission
import SenecaAccess.Policy
import SenecaAccess.Examples
import SenecaAccess.Allowance
import SenecaAccess.Entity
import SenecaAccess.Expressiveness
import SenecaAccess.EntityExamples

/-!
# SenecaAccess specification

The core engine: a set of key and value facts is checked against sets of
patterns.

An actor may call a message only with permission, and the answer is always
yes or no. A permission is a set of patterns, and permits a message that
matches at least one of them. A policy answers the call: it merges the
permissions an actor holds and takes exclusions away.

Entities extend this. The facts for an entity are gathered from the context
of the operation, the actor, and the entity as loaded from the store, and
are put to the policy in the same way.

The modules, in reading order:

* `SenecaAccess.Message`: a message, as a map from string keys to values.
* `SenecaAccess.Pattern`: a pattern, and what it is for a message to match one.
* `SenecaAccess.Permission`: a set of patterns, and what it permits.
* `SenecaAccess.Policy`: permissions merged and excluded from, and the access rule.
* `SenecaAccess.Examples`: the rule applied to concrete messages.
* `SenecaAccess.Allowance`: patterns that carry data, and which one is found.
* `SenecaAccess.Entity`: facts, entities, and what each entity operation checks.
* `SenecaAccess.Expressiveness`: what can be expressed, and where it stops.
* `SenecaAccess.EntityExamples`: the engine applied to concrete entities.
-/
