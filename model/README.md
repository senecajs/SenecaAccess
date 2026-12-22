# SenecaAccess Aontu Permission Map

An [Aontu](https://aontu.dev) model (`main` / `0.77.0`) representing the
SenecaAccess permission system as an architectural and domain **map**, not an
isomorphism of the Lean 4 **territory** under [`spec/`](../spec/).

![SenecaAccess Aontu model ontology tree](diagrams/model-tree.svg)

## Map vs. territory

- **Territory (`spec/`, Lean 4):** Proves mathematical soundness and exact
  equivalence over inductive policy ASTs, patrun matching, three-valued SQL
  `NULL` semantics, special-purpose field rewrites, and k-way paged plans.
- **Map (`model/`, Aontu):** Serves as human- and agent-readable ground truth
  and the structural bridge from Lean to TypeScript (`Lean → Aontu → TS`). It
  captures the system's ontology, closed vocabularies, checked cross-references
  (`relate()`), acyclic/mirrored reach and pipeline graphs (`acyclic()`,
  `inverse()`), plugin ecosystem rules, optimisation-to-theorem traceability,
  and worked multi-tenant scenarios.

Authorization decisions remain with SenecaAccess's runtime (and its Lean
specification); Aontu governs the **structure, invariants, generated TypeScript
contracts, and configuration integrity** of the system and any agent-emitted
candidates (`aontu vet`).

## Layout

| File | Role |
| --- | --- |
| [`vocab.aontu`](vocab.aontu) | Exhaustive `close()`d registries (`sources`, `operations`, `boundSorts`, `origins`, `abilities`), reusable `%Alias` patterns, and hidden `spec` shapes with conditional unions and checked `relate()` links. |
| [`architecture.aontu`](architecture.aontu) | Standard Seneca plugin contract (`seneca-access`, Node ≥ 24, TypeScript, `gubu`, `this.prior` on `sys:entity`, `return_null` on refused `load`, configurable `_sa_` prefix), Seneca ecosystem store profiles (`@seneca/mem-store`, `seneca-postgres-store`, `seneca-dynamo-store`), runtime evaluation pipeline DAG + explicit `readSequence` / `writeSequence`, all 7 verified optimisation layers mapped to their Lean theorems and switches, and core invariants. |
| [`tracker.aontu`](tracker.aontu) | Worked multi-tenant issue tracker (`acme` vs. `initech`, projects `p1` / `p2` / `frozen`, team `eng`, roles, delegated credential `carolRoToken`, users `alice` / `bob` / `carol`), named policies and bounds, special-purpose entity fields (`_sa_org_project`, `_sa_not_archived`, `_sa_org_plan`, `_sa_scope_tokens`), and concrete scenarios. |
| [`system.aontu`](system.aontu) | Unified root combining `vocab.aontu`, `architecture.aontu`, and `tracker.aontu`. |
| [`views.aontu`](views.aontu) | Declarative `@"aontu:view"` figure set generating all design-review diagrams under [`diagrams/`](diagrams/) in one atomic pass. |
| [`proposals/`](proposals/) | Negative proposals and JSON vet candidates proving that Aontu actively refuses cyclic memberships, `*` actor IDs, widening bounds, dangling policy links, custom local adapters, optimisations without plain-check fallback, missing inverse edges, and invalid `Kind` candidates. |
| [`check.sh`](check.sh) | End-to-end 24-check verification script running evaluation, `relations`, `reaches`, `model get`, `model why`, `vet`, `hash`, pinned diagram `--check` gates, `fmt --check`, `fmt --lint --strict`, and all negative refusal checks. |

## Design-review diagrams

Every diagram below is generated directly from [`system.aontu`](system.aontu)
via [`views.aontu`](views.aontu) and pinned against drift by `check.sh`.

### 1. Runtime evaluation & prior-layered save pipeline

Shows the six architectural phases (`inward` → `resolve` → `compile` → `store` →
`verify`, branching at `reachAndBounds` to `saveHelperStamp`) with **0 upward
edges**. Companion Mermaid source: [`diagrams/pipeline-layers.mmd`](diagrams/pipeline-layers.mmd).

![Runtime evaluation and save pipeline layers](diagrams/pipeline-layers.svg)

### 2. Verified fast-path optimisations mapped to pipeline stages

Shows all 7 verified optimisation layers grouped by preservation guarantee
(`exact_equivalence` vs. `superset_then_plain_check`) and the exact pipeline
stage each attaches to. Companion Mermaid source:
[`diagrams/optimisation-stages.mmd`](diagrams/optimisation-stages.mmd).

![Optimisation layers mapped to runtime pipeline stages](diagrams/optimisation-stages.svg)

### 3. Store abilities UpSet matrix

Compares `@seneca/mem-store`, `seneca-postgres-store`, and `seneca-dynamo-store`
across the 6 declared store abilities (`oneOf`, `or`, `not`, `exact`, `keyed`,
`tokens`), highlighting why DynamoDB relies on keyed GSI plans and special
fields while PostgreSQL shares `exact`/`not`/`or` with `memStore` (with
three-valued `NULL` compilation). Text companion:
[`diagrams/store-abilities-sets.txt`](diagrams/store-abilities-sets.txt).

![Store abilities UpSet diagram](diagrams/store-abilities-sets.svg)

### 4. Special-purpose entity fields to store abilities

Shows how deterministic save-side fields on `task` (`_sa_org_project`,
`_sa_not_archived`, `_sa_org_plan`, `_sa_scope_tokens`) unlock `keyed`,
`oneOf`, and `tokens` store pushdown. Companion Mermaid source:
[`diagrams/special-fields-graph.mmd`](diagrams/special-fields-graph.mmd).

![Special-purpose fields unlocking store abilities](diagrams/special-fields-graph.svg)

### 5. Multi-tenant actor reachability graph

Grouped by actor `kind` (`org`, `project`, `team`, `role`, `credential`,
`user`), showing complete isolation between `acme` and `initech` and `alice`
reaching `acmeEditor` and `acme` via team `eng`. Companion Mermaid source:
[`diagrams/actor-reach-graph.mmd`](diagrams/actor-reach-graph.mmd).

![Multi-tenant actor reachability graph](diagrams/actor-reach-graph.svg)

### 6. Partitioned transitive reachability matrix & reach trees

Lower-triangular partitioned matrix (`X` direct, `+` transitive closure, `0`
above-diagonal cells proving DAG acyclicity) and derived-root user reach trees.
Text companion: [`diagrams/actor-reach-matrix.txt`](diagrams/actor-reach-matrix.txt).

![Partitioned transitive reachability matrix](diagrams/actor-reach-matrix.svg)

![Derived-root actor reach trees](diagrams/actor-reach-tree.svg)

### 7. Policy and bound attachment graph

Shows which actors attach granting policies (`policy`) vs. restricting bounds
(`bound`) and each bound's sort (`place` vs. `credential`). Companion Mermaid
source: [`diagrams/policy-bound-graph.mmd`](diagrams/policy-bound-graph.mmd).

![Policy and bound attachment graph](diagrams/policy-bound-graph.svg)

## What the model actively enforces

1. **Tenant reach & DAG integrity:** `actors.*.memberships` is declared
   `relate($.spec.ActorShape) & acyclic() & inverse(members)`. `aontu relations`
   verifies every link and mirror edge; `aontu reaches` proves `alice` reaches
   `acmeEditor` and `acme` while remaining unreachable from `initech`.
2. **Patrun wildcard safety:** `%ActorId` excludes `"*"` via `neq("*")`,
   catching wildcard actor IDs at configuration time.
3. **Bounds only restrict:** `Bound` and `boundSorts` structurally pin
   `restrictsOnly: true`.
4. **Kind placement rules:** `Kind` is a conditional union of three `close()`d
   shapes (`carried` | `chosen` | `plain`), structurally forbidding `plain` or
   `chosen` kinds from owning entities or filling the user context.
5. **Standard Seneca plugin ecosystem:** `StoreProfile` pins
   `adapterKind: "seneca_plugin"` and `plugin.customLocalAdaptersAllowed: false`.
6. **Plain check as reference:** Every entry in `optimisations` pins
   `plainFallback: true`, names its `switchKey`, links to its pipeline stage and
   required store abilities, and cites the backing Lean 4 module and theorems.

## Running checks and regenerating diagrams

```sh
# Run the full 24-step verification suite (set AONTU=/path/to/aontu if not on PATH)
./model/check.sh

# Regenerate all design-review diagrams from the model
aontu view doc --depth 1 --as svg --out model/diagrams/model-tree.svg model/system.aontu
aontu view --views '$.views' model/views.aontu

# Inspect provenance and reachability
aontu model why '$.plugin.reservedSpecialFieldPrefix' model/system.aontu
aontu reaches '$.actors.alice' '$.actors.acmeEditor' --relation memberships model/system.aontu
aontu reaches '$.actors.alice' '$.actors.initech' --relation memberships model/system.aontu

# Vet an agent-emitted JSON candidate against a vocabulary shape
aontu vet --at '$.spec.Kind' model/vocab.aontu model/proposals/good-kind.json
```
