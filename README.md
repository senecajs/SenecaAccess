# @seneca/access (`SenecaAccess`)

Verified permission and access-control plugin for [Seneca](https://senecajs.org):
whether an actor may send a message, and which entities it may load, list,
save, and remove. Policies are built from sets of
[patrun](https://github.com/rjrodger/patrun) patterns that grant, merge, and
exclude.

## Structural pathway: Lean -> Aontu -> TypeScript

`@seneca/access` maintains a verified three-layer pipeline:

1. **[`spec/`](spec/README.md) (Lean 4)** — the formal specification and ground
   truth. Defines the plain reference check and proves every optimisation
   before it is implemented.
2. **[`model/`](model/README.md) (Aontu)** — the executable architecture map,
   store capability profiles, invariants, 16 design-review diagrams, and code
   generators (`model/gen/`).
3. **[`src/`](src/)** — the standard TypeScript Seneca plugin (Node 24+),
   combining Aontu-generated contracts in [`src/gen/`](src/gen/) with the
   verified runtime algorithms in `src/`.
4. **[`docs/optimisations.md`](docs/optimisations.md)** — Aontu-generated
   traceability manifest linking every runtime optimisation switch to its Lean
   module and proved theorems.

> [`sketch/`](sketch/access-resolution/README.md) holds historical working
> papers; nothing under `spec/` or `src/` depends on it.

## The plain check comes first

The plain check tests every message and every entity against the active policy
and bounds exactly as [`spec/`](spec/README.md#the-plain-check-and-faster-methods)
defines. It is always retained in the code as the reference and fallback.

Every optimisation layer has an individual feature switch (`switches.*`) and a
master kill switch (`fastPath: false`). Where an optimised path and the plain
check disagree, the plain check is right and the optimisation has a defect.
See [`docs/optimisations.md`](docs/optimisations.md) for the complete list of
optimisations, switches, and proved Lean theorems.

## Standard Seneca plugin integration

`@seneca/access` is a standard Seneca plugin with **zero custom database
adapters**. It layers onto `sys:entity` actions (`load`, `list`, `save`,
`remove`) via `this.prior` and guards non-entity messages via Seneca's
synchronous `inward` hook. It works with any Seneca store plugin, including:

- `seneca-mem-store` / `@seneca/mem-store` (reference in-memory store)
- `seneca-jsonfile-store` (file-backed store)
- `seneca-postgres-store` (PostgreSQL with 3-valued SQL `NULL`-safe pushdown)
- `@seneca/dynamo-store` (DynamoDB GSI keyed plans, special fields, and K-way
  early-stopping pagination with zero table `Scan`s)
- Mixed multi-store Seneca instances via per-entity `storeConfigFor(msg)`
- Ecosystem plugins such as `@seneca/user` and `@seneca/gateway`

### Quick start

```ts
import Seneca from "seneca";
import SenecaPromisify from "seneca-promisify";
import SenecaEntity from "seneca-entity";
import SenecaMemStore from "seneca-mem-store";
import {
  SenecaAccess,
  actor,
  carried,
  PLAIN,
  grant,
  excluding,
  markField,
  directoryOfRecords,
  lookupActorMap,
  NO_LIMITS,
  NOTHING,
} from "@seneca/access";

const kinds = [
  { name: "org", sort: carried("org_id") },
  { name: "project", sort: carried("project_id"), requires: ["org"] },
  { name: "user", sort: carried("user_id") },
  { name: "role", sort: PLAIN },
];

const alice = actor("user", "alice");
const acme = actor("org", "acme");
const p1 = actor("project", "p1");
const editor = actor("role", "editor");

const editorPolicy = excluding(
  grant([
    [["sys", "entity"], ["cmd", "load"], ["name", "task"]],
    [["sys", "entity"], ["cmd", "save"], ["name", "task"]],
  ]),
  [[[markField("classification"), "secret"]]],
);

const records = lookupActorMap([
  [alice, []],
  [acme, []],
  [p1, [["org_id", "acme"]]],
  [editor, []],
]);

const dir = directoryOfRecords(kinds, records, [
  [alice, p1],
  [p1, editor],
]);

const si = Seneca({ legacy: false, default_plugins: { "mem-store": false } });
si.use(SenecaPromisify);
si.use(SenecaEntity);
si.use(SenecaMemStore);
si.use(SenecaAccess, {
  validateOnInit: true,
  storeProfile: "memStore",
  domain: {
    directory: dir,
    kinds,
    entityKindFor: (msg) =>
      msg.name === "task" ? { carries: ["org", "project"], closed: false } : undefined,
    ownedFor: () => (target) =>
      target.kind === "role" && target.id === "editor" ? editorPolicy : NOTHING,
    limits: NO_LIMITS,
  },
  resolveContext: (msg) => {
    const custom = (msg.meta$?.custom ?? {}) as { user?: string; org?: string };
    return {
      origin: "identified",
      identification: { user: actor("user", custom.user ?? "alice") },
      context: [["org", custom.org ?? "acme"]],
    };
  },
});

await si.ready();
```

### Core contracts

- **Entity reference & ownership fields end with `_id`**: all carried
  ownership fields and entity reference fields (including `EntityKind.names`)
  must end with the `_id` suffix (e.g., `org_id`, `project_id`, `user_id`,
  `policy_id`, `bound_id`), enforced by `isEntityRefFieldName` in Lean
  (`Pinned.Kind.WellNamed`), Aontu (`%EntityRefField`), and TypeScript startup
  validation (`validateKinds`, `validateEntityKind`, `validateOnInit`).
- **Refused `load$` returns `null`**: loading an entity by ID that the actor
  cannot read returns `null` (not found), hiding whether the entity exists.
  Refused `save$`, `remove$`, and non-entity messages fail with
  `AccessDeniedError`.
- **Reserved special-field prefix (`_sa_`)**: configurable via
  `reservedPrefix` (default `"_sa_"`). Save-side helpers (`_sa_org_project`),
  exclusion flag helpers (`_sa_not_secret`), cross-record mirrors
  (`_sa_org_plan`), and scope-token fields (`_sa_scope_tokens`) are computed
  deterministically on save and overwrite any client-supplied value
  (`Helper.write_ignores_client`).
- **Per-optimisation switches**: disable all optimisations with
  `fastPath: false`, or disable individual layers via
  `switches: { preparedRouter, keptReachStamps, fieldProjection, conditionNormalize, boundsPushdown, specialFields, kwayPagedPlan }`.
- **Startup validation (`validateOnInit: true`)**: validates `Kinds.WellNamed`,
  `Kinds.FieldsApart`, `Helper.Independent`, `Helper.DisjointFromSave`,
  `FlagHelper`, `Mirror.WellNamed`, `Policy.defineIn`, and `Reach.namesNoKind`
  during `init:seneca-access`. Operator `Kind` JSON candidates can also be
  vetted against `model/vocab.aontu` with `vetConfigWithAontu`.
- **Warm-process caching (`KeptAccessCache` / `keptReachStamps`)**: caches
  per-user actor reach, merged policies, and bounds keyed by monotonic revision
  stamps (`Kept.freshFor_of_stamped`). Exposes `sys:access,cmd:warm` and
  `sys:access,cmd:invalidate` actions for gateway integration.

## Benchmarks

Run the reproducible benchmark suite comparing `fastPath: false` (plain
reference check) against `fastPath: true` across a 2,000-row multi-tenant
dataset (20 orgs x 10 projects x 10 tasks; 100% result parity asserted on
every benchmark):

```bash
npm run bench
```

Representative output (Node 22/24, single-process in-memory indexed store):

| Benchmark | Lean Basis | Plain vs Fast Impact |
| --- | --- | --- |
| 1. Prepared Router (2,000 entity checks) | `FastPath.lean` | ~9x faster per 2,000-entity pass |
| 2. Bounds Pushdown List (2,000-row store) | `Pushdown.lean` + `Normalize.lean` | ~7.6x faster; **20x fewer rows scanned** (2,000 -> 100) |
| 3. Special Fields + K-Way Paged GSI (`skip=4, limit=8`) | `SpecialFields.lean` + `PagedPlan.lean` | **100x fewer rows scanned** (2,000 -> 20) via 2 GSI partitions |
| 4. Warm Gateway Kept Stamps (50 requests, 400-user dir) | `Kept.lean` | ~2.2x faster; **50 -> 1 domain builds** |

### Performance validation suite & HTML report (`npm run perf`)

For repeatable end-to-end validation across Seneca message flow rates and all
entity operations (`load$`, `list$`, `save$`, `remove$`) using
`seneca-mem-store` with a `this.prior`-layered deterministic delay simulator
(`none`, `lan-sql`, `cloud-nosql`, `high-latency`), run:

```bash
# Standard repeatable suite -> generates perf-report/report.html + results.json
npm run perf

# Fast smoke run (~6-10s)
npm run perf:quick

# Custom profile, delay preset, deterministic seed, and strict failure gate
npm run perf -- --profile standard --delay all --seed 20261228 --strict --out perf-report
```

The suite covers 8 scenarios (S1 inward message flow & concurrency, S2 `load$`
including refused `null` masking, S3 multi-tenant `list$` dataset scaling, S4
store delay profile sweep, S5 `_sa_*` special fields + K-way paged GSI, S6
write path + spoof overwrite + frozen bounds, S7 warm `KeptAccessCache` stamp
churn, and S8 per-optimisation `switches.*` ablation) and generates a
self-contained interactive HTML report with 7 inline SVG charts. CI runs
`npm run perf:ci` against real `seneca` + `seneca-entity` + `seneca-mem-store`
and uploads `seneca-access-perf-report` as a workflow artifact.

## Development & verification

```bash
# Typecheck plugin + tests/benchmarks and build dist/
npm run typecheck
npm run typecheck:tests
npm run build

# Run unit, parity, fuzz, and Seneca plugin tests
npm test

# Run fastPath vs plain-check benchmarks
npm run bench

# Verify Lean specification (requires Lean 4 / lake)
cd spec && lake build

# Verify Aontu model, 16 diagrams, theorem links, src/gen/, and docs/
./model/check.sh

# Regenerate src/gen/ or docs/optimisations.md after editing model/
npm run codegen
npm run docs:gen
```

CI runs four jobs on every push and pull request:
1. Lean 4 specification build (`spec/`)
2. TypeScript typecheck, build, zero-direct-DB-driver gate, and full plugin/parity/fuzz test suite (Node 24)
3. PostgreSQL 18 integration tests via `seneca-postgres-store` (including mixed multi-store `mem + jsonfile + postgres`)
4. DynamoDB Local integration tests via `@seneca/dynamo-store` (asserting 0 `ScanCommand` calls on GSI keyed K-way paged lists)
