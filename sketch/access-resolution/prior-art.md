# Prior art: listing what an actor may see

This is a working paper beside [plan.md](plan.md). It surveys how other
systems list what a subject may see, and ranks what SenecaAccess could take
from them. Nothing in it is adopted.

SenecaAccess defines a list as a filter: each entity returned is checked as
if it had been loaded alone, and that check always runs
(`Policy.mem_visible_iff_load`). So any pre-filter on the store is safe when
it never drops an entity the check would allow. This survey asks how other
systems answer "which objects may this subject see", and what SenecaAccess
could take from them.

Claims marked "from memory" were not checked against a source.

## 1. The shapes of solution

| Shape | What it does | Systems |
|---|---|---|
| Check each after loading | Load candidates, check each, drop the refused. Also called late binding or post-filtering. | OpenFGA "search, then check", SpiceDB `CheckBulkPermissions`, Zanzibar for search, late-binding enterprise search |
| Push the rule into the query | Evaluate the policy with the record unknown, and run what is left as a store filter. | Oso `list_local`, OPA partial evaluation, Cerbos `PlanResources`, Cedar partial evaluation, PostgreSQL RLS, Hasura, PostgREST, CanCanCan, Pundit scopes, Elasticsearch DLS |
| Look up from a precomputed index | Keep a materialised map from subject to objects, or store the access list on each object. Also called early binding. | Zanzibar Leopard, SpiceDB `LookupResources` and Materialize, OpenFGA `ListObjects` and changes-fed index, Oso `list`, Salesforce share tables |
| Require the query to prove itself | Refuse any query whose possible results could include a refused record. | Firestore rules, DynamoDB `LeadingKeys`, Kubernetes `resourceNames` on list |
| Do not filter | Allow or refuse the list as a whole. | Kubernetes RBAC, AWS IAM list actions |

## 2. Systems

**Google Zanzibar.** Check answers one question; Expand returns the userset
tree of an object, which the paper says lets clients "build efficient search
indices for access-controlled content". Leopard is an index of flattened
group membership (`GROUP2GROUP`, `MEMBER2GROUP`) held as sorted integer
sets, built offline and kept current by an incremental layer fed from the
Watch API; one tuple change can yield tens of thousands of index events. A
zookie carries a timestamp: a check is evaluated at a snapshot no older than
it, otherwise at a default staleness chosen for speed. Source: [Zanzibar
paper](https://storage.googleapis.com/gweb-research2023-media/pubtools/5068.pdf).

**SpiceDB.** `LookupResources` returns every resource of a type a subject
may reach, supports a cursor, and is "a heavy request" past about 10,000
results. For larger sets the guide advises fetching database pages and
checking them with `CheckBulkPermissions`, at one ZedToken revision, with
cursor rather than offset pagination. Materialize streams permission gains
and losses so a service can keep a local table and join against it; it lags,
and does not cover caveats, wildcards or expiring relationships. Consistency
is per request: `minimize_latency`, `at_least_as_fresh`,
`at_exact_snapshot`, `fully_consistent`. Sources: [list
endpoint](https://authzed.com/docs/spicedb/modeling/protecting-a-list-endpoint),
[consistency](https://authzed.com/docs/spicedb/concepts/consistency),
[Materialize](https://authzed.com/docs/authzed/concepts/authzed-materialize).

**OpenFGA.** `ListObjects` returns objects of a type a user relates to,
capped by default at 1,000 results and a 3 second deadline, returning what
it found in time. The search guide gives three options: search then
batch-check; build a local index from the `/changes` feed, intersect, then
check to catch revocations; or list IDs then search, which needs the whole
list before sorting. Its consistency settings are from memory
(`MINIMIZE_LATENCY`, `HIGHER_CONSISTENCY`). Sources: [relationship
queries](https://openfga.dev/docs/interacting/relationship-queries), [search
with
permissions](https://openfga.dev/docs/interacting/search-with-permissions).

**Oso Cloud.** `list` returns authorised IDs and suits up to about 10,000
per user. `list_local` evaluates central facts and returns a SQL `WHERE`
clause over local tables, mapped by a data bindings file, for PostgreSQL and
MySQL; the database then sorts, pages and joins. A rule with an
unconstrained variable cannot be listed. Freshness follows fact
synchronisation. Source: [list
filtering](https://www.osohq.com/docs/develop/enforce/list-filtering).

**Open Policy Agent.** Partial evaluation marks inputs as unknown, resolves
the rest, and leaves conditions on the unknowns. The compile API turns these
into SQL or UCAST (a JSON conditions tree with adapters such as Prisma); a
contrib example targets Elasticsearch. Only a fragment of Rego translates.
Answers are as fresh as the database. Sources: [data
filtering](https://www.openpolicyagent.org/docs/filtering),
[UCAST](https://openpolicyagent.org/docs/filtering/ucast-syntax),
[Elasticsearch
example](https://github.com/open-policy-agent/contrib/blob/main/data_filter_elasticsearch).

**Cerbos.** `PlanResources` takes principal, action and resource kind and
answers `KIND_ALWAYS_ALLOWED` (no filter), `KIND_ALWAYS_DENIED` (empty
result) or `KIND_CONDITIONAL` with an expression tree. Conditions on the
principal alone are resolved and leave the tree. Reference adapters
translate it for Prisma, Drizzle, Mongoose, SQLAlchemy and others. Cerbos is
stateless, so freshness is the database's. Source: [filtering
resources](https://docs.cerbos.dev/cerbos/latest/recipes/filtering-resources).

**Cedar and Amazon Verified Permissions.** Cedar's type-aware partial
evaluation leaves residual policies for unknown parts, and its Lean
specification defines `reauthorize`, which finishes a partial answer with
the concrete request. Policy slicing keeps only policies whose principal and
resource scope can match; Verified Permissions says it considers only the
relevant subset. Verified Permissions batches up to 30 decisions sharing a
principal or resource, and no list operation was found. Cedar was built by
verification-guided development: a Lean model with proofs, and differential
random testing that runs millions of generated inputs through the Lean model
and the Rust engine and compares answers, daily, which found 21 bugs. This
is the nearest prior art to keeping SenecaAccess optimisations in parity
with its Lean rule. Sources: [How we built
Cedar](https://arxiv.org/abs/2407.01688), [TPE
authoriser](https://cedar-policy.github.io/cedar-spec/docs/Cedar/TPE/Authorizer.html),
[policy
slice](https://cedar-policy.github.io/cedar-spec/docs/Cedar/Slice/PolicySlice.html),
[batch
authorisation](https://aws.amazon.com/about-aws/whats-new/2023/11/amazon-verified-permissions-supports-batch-authorization).

**PostgreSQL row level security.** Policies' `USING` expressions are added
to every query on the table: permissive ones joined with `OR`, restrictive
ones with `AND`, and no policy means deny. They run before the user's
conditions, except `LEAKPROOF` functions, which the planner may apply
earlier. A non-leakproof operator in `WHERE` can stop an index scan;
`security_barrier` views carry the same trade. Answers are always current.
Sources: [row
security](https://www.postgresql.org/docs/current/ddl-rowsecurity.html),
[security
barrier](https://www.postgresql.org/docs/current/rules-privileges.html).

**Hasura and PostgREST.** Hasura row permissions are boolean expressions
over columns, session variables and relationships. PostgREST switches to a
database role from the JWT and leaves rows to RLS (from memory; its page
could not be fetched). Sources:
[Hasura](https://hasura.io/docs/2.0/auth/authorization/permissions/row-level-permissions/),
[PostgREST](https://docs.postgrest.org/en/stable/explanations/db_authz.html).

**Firestore rules.** "Rules are not filters": a query is checked against its
potential result set, and fails whole unless its constraints prove the rule,
so a rule on `resource.data.author` needs `where("author", "==", uid)`.
Source: [securely query
data](https://firebase.google.com/docs/firestore/security/rules-query).

**Elasticsearch document level security.** A role carries a query, templated
with the user's metadata; role queries are joined with `OR`. Documents must
hold the fields, which an ingest processor can add. Role query results are
cached as Lucene bitsets, bounded by `xpack.security.dls.bitset.cache.size`.
Aggregations can still reveal terms and counts from hidden documents.
Sources:
[DLS](https://www.elastic.co/docs/deploy-manage/users-roles/cluster-or-deployment-auth/controlling-access-at-document-field-level),
[security
settings](https://www.elastic.co/docs/reference/elasticsearch/configuration-reference/security-settings).

**Enterprise search trimming.** Early binding indexes each document's access
list and filters in the query, and risks stale lists. Late binding filters
after retrieval, and can show a total larger than the page. Sources:
[Hyland](https://docs.hyland.com/PS/en_US/10.5/Web/DocumentLevelSecurity.html),
[Google
2006](https://cloud.googleblog.com/2006/12/document-level-security-with-enterprise.html).

**Salesforce.** Grants are rows in an object share table (record, grantee,
access level, row cause), and group maintenance tables hold precomputed
membership, including hierarchy groups. A query joins record, share and
membership tables. Sharing to a group is one row, not one per member.
Source: [Record-Level Access: Under the
Hood](https://developer.salesforce.com/docs/platform/salesforce-record-access-under-the-hood/guide/record-level-access-under-the-hood.html).

**CanCanCan and Pundit.** CanCanCan's `accessible_by` turns rules with hash
conditions into one SQL `WHERE`, with `cannot` as `NOT`; one rule given only
as a block makes that impossible. Pundit's `Scope#resolve` is hand-written
beside the per-record policy, and nothing checks that the two agree;
`verify_policy_scoped` only checks a scope was used. Sources:
[CanCanCan](https://github.com/CanCanCommunity/cancancan/blob/develop/docs/fetching_records.md),
[Pundit](https://github.com/varvet/pundit).

**Tenant column and DynamoDB keys.** A shared tenant column, indexed first,
is the common scope (from memory as a general practice). DynamoDB asks for
keys designed from the access patterns; a filter expression runs after the
read, so it costs the same capacity, and the 1 MB read limit applies before
it. IAM's `dynamodb:LeadingKeys` limits items to a partition key, and a
request without one, such as `Scan`, needs an explicit `Null` condition to
be refused. Sources: [NoSQL
design](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/bp-general-nosql-design.html),
[filter
expressions](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Query.FilterExpression.html),
[fine-grained
access](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/specifying-conditions.html).

**Kubernetes RBAC and AWS IAM.** Kubernetes authorises on request
attributes, not object contents. A `list` limited by `resourceNames` must
carry a matching `metadata.name` field selector. `s3:ListAllMyBuckets` takes
only resource `*`. Neither filters a list per object. Sources: [Kubernetes
authorisation](https://kubernetes.io/docs/reference/access-authn-authz/authorization/),
[RBAC](https://kubernetes.io/docs/reference/access-authn-authz/rbac/), [S3
actions](https://docs.aws.amazon.com/service-authorization/latest/reference/list_s3.html).

## 3. Extra fields and indexes on records

Each is a pre-filter. It never drops an allowed entity when every entity the
check allows satisfies it; it need not be exact.

| Technique | Store support | Write cost | Never drops an allowed entity when |
|---|---|---|---|
| Access list or principal tokens (array of grantee ids or tokens) | SQL: PostgreSQL array with GIN (`&&`, `@>`), else a join table. MongoDB: multikey index, at most one array per compound index. DynamoDB: keys are scalar, so one item per token in a GSI. | Every grant or membership change rewrites the lists it touches. | Every token that allows an entity is on it when the query runs. Stale lists drop. |
| Permission bitfield per record | SQL: bitwise operators, not indexable in general (from memory). MongoDB: `$bitsAllSet` cannot use an index. DynamoDB: no bitwise query. | Small. | The bit meanings are fixed and set on every write. Useful only as a post-read test. |
| Roaring bitmap of allowed ids per actor | In memory, or an extension (from memory: `pg_roaringbitmap`). Lucene, Druid and Pinot use Roaring internally. | Recompute or patch per change. | Ids are added before or with the grant that allows them. |
| Bloom filter or signature file | PostgreSQL `bloom` index: equality only, `int4` and `text`, false positives rechecked. Signature files are from memory (1980s text retrieval). Not in MongoDB or DynamoDB. | Small. | Always: a Bloom filter has no false negatives. |
| Composite index starting with tenant or owner | SQL, MongoDB: compound index. DynamoDB: partition key. | One index entry. | The filter on that field is implied by every allowing clause. |
| Hashed signature of a field combination | Any store: one more indexed field, or an array of them. | Recompute when a covered field changes; backfill when a new combination appears. | The hash is computed from the same typed values on both sides. Collisions only add. |
| Materialised per-actor access set | A table or collection of (actor, entity); DynamoDB adjacency items. | Fan-out: one group change can touch many rows (Leopard: tens of thousands). | It is fed from every source of change, and the store is read at a revision no older than the change. |

Each row holds for a pre-filter that stands for granted patterns. Under
"not", as for an exclusion, a false positive drops an allowed entity, so
none of these stands for an exclusion.

## 4. What SenecaAccess could take, ranked

One rule binds each idea. A pre-filter is safe when every entity the check
allows satisfies it, with the message, actor, system values and operation
context of the list held fixed. Each is to be stated and proved in the Lean,
and also run by differential random testing against `Policy.visible`, as
Cedar does. The plain check, page by page, is the base case and needs no
proof.

**1. A residual query from the policy, with three outcomes.** Take the flat
clauses (`Policy.allowsEntity_iff_clauses`), put the load message, actor
fields and system values in, and keep each grant pattern's `@field` pairs. A
pair on a known key that fails removes the clause; one that holds is
dropped. An unknown pair, a derived value or a field of a named record
fetched per entity, is dropped from a grant, since dropping a conjunct only
widens. Exclusions can all be left to the final check; the plan also narrows
by those whose pairs are all known or on the entity's own fields. The
residual is an `OR` of `AND`s of `field = value`; a star becomes "field has
a value", or is dropped. No clauses left is Cerbos's always denied; a clause
left empty, where no exclusion applies, is always allowed. To prove: the
residual holds of every entity `AllowsEntity` allows. Cost: one compile per
policy and actor, cacheable. Most stores take one equality object per query,
so an `OR` is one query per clause, merged by id (whether a given Seneca
store accepts `$or` or arrays is from memory).

**2. The operation context as part of the request, with indexes that start
with it.** The context ids (`org_id = o0`) narrow what the list asks for:
the plan makes being within the context a rule of its own, so narrowing by
these ids is exact for that half of the check. It is still stated and
proved, as every faster method is. Where a residual clause also fixes an
owner field, a composite index led by that field serves both. Ownership
fields still grant nothing. Cost: one index per common list.

**3. Hashed signatures of the field combinations grants use.** The keys of
the `@field` parts of all grant patterns form a few key sets. For each,
store on the entity a token hashing the key set and its typed values, in an
array field with a multikey or GIN index. A residual clause maps to one
token, so the list becomes `tokens contains any of [...]`. This does not
depend on the actor, so membership changes cost nothing. To prove: an entity
that matches a pattern's field part carries that pattern's token, which
needs the encoding to keep `7` and `"7"` apart. Cost: recompute on writes to
covered fields; backfill when a policy brings a new key set. DynamoDB needs
one item per token.

**4. Per-actor allowed-id sets, cached.** Leopard, Materialize and
Salesforce show this is fast and hard to keep fresh. Safe only if the set is
a superset at read time; a stale set drops. Use it as a cache keyed by
policy version.

**What does not fit.** Bitfields give no indexed query in MongoDB or
DynamoDB, and an exact value needs a bit per value. Database RLS ties the
plugin to SQL. Firestore's refusal changes the answer: the spec returns the
visible entities, it does not refuse the list. Pundit's hand-written scopes
are what the Lean parity rule forbids. Derived values are CanCanCan's
blocks: they cannot be pushed into a query, only dropped from it.

## 5. Pagination, counts and sorting under an access filter

| Approach | Limit and skip | Sort | Total count |
|---|---|---|---|
| Check after loading | Store limit comes before the check, so pages are short. Loop until full; use a cursor, not skip, since the store cannot know the offset of allowed rows (SpiceDB). | Store sorts; the check keeps order. | Unknown without checking every row. |
| Exact query (RLS, Oso `list_local`) | Store handles them. | Store. | Exact. |
| Superset query then check | As for check after loading, with fewer loops. | Store. | Store count is an upper bound. |
| Id list then search | Needs the whole list first (OpenFGA, `ListObjects` cap). | Only after the whole list. | Exact if the list is whole. |
| Prove-itself (Firestore) | Rules may bound `limit`. | Store. | Exact for an accepted query. |

DynamoDB applies its 1 MB read before the filter expression, so a page may
be empty while more items remain.

What leaks when done wrongly: a count taken from the pre-filter tells how
many hidden entities exist, as Elasticsearch warns for aggregations. Skip
counted on the superset shows where hidden rows sit. An error or timing that
differs on a hidden row, the reason for PostgreSQL's leakproof rule, tells a
value. Page cursors name the last entity returned, not a store offset. A
count is exact (every candidate checked), bounded ("more than 100"), or left
out.

## 6. Sources

- https://storage.googleapis.com/gweb-research2023-media/pubtools/5068.pdf
- https://authzed.com/docs/spicedb/concepts/querying-data
- https://authzed.com/docs/spicedb/modeling/protecting-a-list-endpoint
- https://authzed.com/docs/spicedb/concepts/consistency
- https://authzed.com/docs/authzed/concepts/authzed-materialize
- https://openfga.dev/docs/interacting/relationship-queries
- https://openfga.dev/docs/interacting/search-with-permissions
- https://www.osohq.com/docs/develop/enforce/list-filtering
- https://www.openpolicyagent.org/docs/filtering
- https://openpolicyagent.org/docs/filtering/ucast-syntax
- https://github.com/open-policy-agent/contrib/blob/main/data_filter_elasticsearch
- https://docs.cerbos.dev/cerbos/latest/recipes/filtering-resources
- https://arxiv.org/abs/2407.01688
- https://cedar-policy.github.io/cedar-spec/docs/Cedar/TPE/Authorizer.html
- https://cedar-policy.github.io/cedar-spec/docs/Cedar/Slice/PolicySlice.html
- https://docs.aws.amazon.com/verifiedpermissions/latest/userguide/terminology.html
- https://aws.amazon.com/about-aws/whats-new/2023/11/amazon-verified-permissions-supports-batch-authorization
- https://www.postgresql.org/docs/current/ddl-rowsecurity.html
- https://www.postgresql.org/docs/current/rules-privileges.html
- https://www.postgresql.org/docs/current/functions-array.html
- https://www.postgresql.org/docs/current/gin.html
- https://www.postgresql.org/docs/current/bloom.html
- https://hasura.io/docs/2.0/auth/authorization/permissions/row-level-permissions/
- https://docs.postgrest.org/en/stable/explanations/db_authz.html
- https://firebase.google.com/docs/firestore/security/rules-query
- https://www.elastic.co/docs/deploy-manage/users-roles/cluster-or-deployment-auth/controlling-access-at-document-field-level
- https://www.elastic.co/docs/reference/elasticsearch/configuration-reference/security-settings
- https://docs.hyland.com/PS/en_US/10.5/Web/DocumentLevelSecurity.html
- https://cloud.googleblog.com/2006/12/document-level-security-with-enterprise.html
- https://developer.salesforce.com/docs/platform/salesforce-record-access-under-the-hood/guide/record-level-access-under-the-hood.html
- https://github.com/CanCanCommunity/cancancan/blob/develop/docs/fetching_records.md
- https://github.com/varvet/pundit
- https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/bp-general-nosql-design.html
- https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Query.FilterExpression.html
- https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/specifying-conditions.html
- https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/HowItWorks.CoreComponents.html
- https://www.mongodb.com/docs/manual/core/indexes/index-types/index-multikey/
- https://www.mongodb.com/docs/manual/reference/operator/query/bitsAllSet/
- https://github.com/RoaringBitmap/RoaringBitmap
- https://kubernetes.io/docs/reference/access-authn-authz/authorization/
- https://kubernetes.io/docs/reference/access-authn-authz/rbac/
- https://docs.aws.amazon.com/service-authorization/latest/reference/list_s3.html
