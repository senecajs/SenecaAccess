# SenecaAccess specification

A [Lean 4](https://lean-lang.org) specification of the core of the
SenecaAccess permission model: a query checked against sets of patterns.

Its patterns, the queries they are matched against, what it is for a
pattern to match, and the found value are patrun's. They are taken from
[patrun's own Lean definition](https://github.com/rjrodger/patrun/tree/master/spec),
which this package requires. A name under `Patrun`, such as
`Patrun.Matches`, comes from that definition. Every other name is this
specification's own.

It covers whether an actor may call a message, how the permissions an actor
holds are merged and excluded from, and how the same check applies to
entities. For what this can and cannot express, and how it compares with
role-based, attribute-based and relationship-based systems, see
[docs/models.md](docs/models.md). For how much of a permission model from
outside it decides, see [docs/coverage](docs/coverage/README.md).

## The rule

An actor may call a Seneca message only with permission, and the answer is
always yes or no.

The message is put to the rule as a query. A permission is a set of
patterns of the kind patrun uses. It permits a query that matches at least
one of its patterns. A permission only grants.

A policy answers the call. It merges the permissions the actor holds, and
takes exclusions away. Which permissions an actor holds is worked out
before the policy is asked: a policy has no actor in it, and looks nothing
up.

| Concept    | Lean                 | Whose     | Meaning                                                  |
| ---------- | -------------------- | --------- | -------------------------------------------------------- |
| Value      | `Patrun.Value`       | patrun    | A string, a number or a boolean, which keeps its type.   |
| Query      | `Patrun.Query`       | patrun    | A value, or none, for each key.                          |
| Pattern    | `Patrun.Pattern`     | patrun    | A list of key/value pairs.                               |
| Star       | `Patrun.star`        | patrun    | The pattern value `*`, which takes any value.            |
| Within     | `Within`             | this spec | Every value of one query is a value of the other, at the same key. |
| Match      | `Patrun.Matches`     | patrun    | The query has every pair's value, or any value for a star. |
| Permission | `Permission`         | this spec | A set of patterns. It only grants.                       |
| Permit     | `Permission.Permits` | this spec | At least one pattern in the set matches the query.       |
| Policy     | `Policy`             | this spec | Permissions merged, with exclusions taken away.          |
| The rule   | `Policy.Allows`      | this spec | The policy allows the query.                             |

With every definition unfolded, what a permission permits reads
(`Permission.permits_iff`):

```lean
permission.Permits query ↔
  ∃ pattern ∈ permission,
    ∀ pair ∈ pattern, ∃ value, query pair.1 = some value ∧ (pair.2 = star ∨ pair.2 = value)
```

A query gives each key a value or none. A key is a string. A value is a
string, a number or a boolean, and it keeps its type: a value is the same
as another only when both have the same type and are equal in it. So the
number `7` is not the string `"7"`, and `true` is not the string `"true"`.
The Lean calls a string value a text (`Value.text`), so the text `*` is the
string `*`.

A Seneca message gives a query as patrun reads one (patrun's reference page
[What patterns and queries hold](https://rjrodger.github.io/patrun/reference/values.html)):
a key has a value when it is the message's own top-level property and
holds a string, a number or a boolean. So `{ id: 7 }` gives `id` the number
`7`, and a pattern written with the string `"7"` does not match it
(`SenecaAccess/Examples.lean` has the case). Anything else, `null`, `NaN`,
an infinity, an object or an array among them, is no value. The message
itself has to be a plain object, such as a literal or what `JSON.parse`
returns: for anything else, an instance of a class among them, patrun finds
nothing. The Lean does not model this reading: it starts from the query.
Below, a fact is a key and its value in a query.

This is patrun's definition as this package requires it. No release of
patrun answers this way yet. patrun 10.0.0, the latest, reads a number or a
boolean as its text, as the earlier npm releases named under
[Scope](#scope) do, so there `7` and `"7"` are one value. patrun's master
branch, at the commit this package pins, keeps them apart.

A pattern pair whose value is the star, `*`, asks only that the query has a
value for the key, of any type (`matches_star_iff`). So a grant can ask
that a fact is present. An exclusion with the star refuses every query that
has a value for its key, so a policy can require that a fact is absent
(`Policy.allows_excluding_star_iff`). The cost is that the text `*` cannot
be asked for as an exact value, and that a value taken from data must not
reach a pattern as that text: see
[Escaping the star](#escaping-the-star).

## Policies

A policy is built in three ways, and `Policy.Allows` says what each allows.

| Policy       | Lean                      | Allows                                           |
| ------------ | ------------------------- | ------------------------------------------------ |
| A grant      | `Policy.grant permission` | What the permission permits.                     |
| A merge      | `first.union second`      | What either part allows.                         |
| An exclusion | `base.excluding excluded` | What `base` allows and `excluded` does not permit. |

```lean
def Allows : Policy → Query → Prop
  | .grant permission, query => permission.Permits query
  | .union first second, query => first.Allows query ∨ second.Allows query
  | .excluding base excluded, query => base.Allows query ∧ ¬ excluded.Permits query
```

- **A single grant is the permission.** A policy with no exclusions is one
  permission, the union of its grants (`Policy.allows_iff_permits_grants`).
- **A merge allows what any part allows** (`Policy.allows_merge`), in any
  order and grouping (`Policy.allows_union_comm`,
  `Policy.allows_union_assoc`). This is how permissions from several
  sources become what one actor may do.
- **An exclusion is a permission too**: a set of patterns. It only takes
  away, and it wins over everything granted inside it
  (`Policy.not_allows_excluding_of_permits`).
- **Where an exclusion sits is how far it reaches.** Around one part of a
  merge, it spares the other parts. Around the merge, it applies to every
  part (`Policy.allows_excluding_union`).
- **Nesting adds nothing.** Every policy comes to a flat list of clauses,
  each a grant with what is excluded from it (`Policy.allows_iff_clauses`).

An exclusion needs the facts it tests. A permission ignores extra
properties, so leaving a property out can only lose access. With an
exclusion, leaving a property out can gain access: the exclusion is not met
when the fact it tests is missing (`Policy.exception_exists`). Only an
exclusion can turn a yes into a no (`Policy.Allows.extend_of_not_excluded`).

## Entities

An entity is a record of fields. Its fields are not in the message that
asks for it, so they are known only after it has been loaded. The check is
the same rule applied to more facts: those of the context, the actor and
the loaded entity, each a query, gathered into one query and put to the
policy.

| Concept                | Lean                     | Meaning                                           |
| ---------------------- | ------------------------ | ------------------------------------------------- |
| Context, actor, entity | `Patrun.Query`           | Each is a query. The entity's holds its fields.   |
| Gathered query         | `gather`                 | The three put together, for one decision.         |
| Entity check           | `Policy.AllowsEntity`    | The policy allows the gathered query.             |
| Operation              | `EntityOperation`        | `load`, `remove`, `create` or `update`.           |
| Operation check        | `Policy.AllowsOperation` | What each operation must have allowed.            |
| List                   | `Policy.visible`         | The entities of a result that the actor may read. |

What each operation checks:

| Operation | Checked                                              |
| --------- | ---------------------------------------------------- |
| load      | the stored entity                                    |
| remove    | the stored entity                                    |
| create    | the entity to be written                             |
| update    | the stored entity and the entity to be written, both |
| list      | the read check on each entity returned               |

## The found value

A pattern can hold data, as it does in patrun. Patterns that hold data are
a patrun router (`Patrun.Router`), and the found value is what the router's
`find` answers (`Patrun.Router.find`). It never changes the yes or no
answer: something is found exactly when the router's patterns, taken as a
permission (`Permission.ofRouter`), permit the query (`find_isSome_iff`).
The theorem asks for a valid router (`Patrun.Router.Valid`), and every
router made by adding patterns to an empty one is valid
(`Patrun.Router.empty_valid`, `Patrun.Router.add_valid`).

Which pattern is found is patrun's to say, and patrun proves it. `find`
gives the data of the matching pattern that comes before every other match
(`Patrun.Router.find_spec`). The order (`Patrun.Before`) puts more pairs
first, and a pair with the star counts as a pair. Two matching patterns
with as many pairs are compared pair by pair, each with its keys in the
router's key order. At the first pair where they differ, the pattern whose
key comes first comes first (`Patrun.Before.of_key_lt`). When the key is
the same, the pattern with an exact value there comes first, and not the
one with the star (`Patrun.Before.of_exact_star`). Two different patterns
that match one query are never level (`Patrun.Before.total`). So two
routers with the same key order, whose patterns hold the same data, find
the same value, in whatever order the patterns were added
(`Patrun.Router.find_eq_of_table_eq`). A pattern holds the data added to
it last, whatever is added to other patterns
(`Patrun.Router.get_add_same`, `Patrun.Router.get_add_other`), and
nothing once it is removed (`Patrun.Router.get_remove_same`).

The found value is one pattern's data. Every pattern that matches is
patrun's to give as well. `matches` answers each of them once, with its
data, in the order `Patrun.Before` (`Patrun.Router.matches`,
`Patrun.Router.matches_spec`), and its first entry holds the found value
(`Patrun.Router.find_eq_matches_head`). Both theorems ask for a valid
router.

A permission can be held in a router. The rule gives every list of pairs a
meaning, but a router stores a pattern in canonical form (`Patrun.canon`):
each key once, the value given last winning, in the router's key order. It
refuses a pattern with an empty key. So a list that gives one key two
different exact values asks for both and matches nothing, while stored it
is the pattern with the value given last. For a pattern that gives each key
once, as an object does, the stored form matches the same queries
(`matches_canon_iff`). If the pattern also has no empty key, adding it to a
router adds exactly the queries it matches (`permits_ofRouter_add_iff`).

The router that holds a permission (`Permission.toRouter`) is valid with
any key order (`Permission.toRouter_valid`). A permission is well keyed
(`Permission.WellKeyed`) when each of its patterns gives each key once and
has no empty key. The router that holds a well keyed permission finds
something exactly when the permission permits
(`Permission.find_toRouter_isSome_iff`).

## Escaping the star

A pattern value of `*` is the star, and nothing written in a pattern
stands for the text `*` itself: no policy asks for it
(`Policy.no_policy_asks_for_star_text`, `Policy.no_policy_asks_for_star`).
In a query, `*` is a value like any other. Only a pattern reads it as the
star. The star is the string `*` alone: a number or a boolean is never the
star.

This matters wherever a pattern value comes from data. The calling code is
the code that builds the permissions an actor holds and puts the queries:
what the coverage analyses call the application. It writes values from
records into patterns: the id of an organisation or a user, the name of a
file, an address. If such a value is the text `*`, the pattern is not the
one that was meant.

- **In a grant, it takes every value of the key.** `org: acme` reaches one
  organisation. `org: *` reaches them all.
- **In an exclusion, it refuses every value of the key.** An exclusion of
  that one pair refuses every query that has the key
  (`Policy.allows_excluding_star_iff`).

It need not happen by accident. Whoever names a thing that a pattern is
later built from, such as a file or a branch rule, can name it `*`.

The rule is left as it is, and this specification defines no escape. The
calling code makes sure that the values it writes into permissions are
escaped, so that none is read as the star, by a mechanism of its own
choice. Three ways serve:

- Keep `*` out where the values are made, as with ids the code generates
  itself.
- Name the thing by another value that is never `*`, such as its id in
  place of its name.
- Write every value of the key another way: put a fixed mark before it, or
  encode it.

Whatever the mechanism, it has to keep four things.

- **No value from data reaches a pattern as the text `*`.**
- **The star the author writes is left as it is.** An escape that changed
  it would end what it asks for: an exclusion written with the star would
  stop refusing.
- **A key's values are written one way.** A pattern value is compared
  with the query's value for exact equality. So where the values of a key are
  marked or encoded, every exact value of that key is: in every pattern,
  those the author writes by hand among them, and in the fact wherever it
  is given, in the message, the context, the actor or the entity. A number
  or a boolean is never read as the star, so it can be left as it is, on
  both sides. Where it is escaped, it is escaped on both sides, and it is
  then the string the escape makes of it. Where one side is escaped and the
  other is not, the pattern does not match. A grant then refuses. An
  exclusion fails open: it lets the query through.
- **Two values stay two.** If an escape writes two values as the same
  value, a pattern written for one matches the other. An escape that writes
  the number `7` as the string `"7"`, and leaves the string `"7"` as it is,
  makes one value of those two.

With these kept, a pattern of one pair asks for exactly the value written
(`matches_single_iff`), and a grant on a list of values permits exactly
those values (`Permission.permits_ofValues_iff_of_star_not_mem`).

No theorem is about an escape, since the specification defines none. A
theorem that depends on one says so in a hypothesis: the boundary theorems
of the [B2B SaaS analysis](docs/coverage/saas.md) ask that no organisation
written into a pattern is `*`.

Two of the [coverage analyses](docs/coverage/README.md) meet a stored
value of `*`, and each takes a way round it.

- **GitHub.** A protection rule for every branch has the pattern `*`. An
  allowance on a rule named by that pattern would pass every rule of the
  repository, so a rule is named by its stored id
  (`no_policy_asks_for_rule_star`).
- **Cloudflare.** An R2 object key may be `*`. Every object key is written
  with the mark `key:` before it, in the credential's record and in the
  entity. A credential that names the object `*` then reaches that object,
  and is refused another.

All of this is about the star alone. The globs and intervals a patrun
router can be given are outside this specification, and code that turns
them on has more to escape. A mark is not enough there: where globs work,
`key:*` is itself a glob. patrun's page
[How a match is chosen](https://rjrodger.github.io/patrun/reference/matching.html)
says what its matchers read.

## What is proved

| Property                                      | Where                                                  |
| --------------------------------------------- | ------------------------------------------------------ |
| A key has one value in a query                | by construction: a query is a function                 |
| Binary: the answer can be computed            | the `Decidable` instances for `Permission.Permits` and `Policy.Allows` |
| Default deny                                  | `Permission.not_permits_nil`, `Policy.not_allows_of_grants_eq_nil` |
| Grants only add, none takes away              | `Permission.Permits.mono`, `Policy.Allows.grant_mono`, `Policy.Allows.union_left` |
| A permission is a set                         | `Permission.permits_congr`, `Permission.permits_append` |
| The order of a pattern's pairs does not matter | `matches_congr_pairs`                                 |
| Specificity does not matter to the answer     | `Permission.permits_cons_of_contains`                  |
| Asking for less matches more                  | `Patrun.Matches.of_contains`                           |
| A permission ignores values for extra keys    | `matches_of_within`, `matches_congr`, `Permission.Permits.extend` |
| The empty pattern matches everything          | `matches_nil`, `Permission.permits_of_empty_mem`       |
| An exact value asks for that value            | `matches_single_iff`                                   |
| The star asks only that the key has a value   | `matches_star_iff`, `Permission.permits_star_iff`      |
| A query is nothing more than its values       | `Within.antisymm`                                      |
| A single grant is the permission              | `Policy.allows_grant`                                  |
| A merge allows what any part allows           | `Policy.allows_merge`, `Policy.allows_grant_append`    |
| The order of a merge does not matter          | `Policy.allows_union_comm`, `Policy.allows_union_assoc` |
| A policy without exclusions is one permission | `Policy.allows_iff_permits_grants`                     |
| A policy allows nothing its grants do not     | `Policy.Allows.permits_grants`                         |
| An exclusion only takes away, and it wins     | `Policy.Allows.of_excluding`, `Policy.not_allows_excluding_of_permits` |
| An exclusion around a merge reaches every part | `Policy.allows_excluding_union`, `Policy.Allows.excluding_one` |
| Every policy is a flat list of clauses        | `Policy.allows_iff_clauses`                            |
| When facts are added, only an exclusion can turn a yes into a no | `Policy.Allows.extend_of_not_excluded`, `Policy.Allows.extend` |
| A missing fact can escape an exclusion        | `Policy.exception_exists`                              |
| A policy sees a query only through its patterns | `Policy.allows_congr`                                |
| Gathering takes the context first, then the actor, then the entity | `gather_apply`, `gather_queryOf` |
| A list shows exactly the readable entities    | `Policy.mem_visible_iff`                               |
| An update needs the stored entity allowed     | `Policy.allowsEntity_stored_of_update`                 |
| An update needs the written entity allowed    | `Policy.allowsEntity_updated_of_update`                |
| An exclusion around a policy holds on both sides of an update | `Policy.not_allowsOperation_update_of_excluded` |
| An entity that an exclusion around a policy excludes is never listed | `Policy.not_mem_visible_of_excluded` |
| Allowing more queries allows more operations  | `Policy.AllowsOperation.mono`, `Policy.mem_visible_mono` |
| The found value never changes the answer      | `find_isSome_iff`, `find_gather_isSome_iff`            |
| patrun's: `find` answers as defined, in whatever order different patterns were added | `Patrun.Router.find_spec`, `Patrun.Before.total`, `Patrun.Router.find_eq_of_table_eq` |
| patrun's: `matches` answers every matching pattern with its data, and the found value is the data of the first | `Patrun.Router.matches_spec`, `Patrun.Router.find_eq_matches_head` |
| The stored form of a pattern that gives each key once matches the same queries | `matches_canon_iff` |
| Adding a pattern that gives each key once, and has no empty key, adds what it matches | `permits_ofRouter_add_iff` |
| A well keyed permission can be held in a router | `Permission.toRouter_valid`, `Permission.find_toRouter_isSome_iff` |
| Roles are a special case                      | `Policy.ofRoles_allows_iff`, `Permission.permits_flatMap` |
| Access lists are a special case               | `Permission.permits_ofValues_iff`, `Permission.permits_ofValues_iff_of_star_not_mem` |
| Exceptions are a special case of a policy     | `Policy.allows_excluding_ofValues_iff`                 |
| First-match rule lists are a special case     | `Policy.ofRules_allows_iff`                            |
| A permission cannot express an exception      | `Permission.no_exception`                              |
| A permission cannot require absence           | `Permission.no_permission_requires_absence`            |
| A policy can require absence                  | `Policy.allows_excluding_star_iff`, `Policy.absence_exists` |
| A policy cannot tell apart values it does not write | `Policy.allows_congr_unwritten`                  |
| Two facts cannot be related                   | `Policy.no_policy_relates_two_keys`                    |
| The text `*` cannot be asked for              | `Policy.no_policy_asks_for_star_text`                  |

Every theorem is proved in full. There is no `sorry`. The worked examples
are proofs as well.

No theorem here, and none of patrun's that the table cites, depends on
anything beyond Lean's three standard axioms: `propext`,
`Classical.choice` and `Quot.sound`. Many depend on none of them. Lean's
`#print axioms` shows which.

## Scope

- A key is a string. A value is a string, a number or a boolean. A pattern
  value is compared for exact equality, and a value of one type is never
  equal to a value of another, unless the pattern value is the star, which
  takes any value of any type. The text `*` cannot be asked for as an exact
  value. Keeping that text out of the values written into permissions is
  the calling code's part: see [Escaping the star](#escaping-the-star).
- Only the top-level properties of a message are visible.
- Permissions only allow. Exclusions belong to a policy, and a policy has
  no other way to refuse.
- A policy only merges and excludes. It has no hook for other kinds of
  rule. A richer test, such as a range, would be a change to patterns,
  which are patrun's, and not to policies. patrun's definition covers exact
  values and the star. A number is a value, and it is tested for equality
  like any other: no policy puts two numbers in order
  (`Policy.no_policy_orders_two_numbers`). The globs and intervals a patrun
  router can be given are outside the definition, and outside this spec.
- An exclusion tests only the facts it is given. If a caller can leave a
  property out of a message and have it do the same thing, an exclusion on
  that property can be escaped. Facts about an entity come from the store,
  so a caller cannot leave them out.
- Entity fields come from the store. A value the caller writes in a
  message is never taken as a fact about a stored entity.
- Permissions on individual fields are not covered. Nor is a key used by
  more than one of the context, the actor and the entity: `gather` takes
  the context's value first, then the actor's, then the entity's. Such a
  clash can stand in for a field a grant asks for, and can hide a field an
  exclusion tests.
- Which permissions an actor holds, from roles, groups or anything else, is
  worked out before the policy is asked, and is outside this spec.
- The yes or no answer is fixed by the policy alone: its sets of patterns,
  and where its exclusions sit. It does not depend on the order patterns
  were added in, on the order of a merge, or on which match is the most
  specific. An implementation conforms when its answers agree with
  `Policy.Allows` and `Policy.AllowsOperation`. One without exclusions has
  only to agree with them for a single grant, which is `Permission.Permits`.
- The rule gives every list of pairs a meaning. A pattern as a router
  holds it gives each key once, as an object's properties do, and has no
  empty key, which patrun refuses.
- The found value is the answer of one router. An implementation that uses
  the found value, or the star, needs patrun 8.0.0 or later: patrun 7.3.0
  finds another pattern for some queries, and reads `*` as an exact value.
  The releases are checked up to patrun 10.0.0, which changes how a router
  is called. See [docs/models.md](docs/models.md).
- A value keeps its type in patrun's definition, and on patrun's master
  branch at the commit this package pins, in the npm package and in the Go
  module. No release keeps it yet. patrun 7.3.0, 8.0.0, 8.1.0, 9.0.0 and
  10.0.0 read a number or a boolean as its text, `NaN` and the infinities
  among the numbers: on them the number `7` and the string `"7"` are one
  value. So an implementation on one of them answers as this specification
  says only where no key is given a number or a boolean in one place, a
  pattern or a query, and its text in another, and none is given `NaN` or
  an infinity. The Go module 0.5.0 takes strings alone, so the calling code
  writes each number or boolean as a string, and the same holds where it
  writes one as its text. See [docs/models.md](docs/models.md).
- In patrun a router has a key order: the keys it is told come first, and
  then every other key in the order of its text. Both of patrun's ports
  order text by code point, as its definition does. The key order matters
  only between two matching patterns with as many pairs. No yes or no
  answer depends on it.

## Coverage

[docs/coverage](docs/coverage/README.md) tries the rule on permission
models from outside. Each analysis puts a model as a numbered list of
rules, builds it with the rule as it stands, and says what share of the
rules a policy decides. The examples are proofs, under
`SenecaAccess/Coverage/`.

`SenecaAccess/Coverage/Basic.lean` has what the analyses share. A policy
that allows what two policies both allow can be built from the three
constructors there are (`Policy.both`, `Policy.allows_both_iff`). It also
states limits that the analyses meet:

| Limit | Where |
| ----- | ----- |
| An update allowed one way is allowed the other way | `Policy.allowsOperation_update_comm` |
| An update cannot relate what is stored to what is written | `Policy.AllowsOperation.update_mix` |
| A value is tested for equality, and for nothing else | `Policy.no_policy_tests_property` |
| No policy asks for the start of a string | `Policy.no_policy_tests_prefix` |
| No policy puts two numbers in order, as number values or written another way in which no two are alike | `Policy.no_policy_orders_two_numbers`, `Policy.no_policy_orders_two_keys` |
| No policy asks for the text `*` itself | `Policy.no_policy_asks_for_star` |

## Reading the Lean

- A `def` is a definition and a `theorem` is a proved fact about the
  definitions.
- A `Prop` is a statement that is either true or false. `Within`,
  `Matches`, `Permits` and `Allows` are statements of this kind.
- `policy.Allows query` is a function applied to two arguments. It is
  short for `Policy.Allows policy query`: Lean finds `Allows` in the
  namespace of the type of `policy`. It is not a field of the policy.
- An `inductive` type lists the ways a value can be built. A `Policy` is a
  `grant`, a `union` or an `excluding`, and a definition over policies has
  one line for each.
- `open Patrun` near the top of each file lets it use patrun's names
  without the prefix: there `Matches` is `Patrun.Matches`.
- A `Query` is a function. `query key` is the value the query gives the
  key: `some value`, or `none` when it gives it none.
- A pattern is written as its list of pairs, such as
  `[("cmd", "load"), ("name", "*")]`, and a permission as a list of
  patterns.
- A value is written as what it is. A string literal is a text, `true` and
  `false` are booleans, and a numeral is a number: patrun's definition says
  how Lean reads each of them as a value. Lean has to know that a value is
  meant, so where a list could be a list of something else the examples say
  what it is, as in `([("a", "2")] : Pattern)`.
- In the examples, `queryOf [...]` is patrun's way to write a finite query
  from its pairs. A key it does not list has no value, and a key listed
  twice takes its first value. The examples list each key once.
- An `instance : Decidable …` is the procedure that computes whether such a
  statement is true. It is what makes the rule executable.
- An `example` is a proved fact that is not given a name. Each one in
  `SenecaAccess/Examples.lean` and `SenecaAccess/EntityExamples.lean` is
  proved `by decide`, which runs the decision procedure and accepts the
  answer only if it is the one stated.

## Checking the spec

The Lean version is pinned in `lean-toolchain`, and patrun's definition is
checked with the same version. The build fetches patrun's definition from
GitHub, at the commit `lake-manifest.json` pins, so the first build needs
the network. With Lean installed:

```bash
cd spec
lake build --wfail
```

The build checks every proof, the worked examples included. `--wfail` turns
warnings into failures, so a proof left as `sorry` fails the build.

## Sessions

- [Policies: merging permissions and excluding from them](https://claude.ai/code/session_01U3n7wWmvBRC9G4e2w16UvW)
- [Patterns, queries and the found value taken from patrun's definition, and brought up to patrun 10.0.0. The coverage analyses. Escaping the star. Values that keep their type](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
