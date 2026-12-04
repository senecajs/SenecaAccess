# SenecaAccess specification

A [Lean 4](https://lean-lang.org) specification of the core of the
SenecaAccess permission model: a set of key and value facts checked against
sets of patterns.

It covers whether an actor may call a message, how the permissions an actor
holds are merged and excluded from, and how the same check applies to
entities. For what this can and cannot express, and how it compares with
role-based, attribute-based and relationship-based systems, see
[docs/models.md](docs/models.md).

## The rule

An actor may call a Seneca message only with permission, and the answer is
always yes or no.

A permission is a set of patterns of the kind patrun uses. It permits a
message that matches at least one of its patterns. A permission only
grants.

A policy answers the call. It merges the permissions the actor holds, and
takes exclusions away. Which permissions an actor holds is worked out
before the policy is asked: a policy has no actor in it, and looks nothing
up.

| Concept    | Lean                 | Meaning                                                |
| ---------- | -------------------- | ------------------------------------------------------ |
| Message    | `Message`            | A map from string keys to values.                      |
| Pattern    | `Pattern`            | A partial message: the properties a message must have. |
| Within     | `Message.Within`     | Every property of one map is a property of the other.  |
| Match      | `Pattern.Matches`    | The pattern is within the message.                     |
| Permission | `Permission`         | A set of patterns. It only grants.                     |
| Permit     | `Permission.Permits` | At least one pattern in the set matches the message.   |
| Policy     | `Policy`             | Permissions merged, with exclusions taken away.        |
| The rule   | `Policy.Allows`      | The policy allows the message.                         |

With every definition unfolded, what a permission permits reads
(`Permission.permits_iff`):

```lean
permission.Permits message ↔
  ∃ pattern ∈ permission,
    ∀ (key : String) (value : Value),
      pattern[key]? = some value → message[key]? = some value
```

Messages and patterns are maps, as JavaScript objects are. A key is a
string and has at most one value. Values are a type parameter: all the rule
does with a value is compare it for equality.

## Policies

A policy is built in three ways, and `Policy.Allows` says what each allows.

| Policy       | Lean                      | Allows                                           |
| ------------ | ------------------------- | ------------------------------------------------ |
| A grant      | `Policy.grant permission` | What the permission permits.                     |
| A merge      | `first.union second`      | What either part allows.                         |
| An exclusion | `base.excluding excluded` | What `base` allows and `excluded` does not permit. |

```lean
def Allows : Policy Value → Message Value → Prop
  | .grant permission, message => permission.Permits message
  | .union first second, message => first.Allows message ∨ second.Allows message
  | .excluding base excluded, message => base.Allows message ∧ ¬ excluded.Permits message
```

- **A single grant is the permission.** A policy with no exclusions is one
  permission, the union of its grants (`Policy.allows_iff_permits_grants`).
- **A merge allows what any part allows**, in any order and grouping
  (`Policy.allows_merge`). This is how permissions from several sources
  become what one actor may do.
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
the loaded entity, gathered into one set and put to the policy.

| Concept          | Lean                       | Meaning                                              |
| ---------------- | -------------------------- | ---------------------------------------------------- |
| Entity           | `Entity`                   | A record: a map from field names to values.          |
| Facts            | `Facts`, `Facts.collect`   | What is known for one decision, from three sources.  |
| Entity check     | `Policy.AllowsEntity`      | The policy allows the gathered facts.                |
| Operation        | `EntityOperation`          | `load`, `remove`, `create` or `update`.              |
| Operation check  | `Policy.AllowsOperation`   | What each operation must have allowed.               |
| List             | `Policy.visible`           | The entities of a result that the actor may read.    |

What each operation checks:

| Operation | Checked                                              |
| --------- | ---------------------------------------------------- |
| load      | the stored entity                                    |
| remove    | the stored entity                                    |
| create    | the entity to be written                             |
| update    | the stored entity and the entity to be written, both |
| list      | the read check on each entity returned               |

## The found value

A pattern can carry data, as it does in patrun. An `Allowance` is a pattern
with data, and `Allowances.find?` gives the one found for a set of facts.
The pattern with the most keys wins, and alphabetical order of the keys
only breaks ties. Which one is found never changes the yes or no answer.

## What is proved

| Property                                      | Where                                                  |
| --------------------------------------------- | ------------------------------------------------------ |
| Keys are unique                               | by construction: messages and patterns are maps        |
| Binary: the answer can be computed            | the `Decidable` instances for `Permission.Permits` and `Policy.Allows` |
| Default deny                                  | `Permission.not_permits_nil`, `Policy.not_allows_of_grants_eq_nil` |
| Grants only add, none takes away              | `Permission.Permits.mono`, `Policy.Allows.grant_mono`, `Policy.Allows.union_left` |
| A permission is a set                         | `Permission.permits_congr`, `Permission.permits_append` |
| Specificity does not matter to the answer     | `Permission.permits_cons_of_within`                    |
| Asking for less matches more                  | `Pattern.Matches.weaken`                               |
| A permission ignores extra message properties | `Pattern.Matches.extend`, `Pattern.matches_congr`, `Permission.Permits.extend` |
| The empty pattern matches everything          | `Pattern.matches_empty`, `Permission.permits_of_empty_mem` |
| A message is nothing more than its properties | `Message.Within.antisymm`                              |
| A single grant is the permission              | `Policy.allows_grant`                                  |
| A merge allows what any part allows           | `Policy.allows_merge`, `Policy.allows_grant_append`    |
| The order of a merge does not matter          | `Policy.allows_union_comm`, `Policy.allows_union_assoc` |
| A policy without exclusions is one permission | `Policy.allows_iff_permits_grants`                     |
| A policy allows nothing its grants do not     | `Policy.Allows.permits_grants`                         |
| An exclusion only takes away, and it wins     | `Policy.Allows.of_excluding`, `Policy.not_allows_excluding_of_permits` |
| An exclusion around a merge reaches every part | `Policy.allows_excluding_union`, `Policy.Allows.excluding_one` |
| Every policy is a flat list of clauses        | `Policy.allows_iff_clauses`                            |
| Only an exclusion can turn a yes into a no    | `Policy.Allows.extend_of_not_excluded`, `Policy.Allows.extend` |
| A missing fact can escape an exclusion        | `Policy.exception_exists`                              |
| A policy sees a message only through its patterns | `Policy.allows_congr`                              |
| A list shows exactly the readable entities    | `Policy.mem_visible_iff`                               |
| An update needs the stored entity allowed     | `Policy.allowsEntity_stored_of_update`                 |
| An update needs the written entity allowed    | `Policy.allowsEntity_updated_of_update`                |
| An exclusion holds on both sides of an update | `Policy.not_allowsOperation_update_of_excluded`        |
| An excluded entity is never listed            | `Policy.not_mem_visible_of_excluded`                   |
| Allowing more messages allows more operations | `Policy.AllowsOperation.mono`, `Policy.mem_visible_mono` |
| The found value never changes the answer      | `Allowances.find?_isSome_iff`                          |
| The longest pattern is the one found          | `Allowances.size_le_of_find?`                          |
| Alphabetical order only breaks ties           | `Allowances.not_keys_lt_of_find?`                      |
| The order of adding does not matter           | `Allowances.find?_pattern_eq`                          |
| Roles are a special case                      | `Policy.ofRoles_allows_iff`, `Permission.permits_flatMap` |
| Access lists are a special case               | `Permission.permits_ofValues_iff`                      |
| Exceptions are a special case of a policy     | `Policy.allows_excluding_ofValues_iff`                 |
| First-match rule lists are a special case     | `Policy.ofRules_allows_iff`                            |
| A permission cannot express an exception      | `Permission.no_exception`                              |
| Absence cannot be required                    | `Permission.no_permission_requires_absence`, `Policy.no_policy_requires_absence` |
| Two facts cannot be related                   | `Policy.no_policy_relates_two_keys`                    |

Every theorem is proved in full. There is no `sorry`. The worked examples
are proofs as well.

The map type comes from Lean's standard library, and with it come Lean's
three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. No
theorem here depends on anything beyond those.

## Scope

- Pattern values are literal, and are compared for exact equality.
- Only the top-level properties of a message are visible.
- Permissions only allow. Exclusions belong to a policy, and a policy has
  no other way to refuse.
- A policy only merges and excludes. It has no hook for other kinds of
  rule. A richer test, such as a range, would be a change to patterns and
  not to policies.
- An exclusion tests only the facts it is given. If a caller can leave a
  property out of a message and have it do the same thing, an exclusion on
  that property can be escaped. Facts about an entity come from the store,
  so a caller cannot leave them out.
- Entity fields come from the store. A value the caller writes in a
  message is never taken as a fact about a stored entity.
- Permissions on individual fields are not covered. Nor is a key used by
  more than one of the context, the actor and the entity: `Facts.collect`
  takes the context's value first, then the actor's. Such a clash can stand
  in for a field a grant asks for, and can hide a field an exclusion tests.
- Which permissions an actor holds, from roles, groups or anything else, is
  worked out before the policy is asked, and is outside this spec.
- The yes or no answer is fixed by the policy alone: its sets of patterns,
  and where its exclusions sit. It does not depend on the order patterns
  were added in, on the order of a merge, or on which match is the most
  specific. An implementation conforms when its answers agree with
  `Policy.Allows` and `Policy.AllowsOperation`. One without exclusions has
  only to agree with them for a single grant, which is `Permission.Permits`.
- The found value belongs to one set of patterns, as in one patrun. It
  follows patrun's intended rule, and patrun 7.3.0 does not always return
  it. See [docs/models.md](docs/models.md).
- patrun always checks keys in alphabetical order. The maps here keep
  their keys in that order too, and matching visits them in it. No yes or
  no answer depends on the order. (Lean orders strings by code point and
  JavaScript by UTF-16 code unit. The two agree except on some characters
  outside Unicode's Basic Multilingual Plane.)

## Reading the Lean

- A `def` is a definition and a `theorem` is a proved fact about the
  definitions.
- A `Prop` is a statement that is either true or false. `Within`,
  `Matches`, `Permits` and `Allows` are statements of this kind.
- `policy.Allows message` is a function applied to two arguments. It is
  short for `Policy.Allows policy message`: Lean finds `Allows` in the
  namespace of the type of `policy`. It is not a field of the policy.
- An `inductive` type lists the ways a value can be built. A `Policy` is a
  `grant`, a `union` or an `excluding`, and a definition over policies has
  one line for each.
- `m[k]?` looks the key `k` up in the map `m`. The answer is `some value`,
  or `none` when the map has no such key.
- An `instance : Decidable …` is the procedure that computes whether such a
  statement is true. It is what makes the rule executable.
- An `example` is a proved fact that is not given a name. Each one in
  `SenecaAccess/Examples.lean` and `SenecaAccess/EntityExamples.lean` is
  proved `by decide`, which runs the decision procedure and accepts the
  answer only if it is the one stated.

## Checking the spec

The Lean version is pinned in `lean-toolchain`. With Lean installed:

```bash
cd spec
lake build --wfail
```

The build checks every proof, the worked examples included. `--wfail` turns
warnings into failures, so a proof left as `sorry` fails the build.

## Sessions

- [Policies: merging permissions and excluding from them](https://claude.ai/code/session_01U3n7wWmvBRC9G4e2w16UvW)
