# Resolving access quickly, and keeping to the specification

Working papers. Nothing here is adopted. The specification under
[spec/](../../spec/README.md) is unchanged by them, except for the principle
that they serve: [The plain check and faster
methods](../../spec/README.md#the-plain-check-and-faster-methods).

The maintainer's request of 2026-12-10 set out how access is to be resolved:
a message is seen by the core's own mechanisms, its identification finds the
policies of its actors, an operation context says which actors are current,
and ownership fields say who owns an entity without granting anything. It
asked for a plan, in words, for extending the Lean specification to cover
this, and for faster methods that keep to it.

| Page | What it holds |
|---|---|
| [plan.md](plan.md) | The plan: the model to add, the plain check as a procedure, each faster method with what it must prove, the store's contract, the Lean in nine steps, and how parity is kept |
| [queries.md](queries.md) | A worked example: eleven requests on issues and projects, each taken through the plan |
| [prior-art.md](prior-art.md) | How other systems list what a subject may see, and what to take from them |
| [seneca-today.md](seneca-today.md) | What Seneca's core and its plugins do today, with citations |

No Lean is written before the maintainer has ruled on the plan.

## The plan in short

- **The model.** An actor is a kind and an id, and owns a policy. The policy
  that applies to a request is the merge of the policies of the acting user
  and of every actor the user reaches by membership. The operation context
  names one current actor of a kind at most, and is valid when the user
  reaches each actor it names. An entity is within the context when its
  ownership fields hold the context's ids. A request on an entity is allowed
  when the entity is within the context and the policy allows it. So
  ownership can refuse and can never grant.
- **The plain check** is the reference: find the policy, gather the facts,
  ask. For a list it checks every entity the query matches.
- **Faster methods**, each with a theorem that it changes no answer: a
  prepared policy for each actor; kept policies, memberships, entities and
  answers; an answer before an entity is read; reading only the fields a
  policy names; and, for a list, a condition sent to the store.
- **The condition for a list** has two parts. The context's part is the
  ownership fields set to the context's ids. The policy's part is what is
  left of each granted pattern once the message, the system values and the
  actor's record are known: an "or" of "and"s of tests on the entity's own
  fields. It is sound, so the final check on each entity read is still made
  and changes nothing but time. Where it is also exact, the store applies
  the order, the limit and the count.
- **Parity.** A method is stated and proved before it is implemented. The
  specification's cases are written out as rows that the plugin runs on both
  paths. Each method has a switch.

## Questions for the maintainer

Each has what the plan proposes. The first seven, with 10, 20 and 26, shape
the first Lean steps. The rest can wait for the step they belong to.

1. **Which policies apply in an operation context?** Proposed, as the
   request reads: all of them, from every actor the user reaches, whichever
   context is current. Each policy then says where it holds, by testing an
   ownership field (`@org_id: 'o1'`) or the context itself. Otherwise: only
   the policies of actors that belong to the current context apply, which
   needs a rule for which actors those are.
2. **May a pattern test the operation context?** Proposed: yes, as system
   values named for each kind, such as `$org`. Without that, a permission on
   a message that names no entity holds in every organisation the user works
   in.
3. **Is being within the context a rule of its own?** Proposed: yes. An
   entity outside the current context is refused, whatever the policy says.
   Otherwise the context is a hint, and narrowing by it is sound only for
   policies that pin every pattern.
4. **When is an entity within the context?** Proposed: for each kind the
   context names, and the kind of entity is configured to carry, the field
   equals the context's id. A missing value is not a match. A kind the
   context does not name puts no condition.
5. **Is the acting user part of the operation context?** Proposed: no. The
   user is identified apart, and a context names `user` only where the work
   is on the user's own entities.
6. **How is a guest, or an administrator, of one organisation modelled?**
   Proposed: as a member of an actor that stands for that role in that
   organisation, and that owns the role's policy. That actor is a member of
   the organisation, so what the organisation itself owns is held by
   everyone who reaches it. Membership is followed through any number of
   steps. There is no flag that passes every check: an administrator is an
   actor with a wide policy.
7. **What becomes of a message with no identification?** Proposed: one that
   began in this process is the system's own, and is checked against a
   policy the configuration gives the system. One that arrived from outside
   is refused. Otherwise: refuse all of them, or pass all of them as the
   plugins do now.
8. **May the core change?** Its inward tasks cannot wait, so a check that
   loads a policy or an entity cannot run there. Proposed: the core gains an
   inward step that may wait, and a way to place a task before the
   subscribers.
9. **Where is the identification kept, and is it trusted from a transport?**
   Proposed: ids only, kept by the core where an action cannot replace them.
   A receiving service trusts a transport as it does now, and that is stated
   as an assumption.
10. **Who sets the operation context, and is it checked?** Proposed: the
    gateway sets it, for each request, from what the client names. It is
    refused unless each actor it names is the acting user or one the user
    reaches by membership. The application's records then say how a user
    reaches each actor it may work in, a project included. Otherwise: no
    check, or a check for some kinds only, and every policy has to say where
    it holds.
11. **May a kept policy or membership be out of date?** Proposed: not by
    default. Each policy, and each actor's set of memberships, carries a
    version, and a kept copy is used only while its version is current. A
    bounded delay is a separate, weaker method.
12. **What does a limit mean?** Proposed: the first entities, in the order
    asked for, that the actor may load. A count counts only those, and is
    taken from the store only where the condition is exact. A page continues
    from the last entity returned. A load by a query, and a remove of one
    match, take the first entity the actor may load or remove.
13. **Ownership fields on create and update.** Proposed: a create fills an
    empty ownership field from the context, and refuses a value that differs
    from it. An update cannot change a field of a kind that the context
    names.
14. **The store's own driver and language.** Proposed: refused, unless a
    permission grants that message by name.
15. **A refused load by id.** Proposed: it answers as if nothing was found,
    so that a refusal does not tell that the entity exists.
16. **What may the plugin ask of a store?** Proposed: each store declares
    whether it can test "one of", "or" and "not". The condition is made
    weaker for a store that cannot.
17. **May the plugin write helper fields on entities?** Proposed: yes, where
    the configuration asks for it for a kind of entity, under names the
    plugin reserves.
18. **May the application declare a condition for a derived value?**
    Proposed: yes. The theorem takes it as a hypothesis, and the
    application's tests carry it.
19. **Does SenecaAccess replace seneca-owner and seneca-perm?** Proposed:
    yes. In seneca-owner without its role system, a matching ownership field
    is the whole permission, which the request forbids. seneca-perm keeps
    its permissions on the user's record, and has a flag that passes every
    check.
20. **May a pattern give one key twice?** Proposed: no, and a policy with
    such a pattern is refused when it is defined. A router keeps one value
    for a key, and the specification reads such a pattern as one that
    matches nothing, so the two would differ.
21. **May nothing be denied for everyone?** An exclusion takes away only
    from the policy it is written in, so the merge cannot say that an
    organisation is suspended. Proposed: accept that for now, as the request
    reads. A denial that binds every actor would be a new rule.
22. **What does a remove of every match do where some are refused?**
    Proposed: it removes those that pass and leaves the rest. Otherwise: it
    refuses the whole remove.
23. **What becomes of a broken name in an entity that is never read?** The
    plain check gives an error for it, and a faster method that does not
    read the entity cannot. Proposed: parity is stated for a store in which
    every entity is well named, and the plugin checks the names on every
    save.
24. **May the application pass a record once for a whole list?** Proposed:
    yes, where it would pass that same record with every entity. A pair on
    it is then settled before the store is read.
25. **Are nine Lean steps, each its own pull request, the right size and
    order?** See [plan.md](plan.md#8-the-lean-in-order).
26. **How is a message that names no entity checked?** Proposed: as an
    entity is, with no entity. A pair of an exclusion whose fact was left
    out then counts as met there too.

## Sessions

- [The principle, the plan and the
  readings](https://claude.ai/code/session_01U3n7wVLqJHc2m1dh3Fqswp)
