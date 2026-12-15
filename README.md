# SenecaAccess

Access control for [Seneca](https://senecajs.org): whether an actor may
send a message, and which entities it may load, list, save and remove. A
policy is built from sets of [patrun](https://github.com/rjrodger/patrun)
patterns: it grants, merges and excludes.

- [spec/](spec/README.md) is the specification, in Lean 4. It says what
  SenecaAccess answers, and it is the reference for every implementation.
- [sketch/](sketch/access-resolution/README.md) holds working papers.
  Nothing in them is adopted until the maintainer rules on it. The first
  plans how access is resolved quickly. Its index says which questions are
  ruled and which are open, and its
  [plan](sketch/access-resolution/plan.md#1-what-was-set-out) gives each
  ruling as a numbered statement.

The plugin is not written yet.

## The plain check comes first

The plain check tests each message and each entity against the policy, as
the specification defines. It is the reference and the fallback. It is too
slow for real use, so an implementation answers by faster methods, and
each one is stated and proved in the specification before it is
implemented.
[The plain check and faster methods](spec/README.md#the-plain-check-and-faster-methods)
gives the rules.
