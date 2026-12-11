# Holding a message while a policy loads

This is a working paper. Nothing in it is adopted until the maintainer rules
on it. It adds detail to [plan.md](plan.md) section 5, on a question the
maintainer asked: a policy has to be loaded, loading takes time, so the
check has to be able to wait. Is there any way in Seneca to hold a message
while it waits, other than a prior? It writes no Lean.

It follows [seneca-today.md](seneca-today.md), which is the first reading of
the core. This is the second.

**Ruling of 2026-12-11.** The maintainer ruled that Seneca's core does not
take the change of section 5. The plugin works alone: it checks from memory
in an inward task, loads policies at the gateway, and diverts a message
where the memory is cold, as section 4 describes. A `direct$` message is
refused when its policy is not in memory. That rules questions 1, 2 and 4 of
[section 9](#9-questions-this-raises), and it went against what this page
proposed. Sections 1, 5 and 7 say where the ruling changes them, and section
5 is kept as the record of what was tried. Questions 3, 5, 6 and 7 each
propose a further change to the core. They are open, and are to be put again
for a plugin that works alone.

## 1. The answer

- **Today nothing in the core can hold a message for every sender without
  wrapping something.** The inward list is the one place where a plugin may
  add a step that every message passes before its action, and that can
  refuse it. The core runs that list without waiting, and a message whose
  task returns a promise fails. The other points that a message passes
  before its action are functions of the core, and a plugin reaches them
  only by replacing one.
- **Six ways wait today.** Four wrap the action, or the API, under another
  name. One replaces a function inside the core's module. Each of those five
  was run. The sixth loads the policy at the gateway and wraps nothing. It
  was read and not run, and it covers only the requests that come through
  that gateway. A transport's listener and a replaced entity class can wait
  as well, each for its own messages alone. Section 4 says what each costs.
- **A small change to the core would give a proper way.** It is not taken,
  by the ruling of 2026-12-11. An inward task would be able to return a
  promise, and the action would run when it settles. A message whose check
  does not wait runs as it does now, in the same tick and with no promise
  made. The change was made on a copy of the core. The core's own 504 tests
  still pass, and 11 new tests pass. Section 5 says what the change leaves
  open.
- **The wait is rare.** With policies kept in memory, as
  [loading.md](loading.md) sets out, a check waits only for the first
  message of a user in a process, or the first after a change. Every other
  check runs from memory.
- **The check must fail closed, and today it can fail open.** A task that
  throws a value that is not an `Error` lets the message through today. With
  the change, a task whose promise is rejected with such a value lets it
  through as well. Section 6 has this and the other points that a task has
  to guard against.

This page proposed that the core take the change, and that the plugin add
one inward task, placed after the meta data is settled and before the
subscribers. Ruled on 2026-12-11: the core does not take it. The plugin uses
the divert of section 4, with the policy loaded at the gateway.

## 2. What was read and run

- The core at commit `c877881` (version 4.0.0), with `ordu` 2.2.0 and
  `gate-executor` 3.3.1 as installed.
- `seneca-entity`, `seneca-gateway`, `seneca-gateway-auth`, `seneca-owner`,
  `seneca-perm` and `seneca-allow`, at the commits that seneca-today.md
  lists.
- Small scripts were run against a build of that commit of the core. They
  ran on Node 22, and the package asks for Node 24. Below, "ran" marks a
  claim that a script confirmed, and "read" one that rests on the source
  alone.
- The gateway and the three access plugins were read and not run.
- Two independent reviewers read this page against the core, one after the
  other, and ran scripts of their own. The first ran the changed copy's
  tests again. What they found is in the page.

## 3. Every way to see a message before its action

"Can it wait" asks whether the message can be held there until a promise
settles.

| Way | Can it wait | Can it refuse | What it misses | A wrapping | Works today |
|---|---|---|---|---|---|
| An inward task | no | yes | a replay answered from history; an action's function called by hand | no | yes, without waiting (ran) |
| A divert from an inward task | yes | yes | a `direct$` message, which cannot wait | yes, for each message | yes, on internals (ran) |
| An inward task that swaps the function on the action's definition | yes | yes | a `direct$` message, which cannot wait | yes, of the shared definition, for good | yes, on internals (ran) |
| A task in the `add` list that replaces the action's function | yes | yes | actions added before it, unless they are walked | yes | yes (ran) |
| An action modifier | yes | yes | actions added before the plugin has loaded | yes | yes (ran) |
| `act` replaced on the root instance | yes | yes | `post`, `direct`, a prior step sent without a callback, a function called by hand | yes, of the API | yes (ran, but for the prior step, which was read) |
| `find` replaced on the root instance | only by returning a definition whose function waits | yes | the steps of a prior chain; `direct` returns nothing | yes | yes (ran) |
| The action router | as `find` | yes | as `find` | yes | it is set only at construction, and a plugin can replace its `find`, as in the row above (read) |
| `execute_action` replaced in the core's module | yes | yes | a `direct` call, which returns nothing while it waits | no action is wrapped; a function inside the core is replaced | yes, on internals (ran) |
| The gate executor | only by holding every message | no | its work item holds no message | no | no (ran) |
| A subscription, the `act-in` event, or `on_act_in` on an instance | no | yes, by throwing | as the inward task; a subscription also misses the later steps of a prior chain | no | without waiting (ran, but for `on_act_in`, which was read) |
| The validation function of an action | no: the core reads its answer at once | yes | actions with none | yes, for each action | read only |
| The outward list | no | yes, for the reply | it runs after the action | no | without waiting (ran) |
| A transport's listener | yes, in its own code | yes | everything not arriving by that transport | a prior, if done by override | read only |
| The gateway's hooks | yes | yes | everything not sent through that gateway | no | read only |
| The entity class or the store's set-up, replaced | yes | yes | an entity message sent by hand | yes | read only |
| An inward task that returns a promise, with the change of section 5 | yes | yes | as the inward task | no | no: it needs the change (ran) |

The inward list is run by `execute_action` (`seneca/lib/act.ts:362`). The
action's definition is found before the list runs (`:350-352`), and its
function is read from the definition when the action is called (`:404`). A
task is handed that same definition. So a task can change the message, the
meta data and the reply, can stop the message with an error or a result, and
can also replace the function on the definition.

## 4. The six ways that wait today

### A divert

A task placed last in the inward list checks from memory where it can. Where
it has to wait, it keeps the reply, puts its own function in the reply's
place, and stops the message with a result. The core then calls that
function. It loads the policy, and either replies with an error or does by
hand what the core would have done: it records the message in the history
and calls the action's function on the action's own instance.

A run showed a waiting check allow and refuse, a failed load refuse, a chain
of priors give the right result, and gated messages keep their order.

- It runs the action itself. That is a wrapping for each message, on
  behaviour that the core does not promise to keep.
- A `direct$` message has to answer before `act` returns, so it cannot wait.
  It is refused when the policy is not in memory.
- When the message times out while it waits, the caller is told so, and the
  action still runs later unless the task guards against it.
- Placed last, it runs after the subscribers have seen the message. Placed
  earlier, a diverted message never reaches them.

### The function swapped on the definition

An inward task can replace the function on the definition it is handed, the
first time it meets each action, with one that checks, waits where it must,
and then calls the original. A run showed it refuse and allow on an action
that was added before the task existed.

- It covers every action, whenever it was added, which the next way does
  not.
- The definition is shared, so the swap is for good and for every caller. It
  is the wrapping that the maintainer ruled out, done on first use.
- Each step of a chain of priors has its own definition, and is checked
  again.
- A `direct$` call returns nothing while the replacement waits (read).

### The action's function replaced as it is added

The root has a list of tasks that run for each `add`, and a plugin can also
supply an action modifier. Either can replace the function of each action
with one that checks, waits where it must, and then calls the original.

- It is the wrapping that the maintainer ruled out, done once for each
  action.
- An action added before the task is in place is not covered unless the
  existing actions are walked. With an action modifier nothing is covered
  until the plugin has finished loading.
- Each step of a chain of priors is checked again.
- A `direct$` call returns nothing, because the replacement cannot return
  the action's result.

### `act` or `find` replaced on the root

Every instance inherits from the root, so a function assigned to the root's
`act` sees the calls of every instance, the calls an action makes, and
entity operations.

- It does not see `post` or `direct`, which are bound to the original
  function.
- It sees a step of a prior chain only where the step is sent with a
  callback. `this.prior(msg)` with no callback goes through `post`
  (`lib/prior.ts:64-65`), and so does not pass it.
- A check that waits for different times changes the order in which messages
  enter the queue.

The core also calls `find` on the instance for each message, to get the
definition of its action. A `find` assigned to the root can return a copy of
the definition whose function checks, waits where it must, and then calls
the original. A run showed it refuse and allow.

- It sees a message however it was sent, `post` and `direct` included.
- It makes a wrapped copy for each message.
- It does not see a step of a prior chain, which the core finds by another
  path (`lib/act.ts:350-352`).
- A `direct` call returns nothing where the copy waits.
- An `add` made later finds the action it overrides through the same `find`
  (`lib/add.ts:314`), and so can take a copy as its prior (read).

### A function inside the core replaced

The core's module `lib/act` exports the object that holds `execute_action`,
and the core calls that function through the object each time
(`lib/act.ts:129`). The package does not limit which of its files a plugin
may require. So a plugin can put its own function in that place: one that
checks, waits where it must, and then calls the original or replies with an
error. A run on the unchanged core showed it allow and refuse `act`, refuse
`post`, and see a prior step that was sent with no callback.

- It wraps no action. It sees every message that reaches an action, `post`
  and each step of a chain of priors included.
- A `direct` call returns nothing while it waits (ran).
- It is called before the inward list runs. The identification is settled by
  the ninth task of that list, so the replacement has to work it out for
  itself (read).
- It replaces a function that is no part of the core's API. Its arguments
  can change in any release, and a second copy of the core in the same
  process is not covered.
- What a timeout, a gated message and the history do around it was not
  examined.

It is the nearest thing found to a way that needs no change to the core and
wraps no action. It is not proposed. It rests on an internal that the core
does not promise to keep, where the change of section 5 rests on a method
that the core documents.

### The policy loaded at the gateway

The gateway's hooks do wait (`seneca-gateway/src/gateway.ts:358-392`).
`seneca-gateway-auth` already uses them to find the user. A hook can load
the user's policy into the memory of the process, and the inward task then
never waits.

- It wraps nothing.
- It covers only requests that come through that gateway. A message from a
  timer, a scheduled job or the set-up of a plugin has no gateway.
- A service that a message reaches over a transport has its own memory, and
  nothing has loaded the policy there.
- It does not load an entity that a remove or an update has to check.

So it is half of an answer. It makes the wait rare in the process that
receives requests. It does not remove the need to wait elsewhere.

## 5. The change to the core

Not taken. The maintainer ruled on 2026-12-11 that the core does not take
this change, and it is not put to Seneca. The section is kept as the record
of what was tried, and of what the change left open.

`ordu` already does most of the work. When a task returns a promise, `ordu`
carries on with the list once the promise settles, and at the end of the
list it calls a function it was given for that purpose
(`ordu/dist/ordu.js:187`, `:279-281`). The core does not give it one, and
reads the result at once. That is why a message whose task returns a promise
fails today. The rest of the list still runs later for that message, so a
subscriber is shown a message that has already failed.

The change:

- `execute_action` gives `ordu` that function. Where the list ran to its end
  without a promise, nothing else changes: the action runs in the same tick,
  as now.
- Where a task returned a promise, `execute_action` returns, and the action
  runs from the function when the list ends. A task that rejects with an
  `Error` refuses the message, and the caller gets that error.
- A message that has already been answered, because it timed out while
  waiting, is not run. The core marks a message as ended when it replies,
  and the change reads that mark.
- A `direct$` message whose check would wait is refused with a new error. It
  cannot wait, by its nature.
- `seneca.inward` takes a second argument that places the task before or
  after a named task. The list can already be reached and a task placed by
  name (seneca-today.md says where), so this only makes it part of the
  documented method.

Two other forms were weighed. A separate hook before the list would run
before the meta data is settled, and would repeat the machinery that orders
tasks. Running the whole list with `ordu`'s waiting form costs a promise and
a tick for every message, and breaks `direct$`.

What was run:

- The unchanged core passed 504 of 504 of its tests. That run was made in
  the copy, before the change was applied to it.
- The changed copy passed 515 of 515: the same 504, and 11 new ones. They
  cover a check that waits and allows, one that refuses, one whose load
  fails with an `Error`, a message with no wait in the same tick, `direct$`
  with the policy in memory and without, a chain of priors, a timeout while
  waiting, gated order, a message arriving by a transport, and the placing
  of a task. The reviewer ran the changed copy again, with the same result.
- A rough timing showed no difference beyond noise. It was not a careful
  measurement.

The change is about 60 lines of source. The whole of it, with its tests, is
in [inward-wait.diff](inward-wait.diff), as a patch against that commit of
the core.

What it leaves as it is, each point run on the changed copy unless marked:

- **The outward list still cannot wait.** Section 7 says what that means for
  the reply of a load.
- **A task whose promise is rejected with something other than an `Error`
  lets the message through.** A task that throws such a value does so today,
  by `ordu`'s rule. The change brings that rule to a promise, where today
  any task that returns a promise fails its message. So the change is safe
  for a check only where question 7 is settled, or where the task catches
  everything itself, as section 6 proposes.
- **A refused `direct$` message is still shown to subscribers** when the
  promise settles. With no callback the caller is told nothing, as for any
  error of a `direct` call today.
- **A message that waits can run after a later one that does not.** Gated
  messages keep their order.
- **An error thrown by an outward task after a wait** leaves the caller with
  no reply and the process with an unhandled rejection. Without a wait the
  same error is an uncaught exception, as it is in the unchanged core.
  Either ends the process by default.
- **A message that repeats the id of one still waiting** is not answered
  from the history, and would run a second time (read).
- **The placing is plain.** A task takes its name from its function where
  the function has one, so a name given beside it is then ignored. A place
  that names no task in the list puts the task last and reports nothing.
  Both are `ordu`'s rules, and were read. `seneca.outward` gains no such
  argument.

The 11 new tests leave these cases out:

- a failure with a value that is not an `Error`;
- a `direct$` call with no callback, and the subscribers of a refused one;
- several tasks that wait in one list, and a task that replies and also
  waits;
- a prior step that itself waits, since in the test the second step finds
  the policy in memory;
- an error from the action, or from an outward task, after a wait;
- the order of messages that are not gated;
- a repeated id, a close, and a refused `fatal$` message, each during or
  after a wait;
- a message with `default$`;
- a waiting task that sends a message of its own;
- an `add` that overrides the action while a message waits: the message that
  waits then runs the definition found before the wait (read);
- a check on the sending side of a transport.

## 6. What the reading found besides

These hold whichever way the check is made. Each is a point for the core, or
for how the task is written.

- **A check that fails must refuse, and it can allow.** `ordu` treats a
  thrown or rejected value as an error only where it is an `Error`, or an
  object with a field `err`. On the unchanged core, a run showed a task
  throw the string `'denied'`, and the action ran. On the changed copy, a
  run showed a task reject with a string, an object or nothing, and the
  action ran each time. On the unchanged core those rejections fail the
  message, as any promise does there. Proposed: the plugin's task catches
  everything, and always ends in a stop with an `Error`. The core or `ordu`
  could close this for every task.
- **A replay is answered without a check.** The core keeps the result of
  each message for a time, and answers a message that repeats an earlier
  message's id from that store. That task runs third in the inward list,
  before the meta data is settled. A run sent, as a refused user, the id of
  an allowed user's message, and got the allowed result. A client outside
  cannot set the id, because the gateway removes it. Code in the process
  can, and a transport copies the sender's id. A task can be placed before
  that one, but the identification is settled only by the ninth task (read).
  So a check placed where this page proposes runs after the replay, and the
  core has to change here too: the replay task moves after the check, or it
  gives a kept result only to the same identification. Neither is in the
  patch. Until then the option `history.active` turns the kept results off
  (read).
- **A message can claim to be a step of a prior chain.** A sender can set
  `prior$`, and the core then goes straight to the inner action. A run
  showed this pass a `wrap` that refuses, so the plugins that check by
  wrapping have this hole today. An inward task is not passed by, since each
  step runs the list. A task that skips prior steps to save time would be.
  So a prior step is checked like any message, unless the task can tell a
  real step from a claimed one.
- **A refused message that carries `fatal$` ends the process.** A run showed
  the process exit. Every plugin's own instance sets `fatal$` on the
  messages it sends (`lib/plugin.ts:398-409`). So a message that a plugin
  sends from a timer or a job, through the instance it was given at set-up,
  ends the process when the check refuses it. Those are the messages that
  plan.md section 5 calls the system's own.
- **A check that loads through the root instance can hang.** A gated message
  holds the root's queue until it completes. A run showed a waiting check
  that sent its own message through the root time out on a gated message,
  and succeed through the message's own instance. Plugin set-up, `listen`
  and `client` send gated messages. Proposed: the check loads through the
  instance of the message it is checking, or with no Seneca message at all.
- **A refusal on the way out still carries the result.** When an outward
  task refuses, the core passes on what the action answered beside the error
  (`lib/act.ts:275`). A run showed the caller get both. Proposed: an outward
  task that refuses also clears the result.
- **An outward task that returns a promise ends the process.** A run
  confirmed it for `act`.
- **A refusal that is merged, and not stopped,** lets the later tasks run
  first. A subscriber then sees a message that is refused a moment later.
  Proposed: the task stops, and never merges a refusal.
- **An action's function called by hand** passes no list. Nothing can check
  it.

## 7. What this does to the plan

- plan.md section 5 proposed that the core gain an inward step that may
  wait. Ruled on 2026-12-11: it does not.
- Ruled: the plugin runs without waiting in the inward task, with the policy
  loaded at the gateway, and with a divert where the memory is cold. That
  works today and rests on internals. The divert wraps each message that it
  diverts, as section 4 says. This page proposed it as a stopgap until the
  core changed, and the ruling makes it the design.
- Proposed: the reply of a load or a list is checked in the outward list.
  That list cannot wait, with or without the change. So the check there has
  only what is in memory: the policies that the inward task loaded, the
  entities in the reply, and any record that the inward task read for the
  whole request. A record that hangs off each entity of a list, or a derived
  value that needs a read, cannot be fetched there. `ordu` would let the
  outward list wait in the same way. That change was not made or tried.
- Proposed: a load whose check needs such a read is read by its id while
  its message is diverted, since the inward task cannot wait. That is a
  second read of the entity. A list whose check needs a read for each entity
  is refused, until the outward list can wait (question 6), or until the
  store makes the final check inside its own action, through the interface
  that [dynamodb.md](dynamodb.md) section 10 asks for.
- Proposed: an entity that a remove or an update has to check is read while
  its message is diverted, or the write carries the condition itself, as
  dynamodb.md section 8 sets out.

## 8. Not verified

- The gateway and the three access plugins were read and not run.
- Overriding a transport's listener, replacing the entity class, and an
  action's validation function were read and not tried.
- The transport test used the core's own test stand-in, and not a transport
  plugin.
- Everything ran on Node 22.
- The change was not timed with care.
- The replaced `execute_action` was run in one script. Timeouts, gated
  messages and the history around it were not examined.
- A close during a wait, and a repeated id during a wait, were not made to
  happen.

## 9. Questions this raises

These add to the questions of [README.md](README.md). Three are ruled, on
2026-12-11: 1, 2 and 4. The other four are open. Each of those four proposes
a change to the core, and is to be put again for a plugin that works alone.

1. **Does the core take the change?** Ruled: no. The plugin works alone.
   This page had proposed yes: the change is small, it costs nothing for a
   message that does not wait, and it is the only way found that covers
   every message, wraps nothing and replaces nothing of the core.
2. **What does the plugin do before the core has it?** Ruled, as what the
   plugin does for good: it checks from memory, loads at the gateway, and
   diverts where the memory is cold.
3. **Is a replayed message checked?** Open. Proposed: yes. The core's replay
   task moves after the check, or gives a kept result only to the same
   identification. Without a change to the core, the option `history.active`
   turns the kept results off.
4. **Is a `direct$` message refused when its policy is not in memory?**
   Ruled, with question 1: yes. A `direct$` message cannot wait, so the
   divert cannot hold it. Proposed: the error says so.
5. **Does a refusal end the process where the message carries `fatal$`?**
   Open. Proposed: no. A refusal by the plugin is an answer and not a
   failure of the system, so the core does not treat it as fatal. In the
   core as it is, the process ends. What a plugin that works alone can do
   about it has not been examined.
6. **May the outward list wait as well?** Open. Proposed: yes, by the change
   of section 5, so that the reply of a list can be checked against records
   that have to be read. Without it, the check of a reply has only what is
   in memory.
7. **Does a task that fails with any value refuse the message?** Open.
   Proposed: yes, in the core or in `ordu`. It was proposed as a condition
   of the change of section 5, which is not taken. In the core as it is, a
   task that throws a value that is not an `Error` lets its message through.
   The plugin's own task catches everything and refuses in any case.
