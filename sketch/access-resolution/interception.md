# Holding a message while a policy loads

This is a working paper. Nothing in it is adopted until the maintainer rules
on it. It adds detail to [plan.md](plan.md) section 5, on a question the
maintainer asked: a policy has to be loaded, loading takes time, so the
check has to be able to wait. Is there any way in Seneca to hold a message
while it waits, other than a prior? It writes no Lean.

It follows [seneca-today.md](seneca-today.md), which is the first reading of
the core. This is the second.

## 1. The answer

- **Today there is no such way that is not a wrapping.** The inward list is
  the only step that every message passes. The core runs it without waiting,
  and a task that returns a promise makes every message fail. No other step
  of the core is run for each message before its action.
- **Four ways do wait today.** Each one wraps something under another name,
  and section 4 says what each costs.
- **A small change to the core gives a proper way.** An inward task may
  return a promise, and the action runs when it settles. A message whose
  check does not wait runs as it does now, in the same tick and with no
  promise made. The change was made on a copy of the core. The core's own
  504 tests still pass, and 11 new tests pass.
- **The wait is rare.** With policies kept in memory, as
  [loading.md](loading.md) sets out, a check waits only for the first
  message of a user in a process, or the first after a change. Every other
  check runs from memory.

Proposed: the core takes the change, and the plugin adds one inward task,
placed after the meta data is settled and before the subscribers.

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

## 3. Every way to see a message before its action

| Way | Can it wait | Can it refuse | What it misses | A wrapping | Works today |
|---|---|---|---|---|---|
| An inward task | no | yes | a replay answered from history; an action's function called by hand | no | yes, without waiting (ran) |
| A divert from an inward task | yes | yes | a `direct$` message, which cannot wait | yes, for each message | yes, on internals (ran) |
| A task in the `add` list that replaces the action's function | yes | yes | actions added before it, unless they are walked | yes | yes (ran) |
| An action modifier | yes | yes | actions added before the plugin has loaded | yes | yes (ran) |
| `act` replaced on the root instance | yes | yes | `post`, `direct`, a function called by hand | yes, of the API | yes (ran) |
| The action router replaced | yes | yes | the steps of a prior chain | yes | read only |
| The gate executor | only by holding every message | no | its work item holds no message | no | no (ran) |
| A subscription, the `act-in` event | no | yes, by throwing | as the inward task | no | without waiting (ran) |
| The outward list | no | yes, for the reply | it runs after the action | no | without waiting (ran) |
| A transport's listener | yes, in its own code | yes | everything not arriving by that transport | a prior, if done by override | read only |
| The gateway's hooks | yes | yes | everything not sent through that gateway | no | read only |
| The entity class or the store's set-up, replaced | yes | yes | an entity message sent by hand | yes | read only |
| An inward task that returns a promise, with the change of section 5 | yes | yes | as the inward task | no | no: it needs the change (ran) |

The inward list is run by `execute_action` (`seneca/lib/act.ts:362`). The
action is found before the list runs and is held in a local variable
(`:350-352`), so a task cannot swap the function that will run. A task can
change the message, the meta data and the reply, and can stop the message
with an error or with a result.

## 4. The four ways that wait today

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

### `act` replaced on the root

Every instance inherits from the root, so a function assigned to the root's
`act` sees the calls of every instance, the calls an action makes, the steps
of a prior chain and entity operations.

- It does not see `post` or `direct`, which are bound to the original
  function.
- A check that waits for different times changes the order in which messages
  enter the queue.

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

`ordu` already does most of the work. When a task returns a promise, `ordu`
carries on with the list once the promise settles, and at the end of the
list it calls a function it was given for that purpose
(`ordu/dist/ordu.js:187`, `:279-281`). The core does not give it one, and
reads the result at once, which is why a promise breaks every message.

The change:

- `execute_action` gives `ordu` that function. Where the list ran to its end
  without a promise, nothing else changes: the action runs in the same tick,
  as now.
- Where a task returned a promise, `execute_action` returns, and the action
  runs from the function when the list ends. An error there goes to the
  caller as any error does.
- A message that has already been answered, because it timed out while
  waiting, is not run.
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

- The unchanged copy passed 504 of 504 of the core's tests.
- The changed copy passed 515 of 515: the same 504, and 11 new ones. They
  cover a check that waits and allows, one that refuses, one that throws, a
  message with no wait in the same tick, `direct$` with the policy in memory
  and without, a chain of priors, a timeout while waiting, gated order, a
  message arriving by a transport, and the placing of a task.
- A rough timing showed no difference beyond noise. It was not a careful
  measurement.

The change is about 60 lines of source. The whole of it, with its tests, is
in [inward-wait.diff](inward-wait.diff), as a patch against that commit of
the core.

What it leaves as it is: the outward list still cannot wait, and the guard
against running after a timeout is a single field of the meta data.

## 6. What the reading found besides

These hold whichever way the check is made. Each is a point for the core, or
for how the task is written.

- **A replay is answered without a check.** The core keeps the result of
  each message for a time, and answers a message that repeats an earlier
  message's id from that store. That task runs third in the inward list,
  before the meta data is settled. A run sent, as a refused user, the id of
  an allowed user's message, and got the allowed result. A client outside
  cannot set the id, because the gateway removes it. Code in the process
  can, and a transport copies the sender's id. The check has to run before
  that task, or the kept result has to be given only to the same
  identification.
- **A message can claim to be a step of a prior chain.** A sender can set
  `prior$`, and the core then goes straight to the inner action. A run
  showed this pass a `wrap` that refuses, so the plugins that check by
  wrapping have this hole today. An inward task is not passed by, since each
  step runs the list. A task that skips prior steps to save time would be.
  Proposed in plan.md: a prior step is not checked again. That holds only
  where the task can tell a real step from a claimed one.
- **A refusal on the way out still carries the result.** When an outward
  task refuses, the core passes on what the action answered beside the
  error. A run showed the caller get both. An outward task that refuses must
  also clear the result.
- **An outward task that returns a promise ends the process.** A run
  confirmed it.
- **A refusal that is merged, and not stopped,** lets the later tasks run
  first. A subscriber then sees a message that is refused a moment later.
  The task must stop.
- **A refused `fatal$` message ends the instance** (read, not run).
- **An action's function called by hand** passes no list. Nothing can check
  it.

## 7. What this does to the plan

- plan.md section 5 proposed that the core gain an inward step that may
  wait. That stands, and it is now known to be small.
- Until the core has it, the plugin can run without waiting in the inward
  task, with the policy loaded at the gateway, and with a divert where the
  memory is cold. That works today and rests on internals. It is a stopgap.
- The reply of a load or a list is checked in the outward list, from memory.
  By then the inward task has loaded every policy that can be in force
  within the context.
- An entity that a remove or an update has to check is read in the inward
  task, which waits for it, or the write carries the condition itself, as
  [dynamodb.md](dynamodb.md) sets out.

## 8. Not verified

- The gateway and the three access plugins were read and not run.
- Replacing the router, overriding a transport's listener, and replacing the
  entity class were read and not tried.
- The transport test used the core's own test stand-in, and not a transport
  plugin.
- Everything ran on Node 22.
- The change was not timed with care.

## 9. Questions this raises

These add to the questions of [README.md](README.md). All stay open.

- **Does the core take the change?** Proposed: yes. It is small, it costs a
  message that does not wait nothing, and it is the only way found that
  wraps nothing.
- **What does the plugin do before the core has it?** Proposed: check from
  memory, load at the gateway, and divert where the memory is cold.
- **Is a replayed message checked?** Proposed: yes. The kept result is given
  only where the check passes for the sender of the replay.
- **Is a `direct$` message refused when its policy is not in memory?**
  Proposed: yes, with an error that says so.
