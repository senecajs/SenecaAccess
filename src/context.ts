// Operation context completion, consistency, entity/message placement (`Within`,
// `LiesIn`, `Repeats`, `placeValues`), and context-scoped checks mirroring
// spec/SenecaAccess/{Context,Naming,Placed}.lean.

import { allowsEntity, allowsMessage, type EntityOperation } from "./entity.ts";
import { markField, markSystem } from "./key.ts";
import type { Policy } from "./policy.ts";
import {
  actor,
  addNew,
  findKind,
  kindNameSet,
  lookupPair,
  policyOfActors,
  reach,
  scopeHas,
  scopePairEq,
  type Actor,
  type Directory,
  type Kind,
  type Kinds,
  type Scope,
} from "./reach.ts";
import {
  valuesEqual,
  type AccessValue,
  type KeyValuePair,
  type Query,
} from "./value.ts";

/** `userKind`: the kind name of the acting user (`Context.userKind`). */
export const USER_KIND = "user";

/** Configuration of one kind of entity (`Context.EntityKind`). */
export interface EntityKind {
  /** Actor kinds whose ownership fields an entity of this kind carries. */
  readonly carries?: readonly string[];
  /** Actor kind that an entity of this kind is the record of, if any. */
  readonly recordOf?: string;
  /** Whether bounded credentials are barred from writing this entity kind. */
  readonly closed?: boolean;
  /** Whether an empty `user` ownership field is filled from the acting user on create. */
  readonly fillsUser?: boolean;
  /** Fields by which a record of this kind names its policy and/or bound. */
  readonly names?: readonly string[];
}

// --- Context consistency & completion (`Context.lean`) ---

/** `OneEach`: a scope gives each kind at most one id. */
export function oneEach(scope: Scope): boolean {
  for (let i = 0; i < scope.length; i += 1) {
    const first = scope[i]!;
    for (let j = i + 1; j < scope.length; j += 1) {
      const second = scope[j]!;
      if (first[0] === second[0] && !valuesEqual(first[1], second[1])) {
        return false;
      }
    }
  }
  return true;
}

/** `userAlone`: the first `user` pair of `context`, if any. */
export function userAlone(context: Scope): Scope {
  const id = lookupPair(context, USER_KIND);
  return id === undefined ? [] : [[USER_KIND, id]];
}

/** `Directory.together`: `context` followed by the scopes of all actors it names. */
export function together(dir: Directory, context: Scope): Scope {
  const out: (readonly [string, AccessValue])[] = [...context];
  for (const [kind, id] of context) {
    const own = dir.scope(actor(kind, id));
    if (own !== undefined) {
      for (const pair of own) {
        out.push(pair);
      }
    }
  }
  return out;
}

/** `Directory.GivesItself`: the actor has a record whose scope gives `(actor.kind, actor.id)`. */
export function givesItself(dir: Directory, target: Actor): boolean {
  const own = dir.scope(target);
  return own !== undefined && scopeHas(own, [target.kind, target.id]);
}

/**
 * `Directory.Consistent`: every named actor gives itself and `together(dir, context)`
 * gives each kind at most one id. Plain kinds never give themselves.
 */
export function isConsistent(dir: Directory, context: Scope): boolean {
  return (
    context.every(([kind, id]) => givesItself(dir, actor(kind, id))) &&
    oneEach(together(dir, context))
  );
}

/**
 * `Directory.completed`: deduplicated `together` when consistent, or `userAlone`
 * when inconsistent.
 */
export function completed(dir: Directory, context: Scope): Scope {
  if (isConsistent(dir, context)) {
    return addNew([], together(dir, context), scopePairEq);
  }
  return userAlone(context);
}

/**
 * `Directory.withinContext`: `completed` when consistent, or the raw `context`
 * as sent when inconsistent (so `Within` still constrains entities).
 */
export function withinContext(dir: Directory, context: Scope): Scope {
  return isConsistent(dir, context) ? completed(dir, context) : context;
}

/**
 * `Directory.completedFor`: `completed(dir, context)` with `(user, user.id)`
 * appended if `completed` does not already give a `user`.
 */
export function completedFor(
  dir: Directory,
  user: Actor,
  context: Scope,
): Scope {
  const comp = completed(dir, context);
  if (lookupPair(comp, USER_KIND) !== undefined) {
    return comp;
  }
  return [...comp, [USER_KIND, user.id]];
}

// --- Entity fields, Within, Gives, LiesIn, Repeats (`Context.lean`) ---

/**
 * `Kinds.fieldOf`: field name by which `entityKind` carries actor kind `name`.
 * Returns `"id"` when `entityKind.recordOf === name`, the carried kind's field
 * when `name ∈ entityKind.carries`, and `undefined` otherwise.
 */
export function fieldOf(
  kinds: Kinds,
  entityKind: EntityKind,
  name: string,
): string | undefined {
  const k = findKind(kinds, name);
  if (k === undefined || k.sort.kind !== "carried") return undefined;
  if (entityKind.recordOf === name) return "id";
  const carries = entityKind.carries ?? [];
  return carries.includes(name) ? k.sort.field : undefined;
}

/** `Kinds.carriedId`: the value an entity carries for actor kind `name`. */
export function carriedId(
  kinds: Kinds,
  entityKind: EntityKind,
  entity: Query,
  name: string,
): AccessValue | undefined {
  const field = fieldOf(kinds, entityKind, name);
  if (field === undefined) return undefined;
  return entity.get(markField(field));
}

/**
 * `Kinds.Within`: for every pair in `context` whose kind `entityKind` carries,
 * `entity` carries that kind with that exact id.
 */
export function isWithin(
  kinds: Kinds,
  context: Scope,
  entityKind: EntityKind,
  entity: Query,
): boolean {
  for (const [kindName, id] of context) {
    if (fieldOf(kinds, entityKind, kindName) !== undefined) {
      const got = carriedId(kinds, entityKind, entity, kindName);
      if (got === undefined || !valuesEqual(got, id)) {
        return false;
      }
    }
  }
  return true;
}

/** `Kinds.Gives`: whether `entity` (for carried kinds) or `completedScope` (for chosen kinds) gives `pair`. */
export function gives(
  kinds: Kinds,
  completedScope: Scope,
  entityKind: EntityKind,
  entity: Query,
  pair: readonly [string, AccessValue],
): boolean {
  const k = findKind(kinds, pair[0]);
  if (k === undefined) return false;
  switch (k.sort.kind) {
    case "carried": {
      const got = carriedId(kinds, entityKind, entity, pair[0]);
      return got !== undefined && valuesEqual(got, pair[1]);
    }
    case "chosen":
      return scopeHas(completedScope, pair);
    case "plain":
      return false;
  }
}

/** `Kinds.LiesIn`: every pair of `scope` is given by `entity` / `completedScope`. */
export function liesIn(
  kinds: Kinds,
  completedScope: Scope,
  entityKind: EntityKind,
  entity: Query,
  scope: Scope,
): boolean {
  return scope.every((pair) =>
    gives(kinds, completedScope, entityKind, entity, pair),
  );
}

/** `MessageLiesIn`: every pair of `scope` is in `completedScope`. */
export function messageLiesIn(completedScope: Scope, scope: Scope): boolean {
  return scope.every((pair) => scopeHas(completedScope, pair));
}

/** `Contradicts`: `scope` and `completedScope` assign different ids to the same kind. */
export function contradicts(scope: Scope, completedScope: Scope): boolean {
  return scope.some(([k1, v1]) =>
    completedScope.some(([k2, v2]) => k1 === k2 && !valuesEqual(v1, v2)),
  );
}

/** `sentFor`: raw sent `context`, adding `(user, user.id)` if `context` names no `user`. */
export function sentFor(user: Actor, context: Scope): Scope {
  if (lookupPair(context, USER_KIND) !== undefined) {
    return context;
  }
  return [...context, [USER_KIND, user.id]];
}

/** `Kinds.RepeatsKind`: checks one kind's ownership field in a non-entity message. */
export function repeatsKind(
  sent: Scope,
  message: Query,
  kind: Kind,
): boolean {
  if (kind.sort.kind !== "carried") return true;
  const id = message.get(kind.sort.field);
  if (id === undefined) return true;
  return (
    scopeHas(sent, [kind.name, id]) &&
    sent.every(([k, v]) => k !== kind.name || valuesEqual(v, id))
  );
}

/** `Kinds.Repeats`: every ownership field on `message` repeats `sent` unambiguously. */
export function repeats(
  kinds: Kinds,
  sent: Scope,
  message: Query,
): boolean {
  return kinds.every((k) => repeatsKind(sent, message, k));
}

// --- Placement system values (`Placed.lean`) ---

/** `Kinds.placeValues`: system values written by the core for a completed context. */
export function placeValues(
  kinds: Kinds,
  completedScope: Scope,
): KeyValuePair[] {
  const names = kindNameSet(kinds);
  return completedScope.filter(([name]) => names.has(name));
}

/** `Kinds.Placed`: every declared kind's `$name` system fact matches `completedScope.lookup(name)`. */
export function isPlaced(
  kinds: Kinds,
  completedScope: Scope,
  acting: Query,
): boolean {
  return kinds.every((k) => {
    const expected = lookupPair(completedScope, k.name);
    const actual = acting.get(markSystem(k.name));
    if (expected === undefined) return actual === undefined;
    return actual !== undefined && valuesEqual(actual, expected);
  });
}

/** `Kinds.PlacedChosen`: `isPlaced` restricted to chosen kinds. */
export function isPlacedChosen(
  kinds: Kinds,
  completedScope: Scope,
  acting: Query,
): boolean {
  return kinds.every((k) => {
    if (k.sort.kind !== "chosen") return true;
    const expected = lookupPair(completedScope, k.name);
    const actual = acting.get(markSystem(k.name));
    if (expected === undefined) return actual === undefined;
    return actual !== undefined && valuesEqual(actual, expected);
  });
}

// --- Policies in force and context-scoped checks (`Context.lean`) ---

/** `Directory.reachWhere`: actors in `user`'s reach held in a scope satisfying `predicate`. */
export function reachWhere(
  dir: Directory,
  user: Actor,
  predicate: (scope: Scope) => boolean,
): Actor[] {
  const out: Actor[] = [];
  for (const [a, s] of reach(dir, user)) {
    if (predicate(s)) {
      out.push(a);
    }
  }
  return out;
}

/** `Directory.inForce`: actors in `user`'s reach whose scope `entity` lies in. */
export function inForce(
  dir: Directory,
  kinds: Kinds,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  entity: Query,
): Actor[] {
  const comp = completed(dir, context);
  return reachWhere(dir, user, (scope) =>
    liesIn(kinds, comp, entityKind, entity, scope),
  );
}

/** `Directory.policyInForce`: merged policy of all actors in force for `entity`. */
export function policyInForce(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  entity: Query,
): Policy {
  return policyOfActors(
    owned,
    inForce(dir, kinds, user, context, entityKind, entity),
  );
}

/** `Directory.AllowsEntityIn`: entity is within context and allowed by policy in force. */
export function allowsEntityIn(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  entity: Query,
): boolean {
  if (!isWithin(kinds, withinContext(dir, context), entityKind, entity)) {
    return false;
  }
  return inForce(dir, kinds, user, context, entityKind, entity).some((a) =>
    allowsEntity(owned(a), message, acting, entity),
  );
}

/** `Directory.AllowsOperationIn`: check stored, written, or both entities in context. */
export function allowsOperationIn(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  message: Query,
  acting: Query,
  operation: EntityOperation,
): boolean {
  switch (operation.kind) {
    case "load":
    case "remove":
      return allowsEntityIn(
        dir,
        kinds,
        owned,
        user,
        context,
        entityKind,
        message,
        acting,
        operation.stored,
      );
    case "create":
      return allowsEntityIn(
        dir,
        kinds,
        owned,
        user,
        context,
        entityKind,
        message,
        acting,
        operation.written,
      );
    case "update":
      return (
        allowsEntityIn(
          dir,
          kinds,
          owned,
          user,
          context,
          entityKind,
          message,
          acting,
          operation.stored,
        ) &&
        allowsEntityIn(
          dir,
          kinds,
          owned,
          user,
          context,
          entityKind,
          message,
          acting,
          operation.written,
        )
      );
  }
}

/** `Directory.visibleIn`: filter candidate entities using `allowsEntityIn`. */
export function visibleIn(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  entityKind: EntityKind,
  loadMessage: Query,
  acting: Query,
  entities: readonly Query[],
): Query[] {
  return entities.filter((e) =>
    allowsEntityIn(
      dir,
      kinds,
      owned,
      user,
      context,
      entityKind,
      loadMessage,
      acting,
      e,
    ),
  );
}

/** `Directory.inForceMessage`: actors in `user`'s reach whose scope the message lies in. */
export function inForceMessage(
  dir: Directory,
  user: Actor,
  context: Scope,
): Actor[] {
  const comp = completedFor(dir, user, context);
  return reachWhere(dir, user, (scope) => messageLiesIn(comp, scope));
}

/** `Directory.policyInForceMessage`: merged policy of actors in force for a message. */
export function policyInForceMessage(
  dir: Directory,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
): Policy {
  return policyOfActors(owned, inForceMessage(dir, user, context));
}

/** `Directory.AllowsMessageIn`: message repeats sent context and is allowed by a policy in force. */
export function allowsMessageIn(
  dir: Directory,
  kinds: Kinds,
  owned: (target: Actor) => Policy,
  user: Actor,
  context: Scope,
  message: Query,
  acting: Query,
): boolean {
  if (!repeats(kinds, sentFor(user, context), message)) {
    return false;
  }
  return inForceMessage(dir, user, context).some((a) =>
    allowsMessage(owned(a), message, acting),
  );
}
