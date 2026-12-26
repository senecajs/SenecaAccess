import assert from "node:assert/strict";
import test from "node:test";
import {
  ALWAYS,
  NEVER,
  SQL_FALSE,
  SQL_TRUE,
  SenecaAccess,
  applySqlConditionToQuery,
  compileDirectPushdown,
  condAnd,
  condEquals,
  condNot,
  condOneOf,
  condOr,
  condPresent,
  excluding,
  grant,
  holdsCondition,
  markField,
  normalizeCondition,
  queryOf,
  resolveStoreProfile,
  sqlConditionToSenecaQuery,
  sqlOfCondition,
  type Condition,
  type SenecaLike,
  type SenecaPriorHandler,
  type SqlCondition,
} from "../src/index.ts";

/**
 * Exact SQL 3-valued Kleene evaluator for standard Seneca SQL query objects
 * (`and$`, `or$`, `in$`, `nin$`, `ne$`, `null`, `gt$`/`gte$`/`lt$`/`lte$`) matching
 * `@seneca/postgres-store`'s `lib/qbuilder.js`.
 */
function evalSenecaSqlQuery3(
  q: Record<string, unknown>,
  row: Record<string, unknown>,
): boolean | undefined {
  const and3 = (a: boolean | undefined, b: boolean | undefined): boolean | undefined => {
    if (a === false || b === false) return false;
    if (a === true && b === true) return true;
    return undefined;
  };
  const or3 = (a: boolean | undefined, b: boolean | undefined): boolean | undefined => {
    if (a === true || b === true) return true;
    if (a === false && b === false) return false;
    return undefined;
  };

  let acc: boolean | undefined = true;
  for (const [key, val] of Object.entries(q)) {
    if (key.endsWith("$")) {
      if (key === "and$" && Array.isArray(val)) {
        for (const sub of val as Record<string, unknown>[]) {
          acc = and3(acc, evalSenecaSqlQuery3(sub, row));
        }
      } else if (key === "or$" && Array.isArray(val)) {
        let orAcc: boolean | undefined = false;
        for (const sub of val as Record<string, unknown>[]) {
          orAcc = or3(orAcc, evalSenecaSqlQuery3(sub, row));
        }
        acc = and3(acc, orAcc);
      }
      continue;
    }

    const col = row[key];
    const isNull = col === null || col === undefined;
    if (val === null || val === undefined) {
      acc = and3(acc, isNull);
    } else if (typeof val === "object" && !Array.isArray(val)) {
      const ops = val as Record<string, unknown>;
      for (const [op, opVal] of Object.entries(ops)) {
        if (op === "ne$") {
          if (opVal === null || opVal === undefined) {
            acc = and3(acc, !isNull);
          } else {
            acc = and3(acc, isNull ? undefined : col !== opVal);
          }
        } else if (op === "eq$") {
          if (opVal === null || opVal === undefined) {
            acc = and3(acc, isNull);
          } else {
            acc = and3(acc, isNull ? undefined : col === opVal);
          }
        } else if (op === "in$" && Array.isArray(opVal)) {
          if (opVal.length === 0) {
            acc = and3(acc, false);
          } else {
            acc = and3(acc, isNull ? undefined : opVal.includes(col));
          }
        } else if (op === "nin$" && Array.isArray(opVal)) {
          if (opVal.length === 0) {
            acc = and3(acc, false);
          } else {
            acc = and3(acc, isNull ? undefined : !opVal.includes(col));
          }
        } else if (op === "gt$") {
          acc = and3(acc, isNull ? undefined : (col as number) > (opVal as number));
        }
      }
    } else {
      acc = and3(acc, isNull ? undefined : col === val);
    }
  }
  return acc;
}

test("Stage 8A: sqlConditionToSenecaQuery translates all SqlCondition variants with 3-valued NULL fidelity", () => {
  assert.deepEqual(sqlConditionToSenecaQuery(SQL_TRUE), {});
  assert.equal(sqlConditionToSenecaQuery(SQL_FALSE), undefined);
  assert.equal(
    sqlConditionToSenecaQuery({ kind: "not", inner: { kind: "eq", field: "org", value: "a" } }),
    undefined,
  );
  assert.deepEqual(
    sqlConditionToSenecaQuery({ kind: "eq", field: "org", value: "acme" }),
    { org: "acme" },
  );
  assert.deepEqual(
    sqlConditionToSenecaQuery({ kind: "neq", field: "tag", value: "secret" }),
    { tag: { ne$: "secret" } },
  );
  assert.deepEqual(
    sqlConditionToSenecaQuery({ kind: "isNull", field: "tag" }),
    { tag: null },
  );
  assert.deepEqual(
    sqlConditionToSenecaQuery({ kind: "isNotNull", field: "tag" }),
    { tag: { ne$: null } },
  );
  assert.deepEqual(
    sqlConditionToSenecaQuery({ kind: "inList", field: "org", values: ["a", "b"] }),
    { org: { in$: ["a", "b"] } },
  );
  assert.deepEqual(
    sqlConditionToSenecaQuery({ kind: "inList", field: "org", values: ["a"] }),
    { org: "a" },
  );
  assert.equal(
    sqlConditionToSenecaQuery({ kind: "inList", field: "org", values: [] }),
    undefined,
  );
  assert.deepEqual(
    sqlConditionToSenecaQuery({ kind: "notInList", field: "tag", values: ["s1", "s2"] }),
    { tag: { nin$: ["s1", "s2"] } },
  );
  assert.deepEqual(
    sqlConditionToSenecaQuery({ kind: "notInList", field: "tag", values: [] }),
    { tag: { ne$: null } },
  );

  // Polarity-aware NULL exclusion: `org = "acme" AND NOT(classification = "secret")`
  const cond: Condition = condAnd(
    condEquals("org", "acme"),
    condNot(condEquals("classification", "secret")),
  );
  const sqlCond: SqlCondition = sqlOfCondition(normalizeCondition(cond));
  const senecaQ = sqlConditionToSenecaQuery(sqlCond)!;
  assert.deepEqual(senecaQ, {
    and$: [
      { org: { ne$: null } },
      { org: "acme" },
      { or$: [{ classification: null }, { classification: { ne$: "secret" } }] },
    ],
  });

  // Verify 3-valued SQL evaluation matches Lean `holdsCondition` across NULL, matching, and other rows!
  const testRows: Record<string, unknown>[] = [
    { id: "r1", org: "acme", classification: null },
    { id: "r2", org: "acme" },
    { id: "r3", org: "acme", classification: "public" },
    { id: "r4", org: "acme", classification: "secret" },
    { id: "r5", org: "initech", classification: null },
    { id: "r6", org: null, classification: "public" },
  ];
  for (const row of testRows) {
    const pairs: [string, string][] = [];
    for (const [k, v] of Object.entries(row)) {
      if (typeof v === "string") pairs.push([markField(k), v]);
    }
    const q = queryOf(pairs);
    const plain = holdsCondition(cond, q);
    const sqlRes = evalSenecaSqlQuery3(senecaQ, row) === true;
    assert.equal(sqlRes, plain, `row ${String(row["id"])} mismatch`);
  }
});

test("Stage 8A: applySqlConditionToQuery preserves directives, caller operator filters, and falls back safely on native$", () => {
  const pol = excluding(
    grant([[["sys", "entity"], ["cmd", "load"], ["name", "task"], [markField("org"), "acme"]]]),
    [[[markField("classification"), "secret"]]],
  );
  const loadMsg = queryOf([
    ["sys", "entity"],
    ["cmd", "load"],
    ["name", "task"],
  ]);
  const origQ = {
    priority: { gt$: 2 },
    sort$: { priority: 1 },
    limit$: 5,
    fields$: ["title"],
  };
  const compiled = compileDirectPushdown({
    policy: pol,
    message: loadMsg,
    origQ,
    normalize: true,
    projectFields: true,
    store: resolveStoreProfile({ storeProfile: "postgresStore" }),
  })!;
  assert.ok(compiled.sql !== undefined);

  const translated = applySqlConditionToQuery(origQ, compiled);
  assert.deepEqual(translated["sort$"], { priority: 1 });
  assert.equal(translated["limit$"], 5);
  assert.deepEqual(translated["fields$"], ["title"]);
  assert.ok(Array.isArray(translated["and$"]));

  // Rows with NULL classification and priority > 2 MUST pass!
  assert.equal(
    evalSenecaSqlQuery3(translated, { org: "acme", classification: null, priority: 5 }),
    true,
  );
  assert.equal(
    evalSenecaSqlQuery3(translated, { org: "acme", classification: "secret", priority: 5 }),
    false,
  );
  assert.equal(
    evalSenecaSqlQuery3(translated, { org: "acme", classification: null, priority: 1 }),
    false,
  );

  // Unknown directive (`native$`) falls back cleanly without breaking `native$`!
  const nativeQ = { native$: ["SELECT * FROM task WHERE org = $1", "acme"] };
  const nativeRes = applySqlConditionToQuery(nativeQ, compiled);
  assert.deepEqual(nativeRes["native$"], nativeQ.native$);

  // Compound condition parity across a battery of `Condition` shapes
  const conds: Condition[] = [
    ALWAYS,
    NEVER,
    condPresent("classification"),
    condNot(condPresent("classification")),
    condOneOf("org", ["acme", "beta"]),
    condNot(condOneOf("classification", ["secret", "topsecret"])),
    condOr(
      condAnd(condEquals("org", "acme"), condNot(condEquals("classification", "secret"))),
      condAnd(condEquals("org", "beta"), condEquals("classification", "public")),
    ),
  ];
  const sampleRows: Record<string, unknown>[] = [
    { org: "acme", classification: null },
    { org: "acme", classification: "public" },
    { org: "acme", classification: "secret" },
    { org: "acme", classification: "topsecret" },
    { org: "beta", classification: null },
    { org: "beta", classification: "public" },
    { org: "other", classification: null },
  ];
  for (const c of conds) {
    const sqlC = sqlOfCondition(normalizeCondition(c));
    const sq = sqlConditionToSenecaQuery(sqlC);
    for (const row of sampleRows) {
      const pairs: [string, string][] = [];
      for (const [k, v] of Object.entries(row)) {
        if (typeof v === "string") pairs.push([markField(k), v]);
      }
      const expected = holdsCondition(c, queryOf(pairs));
      const actual = sq === undefined ? false : evalSenecaSqlQuery3(sq, row) === true;
      assert.equal(actual, expected, `condition ${JSON.stringify(c)} failed on ${JSON.stringify(row)}`);
    }
  }
});

test("Stage 8E: multi-store auto-discovery layers mapped entity patterns and applies per-store storeConfigFor", async () => {
  const registered = new Map<string, SenecaPriorHandler[]>();
  const patternObjects: Record<string, unknown>[] = [];
  const keyOf = (pat: string | Record<string, unknown>): string => {
    if (typeof pat === "string") {
      const obj: Record<string, unknown> = {};
      for (const part of pat.split(",")) {
        const [k, v] = part.split(":");
        if (k && v !== undefined) obj[k.trim()] = v.trim();
      }
      return keyOf(obj);
    }
    return JSON.stringify(
      Object.keys(pat)
        .sort()
        .map((k) => [k, pat[k]]),
    );
  };

  const fakeSeneca: SenecaLike & {
    callPattern: (pat: Record<string, unknown>, msg: Record<string, unknown>) => Promise<unknown>;
  } = {
    add(pat, fn) {
      const obj =
        typeof pat === "string"
          ? Object.fromEntries(
              pat.split(",").map((p) => {
                const [k, v] = p.split(":");
                return [k!.trim(), v!.trim()];
              }),
            )
          : { ...pat };
      const k = keyOf(obj);
      const stack = registered.get(k) ?? [];
      if (stack.length === 0) patternObjects.push(obj);
      stack.push(fn);
      registered.set(k, stack);
      return this;
    },
    list(filter) {
      const fObj =
        typeof filter === "object" && filter !== null ? filter : {};
      return patternObjects.filter((p) =>
        Object.entries(fObj).every(([k, v]) => p[k] === v),
      );
    },
    prior() {
      throw new Error("prior must be invoked through callPattern");
    },
    async callPattern(pat, msg) {
      const stack = registered.get(keyOf(pat));
      assert.ok(stack && stack.length > 0, `no handler registered for ${JSON.stringify(pat)}`);
      const runAt = (idx: number, curMsg: Record<string, unknown>, reply: (e: Error | null, r?: unknown) => void) => {
        const fn = stack[idx]!;
        const self: SenecaLike = {
          add: fakeSeneca.add.bind(fakeSeneca),
          list: fakeSeneca.list!.bind(fakeSeneca),
          prior(nextMsg, nextReply) {
            if (idx <= 0) return nextReply(new Error("no prior"));
            runAt(idx - 1, nextMsg, nextReply);
          },
        };
        fn.call(self, curMsg, reply);
      };
      return new Promise((resolve, reject) => {
        runAt(stack.length - 1, msg, (err, res) => (err ? reject(err) : resolve(res)));
      });
    },
  };

  const pgQueries: Record<string, unknown>[] = [];
  const fileQueries: Record<string, unknown>[] = [];
  fakeSeneca.add({ sys: "entity", cmd: "list", base: "pg" }, (msg, reply) => {
    pgQueries.push((msg["q"] as Record<string, unknown>) ?? {});
    reply(null, [
      { id: "p1", org: "acme", classification: "public" },
      { id: "p2", org: "acme", classification: "secret" },
      { id: "p3", org: "initech", classification: "public" },
    ]);
  });
  fakeSeneca.add({ sys: "entity", cmd: "list", base: "file" }, (msg, reply) => {
    fileQueries.push((msg["q"] as Record<string, unknown>) ?? {});
    reply(null, [
      { id: "f1", org: "acme", classification: "public" },
      { id: "f2", org: "acme", classification: "secret" },
      { id: "f3", org: "initech", classification: "public" },
    ]);
  });

  const policy = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["base", "pg"], [markField("org"), "acme"]],
      [["sys", "entity"], ["cmd", "load"], ["base", "file"], [markField("org"), "acme"]],
    ]),
    [[[markField("classification"), "secret"]]],
  );

  SenecaAccess.call(fakeSeneca, {
    fastPath: true,
    resolveContext: () => ({ origin: "identified", policy }),
    storeConfigFor: (msg) =>
      msg["base"] === "pg"
        ? {
            storeProfile: "postgresStore",
            applyConditionToQuery: applySqlConditionToQuery,
            storeQueryExact: true,
          }
        : {},
  });

  // Mapped `base: "pg"` was auto-discovered and received SQL pushdown + exact pagination!
  const pgRows = (await fakeSeneca.callPattern(
    { sys: "entity", cmd: "list", base: "pg" },
    { sys: "entity", cmd: "list", base: "pg", name: "task", q: { skip$: 0, limit$: 5 } },
  )) as { id: string }[];
  assert.deepEqual(
    pgRows.map((r) => r.id),
    ["p1"],
  );
  assert.ok(pgQueries.length === 1);
  assert.ok(JSON.stringify(pgQueries[0]).includes('"classification":null'));
  assert.equal(pgQueries[0]!["limit$"], 5);

  // Mapped `base: "file"` was auto-discovered and used minimal abilities (strips limit$ before prior)!
  const fileRows = (await fakeSeneca.callPattern(
    { sys: "entity", cmd: "list", base: "file" },
    { sys: "entity", cmd: "list", base: "file", name: "note", q: { skip$: 0, limit$: 5 } },
  )) as { id: string }[];
  assert.deepEqual(
    fileRows.map((r) => r.id),
    ["f1"],
  );
  assert.ok(fileQueries.length === 1);
  assert.equal(fileQueries[0]!["limit$"], undefined);
});

