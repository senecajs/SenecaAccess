import test from "node:test";
import assert from "node:assert/strict";
import { SenecaAccess, excluding, grant } from "../src/index.ts";

async function loadRealSeneca(): Promise<{
  Seneca: (opts?: Record<string, unknown>) => any;
  Entity: unknown;
  MemStore: unknown;
} | null> {
  try {
    const [senecaMod, entityMod, memMod] = await Promise.all([
      import("seneca"),
      import("seneca-entity"),
      import("seneca-mem-store"),
    ]);
    return {
      Seneca: (senecaMod.default ?? senecaMod) as (opts?: Record<string, unknown>) => any,
      Entity: entityMod.default ?? entityMod,
      MemStore: memMod.default ?? memMod,
    };
  } catch (err) {
    if (process.env["CI"] === "true") {
      throw err;
    }
    return null;
  }
}

test("real Seneca + seneca-entity + @seneca/mem-store prior integration", async (t) => {
  const deps = await loadRealSeneca();
  if (deps === null) {
    t.skip("seneca/seneca-entity/@seneca/mem-store not installed in offline sandbox (enforced in CI)");
    return;
  }

  const acmeEditor = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "task"], ["@org", "acme"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "task"], ["@org", "acme"], ["@owner", "alice"]],
      [["sys", "entity"], ["cmd", "remove"], ["name", "task"], ["@org", "acme"], ["@owner", "alice"]],
    ]),
    [[["cmd", "save"], ["@archived", true]]],
  );

  // Seed directly into a Seneca + mem-store instance BEFORE layering SenecaAccess,
  // or via an unrestricted seed policy, then verify SenecaAccess enforcement.
  let activePolicy = grant([[]]);

  const si = deps
    .Seneca({ log: "silent" })
    .use(deps.Entity)
    .use(deps.MemStore)
    .use(SenecaAccess, {
      resolveContext: () => ({ origin: "identified", policy: activePolicy }),
    });

  await si.ready();

  const saveAsync = (ent: any) =>
    new Promise<any>((resolve, reject) =>
      ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
    );
  const loadAsync = (ent: any, id: string) =>
    new Promise<any>((resolve, reject) =>
      ent.load$(id, (err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
    );
  const listAsync = (ent: any, q: Record<string, unknown>) =>
    new Promise<any[]>((resolve, reject) =>
      ent.list$(q, (err: Error | null, res: any[]) => (err ? reject(err) : resolve(res))),
    );

  // Seed three tasks (2 in acme, 1 in initech)
  const t1 = await saveAsync(si.make("task", { org: "acme", project: "p1", owner: "alice", archived: false }));
  const t2 = await saveAsync(si.make("task", { org: "acme", project: "p1", owner: "bob", archived: true }));
  const t3 = await saveAsync(si.make("task", { org: "initech", project: "x1", owner: "carol", archived: false }));

  // Switch to acmeEditor policy
  activePolicy = acmeEditor;

  // 1. Load allowed Acme task succeeds; refused Initech load by ID returns null
  const loaded1 = await loadAsync(si.make("task"), t1.id);
  assert.equal(loaded1?.id, t1.id);

  const loaded3 = await loadAsync(si.make("task"), t3.id);
  assert.equal(loaded3, null);

  // 2. List returns only Acme tasks (t1, t2), never Initech t3
  const listed = await listAsync(si.make("task"), {});
  const listedIds = listed.map((r) => r.id).sort();
  assert.deepEqual(listedIds, [t1.id, t2.id].sort());

  // 3. Updating bob's archived t2 is refused (stored record fails check)
  await assert.rejects(() =>
    saveAsync(si.make("task", { id: t2.id, org: "acme", project: "p1", owner: "alice", archived: false })),
  );

  // 4. Updating unreadable Initech t3 with allowed acme/alice fields MUST also be refused!
  await assert.rejects(() =>
    saveAsync(si.make("task", { id: t3.id, org: "acme", project: "p1", owner: "alice", archived: false })),
  );

  await si.close();
});
