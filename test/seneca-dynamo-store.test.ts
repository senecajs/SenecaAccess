import assert from "node:assert/strict";
import test from "node:test";
import {
  AccessDeniedError,
  NO_LIMITS,
  NOTHING,
  PLAIN,
  SenecaAccess,
  actor,
  actorEq,
  carried,
  directoryOfRecords,
  excluding,
  grant,
  lookupActorMap,
  markField,
  type EntityKind,
  type Kinds,
} from "../src/index.ts";
import {
  createTrackerTaskSpecialFields,
  loadSeneca4Base,
  runStoreConformanceSuite,
} from "./support/store-conformance.ts";

function readDynamoEndpoint(): string | null {
  const endpoint = process.env["SENECA_DYNAMO_ENDPOINT"];
  if (!endpoint) {
    if (process.env["CI_DYNAMO"] === "true") {
      throw new Error("CI_DYNAMO=true but SENECA_DYNAMO_ENDPOINT is not set");
    }
    return null;
  }
  return endpoint;
}

async function loadDynamoDeps(): Promise<{
  DynamoStore: unknown;
  CreateTableCommand: new (input: Record<string, unknown>) => any;
  DeleteTableCommand: new (input: Record<string, unknown>) => any;
} | null> {
  try {
    const [storeMod, sdkMod] = await Promise.all([
      import("@seneca/dynamo-store"),
      import("@aws-sdk/client-dynamodb"),
    ]);
    return {
      DynamoStore: storeMod.default ?? storeMod,
      CreateTableCommand: sdkMod.CreateTableCommand,
      DeleteTableCommand: sdkMod.DeleteTableCommand,
    };
  } catch (err) {
    if (process.env["CI_DYNAMO"] === "true") {
      throw err;
    }
    return null;
  }
}

async function recreateDynamoTable(
  client: { send: (cmd: any) => Promise<any> },
  deps: {
    CreateTableCommand: new (input: Record<string, unknown>) => any;
    DeleteTableCommand: new (input: Record<string, unknown>) => any;
  },
  spec: Record<string, unknown>,
): Promise<void> {
  const tableName = String(spec["TableName"]);
  try {
    await client.send(new deps.DeleteTableCommand({ TableName: tableName }));
  } catch {
    // Table may not exist yet.
  }
  await client.send(new deps.CreateTableCommand(spec));
}

test("Stage 8D: real Seneca 4 + @seneca/entity + @seneca/dynamo-store (DynamoDB Local) shared conformance suite", async (t) => {
  const endpoint = readDynamoEndpoint();
  if (endpoint === null) {
    t.skip("DynamoDB Local not configured (enforced in CI_DYNAMO job)");
    return;
  }
  const base = await loadSeneca4Base();
  const dynDeps = await loadDynamoDeps();
  if (base === null || dynDeps === null) {
    t.skip("@seneca/dynamo-store not installed in offline sandbox (enforced in CI_DYNAMO job)");
    return;
  }

  const awsCfg = {
    region: "local",
    endpoint,
    credentials: { accessKeyId: "none", secretAccessKey: "none" },
  };

  let activeClient: { send: (cmd: any) => Promise<any> } | null = null;
  const setupTables = async (client: { send: (cmd: any) => Promise<any> }) => {
    await recreateDynamoTable(client, dynDeps, {
      TableName: "sa_task",
      KeySchema: [{ AttributeName: "id", KeyType: "HASH" }],
      AttributeDefinitions: [
        { AttributeName: "id", AttributeType: "S" },
        { AttributeName: "org_id", AttributeType: "S" },
        { AttributeName: "_sa_org_project", AttributeType: "S" },
        { AttributeName: "priority", AttributeType: "N" },
      ],
      BillingMode: "PAY_PER_REQUEST",
      GlobalSecondaryIndexes: [
        {
          IndexName: "sa_org_priority",
          KeySchema: [
            { AttributeName: "org_id", KeyType: "HASH" },
            { AttributeName: "priority", KeyType: "RANGE" },
          ],
          Projection: { ProjectionType: "ALL" },
        },
        {
          IndexName: "sa_org_proj_priority",
          KeySchema: [
            { AttributeName: "_sa_org_project", KeyType: "HASH" },
            { AttributeName: "priority", KeyType: "RANGE" },
          ],
          Projection: { ProjectionType: "ALL" },
        },
      ],
    });
    await recreateDynamoTable(client, dynDeps, {
      TableName: "sa_note",
      KeySchema: [{ AttributeName: "id", KeyType: "HASH" }],
      AttributeDefinitions: [{ AttributeName: "id", AttributeType: "S" }],
      BillingMode: "PAY_PER_REQUEST",
    });
  };

  // Pre-create tables once before conformance modes run using a helper instance.
  const initSi = base
    .Seneca({ log: "silent", debug: { undead: true } })
    .use(base.Entity, { mem_store: false })
    .use(dynDeps.DynamoStore, { aws: awsCfg });
  await initSi.ready();
  activeClient = initSi.export("dynamo-store/get_client")();
  await setupTables(activeClient!);

  try {
    await runStoreConformanceSuite({
      supportsSort: false,
      mountStore: (seneca) => {
        seneca.use(dynDeps.DynamoStore, {
          aws: awsCfg,
          entity: {
            sa_task: {
              table: {
                name: "sa_task",
                key: { partition: "id" },
                index: [
                  { name: "sa_org_proj_priority", key: { partition: "_sa_org_project", sort: "priority" } },
                  { name: "sa_org_priority", key: { partition: "org_id", sort: "priority" } },
                ],
              },
            },
            sa_note: {
              table: {
                name: "sa_note",
                key: { partition: "id" },
              },
            },
          },
        });
      },
      cleanup: async () => {
        await setupTables(activeClient!);
      },
      accessOptions: {
        storeProfile: "dynamoStore",
      },
    });
  } finally {
    await activeClient!.send(new dynDeps.DeleteTableCommand({ TableName: "sa_task" })).catch(() => {});
    await activeClient!.send(new dynDeps.DeleteTableCommand({ TableName: "sa_note" })).catch(() => {});
    await initSi.close();
  }
});

test("Stage 8D: real @seneca/dynamo-store K-way GSI Query merge, Keys.required refusal, strictKeyedStore, and STRICT ZERO-Scan assertion", async (t) => {
  const endpoint = readDynamoEndpoint();
  if (endpoint === null) {
    t.skip("DynamoDB Local not configured (enforced in CI_DYNAMO job)");
    return;
  }
  const base = await loadSeneca4Base();
  const dynDeps = await loadDynamoDeps();
  if (base === null || dynDeps === null) {
    t.skip("@seneca/dynamo-store not installed in offline sandbox (enforced in CI_DYNAMO job)");
    return;
  }

  const awsCfg = {
    region: "local",
    endpoint,
    credentials: { accessKeyId: "none", secretAccessKey: "none" },
  };

  const kinds: Kinds = [
    { name: "org", sort: carried("org_id") },
    { name: "project", sort: carried("project_id"), requires: ["org"] },
    { name: "user", sort: carried("user_id") },
    { name: "team", sort: PLAIN, requires: ["org"] },
  ];
  const alice = actor("user", "alice");
  const acme = actor("org", "acme");
  const p1 = actor("project", "p1");
  const p2 = actor("project", "p2");
  const p3 = actor("project", "p3");
  const teamP1 = actor("team", "teamP1");
  const teamP2 = actor("team", "teamP2");
  const records = lookupActorMap([
    [alice, []],
    [acme, []],
    [p1, [["org_id", "acme"]]],
    [p2, [["org_id", "acme"]]],
    [p3, [["org_id", "acme"]]],
    [teamP1, [["org_id", "acme"]]],
    [teamP2, [["org_id", "acme"]]],
  ]);
  const taskKind: EntityKind = { carries: ["org", "project"], closed: false };

  // Alice belongs to TWO project teams (`p1` and `p2`), producing a 2-branch K-way GSI plan
  // on `_sa_org_project` (`"acme#p1"` and `"acme#p2"`), sorted by `priority`!
  const taskSf = createTrackerTaskSpecialFields({
    keys: {
      indexes: [
        {
          partition: ["_sa_org_project"],
          sort: ["priority"],
        },
      ],
      required: ["_sa_org_project", "priority"],
    },
    isKeysRequiredBackfilled: () => true,
  });

  const p1Policy = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "sa_kway_task"], [markField("project_id"), "p1"]],
      [["sys", "entity"], ["cmd", "save"], ["name", "sa_kway_task"], [markField("project_id"), "p1"]],
    ]),
    [[[markField("classification"), "secret"]]],
  );
  const p2Policy = excluding(
    grant([
      [["sys", "entity"], ["cmd", "load"], ["name", "sa_kway_task"], [markField("project_id"), "p2"]],
    ]),
    [[[markField("classification"), "secret"]]],
  );

  const runMode = async (fastPath: boolean) => {
    let seeding = true;
    const si = base
      .Seneca({ log: "silent", debug: { undead: true } })
      .use(base.Entity, { mem_store: false })
      .use(dynDeps.DynamoStore, {
        aws: awsCfg,
        entity: {
          sa_kway_task: {
            table: {
              name: "sa_kway_task",
              key: { partition: "id" },
              index: [
                {
                  name: "sa_org_proj_priority",
                  key: { partition: "_sa_org_project", sort: "priority" },
                },
              ],
            },
          },
        },
      })
      .use(SenecaAccess, {
        fastPath,
        storeProfile: "dynamoStore",
        strictKeyedStore: fastPath,
        domain: {
          directory: directoryOfRecords(kinds, records, [
            [alice, teamP1],
            [alice, teamP2],
          ]),
          kinds,
          entityKindFor: (msg) => (msg["name"] === "sa_kway_task" ? taskKind : undefined),
          ownedFor: () => (target) => {
            if (actorEq(target, teamP1)) return p1Policy;
            if (actorEq(target, teamP2)) return p2Policy;
            return NOTHING;
          },
          limits: { ...NO_LIMITS, system: grant([[]]) },
          specialFieldsFor: () => taskSf,
        },
        resolveContext: () =>
          seeding
            ? { origin: "system", context: [] }
            : {
                origin: "identified",
                identification: { user: alice },
                context: [["org", "acme"]],
              },
      });

    await si.ready();
    const client = si.export("dynamo-store/get_client")();
    await recreateDynamoTable(client, dynDeps, {
      TableName: "sa_kway_task",
      KeySchema: [{ AttributeName: "id", KeyType: "HASH" }],
      AttributeDefinitions: [
        { AttributeName: "id", AttributeType: "S" },
        { AttributeName: "_sa_org_project", AttributeType: "S" },
        { AttributeName: "priority", AttributeType: "N" },
      ],
      BillingMode: "PAY_PER_REQUEST",
      GlobalSecondaryIndexes: [
        {
          IndexName: "sa_org_proj_priority",
          KeySchema: [
            { AttributeName: "_sa_org_project", KeyType: "HASH" },
            { AttributeName: "priority", KeyType: "RANGE" },
          ],
          Projection: { ProjectionType: "ALL" },
        },
      ],
    });

    const saveAsync = (ent: any) =>
      new Promise<any>((resolve, reject) =>
        ent.save$((err: Error | null, res: any) => (err ? reject(err) : resolve(res))),
      );
    const listAsync = (ent: any, q: Record<string, unknown>) =>
      new Promise<any[]>((resolve, reject) =>
        ent.list$(q, (err: Error | null, res: any[]) => (err ? reject(err) : resolve(res))),
      );

    try {
      // Seed interleaved priorities across p1, p2, and forbidden p3!
      const rows = [
        { id$: "k1", org_id: "acme", project_id: "p1", title: "p1-10", priority: 10 },
        { id$: "k2", org_id: "acme", project_id: "p2", title: "p2-15", priority: 15 },
        { id$: "k3", org_id: "acme", project_id: "p1", title: "p1-20-secret", priority: 20, classification: "secret" },
        { id$: "k4", org_id: "acme", project_id: "p1", title: "p1-25", priority: 25 },
        { id$: "k5", org_id: "acme", project_id: "p2", title: "p2-30", priority: 30 },
        { id$: "k6", org_id: "acme", project_id: "p3", title: "p3-05-denied", priority: 5 },
      ];
      for (const r of rows) {
        await saveAsync(si.entity("sa_kway_task").data$(r));
      }
      seeding = false;

      // Wrap DynamoDB client's `send` to record every command type during Alice's queries!
      const awsCommands: string[] = [];
      const origSend = client.send.bind(client);
      client.send = (cmd: any) => {
        awsCommands.push(cmd?.constructor?.name ?? "Unknown");
        return origSend(cmd);
      };

      const allVisible = await listAsync(si.entity("sa_kway_task"), {
        sort$: { priority: 1 },
      });
      const paged = await listAsync(si.entity("sa_kway_task"), {
        sort$: { priority: 1 },
        skip$: 1,
        limit$: 2,
      });

      // Verify `strictKeyedStore: true` refuses unplannable/non-standard queries with zero AWS calls!
      let strictRefused = false;
      if (fastPath) {
        const countBefore = awsCommands.length;
        try {
          await listAsync(si.entity("sa_kway_task"), { limit$: -1 });
        } catch (err) {
          if (err instanceof AccessDeniedError && err.code === "keyed_plan_refused") {
            strictRefused = awsCommands.length === countBefore;
          } else {
            throw err;
          }
        }
      }

      // Verify `Keys.required` refuses save missing `priority` on fastPath!
      let missingRequiredKeyDenied = false;
      if (fastPath) {
        try {
          await saveAsync(
            si.entity("sa_kway_task").data$({
              id$: "k_bad",
              org_id: "acme",
              project_id: "p1",
              title: "no-priority",
            }),
          );
        } catch (err) {
          if (err instanceof AccessDeniedError && err.code === "access_denied") {
            missingRequiredKeyDenied = true;
          } else {
            throw err;
          }
        }
      }

      return {
        allIds: allVisible.map((r) => String(r.id)),
        allSortedByPriority: [...allVisible]
          .sort((a, b) => Number(a.priority) - Number(b.priority))
          .map((r) => String(r.id)),
        pagedIds: paged.map((r) => String(r.id)),
        awsCommands,
        missingRequiredKeyDenied,
        strictRefused,
      };
    } finally {
      await client.send(new dynDeps.DeleteTableCommand({ TableName: "sa_kway_task" })).catch(() => {});
      await si.close();
    }
  };

  const plainOut = await runMode(false);
  const fastOut = await runMode(true);

  // Plain visible set (sorted by priority) is `["k1", "k2", "k4", "k5"]`!
  assert.deepEqual(plainOut.allSortedByPriority, ["k1", "k2", "k4", "k5"]);
  // Fast K-way GSI merge returns exact priority-sorted order AND exact slice `["k2", "k4"]`!
  assert.deepEqual(fastOut.allIds, ["k1", "k2", "k4", "k5"]);
  assert.deepEqual(fastOut.pagedIds, ["k2", "k4"]);
  assert.equal(fastOut.missingRequiredKeyDenied, true);
  assert.equal(fastOut.strictRefused, true);

  // STRICT ZERO-SCAN ASSERTION on `fastPath: true`!
  const fastScans = fastOut.awsCommands.filter((c) => c === "ScanCommand");
  const fastQueries = fastOut.awsCommands.filter((c) => c === "QueryCommand");
  assert.equal(
    fastScans.length,
    0,
    `fastPath: true MUST execute ZERO DynamoDB ScanCommands, got: ${JSON.stringify(fastOut.awsCommands)}`,
  );
  assert.ok(
    fastQueries.length >= 4,
    `expected >= 4 GSI QueryCommands (2 branches x 2 list calls), got: ${JSON.stringify(fastOut.awsCommands)}`,
  );
});
