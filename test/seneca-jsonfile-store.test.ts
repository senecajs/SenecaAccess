import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { loadSeneca4Base, runStoreConformanceSuite } from "./support/store-conformance.ts";

async function loadJsonFileStore(): Promise<unknown | null> {
  try {
    const mod = await import("seneca-jsonfile-store").catch(() =>
      import("@seneca/jsonfile-store" as string),
    );
    return mod.default ?? mod;
  } catch (err) {
    if (process.env["CI"] === "true") {
      throw err;
    }
    return null;
  }
}

test("Stage 8C: real Seneca 4 + @seneca/entity + @seneca/jsonfile-store (minimal-ability store) full conformance & fastPath parity", async (t) => {
  const base = await loadSeneca4Base();
  const JsonFileStore = await loadJsonFileStore();
  if (base === null || JsonFileStore === null) {
    t.skip("@seneca/jsonfile-store not installed in offline sandbox (enforced in CI)");
    return;
  }

  let folder = "";
  await runStoreConformanceSuite({
    mountStore: (seneca) => {
      folder = mkdtempSync(join(tmpdir(), "seneca-access-jsonfile-"));
      // `seneca-jsonfile-store@1.1.0` calls `seneca.util.deepextend` (replaced by `seneca.util.deep`
      // in `@seneca/jsonfile-store@2.0.0`). Alias in test setup when running on `seneca@3.37+`.
      if (typeof seneca.util?.deepextend !== "function" && typeof seneca.util?.deep === "function") {
        seneca.util.deepextend = seneca.util.deep;
      }
      seneca.use(JsonFileStore, { folder });
    },
    cleanup: () => {
      if (folder !== "") {
        rmSync(folder, { recursive: true, force: true });
        folder = "";
      }
    },
    // Intentionally omit `storeProfile` so SenecaAccess uses `MINIMAL_STORE_ABILITIES` (`[]`),
    // validating that any unmodified third-party Seneca store plugin works transparently via
    // `Condition.weaken` + plain post-check!
    accessOptions: {},
  });
});
