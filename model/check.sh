#!/usr/bin/env bash
# Verification script for the SenecaAccess Aontu permission map and diagrams.
# Usage: ./model/check.sh  (or set AONTU=/path/to/aontu)
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
AONTU="${AONTU:-aontu}"

step=0
ok() {
  step=$((step + 1))
  printf "%2d. PASS: %s\n" "$step" "$1"
}

fail() {
  printf "FAIL: %s\n" "$1" >&2
  exit 1
}

expect_fail_code() {
  local label="$1"
  local expected_code="$2"
  shift 2
  local out rc
  set +e
  out="$("$@" 2>&1)"
  rc=$?
  set -e
  if [ "$rc" -eq 0 ]; then
    fail "$label (expected non-zero exit, got 0)"
  fi
  if ! printf "%s" "$out" | grep -q "$expected_code"; then
    printf "%s\n" "$out" >&2
    fail "$label (expected output to contain '$expected_code')"
  fi
  ok "$label ($expected_code)"
}

cd "$DIR"

# 1. Evaluate the unified model cleanly to JSON.
"$AONTU" system.aontu > /dev/null
ok "system.aontu evaluates cleanly to JSON"

# 2. Verify all declared relations, acyclicity, and inverses.
rel_out="$("$AONTU" relations system.aontu)"
printf "%s" "$rel_out" | grep -q "verdict: pass" || fail "relations verdict was not pass"
ok "aontu relations passes all relate(), acyclic(), and inverse() checks"

# 3. Positive reachability: Alice reaches acmeEditor and acme via team eng.
"$AONTU" reaches '$.actors.alice' '$.actors.acmeEditor' --relation memberships system.aontu | grep -q "verdict: reaches"
ok "alice reaches acmeEditor via memberships"

"$AONTU" reaches '$.actors.alice' '$.actors.acme' --relation memberships system.aontu | grep -q "verdict: reaches"
ok "alice reaches acme via memberships"

# 4. Negative reachability: tenant isolation (Alice cannot reach Initech; Bob cannot reach Acme).
expect_fail_code "alice cannot reach initech (tenant isolation)" "verdict: unreachable" \
  "$AONTU" reaches '$.actors.alice' '$.actors.initech' --relation memberships system.aontu

expect_fail_code "bob cannot reach acme (tenant isolation)" "verdict: unreachable" \
  "$AONTU" reaches '$.actors.bob' '$.actors.acme' --relation memberships system.aontu

# 5. Pipeline reachability: inwardGuard reaches plainCheckFilter and saveHelperStamp.
"$AONTU" reaches '$.pipeline.stages.inwardGuard' '$.pipeline.stages.plainCheckFilter' --relation next system.aontu | grep -q "verdict: reaches"
ok "pipeline inwardGuard reaches plainCheckFilter"

"$AONTU" reaches '$.pipeline.stages.inwardGuard' '$.pipeline.stages.saveHelperStamp' --relation next system.aontu | grep -q "verdict: reaches"
ok "pipeline inwardGuard reaches saveHelperStamp"

# 6. Query and provenance checks (model get & model why).
"$AONTU" model get '$.plugin.loadRefusalContract' system.aontu | grep -q '"return_null"'
ok "model get reads pinned loadRefusalContract = return_null"

"$AONTU" model why '$.plugin.reservedSpecialFieldPrefix' system.aontu | grep -q '"_sa_"'
ok "model why traces reservedSpecialFieldPrefix provenance"

# 7. Agent-emitted JSON candidate vetting (aontu vet --at).
"$AONTU" vet --at '$.spec.Kind' vocab.aontu proposals/good-kind.json | grep -q "verdict: valid"
ok "aontu vet admits valid carried Kind JSON candidate"

expect_fail_code "aontu vet refuses plain Kind claiming ownsEntities/fillsUser" "verdict: invalid" \
  "$AONTU" vet --at '$.spec.Kind' vocab.aontu proposals/bad-kind.json

# 8. Canonical hash and pinned design-review diagrams (--check gates drift).
"$AONTU" hash system.aontu | grep -q '^aon1-'
ok "aontu hash produces canonical aon1- digest"

"$AONTU" view doc --depth 1 --as svg --out diagrams/model-tree.svg --check system.aontu
ok "pinned diagram diagrams/model-tree.svg matches system.aontu"

"$AONTU" view --views '$.views' --check views.aontu
ok "all 15 declared diagrams in views.aontu match committed outputs"

# 9. Canonical formatting and strict style lint across all model files.
"$AONTU" fmt --check vocab.aontu architecture.aontu tracker.aontu system.aontu views.aontu
ok "aontu fmt --check passes on all model files"

"$AONTU" fmt --lint --strict vocab.aontu architecture.aontu tracker.aontu system.aontu views.aontu
ok "aontu fmt --lint --strict passes with zero style findings"

# 10. Negative proposals — prove invariants are actively enforced.
expect_fail_code "proposal cycle-membership refused by acyclic()" "relation_cycle" \
  "$AONTU" --include-root . proposals/cycle-membership.aontu

expect_fail_code "proposal star-actor-id refused by neq(*)" "constraint" \
  "$AONTU" --include-root . proposals/star-actor-id.aontu

expect_fail_code "proposal bound-tries-to-grant refused by restrictsOnly: true" "scalar_value" \
  "$AONTU" --include-root . proposals/bound-tries-to-grant.aontu

expect_fail_code "proposal dangling-policy-ref refused by relate()" "rel_unresolved" \
  "$AONTU" --include-root . proposals/dangling-policy-ref.aontu

expect_fail_code "proposal custom-adapter-forbidden refused by seneca_plugin pin" "scalar_value" \
  "$AONTU" --include-root . proposals/custom-adapter-forbidden.aontu

expect_fail_code "proposal opt-without-plain-fallback refused by plainFallback: true" "scalar_value" \
  "$AONTU" --include-root . proposals/opt-without-plain-fallback.aontu

expect_fail_code "proposal missing-inverse-member refused by inverse(members)" "verdict: fail" \
  "$AONTU" relations --include-root . proposals/missing-inverse-member.aontu

expect_fail_code "proposal ownership-field-missing-id-suffix refused by %EntityRefField" "constraint" \
  "$AONTU" --include-root . proposals/ownership-field-missing-id-suffix.aontu

# 11. Verify every Lean theorem cited in the model exists in ../spec/SenecaAccess/.
"$AONTU" system.aontu | python3 -c '
import glob, json, os, re, sys
doc = json.load(sys.stdin)
spec_dir = sys.argv[1]
lean_text = "\n".join(
    open(p, encoding="utf-8").read()
    for p in glob.glob(os.path.join(spec_dir, "**", "*.lean"), recursive=True)
)
cited = []
for opt_name, opt in doc.get("optimisations", {}).items():
    for k, thm in opt.get("theorems", {}).items():
        cited.append((f"optimisations.{opt_name}.theorems.{k}", thm))
for sf_name, sf in doc.get("specialFields", {}).items():
    if "theorem" in sf:
        cited.append((f"specialFields.{sf_name}.theorem", sf["theorem"]))
missing = []
for loc, thm in cited:
    short = thm.split(".")[-1]
    if not re.search(rf"\b(theorem|lemma|def)\s+(?:\S+\.)?{re.escape(short)}\b", lean_text):
        missing.append(f"{loc} -> {thm}")
if missing:
    print("Missing Lean theorems:\n  " + "\n  ".join(missing), file=sys.stderr)
    sys.exit(1)
' "$DIR/../spec/SenecaAccess"
ok "all cited Lean theorems exist in spec/SenecaAccess/"

# 12. Verify generated TypeScript contracts under ../src/gen match model/gen/all.aontu byte-for-byte.
if [ -d "$DIR/../src/gen" ]; then
  "$AONTU" render --check --include-root . gen/all.aontu "$DIR/../src/gen"
  ok "aontu render --check passes on src/gen/ TypeScript contracts"
fi

# 13. Verify generated optimisation compliance docs under ../docs match model/gen/gen-docs.aontu.
if [ -d "$DIR/../docs" ]; then
  "$AONTU" render --check --include-root . gen/gen-docs.aontu "$DIR/../docs"
  ok "aontu render --check passes on docs/ optimisation compliance docs"
fi

printf "\nAll %d checks passed.\n" "$step"
