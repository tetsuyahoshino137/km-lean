#!/usr/bin/env bash
# Run after fetching the pinned Mathlib cache with "lake exe cache get".
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs

python3 scripts/check_sources.py | tee logs/sources.log

lake env lean --version | tee logs/lean-version.log
grep -Eq '^Lean \(version 4\.24\.0([, )]|$)' logs/lean-version.log || {
  echo "Expected Lean 4.24.0 from lean-toolchain" >&2
  exit 1
}
python3 - <<'PY' | tee logs/package-revisions.log
import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
for package in manifest["packages"]:
    directory = Path(manifest["packagesDir"]) / package["name"]
    actual = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
    if actual != package["rev"]:
        raise SystemExit(f"{directory}: expected {package['rev']}, found {actual}")
    print(f"{package['name']} {actual}")
PY

# Check the imported Mathlib umbrella and its dependencies before rebuilding local code.
if ! lake --no-build build @mathlib/+Mathlib:olean > logs/mathlib-cache.log 2>&1; then
  tail -n 30 logs/mathlib-cache.log >&2
  echo "Fetch the prebuilt Mathlib cache with: lake exe cache get" >&2
  exit 1
fi

run_logged() {
  local logfile=$1
  shift
  if ! "$@" > "$logfile" 2>&1; then
    tail -n 60 "$logfile" >&2
    return 1
  fi
  echo "PASS $* ($logfile)"
}

# Start with empty local build products and retain the dependency cache.
run_logged logs/clean.log lake clean km_verification
python3 scripts/build_order.py > logs/build-order.log
: > logs/modules.log
while IFS= read -r module; do
  echo "Building $module"
  if ! lake build "+$module" >> logs/modules.log 2>&1; then
    tail -n 60 logs/modules.log >&2
    exit 1
  fi
done < logs/build-order.log
run_logged logs/default-build.log lake build
run_logged logs/fixed-point-build.log lake build FixedPointTheorems

for file in checks/*.lean; do
  name=${file##*/}
  run_logged "logs/${name%.lean}.log" lake env lean "$file"
done
run_logged logs/axiom-route-audit.log lake env lean Audit.lean
grep -E 'AUDIT PASSED|depends on axioms' logs/axiom-route-audit.log

python3 - <<'PY'
from pathlib import Path
import re

report = Path("logs/axiom-route-audit.log").read_text()
expected = {"propext", "Classical.choice", "Quot.sound"}
roots = [
    "mainTheoremStatement_proved",
    "nullStatement_proved",
    "finiteRobustDistributionUniqueStatement_proved",
    "robustDistributionUniqueStatement_proved",
    "robustMixedProfileUniqueStatement_proved",
]
for root in roots:
    pattern = rf"'KM\.V3\.{root}' depends on axioms:\s*\[([^\]]*)\]"
    found = re.search(pattern, report)
    if not found or {name.strip() for name in found.group(1).split(",")} != expected:
        raise SystemExit(f"Unexpected or missing axiom list for KM.V3.{root}")
print("FINAL AXIOMS PASSED for the five final declarations.")
PY
echo "ALL CHECKS PASSED"
