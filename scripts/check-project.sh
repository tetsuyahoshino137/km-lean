#!/usr/bin/env bash
# Rebuilds the project from an empty state and checks it.
# Fetch the compiled Mathlib first with "lake exe cache get".
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs
logs=$(mktemp -d logs/run.XXXXXXXX)
echo "The output of each step is in $logs"

# run NAME COMMAND...: writes the output to NAME.log and shows its end if the command fails
run() {
  local log=$logs/$1.log
  shift
  if "$@" > "$log" 2>&1; then
    echo "PASS  $*"
  else
    tail -n 60 "$log" >&2
    echo "FAIL  $*  (see $log)" >&2
    exit 1
  fi
}

run mathlib lake --no-build build @mathlib/+Mathlib:olean
run sources python3 scripts/check_sources.py
run lean-version lake env lean --version
grep -Eq '^Lean \(version 4\.24\.0[,)]' "$logs/lean-version.log"
run clean lake clean km_verification
run build lake build
run build-fixed-point-theorems lake build FixedPointTheorems
for file in checks/*.lean; do
  run "$(basename "$file" .lean)" lake env lean "$file"
done

echo
cat "$logs/sources.log"
sed -n 's/^[2-6]\. /AUDIT  &/p' "$logs/Audit.log"
grep -q 'ALL CHECKS PASSED' "$logs/Audit.log"
echo "ALL CHECKS PASSED"
