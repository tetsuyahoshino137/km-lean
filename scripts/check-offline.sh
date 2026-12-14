#!/usr/bin/env bash
# Recompile against read-only external packages, with a new local Lean path.
set -euo pipefail
cd "$(dirname "$0")/.."
logdir="${KM_LOG_DIR:-logs}"
mkdir -p "$logdir" .lake
export KM_LOCAL_OLEAN_DIR
KM_LOCAL_OLEAN_DIR="$(mktemp -d .lake/km-build.XXXXXX)"
echo "Isolated output: $KM_LOCAL_OLEAN_DIR"
python3 scripts/check_sources.py "$@" | tee "$logdir/sources.log"
bash scripts/lean-offline.sh --version | tee "$logdir/lean-version.log"
grep -Eq '^Lean \(version 4\.24\.0([, )]|$)' "$logdir/lean-version.log"
python3 scripts/build_order.py KM.Nested.Main > "$logdir/main-order.log"
python3 scripts/build_order.py > "$logdir/build-order.log"
python3 - "$logdir" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
main = (p/"main-order.log").read_text().splitlines()
full = (p/"build-order.log").read_text().splitlines()
if main != full[:len(main)] or main[-1] != "KM.Nested.Main":
    raise SystemExit("Expected a standalone build of Main before importing the remaining results")
PY
while IFS= read -r module; do
  echo "Building $module"
  bash scripts/lean-offline.sh --build "${module//.//}.lean"
  if [ "$module" = KM.Nested.Main ]; then echo "PASS standalone Theorem 1"; fi
done < "$logdir/build-order.log" 2>&1 | tee "$logdir/modules.log"
for file in checks/*.lean Audit.lean; do
  name="${file##*/}"
  if ! bash scripts/lean-offline.sh "$file" > "$logdir/${name%.lean}.log" 2>&1; then
    tail -60 "$logdir/${name%.lean}.log" >&2
    exit 1
  fi
  echo "PASS $file"
done
python3 scripts/check_axioms.py "$logdir/Audit.log"
echo "ALL CHECKS PASSED"
