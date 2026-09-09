#!/usr/bin/env bash
set -euo pipefail
task_project_dir="$(cd "$(dirname "$0")/.." && pwd)"
cd "$task_project_dir"
task_lean_bin="$task_project_dir/.tools/lean-4.24.0-darwin_aarch64/bin"
if [[ -x "$task_lean_bin/lake" ]]; then
  export PATH="$task_lean_bin:$PATH"
fi
export MATHLIB_CACHE_DIR="$task_project_dir/.cache/mathlib"
mkdir -p logs
lake env lean --version | tee logs/lean-version.log
lake build KM 2>&1 | tee logs/build.log
lake env lean Audit.lean 2>&1 | tee logs/axiom-and-assumption-audit.log
lake env lean checks/MainProofIndependentAudit.lean 2>&1 | tee logs/main-proof-independent-audit.log
