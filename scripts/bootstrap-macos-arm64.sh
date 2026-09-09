#!/usr/bin/env bash
set -euo pipefail
task_project_dir="$(cd "$(dirname "$0")/.." && pwd)"
cd "$task_project_dir"
[[ "$(uname -sm)" = "Darwin arm64" ]] || { echo 'This helper is for macOS arm64.'; exit 1; }
mkdir -p .tools logs
task_archive=.tools/lean-4.24.0-darwin_aarch64.tar.zst
if [[ ! -x .tools/lean-4.24.0-darwin_aarch64/bin/lean ]]; then
  curl -fL --retry 3 -o "$task_archive" \
    https://github.com/leanprover/lean4/releases/download/v4.24.0/lean-4.24.0-darwin_aarch64.tar.zst
  echo "17ee554702c199fc03f37b1c3708245671c93f5d932dcff55a03fa6cdb5e5adf  $task_archive" | shasum -a 256 -c -
  tar --zstd -xf "$task_archive" -C .tools
fi
export PATH="$task_project_dir/.tools/lean-4.24.0-darwin_aarch64/bin:$PATH"
export MATHLIB_CACHE_DIR="$task_project_dir/.cache/mathlib"
lake exe cache get 2>&1 | tee logs/cache-get.log
