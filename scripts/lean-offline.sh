#!/usr/bin/env bash
# Use only the already installed compiler, external package caches, and this project's build output.
set -eu
cd "$(dirname "$0")/.."
compiler="${KM_LEAN_BIN:-lean}"
for local_compiler in .tools/lean-*/bin/lean; do
  if [ -x "$local_compiler" ] && [ -z "${KM_LEAN_BIN:-}" ]; then
    compiler="$local_compiler"
    break
  fi
done
build_dir="${KM_LOCAL_OLEAN_DIR:-.lake/build/lib/lean}"
export LEAN_PATH="$build_dir"
for lib in .lake/packages/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
if [ "${1:-}" = "--build" ]; then
  shift
  src="$1"
  shift
  output="$build_dir/${src%.lean}.olean"
  mkdir -p "$(dirname "$output")"
  exec "$compiler" -o "$output" "$@" "$src"
fi
exec "$compiler" "$@"
