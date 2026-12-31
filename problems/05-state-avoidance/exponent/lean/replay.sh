#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean_bin=${LEAN_BIN:-lean}
case "$("$lean_bin" --version)" in
  *"version 4.19.0,"*) ;;
  *) echo 'Use the Lean 4.19.0 executable.' >&2; exit 1;;
esac
# Each dependency is compiled from source before any consumer runs.
build="$PWD/.build"
mkdir -p "$build"
export LEAN_PATH="$build"
(cd ../../lean && "$lean_bin" -o "$build/StateAvoidance.olean" StateAvoidance.lean)
for m in Progress Counts Discrepancy Frame Gates Contraction Cycles Weighted Interleaved Sparse Selector; do
  "$lean_bin" -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
done
"$lean_bin" -DwarningAsError=true Acceptance.lean > "$build/out"
cat "$build/out"
diff -u axioms.txt "$build/out"
