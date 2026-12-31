#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean_bin=${LEAN_BIN:-lean}
case "$("$lean_bin" --version)" in
  *"version 4.19.0,"*) ;;
  *) echo 'Use Lean 4.19.0.' >&2; exit 1;;
esac
build="$PWD/.build"
mkdir -p "$build"
export LEAN_PATH="$build"
(cd ../../lean && "$lean_bin" -o "$build/StateAvoidance.olean" StateAvoidance.lean)
for m in Tape Intervals Machine Lower Structure Witness EveryOrder Density; do
  "$lean_bin" -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
done
"$lean_bin" -DwarningAsError=true Acceptance.lean > "$build/actual"
cat "$build/actual"
diff -u axioms.txt "$build/actual"
python3 -IB check.py > "$build/certificates.json"
diff -u certificates.json "$build/certificates.json"
echo "The Lean dependency reports and all finite certificates match."
