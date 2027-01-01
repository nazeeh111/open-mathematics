#!/bin/sh
set -eu
cd "$(dirname "$0")"
bin=${LEAN_BIN:-lean}
case "$("$bin" --version)" in
  *"version 4.19.0,"*) ;;
  *) echo 'Use Lean 4.19.0.' >&2; exit 1;;
esac
out=$(mktemp -d "$PWD/.replay.XXXXXXXX")
trap 'rm -f "$out"/*.olean "$out"/actual "$out"/certificates.json; rmdir "$out" 2>/dev/null || :' EXIT
export LEAN_PATH="$out"
(cd ../../lean && "$bin" -o "$out/StateAvoidance.olean" StateAvoidance.lean)
(cd ../ramp
for m in Tape Intervals Machine Lower Structure Witness; do
  "$bin" -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done)
for m in Channel Barrier Relay Mixed Connectivity Alternative Sizes; do
  "$bin" -DwarningAsError=true -o "$out/$m.olean" "$m.lean" >> "$out/actual"
done
cat "$out/actual"
diff -u axioms.txt "$out/actual"
python3 -IB check.py > "$out/certificates.json"
diff -u certificates.json "$out/certificates.json"
echo "Both word choices and the table checks passed."
