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
for m in Counting Cuts Rate; do
  "$bin" -DwarningAsError=true -o "$out/$m.olean" "$m.lean" >> "$out/actual"
done
cat "$out/actual"
diff -u axioms.txt "$out/actual"
python3 -IB check.py > "$out/certificates.json"
diff -u certificates.json "$out/certificates.json"
echo "The count across cuts and the two-row replays passed."
