#!/bin/sh
set -eu
cd "$(dirname "$0")"
leanbin=${LEAN_BIN:-lean}
case "$("$leanbin" --version)" in
  *"version 4.19.0,"*) ;;
  *) echo 'This certificate is pinned to Lean 4.19.0.' >&2; exit 1;;
esac
dest=$(mktemp -d "$PWD/.replay.XXXXXX")
trap 'rm -rf -- "$dest"' EXIT
export LEAN_PATH="$dest"
(cd ../../lean && "$leanbin" -o "$dest/StateAvoidance.olean" StateAvoidance.lean)
for module in Automaton AutomatonWord AutomatonFin BitWitness BranchInterval GateAction Shelter Resolution; do
  "$leanbin" -o "$dest/$module.olean" "$module.lean"
done
"$leanbin" Acceptance.lean
echo 'Verified exact negation, concrete lower bound, and axiom guards.'
