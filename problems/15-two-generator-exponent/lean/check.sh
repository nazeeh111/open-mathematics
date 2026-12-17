#!/bin/sh
# Rebuild the project modules for all five statement checks in a
# fresh output directory. The auxiliary native programs are never invoked.
set -eu
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
  exec lake env sh "$PWD/check.sh" --configured
fi
if [ "$#" -ne 1 ] || [ "$1" != --configured ]; then
  echo "usage: ./check.sh [--configured]" >&2
  exit 2
fi
compiler=${LEAN_BIN:-lean}
version=$("$compiler" --version)
printf '%s\n' "$version"
case "$version" in
  *"version 4.19.0,"*) ;;
  *) echo 'Lean 4.19.0 is required.' >&2; exit 1 ;;
esac
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check.XXXXXXXX")
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for module in AffineRank BitColumns MaskVerifier QuotientCriterion \
              OrbitPairParity PlaneReduction PolarForm PathLifts \
              MaskSoundness CertificateData PrintedTable Fivefold CertificateReplay \
              ExponentObstruction Counterexample PairMaximum MinimalExponent ShortPowers
do
  printf 'Checking %s\n' "$module"
  "$compiler" -j1 -DmaxHeartbeats=1000000 -DwarningAsError=true \
    -o "$out/$module.olean" "$module.lean"
done
echo "Checking Acceptance"
"$compiler" -j1 -DmaxHeartbeats=1000000 -DwarningAsError=true \
  -o "$out/Acceptance.olean" Acceptance.lean > "$out/axioms.txt" || { cat "$out/axioms.txt"; exit 1; }
cat "$out/axioms.txt"
# Replay checks the theorem kinds and the set of allowed axioms directly.
if ! "$compiler" -j1 -DwarningAsError=true --run Replay.lean 2>"$out/replay.err"
then
  cat "$out/replay.err" >&2
  exit 1
fi
if [ -s "$out/replay.err" ]
then
  cat "$out/replay.err" >&2
  exit 1
fi
echo "All checks passed"
