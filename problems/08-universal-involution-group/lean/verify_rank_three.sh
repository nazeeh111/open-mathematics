#!/bin/sh
# Replay all dependencies from source in an empty private build directory.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d "./.rank-three-check.XXXXXX")
cleanup() {
  # Directory removal can be restricted independently of proof checking.
  if ! rm -rf "$build" 2>/dev/null; then
    printf 'Temporary directory retained at %s\n' "$build" >&2
  fi
}
trap cleanup EXIT
compiler=${LEAN:-lean}
export LEAN_PATH="$PWD/${build#./}"
"$compiler" --version
for module in Universal Residual CayleyPaths CayleyRelators CayleyTableUpper CayleyTableModel \
  RankThreeData RankThreeLowerData RankThreeChecked RankThreeUpper RankThreeKernelModel \
  RankThreeExact RankThreeMarkCorrection AdjacentLoopRules TwistedPaths BalancedTrace \
  BalancedRelative BalancedCentralizer BalancedSwapVerified TripleCenterGuard AdjacentCentralizer OrbitProduct \
  FirstConjugatorTrace FirstConjugator FirstConjugatorGroup FirstConjugatorJacobi \
  FirstConjugatorP FirstConjugatorCoefficients ParityBlockData ParityBlockChecked \
  ParityBlock ParityBlockBridge
do
  "$compiler" -o "$build/$module.olean" "$module.lean"
done
"$compiler" RankThreeAudit.lean
