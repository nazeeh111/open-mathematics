#!/bin/sh
# Standalone Lean verification over Std. Start in an empty object directory.
set -eu
cd "$(dirname "$0")"
version=$(lean --version)
echo "$version"
case "$version" in
  'Lean (version 4.19.0,'*) ;;
  *) echo "Use the pinned Lean 4.19.0 toolchain." >&2; exit 1 ;;
esac
case "$#" in
  0) ;;
  1) if [ "$1" != paired ]; then echo "Usage: sh check-index.sh [paired]" >&2; exit 1; fi ;;
  *) echo "Usage: sh check-index.sh [paired]" >&2; exit 1 ;;
esac
out=$(mktemp -d "${TMPDIR:-/tmp}/formula-avoidance.XXXXXXXX")
mkdir "$out/Checks"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out"
echo "Object directory $out"
check() {
  echo "Checking $1"
  lean -j1 -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
for module in \
  FormulaAvoidability MorphicLimit FactorCover DescentInterface \
  MarkedDescent MarkedCuts WindowTable Profile SourceCuts BinaryCuts MarkedRows \
  Aligned GroundTape BitBoard BoardData Piece Answers Guard Carrier CompileRows \
  Trials Realizations Branch Chart SourceReplies BinaryReplies Fast Eligible \
  MinimalOccurrence Initial Alphabet Packed Compress Catalog FamilyData \
  SourceOptions BinaryOptions Machines Blocks Controls MaskFilter ExactBlocks Guided
do
  check "$module"
done
for module in Checks/Source*.lean Checks/Binary*.lean
do
  check "${module%.lean}"
done
for module in VerifySource VerifyBinary IndexTwo AcceptanceIndex
do
  check "$module"
done
echo "Replaying certificates and theorem bodies"
lean -j1 -DwarningAsError=true --run AuditIndex.lean "$@" AcceptanceIndex \
    FormulaAvoidability.firstCandidate_avoids \
    FormulaAvoidability.binary_formula_avoidable \
    FormulaAvoidability.unary_unavoidable \
    FormulaAvoidability.ochem_rosenfeld_index_two

