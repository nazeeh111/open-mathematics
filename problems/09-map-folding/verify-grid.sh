#!/bin/sh
# Run from any directory. All compilation products stay under the output path.
set -eu
root=$(CDPATH= cd "$(dirname "$0")" && pwd)
out=${1:-"$root/.verification"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$root"
export PYTHONDONTWRITEBYTECODE=1
tex="$root/grid-hardness.tex"
if ! test -f "$tex"; then tex="$root/../grid-hardness.tex"; fi
python3 reduction/verify.py --tex "$tex"
python3 reduction/audit_print.py --tex "$tex"
python3 reduction/promises.py
python3 reduction/projection.py --tex "$tex"
python3 reduction/corners.py --tex "$tex"
python3 reduction/check_proofs.py --emit "$out/.proofs"
python3 reduction/corner_proofs.py --emit "$out/.proofs"
if test -f changing_page.py; then
    python3 reduction/fixtures.py --emit "$out/.proofs" --original
else
    python3 reduction/fixtures.py --emit "$out/.proofs"
fi
if test "${EXTENDED:-0}" = 1; then
    python3 reduction/joint.py
    python3 reduction/markers.py
    python3 reduction/ends.py
    python3 reduction/minimal.py
    python3 reduction/routing.py
    python3 reduction/repetition.py
    python3 reduction/switches.py
    python3 reduction/stress.py
fi
if test "${PYTHON_ONLY:-0}" = 1; then exit 0; fi

if test -f lean/lean-toolchain && test -z "${ELAN_TOOLCHAIN:-}"; then
    ELAN_TOOLCHAIN=$(cat lean/lean-toolchain)
    export ELAN_TOOLCHAIN
fi
lean --version
common='MapFolding OrderProof GridWindows OrderTactic PhysicalGrid Serialized WordCheck OrderForest'
foundation='BasicWindows StampTemplates StampBanks StampLinks Decode StampCombine
StampReduction WindowViews Transmission Ports Endpoints PositiveWindows SlotKeys
ScaleSlots SlotCut Assemble Frame FrameReadout FrameSuite FrameNumbers'
arguments='JointFormula JointMerge SparseNames ProgramEncoding StampCoordinates EncodeForward EncodeBackward
Switch SwitchOrder SwitchDecode SwitchSettings Selection Catalogue
Terminals SlotCross Turns Construct FrameLayout FrameTransport FrameMoves
FrameEnds FramePaths FrameBoundary ColumnLengths Addresses PieceEdges HingeCoords
Neighbors GridSegments TurnLabels SwitchLabels SelectedGrid StaticEquivalence RowExtension RectangleLink Located PhysicalSites OneHinge
UniversalOrder MarkerWalk MarkerSheet MarkerCovers EndWitness Insertion ToThreeSAT
BoundedCode BoundedOps BoundedSearch FormulaTape BoundedIncidence BoundedPlacement
BoundedDirection NumericWitness UniformVerifier Tabulated'
certificates='CornerProofs TransferEast TransferWest PastFixtures NegativeExample'
finite='SlotPairs FrameChecks'
example='PositiveExample'
synthesis='Projection GridReduction SeamOrder SeamImage Truth ThreeRowReduction InputReduction AssignmentImage HeightReduction FixedSeams LabelProjection
UniformReduction Classification CornerOrders
BitRead BitNames BitParsing BitSyntax BitFormula BitRanks BitLanguage BitParser BitComplexity
ClausePrograms CompileClauses ClockedMachine RunAssignment TableauSteps TableauProgram
MachineBlocks MachineScans MachineTracks MachineRegisters MachineBounds
MachineControl MachineTransfer MachineValues MachineTerms MachineAccumulator
MachineSums MachineArithmetic MachineCoding MachineWitness MachineVerifier
MachineWriting PrinterState PrinterLoop MachineChain MachineTransducer
MachineCompleteness
PinnedWords PinnedForcing PinnedDecode PinnedRanks PinnedSpans
PinnedSolution PinnedCuts PinnedGrid LengthTableau InputPorts
LengthList TableAccess PinCorrection PinPrinter
CutMinimum PieceParity HingeParity GridParity PinFamily RowWeight'
modules="$common $foundation $arguments $certificates $finite $example $synthesis"
for m in $modules CheckGuardLRAT CompileCases VerifyWitness ExportSAT CompileGrid GridHardnessAudit KernelReplay; do
    cp "lean/$m.lean" "$out/"
done
cd "$out"
export LEAN_PATH="$out"
if test "${LRAT:-0}" = 1; then
    # Optional second replay using the Lean standard library.
    lean -c CheckGuardLRAT.c CheckGuardLRAT.lean
    if test "$(uname -s)" = Darwin; then
        leanc -O3 -Wl,-no_data_const CheckGuardLRAT.c -o check_lrat
    else
        leanc -O3 CheckGuardLRAT.c -o check_lrat
    fi
    for cnf in .proofs/*.cnf; do
        ./check_lrat "$cnf" "${cnf%.cnf}.lrat"
    done
fi
check_modules() {
    for mod in $1; do
        printf '%s Checking %s\n' "$(date -u '+%FT%TZ')" "$mod"
        lean -j 1 -s 131072 -o "$mod.olean" "$mod.lean" || return 1
    done
}

check_modules "$common"
if test "${PARALLEL:-0}" = 1; then
    # Each stream writes a disjoint set of modules. Wait for every stream.
    check_modules "$example" & first=$!
    check_modules "$certificates" & second=$!
    failed=0
    if check_modules "$foundation"; then
        check_modules "$finite" & third=$!
        check_modules "$arguments" || failed=1
        wait "$third" || failed=1
    else
        failed=1
    fi
    wait "$first" || failed=1
    wait "$second" || failed=1
    test "$failed" = 0 || exit 1
else
    check_modules "$foundation $arguments $certificates $finite $example"
fi
check_modules "$synthesis"
lean -j 1 -s 131072 --run CompileCases.lean > emitted.txt
python3 "$root/reduction/check_compiler.py" emitted.txt "$out"
lean -j 1 -s 131072 --run VerifyWitness.lean < fold.txt
if lean -j 1 -s 131072 --run VerifyWitness.lean < nofold.txt > refused.txt; then
    echo "The transferred witness should have failed." >&2
    exit 1
else
    test "$?" = 1
    grep -Fx "invalid stack" refused.txt
fi
python3 "$root/reduction/check_export.py" --words > word-list.txt
lean -j 1 -s 131072 --run ExportSAT.lean batch < word-list.txt > exports.cnf
python3 "$root/reduction/check_export.py" exports.cnf
python3 "$root/reduction/check_grid.py" --triples > triples.txt
lean -j 1 -s 131072 --run CompileGrid.lean < triples.txt > grids.txt
python3 "$root/reduction/check_grid.py" grids.txt
python3 "$root/reduction/check_grid.py" --bits > bit-queries.txt
lean -j 1 -s 131072 --run CompileGrid.lean bits < bit-queries.txt > bit-grids.txt
python3 "$root/reduction/check_grid.py" --check-bits bit-grids.txt grids.txt
lean -j 1 -s 131072 GridHardnessAudit.lean > axioms.txt
cat axioms.txt
python3 "$root/reduction/check_axioms.py" GridHardnessAudit.lean axioms.txt
cmp "$root/lean/GridHardnessAxioms.txt" axioms.txt
# Audit every project theorem. REPLAY also resubmits the declarations
# to a kernel environment that has no prior imports of our modules.
set -- $(awk '$1 == "import" {print $2}' GridHardnessAudit.lean)
if test "${REPLAY:-0}" != 1; then set -- audit "$@"; fi
lean -j 1 -s 131072 --run KernelReplay.lean "$@"
