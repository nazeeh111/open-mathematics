#!/bin/sh
# Run from the problem directory or any directory with a fresh output path.
set -eu
root=$(CDPATH= cd "$(dirname "$0")" && pwd)
out=${1:-"$root/.verification/two-rows"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$root"
export ELAN_TOOLCHAIN="$(cat lean/lean-toolchain)"
export PYTHONDONTWRITEBYTECODE=1
lean --version
python3 check_two_rows.py
python3 two-row/checks/check.py --width 5 --reference boundary
python3 two-row/figures/sweep.py --check
base="$out/base"
if test -z "${GRID_BUILD:-}"; then
    LRAT=1 PARALLEL=1 PYTHON_ONLY=0 REPLAY=0 sh verify-grid.sh "$base"
else
    base=$(cd "$GRID_BUILD" && pwd)
fi
for name in $(awk '$1=="import" {print $2}' lean/GridHardnessAudit.lean); do
    test -s "$base/$name.olean"
done
for file in "$base"/*.lean; do
    cmp "$file" "lean/$(basename "$file")"
done
modules='PhysicalClassification HeightLanguage MorganChart MorganPorts MorganRays MorganRegions
MorganUsage MorganCases MorganTunnels MorganFailure AdaptiveTable UniformChart
ExplicitChart ChartWord ChartEquivalence TunnelDiagram ENWS ChartSyntax BoundaryParser
BoundaryTarget SubSheet Charges EdgeLengths OppositeArches EventOrder PackedAddress
RankDirection BoundaryAlignment PackedRules DiskCuts InputArithmetic DiskClock
SweepTiles DiskRegion Interpret CyclicCuts ClockRestriction Evaluator TimedRegion
EndRules SplitRules DiskWords EventLedger ReadTable OpenCap TrimTurns ReadArc
TileBalance ReadSplit WordEdits CapTrim PulseChain EditCap UpperTrim GroupMoves
ArcChanges VerticalSchedule PulseTrace SweepPath Weave SweepMovie PulseBanks StackSpace
OpenArms Reserve StackFront StackExtend MovingChain StackSpacing CloseCorners BendSite
InsertionZone EmptyBay ReversedStrip OpenCorners BendCopy BendFront RealizeMovie
CompassEvents StripBoundary PhysicalPair BoundarySums ArmWalk RankCharge Recut
StripSlots PairCalibration ArmTurns FormulaChart StripVisits ArmDirection PhysicalCharge
PlacedFold Circulate BitCompass WriteTable RootedOrder CompassSound BitDirections
PushRules RankTrack WordSound CapReader CrossSums ExteriorReader Road WordWrite
RoadBalance TwinRanks RoadSource ENWSTrace LargeInput RoadAngles TwinColumns RoadPoles
TwinHinges TwinLetters TwinSplit OpeningBridge VisibleReduction RoadSplice RoadIntervals
PeakReduction TransitRanks TransitSigns TransitHeight TransitReverse TransitBalance
CircuitRoad WallCircuit CircuitRoll PulseWork CircuitWork WeaveCompose OpenCircuit
WeaveBalance WeaveRotate PulseSlope MarkList PositiveSupport MarkShift CircuitSolution
ClipRoad NoTransit ClipWords OnlyTransit LoopClosure NestedClip Band CommonFace
ClaspContact ClaspRule RankDefect HiddenAngle ActiveSplit BalancedStarts ClippedAngles
ActiveClip ActiveCore FlatClip WindIndex SealedSection WindTurns PullCuts TransitArms
StillWind ShortenCore LimbBand LimbTrace WindLimb TransitForest BranchSums BranchCharge
TerminalBranch PortContact SinglePort PortRise TerminalRoof GateCharge GateRows GateSpan
WindRange OpenSpin FanCharge GateDensity RunLinks FanDoor PrefixBranch RankThreshold
GateFree GateZero GateFlow LateFan GateMiddle SealedShortcut LastVisit SiblingCharge
LeafSector PulseStairs SiblingEnds TipCore CoreSlope NearestTips CancelSection
ExactSupport TwigGap CancellationTest TipPair ReduceTwig VisitPaths OneArm TwigSide
RankEar VisitChoice LatestPeel BranchWalk OuterArm BranchWalls Excursion BranchEar
BranchChoice ExcursionChoice RepeatedSide BranchRepetition ParentRepetition SeparateRuns
SidePath ResidualCore SideLocus BlockSupport BlockActivity SideReduction SegmentProof
VisitInterior VisitTotals TerminalMask NearArm RimTrack SpanValue MaskBranch MaskEnds
RimVisit OuterDescent MaskTotals NearEar TwinVisit SpanVisit ArmPressure InsideCancel
NarrowBranch EndPath EndReturn ChainRange EitherArm HitPair PathChange PositiveEntry
NegativeEntry PairedGaps GapChain RimExposure DeepPressure LocalShift OpenSide
InsideTest RimContain LocalTrace SpanPressure ThirdMark VisitPressure PositiveCuts
WideExit CentralExit WiderBranch LiveChild OuterSide OuterReach NegativeReturn
InteriorProjection CentralPath CentralForest CentralDifference CentralMotion CutTree
RimShortcut CentralEnds FirstCut WindowCuts LastOrigin WindowSupport RunCoordinates
WindowCharge WindowPeel TwoRuns WindowRanks WindowContour WindowPrimitive WindowEnds
InnerArms PrimitiveMarks WindowAlternative EndpointSpin EndpointRows InteriorProbes
TwoCuts ProbeTest GroupCoordinate GroupVisits ReturnWords BandCore ReturnWalk BandClip
ReturnCuts BandRim ReturnTour BandEdge TourRotate BandEscape TourSigns TourSelection
TourObstruction CutSupport CutList CutSelection CutClosure CutArms CutRoute CutRoot
CutMatching CutObstruction CutSides CutConflict ReturnFactor SplitWalk SplitObstruction
IncidentCut BlockedRotation IncidentPair EnclosingStep FlatArms SurvivingPair FullAscent
FirstDivision FacingClose FacingDrop CommonRun RootRun NoCommon InteriorCuts MixedWindow
TurnBarrier MixedReturn TurnCriterion ExposedTurn ReverseSigns LowerBlock CutBlocks
InheritedCuts RetainedLeaf DivisionBlocks ReadSelection Chronological InternalOmission
BlockBounds BlockPartition BlockCharge TraceCancel TraceElements TraceMask TraceWords
TraceCuts TraceRotate TraceGaps TraceStrict RayChain ChainPairs ChainIntervals ChainOpen
Foldback ChainArms CleanCuts WallOrder GateObserve ParitySum Visits CapBalance InsideSum
WallParity GateTree GateParity GateLabels GateEvents BranchEvent FiniteCost
SeparatingCuts TwoBands CrossTravel CrossClear ChooseFlank VisitBracket EscapeEvent
MovedVisits SlotOrder ShiftLinks MinimumStack SliceWalls RaySlot NewSplit RayExchange
InwardGate TurnExchange ExitOrder AdjacentGates TurnLine OuterCut OutsideIn CloseEnd
ReverseWall ClearOrder PackedOrder ClassificationTwo BooleanCaps BooleanTwo
PaperCriterion OrientedSlice CapCell CapFill EndCell BalanceTape ChartRows CyclicChart
MeasuredScans MeasuredRows MeasuredDecision ExactVisits
ConsecutiveRanks TwoRows FlatChart ArticleExamples
RAMCode RAMRange RAMWidth RAMInput RAMSlice RAMRules RAMPasses RAMProgram
RAMBounded RAMCorrect RAMSteps RAMSchedule RAMCubic RAMSafety RAMExact MapClassification
LabelPositions LabelOrder GroupedInput
MapFrame FramePositions FramedMap WordPrograms FrameCode FrameCompiler FrameDichotomy'
mkdir "$out/additions"
for name in $modules KernelReplay; do
    cp "lean/$name.lean" "$out/additions/"
done
set -- $(awk '$1=="import" {print $2}' lean/GridHardnessAudit.lean)
cd "$out/additions"
export LEAN_PATH="$PWD:$base"
for name in $modules; do
    lean -j 1 -s 131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
# Exercise the actual Lean chart on both stack examples, cuts with a
# required orientation and malformed words before replaying the theorems.
printf '%s\n' 1110101111010 1000010000001 0100001 0000010001001 \
    0000011101 0000010100011101001 0000010111101010111101110010 \
    1000010100000101 '' 0 1 11 1111 |
    lean -j 1 -s 131072 -DwarningAsError=true --run "$root/lean/TwoRowCLI.lean" > decisions.txt
printf '%s\n' fold 'no fold' fold 'no fold' fold 'no fold' fold fold \
    'no fold' fold fold 'no fold' 'no fold' | cmp - decisions.txt
echo 'Checked the Lean executable on 13 inputs.'
# Test both array layouts on every short binary input, including the empty word.
python3 "$root/two-row/checks/compare_lean.py" --width 6
# Run the finite-word instruction trees as well. These examples cover
# invalid lengths, local rejection, one column, two columns and both
# verdicts on locally valid maps of width five.
python3 "$root/two-row/checks/compare_ram.py"
# Check the explicit label permutation and the complement in each direction.
python3 "$root/two-row/checks/compare_formats.py"
python3 "$root/two-row/checks/compare_frames.py"
lean -j 1 -s 131072 --run KernelReplay.lean "$@" $modules
