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
modules='PhysicalClassification HeightLanguage MorganChart MorganPorts MorganRays MorganRegions MorganUsage MorganCases MorganTunnels MorganFailure AdaptiveTable UniformChart ExplicitChart ChartWord ChartEquivalence TunnelDiagram ENWS ChartSyntax BoundaryParser BoundaryTarget SubSheet Charges EdgeLengths OppositeArches EventOrder PackedAddress RankDirection BoundaryAlignment PackedRules DiskCuts InputArithmetic DiskClock SweepTiles DiskRegion Interpret CyclicCuts ClockRestriction Evaluator TimedRegion EndRules SplitRules DiskWords EventLedger ReadTable OpenCap TrimTurns ReadArc TileBalance ReadSplit WordEdits CapTrim PulseChain EditCap UpperTrim GroupMoves ArcChanges VerticalSchedule PulseTrace SweepPath Weave SweepMovie PulseBanks StackSpace OpenArms Reserve StackFront StackExtend MovingChain StackSpacing CloseCorners BendSite InsertionZone EmptyBay ReversedStrip OpenCorners BendCopy BendFront RealizeMovie CompassEvents StripBoundary PhysicalPair BoundarySums ArmWalk RankCharge Recut StripSlots PairCalibration ArmTurns FormulaChart StripVisits ArmDirection PhysicalCharge PlacedFold Circulate BitCompass WriteTable RootedOrder CompassSound BitDirections PushRules RankTrack WordSound CapReader CrossSums ExteriorReader Road WordWrite RoadBalance TwinRanks RoadSource ENWSTrace LargeInput RoadAngles TwinColumns RoadPoles TwinHinges TwinLetters TwinSplit OpeningBridge VisibleReduction RoadSplice RoadIntervals PeakReduction TransitRanks TransitSigns TransitHeight TransitReverse TransitBalance CircuitRoad WallCircuit CircuitRoll PulseWork CircuitWork WeaveCompose OpenCircuit WeaveBalance WeaveRotate PulseSlope MarkList PositiveSupport MarkShift CircuitSolution ClipRoad NoTransit ClipWords OnlyTransit LoopClosure NestedClip Band CommonFace ClaspContact ClaspRule RankDefect HiddenAngle ActiveSplit BalancedStarts ClippedAngles ActiveClip ActiveCore FlatClip WindIndex SealedSection WindTurns PullCuts TransitArms StillWind ShortenCore LimbBand LimbTrace WindLimb TransitForest BranchSums BranchCharge TerminalBranch PortContact SinglePort PortRise TerminalRoof GateCharge GateRows GateSpan WindRange OpenSpin FanCharge GateDensity RunLinks FanDoor PrefixBranch RankThreshold GateFree GateZero GateFlow LateFan GateMiddle SealedShortcut LastVisit SiblingCharge LeafSector PulseStairs SiblingEnds TipCore CoreSlope NearestTips CancelSection ExactSupport TwigGap CancellationTest TipPair ReduceTwig VisitPaths OneArm TwigSide RankEar VisitChoice LatestPeel BranchWalk OuterArm BranchWalls Excursion BranchEar BranchChoice ExcursionChoice RepeatedSide BranchRepetition ParentRepetition SeparateRuns SidePath ResidualCore SideLocus BlockSupport BlockActivity SideReduction SegmentProof VisitInterior VisitTotals TerminalMask NearArm RimTrack SpanValue MaskBranch MaskEnds RimVisit OuterDescent MaskTotals NearEar TwinVisit SpanVisit ArmPressure InsideCancel NarrowBranch EndPath EndReturn ChainRange EitherArm HitPair PathChange PositiveEntry NegativeEntry PairedGaps GapChain RimExposure DeepPressure LocalShift OpenSide InsideTest RimContain LocalTrace SpanPressure ThirdMark VisitPressure PositiveCuts WideExit CentralExit WiderBranch LiveChild OuterSide OuterReach NegativeReturn InteriorProjection CentralPath CentralForest CentralDifference CentralMotion CutTree RimShortcut CentralEnds FirstCut WindowCuts LastOrigin WindowSupport RunCoordinates WindowCharge WindowPeel TwoRuns WindowRanks WindowContour WindowPrimitive WindowEnds InnerArms PrimitiveMarks WindowAlternative EndpointSpin EndpointRows InteriorProbes TwoCuts ProbeTest GroupCoordinate GroupVisits ReturnWords BandCore ReturnWalk BandClip ReturnCuts BandRim ReturnTour BandEdge TourRotate BandEscape TourSigns TourSelection TourObstruction CutSupport CutList CutSelection CutClosure CutArms CutRoute CutRoot CutMatching CutObstruction CutSides CutConflict ReturnFactor SplitWalk SplitObstruction IncidentCut BlockedRotation IncidentPair EnclosingStep FlatArms SurvivingPair FullAscent FirstDivision FacingClose FacingDrop CommonRun RootRun NoCommon InteriorCuts MixedWindow TurnBarrier MixedReturn TurnCriterion ExposedTurn ReverseSigns LowerBlock CutBlocks InheritedCuts RetainedLeaf DivisionBlocks ReadSelection Chronological InternalOmission BlockBounds BlockPartition BlockCharge TraceCancel TraceElements TraceMask TraceWords TraceCuts TraceRotate TraceGaps TraceStrict'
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
lean -j 1 -s 131072 --run KernelReplay.lean "$@" $modules
