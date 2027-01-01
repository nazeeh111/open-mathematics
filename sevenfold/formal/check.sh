#!/bin/sh
# Usage: LEAN=/path/to/lean sh formal/check.sh
set -eu
LEAN=${LEAN:-lean}
case "$LEAN" in
  /*) ;;
  */*) LEAN="$PWD/$LEAN";;
esac
cd "$(dirname "$0")"
"$LEAN" --version
dest=$(mktemp -d "${TMPDIR:-/tmp}/sevenfold-lean.XXXXXXXX")
trap 'rm -rf "$dest"' EXIT
cp ./*.lean lean-toolchain "$dest/"
cd "$dest"
export LEAN_PATH=.
for m in Counting Reflections ProbeLocal Endpoints Tours Lattice Splice Contract Scales Bins Rooms Uniform ProbeCost Constants UniformAudit Angles Boxes Unit Tally Links Decode Direct Small Geometry Trace Universal Incidence Quadrants Eight Surface EdgeMap Cube Strips Join Torus Markers Acceptance ManySizes Thin ThinVertices ThinResidues TwoPanels Diagonal PathSigns PathPanels PathJoin Residue Layers Six PanelRuns SixPanels Heights RowExample Offsets Spine; do
  echo "Checking $m"
  "$LEAN" -j 2 -o "$m.olean" "$m.lean"
done
