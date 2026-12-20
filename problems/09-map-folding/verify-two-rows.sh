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
modules='PhysicalClassification HeightLanguage MorganChart MorganPorts MorganRays MorganRegions MorganUsage MorganCases MorganTunnels MorganFailure AdaptiveTable UniformChart ExplicitChart ChartWord ChartEquivalence TunnelDiagram ENWS ChartSyntax BoundaryParser BoundaryTarget'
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
