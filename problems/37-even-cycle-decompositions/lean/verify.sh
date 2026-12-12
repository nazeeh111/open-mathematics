#!/bin/sh
# From the pinned Lean distribution. No downloaded library or generated proof.
set -eu
cd "$(dirname "$0")"
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != --nanoda ]; }; then
    echo 'usage: sh verify.sh [--nanoda]' >&2
    exit 2
fi
build=$(mktemp -d "$PWD/check.XXXXXXXX")
if [ -z "${KEEP_CHECKS:-}" ]; then
    trap 'rm -f "$build"/*; rmdir "$build" || echo "Empty directory left at $build" >&2' EXIT
else
    echo "Retaining verification files in $build"
fi
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
lean --version
python3 tables.py --check
for name in Tables Six Passages Linear Cycles Duality Audit; do
    lean -j1 -DwarningAsError=true -o "$build/$name.olean" "$name.lean" > "$build/$name.log"
    cat "$build/$name.log"
    if grep -q -e sorryAx -e native_decide -e ofReduceBool "$build/$name.log"; then
        exit 1
    fi
done
for name in Tables Six Passages Linear Cycles Duality Audit; do
    leanchecker -v "$name"
done
if [ "$#" = 1 ] && [ "$1" = --nanoda ]; then
    leanexport Passages -- Passages.series Passages.lift Passages.closure Passages.splice > "$build/series.ndjson"
    leanexport Duality -- Quartic.System.layers Quartic.System.decomposition Quartic.System.simple Quartic.System.simpleDecomposition \
        Quartic.annihilator Quartic.System.liftOrthogonal Quartic.System.orthogonal \
        Quartic.System.twoLayerCriterion Quartic.System.disjointDecomposition > "$build/layers.ndjson"
    leanexport Six -- Six.preserve Six.validSequence Six.close > "$build/six.ndjson"
    for group in series layers six; do
        nanoda_bin "$group.json" < "$build/$group.ndjson" > "$build/$group.log"
        cat "$build/$group.log"
    done
    for word in Six.preserve Six.validSequence Six.close; do
        grep -F "$word" "$build/six.log" > /dev/null
    done
    for word in Passages.series Passages.lift Passages.closure Passages.splice; do
        grep -F "$word" "$build/series.log" > /dev/null
    done
    for word in Quartic.System.layers Quartic.System.decomposition Quartic.System.simple Quartic.System.simpleDecomposition \
        Quartic.annihilator Quartic.System.liftOrthogonal Quartic.System.orthogonal \
        Quartic.System.twoLayerCriterion Quartic.System.disjointDecomposition; do
        grep -F "$word" "$build/layers.log" > /dev/null
    done
fi
