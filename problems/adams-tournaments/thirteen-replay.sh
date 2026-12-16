#!/bin/sh
# From the source directory. All generated files go in a fresh directory.
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
mode=${1:-controls}
case "$mode" in
    controls|full|regular|nonregular) ;;
    *) echo "Expected controls, regular, nonregular or full" >&2; exit 2 ;;
esac
jobs=${2:-2}
out=$(mktemp -d "$PWD/check13.XXXXXX")
echo "Writing to $out"
build_checker() {
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pthread "$1.cpp" -o "$out/$1"
}
compare_result() {
    diff -u "$1.txt" "$out/$1.txt"
    echo "Matched $1"
}
if test "$mode" = controls || test "$mode" = full; then
    python3 -B thirteen-audit.py thirteen.txt thirteen-exceptions.txt >"$out/thirteen-audit.txt"
    compare_result thirteen-audit
    python3 -B thirteen-mass.py >"$out/thirteen-mass.txt"
    compare_result thirteen-mass
    python3 -B thirteen-cross.py >"$out/thirteen-cross.txt"
    compare_result thirteen-cross
    python3 -B thirteen-basins.py >"$out/thirteen-basins.txt"
    compare_result thirteen-basins
    python3 -B regular-completion-check.py >"$out/thirteen-regcheck.txt"
    compare_result thirteen-regcheck
    for name in thirteen-control thirteen-locate thirteen-all fourteen-mark; do
        build_checker "$name"
        case "$name" in
            thirteen-locate) "$out/$name" thirteen.txt thirteen-exceptions.txt >"$out/$name.txt" ;;
            thirteen-all) "$out/$name" <"$out/thirteen-audit.txt" >"$out/$name.txt" ;;
            *) "$out/$name" >"$out/$name.txt" ;;
        esac
        compare_result "$name"
    done
fi
if test "$mode" = regular || test "$mode" = full; then
    build_checker thirteen-regular
    "$out/thirteen-regular" >"$out/regular-completion.txt"
    compare_result regular-completion
    build_checker regular-completion-mass
    "$out/regular-completion-mass" >"$out/regular-completion-mass.txt"
    compare_result regular-completion-mass
fi
if test "$mode" = nonregular || test "$mode" = full; then
    build_checker thirteen
    # The search returns one if any group has a nonnegative maximum.
    status=0
    "$out/thirteen" "$jobs" 0 256 256 >"$out/rows" 2>"$out/marks" || status=$?
    test "$status" = 1 || { echo "Unexpected census status $status" >&2; exit 1; }
    sort -n "$out/rows" >"$out/thirteen.txt"
    sort "$out/marks" >"$out/thirteen-exceptions.txt"
    compare_result thirteen
    compare_result thirteen-exceptions
    python3 -B thirteen-audit.py "$out/thirteen.txt" "$out/thirteen-exceptions.txt" >"$out/thirteen-audit.txt"
    compare_result thirteen-audit
fi
echo "$mode checks passed"
