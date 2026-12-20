#!/bin/sh
# From the problem directory or the extracted archive's anc directory.
# Keep the long check for seven vertices separate from the smaller controls.
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
mode=${1:-controls}
case "$mode" in
    controls|terminals|side|full) ;;
    *) echo "Expected controls, terminals, side or full" >&2; exit 2 ;;
esac
to=$(mktemp -d "$PWD/verify-cuts.XXXXXX")
echo "Writing to $to"
build_program() {
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "$1.cpp" -o "$to/$1"
}
compare_record() {
    diff -u "$1.txt" "$to/$1.txt"
    echo "Matched $1"
}
if test "$mode" = controls || test "$mode" = full; then
    for name in terminal-orbits terminal-basins separator-side-check; do
        python3 -B "$name.py" >"$to/$name.txt"
        compare_record "$name"
    done
    python3 -B verify-terminal.py
    python3 -B terminal-orbits.py --examples >"$to/examples"
    build_program terminal-control
    "$to/terminal-control" <"$to/examples" >"$to/terminal-control.txt"
    compare_record terminal-control
    build_program module_bound
    "$to/module_bound" 7 >"$to/modules"
    head -n 6 module-bound.txt >"$to/reference"
    diff -u "$to/reference" "$to/modules"
    echo "Matched module check through seven"
    for name in score-basin-W score-basin-harden-all; do
        build_program "$name"
        "$to/$name" <score-basin-harden-check.txt >"$to/$name.txt"
        compare_record "$name"
    done
fi
if test "$mode" = terminals || test "$mode" = full; then
    build_program terminal-cuts
    "$to/terminal-cuts" >"$to/terminal-cuts.txt"
    compare_record terminal-cuts
    python3 -B verify-terminal.py
fi
if test "$mode" = side || test "$mode" = full; then
    build_program separator-side
    "$to/separator-side" 6 >"$to/lower"
    head -n 6 separator-side.txt >"$to/expected"
    diff -u "$to/expected" "$to/lower"
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pthread separator-parents.cpp -o "$to/parents"
    "$to/parents" >"$to/completed"
    sort -n "$to/completed" > "$to/separator-parents.txt"
    compare_record separator-parents
    python3 -B verify-side.py
fi
echo "$mode checks passed"
