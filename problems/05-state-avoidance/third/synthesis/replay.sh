#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/avoidance-synthesis.XXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM
"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra -pedantic synthesize.cpp -o "$work/synthesize"
"$work/synthesize" 5 7 4 binary 0 > "$work/results.txt"
"$work/synthesize" 6 10 4 binary 0 >> "$work/results.txt"
"$work/synthesize" 5 7 4 all 100000 >> "$work/results.txt"
"$work/synthesize" 7 12 4 binary 0 >> "$work/results.txt"
"$work/synthesize" 6 10 4 all 256 >> "$work/results.txt"
diff -u results.txt "$work/results.txt"
python3 verify_hits.py "$work/results.txt" > "$work/verified.txt"
diff -u verified.txt "$work/verified.txt"
"$work/synthesize" 6 9 1 binary 0 > "$work/binary-six-results.txt"
"$work/synthesize" 6 8 1 binary 0 >> "$work/binary-six-results.txt"
diff -u binary-six-results.txt "$work/binary-six-results.txt"
python3 verify_hits.py "$work/binary-six-results.txt" > "$work/binary-six-verified.txt"
diff -u binary-six-verified.txt "$work/binary-six-verified.txt"
if [ "${1:-}" = "--full" ]; then
    "$work/synthesize" 6 10 4 ternary 0 > "$work/ternary-results.txt"
    diff -u ternary-results.txt "$work/ternary-results.txt"
fi
