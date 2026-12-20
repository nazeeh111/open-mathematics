#!/bin/sh
# Run from any directory. The input and source files are never modified.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/adjacent.XXXXXXXX")
echo "Output directory $out"
build_verifier() {
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -ffp-contract=off \
        -fsanitize=signed-integer-overflow,shift -fno-sanitize-recover=all \
        -I . "$1" -o "$out/$2"
}
python3 -I -B ends.py
python3 -I -B cutoff.py
build_verifier alternate/cut.cpp forward
"$out/forward"
echo "Checking the rectangular and continuous comparisons"
build_verifier rectangles.cpp rect
build_verifier bands.cpp bands
"$out/rect" <rectangles.txt >"$out/rectangles.txt"
"$out/bands" <bands.txt >"$out/bands.txt"
python3 -I -B check.py . "$out/rectangles.txt" "$out/bands.txt"
echo "Recomputing by independent enclosures"
build_verifier alternate/rect.cpp alternate-rect
build_verifier alternate/tri.cpp alternate-bands
python3 -I -B alternate/domains.py bands.txt >"$out/domains.txt"
"$out/alternate-rect" <rectangles.txt >"$out/second-rectangles.txt"
"$out/alternate-bands" <"$out/domains.txt" >"$out/second-bands.txt"
python3 -I -B alternate/independent.py . "$out/second-rectangles.txt" "$out/second-bands.txt"
echo "All cost comparisons passed"
