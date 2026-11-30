#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/state-avoidance-completions.XXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM
"${CXX:-c++}" -O3 -std=c++20 -Wall -Wextra -pedantic search.cpp -o "$work/search"
python3 -B cases.py "$work/search" > "$work/results.txt"
diff -u results.txt "$work/results.txt"
python3 -B verify.py "$work/results.txt" > "$work/verified.txt"
diff -u verified.txt "$work/verified.txt"
