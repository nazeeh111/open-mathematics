#!/bin/sh
# Execute from the directory with the supplied tables and sources.
set -eu
out=$(mktemp -d "$PWD/run.XXXXXXXX")
echo "$out"
python3 -I -B constants.py
python3 -I -B large.py
python3 -I -B bounds.py
for f in trial columns solve; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -ffp-contract=off "$f.cpp" -o "$out/$f"
done
"$out/trial" actions.txt > "$out/bounds.txt"
"$out/columns" > "$out/columns.txt"
python3 -I -B entropy.py "$out/columns.txt"
"$out/solve" < mesh.txt > "$out/feedback.txt"
python3 -I -B bounds.py "$out/bounds.txt" "$out/feedback.txt"
