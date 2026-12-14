#!/bin/sh
set -eu
out=$(mktemp -d "$PWD/alternate.XXXXXXXX")
echo "$out"
"${CXX:-c++}" -std=c++17 -I.. -O3 -Wall -Wextra -ffp-contract=off -fsanitize=undefined -fno-sanitize-recover=all check.cpp -o "$out/check"
"$out/check" < ../mesh.txt > "$out/independent.txt"
python3 -I -B ../bounds.py ../bounds.txt "$out/independent.txt"
python3 -I -B columns.py ../columns.txt
python3 -I -B split.py
