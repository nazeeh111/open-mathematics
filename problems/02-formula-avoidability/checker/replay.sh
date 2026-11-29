#!/bin/sh
set -eu

checker_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
work_dir=$(mktemp -d)
trap 'rm -rf "$work_dir"' EXIT
trap 'exit 1' HUP INT TERM
cd "$work_dir"

cp "$checker_dir/context-states.txt.gz" .
gzip -dk context-states.txt.gz
shasum -a 256 -c "$checker_dir/SHA256SUMS"

"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Wpedantic "$checker_dir/verify.cpp" -o verify

status=0
./verify 100 --context --positive-control > positive.log 2>&1 || status=$?
test "$status" -eq 2
grep -Fx 'reachable satisfied terminal' positive.log
status=0
./verify 0 --context > limit.log 2>&1 || status=$?
test "$status" -eq 1
grep -Fx 'INCOMPLETE processed 0, discovered 1' limit.log

./verify 10000000 regenerated.txt --context
cmp context-states.txt regenerated.txt
echo 'Canonical state export matches the archived certificate.'
