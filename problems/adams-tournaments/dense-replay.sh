#!/bin/sh
# Run from a working copy or from the archive's anc directory.
set -eu
cd "$(dirname "$0")"
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != full ]; }; then
    echo 'Usage: sh dense-replay.sh [full]' >&2
    exit 2
fi
work=$(mktemp -d "$PWD/replay.XXXXXX")
echo "Replaying in $work"
compile() {
    echo "Compiling $1"
    "$CXX" -O3 -Wall -Wextra -std=c++17 -pthread "$1.cpp" -o "$work/$1"
}
test_output() {
    base=$1
    shift
    "$@" > "$work/$base.txt"
    diff -u "$base.txt" "$work/$base.txt"
    echo "$base passed"
}
: "${CXX:=c++}" "${PYTHON:=python3}" "${JOBS:=4}"
compile twelve
"$work/twelve" 2 23941 1 > "$work/control.txt"
echo "Sparse twelve-vertex control passed"
if [ "$#" -eq 1 ]; then
    test_output twelve "$work/twelve" "$JOBS"
    test_output twelve-audit "$PYTHON" -B twelve-audit.py "$work/twelve.txt"
else
    test_output twelve-audit "$PYTHON" -B twelve-audit.py twelve.txt
fi
for name in smaller chain-moves cut-records basin-cuts; do
    compile "$name"
    test_output "$name" "$work/$name"
done
for name in separator-transfer dense-cuts basin-lengths dense-cuts-spectral \
            exception-records selection-check near-maximum; do
    test_output "$name" "$PYTHON" -B "$name.py"
done
test_output length-certificate "$PYTHON" -B length-certificate.py --all
if [ "$#" -eq 0 ]; then
    echo "The full order-twelve optimization was skipped. Pass full to include it."
fi
