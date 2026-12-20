#!/bin/sh
# Put executables and regenerated results in a new directory.
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
mode=${1:-full}
case "$mode" in
    full|check|controls) ;;
    *) echo 'Expected full, check, or controls' >&2; exit 2 ;;
esac
out=$(mktemp -d "$PWD/check-shell.XXXXXX")
echo "Writing to $out"
compile_program() {
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "$1.cpp" -o "$out/$1"
}
compare_output() {
    diff -u "$1.txt" "$out/$1.txt"
    echo "Matched $1"
}

# All controls run from the supplied data, then regenerate the basin tables.
compile_program shell-direct
"$out/shell-direct" >"$out/shell-direct.txt"
compare_output shell-direct
python3 -B shell-controls.py >"$out/shell-controls.txt"
compare_output shell-controls
python3 -B shell-audit.py >"$out/shell-audit.txt"
compare_output shell-audit
python3 -B minimum-neighborhood-four.py >"$out/minimum-neighborhood-four.txt"
compare_output minimum-neighborhood-four
compile_program score-basin-W
"$out/score-basin-W" >"$out/score-basin-W.txt"
compare_output score-basin-W
compile_program score-basin-harden-all
"$out/score-basin-harden-all" <score-basin-harden-check.txt >"$out/score-basin-harden-all.txt"
compare_output score-basin-harden-all

compile_program shell-check
# Corrupt the first head only. The matching check precedes the score check.
sed '1s/ 8$/ 2/' shell-choices.txt >"$out/wrong.txt"
status=0
"$out/shell-check" <"$out/wrong.txt" >"$out/wrong.out" 2>"$out/wrong.err" || status=$?
test "$status" = 1
grep -Fx 'No assignment at support 14' "$out/wrong.err"
echo "Rejected the altered head"

if test "$mode" = full; then
    compile_program shell
    "$out/shell" >"$out/shell-choices.txt" 2>"$out/shell.txt"
    compare_output shell
    compare_output shell-choices
fi
if test "$mode" != controls; then
    "$out/shell-check" <shell-choices.txt >"$out/shell-check.txt"
    compare_output shell-check
fi
echo "$mode checks passed"
