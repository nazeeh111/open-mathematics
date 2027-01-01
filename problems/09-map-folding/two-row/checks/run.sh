#!/bin/sh
# Compare the interval program with the independent order enumerators.
# The first argument names a fresh directory for binaries and sorted words.
set -eu
root=$(CDPATH= cd "$(dirname "$0")/../.." && pwd)
out=${1:?choose a fresh output directory}
width=${2:-8}
case "$width" in 1|2|3|4|5|6|7|8|9|10|11) ;; *) echo 'width must be 1 to 11' >&2; exit 2 ;; esac
mkdir "$out"
out=$(cd "$out" && pwd)
cd "$root"
export PYTHONDONTWRITEBYTECODE=1
python3 two-row/checks/supplement.py
python3 two-row/checks/check.py --width 8 --reference boundary
python3 two-row/checks/witness_tests.py --width 8
python3 two-row/figures/sweep.py --check
sh two-row/checks/census.sh "$out/words" "$width"
if command -v node >/dev/null 2>&1; then
    # Limit the JavaScript comparison to the nine-column tabulation.
    web=$width
    if [ "$web" -gt 9 ]; then web=9; fi
    node two-row/figures/check.cjs "$out/words" "$web"
else
    echo 'Node is unavailable. Skipped the optional browser implementation comparison.'
fi
