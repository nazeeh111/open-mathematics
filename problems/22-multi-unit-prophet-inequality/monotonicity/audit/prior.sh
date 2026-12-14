#!/bin/sh
# Run this script with the path to the problem folder as argument.
set -eu
cd "$1"
for test in lower.py upper.py ordered-cuts/deletion-coupling/uniform/verify.py four-choice/odds.py horizon-expansion/deletion.py finite-reduction/audit/split.py
do
    echo "Replaying $test"
    python3 -I -B "$test"
done
