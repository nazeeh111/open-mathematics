#!/bin/sh
# Full physical verification of power-padded inputs. C++17 and Python 3.10+.
set -eu
root=$(CDPATH= cd "$(dirname "$0")" && pwd)
out=${1:-"$root/.verification/long"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$root"
export PYTHONDONTWRITEBYTECODE=1
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pedantic reduction/long_replay.cpp -o "$out/replay"
for sample in positive contradictory initially_off forced_on; do
    forced='[]'
    case "$sample" in
        positive) formula='[[1,1,1]]' ;;
        contradictory) formula='[[1,1,1],[-1,-1,-1]]' ;;
        initially_off) formula='[[-1,-1,-1]]' ;;
        forced_on) formula='[[-1,-1,-1]]'; forced='[1]' ;;
    esac
    printf '%s\n' "$formula" | python3 reduction/padding.py --power 2 --stream --force "$forced" > "$out/$sample.run"
    "$out/replay" < "$out/$sample.run"
done
