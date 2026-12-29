#!/bin/sh
set -eu
if [ "$#" != 1 ] || [ ! -s "$1/Acceptance.olean" ]; then
    echo 'Pass the directory from the successful Lean verification as the only argument.' >&2
    exit 1
fi
project=$(cd "$1" && pwd -P)
cd "$(dirname "$0")"
unset LEAN_PATH
export LEAN_NUM_THREADS=1
base=$(lake env printenv LEAN_PATH)
build=$(mktemp -d .lake/bridge.XXXXXXXX)
export LEAN_PATH="$build:$project:$base"
lean -j1 -s 524288 -DwarningAsError=true -o "$build/MathlibCheck.olean" MathlibCheck.lean
set -- $(cat ../library-check/roots.txt)
test "$#" = 44
lean -j1 -s 524288 -DwarningAsError=true --run CheckBridge.lean "$@"
