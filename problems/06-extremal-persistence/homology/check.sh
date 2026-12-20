#!/bin/sh
# Run with the pinned Lake toolchain and mathlib artifacts in place.
set -eu
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/replay.XXXXXXXX")
export LEAN_NUM_THREADS=1
lake env sh -eu -c '
  out=$1
  export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
  lean --version
  for name in UnitRank FlagHomology Orders RankTrace Relabel Extremal Scores Acceptance
  do
    echo "Checking $name"
    lean -j1 -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
  done
  echo "Replaying Acceptance and its imports from an empty kernel environment"
  leanchecker --fresh --verbose Acceptance
  echo "Replay complete"
' sh "$out"
