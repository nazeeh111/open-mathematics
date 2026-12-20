#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p ../.build
root=$(mktemp -d "$PWD/../.build/lean.XXXXXXXX")
export LEAN_PATH="$root" LEAN_NUM_THREADS=1
lean --version
printf 'Output in %s\n' "$root"
here="$PWD"
cd ../../separators/lean
for m in BranchTable Branches Flags Switch Travel UCheck
do
  if [ "$m" = Flags ]; then cd "$here"; fi
  lean -j1 -DwarningAsError=true -o "$root/$m.olean" "$m.lean" > "$root/$m.log" 2>&1 || { cat "$root/$m.log"; exit 1; }
  cat "$root/$m.log"
  if grep -E 'sorryAx|ofReduceBool|native_decide' "$root/$m.log"; then exit 1; fi
done
for m in BranchTable Branches Flags Switch Travel UCheck
do
  leanchecker -v "$m"
done
