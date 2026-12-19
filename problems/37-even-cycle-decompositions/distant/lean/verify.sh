#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p ../.build
root=$(mktemp -d "$PWD/../.build/lean.XXXXXXXX")
export LEAN_PATH="$root" LEAN_NUM_THREADS=1
lean --version
printf 'Output in %s\n' "$root"
here="$PWD"
modules="Linear Cycles Kernel Columns SixFour Part Account Balls Region Trim Pivot DCheck"
cd ../../lean
for m in $modules; do
  if [ "$m" = Kernel ]; then cd "$here"; fi
  echo "compiling $m"
  lean -j1 -DwarningAsError=true -o "$root/$m.olean" "$m.lean" > "$root/$m.log" 2>&1 || { cat "$root/$m.log"; exit 1; }
  cat "$root/$m.log"
  if grep -E 'sorryAx|ofReduceBool|native_decide' "$root/$m.log"; then exit 1; fi
done
for m in $modules; do
  echo "replaying $m"
  leanchecker -v "$m"
done
