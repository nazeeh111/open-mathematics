#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p ../.build
root=$(mktemp -d "$PWD/../.build/lean.XXXXXXXX")
export LEAN_PATH="$root" LEAN_NUM_THREADS=1
lean --version
printf 'Output in %s\n' "$root"
modules="Linear Cycles Duality Root Radical Mixed Offers Shore Inspect"
for m in $modules; do
  echo "compiling $m"
  case "$m" in
    Linear|Cycles|Duality) dir=../../lean ;;
    *) dir=. ;;
  esac
  (cd "$dir" && lean -j1 -DwarningAsError=true -o "$root/$m.olean" "$m.lean") > "$root/$m.log" 2>&1 || { cat "$root/$m.log"; exit 1; }
  cat "$root/$m.log"
  if grep -E 'sorryAx|ofReduceBool|native_decide' "$root/$m.log"; then exit 1; fi
done
test "$(grep -Ec 'depends on axioms|does not depend on any axioms' "$root/Inspect.log")" -eq 48
for m in $modules; do
  echo "replaying $m"
  leanchecker -v "$m"
done
