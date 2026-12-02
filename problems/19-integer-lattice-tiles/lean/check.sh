#!/bin/sh
set -eu

cd "$(dirname "$0")"
mkdir -p .lake
output_dir=$(mktemp -d "$PWD/.lake/verify.XXXXXXXX")
trap 'rm -rf -- "$output_dir"' EXIT

lake env sh -eu -c '
  output_dir=$1
  export LEAN_PATH="$output_dir${LEAN_PATH:+:$LEAN_PATH}"
  for module in CenteredLattice EntropyGap GaussianMass GaussianFactorization Target BallLimit
  do
    lean -DwarningAsError=true -o "$output_dir/$module.olean" "$module.lean"
  done
  lean -DwarningAsError=true Acceptance.lean
' sh "$output_dir"
