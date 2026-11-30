#!/bin/sh
set -eu

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
lean_bin=${LEAN_BIN:-lean}

cd "$script_dir/../.."
"$lean_bin" --version
"$lean_bin" -o "$build_dir/StateAvoidance.olean" lean/StateAvoidance.lean
LEAN_PATH="$build_dir" "$lean_bin" -o "$build_dir/SharpSingular7.olean" third/lean/SharpSingular7.lean
LEAN_PATH="$build_dir" "$lean_bin" third/lean/AcceptanceSharpSingular7.lean
