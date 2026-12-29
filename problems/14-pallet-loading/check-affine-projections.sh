#!/usr/bin/env bash
# Run from the release directory. No local package installation.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
core=(audit_affine_projections.py audit_sparse_layers.py audit_coarse_projections.py audit_near_capacity.py)
narrow=(audit_narrow_projections.py audit_bounded_readers.py affine_cut_reader.py audit_affine_formats.py)
case "$*" in
  '') files=("${core[@]}" "${narrow[@]}") ;;
  core) files=("${core[@]}") ;;
  narrow) files=("${narrow[@]}") ;;
  *) echo 'Usage: bash check-affine-projections.sh [core|narrow]' >&2; exit 2 ;;
esac
inputs=(affine_projections.py narrow_projections.py "${core[@]}" "${narrow[@]}")
before=$(shasum -a 256 "${inputs[@]}")
python3 -B -c 'import sys; assert __debug__; print(sys.version)'
for file in "${files[@]}"; do
  printf '\n%s\n' "$file"
  python3 -B -u "$file"
done
after=$(shasum -a 256 "${inputs[@]}")
if [[ "$before" != "$after" ]]; then
  echo 'Python sources changed during the check.' >&2
  exit 1
fi
printf '%s\n' "$after"
