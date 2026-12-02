#!/bin/sh
# Recheck Zz-Crypt's standalone theorem against the registered definitions.
# Run with Lean 4.33.1 on PATH, inside the pinned formal-conjectures checkout
# after fetching its Mathlib cache. Argument 1 is a fresh or reusable work dir.
set -eu
[ "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]
lake env lean --version | grep -F 'version 4.33.1'
work=${1:?supply a replay directory}
mkdir -p "$work/OMAStatements"
work=$(cd "$work" && pwd)
proof="$work/Bellini26Standalone.lean"
statement="$work/registered.lean"
module=OMAStatements/S_aist_apn_x3_trace_ccz_permutation
curl -fsSL 'https://gist.githubusercontent.com/Zz-Crypt/f3586899c9b3ec1a8c6c4b4b2b5f4c05/raw/1c7f272d9d0bb3f6654ec39fb073f134a8bb5859/Bellini26Standalone.lean' -o "$proof"
curl -fsSL 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/4e0c3e3b4ce372e6ae494bbbe50de2420942f2e5/statements/aist-apn-x3-trace-ccz-permutation.lean' -o "$statement"
(cd "$work" && shasum -a 256 -c - <<'HASHES'
1fc0e78159f893de95b9c14c1473ec21479aef79fbe10fb0b3425e922ee078b6  Bellini26Standalone.lean
99622ddc224af2c2c9a3ad2ab9adf3d8f33849bf43df227e62f359dd387e8806  registered.lean
HASHES
)
# Omit the conjecture and its placeholder proof. Preserve the definitions.
sed '/^\/-- Bellini.s conjecture:/,$d' "$statement" > "$work/$module.lean"
echo 'end OMA.S_aist_apn_x3_trace_ccz_permutation' >> "$work/$module.lean"
lake env lean --root="$work" -o "$work/$module.olean" "$work/$module.lean"
# Use a separate importing module to audit both theorems.
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" lake env lean --root="$work" -o "$work/Bellini26Standalone.olean" "$proof"
cat > "$work/Audit.lean" <<'LEAN'
import Bellini26Standalone
#print axioms APNProjection.no_large_projection_26
#print axioms APNProjection.bellini_26
LEAN
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" lake env lean --root="$work" "$work/Audit.lean" > "$work/audit.txt"
cat "$work/audit.txt"
for thm in no_large_projection_26 bellini_26; do
  grep -Fx "'APNProjection.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit.txt" > /dev/null
done
