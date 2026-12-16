#!/bin/sh
# Check the standalone Lean project contained in the source release.
set -eu
cd "$(dirname "$0")"
test -f lean/lean-toolchain || {
    echo "Extract the submission archive first. Its anc/lean contains the project." >&2
    exit 1
}
python3 -I -B constants.py
cd lean
lake build
lake env lean --version
python3 -I -B - <<'PY'
from pathlib import Path
from subprocess import run
import re

target = Path('../Check.lean')
names = re.findall(r'^#print axioms (\S+)', target.read_text(), flags=re.M)
# Required application theorems independent of the observed reports.
from hashlib import sha256
required = {
    "Prophet58.IID.direct_heat",
    "Prophet58.IID.direct_uniform",
    "Prophet58.IID.direct_seed",
    "Prophet58.IID.direct_bonus",
}
if len(names) != 66 or not required.issubset(names):
    raise SystemExit('missing required application or unexpected report count')
if sha256(target.read_bytes()).hexdigest() != '522a09a5b6c08102b1f1782d1d96981342d30c8a822310190220a638fbe942ce':
    raise SystemExit('direct application has changed')
proc = run(['lake', 'env', 'lean', str(target)], text=True, capture_output=True)
print(proc.stdout)
if proc.stderr:
    print(proc.stderr)
proc.check_returncode()
if re.search(r"(?:warning|error):|sorryAx|native_decide", proc.stdout+proc.stderr):
    raise ValueError('unexpected diagnostic in the direct application')

reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                     proc.stdout)
if not names or len(set(names)) != len(names) or len(reports) != len(names) or set(names) != {x for x, _ in reports}:
    raise SystemExit('missing or unexpected axiom report')
for theorem, values in reports:
    extra = set(values.replace(',', ' ').split()) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f'{theorem} uses unexpected axioms {extra}')
print(f'Validated {len(names)} axiom reports')
PY
