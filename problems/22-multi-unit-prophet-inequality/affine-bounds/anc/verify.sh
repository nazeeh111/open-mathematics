#!/bin/sh
# Check the standalone Lean project contained in the source release.
set -eu
cd "$(dirname "$0")"
test -f lean/lean-toolchain || {
    echo "Extract the submission archive first. Its anc/lean contains the project." >&2
    exit 1
}
python3 -I -B read.py
python3 -I -B - <<'PY'
from pathlib import Path
from runpy import run_path

by_name = dict(run_path('generate.py')['render']())
by_name['AffineData'] = run_path('merge.py')['render']()
if len(by_name) != 28:
    raise ArithmeticError('expected 28 grid modules')
for name, s in by_name.items():
    p = Path('lean/Prophet58')/(name+'.lean')
    if p.read_bytes() != s.encode('utf-8'):
        raise ArithmeticError('wrong grid module '+name)
print('Checked all 28 grid modules')
PY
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
    "Prophet58.IID.direct_gap",
    "Prophet58.IID.direct_seeded",
    "Prophet58.IID.direct_finite",
    "Prophet58.IID.direct_seeded_finite",
}
if len(names) != 65 or not required.issubset(names):
    raise SystemExit('missing required application or unexpected report count')
if sha256(target.read_bytes()).hexdigest() != 'd143d6ddfc6954b60d97505490ff4a107416e2de3adaad2f4267f821fed37124':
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
