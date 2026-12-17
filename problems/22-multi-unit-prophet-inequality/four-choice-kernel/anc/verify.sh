#!/bin/sh
# Check the standalone Lean project contained in the source release.
set -eu
cd "$(dirname "$0")"
test -f lean/lean-toolchain || {
    echo "Extract the submission archive first. Its anc/lean contains the project." >&2
    exit 1
}
for f in check credit envelope profile; do
    python3 -I -B "$f.py"
done
python3 -I -B - <<'PY'
from pathlib import Path
from runpy import run_path

tables = dict(run_path('finite_lean.py')['render'](Path('inputs.txt')))
tables.update(run_path('rebate_lean.py')['render']())
if len(tables) != 27:
    raise ValueError('wrong number of proof tables')
for name, content in tables.items():
    file = Path('lean/Prophet58')/(name+'.lean')
    if file.read_bytes() != content.encode('utf-8'):
        raise ArithmeticError('wrong table '+name)
print('Matched 27 regenerated data modules')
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
    "Prophet58.IID.direct_drop",
    "Prophet58.IID.direct_finite",
    "Prophet58.IID.direct_first",
    "Prophet58.IID.direct_limit",
    "Prophet58.IID.direct_seeded",
}
if len(names) != 80 or not required.issubset(names):
    raise SystemExit('missing required application or unexpected report count')
if sha256(target.read_bytes()).hexdigest() != '0a698870a2e3b6b138ba60a20b0b723cbaae5a247cfee4278d9e3350f4c12ae2':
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
