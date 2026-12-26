#!/bin/sh
# Check the standalone Lean project contained in the source release.
set -eu
cd "$(dirname "$0")"
test -f lean/lean-toolchain || {
    echo "Extract the submission archive first. Its anc/lean contains the project." >&2
    exit 1
}
python3 -I -B - <<'PY'
from pathlib import Path
from hashlib import sha256

root = Path("lean")
sources = [root / name for name in ("lean-toolchain", "lakefile.toml",
                                     "lake-manifest.json", "Prophet58.lean")]
sources.extend((root/"Prophet58").glob("*.lean"))
paths = {"anc/"+p.as_posix(): p for p in sources}
inventory = "".join(sha256(paths[k].read_bytes()).hexdigest()+"  "+k+"\n"
                    for k in sorted(paths))
if len(paths) != 559 or sha256(inventory.encode()).hexdigest() != 'c969bc0f17a5e3b6396bdafe8bcd2c900136b5e24709033e30bf16e2125b45c7':
    raise SystemExit("source or version mismatch in the standalone project")
print("Verified the Lean source inventory including all 555 project modules")
PY
python3 -I -B encode.py lean/Prophet58
sh replay.sh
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
    "Prophet58.Pivotal.direct_margin",
    "Prophet58.Pivotal.direct_loss",
    "Prophet58.Pivotal.direct_classification",
    "Prophet58.Pivotal.direct_range",
    "Prophet58.Pivotal.direct_private",
    "Prophet58.Pivotal.direct_finite",
    "Prophet58.Pivotal.direct_unlimited",
    "Prophet58.Pivotal.direct_calibrated",
    "Prophet58.Pivotal.direct_seeded",
}
if len(names) != 219 or not required.issubset(names):
    raise SystemExit('missing required application or unexpected report count')
if sha256(target.read_bytes()).hexdigest() != '24cf4fb4df4541cb2f3793bce8682ef555a4ed64e556792d40e041aa3015a083':
    raise SystemExit('direct application has changed')
proc = run(['lake', 'env', 'lean', '-j1', str(target)], text=True, capture_output=True)
print(proc.stdout)
if proc.stderr:
    print(proc.stderr)
proc.check_returncode()
if re.search(r"(?:warning|error):|sorryAx|native_decide|trustCompiler", proc.stdout+proc.stderr):
    raise ValueError('unexpected diagnostic in the direct application')

reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                     proc.stdout)
if not names or len(set(names)) != len(names) or len(reports) != len(names) or names != [x for x, _ in reports]:
    raise SystemExit('missing or unexpected axiom report')
for theorem, values in reports:
    extra = set(values.replace(',', ' ').split()) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f'{theorem} uses unexpected axioms {extra}')
print(f'Validated {len(names)} axiom reports')
PY
