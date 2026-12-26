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
if len(paths) != 709 or sha256(inventory.encode()).hexdigest() != '8a856c656476171ebb5b54b664de6be4a00666cc57fe1455c6290c244c6d176a':
    raise SystemExit("source or version mismatch in the standalone project")
print("Verified the Lean source inventory including all 705 project modules")
PY
python3 -I -B encode.py lean/Prophet58
python3 -I -B scalars.py
python3 -I -B squares.py
python3 -I -B cube.py
python3 -I -B count.py lean/Prophet58
python3 -I -B alternate.py
python3 -I -B controls.py lean/Prophet58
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
    "Prophet58.Skew.direct_gain",
    "Prophet58.Skew.direct_seeded",
    "Prophet58.Skew.direct_scaled",
    "Prophet58.Skew.direct_strong",
    "Prophet58.Skew.direct_limit",
    "Prophet58.Skew.direct_long",
    "Prophet58.Skew.direct_outside",
    "Prophet58.Skew.direct_reduction",
    "Prophet58.Skew.direct_ends",
}
if len(names) != 180 or not required.issubset(names):
    raise SystemExit('missing required application or unexpected report count')
if sha256(target.read_bytes()).hexdigest() != 'de98bdae86a6af7cca2d34bb86daf9347fe5c12c65329c1dd2ab01a866019a84':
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
