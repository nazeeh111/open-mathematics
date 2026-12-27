#!/bin/sh
# Run from a fresh extraction of the source archive.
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
sources = [root/name for name in ("lean-toolchain", "lakefile.toml",
                                    "lake-manifest.json", "Prophet58.lean")]
sources.extend((root/"Prophet58").glob("*.lean"))
sources.extend(Path("Lag").glob("*.lean"))
sources.extend(map(Path, ("Check.lean", "example.py", "intervals.py", "bounds.txt")))
paths = {"anc/"+p.as_posix(): p for p in sources}
inventory = "".join(sha256(paths[k].read_bytes()).hexdigest()+"  "+k+"\n"
                    for k in sorted(paths))
if len(paths) != 748 or sha256(inventory.encode()).hexdigest() != '5529e706476884c39ea46612b7398bcff944e5a10f4f7f736ee41ab6f0ad01a1':
    raise SystemExit("standalone source or version mismatch")
print("Checked the 722 imported Lean modules, 18 local modules and application inputs")
PY
python3 -I -B example.py
python3 -I -B intervals.py
cd lean
lake build
lake env lean --version
lake env python3 -I -B - <<'PY'
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import re

target = Path('../Check.lean')
names = re.findall(r'^#print axioms (\S+)', target.read_text(), flags=re.M)
# Required application theorems independent of the observed reports.
required = {"Prophet58.Lag.Audit."+s for s in
            ("tree", "counts", "original", "randomized", "beyond", "criterion")}
if len(names) != 125 or not required.issubset(names):
    raise SystemExit('missing required application or unexpected report count')
if sha256(target.read_bytes()).hexdigest() != '61d27ea61445f59883457b5cfe8eaf54767237aa74d4ae97c31cb169479d3c89':
    raise SystemExit('direct application has changed')

def compile_source(path, *options):
    proc = run(['lean', '-j1', '--root='+str(target.parent.resolve()), *options,
                str(path.resolve())], text=True, capture_output=True)
    if proc.stdout:
        print(proc.stdout, end='', flush=True)
    if proc.stderr:
        print(proc.stderr, end='', flush=True)
    proc.check_returncode()
    if re.search(r"(?:warning|error):|sorryAx|native_decide|trustCompiler", proc.stdout+proc.stderr):
        raise ValueError("unexpected Lean diagnostic at "+str(path))
    return proc.stdout


with TemporaryDirectory() as temp:
    out = Path(temp)/"Lag"
    out.mkdir()
    os.environ["LEAN_PATH"] = temp + os.pathsep + os.environ["LEAN_PATH"]
    order = ("Mesh Curve Roots Reserve Variance Prices Convex Across Walk Cost "
             "Explicit Tilt Range Cutoff Scale Apply Count Original").split()
    for module in order:
        print("Checking Lag."+module, flush=True)
        compile_source(target.parent/"Lag"/(module+".lean"), "-o", str(out/(module+".olean")))
    reports = compile_source(target)

found = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                   reports)
if len(set(names)) != len(names) or names != [x for x, _ in found]:
    raise SystemExit('missing or unexpected axiom report')
for theorem, values in found:
    extra = set(values.replace(',', ' ').split()) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f'{theorem} uses unexpected axioms {extra}')
print(f'Validated {len(names)} axiom reports')
PY
