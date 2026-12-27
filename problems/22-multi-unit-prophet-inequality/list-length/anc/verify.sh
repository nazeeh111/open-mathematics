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
sources.extend(Path("Ticket").glob("*.lean"))
sources.extend(map(Path, ("Check.lean", "example.py", "small.py", "range.py")))
paths = {"anc/"+p.as_posix(): p for p in sources}
inventory = "".join(sha256(paths[k].read_bytes()).hexdigest()+"  "+k+"\n"
                    for k in sorted(paths))
if len(paths) != 738 or sha256(inventory.encode()).hexdigest() != 'bbbfe0b0c2d69f7f78b1b161372de6b982f47fcf061f0d576ef39daea87864fc':
    raise SystemExit("standalone source or version mismatch")
print("Checked the 718 imported Lean modules, 12 local modules and application inputs")
PY
python3 -I -B example.py
python3 -I -B small.py
python3 -I -B range.py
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
required = {"Prophet58.Ticket.Audit."+s for s in
            ("many", "single", "middle", "broad", "direct_two", "direct_one",
             "direct_multi", "direct_lengths")}
if len(names) != 90 or not required.issubset(names):
    raise SystemExit('missing required application or unexpected report count')
if sha256(target.read_bytes()).hexdigest() != 'f8383eb2f8abcef32fd3d277675cc4a9d2e09b994db9eb416433fbba3ef27dbc':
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
    out = Path(temp)/"Ticket"
    out.mkdir()
    os.environ["LEAN_PATH"] = temp + os.pathsep + os.environ["LEAN_PATH"]
    order = ("Tail Chord Mesh Layers Sample Bridge Single Ratio Length "
             "Grid Knots Exact").split()
    for module in order:
        print("Checking Ticket."+module, flush=True)
        compile_source(target.parent/"Ticket"/(module+".lean"), "-o", str(out/(module+".olean")))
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
