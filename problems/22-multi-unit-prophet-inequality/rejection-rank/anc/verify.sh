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
if len(paths) != 206 or sha256(inventory.encode()).hexdigest() != 'e5f076ca0c5860ccb9f08dd90aa0a0ea3cdb6d263e6427044572122c5158738e':
    raise SystemExit("source or version mismatch in the standalone project")
print("Verified the Lean source inventory including all 202 project modules")
PY
for script in flow repair moves integral replay words series controls; do python3 -I -B "$script.py"; done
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
    "Prophet58.Rank.direct_word",
    "Prophet58.Rank.direct_length",
    "Prophet58.Rank.direct_distance",
    "Prophet58.Rank.direct_moment",
    "Prophet58.Rank.direct_prices",
    "Prophet58.Rank.direct_seeded",
    "Prophet58.Rank.direct_gain",
}
if len(names) != 114 or not required.issubset(names):
    raise SystemExit('missing required application or unexpected report count')
if sha256(target.read_bytes()).hexdigest() != 'a9d51a70c0c925305ebcdfa68ce6ddffbff6a4fb6df61821d2b7b433b7126daa':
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
