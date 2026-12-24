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
if len(paths) != 126 or sha256(inventory.encode()).hexdigest() != 'f30b93eebe034f3612ef27c5872f960c56cb1634913fb0abc57ff6b14b027eb8':
    raise SystemExit("source or version mismatch in the standalone project")
print("Verified the Lean source inventory including all 122 project modules")
PY
python3 -I -B - <<'PY'
from runpy import run_path
from pathlib import Path
source = run_path('generate.py')['source']
code = source()
if code.encode() != Path('lean/Prophet58/PolarTable.lean').read_bytes():
    raise SystemExit('generated proofs differ from the supplied Lean source')
if source(calibrated=True).encode() != Path('lean/Prophet58/Polar158.lean').read_bytes():
    raise SystemExit('calibrated proof differs from the supplied Lean source')
print('Reconstructed all three affine certificates')
PY
for script in check walk count roots shortfall fourier intensity maximum alternate
do
  python3 -I -B "$script.py"
done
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
    "Prophet58.Polar.direct_original",
    "Prophet58.Polar.direct_cost",
    "Prophet58.Polar.direct_price",
    "Prophet58.Polar.direct_attainment",
    "Prophet58.Polar.direct_examples",
    "Prophet58.Polar.direct_separator",
}
if len(names) != 76 or not required.issubset(names):
    raise SystemExit('missing required application or unexpected report count')
if sha256(target.read_bytes()).hexdigest() != '1620017bc944332297f23755e23b179fa055c7570b1e8cd6f8066bd094665f36':
    raise SystemExit('direct application has changed')
proc = run(['lake', 'env', 'lean', str(target)], text=True, capture_output=True)
print(proc.stdout)
if proc.stderr:
    print(proc.stderr)
proc.check_returncode()
if re.search(r"(?:warning|error):|sorryAx|native_decide|trustCompiler", proc.stdout+proc.stderr):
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
