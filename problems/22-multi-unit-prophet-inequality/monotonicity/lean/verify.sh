#!/bin/sh
# Run from any directory. Check the generated source encodings before
# asking the kernel to verify their declarations.
set -eu
cd "$(dirname "$0")"
python3 -I -B make_ledger.py | cmp - Prophet58/LedgerData.lean
python3 -I -B make_regions.py | cmp - Prophet58/RegionData.lean
one=../../one-choice-kernel/anc
python3 -I -B "$one/generate_rows.py" | cmp - Prophet58/MeshData.lean
pair=../../two-choice-kernel/anc
python3 -I -B "$pair/curves.py" | cmp - Prophet58/PairPieces.lean
python3 -I -B - "$pair" <<'PYTHON'
from pathlib import Path
from runpy import run_path
import sys
folder = Path(sys.argv[1])
generate = run_path(str(folder/'to_lean.py'))['render']
for name, data in generate(folder/'inputs.txt'):
    src = Path('Prophet58')/(name+'.lean')
    if src.read_bytes() != data.encode('utf-8'):
        raise SystemExit(f'{src} does not match the two-choice certificate')
PYTHON
trio=../../three-choice-kernel/anc
python3 -I -B - "$trio" <<'PYTHON'
from itertools import chain
from pathlib import Path
from runpy import run_path
import sys
folder = Path(sys.argv[1])
finite = run_path(str(folder/'finite_lean.py'))['render']
strip = run_path(str(folder/'strip_lean.py'))['render']
for name, data in chain(finite(folder/'inputs.txt'), strip()):
    src = Path('Prophet58')/(name+'.lean')
    if src.read_bytes() != data.encode('utf-8'):
        raise SystemExit(f'{src} does not match the three-choice certificate')
PYTHON
python3 -I -B ../../large-budgets/anc/spline.py lean | cmp - Prophet58/BulkData.lean
python3 -I -B - <<'PYTHON'
from pathlib import Path
from runpy import run_path
parts = dict(run_path('../../stopped-moment/anc/prove.py')['render']())
if len(parts) != 39:
    raise SystemExit('expected 39 partition modules')
for name, data in parts.items():
    path = Path('Prophet58')/(name+'.lean')
    if path.read_bytes() != data.encode('utf-8'):
        raise SystemExit(f'{path} does not match the subdivision')
PYTHON
python3 -I -B - <<'PYTHON'
from pathlib import Path
from runpy import run_path
folder = Path('../../affine-bounds/anc')
parts = dict(run_path(str(folder/'generate.py'))['render']())
parts['AffineData'] = run_path(str(folder/'merge.py'))['render']()
if len(parts) != 28:
    raise SystemExit('expected 28 affine data modules')
for name, data in parts.items():
    path = Path('Prophet58')/(name+'.lean')
    if path.read_bytes() != data.encode('utf-8'):
        raise SystemExit(f'{path} differs from the affine grid')
PYTHON
python3 -I -B - <<'PYTHON'
from pathlib import Path
from runpy import run_path
folder = Path('../../four-choice-kernel/anc')
tables = dict(run_path(str(folder/'finite_lean.py'))['render'](folder/'inputs.txt'))
tables.update(run_path(str(folder/'rebate_lean.py'))['render']())
if len(tables) != 27:
    raise SystemExit('expected 27 four-choice data modules')
for name, data in tables.items():
    path = Path('Prophet58')/(name+'.lean')
    if path.read_bytes() != data.encode('utf-8'):
        raise SystemExit(f'{path} differs from the four-choice certificate')
PYTHON
python3 -I -B ../../long-horizons/anc/encode.py Prophet58
python3 -I -B ../../uniform-lower-bound/anc/encode.py Prophet58
python3 -I -B ../../cutoff-constraints/anc/check.py
python3 -I -B ../../cutoff-constraints/anc/alternate.py
python3 -I -B ../../independent-multipliers/anc/check.py
python3 -I -B ../../independent-multipliers/anc/alternate.py
python3 -I -B ../../cutoff-envelope/anc/generate.py | cmp - Prophet58/PolarTable.lean
python3 -I -B ../../cutoff-envelope/anc/generate.py calibrated | cmp - Prophet58/Polar158.lean
for n in check walk count roots shortfall fourier intensity maximum alternate
do
    python3 -I -B "../../cutoff-envelope/anc/$n.py"
done
python3 -I -B make_margins.py check
python3 -I -B verify_margins.py --sources
python3 -I -B ../../cutoff-transitions/anc/encode.py Prophet58
python3 -I -B ../../cutoff-transitions/audit/negative.py | cmp - ../../cutoff-transitions/verified/negative.txt
python3 -I -B ../../rescaling/anc/encode.py Prophet58
python3 -I -B ../../rescaling/anc/check.py --library . | cmp - ../../rescaling/verified/check.txt
python3 -I -B ../../rescaling/anc/alternate.py | cmp - ../../rescaling/verified/alternate.txt
python3 -I -B ../../rescaling/anc/controls.py | cmp - ../../rescaling/verified/controls.txt
for s in encode count controls; do
  python3 -I -B "../../skew-correction/anc/$s.py" Prophet58 | cmp - "../../skew-correction/verified/$s.txt"
done
for s in scalars squares cube alternate; do
  python3 -I -B "../../skew-correction/anc/$s.py" | cmp - "../../skew-correction/verified/$s.txt"
done
for s in flow repair moves integral replay words series controls; do
  python3 -I -B "../../rejection-rank/anc/$s.py" | cmp - "../../rejection-rank/verified/$s.txt"
done
for s in proof forward controls; do
  python3 -I -B "../../adjacent-optimizers/anc/$s.py" | cmp - "../../adjacent-optimizers/verified/$s.txt"
done
python3 -I -B "../../adjacent-optimizers/anc/encode.py" Prophet58 | cmp - "../../adjacent-optimizers/verified/encode.txt"
python3 -I -B ../../bounded-witnesses/anc/witness.py | cmp - ../../bounded-witnesses/verified/witness.txt
lake build
lake env lean --version
python3 -I -B - <<'PY'
from pathlib import Path
from subprocess import run
import re

target = Path('Acceptance.lean')
names = re.findall(r'^#print axioms (\S+)', target.read_text(), flags=re.M)
proc = run(['lake', 'env', 'lean', str(target)], text=True, capture_output=True)
print(proc.stdout)
if proc.stderr:
    print(proc.stderr)
proc.check_returncode()

reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                     proc.stdout)
if not names or len(reports) != len(names) or set(names) != {x for x, _ in reports}:
    raise SystemExit('missing or unexpected axiom report')
for theorem, values in reports:
    unexpected = set(values.replace(',', ' ').split()) - {'propext', 'Classical.choice', 'Quot.sound'}
    if unexpected:
        raise SystemExit(f'{theorem} uses unexpected axioms {unexpected}')
print(f'Validated {len(names)} axiom reports')
PY
