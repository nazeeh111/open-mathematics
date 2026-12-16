#!/bin/sh
set -eu
here=$(CDPATH= cd "$(dirname "$0")" && pwd)
cd "$here/../../monotonicity/lean"
python3 -I -B - "$here" <<'PY'
from pathlib import Path
from hashlib import sha256
import re
import sys

here = Path(sys.argv[1])
def imports(path):
    return re.findall(r'^import Prophet58\.(\w+)$', path.read_text(), flags=re.M)

pending = imports(here/'Check.lean')
dependencies = {'lean-toolchain', 'lake-manifest.json', 'lakefile.toml'}
while pending:
    name = 'Prophet58/'+pending.pop()+'.lean'
    if name not in dependencies:
        dependencies.add(name)
        pending.extend(imports(Path(name)))
inventory = {}
for line in (here/'lean.sha256').read_text().splitlines():
    expected, path = line.split()
    if path in inventory:
        raise ArithmeticError('duplicate entry '+path)
    inventory[path] = expected
if set(inventory) != dependencies:
    raise ArithmeticError('manifest differs from the direct and transitive local imports')
for path, expected in inventory.items():
    if sha256(Path(path).read_bytes()).hexdigest() != expected:
        raise ArithmeticError('changed source '+path)
print('Validated', len(dependencies)-3, 'imported modules and three pinned Lake files')
PY
lake build Prophet58.MatchFixed
lake env lean --version
python3 -I -B - "$here/Check.lean" <<'PY'
from pathlib import Path
from subprocess import run
import re
import sys

target = Path(sys.argv[1])
names = re.findall(r'^#print axioms (\S+)', target.read_text(), flags=re.M)
proc = run(['lake', 'env', 'lean', str(target)], text=True, capture_output=True)
print(proc.stdout)
if proc.stderr:
    print(proc.stderr)
proc.check_returncode()
reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                     proc.stdout)
if not names or len(names) != len(set(names)) or len(reports) != len(names) or set(names) != {x for x, _ in reports}:
    raise SystemExit('missing or unexpected axiom report')
for theorem, values in reports:
    extra = set(values.replace(',', ' ').split()) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f'{theorem} uses unexpected axioms {extra}')
print(f'Validated {len(names)} axiom reports')
PY
