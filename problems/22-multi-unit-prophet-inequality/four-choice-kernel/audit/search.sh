#!/bin/sh
# Optional discovery path. The exact proof reads the supplied integers.
# Floating point and LP choices can vary between environments.
set -eu
here=$(CDPATH= cd "$(dirname "$0")" && pwd)
old=$(CDPATH= cd "${1:-$here/../../four-choice}" && pwd)
dest=$(mktemp -d "$PWD/discovery.XXXXXXXX")
echo "Working in $dest"
cd "$dest"
cp "$old"/proof.hpp "$old"/series.hpp "$old"/seed.txt .
cp "$here"/propose.cpp .
python3 -I -B - "$old/search.cpp" <<'PY'
from pathlib import Path
import sys

code = Path(sys.argv[1]).read_text()
for key, value in [
        ('err<.0008/(double(n)*n)', 'err<1e-13'),
        ('err<.01/(m+4)', 'err<1e-14'),
        ('pass<95', 'pass<160'),
        ('iter<90', 'iter<240')]:
    if code.count(key) != 1:
        raise ArithmeticError(key)
    code = code.replace(key, value)
Path('search.cpp').write_text(code)
PY
"${CXX:-c++}" -std=c++17 -O3 propose.cpp -o propose
./propose seed.txt 14 5 119 > pass14.txt
./propose seed.txt 13 5 119 > pass13.txt
"${PYTHON:-python3}" -I -B "$here/propose.py" pass14.txt pass13.txt > candidate.txt
python3 -I -B - "$here" <<'PY'
from pathlib import Path
from runpy import run_path
import sys

root = Path(sys.argv[1]).parent
for command in ('check', 'envelope'):
    run_path(str(root/'anc'/(command+'.py')))['run'](Path('candidate.txt'))
print('Byte-identical to the submitted integers',
      Path('candidate.txt').read_bytes() == (root/'anc/inputs.txt').read_bytes())
PY
