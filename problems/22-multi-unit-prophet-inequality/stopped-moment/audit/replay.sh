#!/bin/sh
# Regenerate both deletion-cost calculations in new directories.
# Either invocation may be run independently from the problem folder.
set -eu
here=$(CDPATH= cd "$(dirname "$0")" && pwd)
old=$(CDPATH= cd "${2:-$here/../../monotonicity}" && pwd)
out=$(mktemp -d "$PWD/replay.XXXXXXXX")
echo "Output directory $out"
cd "$out"
tar -xzf "$old/arxiv.tar.gz"
cp -R "$old/audit" audit
mkdir verified
python3 -I -B - "$here/cost.sha256" "$old" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
for line in Path(sys.argv[1]).read_text().splitlines():
    tag, filename = line.split()
    p = Path(sys.argv[2])/filename
    if sha256(p.read_bytes()).hexdigest() != tag:
        raise ValueError('changed cost source or result '+filename)
    if filename.startswith(('anc/', 'audit/')) or filename == 'monotonicity.tex':
        if Path(filename).read_bytes() != p.read_bytes():
            raise ValueError('extracted copy differs '+filename)
print('Verified the sources, inputs and archived results', flush=True)
PY
cd anc
compile() {
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -I. -ffp-contract=off \
        -fsanitize=signed-integer-overflow,shift -fno-sanitize-recover=all "$1" -o "$2"
}
case "${1:-}" in
    primary)
        prefix=''
        compile rectangles.cpp "$out/grid"
        compile bands.cpp "$out/continuum"
        regions=bands.txt
        ;;
    alternate)
        prefix='alternate-'
        compile ../audit/rect.cpp "$out/grid"
        compile ../audit/tri.cpp "$out/continuum"
        python3 -I -B ../audit/domains.py bands.txt > "$out/domains.txt"
        regions=$out/domains.txt
        ;;
    *)
        echo 'Supply primary or alternate as the first argument.' >&2
        exit 1
        ;;
esac
echo 'Checking the continuous comparison'
"$out/continuum" < "$regions" > "$out/verified/regions.txt"
python3 -I -B check_bands.py "$out/verified/regions.txt"
cmp "$out/verified/regions.txt" "$old/verified/${prefix}regions.txt"
echo 'Checking all bounded rejection budgets'
"$out/grid" < rectangles.txt > "$out/verified/rows.txt"
python3 -I -B cover.py "$out/verified/rows.txt"
cmp "$out/verified/rows.txt" "$old/verified/${prefix}rows.txt"
python3 -I -B ../audit/coverage.py . "$out/verified/rows.txt" "$out/verified/regions.txt"
echo 'Reproduced both output files exactly'
