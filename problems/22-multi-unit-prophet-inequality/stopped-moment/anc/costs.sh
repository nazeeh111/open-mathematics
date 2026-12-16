#!/bin/sh
# Cost calculations from the previous paper, at the cited revision.
# A clean extraction has anc/imported. In the repository use the
# adjacent monotonicity directory instead.
set -eu
here=$(CDPATH= cd "$(dirname "$0")" && pwd)
if test -d "$here/imported"; then
    old=$here/imported
else
    old=$(CDPATH= cd "$here/../../monotonicity" && pwd)
fi
out=$(mktemp -d "$PWD/costs.XXXXXXXX")
echo "Output directory $out"
cd "$out"
python3 -I -B - "$here/costs.sha256" "$old" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
for line in Path(sys.argv[1]).read_text().splitlines():
    tag, filename = line.split()
    data = (Path(sys.argv[2])/filename).read_bytes()
    if sha256(data).hexdigest() != tag:
        raise ValueError('changed cost input '+filename)
    if filename.startswith(('anc/', 'audit/')):
        p = Path(filename)
        p.parent.mkdir(exist_ok=True)
        p.write_bytes(data)
print('Verified the cost programs, source data and previous outputs', flush=True)
PY
mkdir verified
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
if ! cmp -s "$out/verified/regions.txt" "$old/verified/${prefix}regions.txt"; then
    echo "Spline proposals differ. Checking the new results by exact arithmetic."
fi
echo 'Checking all bounded rejection budgets'
"$out/grid" < rectangles.txt > "$out/verified/rows.txt"
python3 -I -B cover.py "$out/verified/rows.txt"
cmp "$out/verified/rows.txt" "$old/verified/${prefix}rows.txt"
python3 -I -B ../audit/coverage.py . "$out/verified/rows.txt" "$out/verified/regions.txt"
echo 'Both deletion-cost comparisons passed'
