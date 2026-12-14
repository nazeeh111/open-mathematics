"""Compare each new interval with the older two-choice solver output."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import sys

ROOT = Path(__file__).resolve().parent.parent
CHECK = run_path(str(ROOT/'anc/check.py'))


def compare(path):
    data = {}
    for row in path.read_text().splitlines():
        n, lower, upper = map(int, row.split())
        if n in data or not 0 <= lower <= upper <= 2**61:
            raise ArithmeticError('bad older row')
        data[n] = Q(lower, 2**61), Q(upper, 2**61)
    total = 0
    for n, h, _, _ in CHECK['read'](ROOT/'anc/inputs.txt'):
        a, b = data[n]
        v = Q(h, CHECK['D'])
        lo, hi = 1/(v+Q(1, 100*n*n)), 1/(v-Q(33, 100*n*n))
        if hi < a or b < lo:
            raise ArithmeticError(f'disjoint enclosures at horizon {n}')
        total += 1
    if total != 251:
        raise ArithmeticError('unexpected number of comparisons')
    print('Consistent infimum enclosures', total)


if __name__ == '__main__':
    compare(Path(sys.argv[1]))
