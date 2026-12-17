"""Control tests for the interval and grid verifiers, plus prior bounds."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import sys

ROOT = Path(__file__).resolve().parent.parent
CHECK = run_path(str(ROOT/'anc/check.py'))
GRID = run_path(str(ROOT/'audit/vertices.py'))


def reject(label, expected, f, *args):
    try:
        f(*args)
    except ArithmeticError as ex:
        if expected != str(ex):
            raise
        print('Rejected', label, 'by', ex)
    else:
        raise AssertionError('accepted '+label)


def run(problem):
    rows = {n: (h, d, cells) for n, h, d, cells in CHECK['read'](ROOT/'anc/inputs.txt')}
    valid = CHECK['examine']
    h, d, t = rows[112]
    valid(112, h, d, t)
    reject('zero cut allowance', 'line correction budget', valid, 112, h, d,
           [(*t[0][:3], t[0][2]//2), *t[1:]])
    reject('unshifted lines', 'adjacent affine comparison', valid, 112, h, d,
           [(i, x, v, 0) for i, x, v, _ in t])
    reject('changed target', 'flow residual', valid, 112, h-10**9, d, t)
    reject('missing interval', 'one-slot order', valid, 112, h, d, t[1:])
    reject('changed terminal height', 'adjacent affine comparison', valid,
           112, h, d+10**9, t)
    h, d, t = rows[5]
    v, p, x, shift = t[1]
    reject('reversed partition', 'interval order', valid, 5, h, d,
           [t[0], (v, t[0][1]-1, x, shift), *t[2:]])
    grids, jumps = GRID['decode'](problem/'monotonicity/lean/Prophet58')
    test = GRID['audit']

    def grid(label, expected, t, j, i, value):
        key = (t, j)
        g = {**grids, key: grids[key].copy()}
        g[key][i] = value
        reject(label, expected, test, g, jumps)

    grid('root too high', 'root', 120, 4, 0, Q(1, 5))
    grid('broken convexity', 'convexity', 0, 1, 1, Q(1, 2))
    modified = {**jumps, (0, 1): jumps[0, 1].copy()}
    modified[0, 1][0] = (Q(0), Q(1, 2))
    reject('jump too small', 'jump bound', test, grids, modified)
    modified[0, 1][0] = (Q(256), Q(1))
    reject('invalid logarithm', 'jump range', test, grids, modified)
    modified = {**jumps, (1, 1): jumps[1, 1].copy()}
    modified[1, 1][75] = (Q(15), Q(1))
    reject('excess logarithm', 'log bound', test, grids, modified)
    # Outside the finite check, the older proof has a different enclosure.
    old = {}
    for line in (problem/'four-choice/bounds.txt').read_text().splitlines():
        n, a, b = map(int, line.split())
        if n in old or not 0 < a <= b <= 2**61:
            raise ArithmeticError('older bounds file')
        old[n] = Q(a, 2**61), Q(b, 2**61)
    count = 0
    for n, (h, _, _) in rows.items():
        t = Q(h, CHECK['D'])
        lower = 1/(t+Q(1, 1000*n*n))
        upper = 1/(t-Q(304, 1000*n*n))
        a, b = old[n]
        if upper < a or b < lower:
            raise ArithmeticError('disjoint enclosures at '+str(n))
        count += 1
    if count != 115:
        raise ArithmeticError('coverage')
    print('Compatible with earlier enclosures', count)


if __name__ == '__main__':
    run(Path(sys.argv[1]) if len(sys.argv) == 2 else ROOT.parent)
