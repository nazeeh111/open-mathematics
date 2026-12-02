"""Upper ceilings for opposite group priorities on eight participants per side."""
from math import comb, prod
from pathlib import Path
import runpy

weights = runpy.run_path(str(Path(__file__).with_name('cut-ranges.py')))
upper_seven = weights['exp_ceiling_floor'](14 * weights['POTENTIAL'][6])
small = [1, 1, 2, 3, 10, 16, 48, upper_seven]


def bound(a, x):
    total = 0
    for s in range(max(0, x-a), min(x, 8-a)+1):
        u = a-x+s
        cycles = min(comb(x, s), comb(a, u), comb(8-x, u), comb(8-a, s))
        total += cycles * prod(small[k] for k in (x-s, u, 8-a-s, s))
    return total


if __name__ == '__main__':
    assert upper_seven == 201
    for a in range(1,8):
        print(*(bound(a,x) for x in range(1,8)))
