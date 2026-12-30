"""Independent exact checks for small negative cases. Discovery needs SciPy.

The LP solver merely proposes nonnegative prices. Rounding to integers
and rechecking every placement gives a strict rational upper bound.
Run from this directory with Python 3.10+ and SciPy installed.
"""
import os
for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS',
            'BLIS_NUM_THREADS'):
    os.environ[key] = '1'

from collections import Counter
from itertools import product
from math import gcd
from warnings import catch_warnings, simplefilter

import numpy as np
from scipy.optimize import OptimizeWarning, linprog
from scipy.sparse import coo_matrix

from two_deficit import two_deficit


def certify(W, H, a, b, n):
    shapes = sorted({(a, b), (b, a)})
    placements = [
        tuple(i + W*j for i in range(x, x+w) for j in range(y, y+h))
        for w,h in shapes
        for x in range(W-w+1)
        for y in range(H-h+1)
    ]
    if not placements:
        return 0, 0
    rows, cols = zip(*((i, z) for i, cells in enumerate(placements) for z in cells))
    mat = coo_matrix((-np.ones(len(rows)), (rows, cols)),
                     shape=(len(placements), W*H)).tocsr()
    with catch_warnings():
        simplefilter('ignore', OptimizeWarning)
        res = linprog(np.ones(W*H), A_ub=mat, b_ub=-np.ones(len(placements)),
                      method='highs', options={'threads': 1})
    if not res.success:
        raise ArithmeticError((W, H, a, b, res.message))
    prices = [max(0, round(float(t) * 2**32)) for t in res.x]
    least = min(sum(prices[z] for z in cells) for cells in placements)
    if least <= 0 or sum(prices) >= n * least:
        raise ArithmeticError((W, H, a, b, sum(prices), n*least))
    return len(placements), sum(z > 0 for z in prices)


def main():
    counts = Counter()
    for a in range(1, 9):
        for b in range(a, 11):
            if gcd(a, b) != 1:
                continue
            for W in range(1, 17):
                for H in range(W, 17):
                    n, rem = divmod(W*H - 2, a*b)
                    if rem or n < 1 or two_deficit(W, H, a, b, n) is not None:
                        continue
                    amount, positive = certify(W, H, a, b, n)
                    counts['nonempty' if amount else 'empty'] += 1
                    counts['prices'] += positive
                    counts['placements'] += amount
    print('Small negative cases', dict(counts))
    extras= [(3,4,q) for q in range(1,6)]+[(3,7,1),(3,7,2)]
    total=0
    for a, b, q in extras:
        W = 3*b*q + 2
        H = 3*b + 1
        n = (W*H-2)//(a*b)
        assert two_deficit(W,H,a,b,n) is None
        amount, positive = certify(W,H,a,b,n)
        total += amount
        print((W,H,a,b,n), 'checked prices', positive, 'placements', amount)
    print(len(extras), 'tie probes checking', total, 'placement inequalities')


if __name__ == '__main__':
    main()
