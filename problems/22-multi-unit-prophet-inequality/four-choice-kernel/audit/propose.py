"""Optional numerical search for finite certificates.

The output is a proposal only. Use the exact checkers on the proposed
file before interpreting any of its entries as a bound.
"""
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

D = 10**16


def read(line):
    raw = list(map(int, line.split()))
    n, target, d = raw[:3]
    if len(raw) != 3 + 12*(n-4):
        raise ValueError('incorrect proposal size')
    it = iter(raw[3:])
    cells = list(zip(it, it, it))
    return n, target, d, cells


def lines(n, d, cells):
    """Return two adjacent-cell coefficients at a time."""
    M = n-4
    values = {j: v for j, p, v in cells}
    for j, p, v in cells:
        a = 0 if j <= M else values[j-M]
        b = d if j == 1 else 2*d if j == M+1 else 3*d if j == 2*M+1 else 4*d if j == 3*M+1 else values[j-1]
        yield v-b, b-a


def adjust(n, cells):
    """Keep the endpoints. Find a normalized table with ordered slopes,
    minimizing the sum of downward corrections needed for continuity.
    """
    M = n-4
    count = 4*M+1
    E = np.identity(count)
    zero = np.zeros(count)

    def take(j):
        return zero if j <= M else E[j-M]

    def skip(j):
        if j == 0:
            return zero
        if j == 1:
            return E[0]
        if j == M+1:
            return 2*E[0]
        if j == 2*M+1:
            return 3*E[0]
        if j == 3*M+1:
            return 4*E[0]
        return E[j-1]

    ids = [j for j, p, v in cells] + [0]
    jumps, slopes = [], []
    for (j, p, v), k in zip(cells, ids[1:]):
        slopes.append((skip(j)-take(j)) - (skip(k)-take(k)))
        jumps.append((E[j]-skip(j)) - (E[k]-skip(k)) + (p/D)*slopes[-1])
    J, S = np.array(jumps), np.array(slopes)
    I = np.diff(E, axis=0)
    constraints = np.r_[np.c_[J, I], np.c_[-J, -I], np.c_[-S, np.zeros_like(S)]]
    objective = np.r_[zero, np.ones(count)]
    bounds = [(0, 1)]*(count-1)+[(1, 1)]+[(0, None)]*count
    result = linprog(objective, csr_matrix(constraints), np.zeros(len(constraints)), bounds=bounds,
                     options={'primal_feasibility_tolerance': 1e-10,
                              'dual_feasibility_tolerance': 1e-10})
    if not result.success:
        raise RuntimeError(result.message)
    heights = [round(float(x)*D) for x in result.x[:count]]
    changes = [max(0, round(float(x)*D)) for x in result.x[count:]]
    if changes[-1] != 0:
        raise ArithmeticError('the forced line was changed')
    return heights[0], [(j, p, heights[j], c) for (j, p, v), c in zip(cells, changes[:-1])]


def proposals(first, second):
    n, target, d, cells = read(first)
    slopes = [s for _, s in lines(n, d, cells)]
    if all(u >= v for u, v in zip(slopes, slopes[1:])):
        return n, target, d, [(j, p, v, 0) for j, p, v in cells]
    trials = []
    for row in (first, second):
        horizon, value, _, cells = read(row)
        if horizon != n:
            raise ValueError('inconsistent horizon')
        height, records = adjust(n, cells)
        trials.append((sum(v[-1] for v in records), (n, value, height, records)))
    return min(trials)[1]


def generate(first, second):
    lhs = first.read_text().splitlines()
    rhs = second.read_text().splitlines()
    if len(lhs) != 115 or len(rhs) != 115:
        raise ValueError('expect exactly the 115 finite horizons')
    count = 0
    for x, y in zip(lhs, rhs):
        n, v, height, cells = proposals(x, y)
        count += any(chip[-1] > 0 for chip in cells)
        print(n, v, height, *(a for chip in cells for a in chip),flush=True)
    print('Horizons with a downward correction', count, file=sys.stderr)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('expected paths for the 14- and 13-pass tables')
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
