"""Optimize allowable pointing error under a score floor and a risk ceiling.

Use for a real critical array with 2d-2 fixed unit directions. Specify a
strictly positive feasible margin and a risk test with one positive and
d-1 negative eigenvalues. Verification uses only rational arithmetic.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

from cap import decide, forms
from check_aim import verify_aim
from complete import move, read, require, rounded, save, unit
from verify import pivot_test


def pair(q):
    return [q.numerator, q.denominator]


class Caps:
    """Each quadratic constraint chooses one of two opposite convex cones."""

    def __init__(self, tests):
        self.Q = np.array([q for _, q in tests], dtype=float)
        self.values, columns = np.linalg.eigh(self.Q)
        self.axes = columns.transpose(0, 2, 1).copy()
        require(np.all(self.values[:, -1] > 0) and np.all(self.values[:, -2] < 0),
                'a form lacks the required signature, change the risk ceiling')
        self.n = len(tests)

    def orient(self, toward):
        negative = self.axes[:, -1]@unit(toward) < 0
        self.axes[negative, -1] *= -1

    def witness(self, i, x, side):
        # Compute a unit supporting normal. For an interior point,
        # the nearest boundary solves a scalar equation in the shift.
        V, s = self.axes[i], self.values[i]
        a = V@x
        if side*a[-1] <= 0:
            return side*V[-1]
        if s@(a*a) <= 0:
            b = -s[:-1]*a[:-1]
            return unit(side*V[-1]-(b@V[:-1])/np.sqrt(s[-1]*(b@a[:-1])))
        # Avoid a zero coefficient at the pole of the scalar equation.
        if abs(a[0]) < 1e-9:
            a[0] = 1e-9
        def value(t):
            return s@((a/(1+t*s))**2)
        top = (-1/s[0])*(1-2e-15)
        alpha = brentq(value, 0., top, xtol=1e-16, rtol=1e-15)
        return unit((s*a/(1+alpha*s))@V)

    def worst(self, x):
        return min(x@self.witness(i, x, 1 if x@self.axes[i, -1] >= 0 else -1)
                   for i in range(self.n))

    def attempt(self, sine):
        signs = np.zeros(self.n)
        nodes = []

        def leaf(support):
            normals, ids, weights = support
            terms = []
            for i, v, w in zip(ids, normals, weights, strict=True):
                if w > 1e-12:
                    # Move into the open dual cone before rounding.
                    p = v + 1e-10*signs[i]*self.axes[i, -1]
                    terms.append([int(i), *(round(float(y)*1e25*w) for y in p)])
            return terms

        def visit(i, side, support):
            signs[i] = side
            for _ in range(200):
                v, _, w = support
                b = w@v
                length = np.linalg.norm(b)
                if length < sine-1e-12:
                    nodes.append(leaf(support))
                    signs[i] = 0
                    return None
                x = b/length
                cost, label, vec = min((x@u, int(j), u)
                                       for j in np.flatnonzero(signs)
                                       for u in [self.witness(j, x, signs[j])])
                if cost < sine-5e-12:
                    support = move(support, label, vec)
                    continue
                free = [(x@self.witness(j, x, 1 if x@self.axes[j, -1] >= 0 else -1), int(j))
                        for j in np.flatnonzero(signs == 0)]
                if not free or min(free)[0] >= sine-5e-12:
                    return x
                label = min(free)[1]
                nodes.append(label)
                for other in (-1, 1):
                    y = visit(label, other, support)
                    if y is not None:
                        return y
                signs[i] = 0
                return None
            raise ArithmeticError('angular search stalled, try a coarser scale')

        x = visit(0, 1, (self.axes[:1, -1], [0], np.ones(1)))
        return x, nodes


def chord(s):
    return 2*np.sin(.5*np.arcsin(np.clip(s, -1., 1.)))


def optimize(rows, level, risk, scale=10**6):
    require(len(rows) == 2*len(rows[0])-2 and 10**3 <= scale <= 10**8, 'inputs or scale')
    for subset in combinations(rows, len(rows[0])):
        require(pivot_test(subset, level.numerator, level.denominator), 'fixed score too small')
    tests = list(forms(rows, level, risk))
    search = Caps(tests)
    lo, hi, best = 0., 1., None
    for _ in range(64):
        if (chord(hi)-chord(lo))*scale < .4:
            break
        trial = (hi+lo)/2
        x, _ = search.attempt(trial)
        if x is None:
            hi = trial
        else:
            score = search.worst(x)
            if score > lo:
                best, lo = x, score
            else:
                raise ArithmeticError('no progress')
    require(best is not None, 'no positive radius found')
    center = rounded(best)
    lower = F(int(scale*chord(lo))-1, scale)
    upper = F(int(scale*chord(hi))+2, scale)
    require(lower > 0 and upper**2 < 2 and upper-lower <= F(4, scale), 'try another scale')
    search.orient(center)
    y, nodes = search.attempt(float(upper)*np.sqrt(float(1-upper**2/4)))
    require(y is None, 'no proof at upper endpoint')
    multipliers = [decide(A, center, lower) for _, A in tests]
    require(all(isinstance(p, F) for p in multipliers), 'no proof at lower endpoint')
    out = dict(format='bw-aim-v1', fixed=rows, added=center, level=pair(level),
               risk=pair(risk), lo=pair(lower), hi=pair(upper), nodes=nodes,
               multipliers=list(map(pair, multipliers)))
    verify_aim(out)
    return out


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', type=Path, help='JSON array record containing fixed directions')
    p.add_argument('output', type=Path)
    p.add_argument('--level', required=True, type=F, help='score below the old score')
    p.add_argument('--risk', required=True, type=F, help='ceiling on the leading coefficient')
    p.add_argument('--scale', default=10**6, type=int)
    args = p.parse_args()
    require(not args.output.exists(), 'choose a new output path')
    ans = optimize(read(args.input)['fixed'], args.level, args.risk, args.scale)
    save(args.output, ans)
    a, b, count = verify_aim(read(args.output))
    print(f'{a} <= optimal chord radius < {b}, {count} terminal cases')
