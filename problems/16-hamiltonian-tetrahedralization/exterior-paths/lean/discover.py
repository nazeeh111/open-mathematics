"""Reproduce the dual certificate and search for small rational hitting points.

The Lean and Python verifiers do not need this search. All pivoting, plane
tests and exact cover constraints use integer or rational arithmetic.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd

from check import (CELLS, FACES, HULL, INC, RHS, XYZ, capacity, digits,
                   literal, loss, numerators)


def simplex(v=7):
    """Minimize total loss over nonnegative solutions of 35 incidence equations.

    Omit the faces containing v. Coning each remaining face to v makes a
    signed identity matrix and gives an initial feasible basis.
    """
    faces = [f for f in FACES if v not in f]
    initial = [CELLS.index(tuple(sorted((*f, v)))) for f in faces]
    base = initial[:]
    rows = []
    for f, pivot in zip(faces, base):
        side = INC[f][CELLS[pivot]]
        row = [F(side * INC[f].get(t, 0)) for t in CELLS] + [F(side * RHS[f])]
        assert row[-1] >= 0
        rows.append(row)
    assert all(rows[i][b] == int(i == j)
               for i in range(len(rows)) for j, b in enumerate(base))
    costs = [F(loss(t)) for t in CELLS]
    steps = 0
    while True:
        reduced = costs[:] + [F(0)]
        for b, row in zip(base, rows):
            if costs[b]:
                reduced = [x - costs[b] * a for x, a in zip(reduced, row)]
        entering = next((i for i, x in enumerate(reduced[:-1]) if x < 0), None)
        if entering is None:
            break
        k = min((j for j, row in enumerate(rows) if row[entering] > 0),
                key=lambda j: (rows[j][-1] / rows[j][entering], base[j]))
        pivot = rows[k][entering]
        rows[k] = [x / pivot for x in rows[k]]
        for j, row in enumerate(rows):
            if j != k and row[entering]:
                rows[j] = [x - row[entering] * a for x, a in zip(row, rows[k])]
        base[k] = entering
        steps += 1
    prices = {f: (costs[p] - reduced[p]) * INC[f][CELLS[p]]
              for p, f in zip(initial, faces) if costs[p] != reduced[p]}
    assert prices == dict(literal('EightObstruction', 'lossForm'))
    assert -reduced[-1] == 3 == sum(RHS[f] * w for f, w in prices.items())
    for t, residue in zip(CELLS, reduced):
        assert residue == loss(t) - sum(w * INC[f].get(t, 0) for f, w in prices.items())
        assert residue in (0, 1)
    print('Optimal loss 3. Number of pivots', steps)
    print('Dual coefficients', *[(digits(f), int(w)) for f, w in prices.items()])
    return [capacity(t) + int(e) for t, e in zip(CELLS, reduced)]


def plane(f):
    """A homogeneous form with sign matching the oriented incidence row."""
    a, b, c = (XYZ[i] for i in f)
    x, y, z = (v - u for u, v in zip(a, b))
    u, v, w = (v - u for u, v in zip(a, c))
    p, q, r = y*w - z*v, z*u - x*w, x*v - y*u
    return p, q, r, -sum(s*t for s, t in zip((p, q, r), a))


def candidates(d, target):
    """List distinct sets of strict containment for samples of denominator d."""
    eligible = sum(1 << i for i, need in enumerate(target) if need)
    every = (1 << len(CELLS)) - 1
    planes = []
    for f in HULL + [f for f in FACES if f not in HULL]:
        plus = sum(1 << i for i, t in enumerate(CELLS) if INC[f].get(t) == 1)
        minus = sum(1 << i for i, t in enumerate(CELLS) if INC[f].get(t) == -1)
        p, q, r, s = plane(f)
        planes.append((p, q, r, s*d, plus, minus, RHS[f]))
    for x, y, z in product(range(1-d, 5*d), repeat=3):
        if gcd(x, y, z, d) != 1:
            continue
        cells = every
        for p, q, r, s, plus, minus, inward in planes:
            side = p*x + q*y + r*z + s
            if inward and inward*side <= 0:
                break
            if side <= 0:
                cells &= ~plus
            if side >= 0:
                cells &= ~minus
        else:
            if cells and cells & ~eligible == 0:
                yield cells, (x, y, z, d)


def solve(target, pool):
    """A bit in 'once' requests one hit, and a bit in 'twice' a second."""
    once = sum(1 << i for i, n in enumerate(target) if n)
    twice = sum(1 << i for i, n in enumerate(target) if n == 2)
    by_cell = {i: [mask for mask in pool if mask & (1 << i)]
               for i, n in enumerate(target) if n}

    @lru_cache(None)
    def extend(one, two, left):
        if not one or left == 0:
            return () if not one and left == 0 else None
        best = None
        for i, options in by_cell.items():
            if not (one & (1 << i)):
                continue
            usable = [m for m in options if m & ~one == 0]
            if not usable:
                return None
            if best is None or len(best) > len(usable):
                best = usable
        for mask in best:
            tail = extend((one ^ mask) | two, two & ~mask, left - 1)
            if tail is not None:
                return (mask,) + tail
        return None

    return extend(once, twice, 9)


def find_samples(target):
    pool = {}
    for d in range(1, 6):
        for mask, q in candidates(d, target):
            pool.setdefault(mask, q)
        answer = solve(target, pool)
        print('Denominator at most', d, 'gives', len(pool), 'distinct admissible hit sets')
        if answer is not None:
            break
    assert answer is not None
    samples = [pool[m] for m in answer]
    for t, multiplicity in zip(CELLS, target):
        assert sum(min(numerators(q, t)) > 0 for q in samples) == multiplicity
    for q in samples:
        hits = [digits(t) for t in CELLS if min(numerators(q, t)) > 0]
        print(q, *hits)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled')
    find_samples(simplex())
