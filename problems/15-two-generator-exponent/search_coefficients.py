#!/usr/bin/env python3
"""Reproduce the 12-row table without reading it. Python 3.10+.

This is only the discovery procedure. The C++ and Lean checks are exhaustive
and do not use the sample, the pivots or the search code.
"""
from functools import lru_cache
from random import Random
from rebuild_certificate import BASIS, H, I, RANK_ONE, SQUARE, inverse, mm, representative

ROWS = sorted({representative(h) for h in H})
QUADRATIC = [m for m in range(256) if m.bit_count() == 2]
MONOMIALS = [(1 << i) | (1 << j) for i in range(8) for j in range(i+1, 8)]
D = len(ROWS)*3*len(QUADRATIC)
B = len(ROWS)*3*len(RANK_ONE)
BLOCK = {(h, j): 3*ROWS.index(representative(h))+j for h in H for j in range(3)}
SUPPORT = [sum(1 << k for k, m in enumerate(QUADRATIC) if y & m == m)
           for y in range(256)]


def paths():
    """Positive tree paths and fundamental loops, in breadth-first order."""
    vertices = [(0, I)]
    paths = {(0, I): []}
    loops = []
    for g in vertices:
        a, h = g
        for j, dest in enumerate(((a ^ h, h), (a, mm(h, 45)), (a, mm(h, 47)))):
            path = paths[g] + [(a, h, j)]
            if dest not in paths:
                vertices.append(dest)
                paths[dest] = path
            else:
                # Costs are halved and reduced modulo two. The order and
                # signs on the return path no longer affect the equation.
                loops.append(path + paths[dest])
    if len(paths) != 15360:
        raise ValueError("the quotient generators did not generate")
    return paths, loops


@lru_cache(maxsize=None)
def high(a, h, j):
    idx = 1 + len(QUADRATIC)*BLOCK[h, j]
    return SUPPORT[mm(inverse(h), a)] << idx


@lru_cache(maxsize=None)
def paired(t, h, j):
    idx = 1 + D + len(RANK_ONE)*BLOCK[h, j]
    return 1 << (idx + RANK_ONE.index(mm(inverse(h), t)))


def parity(a, h):
    return (mm(inverse(h), a) & 3).bit_count() % 2


def equation(r, s, edges):
    """One row, with the constant in bit 0 and all other bits unknown."""
    t = r ^ mm(s, r)
    result = 0
    for a, h, j in edges:
        y, k = r ^ mm(s, a), mm(s, h)
        if j == 0:
            # The four fixed scalar bits come in two pairs. If adding t
            # flips parity, both pairs sum to one. Otherwise the two bits
            # that survive division by two differ by the parity at sr.
            result ^= 1 if parity(t, h) else parity(r ^ t, h)
        result ^= high(a, h, j) ^ high(a ^ t, h, j) ^ high(y, k, j) ^ high(y ^ t, k, j)
        result ^= paired(t, h, j) ^ paired(t, k, j)
    return result


def solve():
    tree, loops = paths()
    images = [(r, s) for s in SQUARE if s != I for r in range(256) if mm(s, r) != r]
    rng = Random(2049)
    pivots = {}
    for i in range(2000 + D + B):
        r, s = rng.choice(images)
        edges = tree[r, s] if i % 4 == 0 else rng.choice(loops)
        row = equation(r, s, edges)
        while row > 1:
            k = row.bit_length() - 1
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
        if row == 1:
            raise ValueError("inconsistent system")
    if len(pivots) != 1914:
        raise ValueError("unexpected pivot count")
    sol = 1
    for k, row in sorted(pivots.items()):
        if (row & sol).bit_count() % 2:
            sol |= 1 << k
    return sol >> 1


def output(sol, h, j):
    block = BLOCK[h, j]
    q = sol >> (len(QUADRATIC)*block)
    u = sum(((q >> QUADRATIC.index(m)) & 1) << k for k, m in enumerate(MONOMIALS))
    b = (sol >> (D + len(RANK_ONE)*block)) & ((1 << len(RANK_ONE)) - 1)
    return u | (b << len(QUADRATIC))


if __name__ == '__main__':
    solution = solve()
    for h in ROWS:
        if output(solution, h, 1):
            raise ValueError("the middle column is not zero")
        print(h, format(output(solution, h, 0), '026x'), format(output(solution, h, 2), '026x'))
