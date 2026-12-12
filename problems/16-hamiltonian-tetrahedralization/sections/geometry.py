"""Exact local constructions for triangular sections. All input indices are zero-based."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent


def points(raw):
    values = [tuple(map(Fraction, x)) for x in raw]
    scale = lcm(*(x.denominator for v in values for x in v))
    return [tuple(int(scale * x) for x in v) for v in values]


def det(P, a, b, c, d):
    (x, y, z), (u, v, w), (i, j, k) = [
        [p - q for p, q in zip(P[t], P[a])] for t in (b, c, d)
    ]
    return x * (v*k - w*j) + y * (w*i - u*k) + z * (u*j - v*i)


def sign(x):
    return (x > 0) - (x < 0)


def facets(P):
    out = set()
    for f in combinations(range(len(P)), 3):
        val = [det(P, *f, i) for i in range(len(P))]
        if min(val) >= 0 or max(val) <= 0:
            out.add(tuple(i for i, s in enumerate(val) if not s))
    return out


def digits(word):
    return tuple(map(int, word))


def oriented(cell, direction):
    assert len(cell) == 4 and len(set(cell)) == 4 and direction in (-1, 1)
    for i in range(4):
        yield cell[:i] + cell[i+1:], direction * (-1)**i


def outer(cells, chi):
    sides = defaultdict(list)
    for c in cells:
        for f, d in oriented(c, chi[c]):
            sides[f].append(d)
    assert all(len(D) == 1 or sorted(D) == [-1, 1] for D in sides.values())
    return {f: D[0] for f, D in sides.items() if len(D) == 1}


def initial(k):
    return [(0, 1, 2, 3)] + [
        tuple(j for j in range(4) if j != i) + (4+i,) for i in range(k)
    ]


def pattern(B):
    """B_i is the vertex shared by the two used sides of the i-th section."""
    return [
        tuple(tuple(j for j in range(4) if j not in (i, omit)) + (4+i,)
              for omit in range(4) if omit not in (i, b))
        for i, b in enumerate(B)
    ]


def catalog():
    for line in (HERE / "routes.txt").read_text().splitlines():
        head, body = line.split(" | ")
        b, *tests = head.split()
        signs = {digits(x[1:]): 1 if x[0] == "+" else -1 for x in tests if x != "."}
        yield digits(b), signs, body.split()


def renamed(B, perm):
    """perm lists the old labels in the new order."""
    assert set(perm[:len(B)]) == set(range(len(B)))
    return tuple(perm.index(B[i]) for i in perm[:len(B)])


def project(B):
    return [p for p in permutations(range(4)) if set(p[:len(B)]) == set(range(len(B)))]


def route(P, B):
    """Three or four prescribed exterior paths about 0123, with tip 4+i at face i.

    Returns a cyclic list of four-tuples and integers indexing exterior paths.
    A None result is allowed only for the proved local obstruction.
    """
    k = len(B)
    assert k in (3, 4) and all(b in range(4) and b != i for i, b in enumerate(B))
    assert len(P) == 4 + k
    ori = sign(det(P, 0, 1, 2, 3))
    chi = {c: ori*sign(det(P, *c)) for c in combinations(range(len(P)), 4)}
    assert ori and all(chi[t] == (-1)**i
                       for i, t in enumerate(initial(k)[1:]))
    assert set(outer(initial(k), chi)) == facets(P)
    rows = list(catalog())
    blocked = False
    for perm in project(B):
        code = renamed(B, perm)
        L = perm + tuple(4+i for i in perm[:k])
        def translate(c):
            return tuple(sorted(L[i] for i in c))
        def signed(c):
            return sign(det(P, *perm))*sign(det(P, *(L[i] for i in c)))
        if code == (1, 0, 0, 1):
            blocked |= (all(signed(digits(s)) == 0 for s in ("0246", "1357", "2567", "3467"))
                        and signed(digits("1456")) <= 0 <= signed(digits("0457")))
        for key, tests, path in rows:
            if key != code or any(signed(t) != s for t, s in tests.items()):
                continue
            return [
                translate(digits(step)) if len(step) == 4 else perm[ord(step)-65]
                for step in path
            ]
    assert blocked
    return None
