"""Integer and rational tests of shared visits and degree-three insertion.

The first construction uses inverse depths on a convex projection with
up to three runs at a single triangle. The second has the interface side
01 in a polygonal facet. Both tests compare oriented faces and volumes.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, pairwise
from math import prod


def orientation(u, v, w):
    # affine points (t,t^2)
    return (v - u) * (w - u) * (w - v)


P = -1


def simplex(*v):
    return tuple(sorted(v))


def insert(lengths, on):
    starts = [0, lengths[0] + 1, lengths[0] + lengths[1] + 2]
    n = sum(lengths) + 3
    center = simplex(P, *starts)
    old = {center}
    chains = []
    for i, L in enumerate(lengths):
        z = starts[i]
        b = [(z + j + 1) % n for j in range(L + 1)] + [starts[(i + 2) % 3]]
        s = [simplex(P, z, a, c) for a, c in pairwise(b)]
        assert s[-1] == center
        old.update(s[:-1])
        chains.append((z, b, s))
    # Lift affine points to the cone hull with inverse depth a sum of
    # absolute-value hinges, one for every interior diagonal.
    edges = Counter(e for t in old for e in combinations(t[1:], 2))
    diag = [e for e, c in edges.items() if c == 2]
    w = [1 + sum(abs(orientation(i, j, t)) for i, j in diag) for t in range(n)]
    w.append(1)

    @cache
    def determinant(t):
        a, b, c, d = t
        if a == P:
            return -orientation(b, c, d)
        return (
            -w[a] * orientation(b, c, d)
            + w[b] * orientation(a, c, d)
            - w[c] * orientation(a, b, d)
            + w[d] * orientation(a, b, c)
        )

    def signed_faces(mesh):
        shell = Counter()
        for t in mesh:
            d = determinant(t)
            assert d
            for i in range(4):
                shell[t[:i] + t[i + 1 :]] += (-1) ** i * (1 if d > 0 else -1)
        return {f: v for f, v in shell.items() if v}

    def volume(mesh):
        return sum(Fraction(abs(determinant(t)), prod(w[i] for i in t)) for t in mesh)

    for t in old:
        f = t[1:]
        for j in range(-1, n):
            if j not in t[1:]:
                assert (-1) ** sum(i > j for i in f) * determinant(simplex(*f, j)) > 0
    z, b, s = chains[on]
    k = len(b) - 2
    assert k > 0
    mesh = set(old)
    us = []
    vs = []
    for i in range(1, k + 1):
        assert simplex(z, b[i]) in diag
        assert orientation(z, b[i], b[0]) * orientation(z, b[i], b[i + 1]) < 0
        assert orientation(b[0], b[i + 1], z) * orientation(b[0], b[i + 1], b[i]) < 0
        here = {simplex(P, z, b[0], b[i]), s[i]}
        assert here <= mesh
        u = simplex(P, b[0], b[i], b[i + 1])
        v = simplex(z, b[0], b[i], b[i + 1])
        last = simplex(P, z, b[0], b[i + 1])
        repl = {u, v, last}
        assert signed_faces(here) == signed_faces(repl)
        assert volume(here) == volume(repl)
        us.append(u)
        vs.append(v)
        mesh.difference_update(here)
        mesh.update(repl)
    assert signed_faces(old) == signed_faces(mesh)
    assert volume(old) == volume(mesh)
    order = us[::-1] + vs + [last]
    endpoint0 = simplex(P, b[k], b[k + 1])
    endpoint1 = simplex(P, z, b[k + 1])
    for j, (_, _, strg) in enumerate(chains):
        if j == on or not lengths[j]:
            continue
        f = tuple(sorted(set(center) & set(strg[-2])))
        if f == endpoint0:
            order = strg[:-1] + order
        else:
            assert f == endpoint1
            order += strg[:-1][::-1]
    assert len(order) == len(set(order)) == len(mesh) and set(order) == mesh
    assert all(len(set(a) & set(b)) == 3 for a, b in pairwise(order))
    for f, v in signed_faces(old).items():
        if P in f and set(f) <= set(center):
            assert any(set(f) <= set(t) for t in (order[0], order[-1]))


p = -1
x = -2
y = -3
e = -4


def order(*v):
    return tuple(sorted(v))


def degree_three(n):
    rim = list(range(n))
    points = {i: (Fraction(i), Fraction(i * i), Fraction(2)) for i in rim}
    Y = (Fraction(n - 1, 2), Fraction((n - 1) * (2 * n - 1), 6), Fraction(1))
    X = ((1 + Y[0]) / 3, (1 + Y[1]) / 3, Fraction(5, 3) - Fraction(1, 10000))
    eps = Fraction(1, 100000)
    exterior = (
        Fraction(1, 2),
        Fraction(1, 2) - eps,
        2 + (2 - X[2]) * eps / (X[1] - X[0]),
    )
    points.update({x: X, y: Y, e: exterior, p: (Fraction(0), Fraction(0), Fraction(1))})

    def area(a, b, c):
        u, v, _ = points[a]
        i, j, _ = points[b]
        r, s, _ = points[c]
        return (i - u) * (s - v) - (j - v) * (r - u)

    @cache
    def determinant(t):
        return sum(
            (-1) ** (3 - j)
            * points[v][2]
            * (0 if p in t and p != v else area(*[b for b in t if b != v]))
            for j, v in enumerate(t)
        )

    def support(f):
        test = {v: determinant((*f, v)) for v in points if v not in f}
        assert min(test.values()) >= 0 or max(test.values()) <= 0, (f, test)
        return {v for v, d in test.items() if not d}

    assert support((x, 0, 1)) == {e}
    assert not support((x, y, 0)) and not support((x, y, 1))
    for i in range(1, n):
        assert not support((y, i, (i + 1) % n))

    def shell(mesh):
        counts = Counter()
        for t in mesh:
            D = determinant(t)
            assert D
            for j in range(4):
                counts[t[:j] + t[j + 1 :]] += (-1) ** j * (1 if D > 0 else -1)
        return {f: d for f, d in counts.items() if d}

    def volume(mesh):
        return sum(abs(determinant(t)) / prod(points[i][2] for i in t) for t in mesh)

    def check(old, new):
        assert shell(old) == shell(new)
        assert volume(old) == volume(new)

    ring = [order(p, y, i, (i + 1) % n) for i in rim]
    previous = [order(p, x, 0, 1), order(p, x, 1, y), order(p, x, 0, y)]
    extra = order(x, 0, 1, y)
    check(previous, [ring[0], extra])
    for t in [p, *rim[2:]]:
        owner = order(t, 0, 1, y)
        if t != p:
            tris = [(t, a, (a + 1) % n) for a in rim if t not in (a, (a + 1) % n)]
            cols = [order(*tri, apex) for apex in (p, y) for tri in tris]
            assert owner in cols and len(cols) == 2 * (n - 2)
            check(ring, cols)
        after = [order(x, t, a, b) for a, b in combinations((0, 1, y), 2)]
        check([extra, owner], after)
        assert all(len(set(a) & set(b)) == 3 for a, b in combinations(after, 2))
    print(
        "q",
        n,
        "verified true degree-3 spokes, 01 a facet diagonal,",
        n - 1,
        "possible owners",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    for n in range(3, 10):
        degree_three(n)
    count = 0
    for a in [1, 2, 4, 11, 32, 64]:
        for b in [0, 1, 5]:
            for c in [0, 1, 7]:
                for i, L in enumerate((a, b, c)):
                    if L:
                        insert([a, b, c], i)
                        count += 1
    print(
        count,
        "exact chain tests passed for one, two and three simultaneous assignments, through 64 sectors",
    )
