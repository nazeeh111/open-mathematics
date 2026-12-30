"""Exact predicates and local replacements for Prescribed exits."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Enable assertions when replaying the certificates.")


def cell(*indices):
    assert len(indices) == len(set(indices))
    return tuple(sorted(indices))


def ring(L):
    for a, b in zip(L, L[1:] + L[:1]):
        yield a, b


def facets_of(t):
    return combinations(t, len(t)-1)


def opposite(t, f):
    u, = set(t) - set(f)
    return u


def incidence(cells):
    result = defaultdict(list)
    for t in cells:
        for f in facets_of(t):
            result[f].append(opposite(t, f))
    return dict(result)


def cone(triangle):
    return cell(0, *triangle)


def neighbors(simplices):
    edges = defaultdict(set)
    for t in simplices:
        for a, b in combinations(t, 2):
            edges[a].add(b)
            edges[b].add(a)
    return dict(edges)


def orient(P, i, j, k, l):
    def vector(r):
        return (u-v for u, v in zip(P[r], P[i]))
    a, b, c = vector(j)
    u, v, w = vector(k)
    x, y, z = vector(l)
    return a*(v*z-w*y) + b*(w*x-u*z) + c*(u*y-v*x)


def sign(x):
    return (x > 0) - (x < 0)


def scaled(points):
    M = lcm(*(x.denominator for q in points for x in q))
    nums = [tuple(int(x*M) for x in q) for q in points]
    factor = gcd(*(x for q in nums for x in q))
    return [tuple(x//factor for x in q) for q in nums]


def hull(points, facets):
    edges = Counter()
    vertex_set = set(range(len(points)))
    volume = 0
    for f in facets:
        outside = vertex_set - set(f)
        assert outside and len(set(f)) == len(f)
        x, y, z = f[:3]
        orient0 = sign(orient(points, x, y, z, min(outside)))
        assert orient0
        assert all(not orient(points, x, y, z, j) for j in f)
        assert all(sign(orient(points, x, y, z, j)) == orient0 for j in outside)
        for i, j in ring(f):
            edges[cell(i, j)] += 1
            assert all(sign(orient(points, i, j, k, min(outside))) == orient0
                       for k in f if k != i and k != j)
        for i in range(1, len(f)-1):
            volume += abs(orient(points, *[f[0], f[i], f[i+1]], 0))
    assert set(edges.values()) == {2} and len(facets)-len(edges)+len(points) == 2
    assert set(neighbors(edges)) == vertex_set
    return volume, neighbors(edges)


def mesh(P, facets, volume, cells):
    inc = incidence(cells)
    boundary = []
    assert sum(abs(orient(P, *t)) for t in cells) == volume
    for f, tips in inc.items():
        signs = [sign(orient(P, *f, j)) for j in tips]
        assert all(signs)
        if len(tips) == 1:
            boundary.append(f)
        else:
            assert sorted(signs) == [-1, 1]
    owners = Counter()
    for f in boundary:
        F, = [g for g in facets if set(f) <= set(g)]
        owners[F] += 1
    assert all(owners[g] == len(g)-2 for g in facets)
    assert all(len(u) == 2 for u in incidence(boundary).values())
    return boundary


def path(order, expected, first, last):
    assert len(order) == len(expected) and set(order) == set(expected)
    assert set(first) <= set(order[0]) and set(last) <= set(order[-1])
    assert all(len(set(a)&set(b)) == 3 for a, b in zip(order, order[1:]))


def apply(P, cells, old, new):
    assert old <= cells and not (new & cells)
    assert all(orient(P, *t) for t in new)
    assert sum(abs(orient(P, *t)) for t in new) == sum(abs(orient(P, *t)) for t in old)
    cells.difference_update(old)
    cells.update(new)


def strict(P, cells, face, tips):
    ids = tuple(face) + tuple(tips)
    assert len(set(ids)) == 5
    signs = [(-1)**j * sign(orient(P, *(ids[:j]+ids[j+1:]))) for j in range(5)]
    assert all(signs) and signs == [signs[0]]*3 + [-signs[0]]*2
    old = {cell(*face, u) for u in tips}
    new = {cell(*e, *tips) for e in facets_of(cell(*face))}
    apply(P, cells, old, new)


def switch(P, cells, old, new, peaks):
    """Exchange crossing diagonals in one or two pyramids."""
    a, b = old
    x, y = new
    assert not orient(P, a, b, x, y)
    assert {t for t in cells if set(old) <= set(t)} == {
        cell(a, b, r, u) for r in peaks for u in new}
    assert not any(set(new) <= set(t) for t in cells)
    assert len(peaks) in (1, 2)
    for r in peaks:
        assert orient(P, r, a, b, x)*orient(P, r, a, b, y) < 0
        assert orient(P, r, x, y, a)*orient(P, r, x, y, b) < 0
    if len(peaks) == 2:
        assert orient(P, a, b, x, peaks[0])*orient(P, a, b, x, peaks[1]) < 0
    else:
        # The base must be on the actual boundary.
        assert len({sign(orient(P, a, b, x, j)) for j in range(len(P))}) == 2
    apply(P, cells, {cell(a, b, r, i) for r in peaks for i in new},
          {cell(x, y, r, i) for r in peaks for i in old})


def flat_and_strict():
    for height in (1, 2):
        # The tips x,y lie on a segment meeting the open radial face
        # at height 1 when height=2, and on the base when height=1.
        p, a, b, x, y = range(5)
        P = [(0, 0, 0), (-1, 0, height), (1, 0, height), (0, 1, 1), (0, -1, 1)]
        facets = [(p, a, x), (p, a, y), (p, b, x), (p, b, y)]
        facets.extend([(a, x, b, y)] if height == 1 else [(a, b, x), (a, b, y)])
        volume, _ = hull(P, facets)
        initial = {cell(p, a, b, x), cell(p, a, b, y)}
        mesh(P, facets, volume, initial)
        result = set(initial)
        order = [cell(p, a, x, y), cell(p, b, x, y)]
        if height == 1:
            switch(P, result, (a, b), (x, y), (p,))
        else:
            strict(P, result, (p, a, b), (x, y))
            order.insert(1, cell(a, b, x, y))
        mesh(P, facets, volume, result)
        path(order, result, (p, a, y), (p, b, y))
    print("First moves: flat diagonal and strict forward exchange")


AXES = ((1, 0), (0, 1), (-1, 0), (0, -1))


def longer_face():
    # Add one corner to each of the four outer trapezoids.
    # Only the neighbors of x need true degree at least four.
    p, x = 0, 1
    P = [(0, 0, 20), (0, 0, 0)]
    P.extend((8*a, 8*b, 4) for a, b in AXES)
    P.extend((12*a, 12*b, 8) for a, b in AXES)
    P.extend((7*(a+c), 7*(b+d), 10) for (a, b), (c, d) in ring(AXES))
    facets = []
    cells = set()
    for i, j in ring(list(range(4))):
        a, b, y, w, z = 2+i, 2+j, 6+i, 6+j, 10+i
        facets.extend([(x, a, b), (a, b, w, z, y), (p, y, z), (p, w, z)])
        for f in [(x, a, b), (a, b, y), (b, y, z), (b, z, w)]:
            cells.add(cone(f))
    volume, adj = hull(P, facets)
    assert min(len(adj[i]) for i in adj[x]) == 4
    mesh(P, facets, volume, cells)
    a, b, y, z = 2, 3, 6, 10
    assert not orient(P, p, x, a, y)
    rows = {cell(p, a, b, x), cell(p, a, b, y), cell(p, b, y, z)}
    rest = cells - rows
    switch(P, cells, (b, y), (a, z), (p,))
    strict(P, cells, (p, a, b), (x, z))
    mesh(P, facets, volume, cells)
    path([cell(p, a, y, z), cell(p, a, x, z), cell(a, b, x, z),
          cell(p, b, x, z)], cells-rest, (p, a, y), (p, b, z))
    print("Pentagonal faces: switch followed by strict forward flip")


if __name__ == "__main__":
    flat_and_strict()
    longer_face()
