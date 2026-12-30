"""Lift the first figure, a flat version, and the one-move-per-round family."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from patches import orient
from depth import A as P, cell, circuit


def points(q, w):
    d = lcm(*(1+h for h in w.values()))
    return {i: tuple(x*(d//(1+w[i])) for x in (*q[i], 1)) for i in q} | {P: (0, 0, 0)}


def supports(q, w, tri):
    a, b, c = tri
    sign = orient((*q[a], 0), (*q[b], 0), (*q[c], 0), (0, 0, 1))
    assert sign
    h = {i: (*q[i], w[i]) for i in q}
    return [i for i in q if i not in tri
            and sign * orient(h[a], h[b], h[c], h[i]) <= 0]


def replay(q, w, apex, chain, triangles, order, flat=False):
    pts = points(q, w)
    mesh = {cell(P, *t) for t in triangles}
    route = [cell(P, apex, chain[0], chain[-1])]
    before = sum(abs(orient(*(pts[i] for i in c))) for c in mesh)
    for step, (i, k, j) in enumerate(order):
        inside = cell(P, apex, i, j)
        old = {inside, cell(P, i, k, j)}
        left, right = cell(P, apex, i, k), cell(P, apex, k, j)
        middle = cell(apex, i, k, j)
        replacement = [left, middle, right]
        assert old <= mesh and inside in route
        five = tuple(sorted({P, apex, i, k, j}))
        signs = circuit(pts, five)
        if flat and step == 0:
            assert signs is None and orient(*(pts[x] for x in middle)) == 0
            replacement.pop(1)
            # The diagonals are the two crossing chords in this true facet.
            a, b, c, d = [q[x] for x in (apex, i, k, j)]
            def area(x, y, z):
                return orient((*x, 0), (*y, 0), (*z, 0), (0, 0, 1))
            assert area(a, c, b)*area(a, c, d) < 0
            assert area(b, d, a)*area(b, d, c) < 0
        else:
            assert signs in ((old, set(replacement)), (set(replacement), old))
        pos = route.index(inside)
        enter = set(inside) & set(route[pos-1]) if pos else {P, apex, chain[0]}
        leave = (set(inside) & set(route[pos+1]) if pos+1 < len(route)
                 else {P, apex, chain[-1]})
        first, = [t for t in replacement if enter <= set(t)]
        last, = [t for t in replacement if leave <= set(t)]
        assert first != last
        mid = [t for t in replacement if t not in (first, last)]
        route[pos:pos+1] = [first, *mid, last]
        assert mesh.isdisjoint(replacement)
        mesh = (mesh-old) | set(replacement)
    assert len(route) == len(mesh) and set(route) == mesh
    assert all(len(set(u) & set(v)) == 3 for u, v in zip(route, route[1:]))
    assert {P, apex, chain[0]} <= set(route[0])
    assert {P, apex, chain[-1]} <= set(route[-1])
    assert sum(abs(orient(*(pts[i] for i in c))) for c in mesh) == before
    return mesh


def figure():
    q = dict(enumerate([(0, 0), (330, 0), (262, 76), (320, 185),
                        (180, 150), (110, 240), (0, 190)]))
    triangles = [(0, 1, 6), (1, 2, 6), (2, 4, 6), (2, 3, 4), (4, 5, 6)]
    order = [(1, 2, 6), (2, 4, 6), (2, 3, 4), (4, 5, 6)]
    for flat, weights in [(False, [152, 43, 13, 164, 28, 105, 0]),
                          (True, [0, 0, 0, 12, 1, 12, 0])]:
        w = dict(enumerate(weights))
        assert [supports(q, w, t) for t in triangles] == (
            [[2], [0], [], [], []] if flat else [[], [], [], [], []])
        mesh = replay(q, w, 0, list(range(1, 7)), triangles, order, flat)
        assert len(mesh) == (8 if flat else 9)
    print("Figure 1: four strict flips, or one flat switch and three strict flips")


def linear(m):
    h = m*m+1
    b, c = m+1, 0
    q = {i: (i, h+i*i) for i in range(1, m+1)} | {b: (m+1, 0), c: (0, 0)}
    w = {i: Fraction((h+i*i)**2, i) for i in range(1, m+1)} | {b: Fraction(1, 3), c: 0}
    # Multiply all weights by a common positive factor.
    scale = lcm(*(v.denominator for v in w.values()))
    w = {i: int(x*scale) for i, x in w.items()}
    triangles = [(c, i, i+1) for i in range(1, m)] + [(b, c, m)]
    assert all(not supports(q, w, t) for t in triangles)
    pts = points(q, w)
    assert all(orient(*(pts[i] for i in t)) for t in combinations(pts, 4))
    order = [(c, i, i+1) for i in reversed(range(1, m))]
    mesh = replay(q, w, b, list(range(m+1)), triangles, order)
    assert len(mesh) == 2*m-1


if __name__ == "__main__":
    assert __debug__, "Run without -O"
    figure()
    for size in range(2, 17):
        linear(size)
    print("One-move-per-round family: 2 through 16 cones")
