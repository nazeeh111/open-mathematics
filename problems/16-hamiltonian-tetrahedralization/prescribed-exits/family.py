"""Build the sharp examples and verify three marked traversals on each one."""
from collections import Counter
from itertools import combinations
import argparse

from local import AXES, Q, cell, cone, facets_of, hull, incidence, mesh, neighbors
from local import orient, path, ring, scaled, switch

if not __debug__:
    raise RuntimeError("Enable assertions when replaying the certificates.")


def quad(j, i):
    """The cyclic order begins at the outer ring of belt j."""
    return (4*j+i+2, 4*j+(i+1)%4+2, 4*j+(i+1)%4+6, 4*j+i+6)


def bary(a, b, c, d):
    return tuple(c*x+d*y for x, y in zip(a, b))


def check_scaling(m, coefficients):
    """Verify the constant and linear coefficients of every coordinate."""
    d, e = 3*2**(2*m+4), 3*2**(4*m+4)
    assert 24*(4*d)**2*(4*e) < 2**(8*m+40)
    for base, slope in coefficients:
        for v, w, scale in zip(base, slope, (d, d, e)):
            assert (v*scale).denominator == (w*scale).denominator == 1
            assert abs(v) <= 2 and abs(w) <= 2


def host(m):
    assert m >= 1
    P = [(0, 0, -1), (0, 0, 1)]
    for j in range(2*m):
        P.extend((Q(a, 2**j), Q(b, 2**j), 1-Q(1, 4**j)) for a, b in AXES)
    faces = []
    nodes = {}
    for i in range(4):
        f = cell(0, *quad(0, i)[:2])
        g = cell(1, *quad(2*m-2, i)[2:])
        faces.extend([f, g])
        nodes[(2*m-1, i)] = g
    for j in range(2*m-1):
        for i in range(4):
            nodes[(j, i)] = quad(j, i)
            if j % 2 or i:
                faces.append(quad(j, i))
    coefficients = [(q, (0, 0, 0)) for q in P]
    panels = {}
    eps = Q(1, 2**(8*m+40))
    for j in range(0, 2*m-1, 2):
        f = quad(j, 0)
        w = f[2:]+f[:2]
        y = bary(P[w[0]], P[w[2]], Q(2, 3), Q(1, 3))
        assert y == bary(P[w[1]], P[w[3]], Q(2, 3), Q(1, 3))
        direction = bary(y, P[0], 1, -1)
        x = len(P)
        coefficients.append((y, direction))
        P.append(bary(y, direction, 1, eps))
        u = tuple(range(x+1, x+5))
        for i in range(4):
            foot = bary(P[w[i]], y, Q(1, 2), Q(1, 2))
            coefficients.append((foot, tuple(3*s/4 for s in direction)))
            P.append(bary(foot, direction, 1, 3*eps/4))
        for a, b in ring(list(range(4))):
            faces.extend([(x, u[a], u[b]), (u[a], u[b], w[b], w[a])])
        panels[(j, 0)] = x, u, w
    assert len(P) == len(coefficients) == 13*m+2
    check_scaling(m, coefficients)
    for q, (base, slope) in zip(P, coefficients):
        assert q == bary(base, slope, 1, eps)
    assert Counter(map(len, faces)) == {3: 4*m+8, 4: 11*m-4}
    return scaled(P), faces, nodes, panels


def order(m):
    rows = []
    for j in range(2*m-1):
        rows.extend([(j, j%2), (j, 1-j%2)])
    rows.extend([(2*m-1, i) for i in (1, 0, 3, 2)])
    for j in reversed(range(2*m-1)):
        rows.extend([(j, 2+j%2), (j, 3-j%2)])
    return rows


def ordinary(poly, entering, leaving):
    if len(poly) == 3:
        return [cone(poly)]
    shared, = set(entering) & set(leaving)
    across = poly[(poly.index(shared)+2)%4]
    return [cone((*entering, across)), cone((*leaving, across))]


def panel(x, u, w):
    t = [cell(0, x, u[i], u[j]) for i, j in ring(list(range(4)))]
    a = [cell(0, u[i], u[j], w[i]) for i, j in ring(list(range(4)))]
    b = [cell(0, u[j], w[i], w[j]) for i, j in ring(list(range(4)))]
    plain = [b[2], a[2], b[1], a[1], b[0], a[0],
             t[0], t[1], t[2], t[3], a[3], b[3]]
    prefix = [b[2], a[3], t[3], t[2], a[2], b[1]]
    suffix = [b[3]]
    k = cell(0, u[0], w[0], w[1])
    d = cell(0, u[0], u[1], w[1])
    old = [a[1], b[0], a[0]]
    flat = [a[1], t[1], t[0], d, k]
    gain = [cell(0, u[2], x, w[1]), cell(u[1], u[2], x, w[1]),
            cell(u[1], u[0], x, w[1]), cell(0, u[0], x, w[1]), k]
    return (t, a, b), (plain, prefix+old+suffix, prefix+flat+suffix, prefix+gain+suffix)


def check_panels(P, cells, panels, surface):
    disp = neighbors(tuple(i for i in t if i) for t in cells)
    tips = [x for x, _, _ in panels.values()]
    for x, y in combinations(tips, 2):
        assert not (disp[x] & disp[y])
        assert all(b not in disp[a] for a in disp[x] for b in disp[y])
    inc = incidence(cells)
    guards = set()
    for x, u, w in panels.values():
        assert set(disp[x]) == set(u) and set(surface[x]) == set(u)
        (t, a, b), _ = panel(x, u, w)
        for i, j in ring(list(range(4))):
            assert len(disp[u[i]]) == 5 and len(surface[u[i]]) == 4
            assert not orient(P, 0, x, u[i], w[i])
            assert not orient(P, 0, u[i], x, u[(i+2)%4])
            # Every old wall of t[i] is blocked by an alignment.
            for f in facets_of(t[i]):
                if 0 not in f:
                    continue
                c, d = inc[f]
                tests = [orient(P, 0, c, d, s) for s in f if s]
                assert tests[0]*tests[1] == 0
            assert set(inc[cell(0, u[i], u[j])]) == {x, w[i]}
            assert b[i] in cells
        K = set(t+a)
        assert K <= cells
        labels = set().union(*map(set, K)) - {0}
        assert not guards & labels
        guards.update(labels)
        for i in range(4):
            old = [t[i], t[(i+1)%4], a[i], a[(i+1)%4], b[i]]
            dual = [sum(len(set(s) & set(r)) == 3 for s in old) for r in old]
            assert dual == [2]*5
            assert len(set(a[i]) & set(a[(i+1)%4])) == 2


def check_connectivity(adj):
    """Delete each set of up to three vertices of the true graph."""
    vertices = set(adj)
    for k in range(4):
        for deleted in combinations(sorted(vertices), k):
            left = vertices.difference(deleted)
            todo = [left.pop()]
            while todo:
                for u in adj[todo.pop()]:
                    if u in left:
                        left.remove(u)
                        todo.append(u)
            assert not left


def verify(m):
    P, facets, nodes, panels = host(m)
    volume, adj = hull(P, facets)
    assert min(map(len, adj.values())) == 4 and max(map(len, adj.values())) == 5
    if m <= 3:
        check_connectivity(adj)
    labels = order(m)
    assert len(labels) == len(nodes) and set(labels) == set(nodes)
    row = [nodes[i] for i in labels]
    start = cell(0, *quad(0, 0)[:2])
    stop = cell(0, *quad(0, 3)[:2])
    ways = [[] for _ in range(4)]
    omit = set()
    for j, key in enumerate(labels):
        entering = cell(*(set(row[j]) & set(row[j-1]))) if j else start[1:]
        leaving = cell(*(set(row[j]) & set(row[j+1]))) if j+1 < len(row) else stop[1:]
        assert len(entering) == len(leaving) == 2 and entering != leaving
        if key not in panels:
            local = ordinary(row[j], entering, leaving)
            for r in ways:
                r.extend(local)
            continue
        x, u, w = panels[key]
        assert entering == cell(w[2], w[3]) and leaving == cell(w[3], w[0])
        (t, a, b), orders = panel(x, u, w)
        omit.update(t[:2])
        for r, add in zip(ways, orders):
            r.extend(add)
    plain, partial, flat, gain = ways
    initial = set(plain)
    assert len(initial) == 26*m-4
    original = mesh(P, facets, volume, initial)
    assert start in original and stop in original
    path(plain, initial, start, stop)
    path(partial, initial-omit, start, stop)
    assert len(omit) == 2*m
    check_panels(P, initial, panels, adj)
    cells = set(initial)
    for x, u, w in panels.values():
        switch(P, cells, (u[1], w[0]), (u[0], w[1]), (0,))
    after = mesh(P, facets, volume, cells)
    path(flat, cells, start, stop)
    assert all(w[1] not in neighbors(cells)[x] for x, u, w in panels.values())
    for x, u, w in panels.values():
        switch(P, cells, (0, u[1]), (x, w[1]), (u[0], u[2]))
    assert set(mesh(P, facets, volume, cells)) == set(after)
    path(gain, cells, start, stop)
    assert all(w[1] in neighbors(cells)[x] for x, u, w in panels.values())
    print(m, "request," if m == 1 else "requests,", len(P), "vertices,", len(facets), "facets,",
          len(partial), "cells before insertion,", len(gain), "after,",
          max(abs(x).bit_length() for q in P for x in q), "bits")
    return P, facets, panels, ways


def save(name, m):
    P, facets, panels, ways = verify(m)
    with open(name, "x") as out:
        for j, q in enumerate(P):
            print("vertex", j, *q, file=out)
        for f in facets:
            print("facet", *f, file=out)
        for x, u, w in panels.values():
            print("targets", x, *u, *w, file=out)
        for n, order in zip(("initial", "partial", "switch", "gain"), ways):
            for t in order:
                print(n, *t, file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, nargs="?", help="number of requests")
    parser.add_argument("--save", help="write a new text file with all four orders")
    args = parser.parse_args()
    if args.save:
        if args.m is None or args.m <= 0:
            parser.error("--save requires a positive value of m")
        save(args.save, args.m)
    elif args.m is not None:
        if args.m <= 0:
            parser.error("m must be positive")
        verify(args.m)
    else:
        for n in (1, 2, 3, 8, 19):
            verify(n)
