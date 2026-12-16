"""Exact rational members of the obstruction family and the larger virtual trees.

Run from the problem directory with unoptimized Python 3.10 or newer.
All rows are homogeneous integers. Work in the moving affine basis (u,v,c)
of the outer triangle as in the proof. Tetrahedra use numerical labels.
"""

import argparse
from functools import cache
from itertools import combinations, pairwise
from math import gcd

from example import CYCLE, P, determinant
from routes import BASE

U, C, POLE = 5, 2, 8
ORIGINAL = [tuple(map(int, t)) for t in CYCLE[4:]+CYCLE[:4]]
REGION = {tuple(map(int, t)) for t in BASE}


def orient(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def cone(i, j, k):
    return tuple(sorted((i, j, k, POLE)))


def next_point(points, v, old):
    u, b, c = (points[i] for i in (U, v, C))
    labels = [i for i in range(len(points)) if i != POLE]
    s = orient(u, b, c)
    assert s
    # A lowered ray through (2, -1/k) in the current chart.
    k = 2
    while True:
        nums = [(2*k*b[i]*u[2]*c[2] - (k-1)*u[i]*b[2]*c[2]
                 - c[i]*u[2]*b[2]) for i in range(3)]
        g = gcd(*nums)
        q = tuple(t//g for t in nums)
        assert q[2] > 0
        assert k*orient(u, b, q)*c[2] == -s*q[2]
        assert orient(u, q, c)*b[2] == 2*s*q[2]
        # Intersection abscissa is > 1 for every old site except u,v.
        if (all(s*orient(b, q, points[i]) > 0 for i in labels if i not in (U, v))
                and all(orient(points[i], points[j], q) for i, j in combinations(labels, 2))):
            break
        k *= 2

    # Put the spatial point near p. Solve the strict supporting inequalities
    # for its last homogeneous coordinate and avoid the finitely many ties.
    w = 1
    bad = set()
    for t in combinations(labels, 3):
        rows = [points[i] for i in t]
        coeff = orient(*rows)
        const = determinant([*rows, (*q, 0)])
        if cone(*t) in old:
            assert coeff
            w = max(w, (-const)//coeff+1)
        if coeff and const % coeff == 0:
            bad.add((-const)//coeff)
        if not coeff:
            assert const
    while w in bad:
        w += 1
    return (*q, w)


def audit(points, path, local, rim):
    labels = list(range(len(points)))

    @cache
    def det(q):
        return determinant([points[i] for i in q])

    def side(f, i):
        return (-1)**sum(j > i for j in f) * det(tuple(sorted((*f, i))))

    flat = [q for q in combinations(labels, 4) if not det(q)]
    assert flat == [(0, 4, 7, 8)]
    hull = set()
    for f in combinations(labels, 3):
        values = [side(f, i) for i in labels if i not in f]
        if max(values) <= 0 or min(values) >= 0:
            assert all(values)
            hull.add(f)
    assert len(hull) == 2*len(labels)-4
    assert set().union(*hull) == set(labels)
    assert {t for t in hull if 6 in t or 7 in t} == {z[:-1] for z in REGION}
    assert {t for t in hull if POLE in t} == {
        tuple(sorted((*e, POLE))) for e in combinations([U, C, labels[-1]], 2)
    }
    assert set(path) == {cone(*f) for f in hull if POLE not in f}
    assert len(path) == len(set(path)) == 2*len(rim)+1
    assert all(len(set(t) & set(v)) == 3 for t, v in pairwise(path))
    assert local <= set(path) and len(local) == len(rim)+2
    ports = {tuple(sorted((POLE, i, j))) for i, j in pairwise([*rim, rim[0]])}
    for f in ports:
        assert sum(set(f) <= set(t) for t in local) == 1
        assert sum(set(f) <= set(t) for t in set(path)-local) == 1


def grow(limit):
    points = P[:9]
    path, local = ORIGINAL.copy(), REGION.copy()
    v, rim = 0, [0, 1, 2, 3, 4, 5]
    for m in range(6, limit+1):
        index = len(points)
        points.append(next_point(points, v, set(path)))
        left = cone(U, v, index)
        right = cone(C, v, index)
        path.extend([left, right] if m % 2 == 0 else [right, left])
        # The last pair stays outside, so the long edge is also an internal port.
        audit(points, path, local, rim)
        print(f"rim {m}: {len(points)} vertices, {len(path)} cells on the full path")
        rim.insert(6, index)
        local.add(left)
        v = index
    return points, path


@cache
def trees(i, j):
    if j == i+1:
        return ((),)
    return tuple(((i, k, j), *a, *b) for k in range(i+1, j)
                 for a in trees(i, k) for b in trees(k, j))


def hit(tree, n):
    # Add labeled port leaves to the virtual dual.
    adj = {t: [] for t in tree}
    for t in tree:
        adj[t].extend(u for u in tree if len(set(t) & set(u)) == 2)
        for i in range(n):
            if i in t and (i+1) % n in t:
                adj[t].append(i)
                assert i not in adj
                adj[i] = [t]
        assert len(adj[t]) == 3

    def route(u, parent=None):
        if u == 4:
            return [u]
        for w in adj[u]:
            if w != parent and (z := route(w, u)) is not None:
                return [u, *z]

    spine = route(0)
    used = {t: [] for t in adj}

    def join(u, w):
        used[u].append(w)
        used[w].append(u)

    def branch(u, parent):
        if isinstance(u, int):
            return
        # At a leaf triangle in the short arc, prefer port 2.
        for w in sorted(adj[u], key=lambda label: label != 2):
            if w == parent:
                continue
            if len(used[u]) < 2:
                join(u, w)
            branch(w, u)

    for a, b in pairwise(spine):
        join(a, b)
    for t in spine[1:-1]:
        for w in adj[t]:
            if w not in spine:
                branch(w, t)
    assert all(len(used[t]) == 2 for t in tree)
    traces = set()
    pairs = []
    for i in range(n):
        if not used[i]:
            continue
        prev, t = i, used[i][0]
        while not isinstance(t, int):
            traces.add(t)
            (w,) = [u for u in used[t] if u != prev]
            prev, t = t, w
        if i < t:
            pairs.append((i, t))
    assert traces == set(tree)
    assert all((i < 5) == (j < 5) for i, j in pairs)
    assert [p for p in pairs if p[0] < 5] in ([(0, 4)], [(0, 4), (1, 2)], [(0, 4), (2, 3)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    opts = argparse.ArgumentParser()
    opts.add_argument("--rim", type=int, default=14)
    opts.add_argument("--trees", type=int, default=10)
    opts.add_argument("--print-data", action="store_true")
    args = opts.parse_args()
    assert min(args.rim, args.trees) >= 6
    pts, cells = grow(args.rim)
    if args.print_data:
        print(pts, cells)
    for size in range(6, args.trees+1):
        family = trees(0, size-1)
        for tree in family:
            hit(tree, size)
        print(f"rim {size}: {len(family)} virtual triangulations excluded")
