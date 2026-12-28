"""Independent elementary checks and the local three-exchange construction."""

from itertools import combinations, product

from switches import Disk, cartesian, components, determinant, key, relink


def direct(d, c, k, X, pair_color=None):
    """Enumerate trees and actual disjoint host assignments without parity groups."""
    best = (float("inf"), None)
    tests = 0
    for I in combinations(sorted(X), k - 1):
        labels = tuple(range(k))
        for x in I:
            labels = relink(labels, *X[x].link)
            if not labels:
                break
        if labels is None:
            continue
        tests += 1
        final = d.toggle(c, I)
        graph = d.contour(final)
        assert len(set(components(graph).values())) == 1
        missing = set(range(len(d.D))) - graph.keys()
        hosts = {
            i: {
                j for e in combinations(d.D[i], 2) if e in d.moves for j in d.E[e] if j in graph
            }
            for i in missing
        }
        joint = []
        for i, j in combinations(missing, 2):
            left, right = set(d.D[i]), set(d.D[j])
            if len(left & right) != 2:
                continue
            (x,) = left - right
            (y,) = right - left
            if final[x] != pair_color:
                continue
            corners = d.paired_corners(x, y, *sorted(left & right))
            if corners:
                A, B, r, s = corners
                joint.append((i, j, d.D.index(key(x, A, r)), d.D.index(key(y, B, s))))
        for active in product((False, True), repeat=len(joint)):
            used = [t for on, group in zip(active, joint) if on for t in group]
            if len(used) != len(set(used)):
                continue
            rest = missing - set(used)
            choices = [hosts[i] - set(used) for i in rest]
            if not any(len(set(z)) == len(z) for z in product(*choices)):
                continue
            cost = len(rest) + 3 * sum(active)
            if cost < best[0]:
                best = (cost, I)
    return tests, best


def hull(points):
    points = cartesian(points)
    facets = set()
    for t in combinations(range(len(points)), 3):
        signs = [determinant(*(points[i] for i in t), q) for q in points]
        if not min(signs) < 0 < max(signs):
            facets.add(frozenset(i for i, v in enumerate(signs) if v == 0))
    return facets


def disk(points, p, rng=None):
    F = hull(points)
    if any(
        frozenset.intersection(*(s for s in F if i in s)) != {i} for i in range(len(points))
    ):
        return None
    edges = {a & b for a, b in combinations(F, 2) if len(a & b) == 2}
    T = []
    for f in sorted(F, key=sorted):
        if p in f:
            continue
        q = min(f) if rng is None else rng.choice(sorted(f))
        T.extend(key(q, *e) for e in sorted(edges, key=sorted) if q not in e and e <= f)
    return Disk(points, p, T)


P = [
    (0, 0, 100),
    (-3, -3, 12),
    (3, -3, 12),
    (-3, 3, 12),
    (3, 3, 12),
    (-2, 0, 0),
    (2, 0, 0),
    (0, -1, 2),
    (0, 1, 2),
    (0, -2, 6),
    (0, 2, 6),
]


def flip(d, cells, face):
    a, b, c = face
    T, U = [t for t in cells if set(face) <= set(t)]
    v, w = sorted(set(T) ^ set(U))
    sides = [d.det(v, w, r, s) for r, s in ((a, b), (b, c), (c, a))]
    assert min(sides) > 0 or max(sides) < 0
    new = {key(v, w, r, s) for r, s in combinations(face, 2)}
    assert new.isdisjoint(cells)
    return (cells - {T, U}) | new


def cycle(G):
    assert all(len(E) == 2 for E in G.values())
    prev = None
    a = min(G)
    order = []
    while a not in order:
        order.append(a)
        prev, a = a, min(set(G[a]) - {prev})
    assert a == order[0] and len(order) == len(G)
    return order


def reroute(d, c, chosen, x, y, A, B, r, s):
    p = d.p
    H = d.contour(d.toggle(c, chosen))
    assert not d.rim_marks(c)
    J = {key(p, *d.D[i]): {key(p, *d.D[j]) for j in ns} for i, ns in H.items()}
    a0, a1, a2 = key(p, x, y, r), key(p, A, y, r), key(x, A, y, r)
    b0, b1, b2 = key(p, y, x, s), key(p, B, x, s), key(y, B, x, s)
    z = key(x, y, A, B)

    def link(u, v):
        assert len(set(u) & set(v)) == 3
        J.setdefault(u, set()).add(v)
        J.setdefault(v, set()).add(u)

    for old, which, extras in ((key(p, x, A, r), x, (a0, a1)), (key(p, y, B, s), y, (b0, b1))):
        for n in J.pop(old):
            J[n].remove(old)
            link(n, extras[int(which not in n)])
    link(a0, b0)
    for first, nxt in ((a1, a2), (a2, z), (z, b2), (b2, b1)):
        link(first, nxt)
    allcells = {key(p, *t) for t in d.D}
    moves = [(p, A, B), (p, x, A), (p, y, B)]
    for f in moves:
        allcells = flip(d, allcells, f)
    assert set(J) == allcells
    return dict(
        points=d.P,
        disk=d.D,
        apex=p,
        color1=sorted(x for x, b in c.items() if b),
        switches=sorted(chosen),
        moves=moves,
        order=cycle(J),
    )


def specimen():
    d = disk(P, 0)
    c = {i: int(i in (5, 6, 9, 10)) for i in d.N}
    k, X = d.analyze(c)
    assert k == 3 and set(X) == {7, 8}
    assert all(C.base == (5, 6) and C.central and not C.side for C in X.values())
    assert d.solve(c) is None
    assert direct(d, c, k, X) == (1, (float("inf"), None))
    return reroute(d, c, set(X), 7, 8, 5, 6, 1, 4)
