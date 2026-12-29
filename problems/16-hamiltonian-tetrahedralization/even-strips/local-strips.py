"""Two six-column strips on the same labelled boundary. Exact integer tests.

Run next to exact.py, coord-3.txt and catalogue.txt with Python 3.10+.
"""
from collections import Counter, defaultdict
from itertools import combinations, pairwise
from ast import literal_eval

from exact import Geometry, check_walks, read, surface

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

T, NEIGHBORS = surface()
POINTS = literal_eval(read("coord-3.txt"))
assert len(POINTS) == 27 and POINTS[26] == (0, 0, 20000)
assert all(len(q) == 3 and all(type(x) is int for x in q) for q in POINTS)
F, P, A, B, U, V = 17, 26, 0, 4, 1, 2
assert T[0] == {A, U, V} and T[2] == {B, U, V}
K, M = 6, 10**12
CHAIN = [U, 27, 28, 29, 30, 31, V]


def coordinates(bent):
    # Common denominator for all coordinates including the five new sites.
    scale = K*K*M*M
    pts = [tuple(scale*z for z in q) for q in POINTS]
    for i in range(1, K):
        xyz = []
        for x, y, p, a in zip(POINTS[U], POINTS[V], POINTS[P], POINTS[A]):
            base = ((K-i)*x+i*y)*K*M*M
            xyz.append(base+i*(K-i)*(M*(x-p)+int(bent)*(x-a)))
        pts.append(tuple(xyz))
    return Geometry(pts)


def verify_support(g):
    q = {t for i, t in enumerate(T) if i not in (0, 2)}
    for a in (A, B):
        q.update(frozenset((a, u, v)) for u, v in pairwise(CHAIN))
    expected = (q - {T[F]}) | {(T[F] & T[j]) | {P} for j in NEIGHBORS}
    assert g.hull(len(g.points)) == expected
    for t in q:
        det = [g.det(*t, x) for x in range(len(g.points)) if x != P and x not in t]
        assert min(det) > 0 or max(det) < 0
        assert (g.det(*t, P)*det[0] < 0) == (t == T[F]) and g.det(*t, P) != 0
    assert len(q) == 2*(len(g.points)-1)-4
    return q, expected


def verify_mesh(g, cells, boundary, volume):
    assert len(cells) == len(set(cells))
    assert g.volume6(cells) == volume
    hits = Counter(frozenset(face) for t in cells for face in combinations(t, 3))
    assert set(hits.values()) == {1, 2}
    assert {f for f, degree in hits.items() if degree == 1} == boundary
    for t, u in combinations(cells, 2):
        g.clip(t, u)
        g.clip(u, t)
    return len(cells)*(len(cells)-1)//2


def four_columns(g, cone, boundary):
    # Replace the upper row of the four internal columns by three strict flips.
    y = CHAIN[1:6]
    for i in (3, 2, 1):
        assert g.det(P, A, y[i], y[i-1])*g.det(P, A, y[i], y[4]) < 0
        assert g.det(P, y[i-1], y[4], A)*g.det(P, y[i-1], y[4], y[i]) < 0
    mesh = dict(enumerate(cone))
    for j in (3, 2, 1):
        first, = [i for i, t in mesh.items() if t == {P, A, y[j-1], y[j]}]
        last, = [i for i, t in mesh.items() if t == {P, A, y[j], y[4]}]
        g.exchange(mesh, first, last, max(mesh)+1)
    pairs = verify_mesh(g, list(mesh.values()), boundary, g.volume6(cone))

    part = {"Z": frozenset((P, A, y[0], y[4]))}
    for i in range(1, 5):
        u, v = y[i-1], y[i]
        part[f"B{i}"] = frozenset((P, B, u, v))
        if i < 4:
            part[f"U{i}"] = frozenset((P, u, v, y[4]))
            part[f"V{i}"] = frozenset((A, u, v, y[4]))
    assert len(set(part.values())) == 11 and set(part.values()) <= set(mesh.values())
    orders = [
        "Z V1 U1 B1 B2 U2 V2 V3 U3 B3 B4",
        "B1 B2 B3 B4 U3 V3 V2 U2 U1 V1 Z",
        "B1 B2 U2 U1 V1 V2 V3 U3 B3 B4",
    ]
    assert all(len(part[t] & part[u]) == 3 for t, u in combinations(("B3", "B4", "U3"), 2))
    for i, line in enumerate(orders):
        word = line.split()
        assert len(set(word)) == len(word)
        assert set(word) == set(part) - ({"Z"} if i == 2 else set())
        assert all(len(part[a] & part[b]) == 3 for a, b in pairwise(word))
    assert {P, A, y[0]} <= part["Z"] and {P, A, y[4]} <= part["Z"]
    assert {P, B, y[0]} <= part["B1"] and {P, B, y[4]} <= part["B4"]
    return pairs


def outside(g, cone, boundary):
    # One flip completely outside the strip serves all three pairs of marks.
    # Its existence distinguishes a local obstruction from a failed traversal.
    mesh = {i: t | {P} for i, t in enumerate(T) if i not in (0, 2, F)}
    for r, site in enumerate((A, B)):
        for j, (u, v) in enumerate(pairwise(CHAIN)):
            mesh[100+r*K+j] = frozenset((P, site, u, v))
    assert set(mesh.values()) == set(cone)
    g.exchange(mesh, 27, 28, 200)
    size = verify_mesh(g, list(mesh.values()), boundary, g.volume6(cone))
    walks = []
    assert NEIGHBORS == [11, 22, 12]
    for skip, color in zip(NEIGHBORS, (58889302, 27291182, 26311884), strict=True):
        graph = defaultdict(set)
        labels = dict(mesh)
        labels[F] = T[F] | {P}

        def insert(i, j):
            assert len(labels[i] & labels[j]) == 3 and j not in graph[i]
            graph[i].add(j)
            graph[j].add(i)

        for i, j in combinations(range(48), 2):
            side = T[i] & T[j]
            if len(side) != 2 or (i, j) in ((0, 2), (27, 28)):
                continue
            if sum((color >> x) & 1 for x in side) != 1:
                continue
            face = side | {P}
            owners = [h for h, cell in labels.items() if face <= cell]
            insert(*owners)

        top = list(range(100, 100+K))
        bottom = list(range(100+K, 100+2*K))
        if skip == 11:
            # Same-row passage along the old upper row.
            paths = [[u for j, pair in enumerate(zip(top, bottom))
                      for u in (pair if j % 2 == 0 else reversed(pair))]]
        elif skip == 22:
            paths = [top, bottom]
        else:
            # The two external incidences identify the end of the return.
            if graph[top[0]]:
                paths = [top + bottom[::-1]]
            else:
                paths = [top[::-1] + bottom]
        for path in paths + [[200, 202, 201]]:
            for a, b in pairwise(path):
                insert(a, b)

        assert set(graph) == set(labels) and all(len(row) == 2 for row in graph.values())
        first = next(i for i in NEIGHBORS if i != skip)
        cur, = [u for u in graph[F] if (T[F] & T[first]) | {P} <= labels[u]]
        prev = F
        walk = [skip]
        while cur != F:
            walk.append(cur)
            assert len(walk) <= len(labels)
            prev, cur = cur, next(w for w in graph[cur] if w != prev)
        walks.append(walk)
    check_walks(mesh, T, NEIGHBORS, walks)
    return size


def main():
    d = Geometry(POINTS).det
    assert (d(U, V, P, A), d(U, V, P, B)) == (35281292270, -86045005516)
    assert (d(A, B, P, U), d(A, B, P, V)) == (22906472798, 142853267756)
    assert d(A, B, P, U)*d(A, B, P, V) > 0
    count = 0
    for bent in (False, True):
        g = coordinates(bent)
        q, boundary = verify_support(g)
        cone = sorted((t | {P} for t in q if t != T[F]), key=sorted)
        if bent:
            count += four_columns(g, cone, boundary)
        else:
            assert all(g.det(P, U, V, x) == 0 for x in CHAIN)
            assert all(g.det(A, B, P, x)*d(A, B, P, U) > 0 for x in CHAIN)
            # In the common plane check strict convexity, using a as observer.
            polygon = [P]+CHAIN
            signs = [g.det(i, j, k, A) for i, j, k in combinations(polygon, 3)]
            assert min(signs) > 0 or max(signs) < 0
        count += outside(g, cone, boundary)
    assert count == 5076
    print("Two six-column examples, three local flips, six complete marked walks")
    print(count, "pairs checked by exact clipping")


if __name__ == "__main__":
    main()
