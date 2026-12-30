"""Exact support, volume, conformity, incidence and traversal tests on coordinates.

Python 3.10+. Integer coordinates throughout. A and B denote the two poles.
The checker also enumerates every central filling avoiding the pole edge
for the four moving rim sites.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations, pairwise
from math import lcm

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

s = frozenset
A, B = -1, -2


def determinant(v, w, x, y):
    i, j, k = [r - t for r, t in zip(v, y)]
    l, m, n = [r - t for r, t in zip(w, y)]
    p, q, r = [r - t for r, t in zip(x, y)]
    return i * (m * r - n * q) - j * (l * r - n * p) + k * (l * q - m * p)


def cones(m, boundary=False):
    n = m + int(boundary)
    return [s((A, B, i, (i + 1) % n)) for i in range(m)]


class Hull:
    """All tested hulls have strictly supporting boundary triangles."""

    def __init__(self, points):
        self.points = points
        self.det = cache(self.det)
        self.circuit = cache(self.circuit)
        self.conforming = cache(self.conforming)
        self.boundary = set()
        for t in combinations(points, 3):
            values = [self.det(t + (u,)) for u in points if u not in t]
            if min(values) >= 0 or max(values) <= 0:
                assert 0 not in values
                self.boundary.add(s(t))
        assert s().union(*self.boundary) == s(points)
        assert len(self.boundary) == 2 * len(points) - 4
        self.volume = sum(abs(self.det((*sorted(t), B))) for t in self.boundary)

    def det(self, t):
        return determinant(*(self.points[v] for v in t))

    def circuit(self, t):
        # Support size 4 if coplanar, 5 if every four points are independent.
        if len(t) == 4:
            if self.det(t):
                return None
            end = (
                next(x for x in self.points if x not in t and self.det(t[:3] + (x,))),
            )
        else:
            end = ()
        d = [(-1) ** i * self.det(t[:i] + t[i + 1 :] + end) for i in range(len(t))]
        if 0 in d:
            return None
        p = s(v for v, w in zip(t, d) if w > 0)
        q = s(t) - p
        assert min(len(p), len(q)) == 2
        return p, q

    def conforming(self, u, v):
        # A forbidden intersection contains opposite sides of an affine circuit.
        pts = sorted(u | v)
        for r in (4, 5):
            for sub in combinations(pts, r):
                split = self.circuit(sub)
                if split:
                    p, q = split
                    if (p <= u and q <= v) or (q <= u and p <= v):
                        return False
        return True

    def valid(self, mesh):
        if len(set(mesh)) != len(mesh):
            return False
        volumes = [abs(self.det(tuple(sorted(u)))) for u in mesh]
        if not all(volumes) or sum(volumes) != self.volume:
            return False
        inc = defaultdict(list)
        for u in mesh:
            for i in u:
                inc[u - {i}].append(i)
        if {f for f in inc if len(inc[f]) == 1} != self.boundary:
            return False
        for f, L in inc.items():
            if len(L) == 1:
                continue
            if (
                len(L) != 2
                or self.det((*sorted(f), L[0])) * self.det((*sorted(f), L[1])) >= 0
            ):
                return False
        return all(self.conforming(u, v) for u, v in combinations(mesh, 2))

    def check(self, mesh):
        assert self.valid(mesh)
        return adjacency(mesh)


def adjacency(mesh):
    return [{j for j, v in enumerate(mesh) if len(v & u) == 3} for u in mesh]


def has_path(mesh):
    adj = adjacency(mesh)

    @cache
    def dfs(u, visited):
        return visited.bit_count() == len(mesh) or any(
            dfs(v, visited | (1 << v)) for v in adj[u] if not visited & (1 << v)
        )

    return any(dfs(u, 1 << u) for u in range(len(mesh)))


def paired_ends():
    P = {
        A: (0, 0, 10),
        B: (0, 0, -10),
        0: (-10, 10, 0),
        1: (0, 20, 0),
        2: (10, 10, 0),
        3: (0, 10, 6),
        4: (0, 10, -6),
        5: (0, -1, 0),
    }
    H = Hull(P)
    inner = Hull({k: q for k, q in P.items() if k < 3})
    ext = [[s((p, i, i + 1, 3 + r)) for i in range(2)] for r, p in enumerate((A, B))]
    ext.append([s((A, B, i, 5)) for i in (0, 2)])
    left, right = cones(2, True)
    good = ext[0][::-1] + [left] + ext[2] + [right] + ext[1][::-1]
    H.check(good)
    assert all(len(x & y) == 3 for x, y in pairwise(good))
    three = [s((A, 0, 1, 2)), s((B, 0, 1, 2)), s((A, B, 0, 2))]
    inner.check([left, right])
    inner.check(three)
    adj = H.check(three + [t for path in ext for t in path])
    for i in range(3):
        j, k = 3 + 2 * i, 4 + 2 * i
        assert adj[j] == {i, k} and adj[k] == {i, j}
    print(
        "Paired ends with two sectors, sixfold volume",
        H.volume,
        "three forced endpoint pairs",
        flush=True,
    )


def even_rim(m):
    t = range(1 - m, m, 2)
    R = lcm(*(4 + x * x for x in t))
    K = 10000
    Q = [(R * (4 - x * x) // (4 + x * x), 4 * R * x // (4 + x * x)) for x in t]
    pts = {A: (0, 0, K * R), B: (0, 0, -K * R)}
    ext = []
    for i, (x, y) in enumerate(Q):
        pts[i] = (K * x, K * y, 0)
        pts[i + m] = ((K // 2 + 1) * x, (K // 2 + 1) * y, (-1) ** i * K * R // 2)
        ext.append([s((m + i, -1 - i % 2, (i + j) % m, i)) for j in (-1, 1)])
    last = m - 2
    f = lambda p, j: s((p, 0, j, j + 1))
    double = [f(p, j) for p in (A, B) for j in range(1, last + 1)]
    for height in (0, 1):
        pts[0] = (*pts[0][:2], height)
        H = Hull(pts.copy())
        inner = Hull({k: q for k, q in pts.items() if k < m})
        assert inner.boundary == {
            s((p, i, (i + 1) % m)) for i in range(m) for p in (A, B)
        }
        for core in [double, cones(m)]:
            inner.check(core)
            graph = H.check([t for path in ext for t in path] + core)
            assert all(len(graph[i]) == 2 and i ^ 1 in graph[i] for i in range(2 * m))
        if height:
            split = H.circuit((B, 0, 1, 2, 3))
            assert set(split) == {s((B, 0, 2)), s((1, 3))}
            path = ext[0][::-1]
            for i in range(last, 0, -1):
                path.append(f(A, i))
                if i % 2 == 0:
                    path.extend(ext[i][::-1])
            path.extend(
                [s(range(4)), s((B, 0, 1, 3))] + ext[1] + [s((B, 1, 2, 3))] + ext[3]
            )
            for i in range(3, last + 1):
                path.append(f(B, i))
                if i % 2 == 0:
                    path.extend(ext[i + 1])
            assert len(path) == 4 * m - 3
            assert all(len(x & y) == 3 for x, y in pairwise(path))
            H.check(path)
            inner.check([u for u in path if max(u) < m])
    print(
        m,
        "sides, axial and common cones before and after, one flip, path length",
        len(path),
        flush=True,
    )


# The four-site motion. Integer labels 4 through 7 are the exterior sites.
R = s(range(4))
V = R | {A, B}
U = V | set(range(4, 8))
axial = [s((A, B, i, (i + 1) % 4)) for i in range(4)]
paths = [[s((4 + i, -1 - i % 2, i, (i + j) % 4)) for j in (-1, 1)] for i in range(4)]
exterior = [t for path in paths for t in path]
lateral = {s((p, i, (i + 1) % 4)) for p in (A, B) for i in range(4)}


def data(t):
    return {
        A: (1, -1, 11),
        B: (-1, 0, -11),
        0: (11, 0, t),
        1: (-1, 13, 0),
        2: (-13, -1, 0),
        3: (1, -13, 0),
        4: (8, 1, 6),
        5: (-1, 7, -7),
        6: (-9, -1, 5),
        7: (0, -8, -6),
    }


def sides(t):
    P = data(t)
    return {s(Z): determinant(*(P[i] for i in Z)) for Z in combinations(sorted(U), 4)}


def support_bounds():
    # Exact minima for the two lines of the support table and the omitted vertices.
    old, new, omitted = [], [], []
    for t in (-1, 1):
        pts = data(t)
        for i in range(4):
            x, y, z, p, q = (i - 1) % 4, i, (i + 1) % 4, -1 - i % 2, 4 + i
            for trip in (
                (p, x, y),
                (p, y, z),
                (q, p, x),
                (q, x, y),
                (q, y, z),
                (q, z, p),
            ):
                for w in U - s(trip):
                    d = (-1) ** i * determinant(*(pts[k] for k in (*trip, w)))
                    if q in trip:
                        new.append(d)
                    elif w == q:
                        omitted.append(d)
                    else:
                        old.append(d)
    assert (min(old), min(new), max(omitted)) == (1116, 97, -97)
    print("Support minima", min(old), min(new), "maximum omitted value", max(omitted))


def motion(t):
    P = data(t)
    inner = Hull({k: P[k] for k in V})
    full = Hull(P)
    assert inner.boundary == lateral
    assert (inner.volume, full.volume) == (13772 - 50 * t, 16337 - 239 * t)
    inner.check(axial)
    full.check(axial + exterior)
    cycle = [t for i in range(4) for t in [axial[i - 1]] + paths[i]]
    assert all(len(u & v) == 3 for u, v in zip(cycle, cycle[1:] + cycle[:1]))
    options = [s(L) for L in combinations(V, 4) if not {A, B} <= s(L)]
    assert len(options) == 9
    valid = []
    for mask in range(1, 1 << len(options)):
        cells = [v for j, v in enumerate(options) if mask & (1 << j)]
        if inner.valid(cells):
            mesh = cells + exterior
            full.check(mesh)
            dual = adjacency(mesh)
            assert all(len(v) == 2 for v in dual[-8:])
            valid.append((len(cells), has_path(mesh)))
            if R in cells:
                opposite = lambda q: (R - {q}) | {-1 - ((q + int(t > 0)) % 2)}
                assert set(cells) == {R} | {opposite(i) for i in range(4)}
            else:
                assert all(((v & R) | ({A, B} - v)) in cells for v in cells)
    assert sorted(valid) == [(4, False)] * 2 + ([(5, t > 0)] if t else [])
    if t > 0:

        def ear(p, i):
            return (R - {(i + 2) % 4}) | {p}

        path = (
            paths[0]
            + [ear(A, 1)]
            + paths[2]
            + [ear(A, 3), R, ear(B, 0)]
            + paths[1]
            + [ear(B, 2)]
            + paths[3]
        )
        assert full.valid(path) and all(len(v & u) == 3 for v, u in pairwise(path))
    print(
        "t",
        t,
        "6-volumes",
        inner.volume,
        full.volume,
        "choices avoiding ab",
        sorted(valid),
    )


if __name__ == "__main__":
    paired_ends()
    lo, mid, hi = map(sides, (-1, 0, 1))
    assert len(lo) == 210
    assert (lo[R], mid[R], hi[R]) == (-340, 0, 340)
    assert min(lo[z] * hi[z] for z in lo if z != R) == 25
    support_bounds()
    print("209 constant nonzero signs. Rim determinant = 340 * t")
    for t in (-1, 0, 1):
        motion(t)
    for m in (4, 6, 8, 10, 12):
        even_rim(m)
