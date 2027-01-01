"""An 81-vertex example. All supporting planes and cells use integers."""

from collections import Counter
from itertools import combinations


def g(i):
    return 1 + i % 32


def r(i):
    return 33 + i % 32


def x(i):
    return 65 + i % 16


def geometry():
    p = 0
    points = [(0, 0, 5000)]
    data = [
        (3000, [(3981, 392), (3828, 1161), (3528, 1886), (3092, 2538),
                (2538, 3092), (1886, 3528), (1161, 3828), (392, 3981)]),
        (0, [(3000, 0), (2942, 585), (2772, 1148), (2494, 1667),
             (2121, 2121), (1667, 2494), (1148, 2772), (585, 2942)]),
        (-1000, [(981, 195), (831, 556), (556, 831), (195, 981)]),
    ]
    for z, arc in data:
        for _ in range(4):
            for i, (a, b) in enumerate(arc):
                dz = 10 if z == -1000 and i in (1, 2) else 0
                points.append((a, b, z + dz))
            arc = [(-b, a) for a, b in arc]
    faces = []
    for i in range(32):
        faces.extend([(p, g(i), g(i + 1)), (g(i), g(i + 1), r(i + 1)),
                      (g(i), r(i), r(i + 1)), (x(i // 2), r(i), r(i + 1))])
        if i % 2 == 0:
            faces.append((x(i // 2 - 1), x(i // 2), r(i)))
    center = []
    for i in range(0, 16, 4):
        faces.append(tuple(x(i + j) for j in range(4)))
        center.extend([x(i), x(i + 3)])
    faces.append(tuple(center))
    return points, faces


def volume(a, b, c, d):
    u, v, w = (q - p for p, q in zip(a, b))
    i, j, k = (q - p for p, q in zip(a, c))
    s, t, r = (q - p for p, q in zip(a, d))
    return u * (j * r - k * t) + v * (k * s - i * r) + w * (i * t - j * s)


def boundary(points, faces):
    # Every listed polygon lies on a supporting plane and has the indicated
    # cyclic order. The incident faces exhaust all edges of each polygon.
    edges = Counter()
    for f in faces:
        values = [volume(*(points[i] for i in f[:3]), v) for v in points]
        assert {i for i, v in enumerate(values) if not v} == set(f)
        assert min(values) == 0 or max(values) == 0
        apex = next(p for p, v in zip(points, values) if v)
        sign = None
        for i, j in zip(f, f[1:] + f[:1]):
            edges[tuple(sorted((i, j)))] += 1
            for u in f:
                if u != i and u != j:
                    z = volume(apex, points[i], points[j], points[u])
                    assert z and sign in (None, z > 0)
                    sign = z > 0
    assert set(edges.values()) == {2}
    assert len(set(map(frozenset, faces))) == len(faces)
    assert len(points) - len(edges) + len(faces) == 2
    assert set().union(*faces) == set(range(len(points)))
    print("Vertices, edges, facets", len(points), len(edges), len(faces))
    return edges


def paths(neighbors):
    """Five vertex-disjoint paths to each nonneighbor of five anchor sites."""
    count = 0
    n = len(neighbors)
    # Vertex v has an incoming copy v and an outgoing copy n + v.
    edges = [{n + i} for i in range(n)] + [set(ns) for ns in neighbors]
    for anchor in range(5):
        start = n + anchor
        for stop in range(n):
            if stop == anchor or stop in neighbors[anchor]:
                continue
            residual = [set(row) for row in edges]
            for _ in range(5):
                previous = {start: start}
                queue = [start]
                for u in queue:
                    if stop in previous:
                        break
                    for v in residual[u]:
                        if v not in previous:
                            previous[v] = u
                            queue.append(v)
                assert stop in previous
                v = stop
                while v != start:
                    u = previous[v]
                    residual[u].remove(v)
                    residual[v].add(u)
                    v = u
            count += 1
    # An integral flow of value five yields five paths with disjoint
    # interiors. At least one anchor survives any four deletions.
    print("Pairs with five disjoint paths", count)


def check_graph(n, faces, edges):
    vertices = set(range(n))
    adj = [set() for _ in vertices]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    paths(adj)
    for i in vertices:
        first = set().union(*(set(f) for f in faces if i in f))
        second = first.union(*(adj[j] for j in first))
        far = vertices - second
        if i == 0:
            assert far == set(map(x, range(16)))
            assert all(len(adj[j] - far) == 3 for j in far)
        # A common pair with two different common neighbors gives a four-cycle.
        assert any(len(adj[u] & adj[v] & far) >= 2 for u, v in combinations(far, 2))
    print("A four-cycle remains beyond two steps at every center")


def triangles(f):
    for i in range(1, len(f) - 1):
        yield f[0], f[i], f[i + 1]


def check_route(points, faces):
    apex = r(1)
    cells = [(apex,) + t for f in faces if apex not in f for t in triangles(f)]
    assert all(len(f) == 3 for f in faces if apex in f)
    orders = [
        0, 2, 3, 6, 5, 4, 9, 10, 11, 12, 7, 8, 139, 17,
        16, 15, 14, 13, 18, 19, 20, 21, 26, 140, 147, 35, 34, 33,
        28, 29, 30, 25, 24, 23, 22, 27, 31, 32, 38, 39, 44, 43,
        42, 37, 36, 40, 41, 47, 48, 53, 141, 142, 148, 149, 150, 144,
        143, 80, 79, 78, 73, 74, 75, 70, 71, 66, 65, 59, 60, 61,
        62, 57, 52, 51, 46, 45, 49, 50, 56, 55, 54, 58, 63, 64,
        69, 68, 67, 72, 76, 77, 83, 84, 89, 88, 93, 98, 97, 102,
        107, 151, 152, 146, 134, 129, 124, 123, 118, 119, 113, 114, 115, 120,
        125, 145, 116, 111, 106, 105, 100, 101, 95, 96, 91, 92, 86, 87,
        82, 81, 85, 90, 94, 99, 103, 104, 110, 109, 108, 112, 117, 121,
        122, 128, 127, 126, 130, 135, 136, 137, 131, 132, 133, 138, 1
    ]
    assert sorted(orders) == list(range(len(cells)))
    for u, v in zip(orders, orders[1:]):
        assert len(set(cells[u]) & set(cells[v])) == 3
    vol = [abs(volume(*(points[i] for i in c))) for c in cells]
    assert min(vol) > 0
    incidence = Counter(frozenset(t) for c in cells for t in combinations(c, 3))
    assert set(incidence.values()) == {1, 2}
    outside = {frozenset(t) for f in faces for t in triangles(f)}
    assert {t for t, count in incidence.items() if count == 1} == outside
    # The origin is strictly interior, verified against all support planes.
    total = 0
    for f in faces:
        a, b, c = (points[i] for i in f[:3])
        test = next(q for j, q in enumerate(points) if j not in f)
        assert volume(a, b, c, test) * volume(a, b, c, (0, 0, 0)) > 0
        total += sum(abs(volume((0, 0, 0), *(points[i] for i in t)))
                     for t in triangles(f))
    assert sum(vol) == total
    print("Cells, transitions, sixfold volume, smallest cell", len(cells),
          len(orders) - 1, total, min(vol))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    points, faces = geometry()
    edges = boundary(points, faces)
    check_graph(len(points), faces, edges)
    check_route(points, faces)
