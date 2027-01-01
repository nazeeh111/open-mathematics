"""Generate the original triangulated sphere and candidate integer convex realizations.

The harmonic elimination and plane propagation adapt bent-layers/coordinates.py
in problem 16 of open-mathematics, version cd873ee1. Here the exterior is a
pentagon. Only the exact supporting-plane checks in examples.py accept a hull.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations

from routes import DISK, OPEN, annulus, consecutive


def sphere(k):
    """Number the apex zero. The last five triangles are incident with it."""
    assert k >= 1
    n = 3 * k + 1
    m = 4 * n + 1
    p, b = 0, 1

    def g(i):
        return 2 + i % m

    def r(i):
        return m + 2 + i % m

    q = r(0)
    replace = [4 * j + 2 for j in range(n)]
    close = (b, r(1), g(0), g(-1), r(-1))
    numbering = {q: 0}

    def make(labels):
        return tuple(numbering.setdefault(v, len(numbering)) for v in labels)

    outer = make(close)
    removed = {g(i) for i in replace}
    for j in range(2 * m + 2):
        if j not in removed:
            make([j])
    base = annulus(m)
    faces = [make(base[key]) for key in (("P", 0), ("S", 0), ("P", m - 1))]
    modules = []
    slots = []
    for j, i in enumerate(replace):
        rim = g(i - 1), r(i), r(i + 1), g(i + 1), p
        slots.append(make(rim))
        local = dict(zip(OPEN, rim))
        for u in sorted(set().union(*DISK)):
            if u not in local:
                local[u] = "child", j, u
        lifts = {}
        for f, t in enumerate(DISK):
            lifts[f] = len(faces)
            faces.append(make([local[u] for u in t]))
        labels = [("C", -1), ("B", -1), ("B", 0)]
        labels.extend((z, s) for s in range(1, 2 if j == n - 1 else 3) for z in "PSCB")
        for z, offset in labels:
            lifts[z, offset] = len(faces)
            faces.append(make(base[z, i + offset]))
        modules.append(lifts)

    for i, j in consecutive(outer):
        faces.append((0, i, j))
    assert len(numbering) == 57 * k + 23 and len(faces) == 2 * len(numbering) - 4
    assert len(faces) == len(set(map(frozenset, faces)))
    assert sum(map(len, modules)) + 8 == len(faces)
    assert all(0 not in f for f in faces[:-5])
    return faces, outer, modules, slots


def supporting_graph(faces):
    """Verify the incidence and the short-cycle criterion."""
    graph, owners = defaultdict(set), defaultdict(set)
    for j, t in enumerate(faces):
        for e in consecutive(t):
            u, v = e
            graph[u].add(v)
            graph[v].add(u)
            owners[e].add(j)
    assert set(graph) == set(range(len(graph)))
    assert min(map(len, graph.values())) == 5
    assert all(len(t) == 2 for t in owners.values())
    for u, v in combinations(graph, 2):
        common = graph[u] & graph[v]
        if u in graph[v]:
            assert len(common) == 2
        else:
            assert all(y in graph[x] for x, y in combinations(common, 2))
    return graph


def positions(faces, rim, near=False):
    # The apex is excluded from the linear system.
    xy = {
        v: tuple(map(Fraction, loc))
        for v, loc in zip(rim, [(0, -3), (-4, 0), (-2, 3), (2, 3), (4, 0)])
    }
    edges = defaultdict(list)
    for i, t in enumerate(faces):
        for e in consecutive(t):
            edges[e].append(i)
    # The two heavy edges lie opposite p in P_0 and P_(m-2).
    # Find the latter as the second face through p and g_(m-1).
    (p,) = set(faces[2]) - {rim[2], rim[3]}
    (right,) = (t for j, t in enumerate(faces) if j != 2 and {p, rim[3]} <= set(t))
    heavy = {tuple(sorted(set(t) - {p})) for t in (faces[0], right)}

    if near:
        heavy = {tuple(sorted((p, v))) for v in rim[2:4]}

    def weight(edge):
        if near:
            if edge in heavy:
                return Fraction(1, 10000)
            if p in edge:
                return Fraction(1, 10**8)
            return Fraction(1)
        return Fraction(100 if edge in heavy else 1)

    conductance = defaultdict(dict)
    for e in edges:
        a, b = e
        conductance[a][b] = conductance[b][a] = weight(e)
    log = []
    while len(conductance) > 5:
        v = min(
            (i for i in conductance if i not in xy),
            key=lambda i: (len(conductance[i]), i),
        )
        row = conductance.pop(v)
        total = sum(row.values())
        log.append((v, row, total))
        for i in row:
            del conductance[i][v]
        for i, j in combinations(row, 2):
            c = conductance[i].get(j, 0) + row[i] * row[j] / total
            conductance[i][j] = conductance[j][i] = c
    for v, row, total in reversed(log):
        xy[v] = tuple(
            sum(c * xy[i][k] for i, c in row.items()) / total for k in range(2)
        )

    # Strict convex folds across the disk, using the positive edge weights.
    affine = {0: (0, 0, 0)}
    work = [0]
    for i in work:
        a, b, c = affine[i]
        for edge in consecutive(faces[i]):
            if len(edges[edge]) == 1:
                continue
            (j,) = set(edges[edge]) - {i}
            u, v = edge
            (other,) = set(faces[i]) - set(edge)
            x, y = xy[u]
            dx, dy = xy[v][0] - x, xy[v][1] - y
            cross = dx * (xy[other][1] - y) - dy * (xy[other][0] - x)
            assert cross
            h = weight(edge) if cross > 0 else -weight(edge)
            next_plane = a + h * dy, b - h * dx, c + h * (dx * y - dy * x)
            if j not in affine:
                affine[j] = next_plane
                work.append(j)
            assert affine[j] == next_plane
    assert len(affine) == len(faces)
    z = {}
    for j, t in enumerate(faces):
        a, b, c = affine[j]
        for i in t:
            x, y = xy[i]
            value = 1 + a * x + b * y + c
            assert value == z.setdefault(i, value) and value > 0
    # A projective change brings the vertical direction to the origin.
    yield (0, 0, 0)
    for i in range(1, len(xy) + 1):
        x, y = xy[i]
        yield x / z[i], y / z[i], 1 / z[i]


def integer_sites(k, faces, rim, near=False):
    # This scaling is only a source of candidates for the finite examples.
    scale = 10 ** (4 + 3 * k + 12 * near)
    return [
        tuple(round(x * scale) for x in point)
        for point in positions(faces[:-5], rim, near)
    ]
