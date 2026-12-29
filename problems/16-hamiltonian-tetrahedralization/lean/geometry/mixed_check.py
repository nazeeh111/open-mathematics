"""Independent exact check of the two adjacent exchanges in MarkedFlipSample."""
from fractions import Fraction as F
from itertools import combinations

points = {
    "p": (0, 0, 0), "a": (1, 0, 0), "b": (0, 1, 0), "c": (0, 0, 1),
    "r": (1, 1, F(-3, 2)), "s": (-1, F(1, 8), F(7, 4)),
    "t": (-1, F(1, 4), F(13, 8)),
}
old = ("pabc", "pabr", "pbsc", "pbst")
new = ("pacr", "abcr", "pbcr", "pbct", "psct")


def diff(x, y):
    return tuple(a - b for a, b in zip(x, y))


def det(a, b, c):
    return sum(a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] -
                       b[(i + 2) % 3] * c[(i + 1) % 3]) for i in range(3))


def volume6(labels):
    a, b, c, d = map(points.get, labels)
    return det(diff(b, a), diff(c, a), diff(d, a))


def hull6():
    facets = set()
    for face in combinations(points, 3):
        signs = {k: volume6((*face, k)) for k in points}
        if min(signs.values()) < 0 < max(signs.values()):
            continue
        facets.add(frozenset(k for k, v in signs.items() if v == 0))
    total = F(0)
    for f in facets:
        center = tuple(sum(F(points[k][i]) for k in f) / len(f) for i in range(3))
        edges = {f & g for g in facets if len(f & g) == 2}
        assert len(edges) == len(f)
        for u, v in edges:
            total += abs(det(points[u], points[v], center))
    print("Supporting facets", sorted("".join(sorted(f)) for f in facets))
    return total


def solve(columns):
    """Solve one square basis for equal convex representations."""
    rows = [list(map(F, row)) + [F(i < 2)] for i, row in enumerate(zip(*columns))]
    for i in range(5):
        r = next((j for j in range(i, 5) if rows[j][i]), None)
        if r is None:
            return None
        rows[i], rows[r] = rows[r], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(5):
            if j != i:
                rows[j] = [v - rows[j][i] * w for v, w in zip(rows[j], rows[i])]
    return [r[-1] for r in rows]


def face_to_face(u, v):
    # Five independent equations, eight nonnegative coefficients.
    # Every vertex of this bounded feasible set has a five-column basis.
    columns = [(1, 0, *points[k]) for k in u]
    columns += [(0, 1, *(-x for x in points[k])) for k in v]
    common = set(u) & set(v)
    for basis in combinations(range(8), 5):
        weights = solve([columns[i] for i in basis])
        if weights is not None and min(weights) >= 0:
            assert all(w == 0 or (u + v)[i] in common for i, w in zip(basis, weights)), (u, v)


expected = hull6()
for label, cells in (("old", old), ("new", new)):
    volumes = [abs(volume6(x)) for x in cells]
    assert all(volumes) and sum(volumes) == expected
    for u, v in combinations(cells, 2):
        face_to_face(u, v)
    print(label, "six times cell volumes", list(map(str, volumes)), "sum", expected)
assert [set(new[i]) & set(new[i + 1]) for i in range(4)] == list(map(set, ("acr", "bcr", "pbc", "pct")))
assert set("pac") <= set(new[0]) and set("psc") <= set(new[-1])
print("All 16 pairwise intersections and all marked contacts passed.")
