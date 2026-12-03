"""Check a mixed boundary cycle on an integer polytope with no true-facet cycle."""
from itertools import combinations

rim = [(2, 0), (-1, 1), (-1, -1)]
points = {}
for i, (x, y) in enumerate(rim):
    j = (i + 1) % 3
    u, v = rim[j]
    points[f"{i}{j}"] = (2 * (x + u), 2 * (y + v), 0)
    points[f"t{i}"] = (x, y, 3)
    points[f"b{i}"] = (x, y, -3)


def determinant(a, b, c, d):
    rows = [tuple(u - v for u, v in zip(points[key], points[a]))
            for key in (b, c, d)]
    x, y, z = rows
    return sum(x[i] * (y[(i+1) % 3] * z[(i+2) % 3]
                       - y[(i+2) % 3] * z[(i+1) % 3]) for i in range(3))


facets = set()
for triple in combinations(points, 3):
    values = {p: determinant(*triple, p) for p in points}
    if min(values.values()) < 0 < max(values.values()) or not any(values.values()):
        continue
    facets.add(frozenset(p for p, v in values.items() if v == 0))
assert sorted(map(len, facets)) == [3] * 8 + [4] * 3
assert all(sum(p in face for face in facets) == 4 for p in points)


def face(labels):
    return frozenset(labels.split())


# Three quadrilaterals and the two polar triangles form the smaller part.
small = {f for f in facets if len(f) == 4} | {face("b0 b1 b2"), face("t0 t1 t2")}
assert small <= facets and (len(small), len(facets - small)) == (5, 6)
assert all((a in small) != (b in small) for a, b in combinations(facets, 2)
           if len(a & b) == 2)

quad = face("01 12 b1 t1")
assert quad in facets
assert all(not face("01 12") <= f for f in facets - {quad})
mixed = (facets - {quad}) | {face("01 12 b1"), face("01 12 t1")}
cycle = list(map(face, ["01 20 t0 b0", "01 b0 b1", "01 12 b1", "12 b1 b2",
                        "b0 b1 b2", "20 b0 b2", "12 20 t2 b2", "12 t1 t2",
                        "01 12 t1", "01 t0 t1", "t0 t1 t2", "20 t0 t2"]))
assert len(cycle) == len(mixed) and set(cycle) == mixed
assert all(len(a & b) == 2 for a, b in zip(cycle, cycle[1:] + cycle[:1]))
print("9 vertices; true dual bipartition 5 + 6; verified mixed cycle through 12 faces")
