"""Check an integer family with any positive inner cycle rank and a coned path.

With x_i = 2i-k (0 <= i <= k), the rails (x_i,+/-1,x_i²) are
surrounded by four rim corners (+/-(k+1),+/-2,H), H=10(k+1)².
The apex is (0,0,H+1). Each consecutive rail rectangle supports the
hull: the vertical gap at abscissa x above its secant is
(x-x_i)(x-x_{i+1}) on the parabola, and all rim and apex heights
exceed the secant. These are the only all-inner facets. For k>=2
the inner hull is the product of the convex xz-polygon and [-1,1].
Its other supporting facet planes y=+/-1 and z=k² cut the enlarged
hull internally. For k=1 the inner hull itself is the sole rectangle.

Before adjoining the apex, z=H exposes the whole rim rectangle. Any
support with positive vertical normal and nonzero horizontal normal
exposes only rim vertices on one side or corner, since each rail has
strictly interior horizontal projection and smaller height. Thus z=H
is the sole upward-facing facet. Its center strictly satisfies all
other facet inequalities and moving it vertically upward preserves
those strict inequalities. The apex sees exactly the rim rectangle.

An exposed edge with both endpoints inner is also exposed in the
inner hull. The only candidate edges beyond the rungs and rails are the
two upper closing chords when k>=2. A normal exposing either must have
zero x component and nonnegative vertical component, since intermediate
rail heights are lower. No nonzero such normal can maximize on an inner
vertex of the enlarged hull. The ladder thus has cycle rank k.

Removing the apex cap and the closed quadrilateral strip leaves a mixed
annulus (the closure of their complement in the boundary sphere).
Fan each mixed facet from a rim corner. Inner-inner triangle edges
are then true edges on the strip boundary; outer-outer edges are rim
edges because a plane cutting z=H in a supporting line of its rectangle
can contain at most two adjacent corners. Each mixed triangle has one
boundary edge and two mixed edges. Its dual in the annulus is therefore
connected and 2-regular. Open this cycle at the triangle on the last rung,
after passing through the successive inner rectangles from rung to rung.
"""
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
geometry = run_path(str(root / "two-planes.py"))
facet_data = geometry["facet_data"]
validate = geometry["validate"]
walk_cycle = geometry["walk_cycle"]


def check(k):
    assert k >= 1
    xs = range(-k, k + 1, 2)
    r = k + 1
    height = 10 * r * r
    points = [(x, y, x*x) for x in xs for y in (-1, 1)]
    inner = set(range(len(points)))
    rim = set(range(len(points), len(points) + 4))
    points.extend((x, y, height) for x in (-r, r) for y in (-2, 2))
    apex = len(points)
    points.append((0, 0, height + 1))
    facet_sets, faces, owners, _ = facet_data(points)

    assert set.union(*(set(f) for f in facet_sets if apex in f)) == rim | {apex}
    assert sum(apex in f for f in facet_sets) == 4
    rectangles = [frozenset(range(2*i, 2*i + 4)) for i in range(k)]
    assert set(rectangles) == {f for f in facet_sets if f <= inner}
    assert all(len(a & b) == (2 if j == i+1 else 0)
               for (i, a), (j, b) in combinations(enumerate(rectangles), 2))
    edges = {frozenset(e) for e in owners if set(e) <= inner}
    rungs = {frozenset((2*i, 2*i + 1)) for i in range(k+1)}
    rails = {frozenset((i, i+2)) for i in range(2*k)}
    assert edges == rails | rungs and len(edges) - len(inner) + 1 == k

    inner_path = []
    for i in range(k):
        a, b, c, d = range(2*i, 2*i + 4)
        inner_path.extend([(a, b, d), (a, d, c)])

    mixed = []
    for face in faces:
        if apex in face or set(face) <= inner:
            continue
        anchor = next(i for i, v in enumerate(face) if v in rim)
        polygon = face[anchor:] + face[:anchor]
        mixed.extend(frozenset((polygon[0], a, b))
                     for a, b in zip(polygon[1:], polygon[2:]))
    assert all(t & inner and t & rim for t in mixed)

    def across_mixed_edge(t, s):
        side = t & s
        return len(side) == 2 and len(side & rim) == 1

    assert all(sum(across_mixed_edge(t, s) for s in mixed) == 2 for t in mixed)
    cycle = walk_cycle(mixed, across_mixed_edge)
    last_rung = {2*k, 2*k+1}
    start, = (i for i, t in enumerate(cycle) if last_rung <= t)
    path = inner_path + cycle[start:] + cycle[:start]
    cells = [(apex, *triangle) for triangle in path]
    count = validate(faces, {"apex": apex, "tetrahedra": cells}, points)
    return len(points), len(rectangles), len(cycle), count


if __name__ == "__main__":
    for rank in map(int, sys.argv[1:] or [1, 2, 3, 5]):
        vertices, rectangles, mixed, cells = check(rank)
        print(f"rank {rank}, {vertices} vertices, {rectangles} inner quadrilaterals, "
              f"{mixed} mixed triangles, {cells} tetrahedra in path")
