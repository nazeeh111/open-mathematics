"""A true inner triangle whose three incident cone faces admit no strict 2→3 flip.

Use barycentric coordinates A,B,C in the horizontal plane. The three central
vertices are its basis corners, at height 0. The outer points P_A,P_B,P_C,
at height 1, have barycentrics (4,-1,-2), (-2,4,-1), (-1,-2,4).
The apex u is over the centroid at height 2. The plane through A,B,P_A is
C+2z=0: it supports the hull and strictly excludes every other point.
The candidate segment C P_A misses the triangle uAB since every point of
its open segment has negative B-coordinate, while B is nonnegative on uAB.
The endpoints also lie off uAB. Cyclically rotate to obtain all three locks.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from two_facets import facets

rings = [(1, 0, 0), (0, 1, 0), (0, 0, 1),
         (4, -1, -2), (-2, 4, -1), (-1, -2, 4)]
points = [(3*b, 3*c, i//3) for i, (a, b, c) in enumerate(rings)]
points.append((1, 1, 2))
apex = 6
found = set(facets(points))
central = frozenset(range(3))
assert len(found) == 10 and central in found and all(len(f) == 3 for f in found)
assert {v for f in found if apex in f for v in f} == {3, 4, 5, apex}


def scaled_barycentric(point, index):
    x, y, _ = point
    return (3-x-y, x, y)[index]


for a in range(3):
    b, c = (a+1) % 3, (a+2) % 3
    p = 3+a
    adjacent = frozenset((a, b, p))
    assert {f for f in found if {a, b} <= f} == {central, adjacent}
    support = [scaled_barycentric(v, c) + 6*v[2] for v in points]
    assert min(support) == 0
    assert {i for i, h in enumerate(support) if h == 0} == adjacent
    # Opposite segment endpoints lie on opposite sides of the plane of uab.
    # There the c-coordinate is z/2 in scaled barycentric coordinates.
    plane_values = [2*scaled_barycentric(v, c)-v[2] for v in points]
    assert all(plane_values[i] == 0 for i in (apex, a, b))
    assert plane_values[c] > 0 > plane_values[p]
    assert scaled_barycentric(points[c], b) == 0
    assert scaled_barycentric(points[p], b) < 0
    assert all(scaled_barycentric(points[i], b) >= 0 for i in (apex, a, b))

# The existing cone already has a Hamiltonian path, starting from the locked
# tetrahedron. Verify it directly from the true triangular supporting facets.
outer_cycle = [f for f in found if apex not in f and f != central]
start = next(f for f in outer_cycle if {0, 1} <= f)
path = [central, start]
while len(path) < 1+len(outer_cycle):
    path.append(next(f for f in outer_cycle if f not in path and len(path[-1] & f) == 2))
assert len(path[-1] & start) == 2
assert set(path) == {f for f in found if apex not in f}
print(f"{len(points)} vertices, {len(found)} triangular facets, 3 strict locks; "
      f"the {len(path)}-cell cone itself has a Hamiltonian path")
