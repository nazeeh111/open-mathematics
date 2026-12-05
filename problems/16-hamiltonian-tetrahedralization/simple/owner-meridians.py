"""Exact angular packing tests for two owner triangles at a true hull edge."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
geo = run_path(str(ROOT / "two_facets.py"))
enum = run_path(str(ROOT / "obstruction/enumerate.py"))


def angular_arc(points, p, q, edge):
    """Open directions about oriented axis pq cut by edge; None means zero width."""
    direction = geo["sub"](points[q], points[p])
    x, y = [geo["sub"](points[v], points[p]) for v in sorted(edge)]
    det = geo["dot"](direction, geo["cross"](x, y))
    return (x, y) if det > 0 else (y, x) if det < 0 else None


def overlap(direction, first, second):
    if first is None or second is None:
        return False
    def cross(a, b):
        return geo["dot"](direction, geo["cross"](a, b))
    def inside(arc, v):
        return cross(arc[0], v) > 0 and cross(v, arc[1]) > 0
    if any(inside(first, v) for v in second) or any(inside(second, v) for v in first):
        return True
    # The arcs could have identical endpoints and positive width.
    mid = tuple(x + y for x, y in zip(*first))
    return inside(second, mid)


def check(name, points):
    hull = list(geo["facets"](points))
    edges = {f & g for f, g in combinations(hull, 2) if len(f & g) == 2}
    labels = range(len(points))
    directions, arc = {}, {}
    for p, q in combinations(labels, 2):
        directions[p,q] = geo["sub"](points[q], points[p])
        arc[p,q] = {e: angular_arc(points, p, q, e) for e in edges if not e & {p,q}}

    cells, compatible, interior, incidence = enum["complex_data"](points)
    mesh_count = comparisons = zero_width = 0
    for row in enum["triangulations"](compatible, interior, incidence):
        mesh_count += 1
        faces = {frozenset(f) for i in row for f in combinations(cells[i], 3)}
        for (p,q), intervals in arc.items():
            both = [e for e in intervals if e | {p} in faces and e | {q} in faces]
            zero_width += sum(intervals[e] is None for e in both)
            for e, f in combinations(both, 2):
                assert not overlap(directions[p,q], intervals[e], intervals[f])
                comparisons += 1
    assert comparisons and zero_width == 0
    # Find an explicit incompatible pair of proposed boundary-edge contacts.
    for (p,q), intervals in sorted(arc.items()):
        for e, f in combinations(sorted(intervals, key=sorted), 2):
            if overlap(directions[p,q], intervals[e], intervals[f]):
                print(f"{name}: {mesh_count} meshes, {comparisons} simultaneous-edge comparisons, "
                      f"{zero_width} zero-width contacts.")
                print(f"Incompatible control: axis {(p,q)}, hull edges {sorted(e)} and {sorted(f)}.")
                return
    raise AssertionError("missing overlapping control")


if __name__ == "__main__":
    cube = list(product((0,1), repeat=3))
    check("cube", cube)
    # The crossed chords actually meet at (1/4, 1/2, 1/2), with strict
    # barycentric weights 2:1:1 in each of two disjoint-label triangles.
    assert all(2*cube[0][j]+cube[3][j]+cube[7][j] == 2*cube[1][j]+cube[2][j]+cube[6][j]
               for j in range(3))
    assert overlap(geo["sub"](cube[1],cube[0]), angular_arc(cube,0,1,{2,6}),
                   angular_arc(cube,0,1,{3,7}))
    # These four vertices of a cube face are coplanar. The proposed
    # triangles on the common true edge overlap instead of forming a switch.
    assert angular_arc(cube,0,1,{2,3}) is None
    # Integer moment curve in general position, with two noncofacial
    # poles and potential contacts in many distinct meridian planes.
    check("moment curve", [(i, i*i, i**3) for i in range(7)])
