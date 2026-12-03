"""Exact certificates for two nonsupporting planes, including tied section endpoints."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

root = Path(__file__).resolve().parent
sys.path[:0] = [str(root / "simple"), str(root / "specialization")]
from cone import incidence, perimeter
from single_polygon_cycle import strip
from two_facets import facets as supports, walk_cycle
from check import det
oracle = run_path(str(root / "obstruction/enumerate.py"))


def cap_cycle(points, base, chain):
    labels = [*base, *chain]
    sets = [frozenset(labels[v] for v in f) for f in supports([points[j] for j in labels])]
    faces = [tuple(walk_cycle(sorted(f), lambda a, b: any(
        g != f and {a, b} <= g for g in sets))) for f in sets]
    edges, _ = incidence(faces)
    base_idx, = (i for i, f in enumerate(sets) if f == set(base))
    active = [i for i in range(len(sets)) if i != base_idx]
    cross = {tuple(sorted(pair)) for edge, pair in edges.items() if len(set(edge) & set(base)) == 1}
    cycle = walk_cycle(active, lambda i, j: tuple(sorted((i, j))) in cross)
    return [faces[i] for i in cycle]


def planar_path(cycle, p):
    if all(p in f for f in cycle):
        return []
    begin, = (i for i in range(len(cycle)) if p not in cycle[i] and p in cycle[i - 1])
    path = []
    for f in cycle[begin:] + cycle[:begin]:
        if p in f:
            break
        path.append(f)
    assert len(path) == sum(p not in f for f in cycle)
    return path


def face_side(f, base):
    side = set(f) & set(base)
    return tuple(sorted(side)) if len(side) == 2 else None


def marked_path(cycle, p, base):
    path = planar_path(cycle, p)
    if not path:
        return [], None
    if not face_side(path[-1], base):
        path.reverse()
    if not face_side(path[-1], base):
        assert len(set(path[-1]) & set(path[0])) == 2
        at = next(j for j, f in enumerate(path) if face_side(f, base)) + 1
        path = path[at:] + path[:at]
    return path, face_side(path[-1], base)


def cone(p, faces, terminal=None):
    cells = []
    for j, f in enumerate(faces):
        enter = tuple(sorted(set(f) & set(faces[j - 1]))) if j else None
        leave = tuple(sorted(set(f) & set(faces[j + 1]))) if j + 1 < len(faces) else terminal
        if enter is None:
            enter = next(e for e in perimeter(f) if e != leave)
        if leave is None:
            leave = next(e for e in perimeter(f) if e != enter)
        assert len(enter) == len(leave) == 2 and enter != leave
        cells.extend((p, *t) for t in strip(list(f), enter, leave))
    return cells


def triangulations(rim):
    if len(rim) == 2:
        yield []
    for k in range(1, len(rim) - 1):
        for left in triangulations(rim[:k+1]):
            for right in triangulations(rim[k:]):
                yield [*left, *right, (rim[0], rim[k], rim[-1])]


def bridge(base, p, q, enter, leave):
    for triangles in triangulations(tuple(base)):
        cells = [tuple((z, *t)) for z in (p, q) for t in triangles]
        starts = [c for c in cells if p in c and (not enter or set(enter) <= set(c))]
        ends = [c for c in cells if q in c and (not leave or set(leave) <= set(c))]
        def extend(path, unused):
            if not unused:
                return path if path[-1] in ends else None
            for c in sorted(unused):
                if len(set(c) & set(path[-1])) == 3:
                    answer = extend(path + [c], unused - {c})
                    if answer:
                        return answer
            return None
        for start in starts:
            answer = extend([start], set(cells) - {start})
            if answer:
                return answer
    raise AssertionError("no matching two-layer traversal")


def verify(points, cells):
    normalized = [tuple(sorted(c)) for c in cells]
    assert len(set(normalized)) == len(cells)
    assert all(len(set(a) & set(b)) == 3 for a, b in zip(cells, cells[1:]))
    assert set.union(*(set(c) for c in cells)) == set(range(len(points)))
    # Circuit signs check common faces for all pairs; only the emitted cells
    # need be compared. No assumption on the zero determinants is needed.
    signs = []
    for k in (3, 4, 5):
        for labels in combinations(range(len(points)), k):
            dep = oracle["minimal_dependence"]([points[v] for v in labels])
            if dep is not None:
                a = {v for v, z in zip(labels, dep) if z > 0}
                b = set(labels) - a
                assert min(len(a), len(b)) >= 2
                signs.extend([(a, b), (b, a)])
    for c, d in combinations(map(set, cells), 2):
        assert not any(a <= c and b <= d for a, b in signs)
    volumes = [abs(det(*(points[v] for v in c))) for c in cells]
    assert min(volumes) > 0
    hull = supports(points)
    center = tuple(map(sum, zip(*points)))
    n = len(points)
    target = 0
    for f in hull:
        ring = walk_cycle(sorted(f), lambda a, b: any(
            g != f and {a, b} <= g for g in hull))
        scaled = [tuple(n * u for u in points[v]) for v in ring]
        target += sum(abs(det(scaled[0], a, b, center)) for a, b in zip(scaled[1:], scaled[2:]))
    assert n ** 3 * sum(volumes) == target


def fixture(name, inner, outer, tips, double=False, high_outer=False):
    # xz and yz are the two planes. Each list below is cyclic on its own polygon.
    points = [*( (x, 0, z) for x, z in inner ), *((0, y, z) for y, z in outer)]
    base = list(range(len(inner), len(points)))
    if high_outer:
        all_faces = supports(points)
        assert all(sum(v in f for f in all_faces) == 7 for v in base)
    a = list(range(len(inner)))
    upper = [v for v in a if points[v][0] > 0]
    lower = [v for v in a if points[v][0] < 0]
    sides = [cap_cycle(points, base, upper), cap_cycle(points, base, lower)]
    p, q = tips
    top, e = marked_path(sides[0], p, base)
    if double:
        bottom, f = marked_path(sides[1], q, base)
        cells = cone(p, top, e) + bridge(base, p, q, e, f) + list(reversed(cone(q, bottom, f)))
    elif not top:
        # The other half contains no p. Its base, considered here as the rim
        # cycle of the whole solid, is supplied by the upper p pyramid.
        raise AssertionError("one-apex fixture must use a nonsingleton half")
    else:
        j, = (i for i, f in enumerate(sides[1]) if set(e) <= set(f))
        rest = sides[1][j:] + sides[1][:j]
        cells = cone(p, top + rest)
    verify(points, cells)
    print(f"{name}: {len(points)} vertices, {len(cells)} positive tetrahedra")


if __name__ == "__main__":
    rectangle = [(-2,-2),(2,-2),(2,2),(-2,2)]
    large_inner = [(-2,-4),(2,-4),(4,-2),(5,1),(2,4),(-2,4),(-4,2),(-5,-1)]
    fixture("Strict nesting, all outer corners degree seven", large_inner,
            [(-2,-5),(2,-5),(2,5),(-2,5)], (1,0), high_outer=True)
    fixture("One tied edge pair", rectangle, [(-2,-2),(2,-2),(3,4),(-3,4)], (2,3))
    fixture("Shared vertex on the intersection line", rectangle,
            [(0,-5),(2,-3),(2,5),(-2,5),(-2,-3)], (1,0))
    fixture("Two alternating quadrilaterals", rectangle,
            [(-2,-2),(2,-2),(4,0),(2,2),(-2,2),(-4,0)], (1,3), double=True)

    fixture("Both intersection-line endpoints shared", rectangle,
            [(0,-6),(3,0),(0,6),(-3,0)], (1,0))

    a = [(x, 0, z) for x, z in rectangle]
    b = [(0, y, z) for y, z in [(-2,2),(2,2),(2,6),(-2,6)]]
    partial_check = run_path(str(root / "two-planes.py"))["check"]
    cycle_size, sizes = partial_check(a + b, range(len(a)), False)
    print(f"Abutting intervals: {cycle_size} mixed faces, {len(sizes)} verified apices")

    b = [(0,-2,-2),(0,2,-2),(0,2,2),(0,-2,2)]
    points = b + [(-2,0,8),(2,0,8)]
    cells = [(4,5,3,0),(4,5,0,1),(4,5,1,2)]
    verify(points, cells)
    print("Two off-plane poles crossing beyond the base: 3 positive tetrahedra")
