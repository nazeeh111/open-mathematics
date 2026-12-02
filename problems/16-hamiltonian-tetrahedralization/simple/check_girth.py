"""Validate the girth construction on exact convex coordinate fixtures."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path
from runpy import run_path

from check import validate
from cone import incidence
from girth import girth_bound, girth_mesh

geom = run_path(str(Path(__file__).resolve().parents[1] / "two_facets.py"))
cross, dot, sub = (geom[key] for key in ("cross", "dot", "sub"))


def ordered_hull(points):
    faces = geom["facets"](points)
    return [geom["walk_cycle"](sorted(f), lambda u, v: any(
        {u, v} <= other for other in faces if other != f
    )) for f in faces]


def integers(points):
    scale = lcm(*(x.denominator for p in points for x in p))
    return [tuple(int(scale * x) for x in p) for p in points]


def icosahedron():
    primal = []
    for a, b in product((-1, 1), repeat=2):
        primal.extend(((0, a, 2*b), (a, 2*b, 0), (2*b, 0, a)))
    return primal


def dodecahedron():
    # Polar of a rational icosahedron, keeping pentagons exactly planar.
    primal = icosahedron()
    points = []
    for face in geom["facets"](primal):
        p, q, r = (primal[i] for i in face)
        normal = cross(sub(q, p), sub(r, p))
        points.append(tuple(Fraction(x, dot(normal, p)) for x in normal))
    points = integers(points)
    return points, ordered_hull(points)


def double_at_face(points, facets):
    # Projectively contract the vertices outside the seam toward its centroid;
    # reflect the resulting cap. Strict support of every facet is checked below.
    seam = facets[0]
    center = tuple(Fraction(sum(points[i][j] for i in seam), len(seam)) for j in range(3))
    p, q, r = (points[i] for i in seam[:3])
    normal = cross(sub(q, p), sub(r, p))
    heights = [abs(dot(normal, sub(p, center))) for p in points]
    unit = min(h for h in heights if h)
    heights = [Fraction(h, unit) for h in heights]
    # Make all off-facet projections strictly interior to the seam. Every
    # side direction annihilates the normal, so the same inequalities hold
    # for the reflected copy. A power of two keeps the coefficient small.
    factor = 1
    for i, v in enumerate(seam):
        w = seam[(i + 1) % len(seam)]
        side = cross(normal, sub(points[w], points[v]))
        span = dot(side, sub(center, points[v]))
        for h, point in zip(heights, points):
            if h:
                offset = dot(side, sub(point, center)) / span
                while 1 + factor*h <= -offset:
                    factor *= 2
    cap = []
    for point, height in zip(points, heights):
        delta = sub(point, center)
        cap.append(tuple(c + x / (1 + factor*height) for c, x in zip(center, delta)))
    labels = {v: v for v in seam}
    doubled = cap.copy()
    for v, point in enumerate(cap):
        if v in labels:
            continue
        labels[v] = len(doubled)
        distance_factor = 2 * dot(normal, sub(point, center)) / dot(normal, normal)
        doubled.append(tuple(x - distance_factor*y for x, y in zip(point, normal)))
    return integers(doubled), facets[1:] + [[labels[v] for v in f] for f in facets[1:]]


def truncate_vertices(points, facets, cut):
    """Cut off each selected vertex by a rational plane near its tip."""
    owners, incident = incidence(facets)
    new_points = [p for i, p in enumerate(points) if i not in cut]
    preserved = dict(zip((i for i in range(len(points)) if i not in cut),
                         range(len(new_points))))
    label = {}
    caps = []
    for v in sorted(cut):
        normals = []
        for face_id in incident[v]:
            face = facets[face_id]
            p, q, r = (points[i] for i in face[:3])
            n = cross(sub(q, p), sub(r, p))
            outside = next(i for i in range(len(points)) if i not in face)
            sign = 1 if dot(n, sub(points[v], points[outside])) > 0 else -1
            normals.append(tuple(sign*x for x in n))
        normal = tuple(map(sum, zip(*normals)))
        neighbors = sorted(w for w in range(len(points)) if tuple(sorted((v, w))) in owners)
        heights = {w: dot(normal, sub(points[v], points[w])) for w in neighbors}
        assert min(heights.values()) > 0
        height = Fraction(min(heights.values()), 3)
        for w in neighbors:
            step = height / heights[w]
            label[v, w] = len(new_points)
            new_points.append(tuple(x + step*(y-x) for x, y in zip(points[v], points[w])))
        ring = geom["walk_cycle"](neighbors, lambda u, w: any(
            u in facets[i] and w in facets[i] for i in incident[v]))
        caps.append([label[v, w] for w in ring])
    clipped = []
    for face in facets:
        polygon = []
        for j, v in enumerate(face):
            if v in cut:
                polygon.extend((label[v, face[j-1]], label[v, face[(j+1) % len(face)]]))
            else:
                polygon.append(preserved[v])
        clipped.append(polygon)
    return integers(new_points), caps + clipped


def square_fixture():
    # Pentagons from vertex truncations, hexagons from the old triangles.
    # Joining across a pentagon and truncating a seam vertex creates one
    # square cap. Joining across that cap preserves the four-cycle as a seam.
    points = icosahedron()
    points, faces = truncate_vertices(points, ordered_hull(points), set(range(len(points))))
    seam_vertex = faces[0][0]
    points, faces = double_at_face(points, faces)
    points, faces = truncate_vertices(points, faces, {seam_vertex})
    assert len(faces[0]) == 4 and all(len(f) >= 5 for f in faces[1:])
    seam = set(faces[0])
    points, faces = double_at_face(points, faces)
    owners, incident = incidence(faces)
    assert girth_bound(owners) == 4 and min(map(len, faces)) >= 5
    assert min(sum(len(faces[i])-2 for i in near) for near in incident.values()) > 9
    assert all(sum(v in edge and set(edge) <= seam for edge in owners) == 2 for v in seam)
    result = girth_mesh(faces)
    count = validate(faces, result, points)
    print(f"Separating-square hull: {len(points)} vertices, chosen rim "
          f"{result['rim_length']}, {count} cells")


def square_bands():
    rim = [(3, 4), (-3, 4), (-4, 3), (-4, -3),
           (-3, -4), (3, -4), (4, -3), (4, 3)]
    for radii in ((2, 2), (2, 3, 2)):
        points = [(r*x, r*y, z) for z, r in enumerate(radii) for x, y in rim]
        faces = ordered_hull(points)
        assert sorted(map(len, faces)) == [4]*(8*(len(radii)-1)) + [8, 8]
        # The lower-cap apex always has a ten-edge rim, including when
        # every apex of the prism is outside the original short-rim bound.
        result = girth_mesh(faces, 0)
        assert result["rim_length"] == 10
        count = validate(faces, result, points)
        auto = girth_mesh(faces)
        assert validate(faces, auto, points) == len(auto["tetrahedra"])
        print(f"Octagonal hull, square bands={len(radii)-1}: "
              f"lower-cap apex gives {count} cells")


def check_apices(name, points, faces, g):
    owners, incident = incidence(faces)
    assert girth_bound(owners) == g
    lengths = {v: sum(len(faces[f]) - 2 for f in near) for v, near in incident.items()}
    eligible = [v for v, b in lengths.items() if b <= (9 if g == 4 else 13)]
    assert eligible
    counts = Counter()
    for v in eligible:
        result = girth_mesh(faces, v)
        counts[validate(faces, result, points)] += 1
    auto = girth_mesh(faces)
    assert auto["apex"] in eligible and auto["rim_length"] == min(lengths.values())
    print(f"{name}: {len(points)} vertices, {len(eligible)} verified apices, "
          f"cell counts {dict(sorted(counts.items()))}")


if __name__ == "__main__":
    rhombic = list(product((-1, 1), repeat=3))
    rhombic += [tuple(sign*2 if i == axis else 0 for i in range(3))
                for axis in range(3) for sign in (-1, 1)]
    check_apices("Rhombic dodecahedron", rhombic, ordered_hull(rhombic), 4)
    # Each pole has degree four. The opposite pole survives peeling alone.
    trapezohedron = [(0, 0, 7), (0, 0, -5), (3, 0, 1), (0, 3, 1),
                     (-3, 0, 1), (0, -3, 1)]
    trapezohedron.extend((a, b, -1) for a, b in product((-2, 2), repeat=2))
    trap_faces = ordered_hull(trapezohedron)
    assert all(girth_mesh(trap_faces, v)["core_size"] == 1 for v in (0, 1))
    check_apices("Tetragonal trapezohedron", trapezohedron, trap_faces, 4)
    points, faces = dodecahedron()
    check_apices("Dodecahedron", points, faces, 5)
    double, double_faces = double_at_face(points, faces)
    check_apices("Two dodecahedra joined at a pentagon", double, double_faces, 5)
    square_bands()
    square_fixture()
