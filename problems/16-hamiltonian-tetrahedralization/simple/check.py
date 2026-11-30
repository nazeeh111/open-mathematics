"""Check facet subdivisions, volumes and path order on rational simple polytopes."""

import json
import sys
from collections import Counter
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

from cone import construct, perimeter


def truncate(points, faces, cut):
    # Cutting at one third of every selected incident edge, with a common
    # supporting plane at each simple vertex, gives rational coordinates.
    directed = {}
    new_points = []
    for f in faces:
        for u, v in perimeter(f):
            for a, b in [(u, v), (v, u)]:
                label = (a, b) if a in cut else (a, a)
                if label not in directed:
                    directed[label] = len(new_points)
                    new_points.append(
                        tuple(2 * x + y for x, y in zip(points[a], points[b]))
                        if a in cut
                        else tuple(3 * x for x in points[a])
                    )
    new_faces = []
    for f in faces:
        row = []
        for i, a in enumerate(f):
            if a in cut:
                row.extend([directed[a, f[i - 1]], directed[a, f[(i + 1) % len(f)]]])
            else:
                row.append(directed[a, a])
        new_faces.append(row)
    for a in sorted(cut):
        new_faces.append([v for (u, w), v in directed.items() if u == a])
    return new_points, new_faces, directed


def det(a, b, c, d):
    u, v, w = [tuple(y - x for x, y in zip(a, p)) for p in (b, c, d)]
    return sum(
        u[i] * (v[(i + 1) % 3] * w[(i + 2) % 3] - v[(i + 2) % 3] * w[(i + 1) % 3])
        for i in range(3)
    )


def validate(faces, result, points=None):
    apex = result["apex"]
    cells = list(map(frozenset, result["tetrahedra"]))
    assert cells and len(cells) == len(set(cells))
    assert all(len(c) == 4 and apex in c for c in cells)
    assert all(len(a & b) == 3 for a, b in pairwise(cells))
    bases = [c - {apex} for c in cells]
    accounted = 0
    for polygon in faces:
        if apex in polygon:
            continue
        triangles = [t for t in bases if t <= set(polygon)]
        assert len(triangles) == len(polygon) - 2
        accounted += len(triangles)
        counts = Counter(
            tuple(sorted(e)) for t in triangles for e in combinations(t, 2)
        )
        rim = set(perimeter(polygon))
        assert {e for e, k in counts.items() if k == 1} == rim
        assert all(k == 2 for e, k in counts.items() if e not in rim)
        diagonals = [sorted(map(polygon.index, e)) for e in counts if e not in rim]
        assert not any(
            a < c < b < d or c < a < d < b
            for (a, b), (c, d) in combinations(diagonals, 2)
        )
    assert accounted == len(cells)
    if points is not None:
        centroid_scaled = tuple(map(sum, zip(*points)))
        n = len(points)
        volume_scaled = 0
        for f in faces:
            a, b, c = [points[i] for i in f[:3]]
            off = [det(a, b, c, p) for i, p in enumerate(points) if i not in f]
            assert min(off) > 0 or max(off) < 0
            assert all(det(a, b, c, points[i]) == 0 for i in f)
            for i in range(1, len(f) - 1):
                abc = [tuple(n * x for x in points[k]) for k in (f[0], f[i], f[i + 1])]
                volume_scaled += abs(det(*abc, centroid_scaled))
        vols = [abs(det(*(points[i] for i in c))) for c in cells]
        assert min(vols) > 0 and n**3 * sum(vols) == volume_scaled
    return len(cells)


def rotation_faces(rotation):
    visited = set()
    polygons = []
    for a, row in enumerate(rotation, 1):
        for b in row:
            u, v = a, b
            if (u, v) in visited:
                continue
            face = []
            while (u, v) not in visited:
                visited.add((u, v))
                face.append(u)
                around = rotation[v - 1]
                u, v = v, around[(around.index(u) + 1) % len(around)]
            assert (u, v) == (a, b)
            polygons.append(face)
    return polygons


def main():
    triangle = [(0, 0), (3, 0), (0, 3)]
    prism = [(x, y, z) for z in (0, 3) for x, y in triangle]
    prism_faces = [[0, 1, 2], [3, 4, 5], [0, 1, 4, 3], [1, 2, 5, 4], [2, 0, 3, 5]]
    p, f, _ = truncate(prism, prism_faces, set(range(6)))
    assert all(sum(v in t for t in f[5:]) == 1 for v in range(len(p)))
    print("Fully truncated prism:", validate(f, construct(f), p), "cells")
    for i, polygon in enumerate(f):
        mesh = construct(f, contact=i)
        validate(f, mesh, p)
        assert any(len(set(mesh["tetrahedra"][j]) & set(polygon)) == 3 for j in (0, -1))
    for apex in range(len(p)):
        assert validate(f, construct(f, apex), p) > 0

    tet = [(0, 0, 0), (3, 0, 0), (0, 3, 0), (0, 0, 3)]
    p, f, labels = truncate(
        tet, [list(t) for t in combinations(range(4), 3)], {1, 2, 3}
    )
    assert construct(f, labels[0, 0]) is None
    print(
        "Three truncated corners:",
        validate(f, construct(f), p),
        "cells; specified apex fails",
    )

    # Recover the cyclic facets of the first cubic polyhedral graph in the
    # supplied McKay catalogue using its recorded embedding rotation.
    h = Path(__file__).resolve().parents[1] / "hard-instance/generate.py"
    _, rotation = run_path(str(h))["mckay_sphere"]()
    polygons = rotation_faces(rotation)
    print("McKay 38-vertex map:", validate(polygons, construct(polygons)), "cells")
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps({"facets": polygons}) + "\n")


if __name__ == "__main__":
    if sys.argv[1:] == ["--plantri"]:
        count = 0
        by_size = Counter()
        for line in sys.stdin:
            number, rows = line.strip().split()
            rotation = [[ord(c) - ord("a") + 1 for c in row] for row in rows.split(",")]
            assert int(number) == len(rotation) and all(
                len(row) == 3 for row in rotation
            )
            polygons = rotation_faces(rotation)
            validate(polygons, construct(polygons))
            count += 1
            by_size[len(rotation)] += 1
        assert count > 0
        print(count, "verified;", dict(sorted(by_size.items())))
    else:
        main()
