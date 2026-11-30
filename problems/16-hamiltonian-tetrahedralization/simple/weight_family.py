"""Build rational shallow patches with projectively separated facet planes."""

import argparse
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "gluing"), str(HERE.parent / "hard-instance")]
from assemble import read_pieces
from family import build
from generate import (
    barycentric_embedding,
    incidence,
    lift,
    mckay_sphere,
    orient,
    supports,
)
from verify import verify_nonham


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return tuple(
        a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3]
        for i in range(3)
    )


def normal(points, face):
    a, b, c = (points[v] for v in face)
    return cross(subtract(b, a), subtract(c, a))


def plane_row(points, face):
    n = normal(points, face)
    return (*n, -dot(n, points[face[0]]))


def integers(points):
    denominator = lcm(*(x.denominator for p in points for x in p))
    return [tuple(int(denominator * x) for x in p) for p in points]


def dyadic():
    step = Fraction(1, 2)
    while True:
        yield step
        step /= 2


def stack(points, faces, face):
    n = normal(points, face)
    p = points[face[0]]
    inside = next(q for i, q in enumerate(points) if i not in face)
    if dot(n, subtract(inside, p)) > 0:
        n = tuple(-x for x in n)
    center = tuple(sum(points[v][j] for v in face) / 3 for j in range(3))
    tip = len(points)
    face_set = set(face)
    faces.remove(face)
    faces.extend(tuple(sorted(face_set - {v} | {tip})) for v in face)
    for step in dyadic():
        trial = points + [tuple(x + step * y for x, y in zip(center, n))]
        if supports(integers(trial), faces):
            points[:] = trial
            return tip


def inverse(rows):
    """Return the rational inverse, or None for a singular matrix."""
    order = len(rows)
    work = [
        list(row) + [Fraction(i == j) for j in range(order)]
        for i, row in enumerate(rows)
    ]
    for col in range(order):
        pivot = next((i for i in range(col, order) if work[i][col]), None)
        if pivot is None:
            return None
        work[col], work[pivot] = work[pivot], work[col]
        scale = work[col][col]
        work[col] = [x / scale for x in work[col]]
        for i in range(order):
            if i != col:
                scale = work[i][col]
                work[i] = [x - scale * y for x, y in zip(work[i], work[col])]
    return [row[order:] for row in work]


def host(k):
    if k < 4:
        raise ValueError("at least four patches required")
    points = [(Fraction(0), Fraction(0), Fraction(z)) for z in (1, -1)]
    for i in range(k):
        t = Fraction(i - k // 2)
        points.append(((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t), Fraction(0)))
    edges = [(2 + i, 2 + (i + 1) % k) for i in range(k)]
    faces = [tuple(sorted((a, b, t))) for a, b in edges for t in (0, 1)]
    assert supports(integers(points), faces)
    seams = []
    for a, b in edges:
        v = stack(points, faces, tuple(sorted((0, a, b))))
        w = stack(points, faces, tuple(sorted((a, b, v))))
        seams.append((a, v, w))

    # These targets lie on planes with Vandermonde coefficient rows.
    targets = dict(zip(range(len(points)), points))
    for t, seam in enumerate(seams, start=1):
        targets.update(
            zip(seam, ((0, 0, t**3), (1, 0, t**3 + t), (0, 1, t**3 + t * t)))
        )
    for step in dyadic():
        trial = [
            tuple(x + step * (y - x) for x, y in zip(p, targets[i]))
            for i, p in enumerate(points)
        ]
        if not supports(integers(trial), faces):
            continue
        rows = [plane_row(trial, face) for face in seams]
        axes = [max(range(3), key=lambda j: abs(row[j])) for row in rows]
        centers = [tuple(x / row[axis] for x in row) for row, axis in zip(rows, axes)]
        inverse_bound = 0
        for ids in combinations(range(k), 4):
            matrix = inverse([centers[i] for i in ids])
            if matrix is None:
                break
            inverse_bound = max(
                inverse_bound, max(sum(abs(x) for x in row) for row in matrix)
            )
        else:
            return trial, faces, seams, axes, centers, inverse_bound


def patch():
    hard = json.loads((HERE.parent / "hard-instance" / "polytope.json").read_text())
    _, pieces = read_pieces(list(map(frozenset, hard["facets"])))
    faces, seam = pieces[0]
    local = sorted(seam) + sorted(frozenset.union(*faces) - seam)
    to_local = {v: i for i, v in enumerate(local)}
    faces = [(0, 1, 2)] + [
        tuple(sorted(to_local[v] for v in face)) for face in faces if face != seam
    ]
    edges = incidence(faces)
    template = lift(faces, edges, barycentric_embedding(faces, edges))
    assert len(template) == 21 and len(faces) == 38
    if template[3][2] < 0:
        template = [(x, y, -z) for x, y, z in template]
    assert all(x > 0 and y > 0 and x + y < 1 and z > 0 for x, y, z in template[3:])
    assert supports(integers(template), faces)
    return template, faces[1:]


def attach(host_points, host_faces, seams, axes, centers, inverse_bound):
    template, inner_faces = patch()
    outside = [f for f in host_faces if f not in seams]
    positions = []
    blocks = []
    for face in seams:
        a, b, c = (host_points[v] for v in face)
        u, v = subtract(b, a), subtract(c, a)
        n = cross(u, v)
        q = next(p for i, p in enumerate(host_points) if i not in face)
        if dot(n, subtract(q, a)) > 0:
            n = tuple(-x for x in n)
        start = len(host_points) + len(positions)
        labels = list(face) + list(range(start, start + 18))
        blocks.append([tuple(labels[j] for j in f) for f in inner_faces])
        for x, y, z in template[3:]:
            positions.append(
                (
                    tuple(a[j] + x * u[j] + y * v[j] for j in range(3)),
                    tuple(z * n[j] for j in range(3)),
                )
            )
    facets = outside + [face for block in blocks for face in block]
    for step in dyadic():
        trial = host_points + [
            tuple(x + step * y for x, y in zip(base, shift))
            for base, shift in positions
        ]
        error = Fraction(0)
        for faces, axis, center in zip(blocks, axes, centers):
            vertices = set().union(*faces)
            inside = next(
                trial[i] for i in range(len(host_points)) if i not in vertices
            )
            host_side = dot(center, (*inside, 1))
            for f in faces:
                row = plane_row(trial, f)
                # All inward-oriented rows must have the same sign in the
                # chosen coordinate, so normalization preserves sign changes.
                if not row[axis] or host_side * dot(row, (*inside, 1)) * row[axis] <= 0:
                    break
                error = max(
                    error, sum(abs(x / row[axis] - y) for x, y in zip(row, center))
                )
            else:
                continue
            break
        else:
            # Every rowwise convex mixture gives R+E with ||E R^-1|| < 1.
            if error * inverse_bound < 1:
                grid = integers(trial)
                if supports(grid, facets):
                    return grid, facets, blocks, step


def verify_fragment(block, rotation):
    faces = [set(f) for f in block]
    for i, face in enumerate(faces, start=2):
        neighbors = {
            j for j, other in enumerate(faces, start=2) if len(face & other) == 2
        }
        assert neighbors == set(rotation[i - 1]) - {1}
    edge_counts = Counter(
        tuple(sorted(e)) for face in faces for e in combinations(face, 2)
    )
    contacts = [
        i
        for i, face in enumerate(faces, start=2)
        for e in combinations(face, 2)
        if edge_counts[tuple(sorted(e))] == 1
    ]
    assert sorted(contacts) == sorted(rotation[0])


def verify_cycle(points, facets, cycle):
    opposites = defaultdict(list)
    for cell in cycle:
        for v in cell:
            face = tuple(sorted(cell - {v}))
            opposites[face].append(v)
    assert {frozenset(f) for f, vs in opposites.items() if len(vs) == 1} == set(
        map(frozenset, facets)
    )
    for face, tips in opposites.items():
        signs = [orient(*(points[v] for v in face), points[t]) for t in tips]
        assert all(signs) and len(tips) <= 2
        assert len(tips) == 1 or signs[0] * signs[1] < 0
    volume = sum(abs(orient(*(points[v] for v in c))) for c in cycle)
    # Cone the hull from the arithmetic mean, clearing its denominator.
    n = len(points)
    center = tuple(sum(coords) for coords in zip(*points))
    scaled_points = [tuple(n * x for x in p) for p in points]
    hull_volume = sum(
        abs(orient(*(scaled_points[v] for v in f), center)) for f in facets
    )
    assert volume * n**3 == hull_volume


def run(k):
    grid, facets, blocks, scale = attach(*host(k))
    expected, cycle = build(k)
    assert set(map(frozenset, facets)) == expected
    assert len(facets) == 2 * len(grid) - 4
    verify_cycle(grid, facets, cycle)
    assert all(len(block) == 37 for block in blocks)
    vertex_sets = [set().union(*block) for block in blocks]
    assert all(len(vs) == 21 for vs in vertex_sets)
    assert all(not x & y for x, y in combinations(vertex_sets, 2))
    _, rotation = mckay_sphere()
    for block in blocks:
        verify_fragment(block, rotation)
    calls = verify_nonham(rotation)
    # A lowered vertex can touch at most one block. A split plane can touch
    # at most three other blocks. Every remaining block needs a path endpoint.
    memberships = {v: i for i, vs in enumerate(vertex_sets) for v in vs}
    intact = Counter(
        k - len({memberships[v] for v in lowered if v in memberships}) - 3
        for lowered in combinations(range(len(grid)), 2)
    )
    assert min(intact) == k - 5
    if k >= 8:
        print(
            f"All {sum(intact.values())} lowered-vertex pairs leave at least {min(intact)} complete unsplit blocks."
        )
    print(
        f"{k} blocks, {len(grid)} vertices, {len(facets)} strict facets, "
        f"shallow scale {scale}, {calls} non-Hamiltonicity DFS prefixes, "
        f"{len(cycle)} ordinary Hamiltonian-cycle tetrahedra"
    )
    return {
        "vertices": grid, "facets": facets, "blocks": blocks, "cycle": [sorted(t) for t in cycle]
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("patches", nargs="*", type=int, default=[8])
    parser.add_argument("--json", type=Path, help="write the last verified instance")
    args = parser.parse_args()
    for count in args.patches:
        result = run(count)
    if args.json:
        args.json.write_text(json.dumps(result) + "\n")
