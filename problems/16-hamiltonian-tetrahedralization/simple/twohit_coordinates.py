"""Emit exact coordinates and a regular Hamiltonian tetrahedralization for the two-hit family."""

import argparse
import json
from fractions import Fraction
from itertools import combinations, count
from math import lcm
from pathlib import Path

from cycle_heights import (
    affine_coefficients,
    affine_value,
    glue_patches,
    strictly_convex_step,
    verify_support,
)
from twohit_family import build, restore
from weight_family import (
    cross,
    dot,
    dyadic,
    integers,
    orient,
    patch,
    stack,
    subtract,
    supports,
    verify_cycle,
)


def crosses_face(points, cell, face, vertex):
    coefficients, _ = affine_coefficients(points, cell, vertex)
    return all((c > 0 if v in face else c < 0) for v, c in zip(cell, coefficients))


def round_tip(points, facets, face, cell):
    """Stack with the shared geometric helper and round the tip to a dyadic grid."""
    trial = points.copy()
    trial_facets = sorted(tuple(sorted(f)) for f in facets)
    vertex = stack(trial, trial_facets, tuple(sorted(face)))
    tip = trial[vertex]
    if not crosses_face(trial, cell, face, vertex):
        centroid = tuple(sum(points[v][j] for v in face) / 3 for j in range(3))
        for step in dyadic():
            trial[vertex] = tuple(x + step * (y - x) for x, y in zip(centroid, tip))
            if crosses_face(trial, cell, face, vertex):
                tip = trial[vertex]
                break
    for bits in count(8, 8):
        scale = 1 << bits
        trial[vertex] = tuple(Fraction(round(x * scale), scale) for x in tip)
        if crosses_face(trial, cell, face, vertex) and supports(
            integers(trial), trial_facets
        ):
            return trial[vertex]


def make_host(n):
    points = [
        tuple(map(Fraction, p))
        for p in [(0, 0, 0), (3, 0, 0), (0, 3, 0), (1, 1, 1), (1, 1, -1)]
    ]
    edges = list(map(frozenset, combinations(range(3), 2)))
    facets = {e | {v} for e in edges for v in (3, 4)}
    cycle = [e | {3, 4} for e in edges]
    heights = dict(enumerate(map(Fraction, (0, 0, 0, -1, -1))))

    def add_stack(face):
        tip = len(points)
        (incident,) = (sorted(c) for c in cycle if face <= c)
        points.append(round_tip(points, facets, face, incident))
        heights[tip] = affine_value(points, incident, tip, heights)
        restore(facets, cycle, face, tip)
        new_heights = strictly_convex_step(points, cycle, heights, {tip: -1})
        heights.update(new_heights)

    front = (1, 2, 4)
    for tip in range(5, n):
        add_stack(frozenset(front))
        front = (*front[1:], tip)

    seams = []
    for a, b, c in sorted(tuple(sorted(f)) for f in facets):
        x, y, z = range(len(points), len(points) + 3)
        for face in [(a, b, c), (b, c, x), (c, x, y)]:
            add_stack(frozenset(face))
        seams.append((x, y, z))
    return points, facets, cycle, heights, seams


def add_patches(points, facets, cycle, seams):
    template, inner_faces = patch()
    for seam in seams:
        a, b, c = (points[v] for v in seam)
        u, v = subtract(b, a), subtract(c, a)
        normal = cross(u, v)
        (cell,) = (sorted(t) for t in cycle if set(seam) <= t)
        (host_tip,) = set(cell) - set(seam)
        if dot(normal, subtract(points[host_tip], a)) > 0:
            normal = tuple(-x for x in normal)
        normal_size = max(map(abs, normal))
        direction = tuple(x / normal_size for x in normal)
        start = len(points)
        labels = (*seam, *range(start, start + len(template) - 3))
        faces = [tuple(labels[i] for i in f) for f in inner_faces]
        retained = sorted(tuple(sorted(f)) for f in facets - {frozenset(seam)})
        sites = [
            (
                tuple(a[j] + x * u[j] + y * v[j] for j in range(3)),
                tuple(z * t for t in direction),
            )
            for x, y, z in template[3:]
        ]
        for step in dyadic():
            new_points = [
                tuple(p + step * d for p, d in zip(base, shift))
                for base, shift in sites
            ]
            trial = points + new_points
            if not all(crosses_face(trial, cell, seam, w) for w in labels[3:]):
                continue
            grid = integers(trial)
            if not preserves_facets(grid, retained, range(start, len(trial))):
                continue
            if not preserves_facets(grid, faces, range(start)):
                continue
            points.extend(new_points)
            facets.remove(frozenset(seam))
            facets.update(map(frozenset, faces))
            break


def preserves_facets(points, facets, new_vertices):
    """Check that each listed test vertex is strictly on the known inside of each facet."""
    for a, b, c in facets:
        tri = {a, b, c}
        corners = points[a], points[b], points[c]
        known_inside = next(
            v for v in range(len(points)) if v not in tri and v not in new_vertices
        )
        side = orient(*corners, points[known_inside])
        if not side or any(
            v not in tri and orient(*corners, points[v]) * side <= 0
            for v in new_vertices
        ):
            return False
    return True


def run(n):
    if n < 10:
        raise ValueError("at least ten original vertices required")
    points, facets, cycle, heights, seams = make_host(n)
    add_patches(points, facets, cycle, seams)
    grid = integers(points)
    actual_facets, actual_cycle, blocks = build(n)
    assert facets == actual_facets
    triangle_list = sorted(tuple(sorted(f)) for f in facets)
    assert supports(grid, triangle_list)
    cycle, heights = glue_patches(grid, seams, cycle, heights)
    assert cycle == actual_cycle
    verify_cycle(grid, triangle_list, cycle)
    scale = lcm(*(h.denominator for h in heights.values()))
    weights = [int(heights[v] * scale) for v in range(len(grid))]
    offset = 1 - min(weights)
    weights = [w + offset for w in weights]
    verify_support(grid, cycle, weights)
    coordinate_bits = max(abs(c).bit_length() for p in grid for c in p)
    print(
        f"{len(grid)} vertices, {len(facets)} strict facets, {len(cycle)} strict lower tetrahedra,"
        f" {coordinate_bits}-bit coordinates, {max(weights).bit_length()}-bit heights"
    )
    return {
        "original_vertices": n,
        "vertices": grid,
        "facets": triangle_list,
        "cycle": [sorted(t) for t in cycle],
        "blocks": [[sorted(f) for f in block] for block in blocks],
        "heights": weights,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original_vertices", nargs="?", type=int, default=10)
    parser.add_argument(
        "--json", type=Path, help="export the verified integer certificate"
    )
    args = parser.parse_args()
    result = run(args.original_vertices)
    if args.json:
        args.json.write_text(json.dumps(result) + "\n")
