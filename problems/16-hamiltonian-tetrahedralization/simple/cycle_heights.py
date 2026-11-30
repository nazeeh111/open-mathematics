"""Construct exact lifting heights for the glued Hamiltonian-cycle tetrahedra."""

import argparse
import json
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "gluing"))

from assemble import pulling_orders, read_pieces, splice
from family import build, stack

from weight_family import attach, cross, dot, host, orient, subtract, verify_cycle


def affine_coefficients(points, cell, vertex):
    """Return the affine coordinates of vertex in cell and their positive denominator."""
    corners = [points[v] for v in cell]
    denominator = orient(*corners)
    if not denominator:
        raise ValueError(f"degenerate tetrahedron {cell}")
    coefficients = [
        orient(*(corners[:i] + [points[vertex]] + corners[i + 1 :])) for i in range(4)
    ]
    if denominator < 0:
        return tuple(-x for x in coefficients), -denominator
    return tuple(coefficients), denominator


def affine_value(points, cell, vertex, heights):
    coefficients, denominator = affine_coefficients(points, cell, vertex)
    return sum(x * heights[v] for x, v in zip(coefficients, cell)) / denominator


def hinges(cells):
    incidence = defaultdict(list)
    for cell in cells:
        for face in combinations(sorted(cell), 3):
            incidence[face].append(tuple(sorted(cell)))
    for face, incident in incidence.items():
        if len(incident) == 2:
            first, second = incident
            (vertex,) = set(second) - set(face)
            yield first, vertex
        elif len(incident) != 1:
            raise ValueError(f"invalid tetrahedral incidence at {face}")


def strictly_convex_step(points, cells, intercept, direction):
    """Choose a positive rational parameter satisfying all strict hinge inequalities."""
    lower = Fraction(0)
    upper = None
    for cell, vertex in hinges(cells):
        c, denominator = affine_coefficients(points, cell, vertex)
        base = denominator * intercept[vertex] - sum(
            x * intercept[v] for x, v in zip(c, cell)
        )
        slope = denominator * direction.get(vertex, 0) - sum(
            x * direction.get(v, 0) for x, v in zip(c, cell)
        )
        if slope > 0:
            lower = max(lower, -base / slope)
        elif slope < 0:
            bound = -base / slope
            upper = bound if upper is None else min(upper, bound)
        elif base <= 0:
            raise ValueError(f"constant nonpositive hinge at {cell}, {vertex}")
    if upper is not None and lower >= upper:
        raise ValueError("empty interval for strict convexity")
    step = (lower + upper) / 2 if upper is not None else lower + 1
    return {v: h + step * direction.get(v, 0) for v, h in intercept.items()}


def stack_host(k, points):
    edges = [(2 + i, 2 + (i + 1) % k) for i in range(k)]
    cycle = [frozenset((0, 1, a, b)) for a, b in edges]
    heights = {v: Fraction(-int(v == 0)) for v in range(k + 2)}
    for i, (a, b) in enumerate(edges):
        v = k + 2 + 2 * i
        for face, tip in [(frozenset((0, a, b)), v), (frozenset((a, b, v)), v + 1)]:
            (cell,) = (c for c in cycle if face <= c)
            # Start on the incident lifted tetrahedron and lower the new tip.
            heights[tip] = affine_value(points, sorted(cell), tip, heights)
            stack(cycle, face, tip)
            heights = strictly_convex_step(points, cycle, heights, {tip: -1})
    return cycle, heights


def glue_patches(points, seams, cycle, heights):
    boundary = json.loads(
        (HERE.parent / "hard-instance" / "polytope.json").read_text()
    )["facets"]
    _, pieces = read_pieces(list(map(frozenset, boundary)))
    patch, interface = pieces[0]
    interior = sorted(frozenset.union(*patch) - interface)
    options = {}
    for loop in pulling_orders(patch, True):
        (i,) = (i for i, t in enumerate(loop) if interface <= t)
        pair = frozenset(
            (interface & loop[i - 1], interface & loop[(i + 1) % len(loop)])
        )
        options.setdefault(pair, loop)
    next_vertex = len(heights)
    for seam in map(frozenset, seams):
        labels = dict(zip(sorted(interface), sorted(seam)))
        labels.update(zip(interior, range(next_vertex, next_vertex + len(interior))))
        next_vertex += len(interior)
        for loop in options.values():
            guest = [frozenset(labels[v] for v in c) for c in loop]
            result = splice(cycle, guest, seam, True)
            if result:
                break
        else:
            raise ValueError("no compatible cycle found")
        (host_cell,) = (c for c in cycle if seam <= c)
        (guest_cell,) = (c for c in guest if seam <= c)
        (apex,) = set.intersection(*(set(c) for c in guest))
        sorted_host_cell, sorted_guest_cell = sorted(host_cell), sorted(guest_cell)
        (guest_tip,) = guest_cell - seam
        tip_index = sorted_guest_cell.index(guest_tip)
        pulling = {v: Fraction(-int(v == apex)) for v in labels.values()}
        direction = {}
        for v in map(labels.get, interior):
            # Replace the guest's affine support with the host's along the
            # seam tetrahedra, then tilt the guest below the common plane.
            heights[v] = (
                affine_value(points, sorted_host_cell, v, heights)
                + pulling[v]
                - affine_value(points, sorted_guest_cell, v, pulling)
            )
            coeff, denominator = affine_coefficients(points, sorted_guest_cell, v)
            direction[v] = -Fraction(coeff[tip_index], denominator)
        heights = strictly_convex_step(points, result, heights, direction)
        cycle = result
    return cycle, heights


def verify_support(points, cycle, heights):
    """Check every tetrahedron against every vertex using integer arithmetic."""
    for cell in map(sorted, cycle):
        corners = [points[v] for v in cell]
        denominator = orient(*corners)
        assert denominator
        # Evaluate the affine plane by expanding in the affine coordinates
        # corresponding to corners 1, 2 and 3.
        a = corners[0]
        u, v, w = [subtract(p, a) for p in corners[1:]]
        gradients = [cross(v, w), cross(w, u), cross(u, v)]
        differences = [heights[v] - heights[cell[0]] for v in cell[1:]]
        normal = [
            sum(d * n[j] for d, n in zip(differences, gradients)) for j in range(3)
        ]
        for index, p in enumerate(points):
            if index not in cell:
                gap = (heights[index] - heights[cell[0]]) * denominator - dot(
                    normal, subtract(p, a)
                )
                assert (gap if denominator > 0 else -gap) > 0, (cell, index)


def run(k):
    hosted = host(k)
    points, facets, _, _ = attach(*hosted)
    cycle, heights = stack_host(k, points)
    cycle, heights = glue_patches(points, hosted[2], cycle, heights)
    expected_facets, expected_cycle = build(k)
    assert cycle == expected_cycle
    assert set(map(frozenset, facets)) == expected_facets
    verify_cycle(points, facets, cycle)
    scale = lcm(*(h.denominator for h in heights.values()))
    weights = [int(heights[v] * scale) for v in range(len(points))]
    offset = 1 - min(weights)
    weights = [w + offset for w in weights]
    verify_support(points, cycle, weights)
    print(
        f"{k} blocks: {len(cycle)} strict lower tetrahedra, "
        f"{len(weights)} positive integer heights, {max(weights).bit_length()} bits"
    )
    return weights


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("patches", nargs="*", type=int, default=[8])
    parser.add_argument(
        "--json", type=Path, help="write the last verified height vector"
    )
    args = parser.parse_args()
    for k in args.patches:
        weights = run(k)
    if args.json:
        args.json.write_text(json.dumps(weights) + "\n")
