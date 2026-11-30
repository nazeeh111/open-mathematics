"""Search for a vertex tetrahedralization with a Hamiltonian dual path."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import ceil, lcm
from pathlib import Path
from time import monotonic

from enumerate import orient


def integer_points(points):
    points = list(points)
    if any(len(p) != 3 or any(type(x) not in (int, str, Fraction) for x in p)
           for p in points):
        raise ValueError("coordinates must be integer or rational triples")
    rational = [tuple(map(Fraction, p)) for p in points]
    scale = lcm(*(x.denominator for p in rational for x in p))
    result = [tuple(int(x * scale) for x in p) for p in rational]
    if len(set(result)) != len(result):
        raise ValueError("points must be distinct")
    return result


def signed_owners(points):
    """Index nondegenerate cells on each side of their sorted faces."""
    cells = []
    owners = defaultdict(lambda: ([], []))
    for cell in combinations(range(len(points)), 4):
        det = orient(*(points[i] for i in cell))
        if det == 0:
            continue
        index = len(cells)
        cells.append(cell)
        for i in range(4):
            face = cell[:i] + cell[i + 1:]
            # Moving the omitted vertex to the last position takes 3-i swaps.
            side = int((det > 0) == (i % 2 == 1))
            owners[face][side].append(index)
    if not cells:
        raise ValueError("expected full affine dimension three")
    return cells, owners


def boundary_normalization(points, owners):
    """Find an exposed edge and one incident facet, and validate extremality."""
    supports = {}
    for face, (negative, positive) in owners.items():
        if negative and positive:
            continue
        a, b, c = (points[i] for i in face)
        facet = tuple(i for i, p in enumerate(points) if orient(a, b, c, p) == 0)
        supports[face] = facet

    facets = sorted(set(supports.values()))
    incident = defaultdict(list)
    for facet in facets:
        vertices = set(facet)
        for i in facet:
            incident[i].append(vertices)
    if any(not incident[i] or set.intersection(*incident[i]) != {i}
           for i in range(len(points))):
        raise ValueError("points must all be extreme vertices")

    facet = facets[0]
    intersections = (set(facet).intersection(other) for other in facets[1:])
    edge = next(vertices for vertices in intersections if len(vertices) == 2)
    anchor_owners = [i for face, owner_facet in supports.items()
                     if owner_facet == facet and edge.issubset(face)
                     for side in owners[face] for i in side]
    return supports, facet, tuple(sorted(edge)), anchor_owners


def solve(points, *, timeout_ms=None, start=None, finish=None, max_cells=None):
    """Return a solver status and, on SAT, the ordered cells of a witness.

    Optional start and finish are vertex triples for boundary faces owned by
    the first and last cells. The timeout covers all solver checks together,
    excluding construction of the model. Vertex indices are zero-based.
    With max_cells, the status concerns only tetrahedralizations at or below
    the cap. A SAT result includes both ordered and lexicographically sorted
    cells.
    """
    import z3

    if timeout_ms is not None and timeout_ms < 1:
        raise ValueError("timeout_ms must be positive")
    if max_cells is not None and (type(max_cells) is not int or max_cells < 0):
        raise ValueError("max_cells must be a nonnegative integer")
    points = integer_points(points)
    cells, owners = signed_owners(points)
    boundary, facet, edge, anchor = boundary_normalization(points, owners)
    solver = z3.SolverFor("QF_FD")

    tet = [z3.Bool(f"tet_{i}") for i in range(len(cells))]
    solver.add(z3.PbEq([(tet[i], 1) for i in anchor], 1))
    if max_cells is not None and max_cells < len(tet):
        solver.add(z3.AtMost(*tet, max_cells))
    transitions = {}
    incident = defaultdict(list)
    for face, (negative, positive) in owners.items():
        if face in boundary:
            side = negative or positive
            if len(side) > 1:
                solver.add(z3.AtMost(*(tet[i] for i in side), 1))
            continue

        # A presence bit gives one owner on each side, or zero on both.
        present = z3.Bool(f"present_{len(transitions)}")
        for side in (negative, positive):
            solver.add(z3.PbEq([(tet[i], 1) for i in side] + [(z3.Not(present), 1)], 1))
        transition = z3.Bool(f"step_{len(transitions)}")
        transitions[face] = transition
        solver.add(z3.Implies(transition, present))
        for i in negative + positive:
            incident[i].append(transition)

    def endpoint(name, face):
        if face is None:
            eligible = range(len(cells))
        else:
            face = tuple(sorted(face))
            if face not in boundary:
                raise ValueError(f"{name} must be a boundary vertex triple")
            negative, positive = owners[face]
            eligible = negative or positive
        variables = {i: z3.Bool(f"{name}_{i}") for i in eligible}
        solver.add(z3.PbEq([(var, 1) for var in variables.values()], 1))
        for i, var in variables.items():
            solver.add(z3.Implies(var, tet[i]))
        return variables

    starts = endpoint("start", start)
    finishes = endpoint("finish", finish)
    for i, selected in enumerate(tet):
        degree = incident[i] + [end[i] for end in (starts, finishes) if i in end]
        if len(degree) < 2:
            solver.add(z3.Not(selected))
        else:
            solver.add(z3.Implies(selected, z3.PbEq([(var, 1) for var in degree], 2)))

    stats = {"candidate_cells": len(cells), "interior_triangles": len(transitions),
             "anchor_facet": facet, "anchor_edge": edge, "cycle_cuts": 0}
    if max_cells is not None:
        stats["max_cells"] = max_cells
    deadline = None if timeout_ms is None else monotonic() + timeout_ms / 1000
    while True:
        if deadline is not None:
            remaining = ceil(1000 * (deadline - monotonic()))
            if remaining < 1:
                return {"status": "unknown", "reason": "timeout", **stats}
            solver.set(timeout=remaining)
        result = solver.check()
        if result == z3.unsat:
            return {"status": "unsat", **stats}
        if result == z3.unknown:
            return {"status": "unknown", "reason": solver.reason_unknown(), **stats}

        model = solver.model()

        def chosen(var, model=model):
            return z3.is_true(model.eval(var, model_completion=True))

        selected = {i for i, var in enumerate(tet) if chosen(var)}
        first = next(i for i, var in starts.items() if chosen(var))
        last = next(i for i, var in finishes.items() if chosen(var))
        neighbors = defaultdict(list)
        for face, transition in transitions.items():
            if not chosen(transition):
                continue
            negative, positive = owners[face]
            a = next(i for i in negative if i in selected)
            b = next(i for i in positive if i in selected)
            neighbors[a].append((b, transition))
            neighbors[b].append((a, transition))

        path = [first]
        while path[-1] != last:
            previous = path[-2] if len(path) > 1 else None
            path.append(next(i for i, _ in neighbors[path[-1]] if i != previous))
        if len(path) == len(selected):
            return {"status": "sat", "path": [cells[i] for i in path],
                    "cells": [cells[i] for i in sorted(selected)], **stats}

        remaining_cells = selected - set(path)
        while remaining_cells:
            # The degree constraints partition the other cells into cycles.
            # Block a cycle's joint cell and transition choice. The same face
            # can participate again if one of its owners changes.
            i = min(remaining_cells)
            cut = []
            previous = None
            while i in remaining_cells:
                remaining_cells.remove(i)
                other, transition = next(pair for pair in neighbors[i] if pair[0] != previous)
                cut.extend((tet[i], transition))
                previous, i = i, other
            solver.add(z3.Not(z3.And(*cut)))
            stats["cycle_cuts"] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", type=Path, help="JSON coordinate array or points/vertices object")
    parser.add_argument("--timeout-ms", type=int)
    parser.add_argument("--max-cells", type=int, help="maximum number of selected tetrahedra")
    parser.add_argument("--start", nargs=3, type=int, help="prescribed starting boundary triangle")
    parser.add_argument("--finish", nargs=3, type=int, help="prescribed finishing boundary triangle")
    args = parser.parse_args()
    data = json.loads(args.points.read_text())
    if isinstance(data, dict):
        data = data["points"] if "points" in data else data["vertices"]
    result = solve(data, timeout_ms=args.timeout_ms, start=args.start, finish=args.finish,
                   max_cells=args.max_cells)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
