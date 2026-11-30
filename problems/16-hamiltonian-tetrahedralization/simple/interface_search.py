"""Search Hamiltonian two-pole meshes made of facet cones and edge tetrahedra."""

import json
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
from math import ceil
from pathlib import Path
from runpy import run_path
from time import monotonic

from z3 import (
    Bool,
    BoolVal,
    Implies,
    Not,
    Or,
    PbEq,
    PbLe,
    SolverFor,
    is_true,
    sat,
    unsat,
)

from check import det

CHECK = run_path(
    str(Path(__file__).resolve().parents[1] / "hard-search" / "verify.py")
)["check"]


def equal_count(variables, count):
    if not variables:
        return BoolVal(count == 0)
    return PbEq([(v, 1) for v in variables], count)


def alternating_components(graph):
    """Return the ordered path and edge sets of any disjoint cycles."""
    remaining = set(graph)
    path = []
    cycles = []
    while remaining:
        start = next((i for i in remaining if len(graph[i]) == 1), min(remaining))
        previous = None
        current = start
        order = []
        edges = []
        while current in remaining:
            remaining.remove(current)
            order.append(current)
            onward = [(i, edge) for i, edge in graph[current] if i != previous]
            if not onward:
                break
            neighbor, edge = onward[0]
            edges.append(edge)
            previous, current = current, neighbor
        if len(graph[start]) == 1:
            path = order
        else:
            cycles.append(edges)
    return path, cycles


def solve(points, facets, a, b, timeout_ms=None, blocks=()):
    """Search one noncofacial pole pair with an optional shared time limit."""
    if timeout_ms is not None and timeout_ms <= 0:
        raise ValueError("timeout must be positive")
    deadline = None if timeout_ms is None else monotonic() + timeout_ms / 1000
    if not 0 <= a < len(points) or not 0 <= b < len(points) or a == b:
        raise ValueError("expected distinct hull vertex indices")
    if any(len(p) != 3 or any(type(x) is not int for x in p) for p in points):
        raise ValueError("expected integer coordinates in three dimensions")
    if len({tuple(p) for p in points}) != len(points):
        raise ValueError("expected distinct hull vertices")
    if any(
        len(f) != 3
        or len(set(f)) != 3
        or any(type(v) is not int for v in f)
        or min(f) < 0
        or max(f) >= len(points)
        for f in facets
    ):
        raise ValueError("expected distinct vertex indices in each facet")
    boundary = {tuple(sorted(f)) for f in facets}
    if len(facets) != len(boundary) or len(boundary) != 2 * len(points) - 4:
        raise ValueError("expected the full simplicial boundary")
    for face in boundary:
        triangle = [points[v] for v in face]
        distances = [
            det(*triangle, point) for v, point in enumerate(points) if v not in face
        ]
        if not distances or not (min(distances) > 0 or max(distances) < 0):
            raise ValueError("facet lacks strict support")
    owners = {}
    around = defaultdict(list)
    for f in sorted(boundary):
        if a in f and b in f:
            raise ValueError("expected noncofacial poles")
        if a in f or b in f:
            owners[f] = BoolVal(a in f)
        else:
            owners[f] = Bool(f"owner_{len(owners)}")
        for edge in combinations(f, 2):
            around[edge].append(f)
    if any(len(rows) != 2 for rows in around.values()):
        raise ValueError("expected two boundary facets at each edge")

    solver = SolverFor("QF_FD")
    cells = []
    selected = []
    face_sides = defaultdict(lambda: {False: [], True: []})

    def add_cell(vertices, active):
        cell = tuple(sorted(vertices))
        if det(*(points[v] for v in cell)) == 0:
            solver.add(Not(active))
            return
        index = len(cells)
        selected.append(active)
        cells.append(cell)
        for vertex in cell:
            face = tuple(v for v in cell if v != vertex)
            face_sides[face][
                det(*(points[v] for v in face), points[vertex]) > 0
            ].append(index)

    for face, owner in owners.items():
        if a not in face and b not in face:
            add_cell((*face, a), owner)
            add_cell((*face, b), Not(owner))
    for edge, (f, g) in around.items():
        if a not in edge and b not in edge:
            add_cell((*edge, a, b), owners[f] != owners[g])

    # Each boundary face has one incident cell. Each used internal face
    # has one on each side. The resulting positive chain has boundary
    # equal to the oriented hull, forcing multiplicity one in the interior.
    graph_edges = [[] for _ in cells]
    transitions = []
    for face in sorted(boundary | face_sides.keys()):
        signs = face_sides[face]
        if face in boundary:
            solver.add(
                equal_count([selected[i] for ids in signs.values() for i in ids], 1)
            )
            continue
        sides = [[selected[i] for i in ids] for ids in signs.values()]
        solver.add(Or(*sides[0]) == Or(*sides[1]))
        for row in sides:
            if len(row) > 1:
                solver.add(PbLe([(v, 1) for v in row], 1))
        for i in signs[False]:
            for j in signs[True]:
                edge = Bool(f"path_{len(transitions)}")
                solver.add(Implies(edge, selected[i]), Implies(edge, selected[j]))
                graph_edges[i].append(edge)
                graph_edges[j].append(edge)
                transitions.append((i, j, edge))

    leaves = []
    for active, row in zip(selected, graph_edges):
        leaf = equal_count(row, 1)
        solver.add(Implies(active, Or(leaf, equal_count(row, 2))))
        leaves.append(leaf)
    solver.add(equal_count(leaves, 2))

    if blocks:
        from weight_family import mckay_sphere, verify_fragment, verify_nonham

        _, rotation = mckay_sphere()
        verify_nonham(rotation)
        indices = {cell: i for i, cell in enumerate(cells)}
        for block in blocks:
            verify_fragment(block, rotation)
            faces = [tuple(sorted(f)) for f in block]
            if not set(faces) <= boundary:
                raise ValueError("block contains a nonboundary face")
            if any(a in f or b in f for f in faces):
                continue
            owners_in_block = [owners[f] for f in faces]
            split = Or(*(owner != owners_in_block[0] for owner in owners_in_block[1:]))
            # Without an endpoint, a monochromatic fragment has to use two
            # of its three ports and span the fragment between them. Closing
            # that path through the deleted vertex would give a McKay cycle.
            endpoint = Or(
                *[
                    leaves[indices[tuple(sorted((*f, pole)))]]
                    for f in faces
                    for pole in (a, b)
                ]
            )
            solver.add(Or(split, endpoint))

    while True:
        if deadline is not None:
            remaining = ceil((deadline - monotonic()) * 1000)
            if remaining <= 0:
                return {"status": "unknown", "reason": "timeout"}
            solver.set(timeout=remaining)
        status = solver.check()
        if status == unsat:
            return {"status": "unsat"}
        if status != sat:
            return {"status": "unknown", "reason": solver.reason_unknown()}
        model = solver.model()

        graph = {
            i: []
            for i, active in enumerate(selected)
            if is_true(model.eval(active, model_completion=True))
        }
        for i, j, edge in transitions:
            if is_true(model.eval(edge, model_completion=True)):
                graph[i].append((j, edge))
                graph[j].append((i, edge))
        path, cycles = alternating_components(graph)
        if cycles:
            for cycle in cycles:
                solver.add(Or(*(Not(edge) for edge in cycle)))
            continue
        ordered = [cells[i] for i in path]
        report = CHECK(points, facets, ordered)
        return {"status": "sat", "cells_in_path_order": ordered, "verification": report}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("polytope", type=Path)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--timeout-ms", type=int)
    parser.add_argument(
        "--mckay-blocks",
        action="store_true",
        help="enforce verified fixture patch endpoint bounds",
    )
    args = parser.parse_args()
    data = json.loads(args.polytope.read_text())
    print(
        json.dumps(
            {
                "poles": [args.a, args.b],
                **solve(
                    data["vertices"],
                    data["facets"],
                    args.a,
                    args.b,
                    args.timeout_ms,
                    data["blocks"] if args.mckay_blocks else (),
                ),
            }
        )
    )


if __name__ == "__main__":
    main()
