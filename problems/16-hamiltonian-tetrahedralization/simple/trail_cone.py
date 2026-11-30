"""Decide whether a convex 3-polytope admits a Hamiltonian one-apex mesh."""

import json
from argparse import ArgumentParser
from collections import defaultdict
from functools import reduce
from itertools import pairwise
from math import ceil
from pathlib import Path
from time import monotonic

from z3 import Bool, Or, PbEq, SolverFor, Xor, is_true, sat, unsat

from cone import components, incidence, merge_at_face, perimeter, require, triangulate


def spanning_edges(faces, sides, deadline=None):
    """Select a connected spanning edge set with two leaves and even other degrees.

    Any spanning trail has a shortest contiguous subtrail that still spans.
    Neither endpoint of that subtrail can occur elsewhere, so both are leaves.
    The connected edge set of such a trail is therefore exactly what we need.
    """
    require(faces, "expected a nonempty graph")
    if len(faces) == 1:
        return ("sat", [])
    if deadline is not None and monotonic() >= deadline:
        return ("unknown", "timeout")
    incident = {face: [] for face in faces}
    variables = {side: Bool(f"edge_{i}") for i, side in enumerate(sides)}
    for side, (left, right) in sides.items():
        incident[left].append(variables[side])
        incident[right].append(variables[side])
    if any(not row for row in incident.values()):
        return ("unsat", [])

    solver = SolverFor("QF_FD")
    leaves = []
    for row in incident.values():
        leaf = PbEq([(variable, 1) for variable in row], 1)
        leaves.append(leaf)
        solver.add(Or(*row), reduce(Xor, row) == leaf)
    solver.add(PbEq([(leaf, 1) for leaf in leaves], 2))

    while True:
        if deadline is not None:
            remaining = ceil((deadline - monotonic()) * 1000)
            if remaining <= 0:
                return ("unknown", "timeout")
            solver.set(timeout=remaining)
        status = solver.check()
        if status == unsat:
            return ("unsat", [])
        if status != sat:
            return ("unknown", solver.reason_unknown())
        model = solver.model()
        selected = [
            side
            for side, var in variables.items()
            if is_true(model.eval(var, model_completion=True))
        ]
        group = components([[sides[side] for side in selected]])
        groups = set(group.values())
        if len(groups) == 1:
            return ("sat", selected)

        # Every connected spanning subgraph must cross each current component cut.
        for root in sorted(groups):
            solver.add(
                Or(
                    *[
                        variables[side]
                        for side, (left, right) in sides.items()
                        if (group[left] == root) != (group[right] == root)
                    ]
                )
            )


def assemble(facets, apex, faces, sides, selected):
    """Build local port matchings and open their joined circuit at the fake ports."""
    if len(faces) == 1:
        (face,) = faces
        polygon = facets[face]
        return {
            "trail": [face],
            "tetrahedra": [(apex, polygon[0], a, b) for a, b in pairwise(polygon[1:])],
        }

    used = {face: set() for face in faces}
    transitions = []
    for side in selected:
        left, right = sides[side]
        used[left].add(side)
        used[right].add(side)
        transitions.append(((left, side), (right, side)))

    rings = {face: perimeter(facets[face]) for face in faces}
    fake = [
        (face, next(side for side in rings[face] if side not in used[face]))
        for face in faces
        if len(used[face]) == 1
    ]
    require(len(fake) == 2, "expected two endpoint facets")
    for face, side in fake:
        used[face].add(side)

    ports = {
        face: [(face, side) for side in rings[face] if side in used[face]]
        for face in faces
    }
    matchings = {face: list(zip(ports[face][::2], ports[face][1::2])) for face in faces}
    while True:
        groups = components([*matchings.values(), transitions, [fake]])
        if len(set(groups.values())) == 1:
            break
        require(
            any(merge_at_face(matchings[f], ports[f], groups) for f in faces),
            "the connected port system admits no circuit merge",
        )

    # Colors are local to each facet. The same geometric side can be fake on
    # both ends and still has two separate ports. The artificial transition
    # joins their matchings into a circuit but is omitted from the mesh path.
    pieces = []
    within_facet = defaultdict(list)
    for face in faces:
        polygon = facets[face]
        color = {}
        bit = 0
        for vertex, side in zip(polygon, rings[face]):
            color[vertex] = bit
            bit ^= side in used[face]
        require(bit == 0, "odd number of ports at a facet")
        matching = [(a[1], b[1]) for a, b in matchings[face]]
        triangles = triangulate(polygon, matching, color)
        require(len(triangles) == len(polygon) - 2, "wrong triangle count")
        for triangle in triangles:
            ports_in_triangle = [
                side for side in perimeter(triangle) if color[side[0]] != color[side[1]]
            ]
            require(len(ports_in_triangle) == 2, "a triangle is monochromatic")
            for side in ports_in_triangle:
                within_facet[face, side].append(len(pieces))
            pieces.append((face, triangle))
    require(
        all(
            len(owners) == (1 if side in rings[face] else 2)
            for (face, side), owners in within_facet.items()
        ),
        "unexpected number of triangles at a local port",
    )

    adjacency = [[] for _ in pieces]

    def join(a, b):
        adjacency[a].append(b)
        adjacency[b].append(a)

    for owners in within_facet.values():
        if len(owners) == 2:
            join(*owners)
    for left, right in transitions:
        (a,) = within_facet[left]
        (b,) = within_facet[right]
        join(a, b)
    (start,) = within_facet[fake[0]]
    (finish,) = within_facet[fake[1]]

    order = []
    previous, current = None, start
    for _ in pieces:
        order.append(current)
        onward = [neighbor for neighbor in adjacency[current] if neighbor != previous]
        require(len(onward) <= 1, "the triangle order branches")
        if not onward:
            break
        previous, current = current, onward[0]
    require(
        len(set(order)) == len(pieces) and order[-1] == finish,
        "the triangle path misses pieces or ends at the wrong port",
    )
    visited = [pieces[i][0] for i in order]
    trail = [visited[0], *(b for a, b in pairwise(visited) if a != b)]
    require(len(trail) == len(selected) + 1, "the path misses selected transitions")
    return {
        "trail": trail,
        "tetrahedra": [(apex, *pieces[i][1]) for i in order],
    }


def solve(facets, apex=None, timeout_ms=None):
    """Decide over the specified apex or all apices, with a shared solver budget."""
    require(timeout_ms is None or timeout_ms > 0, "timeout must be positive")
    deadline = None if timeout_ms is None else monotonic() + timeout_ms / 1000
    owners, incident = incidence(facets)
    require(incident, "expected nonempty facets")
    require(apex is None or apex in incident, "unknown apex")
    unknown = {}
    for candidate in sorted(incident) if apex is None else [apex]:
        faces = sorted(set(range(len(facets))) - incident[candidate])
        require(faces, "expected a nonempty facet complement")
        excluded = incident[candidate]
        sides = {
            side: pair
            for side, pair in owners.items()
            if all(face not in excluded for face in pair)
        }
        status, evidence = spanning_edges(faces, sides, deadline)
        if status == "sat":
            return {
                "status": "sat",
                "apex": candidate,
                **assemble(facets, candidate, faces, sides, evidence),
            }
        if status == "unknown":
            unknown[candidate] = evidence
    if unknown:
        return {"status": "unknown", "apex": apex, "unknown_apices": unknown}
    return {"status": "unsat", "apex": apex}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON cyclic facet lists")
    parser.add_argument("--apex", type=int, help="test a specified apex")
    parser.add_argument(
        "--timeout-ms", type=int, help="shared solver budget in milliseconds"
    )
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    facets = data["facets"] if isinstance(data, dict) else data
    print(json.dumps(solve(facets, args.apex, args.timeout_ms), indent=2))


if __name__ == "__main__":
    main()
