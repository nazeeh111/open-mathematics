"""Decide one-apex feasibility by contracting interior simple-vertex triangles."""

import json
from argparse import ArgumentParser
from itertools import chain, combinations
from pathlib import Path

from cone import incidence, require


def reduce_dual(facets, owners, incident, apex):
    """Keep every surviving geometric side as a distinct multigraph edge."""
    disk = set(range(len(facets))) - incident[apex]
    require(disk, "expected a nonempty facet complement")
    rim = {
        vertex
        for side, (left, right) in owners.items()
        if (left in disk) != (right in disk)
        for vertex in side
    }
    interior = set(incident) - rim - {apex}
    parent = {face: face for face in disk}

    def root(face):
        while face != parent[face]:
            parent[face] = parent[parent[face]]
            face = parent[face]
        return face

    simple_count = 0
    for vertex in sorted(interior):
        incident_faces = incident[vertex]
        if len(incident_faces) == 3:
            first, second, third = sorted(incident_faces)
            parent[root(second)] = root(first)
            parent[root(third)] = root(first)
            simple_count += 1

    index = {face: i for i, face in enumerate(sorted({root(f) for f in disk}))}
    edges = {}
    for side, (left, right) in owners.items():
        if left in disk and right in disk:
            a, b = index[root(left)], index[root(right)]
            if a != b:
                edges[side] = (a, b)
    return (
        len(index),
        edges,
        {
            "disk_facets": len(disk),
            "interior_simple_vertices": simple_count,
            "interior_nonsimple_vertices": len(interior) - simple_count,
        },
    )


def spanning_trail_decision(vertex_count, edges, max_rank=None):
    """Enumerate the connected spanning members of the zero- and two-odd cosets."""
    require(vertex_count > 0, "expected a nonempty multigraph")
    numbered = list(edges.values())
    adjacency = [[] for _ in range(vertex_count)]
    for i, (left, right) in enumerate(numbered):
        adjacency[left].append((right, 1 << i))
        adjacency[right].append((left, 1 << i))

    def reachable(start, edge_mask):
        seen = {start}
        pending = [start]
        while pending:
            for neighbor, bit in adjacency[pending.pop()]:
                if edge_mask & bit and neighbor not in seen:
                    seen.add(neighbor)
                    pending.append(neighbor)
        return seen

    # Paths from one root identify a spanning tree and give the parity
    # correction for every edge or chosen pair of odd endpoints.
    paths = {0: 0}
    tree = 0
    pending = [0]
    while pending:
        vertex = pending.pop()
        for neighbor, bit in adjacency[vertex]:
            if neighbor not in paths:
                paths[neighbor] = paths[vertex] ^ bit
                tree |= bit
                pending.append(neighbor)
    if len(paths) != vertex_count:
        # The rank of the full cycle space counts all connected components.
        component_count = 1
        unseen = set(range(vertex_count)) - paths.keys()
        all_edges = (1 << len(numbered)) - 1
        while unseen:
            unseen -= reachable(min(unseen), all_edges)
            component_count += 1
        return False, len(numbered) - vertex_count + component_count

    cycles = [
        (1 << i) ^ paths[left] ^ paths[right]
        for i, (left, right) in enumerate(numbered)
        if not tree & (1 << i)
    ]
    rank = len(cycles)
    if max_rank is not None and rank > max_rank:
        return None, rank
    for odd in chain([None], combinations(range(vertex_count), 2)):
        mask = 0 if odd is None else paths[odd[0]] ^ paths[odd[1]]
        # Toggling one generator at a time enumerates the coset in Gray order.
        for step in range(1 << rank):
            if step:
                generator = (step & -step).bit_length() - 1
                mask ^= cycles[generator]
            if (
                mask.bit_count() >= vertex_count - 1
                and len(reachable(0, mask)) == vertex_count
            ):
                return True, rank
    return False, rank


def solve(facets, apex=None, max_rank=None):
    """Report the exact decision and reduced graph size for each requested apex."""
    owners, incident = incidence(facets)
    require(incident, "expected nonempty facets")
    require(apex is None or apex in incident, "unknown apex")
    require(max_rank is None or max_rank >= 0, "cycle-rank cap must be nonnegative")
    answers = []
    candidates = sorted(incident) if apex is None else [apex]
    for candidate in candidates:
        vertices, edges, counts = reduce_dual(facets, owners, incident, candidate)
        exists, rank = spanning_trail_decision(vertices, edges, max_rank)
        answers.append(
            {
                "apex": candidate,
                "status": "unknown" if exists is None else "sat" if exists else "unsat",
                "spanning_trail": exists,
                "reduced_vertices": vertices,
                "reduced_edges": len(edges),
                "cycle_rank": rank,
                **counts,
            }
        )
    return answers if apex is None else answers[0]


def main():
    parser = ArgumentParser(
        description=__doc__,
        epilog="Exact enumeration is exponential in the reported reduced cycle rank.",
    )
    parser.add_argument("input", type=Path, help="JSON cyclic facet lists")
    parser.add_argument(
        "--apex", type=int, help="test a specified apex, or omit to test all"
    )
    parser.add_argument(
        "--max-rank", type=int, help="report unknown above this reduced cycle rank"
    )
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    facets = data["facets"] if isinstance(data, dict) else data
    print(json.dumps(solve(facets, args.apex, args.max_rank), indent=2))


if __name__ == "__main__":
    main()
