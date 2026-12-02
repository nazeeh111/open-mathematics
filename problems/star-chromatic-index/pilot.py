"""Replay the fixed star chromatic index pilot using only the standard library."""

import argparse
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path


# Edge positions name individual edges, including copies with the same endpoints.
CONTROLS = {
    "four-edge path": tuple((v, v + 1) for v in range(4)),
    "square with one doubled edge": ((0, 1), (1, 2), (2, 3), (3, 0), (0, 1)),
    "three parallel edges": ((0, 1),) * 3,
}
TARGETS = {
    "K4": (tuple(combinations(range(4), 2)), (4, 5)),
    "K3,3": (tuple(product(range(3), range(3, 6))), (5, 6)),
}
NODE_LIMIT = 1_000_000


def named_constraints(edges):
    """Return incident edge pairs and four-edge alternating constraints."""
    incidence = {}
    for edge, (u, v) in enumerate(edges):
        incidence.setdefault(u, []).append((edge, v))
        incidence.setdefault(v, []).append((edge, u))
    incident = {
        tuple(sorted((first, second)))
        for neighbors in incidence.values()
        for (first, _), (second, _) in combinations(neighbors, 2)
    }
    alternating = set()

    def extend(vertices, path):
        for edge, vertex in incidence[vertices[-1]]:
            if vertex not in vertices:
                if len(path) == 3:
                    add_alternation((*path, edge))
                else:
                    extend((*vertices, vertex), (*path, edge))
            elif len(path) == 3 and vertex == vertices[0]:
                add_alternation((*path, edge))

    def add_alternation(path):
        first = tuple(sorted(path[::2]))
        second = tuple(sorted(path[1::2]))
        alternating.add(tuple(sorted((first, second))))

    for vertex in incidence:
        extend((vertex,), ())
    return sorted(incident), sorted(alternating)


def accepts_constraints(constraints, colors):
    incident, alternating = constraints
    return all(colors[a] != colors[b] for a, b in incident) and all(
        colors[a] != colors[c] or colors[b] != colors[d]
        for (a, c), (b, d) in alternating
    )


def direct_accepts(edges, colors):
    """Check the definition using color incidences and four-edge subsets."""
    used = set()
    for (u, v), color in zip(edges, colors):
        if (u, color) in used or (v, color) in used:
            return False
        used.update(((u, color), (v, color)))

    for subset in combinations(zip(edges, colors), 4):
        if len({color for _, color in subset}) > 2:
            continue
        degrees = Counter(vertex for edge, _ in subset for vertex in edge)
        if sorted(degrees.values()) not in ([1, 1, 2, 2, 2], [2, 2, 2, 2]):
            continue
        reached = {next(iter(degrees))}
        # Each pass reaches at least one new vertex if an edge leaves the set.
        for _ in range(4):
            for (u, v), _ in subset:
                if u in reached or v in reached:
                    reached.update((u, v))
        if len(reached) == len(degrees):
            return False
    return True


def compare_controls(edges):
    constraints = named_constraints(edges)
    results = []
    for palette in range(1, 4):
        accepted = 0
        checked = 0
        for colors in product(range(palette), repeat=len(edges)):
            direct = direct_accepts(edges, colors)
            if accepts_constraints(constraints, colors) != direct:
                raise RuntimeError(f"Constraint discrepancy for {edges}, assignment {colors}")
            accepted += direct
            checked += 1
        results.append({"palette": palette, "assignments": checked, "accepted": accepted})
    return results


def solve(edges, palette, budget):
    incident, alternating = named_constraints(edges)
    incident_at = [[] for _ in edges]
    alternating_at = [[] for _ in edges]
    for a, b in incident:
        incident_at[b].append(a)
    for first, second in alternating:
        alternating_at[max(*first, *second)].append((first, second))

    colors = []
    nodes = 0

    def extend():
        nonlocal nodes
        if len(colors) == len(edges):
            return tuple(colors)
        edge = len(colors)
        for color in range(palette):
            if nodes >= budget:
                raise RuntimeError("Exceeded the combined search node ceiling")
            nodes += 1
            if any(colors[other] == color for other in incident_at[edge]):
                continue
            colors.append(color)
            if all(
                colors[a] != colors[c] or colors[b] != colors[d]
                for (a, c), (b, d) in alternating_at[edge]
            ):
                witness = extend()
                if witness is not None:
                    return witness
            colors.pop()
        return None

    witness = extend()
    if witness is not None and not direct_accepts(edges, witness):
        raise RuntimeError(f"Independent check rejected witness {witness} for {edges}")
    return witness, nodes


def run():
    controls = {
        name: {"edges": edges, "palettes": compare_controls(edges)}
        for name, edges in CONTROLS.items()
    }
    targets = {}
    # Charge every exhaustively checked control assignment to the ceiling as well.
    control_assignments = sum(
        row["assignments"] for control in controls.values() for row in control["palettes"]
    )
    search_nodes = 0
    for name, (edges, palettes) in TARGETS.items():
        rows = []
        for palette in palettes:
            witness, nodes = solve(edges, palette, NODE_LIMIT - control_assignments - search_nodes)
            search_nodes += nodes
            if (witness is not None) != (palette == palettes[-1]):
                raise RuntimeError(f"Unexpected decision for {name} at palette {palette}: {witness}")
            rows.append({"palette": palette, "assignments_tried": nodes, "witness": witness})
        targets[name] = {"edges": edges, "palettes": rows}
    return {
        "combined_node_limit": NODE_LIMIT,
        "combined_nodes_charged": control_assignments + search_nodes,
        "controls": controls,
        "targets": targets,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with adjacent results.json")
    args = parser.parse_args()
    result = json.dumps(run(), indent=2) + "\n"
    if args.check:
        if result != Path(__file__).with_name("results.json").read_text():
            raise SystemExit("Pilot replay differed from results.json")
        print("Pilot replay matches results.json.")
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
