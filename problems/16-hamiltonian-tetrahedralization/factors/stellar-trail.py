"""Expand a certified spanning Euler tour to a Hamiltonian cycle of stellar subdivisions."""

from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

construct = run_path(str(Path(__file__).with_name("collapsible.py")))["run"]


def expand(cells, edges):
    cells = list(map(frozenset, cells))
    adjacency = [set() for _ in cells]
    for a, b in edges:
        assert len(cells[a] & cells[b]) == 3 and b not in adjacency[a]
        adjacency[a].add(b)
        adjacency[b].add(a)
    repeated = [i for i, row in enumerate(adjacency) if len(row) == 4]
    assert all(len(row) in (2, 4) for row in adjacency)
    start = max(set().union(*cells)) + 1
    tip = dict(zip(repeated, range(start, start + len(repeated))))
    stack = [0]
    trail = []
    while stack:
        a = stack[-1]
        if adjacency[a]:
            b = min(adjacency[a])
            adjacency[a].remove(b)
            adjacency[b].remove(a)
            stack.append(b)
        else:
            trail.append(stack.pop())
    assert len(trail) == len(edges) + 1 and trail[0] == trail[-1]
    trail.pop()
    mesh = {t for i, t in enumerate(cells) if i not in tip}
    for i, s in tip.items():
        mesh.update(frozenset((*f, s)) for f in combinations(cells[i], 3))
    cycle = []
    for j, i in enumerate(trail):
        if i in tip:
            for neighbor in (trail[j - 1], trail[(j + 1) % len(trail)]):
                cycle.append((cells[i] & cells[neighbor]) | {tip[i]})
        else:
            cycle.append(cells[i])
    assert set(cycle) == mesh and len(cycle) == len(mesh)
    assert all(len(a & b) == 3 for a, b in pairwise(cycle + [cycle[0]]))
    assert len(tip) == len(edges) - len(cells)
    return len(tip), len(cycle)


def low_degree_order(points):
    """Reverse minimum hull-degree deletions; all input quadruples are independent."""
    facets = run_path(str(Path(__file__).resolve().parents[1] / "two_facets.py"))[
        "facets"
    ]
    alive = list(points)
    deleted = []
    while len(alive) > 4:
        triangles = facets(alive)
        degree = [
            sum(i in triangle for triangle in triangles) for i in range(len(alive))
        ]
        i = min(range(len(alive)), key=degree.__getitem__)
        assert degree[i] <= 5 and (len(alive) >= 12 or degree[i] <= 4)
        deleted.append(alive.pop(i))
    return alive + deleted[::-1]


if __name__ == "__main__":
    for n in (7, 26):
        points = [(i, i * i, i**3) for i in range(n)]
        for name, ordered in [
            ("natural", points),
            ("low-degree", low_degree_order(points)),
        ]:
            report = construct(ordered)
            count = len(report["cells"])
            extras, size = expand(report["cells"], report["edges"])
            if name == "low-degree":
                assert extras <= count - n + 2 <= max(n - 5, 2 * n - 16)
            print(
                f"{name}: {n} hull vertices, {count} original cells, {extras} interior points of degree four, {size}-cell cycle."
            )
