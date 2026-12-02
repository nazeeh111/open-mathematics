"""Exhaust all tetrahedralizations and cap contacts on the six-point moment curve."""

from collections import Counter
from itertools import permutations
from pathlib import Path
from runpy import run_path

geometry = run_path(
    str(Path(__file__).resolve().parents[1] / "obstruction" / "enumerate.py")
)
points = [(t, t * t, t**3) for t in range(6)]
tets, compatible, internal, incidence = geometry["complex_data"](points)
cap = frozenset((0, 1, 5))
meshes = Counter()
cycle_meshes = Counter()
pairs = set()
for ids in geometry["triangulations"](compatible, internal, incidence):
    cells = [frozenset(tets[j]) for j in ids]
    n = len(cells)
    meshes[n] += 1
    graph = [
        {j for j, other in enumerate(cells) if len(cell & other) == 3} for cell in cells
    ]
    if n == 6:
        # In a connected graph all edges in cycles is equivalent to bridgelessness.
        for a, neighbors in enumerate(graph):
            for b in neighbors:
                seen = {a}
                stack = [a]
                while stack:
                    u = stack.pop()
                    for v in graph[u] - seen:
                        if (u, v) == (a, b):
                            continue
                        seen.add(v)
                        stack.append(v)
                assert len(seen) == n
    (start,) = [i for i, cell in enumerate(cells) if cap <= cell]
    count = 0
    for middle in permutations(set(range(n)) - {start}):
        if middle[0] > middle[-1]:
            continue
        order = (start, *middle, start)
        if all(v in graph[u] for u, v in zip(order, order[1:])):
            count += 1
            assert cells[start] == {0, 1, 4, 5}
            pairs.add(
                tuple(
                    sorted(
                        tuple(sorted(cap & cells[i])) for i in (middle[0], middle[-1])
                    )
                )
            )
    if count:
        cycle_meshes[n] += 1
assert meshes == {3: 1, 4: 2, 5: 2, 6: 1}
assert cycle_meshes == {5: 2, 6: 1}
assert pairs == {((0, 1), (1, 5))}
print("Six meshes. Three cyclic meshes. Only cap contact pair {01, 15}.")

# A minimum-rank-three example where *every* pulling lacks a spanning cycle.
prism = [
    (6, -1, 0),
    (0, 0, 6),
    (0, 0, -6),
    (12, 0, 6),
    (-1, 6, 0),
    (12, 0, -6),
    (0, 12, 6),
    (0, 12, -6),
    (7, 7, 0),
]
facet_labels = (
    (0, 1, 2),
    (0, 1, 3),
    (0, 2, 5),
    (0, 3, 5),
    (1, 2, 4),
    (1, 3, 6),
    (1, 4, 6),
    (2, 4, 7),
    (2, 5, 7),
    (3, 5, 8),
    (3, 6, 8),
    (4, 6, 7),
    (5, 7, 8),
    (6, 7, 8),
)
facets = set(map(frozenset, facet_labels))
from itertools import combinations

all_edges = {edge for f in facet_labels for edge in combinations(f, 2)}
missing = set(combinations(range(9), 2)) - all_edges
for added in combinations(missing, 2):
    edges = all_edges | set(added)
    assert any(
        all(
            not all(tuple(sorted((v, x))) in edges for v in f)
            for x in set(range(9)) - set(f)
        )
        for f in facets
    )


def cycles(cells):
    adj = [
        {j for j, other in enumerate(cells) if len(cell & other) == 3} for cell in cells
    ]
    if min(map(len, adj)) < 2:
        return

    def extend(path, remaining):
        if not remaining:
            if 0 in adj[path[-1]] and path[1] < path[-1]:
                yield path
        else:
            for j in sorted(remaining & adj[path[-1]]):
                yield from extend([*path, j], remaining - {j})

    yield from extend([0], set(range(1, len(cells))))


for apex in range(9):
    pull = [f | {apex} for f in facets if apex not in f]
    assert not list(cycles(pull))
    if apex == 1:
        assert len(pull) == 9
        graph = [
            {j for j, other in enumerate(pull) if len(cell & other) == 3}
            for cell in pull
        ]
        for a, neighbors in enumerate(graph):
            for b in neighbors:
                seen = {a}
                stack = [a]
                while stack:
                    u = stack.pop()
                    for v in graph[u] - seen:
                        if (u, v) != (a, b):
                            seen.add(v)
                            stack.append(v)
                assert len(seen) == len(pull)

tets, compatible, internal, incidence = geometry["complex_data"](prism)
boundary = {
    frozenset(f)
    for t, inside in zip(tets, internal)
    for f in combinations(t, 3)
    if f not in inside
}
assert boundary == facets
contacts = {f: set() for f in facets}
counts = Counter()
for ids in geometry["triangulations"](compatible, internal, incidence):
    cells = [frozenset(tets[i]) for i in ids]
    counts[len(cells)] += 1
    owners = [[f for f in facets if f <= c] for c in cells]
    for path in cycles(cells):
        for i, j in enumerate(path):
            for f in owners[j]:
                contacts[f].add(
                    tuple(
                        sorted(
                            tuple(sorted(f & cells[k]))
                            for k in (path[i - 1], path[(i + 1) % len(path)])
                        )
                    )
                )
assert counts == {9: 12, 10: 69, 11: 133, 12: 120, 13: 50, 14: 6}
assert all(len(row) == 3 for row in contacts.values())
print(
    "Minimum-three prism: zero cyclic pulls, 390 meshes, all contacts in these coordinates."
)
