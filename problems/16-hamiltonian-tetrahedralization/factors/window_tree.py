"""Replay the all-single-column pulling path on rank-three and rank-six examples."""
from collections import Counter
from itertools import pairwise

from strip_kernel import fixture, inspect


def walk_cycle(graph, start):
    path = [start]
    last = None
    current = start
    while True:
        choices = graph[current] - {last}
        following = min(choices)
        if following == start:
            return path
        assert following not in path
        path.append(following)
        last, current = current, following


def check_all_single(rank):
    cells = fixture([1] * (rank - 1), [1] * (rank - 1))
    mesh, hull, axes = inspect(cells)
    assert len(axes) == rank
    assert all(len(nbrs) in (2, 3) for nbrs in mesh.values())
    for nbrs in mesh.values():
        if len(nbrs) == 3:
            assert sum(len(mesh[n]) == 3 for n in nbrs) == 1

    poles = set().union(*axes)
    window_edges = set()
    retained = {f: set() for f in hull}
    for face, neighbors in hull.items():
        for neighbor in neighbors:
            edge = set(face) & set(neighbor)
            assert len(edge) == 2
            pole_count = len(edge & poles)
            if pole_count == 2:
                window_edges.add(tuple(sorted(edge)))
            if pole_count == 1:
                retained[face].add(neighbor)
    assert all(len(neighbors) == 2 for neighbors in retained.values())
    assert len(window_edges) == rank - 1
    degrees = Counter(x for edge in window_edges for x in edge)
    pole = min(x for x, degree in degrees.items() if degree == 1)

    around = {f for f in hull if pole in f}
    first = walk_cycle(retained, min(around))
    assert around <= set(first)
    # Rotate so that the complement interval begins the list.
    cut, = [i for i in range(len(first)) if first[i-1] in around and first[i] not in around]
    first = first[cut:] + first[:cut]
    path = first[:len(first) - len(around)]
    assert set(path) == set(first) - around
    opposite, = hull[path[-1]] - set(first)
    path.extend(walk_cycle(retained, opposite))
    assert len(path) == len(set(path)) == len(hull) - len(around)
    assert set(path) == set(hull) - around
    assert all(b in hull[a] for a, b in pairwise(path))
    print(f"rank {rank}, leaf pole {pole}, {len(path)} consecutive pulling tetrahedra")


if __name__ == "__main__":
    check_all_single(3)
    check_all_single(6)
