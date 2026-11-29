"""Compare the single-edge support criterion with exact cycle enumeration."""
from itertools import combinations, pairwise, permutations, product

from count import contains_other_point, is_simple
from near_hull import boundary_and_interior


def check(points):
    boundary, interior = boundary_and_interior(points)
    boundary_edges = {frozenset(edge) for edge in pairwise(boundary + boundary[:1])}
    visible = {edge for edge in combinations(range(len(points)), 2)
               if not contains_other_point(points, edge)}
    predicted = {edge for edge in visible
                 if any(points[i] in interior for i in edge)
                 or frozenset(points[i] for i in edge) in boundary_edges}

    observed = set()
    for tail in permutations(range(1, len(points))):
        if tail[0] > tail[-1]:
            continue
        path = (0,) + tail + (0,)
        edges = {tuple(sorted(edge)) for edge in pairwise(path)}
        if edges <= visible and is_simple(points, path):
            observed.update(edges)
    assert observed == predicted, (points, observed ^ predicted)


if __name__ == "__main__":
    grid = tuple(product(range(3), repeat=2))
    cases = 0
    for size in range(3, len(grid)+1):
        for points in combinations(grid, size):
            check(points)
            cases += 1
    print(f"Edge support agrees with exhaustive enumeration on {cases} point sets.")
