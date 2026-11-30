"""Check relative Euler weights and the incompatible polygon family."""

from itertools import combinations, pairwise, permutations, product

from count import crosses, is_simple, orientation


STRIP = ((0, 0), (1, 2), (2, 3), (3, 7), (4, 0))
PATHS = ((0, 2, 1, 3, 4), (0, 3, 2, 1, 4))


def cycle_edges(order):
    return frozenset(tuple(sorted(edge)) for edge in pairwise(order + order[:1]))


def is_interior(points, hull, edges):
    if not cycle_edges(hull) <= edges:
        return False
    for vertex in set(range(len(points))) - set(hull):
        neighbors = [b if a == vertex else a for a, b in edges if vertex in (a, b)]
        if not neighbors or any(
            all(orientation(points[vertex], points[start], points[end]) >= 0 for end in neighbors)
            for start in neighbors
        ):
            return False
    return True


def verify_euler(points, hull):
    assert all(orientation(*triple) for triple in combinations(points, 3))
    candidates = tuple(combinations(range(len(points)), 2))
    m = 3 * len(points) - len(hull) - 3
    faces = []
    for size in range(m + 1):
        for edges in combinations(candidates, size):
            if not any(crosses(points, a, b) for a, b in combinations(edges, 2)):
                faces.append(frozenset(edges))
    interior = [edges for edges in faces if is_interior(points, hull, edges)]

    count = 0
    for tail in permutations(range(1, len(points))):
        cycle = (0,) + tail
        if tail[0] > tail[-1] or not is_simple(points, cycle + (0,)):
            continue
        count += 1
        edges = cycle_edges(cycle)
        assert sum((-1) ** (m - len(face)) for face in interior if edges <= face) == 1
        if len(hull) < len(points):
            assert sum((-1) ** (m - len(face)) for face in faces if edges <= face) == 0
    return count


def verify_strips(strips):
    assert all(orientation(*triple) for triple in combinations(STRIP, 3))
    points = tuple((x + 5 * block, y) for block in range(strips) for x, y in STRIP)
    points += ((5 * strips, -1), (-1, -1))
    scale = 1 + (5 * strips + 2) ** 3
    points = tuple((x, scale * y + x * x) for x, y in points)
    assert all(orientation(*triple) for triple in combinations(points, 3))

    polygons = []
    for choices in product((0, 1), repeat=strips):
        cycle = tuple(5 * block + vertex for block, choice in enumerate(choices) for vertex in PATHS[choice])
        cycle += (5 * strips, 5 * strips + 1)
        assert is_simple(points, cycle + (0,))
        polygons.append(cycle_edges(cycle))

    assert all(
        any(crosses(points, edge, other) for edge, other in product(first, second))
        for first, second in combinations(polygons, 2)
    )


def verify():
    convex = ((0, 0), (1, 1), (2, 4), (3, 9), (4, 16))
    nonconvex = ((0, 0), (6, 0), (5, 5), (0, 4), (2, 1))
    assert verify_euler(convex, (0, 1, 2, 3, 4)) == 1
    assert verify_euler(nonconvex, (0, 1, 2, 3)) == 4
    verify_strips(4)
    print("Relative Euler weight is one for every polygon in the two fixtures")
    print("All 16 four-strip polygons have mutually incompatible triangulation support")


if __name__ == "__main__":
    verify()
