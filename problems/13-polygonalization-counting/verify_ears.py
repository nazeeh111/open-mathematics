"""Verify an integer dependence between directed ear-incidence vectors."""

from collections import Counter
from itertools import combinations, pairwise

from count import crosses, is_simple, orientation


POINTS = ((5, 16), (40, 15), (2, 12), (45, 15), (13, 32), (20, 25), (15, 47))
CERTIFICATE = (
    (-2, (0, 4, 5, 3, 1, 2, 6)),
    (-1, (0, 4, 6, 3, 2, 1, 5)),
    (-1, (0, 5, 2, 1, 4, 3, 6)),
    (1, (0, 1, 2, 6, 3, 4, 5)),
    (1, (0, 4, 5, 1, 3, 2, 6)),
    (-1, (0, 2, 3, 1, 5, 4, 6)),
    (2, (0, 2, 1, 3, 5, 4, 6)),
    (-1, (0, 1, 2, 4, 5, 6, 3)),
    (1, (0, 4, 6, 3, 1, 2, 5)),
    (1, (0, 4, 3, 5, 1, 2, 6)),
    (-1, (0, 2, 1, 3, 6, 5, 4)),
    (-1, (0, 2, 1, 5, 3, 4, 6)),
    (-1, (0, 5, 4, 1, 2, 3, 6)),
    (2, (0, 1, 2, 3, 6, 5, 4)),
)


def signed_double_area(points, cycle):
    return sum(
        points[a][0] * points[b][1] - points[a][1] * points[b][0]
        for a, b in pairwise(cycle + cycle[:1])
    )


def inside_polygon(doubled_points, edges, query):
    crossings = 0
    for left, right in edges:
        a, b = doubled_points[left], doubled_points[right]
        if (a[1] > query[1]) != (b[1] > query[1]):
            sign = orientation(a, b, query)
            assert sign
            crossings += (sign > 0) == (b[1] > a[1])
    return crossings % 2 == 1


def ear_triples(points, cycle):
    assert set(cycle) == set(range(len(points))) and len(cycle) == len(points)
    assert is_simple(points, cycle + cycle[:1])
    area = signed_double_area(points, cycle)
    assert area
    if area < 0:
        cycle = cycle[::-1]

    edges = tuple(pairwise(cycle + cycle[:1]))
    doubled_points = tuple((2 * x, 2 * y) for x, y in points)
    for index, b in enumerate(cycle):
        a, c = cycle[index - 1], cycle[(index + 1) % len(cycle)]
        triangle = (a, b, c)
        if orientation(*(points[j] for j in triangle)) < 0:
            continue
        sides = tuple(pairwise(triangle + triangle[:1]))
        empty = not any(
            all(orientation(points[u], points[v], point) > 0 for u, v in sides)
            for j, point in enumerate(points)
            if j not in triangle
        )
        cuts_boundary = any(crosses(points, (a, c), edge) for edge in edges)
        midpoint = (points[a][0] + points[c][0], points[a][1] + points[c][1])
        interior_shortcut = not cuts_boundary and inside_polygon(doubled_points, edges, midpoint)
        assert interior_shortcut == empty
        if interior_shortcut:
            deletion = cycle[:index] + cycle[index + 1:]
            assert is_simple(points, deletion + deletion[:1])
            assert signed_double_area(points, deletion) > 0
            yield triangle


def verify():
    assert all(orientation(*triple) for triple in combinations(POINTS, 3))
    incidence = Counter()
    for coefficient, cycle in CERTIFICATE:
        ears = tuple(ear_triples(POINTS, cycle))
        assert len(ears) >= 2
        for ear in ears:
            incidence[ear] += coefficient
    assert incidence and all(value == 0 for value in incidence.values())
    assert sum(coefficient for coefficient, _ in CERTIFICATE) == -1
    print("Verified 14 polygons: signed directed-ear incidences cancel, coefficients sum to -1")


if __name__ == "__main__":
    verify()
