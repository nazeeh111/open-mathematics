"""Exact counting and a prefix-state counterexample for integer point sets."""

import argparse
from functools import cache
from itertools import combinations, pairwise, permutations, product
import json


POINTS = ((0, 5), (1, 0), (2, 1), (3, 6), (4, 7), (5, 3), (5, 5), (10, 0))
PREFIXES = ((0, 3, 2, 4, 7, 6), (0, 3, 4, 2, 7, 6))
STRIP_POINTS = ((0, 5), (1, 5), (2, 0), (3, 0), (4, 4), (5, 4))
STRIP_PREFIXES = ((0, 1, 2, 5), (0, 2, 1, 5))


def orientation(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def validate(points):
    if len(set(points)) != len(points):
        raise ValueError("points must be distinct")


def contains_other_point(points, edge):
    a, b = (points[index] for index in edge)
    return any(
        orientation(a, b, point) == 0
        and sum((x - y) * (x - z) for x, y, z in zip(point, a, b)) < 0
        for point in points
    )


def crosses(points, edge, other):
    a, b = (points[index] for index in edge)
    c, d = (points[index] for index in other)
    return (
        orientation(a, b, c) * orientation(a, b, d) < 0
        and orientation(c, d, a) * orientation(c, d, b) < 0
    )


def is_simple(points, path):
    return not any(
        crosses(points, edge, other)
        for edge, other in combinations(pairwise(path), 2)
    )


def count_by_permutations(points):
    validate(points)
    if len(points) < 3:
        return 0
    forbidden = {
        frozenset(edge) for edge in combinations(range(len(points)), 2)
        if contains_other_point(points, edge)
    }
    cycles = ((0,) + tail + (0,) for tail in permutations(range(1, len(points))) if tail[0] < tail[-1])
    return sum(
        all(frozenset(edge) not in forbidden for edge in pairwise(cycle)) and is_simple(points, cycle)
        for cycle in cycles
    )


def count_by_residual_conflicts(points):
    validate(points)
    if len(points) < 3:
        return 0

    vertices = frozenset(range(len(points)))
    edges = tuple(combinations(vertices, 2))
    crossings = {
        frozenset(edge): frozenset(
            frozenset(other) for other in edges if crosses(points, edge, other)
        )
        for edge in edges
    }
    forbidden = frozenset(
        frozenset(edge) for edge in edges if contains_other_point(points, edge)
    )

    @cache
    def visit(end, remaining, blocked):
        if not remaining:
            return int(frozenset((0, end)) not in blocked)

        count = 0
        for vertex in remaining:
            edge = frozenset((end, vertex))
            if edge in blocked:
                continue
            next_remaining = remaining - {vertex}
            active = next_remaining | {0, vertex}
            next_blocked = frozenset(
                obstacle for obstacle in blocked | crossings[edge]
                if obstacle <= active
            )
            count += visit(vertex, next_remaining, next_blocked)
        return count

    oriented = visit(0, vertices - {0}, forbidden)
    assert oriented % 2 == 0
    return oriented // 2


def verify_strip_family(blocks):
    scale = 1 + (6 * blocks) ** 3
    translated = (
        (6 * block + x, y) for block in range(blocks) for x, y in STRIP_POINTS
    )
    points = tuple((x, scale * y + x ** 2) for x, y in translated)
    assert all(orientation(*triple) != 0 for triple in combinations(points, 3))

    for choices in product((0, 1), repeat=blocks):
        prefix = tuple(
            6 * block + vertex
            for block, choice in enumerate(choices)
            for vertex in STRIP_PREFIXES[choice]
        )
        assert is_simple(points, prefix)
        for block, choice in enumerate(choices):
            signal = (6 * block + 3, 6 * block + 4)
            assert any(crosses(points, edge, signal) for edge in pairwise(prefix)) == (choice == 0)


def verify():
    validate(POINTS)
    assert all(orientation(*triple) != 0 for triple in combinations(POINTS, 3))
    prefixes = PREFIXES
    first, second = prefixes
    assert first[:2] == second[:2] and first[-2:] == second[-2:]
    assert set(first) == set(second)
    unused = tuple(sorted(set(range(len(POINTS))) - set(first)))
    completions = []
    for prefix in prefixes:
        assert is_simple(POINTS, prefix)
        visible = tuple(vertex for vertex in unused if is_simple(POINTS, prefix + (vertex,)))
        assert visible == (5,)
        visible_from_start = tuple(vertex for vertex in unused if is_simple(POINTS, (vertex,) + prefix))
        assert visible_from_start == (1,)
        completions.append(tuple(
            suffix for suffix in permutations(unused)
            if is_simple(POINTS, prefix + suffix + (prefix[0],))
        ))
    assert completions == [((5, 1),), ()]

    examples = (
        ((), 0),
        (((0, 0), (1, 0), (0, 1)), 1),
        (((0, 0), (2, 0), (2, 2), (0, 2)), 1),
        (((0, 0), (4, 0), (0, 4), (1, 1)), 3),
        (((0, 0), (1, 0), (2, 0)), 0),
        (((0, 0), (1, 0), (2, 0), (0, 1)), 1),
        (POINTS, 125),
    )
    for points, expected in examples:
        assert count_by_residual_conflicts(points) == count_by_permutations(points) == expected
    verify_strip_family(4)
    print(f"Witness completions: {completions}")
    print(f"Witness polygonalizations: {examples[-1][1]}")
    print("Verified all 16 prefix states with the same endpoints and unused set")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", nargs="?", help="path to a JSON array of integer coordinate pairs")
    parser.add_argument("--cross-check", action="store_true", help="also count by permutations")
    args = parser.parse_args()
    if args.points is None:
        verify()
        return
    with open(args.points, encoding="utf-8") as stream:
        data = json.load(stream)
    if not isinstance(data, list) or any(
        not isinstance(point, list) or len(point) != 2
        or any(type(coordinate) is not int for coordinate in point)
        for point in data
    ):
        parser.error("expected a JSON array of integer coordinate pairs")
    points = tuple(map(tuple, data))
    try:
        count = count_by_residual_conflicts(points)
    except ValueError as error:
        parser.error(str(error))
    if args.cross_check:
        assert count == count_by_permutations(points)
    print(count)


if __name__ == "__main__":
    main()
