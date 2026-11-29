"""Check interior-line block expansion on small two-cell instances."""

from collections import Counter
from functools import cache
from itertools import combinations, pairwise, permutations, product
from math import comb

from count import contains_other_point, is_simple


@cache
def simple_cycles(points):
    legal = {
        frozenset(edge) for edge in combinations(range(len(points)), 2)
        if not contains_other_point(points, edge)
    }
    return tuple(
        cycle for tail in permutations(range(1, len(points)))
        if tail[0] < tail[-1]
        for cycle in ((0,) + tail + (0,),)
        if all(frozenset(edge) in legal for edge in pairwise(cycle))
        and is_simple(points, cycle)
    )


def fixture(left_size, right_size):
    return (
        tuple((4 + offset, 0) for offset in range(left_size))
        + tuple((28 + offset, 0) for offset in range(right_size))
        + ((0, 18), (36, 18), (18, -9))
    )


def expansions(size, blocks, opposite):
    return sum(
        comb(opposite, j) * comb(size - j - 1, blocks - 1)
        for j in range(opposite + 1)
        if size - j >= blocks
    )


@cache
def skeletons(left_size, right_size):
    points = fixture(left_size, right_size)
    line_size = left_size + right_size
    for_bridge = Counter()
    for cycle in simple_cycles(points):
        edges = {frozenset(edge) for edge in pairwise(cycle)}
        bridge = frozenset((left_size - 1, left_size))
        if any(
            edge != bridge and max(edge) < line_size
            for edge in edges
        ):
            continue

        opposite = [0, 0]
        order = cycle[:-1]
        for index, vertex in enumerate(order):
            if vertex < line_size:
                before = points[order[index - 1]]
                after = points[cycle[index + 1]]
                if before[1] * after[1] < 0:
                    opposite[vertex >= left_size] += 1
        for_bridge[(bridge in edges, *opposite)] += 1
    return for_bridge


def verify():
    for neighbors, expected in (
        (((0, 2), (2, 2)), 1),
        (((0, 2), (0, -2)), 2),
    ):
        points = ((3, 0), (4, 0)) + neighbors
        assert sum(
            any({a, b} == {0, 1} for a, b in pairwise(cycle))
            for cycle in simple_cycles(points)
        ) == expected

    for m, n in product(range(1, 4), repeat=2):
        predicted = Counter()
        for a, b in product(range(1, m + 1), range(1, n + 1)):
            for (bridge, left, right), count in skeletons(a, b).items():
                predicted[bridge] += count * expansions(m, a, left) * expansions(n, b, right)

        actual = Counter(
            any({a, b} == {m - 1, m} for a, b in pairwise(cycle))
            for cycle in simple_cycles(fixture(m, n))
        )
        assert actual == predicted, (m, n, actual, predicted)
        print(f"Cell sizes {m}, {n}: {actual[True]} using bridge, {actual[False]} omitting bridge")

    print("Long block lifts: 1 for same-side attachments, 2 for opposite-side attachments")


if __name__ == "__main__":
    verify()
