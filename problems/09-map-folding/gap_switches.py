"""Check the fixed-projection family with unbounded outer-row switches."""

import argparse
from itertools import combinations

from strip_join import hinges


PREFIX = (
    (0, 0), (2, 0), (1, 0), (0, 2), (0, 3), (1, 3),
    (1, 2), (1, 1), (1, 4), (0, 4), (2, 4),
)
SUFFIX = ((2, 1), (2, 2), (2, 3), (0, 1))


def stack_for(copies):
    width = 5 * copies

    def shifted(sequence, copy):
        return [
            (2 - row if copy % 2 else row) * width + 5 * copy + col
            for row, col in sequence
        ]

    return [
        cell for copy in range(copies) for cell in shifted(PREFIX, copy)
    ] + [
        cell for copy in reversed(range(copies)) for cell in shifted(SUFFIX, copy)
    ]


def ranks(order):
    return {cell: rank for rank, cell in enumerate(order)}


def noncrossing(order, edges):
    rank = ranks(order)
    sides = [[] for _ in range(4)]
    for first, second, side in edges:
        sides[side].append(sorted((rank[first], rank[second])))
    return all(
        (a < c < b) == (a < d < b)
        for intervals in sides
        for (a, b), (c, d) in combinations(intervals, 2)
    )


def check(copies):
    width = 5 * copies
    stack = stack_for(copies)
    edges = list(hinges(3, width))
    assert sorted(stack) == list(range(3 * width))
    assert noncrossing(stack, edges)

    upper = ranks(cell for cell in stack if cell < 2 * width)
    lower = ranks(cell for cell in stack if cell >= width)
    middle = [cell for cell in stack if cell // width == 1]
    edge_set = {(min(a, b), max(a, b), side) for a, b, side in edges}

    selected = []
    for copy in range(0, copies, 2):
        offset = 5 * copy
        selected.append((offset + 2, offset + 1))
        if copy + 1 < copies:
            selected.append((2 * width + offset + 4, 2 * width + offset + 3))
    for opening, closing in selected:
        assert (min(opening, closing), max(opening, closing), 1) in edge_set
        projection = upper if closing < width else lower
        assert projection[opening] < projection[middle[-1]] < projection[closing]
    for (first, _), (second, _) in zip(selected, selected[1:]):
        first_projection = upper if first < width else lower
        second_projection = upper if second < width else lower
        assert any(
            first_projection[first] < first_projection[separator]
            and second_projection[separator] < second_projection[second]
            for separator in middle
        )

    closings = [closed for _, closed in reversed(selected)]
    rank = ranks(stack)
    consecutive = list(zip(closings, closings[1:]))
    assert all(rank[first] < rank[second] for first, second in consecutive)
    forced_switches = sum(first // width != second // width for first, second in consecutive)
    assert forced_switches == copies - 1
    unit = 'switch' if forced_switches == 1 else 'switches'
    print(f'3 x {width}: valid stack; fixed projections force at least {forced_switches} {unit}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('copies', nargs='*', type=int, default=[1, 3, 5, 10])
    for count in parser.parse_args().copies:
        if count < 1:
            parser.error('copy counts must be positive')
        check(count)
