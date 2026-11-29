"""Count simple polygonalizations parameterized by points off a maximum line."""

import argparse
from itertools import combinations, combinations_with_replacement, pairwise, permutations, product
import json
from math import gcd
from random import Random

from count import contains_other_point, count_by_permutations, is_simple, orientation, validate


def maximum_line(points):
    """Choose a most populated line and return its sorted points and the rest."""
    best = []
    for index, anchor in enumerate(points):
        by_direction = {}
        for other in points[index + 1:]:
            dx, dy = other[0] - anchor[0], other[1] - anchor[1]
            divisor = gcd(dx, dy)
            if dx < 0 or (dx == 0 and dy < 0):
                divisor = -divisor
            direction = (dx // divisor, dy // divisor)
            by_direction.setdefault(direction, [anchor]).append(other)
        for group in by_direction.values():
            if len(group) > len(best):
                best = group
    on_line = set(best)
    return tuple(sorted(best)), tuple(point for point in points if point not in on_line)


def endpoint_cells(line, off_line):
    pairs = tuple(combinations(off_line, 2))
    starts = []
    previous = None
    for position, vertex in enumerate(line):
        signs = tuple((value > 0) - (value < 0) for value in (
            orientation(a, b, vertex) for a, b in pairs
        ))
        if signs != previous:
            previous = signs
            starts.append(position)
    return tuple(range(start, stop) for start, stop in pairwise(starts + [len(line)]))


def count_embeddings(cells, signature, in_run):
    """Count endpoint embeddings and retrieve one representative."""
    last = cells[-1].stop - 1
    counts = {0: 1}
    parents = []
    for label, cell in enumerate(signature[1:], start=1):
        positions = cells[cell]
        if label + 1 == len(signature):
            positions = (last,) if last in positions else ()

        next_counts = {}
        layer = {}
        if in_run[label - 1]:
            # The previous layer and this cell both visit positions in order.
            predecessors = iter(counts.items())
            pending = next(predecessors, None)
            subtotal = 0
            for position in positions:
                while pending is not None and pending[0] < position:
                    predecessor, count = pending
                    subtotal += count
                    pending = next(predecessors, None)
                if subtotal:
                    next_counts[position] = subtotal
                    layer[position] = predecessor
        else:
            for position in positions:
                if position - 1 in counts:
                    next_counts[position] = counts[position - 1]
                    layer[position] = position - 1
        if not next_counts:
            return 0, ()
        counts = next_counts
        parents.append(layer)

    position = last
    multiplicity = counts[position]
    embedding = [position]
    for layer in reversed(parents):
        position = layer[position]
        embedding.append(position)
    return multiplicity, tuple(reversed(embedding))


def count_skeletons(points, line_count, in_run):
    required = {
        frozenset((label, label + 1)) for label, internal in enumerate(in_run) if internal
    }
    usable = set()
    for a, b in combinations(range(len(points)), 2):
        edge = frozenset((a, b))
        if b < line_count and edge not in required:
            continue
        if not contains_other_point(points, (a, b)):
            usable.add(edge)

    answer = 0
    for tail in permutations(range(1, len(points))):
        if tail[0] > tail[-1]:
            continue
        cycle = (0,) + tail + (0,)
        edges = {frozenset(edge) for edge in pairwise(cycle)}
        if required <= edges <= usable and is_simple(points, cycle):
            answer += 1
    return answer


def count_near_line(points):
    validate(points)
    if len(points) < 3:
        return 0
    line, off_line = maximum_line(points)
    if not off_line:
        return 0

    cells = endpoint_cells(line, off_line)
    answer = 0
    for run_count in range(1, min(len(line), len(off_line)) + 1):
        for lengths in product((1, 2), repeat=run_count):
            label_count = sum(lengths)
            if not 2 <= label_count <= len(line):
                continue
            in_run = tuple(
                flag for length in lengths for flag in ((True, False) if length == 2 else (False,))
            )[:-1]
            for interior in combinations_with_replacement(range(len(cells)), label_count - 2):
                signature = (0,) + interior + (len(cells) - 1,)
                multiplicity, embedding = count_embeddings(cells, signature, in_run)
                if multiplicity:
                    skeleton = tuple(line[index] for index in embedding) + off_line
                    answer += multiplicity * count_skeletons(skeleton, label_count, in_run)
    return answer


def verify():
    fixtures = (
        (),
        ((0, 0), (1, 0), (2, 0)),
        ((0, 0), (1, 0), (2, 0), (0, 1)),
        ((0, 0), (1, 0), (2, 0), (1, 1), (1, -1)),
        ((0, 0), (1, 0), (2, 0), (3, 0), (1, 1), (2, -1)),
        ((0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (1, 1), (2, -1), (3, 2)),
    )
    random = Random(13)
    grid = list(product(range(4), repeat=2))
    samples = [tuple(random.sample(grid, random.randrange(3, 8))) for _ in range(100)]
    for points in fixtures + tuple(samples):
        assert count_near_line(points) == count_by_permutations(points), points

    size = 1_000
    large = tuple((index, 0) for index in range(size)) + ((0, 1), (size - 1, -1))
    # One run would cross the edge joining the off-line points. A split into
    # two nontrivial runs has four ways to join their ends through the two
    # off-line points. Each of the two singleton splits has two ways.
    expected = 4 * (size - 3) + 4
    assert count_near_line(large) == expected
    print(f"Verified {len(fixtures) + len(samples)} small point sets against exhaustive counting")
    print(f"Two points off a {size}-point line: {expected} polygonalizations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", nargs="?", help="path to a JSON array of integer coordinate pairs")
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
    try:
        print(count_near_line(tuple(map(tuple, data))))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
