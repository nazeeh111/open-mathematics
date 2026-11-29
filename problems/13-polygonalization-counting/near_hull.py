"""Count simple polygonalizations parameterized by strictly interior points."""

import argparse
from itertools import combinations, combinations_with_replacement, pairwise, permutations, product
import json
from random import Random

from count import contains_other_point, count_by_permutations, crosses, orientation, validate
from near_line import count_embeddings, endpoint_cells


def boundary_and_interior(points):
    """Return all boundary points in cyclic order and the strictly interior points."""
    ordered = sorted(points)
    if len(ordered) < 3 or all(
        orientation(ordered[0], ordered[-1], vertex) == 0 for vertex in ordered
    ):
        return (), ()

    def chain(vertices):
        result = []
        for vertex in vertices:
            while len(result) >= 2 and orientation(*result[-2:], vertex) < 0:
                result.pop()
            result.append(vertex)
        return result

    boundary = tuple(chain(ordered)[:-1] + chain(reversed(ordered))[:-1])
    boundary_set = set(boundary)
    assert len(boundary_set) == len(boundary)
    return boundary, tuple(vertex for vertex in ordered if vertex not in boundary_set)


def count_skeletons(points, port_count, in_run):
    """Count cycles in which required edges represent whole hull runs."""
    required = {
        (index, index + 1) for index, in_same_run in enumerate(in_run) if in_same_run
    }
    # The seam edge is optional. When its endpoints are also one run's ports,
    # the required run edge uses those endpoints and a second edge is impossible.
    boundary_edges = required | {(0, port_count - 1)}
    interior_edges = {
        (a, b) for a, b in combinations(range(len(points)), 2)
        if b >= port_count and not contains_other_point(points, (a, b))
    }
    usable = boundary_edges | interior_edges

    count = 0
    for tail in permutations(range(1, len(points))):
        if tail[0] > tail[-1]:
            continue
        cycle = (0,) + tail + (0,)
        edges = {tuple(sorted(edge)) for edge in pairwise(cycle)}
        if not required <= edges <= usable:
            continue
        # Run edges expand to boundary arcs, so their straight chords are irrelevant.
        if not any(
            crosses(points, edge, other)
            for edge, other in combinations(edges & interior_edges, 2)
        ):
            count += 1
    return count


def count_near_hull(points):
    validate(points)
    boundary, interior = boundary_and_interior(points)
    if not boundary:
        return 0
    if not interior:
        return 1

    cells = endpoint_cells(boundary, interior)
    count = 0
    for run_count in range(1, min(len(boundary), len(interior) + 1) + 1):
        for lengths in product((1, 2), repeat=run_count):
            port_count = sum(lengths)
            if not 2 <= port_count <= len(boundary):
                continue
            in_run = tuple(
                flag
                for length in lengths
                for flag in ((True, False) if length == 2 else (False,))
            )[:-1]
            for middle in combinations_with_replacement(range(len(cells)), port_count - 2):
                signature = (0,) + middle + (len(cells) - 1,)
                multiplicity, embedding = count_embeddings(cells, signature, in_run)
                if multiplicity:
                    skeleton = tuple(boundary[index] for index in embedding) + interior
                    count += multiplicity * count_skeletons(skeleton, port_count, in_run)
    return count


def verify():
    fixtures = (
        (),
        ((0, 0), (1, 0), (2, 0)),
        ((0, 0), (1, 0), (2, 0), (1, 1)),
        ((0, 0), (4, 0), (4, 4), (0, 4), (1, 2), (2, 2), (3, 2), (0, 2)),
        ((0, 0), (4, 0), (4, 4), (0, 4), (1, 1), (2, 2), (3, 3), (2, 0)),
        ((0, 0), (4, 0), (4, 4), (0, 4), (1, 3), (3, 1), (4, 2), (2, 4)),
    )
    random = Random(16)
    grid = list(product(range(4), repeat=2))
    samples = tuple(tuple(random.sample(grid, random.randrange(3, 9))) for _ in range(120))
    for points in fixtures + samples:
        assert count_near_hull(points) == count_by_permutations(points), points

    extent = 250
    square = tuple(
        (x, y) for x, y in product(range(extent + 1), repeat=2)
        if x in (0, extent) or y in (0, extent)
    )
    assert count_near_hull(square + ((1, 1),)) == len(square)
    print(f"Verified {len(fixtures + samples)} small point sets against exhaustive counting")
    print(f"One point inside a {len(square)}-point boundary: {len(square)} polygonalizations")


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
        print(count_near_hull(tuple(map(tuple, data))))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
