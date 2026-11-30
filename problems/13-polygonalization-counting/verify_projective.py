"""Check projective crossing masks and two tours with equal chart validity."""

from fractions import Fraction
from itertools import combinations, pairwise, permutations, product
from math import lcm
from random import Random

from count import count_by_permutations, is_simple, orientation
from near_hull import boundary_and_interior


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cut_representatives(points):
    """Return one rational denominator per realizable cut up to complement."""
    homogeneous = tuple((x, y, 1) for x, y in points)
    representatives = {}
    for i, j in combinations(range(len(points)), 2):
        a, b = points[i], points[j]
        dx, dy = (b[0] - a[0], b[1] - a[1])
        line = (-dy, dx, dy * a[0] - dx * a[1])
        norm2 = dx * dx + dy * dy
        for side_a, side_b in product((-1, 1), repeat=2):
            slope = Fraction(side_b - side_a, norm2)
            tilt = (slope * dx, slope * dy, side_a - slope * dot(a, (dx, dy)))
            bound = min(
                Fraction(abs(dot(line, p))) / (2 * (1 + abs(dot(tilt, p))))
                for k, p in enumerate(homogeneous) if k not in (i, j)
            )
            step = min(Fraction(1), bound)
            denominator = tuple(root + step * change for root, change in zip(line, tilt))
            denominators = [dot(denominator, p) for p in homogeneous]
            assert all(denominators)
            cut = tuple((value < 0) != (denominators[0] < 0) for value in denominators)
            representatives[cut] = denominator
    return representatives


def apply_chart(points, denominator):
    nonzero = next(i for i, coefficient in enumerate(denominator) if coefficient)
    first, second = (i for i in range(3) if i != nonzero)
    chart = []
    for x, y in points:
        p = (x, y, 1)
        value = dot(denominator, p)
        chart.append((Fraction(p[first]) / value, Fraction(p[second]) / value))
    scale = lcm(*(coordinate.denominator for point in chart for coordinate in point))
    return tuple((int(scale * x), int(scale * y)) for x, y in chart)


def tour_crosses_in_chart(points, cycle, cut):
    def crosses(first, second):
        a, b = first
        c, d = second
        sign_cd = orientation(points[a], points[b], points[c]) * orientation(
            points[a], points[b], points[d]
        )
        sign_ab = orientation(points[c], points[d], points[a]) * orientation(
            points[c], points[d], points[b]
        )
        return (cut[c] != cut[d]) == (sign_cd > 0) and (cut[a] != cut[b]) == (sign_ab > 0)

    return any(crosses(first, second) for first, second in combinations(pairwise(cycle), 2)
               if len(set(first + second)) == 4)


def cycles(size):
    for tail in permutations(range(1, size)):
        if tail[0] < tail[-1]:
            yield (0,) + tail + (0,)


def verify_twins():
    points = ((2, 3), (1, 6), (4, 1), (1, 5), (6, 4), (0, 0), (2, 1))
    assert all(orientation(*triple) for triple in combinations(points, 3))
    charts = cut_representatives(points)
    assert len(charts) == 22
    first = (0, 1, 4, 6, 2, 5, 3, 0)
    second = (0, 1, 3, 5, 6, 2, 4, 0)
    assert (1, 4) in pairwise(first)
    assert all(set(edge) != {1, 4} for edge in pairwise(second))
    supported = [set(), set()]
    for cut, denominator in charts.items():
        chart = apply_chart(points, denominator)
        mask_count = 0
        for cycle in cycles(len(points)):
            actual = is_simple(chart, cycle)
            assert actual == (not tour_crosses_in_chart(points, cycle, cut))
            mask_count += actual
        assert mask_count == count_by_permutations(chart)
        for cycle, valid_cuts in zip((first, second), supported):
            if is_simple(chart, cycle):
                valid_cuts.add(tuple(i for i, member in enumerate(cut) if member))
    assert supported == [{(), (2, 6)}] * 2
    print("Both tours survive exactly the uncut chart and the cut {2, 6}, among 22 cuts.")


def verify_metric_transcript():
    square = ((0, 0), (1, 0), (1, 1), (0, 1))
    scaled = tuple((2 * x, 2 * y) for x, y in square)

    def transcript(points):
        return {
            cut: count_by_permutations(apply_chart(points, denominator))
            for cut, denominator in cut_representatives(points).items()
        }

    def grid_tours(points):
        return sum(
            all(sum((x - y)**2 for x, y in zip(points[a], points[b])) == 1
                for a, b in pairwise(cycle))
            for cycle in cycles(len(points))
        )

    assert transcript(square) == transcript(scaled)
    assert (grid_tours(square), grid_tours(scaled)) == (1, 0)
    print("The unit square and its dilation have identical labelled chart-count transcripts.")


def verify_single_flips():
    rng = Random(16)
    grid = tuple(product(range(10), repeat=2))
    fixtures = 0
    while fixtures < 60:
        points = tuple(rng.sample(grid, rng.randint(4, 7)))
        if any(orientation(*triple) == 0 for triple in combinations(points, 3)):
            continue
        hull, _ = boundary_and_interior(points)
        charts = cut_representatives(points)
        for i, vertex in enumerate(hull):
            label = points.index(vertex)
            neighbors = {points.index(hull[i - 1]), points.index(hull[(i + 1) % len(hull)])}
            cycle_cut = tuple((j == label) != (label == 0) for j in range(len(points)))
            chart = apply_chart(points, charts[cycle_cut])
            for cycle in cycles(len(points)):
                exact = is_simple(points, cycle) and is_simple(chart, cycle)
                index = cycle[:-1].index(label)
                cycle_neighbors = {cycle[index - 1], cycle[index + 1]} if index else {
                    cycle[-2], cycle[1]
                }
                assert exact == (is_simple(points, cycle) and cycle_neighbors == neighbors)
        fixtures += 1
    print(f"Checked all exposed-vertex flips on {fixtures} general-position point sets.")


if __name__ == "__main__":
    verify_twins()
    verify_metric_transcript()
    verify_single_flips()
