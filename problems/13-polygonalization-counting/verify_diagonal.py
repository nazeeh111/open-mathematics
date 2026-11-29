"""Verify simultaneous exposed-chain interpolation and the spoke coefficient."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, permutations, product
from math import comb, factorial, lcm, prod

from count import contains_other_point, count_by_residual_conflicts, crosses, is_simple

HULL = ((0, 0), (100, 0), (100, 100), (0, 100))
INWARD = ((1, 1), (-1, 1), (-1, -1), (1, -1))
INTERIOR = ((20, 60), (75, 30), (35, 47))


def point_set(sizes, interior, curved=False):
    points = []
    chains = set()
    for (x, y), (nx, ny), size in zip(HULL, INWARD, sizes + (1,) * (4 - len(sizes))):
        start = len(points)
        indices = range(start, start + size)
        chains.update(pairwise(indices))
        # Move along a supporting line through the hull vertex. A small
        # inward quadratic displacement makes the chain strictly convex.
        for index in range(size):
            t = Fraction(2 * index + 1 - size, size)
            bend = t**2 / 100 if curved else 0
            points.append((x + t * ny + bend * nx, y - t * nx + bend * ny))
    points.extend(interior)
    scale = lcm(*(coordinate.denominator for point in points for coordinate in point))
    return tuple((int(scale * x), int(scale * y)) for x, y in points), chains


def count_without_chain_edges(points, chains):
    forbidden = chains | {
        edge for edge in combinations(range(len(points)), 2)
        if contains_other_point(points, edge)
    }
    total = 0
    for tail in permutations(range(1, len(points))):
        if tail[0] > tail[-1]:
            continue
        cycle = (0,) + tail + (0,)
        if any(tuple(sorted(edge)) in forbidden for edge in pairwise(cycle)):
            continue
        total += is_simple(points, cycle)
    return total


def spoke_histogram(sites, interior):
    points = sites + interior
    counts = Counter()
    for assignment in product(range(len(sites)), repeat=len(interior)):
        spokes = [(site, len(sites) + visit) for visit, site in enumerate(assignment)]
        if not any(crosses(points, first, second) for first, second in combinations(spokes, 2)):
            counts[tuple(assignment.count(site) for site in range(len(sites)))] += 1
    return counts


def two_site_histogram(sites, interior):
    a, b = sites
    dx, dy = (b[0] - a[0], b[1] - a[1])
    length2 = dx * dx + dy * dy
    sides = {1: [], -1: []}
    for px, py in interior:
        x = (px - a[0]) * dx + (py - a[1]) * dy
        y = (py - a[1]) * dx - (px - a[0]) * dy
        sign = 1 if y > 0 else -1
        sides[sign].append((Fraction(x, abs(y)), Fraction(x - length2, abs(y))))

    totals = Counter({0: 1})
    for side in sides.values():
        maxima = []
        ideals = Counter({0: 1})
        for left, right in sorted(side):
            ending = Counter({sum(x <= left and y <= right for x, y in side): 1})
            for previous_left, previous_right, previous_counts in maxima:
                if previous_right > right:
                    added = sum(previous_left < x <= left and y <= right for x, y in side)
                    for size, count in previous_counts.items():
                        ending[size + added] += count
            maxima.append((left, right, ending))
            ideals.update(ending)
        new_totals = Counter()
        for previous_size, previous_count in totals.items():
            for size, count in ideals.items():
                new_totals[previous_size + size] += previous_count * count
        totals = new_totals
    return {(size, len(interior) - size): count for size, count in totals.items()}


def verify(sites, interior):
    q = len(interior)
    coefficients = {}
    for degrees in product(range(q + 1), repeat=sites):
        if sum(degrees) <= q:
            sizes = tuple(degree + 1 for degree in degrees)
            points, chains = point_set(sizes, interior)
            coefficients[degrees] = count_without_chain_edges(points, chains)

    assignments = spoke_histogram(HULL[:sites], interior)
    if sites == 2:
        assert dict(assignments) == two_site_histogram(HULL[:sites], interior)
        opposite_sides = (HULL[0], HULL[2])
        assert dict(spoke_histogram(opposite_sides, interior)) == two_site_histogram(
            opposite_sides, interior
        )
    for degrees, count in coefficients.items():
        if sum(degrees) == q:
            assert count == assignments[degrees], (degrees, count, assignments[degrees])

    values = []
    for length in range(1, q + 2):
        sizes = (length,) * sites
        points, _ = point_set(sizes, interior)
        curved, _ = point_set(sizes, interior, curved=True)
        actual = count_by_residual_conflicts(points)
        assert actual == count_by_residual_conflicts(curved)
        expected = sum(
            count * prod(comb(length - 1, degree) for degree in degrees)
            for degrees, count in coefficients.items()
        )
        assert actual == expected
        values.append(actual)

    mixed = tuple(1 + (index % 2) for index in range(sites))
    points, _ = point_set(mixed, interior)
    assert count_by_residual_conflicts(points) == sum(
        count * prod(comb(size - 1, degree) for size, degree in zip(mixed, degrees))
        for degrees, count in coefficients.items()
    )

    difference = sum((-1)**(q - i) * comb(q, i) * value for i, value in enumerate(values))
    weighted = sum(
        factorial(q) // prod(map(factorial, degrees)) * count
        for degrees, count in assignments.items()
    )
    assert weighted == difference
    print(f"{sites} sites, {q} interior points: counts {values}, leading difference {difference}")


if __name__ == "__main__":
    verify(2, INTERIOR[:2])
    verify(3, INTERIOR[:2])
    verify(2, INTERIOR)
