"""Check exact counting by a canonical triangulation of optional hull notches."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import factorial, lcm

from count import crosses, orientation
from verify_diagonal import HULL, INWARD, INTERIOR


def incircle(a, b, c, d):
    ax, ay = (a[0] - d[0], a[1] - d[1])
    bx, by = (b[0] - d[0], b[1] - d[1])
    cx, cy = (c[0] - d[0], c[1] - d[1])
    return (
        (ax * ax + ay * ay) * (bx * cy - by * cx)
        - (bx * bx + by * by) * (ax * cy - ay * cx)
        + (cx * cx + cy * cy) * (ax * by - ay * bx)
    )


def locally_delaunay(a, b, outside, inside):
    assert orientation(a, b, outside) > 0 > orientation(a, b, inside)
    flippable = orientation(outside, inside, a) * orientation(outside, inside, b) < 0
    return not flippable or incircle(a, b, outside, inside) < 0


def count_notches(points, groups, weights, degree_limit):
    """Return the weighted cardinality polynomial up to degree_limit."""
    members = {
        group: tuple(index for index, owner in enumerate(groups) if owner == group)
        for group in set(groups) - {None}
    }
    mandatory_prefix = [0]
    for group in groups:
        mandatory_prefix.append(mandatory_prefix[-1] + int(group is None))

    @cache
    def interval(i, j):
        complete = frozenset(
            group for group, positions in members.items() if i < positions[0] <= positions[-1] < j
        )
        partial = tuple(
            sorted(group for group, positions in members.items()
                   if group not in complete and any(i < p < j for p in positions))
        )
        assert len(partial) <= 2
        return complete, partial

    @cache
    def visit(i, j, outside):
        complete, partial = interval(i, j)
        result = defaultdict(Fraction)
        if mandatory_prefix[j] == mandatory_prefix[i + 1]:
            result[0, (0,) * len(partial)] = Fraction(1)
        for middle in range(i + 1, j):
            if orientation(points[i], points[middle], points[j]) <= 0:
                continue
            if outside is not None and not locally_delaunay(
                points[i], points[j], points[outside], points[middle]
            ):
                continue
            left = visit(i, middle, j)
            right = visit(middle, j, i)
            left_complete, left_partial = interval(i, middle)
            right_complete, right_partial = interval(middle, j)
            newly_complete = complete - left_complete - right_complete
            assert len(newly_complete) <= 1
            owner = groups[middle]
            for (left_size, left_counts), left_weight in left.items():
                for (right_size, right_counts), right_weight in right.items():
                    size = left_size + right_size + int(owner is not None)
                    if size > degree_limit:
                        continue
                    counts = defaultdict(int)
                    for group, count in zip(left_partial, left_counts):
                        counts[group] += count
                    for group, count in zip(right_partial, right_counts):
                        counts[group] += count
                    if owner is not None:
                        counts[owner] += 1
                    weight = left_weight * right_weight
                    for group in newly_complete:
                        count = counts[group]
                        weight *= Fraction(weights[group] ** count, factorial(count))
                    result[size, tuple(counts[group] for group in partial)] += weight
        return dict(result)

    return {size: weight for (size, ()), weight in visit(0, len(points) - 1, None).items()}


def fixture_notches(interior, allowed):
    """Produce small rational test geometry for occurrences in the square."""
    points = [(-20, 50)]
    owners = [None]
    occurrences = []
    for group, ((x, y), (nx, ny)) in enumerate(zip(HULL, INWARD)):
        choices = sorted(
            (visit for visit, sites in enumerate(allowed) if group in sites),
            key=lambda visit: Fraction(
                (interior[visit][0] - x) * ny - (interior[visit][1] - y) * nx,
                (interior[visit][0] - x) * nx + (interior[visit][1] - y) * ny,
            ),
        )
        if not choices:
            points.append((x, y))
            owners.append(None)
        for rank, visit in enumerate(choices):
            start = len(points)
            for step in (-1, 1):
                t = Fraction((2 * rank + 1 - len(choices)) * 100 + step, 100_000)
                base = (x + t * ny + t**2 * nx, y - t * nx + t**2 * ny)
                if step > 0:
                    px, py = interior[visit]
                    tip = (px + Fraction(px - x, 100), py + Fraction(py - y, 100))
                    points.append(tip)
                    owners.append(group)
                points.append(base)
                owners.append(None)
            occurrences.append((group, visit, (start, start + 1, start + 2)))

    # The extra root vertex is outside the left side of the square, guaranteeing
    # that the root edge of the parsing problem cannot be an optional notch.
    points = [
        (x + Fraction(index**3, 10**40), y + Fraction(index**5, 10**40))
        for index, (x, y) in enumerate(points)
    ]
    scale = lcm(*(coordinate.denominator for point in points for coordinate in point))
    points = tuple((int(scale * x), int(scale * y)) for x, y in points)
    assert all(orientation(*triple) for triple in combinations(points, 3))
    assert all(incircle(*quadruple) for quadruple in combinations(points, 4))

    boundary = [index for index, owner in enumerate(owners) if owner is None]
    for a, b in zip(boundary, boundary[1:] + boundary[:1]):
        assert all(orientation(points[a], points[b], points[c]) > 0
                   for c in range(len(points)) if c not in (a, b))
    base_points = HULL + interior
    for (site, visit, a), (other_site, other_visit, b) in combinations(occurrences, 2):
        intersects = any(crosses(points, edge, other)
                         for edge in combinations(a, 2) for other in combinations(b, 2))
        expected = visit == other_visit or crosses(
            base_points, (site, len(HULL) + visit), (other_site, len(HULL) + other_visit)
        )
        assert intersects == expected
    return points, tuple(owners)


def brute_spokes(interior, allowed, weights):
    result = defaultdict(Fraction)
    for choices in product(*[(None,) + tuple(sites) for sites in allowed]):
        chosen = [(site, len(HULL) + visit) for visit, site in enumerate(choices)
                  if site is not None]
        if any(crosses(HULL + interior, first, second)
               for first, second in combinations(chosen, 2)):
            continue
        value = Fraction(1)
        for site, weight in enumerate(weights):
            count = choices.count(site)
            value *= Fraction(weight**count, factorial(count))
        result[len(chosen)] += value
    return dict(result)


def verify(interior, allowed, weights):
    points, groups = fixture_notches(interior, allowed)
    actual = count_notches(points, groups, weights, len(interior))
    expected = brute_spokes(interior, allowed, weights)
    assert actual == expected, (actual, expected)
    print(f"{len(points)} candidates and boundary vertices: {actual}")


if __name__ == "__main__":
    verify(INTERIOR[:2], ((0, 1),) * 2, (1, 1, 1, 1))
    verify(INTERIOR[:2], ((0, 1, 2),) * 2, (1, 1, 1, 1))
    verify(INTERIOR, ((0, 1), (1, 2), (0, 2)), (2, 3, 5, 1))
    verify(INTERIOR, ((0, 1, 2, 3),) * 3, (2, -1, 1, 3))
