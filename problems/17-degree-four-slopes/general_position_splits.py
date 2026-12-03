#!/usr/bin/env python3
"""Exact integer examples of general-position quartic Cartesian products."""

import argparse
from itertools import combinations, count
from math import gcd


SOUTHEAST = (1, -1)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def subtract(a, b):
    return a[0] - b[0], a[1] - b[1]


def scale(n, p):
    return n * p[0], n * p[1]


def determinant(a, b):
    return a[0] * b[1] - a[1] * b[0]


def general_position(points):
    return len(set(points)) == len(points) and all(
        determinant(subtract(b, a), subtract(c, a))
        for a, b, c in combinations(points, 3)
    )


def path_groups(groups):
    """Concatenate scaled four-point groups along southeast connectors."""
    points = ()
    for index in range(groups):
        t = index + 2
        template = ((0, 0), (1, 0), (1 + t, t), (1 + t, t + 1))
        if not points:
            points = template
            continue

        # Vary connector length and scale independently in all polynomials
        # of degree at most two using the substitutions u and u³. A chord
        # of the template is never southeast. The old endpoint has no
        # other old point on its southeast line, by the previous step.
        for parameter in count(1):
            origin = add(points[-1], scale(parameter, SOUTHEAST))
            new = tuple(add(origin, scale(parameter**3, point)) for point in template)
            candidate = points + new
            if not general_position(candidate):
                continue
            if any(not determinant(subtract(point, new[-1]), SOUTHEAST)
                   for point in candidate[:-1]):
                continue
            points = candidate
            break
    return points


def doubled_cycle(path):
    """Follow the path and its translated copy in reverse order."""
    # Every mixed collinearity is a proper affine restriction on the shift.
    # The parabola used here meets each such line in at most two points.
    for parameter in count(1):
        translation = (parameter, parameter**2)
        if any(not determinant(subtract(q, p), translation) for p, q in combinations(path, 2)):
            continue
        points = path + tuple(add(point, translation) for point in reversed(path))
        if general_position(points):
            return points


def product(cycle):
    """Take the Cartesian product with the four sides of a parallelogram."""
    order = len(cycle)
    base_directions = {direction(subtract(cycle[(i + 1) % order], cycle[i])) for i in range(order)}
    # Three distinct layers contribute a nonzero quadratic term to the
    # collinearity test. With two layers, it has a nonzero linear term.
    # The exponents below distinguish every monomial of degree at most two.
    for parameter in count(2):
        a = (parameter, parameter**3)
        b = (parameter**9, parameter**27)
        offsets = ((0, 0), a, add(a, b), b)
        points = tuple(add(point, offset) for offset in offsets for point in cycle)
        new_directions = {direction(a), direction(b)}
        if len(new_directions) == 2 and not new_directions & base_directions and general_position(points):
            break
    edges = [(layer * order + i, layer * order + (i + 1) % order)
             for layer in range(4) for i in range(order)]
    edges += [(layer * order + i, ((layer + 1) % 4) * order + i)
              for layer in range(4) for i in range(order)]
    return points, edges


def direction(vector):
    x, y = vector
    divisor = gcd(x, y)
    if x < 0 or (x == 0 and y < 0):
        divisor = -divisor
    return x // divisor, y // divisor


def verify(groups):
    points, edges = product(doubled_cycle(path_groups(groups)))
    assert len(points) == 32 * groups
    assert general_position(points)
    degrees = [0] * len(points)
    for u, v in edges:
        assert u != v
        degrees[u] += 1
        degrees[v] += 1
    assert len(edges) == len({tuple(sorted(edge)) for edge in edges}) == 64 * groups
    assert set(degrees) == {4}
    directions = {direction(subtract(points[v], points[u])) for u, v in edges}
    assert len(directions) == (6 if groups == 1 else 7)
    print(f"m={groups}: {len(points)} vertices, {len(edges)} edges, "
          f"degree 4, {len(directions)} slopes, no three collinear")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", nargs="*", type=int, default=[1, 2, 3])
    args = parser.parse_args()
    if any(groups < 1 for groups in args.groups):
        parser.error("each group count must be positive")
    for groups in args.groups:
        verify(groups)
