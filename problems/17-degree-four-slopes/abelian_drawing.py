#!/usr/bin/env python3
"""Exact slope drawings of two-generator abelian Cayley graphs."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm


def fractional(value):
    return value % 1


def generator_chart(vertices, add, generator, other):
    """Build the three coordinates from normal form in the specified order."""
    identity = (0, 0)
    orbit = [identity]
    current = add(identity, generator)
    while current != identity:
        orbit.append(current)
        current = add(current, generator)
    indices = {vertex: i for i, vertex in enumerate(orbit)}
    order = len(orbit)
    bases = [identity]
    current = add(identity, other)
    while current not in indices:
        bases.append(current)
        current = add(current, other)
    index = len(bases)
    twist = indices[current]
    chart = {}
    for j, base in enumerate(bases):
        for i, step in enumerate(orbit):
            value = Fraction(i, order) + Fraction(j * twist, index * order)
            chart[add(base, step)] = (
                j, fractional(value), fractional(value + Fraction(1, order))
            )
    assert set(chart) == set(vertices)
    return chart, (order, index, twist)


def lift(order, index, twist):
    """Return vertices, edges, integer-scaled six-coordinate points and chart data."""
    if order < 1 or index < 1 or not 0 <= twist < order:
        raise ValueError("Require positive order and index, and 0 <= twist < order")

    def add(left, right):
        carry, j = divmod(left[1] + right[1], index)
        return (left[0] + right[0] + carry * twist) % order, j

    vertices = tuple(product(range(order), range(index)))
    a = (1 % order, 0)
    b = (0, 1) if index > 1 else (twist, 0)
    first, form_a = generator_chart(vertices, add, a, b)
    second, form_b = generator_chart(vertices, add, b, a)
    denominator = lcm(order * index, form_b[0] * form_b[1])
    points = {}
    edges = set()
    for vertex in vertices:
        points[vertex] = tuple(int(value * denominator) for value in first[vertex] + second[vertex])
        for generator in (a, b):
            target = add(vertex, generator)
            if target != vertex:
                edges.add(tuple(sorted((vertex, target))))
    return points, sorted(edges), (form_a, form_b)


def difference(p, q):
    return tuple(a - b for a, b in zip(p, q))


def between(start, end, point):
    delta = difference(end, start)
    offset = difference(point, start)
    axis = next(k for k, coordinate in enumerate(delta) if coordinate != 0)
    if not min(start[axis], end[axis]) < point[axis] < max(start[axis], end[axis]):
        return False
    return all(a * delta[axis] == b * offset[axis] for a, b in zip(offset, delta))


def valid(points, edges):
    return len(set(points.values())) == len(points) and all(
        not between(points[a], points[b], point)
        for a, b in edges for vertex, point in points.items() if vertex not in (a, b)
    )


def project(points, edges):
    """Find an integer projection avoiding all vertex and edge incidences."""
    if not valid(points, edges):
        raise ValueError("The lifted drawing already has a forbidden incidence")
    # A pair collision requires a root of a nonzero polynomial of degree <= 5.
    # A noncollinear edge and third vertex become collinear only at roots of
    # degree <= 35: every exponent k + 6*l identifies its unique coefficient.
    n = len(points)
    stop = 2 + 5 * (n * (n - 1) // 2) + 35 * len(edges) * max(0, n - 2)
    for s in range(1, stop):
        first = [s ** k for k in range(6)]
        second = [s ** (6 * k) for k in range(6)]
        image = {
            vertex: (sum(a * b for a, b in zip(point, first)),
                     sum(a * b for a, b in zip(point, second)))
            for vertex, point in points.items()
        }
        if valid(image, edges):
            return image, s
    raise AssertionError("Every forbidden projection parameter was exhausted")


def slopes(points, edges):
    directions = set()
    for a, b in edges:
        x, y = difference(points[b], points[a])
        divisor = gcd(x, y)
        sign = -1 if x < 0 or (x == 0 and y < 0) else 1
        directions.add((sign * x // divisor, sign * y // divisor))
    return directions


def draw(order, index, twist):
    """Return planar integer points and simple edges for the Cayley graph."""
    points, edges, forms = lift(order, index, twist)
    image, parameter = project(points, edges)
    palette = slopes(image, edges)
    assert len(palette) <= 48
    return image, edges, forms, parameter, palette


if __name__ == "__main__":
    for order, index, twist in ((5, 4, 2), (6, 4, 0), (7, 3, 5), (5, 1, 2),
                                (1, 7, 0), (2, 2, 0), (2, 2, 1), (1, 1, 0)):
        points, edges, forms, parameter, palette = draw(order, index, twist)
        print(f"{(order, index, twist)} {forms} → {len(points)} vertices, "
              f"{len(edges)} edges, {len(palette)} slopes, s={parameter}")
