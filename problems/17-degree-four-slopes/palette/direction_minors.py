#!/usr/bin/env python3
"""Exact spanning-tree expansion for a direction determinant with one variable slope."""
from fractions import Fraction
from itertools import combinations
import sys

sys.dont_write_bytecode = True
from search import ONE, PENTAGON, PHI, ZERO, add, mul, sub


def negative(value):
    return sub(ZERO, value)


def divide(a, b):
    x, y = b
    norm = x*x + x*y - y*y
    numerator = mul(a, (x+y, -y))
    return Fraction(numerator[0], norm), Fraction(numerator[1], norm)


def elimination(matrix):
    """Return row rank and determinant (for square matrices) over Q(phi)."""
    matrix = [list(row) for row in matrix]
    start = 0
    determinant = ONE
    for column in range(len(matrix[0])):
        pivot = next((i for i in range(start, len(matrix)) if matrix[i][column] != ZERO), None)
        if pivot is None:
            continue
        if pivot != start:
            matrix[pivot], matrix[start] = matrix[start], matrix[pivot]
            determinant = negative(determinant)
        value = matrix[start][column]
        determinant = mul(determinant, value)
        for i in range(start + 1, len(matrix)):
            if matrix[i][column] == ZERO:
                continue
            factor = divide(matrix[i][column], value)
            matrix[i] = [sub(a, mul(factor, b)) for a, b in zip(matrix[i], matrix[start])]
        start += 1
    return start, determinant if start == len(matrix) == len(matrix[0]) else ZERO


def incidence_row(order, u, v):
    return tuple((int(i == v) - int(i == u), 0) for i in range(1, order))


def polynomial_product(a, b):
    result = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] = add(result[i + j], mul(x, y))
    return result


def evaluate(coefficients, parameter):
    result = ZERO
    for coefficient in reversed(coefficients):
        result = add(coefficient, mul(result, parameter))
    return result


def direction_matrix(order, edges, parameter):
    """Build direction equations after pinning both coordinates of vertex 0."""
    matrix = []
    for u, v, dx, dy in edges:
        incidence = incidence_row(order, u, v)
        first = [mul(negative(evaluate(dy, parameter)), coefficient) for coefficient in incidence]
        second = [mul(dx, coefficient) for coefficient in incidence]
        matrix.append(first + second)
    return matrix


def tree_expansion(order, edges):
    """Expand the determinant by partitioning rows between x and y columns."""
    width = order - 1
    assert len(edges) == 2 * width
    assert all(len(dy) in (1, 2) for _, _, _, dy in edges)
    incidences = [incidence_row(order, u, v) for u, v, _, _ in edges]
    coefficients = [ZERO] * order
    for x_rows in combinations(range(len(edges)), width):
        y_rows = [i for i in range(len(edges)) if i not in x_rows]
        _, x_sign = elimination([incidences[i] for i in x_rows])
        _, y_sign = elimination([incidences[i] for i in y_rows])
        if x_sign == ZERO or y_sign == ZERO:
            continue
        sign = mul(x_sign, y_sign)
        if (sum(x_rows) - width * (width - 1) // 2) % 2:
            sign = negative(sign)
        term = [sign]
        for i in x_rows:
            term = polynomial_product(term, [negative(c) for c in edges[i][3]])
        for i in y_rows:
            term = polynomial_product(term, [edges[i][2]])
        for j, coefficient in enumerate(term):
            coefficients[j] = add(coefficients[j], coefficient)
    return tuple(coefficients)


def fixed(u, v, direction):
    return u, v, direction[0], (direction[1],)


def moving(u, v):
    return u, v, ONE, (ZERO, ONE)


def cross_check(order, edges):
    coefficients = tree_expansion(order, edges)
    for parameter in (ZERO, ONE, PHI, (-2, 0), (3, 1), (Fraction(1, 2), 0)):
        _, direct = elimination(direction_matrix(order, edges, parameter))
        assert direct == evaluate(coefficients, parameter)
    return coefficients


def verify_positive_wall():
    horizontal, vertical, negative_phi = PENTAGON[:3]
    edges = [fixed(0, 1, horizontal), fixed(0, 2, vertical), moving(0, 3),
             fixed(1, 2, negative_phi), fixed(1, 3, vertical), fixed(2, 3, horizontal)]
    coefficients = cross_check(4, edges)
    assert coefficients[1] != ZERO and coefficients[2:] == (ZERO, ZERO)
    assert evaluate(coefficients, PHI) == ZERO
    rank, _ = elimination(direction_matrix(4, edges, PHI))
    assert rank == 5
    coordinates = (ONE, ZERO, ONE, ZERO, PHI, PHI)
    assert all(evaluate_linear(row, coordinates) == ZERO for row in direction_matrix(4, edges, PHI))
    points = ((ZERO, ZERO), (ONE, ZERO), (ZERO, PHI), (ONE, PHI))
    for a, b, c in combinations(points, 3):
        x, y = sub(b[0], a[0]), sub(b[1], a[1])
        u, v = sub(c[0], a[0]), sub(c[1], a[1])
        assert sub(mul(x, v), mul(y, u)) != ZERO
    print(f"K4 positive wall: coefficients {coefficients}, rank 5 at phi and 6 otherwise")


def evaluate_linear(row, coordinates):
    value = ZERO
    for x, y in zip(row, coordinates):
        value = add(value, mul(x, y))
    return value


def verify_high_degree():
    horizontal = PENTAGON[0]
    edges = [moving(0, 1), moving(1, 2), moving(2, 3),
             fixed(0, 2, horizontal), fixed(0, 3, horizontal), fixed(1, 3, horizontal)]
    coefficients = cross_check(4, edges)
    assert coefficients[:3] == (ZERO,)*3 and coefficients[3] in (ONE, negative(ONE))
    print(f"K4 two-tree control: coefficients {coefficients}, degree 3 = n-1")


if __name__ == "__main__":
    verify_positive_wall()
    verify_high_degree()
