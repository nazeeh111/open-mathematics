"""Verify the plane-sextic identity on the exact empty-fiber chart fixture."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from check_empty_slice import Real, diagonal, exterior_rotation, special_chart


ZERO = Real()
ONE = Real(Q(1))
PAIRS = tuple(combinations(range(3), 2))


def determinant(matrix):
    rows = [list(row) for row in matrix]
    value = ONE
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i] != ZERO), None)
        if pivot is None:
            return ZERO
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            value = -value
        value = value * rows[i][i]
        for j in range(i + 1, len(rows)):
            multiplier = rows[j][i] / rows[i][i]
            for k in range(i + 1, len(rows)):
                rows[j][k] = rows[j][k] - multiplier * rows[i][k]
    return value


def pencil_value(rotations, p):
    matrix = [[sum((Real(Q(a)) * r[i][j] for a, r in zip(p, rotations)), ZERO)
               for j in range(6)] for i in range(6)]
    return determinant(matrix)


def coordinates(p):
    squares = sum(a * a for a in p)
    return [a * (2 * a * a - squares) for a in p]


def edge_form(trace_pairs, x):
    return Real(Q(sum(a * a for a in x))) - sum(
        (tr * Real(Q(x[i] * x[j])) for (i, j), tr in zip(PAIRS, trace_pairs)), ZERO)


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    rotations = [diagonal((ONE,) * 6)] + [exterior_rotation(*s) for s in special_chart()]
    traces = [sum((rotations[i][a][b] * rotations[j][a][b]
                   for a in range(6) for b in range(6)), ZERO) for i, j in PAIRS]
    linear = [ZERO] * 3
    offset = ZERO
    for signs in product((-1, 1), repeat=2):
        p = (1, *signs)
        x = coordinates(p)
        residual = pencil_value(rotations, p) - edge_form(traces, x)
        offset = offset + residual / Real(Q(4))
        for i in range(3):
            linear[i] = linear[i] + Real(Q(prod(p)*x[i], 4)) * residual

    # Unisolvent triangular grid for all polynomials in two variables
    # of total degree at most six. Homogenization recovers the sextic.
    for t in range(7):
        for u in range(7 - t):
            p = (1, t, u)
            x = coordinates(p)
            h = prod(p)
            rhs = (edge_form(traces, x) + Real(Q(h*h))*offset
                   + sum((Real(Q(h*a))*b for a, b in zip(x, linear)), ZERO))
            assert pencil_value(rotations, p) == rhs
    print("Entire homogeneous sextic agrees with the Gram quadric pullback (28 exact tests).")


if __name__ == "__main__":
    main()
