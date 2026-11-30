"""Exact interval certificates for opposite scores with the same crossing sign.

The canonical exact fixture has two regular roots on p=(1,t,1/2).
All arithmetic is rational and uses the standard library. Root existence
comes from Schur-complement sign brackets, not numerical root finding.
"""

from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
import json

from check_endpoint import (
    Interval, dot, encodings, hodge_basis, hull_round, interval,
    inverse, rotation, solve,
)


def transpose(matrix):
    return tuple(zip(*matrix))


def matrix_vector(matrix, vector):
    return tuple(hull_round(dot(row, vector)) for row in matrix)


def matrix_product(left, right):
    columns = transpose(right)
    return tuple(tuple(hull_round(dot(row, column)) for column in columns)
                 for row in left)


def determinant(matrix):
    """Enclose the determinant; every elimination pivot excludes zero."""
    rows = [[hull_round(entry) for entry in row] for row in matrix]
    value = interval(1)
    for column in range(len(rows)):
        pivot = max(range(column, len(rows)),
                    key=lambda i: abs(rows[i][column].lo + rows[i][column].hi))
        if pivot != column:
            rows[pivot], rows[column] = rows[column], rows[pivot]
            value = -value
        leading = rows[column][column]
        reciprocal = inverse(leading)
        value = hull_round(value * leading)
        for i in range(column + 1, len(rows)):
            factor = hull_round(rows[i][column] * reciprocal)
            for j in range(column + 1, len(rows)):
                rows[i][j] = hull_round(rows[i][j] - factor * rows[column][j])
            rows[i][column] = interval(0)
    return value


def fixture_rotations():
    centers, error = encodings()
    gates = tuple(tuple(tuple(tuple(interval(value, error) for value in entry)
                              for entry in row) for row in gate) for gate in centers)
    basis = hodge_basis()
    return tuple(rotation(gate, basis) for gate in gates)


def pencil_transpose(rotations, parameter):
    return tuple(tuple(hull_round(rotations[0][j][i]
                                  + parameter * rotations[1][j][i]
                                  + Q(1, 2) * rotations[2][j][i])
                       for j in range(6)) for i in range(6))


def schur_data(rotations, parameter, deleted):
    """Fix w[deleted]=1, solve five rows, and return the sixth residual.

    The same row and column are deleted, so det(M)=det(minor)*residual.
    At a residual root, differentiating this identity gives
    det(M)'=det(minor)*residual'.
    """
    matrix = pencil_transpose(rotations, parameter)
    retained = tuple(i for i in range(6) if i != deleted)
    minor = tuple(tuple(matrix[i][j] for j in retained) for i in retained)
    right = tuple(-matrix[i][deleted] for i in retained)
    solution = solve(minor, right)
    vector = [interval(1) if i == deleted else None for i in range(6)]
    for i, value in zip(retained, solution):
        vector[i] = value
    vector = tuple(vector)
    residual = hull_round(dot(matrix[deleted], vector))

    derivative_matrix = transpose(rotations[1])
    derivative_right = tuple(-dot(derivative_matrix[i], vector) for i in retained)
    derivative_solution = solve(minor, derivative_right)
    vector_derivative = [interval(0) if i == deleted else None for i in range(6)]
    for i, value in zip(retained, derivative_solution):
        vector_derivative[i] = value
    residual_derivative = hull_round(
        dot(derivative_matrix[deleted], vector)
        + dot(matrix[deleted], vector_derivative))
    minor_determinant = determinant(minor)
    return vector, residual, residual_derivative, minor_determinant


def score_bounds(rotations, parameter, vector):
    """Enclose the Heron score without normalizing the kernel vector.

    At an exact pencil root let D be the Heron quartic below and let S be
    the weighted sum of commutator-image norms. The pulled-vector triangle
    gives B=S/(D*||w||^2)-1 and eta^2=1+4B. Thus D>0 both excludes parallel
    pulled vectors and makes the numerator S-D*||w||^2 the threshold test.
    """
    coefficients = (interval(1), parameter, interval(Q(1, 2)))
    squared = tuple(value * value for value in coefficients)
    heron = hull_round(4 * squared[0] * squared[1]
                      - (squared[2] - squared[0] - squared[1])
                      * (squared[2] - squared[0] - squared[1]))
    assert heron.lo > 0
    norm_squared = hull_round(dot(vector, vector))
    assert norm_squared.lo > 0
    total = interval(0)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        first = matrix_product(rotations[i], transpose(rotations[j]))
        second = matrix_product(rotations[j], transpose(rotations[i]))
        commutator = tuple(tuple(hull_round(a - b) for a, b in zip(row_a, row_b))
                           for row_a, row_b in zip(first, second))
        image = matrix_vector(commutator, vector)
        total = hull_round(total + squared[i] * squared[j] * dot(image, image))
    denominator = hull_round(heron * norm_squared)
    numerator = hull_round(total - denominator)
    bargmann = hull_round(numerator * inverse(denominator))
    score_squared = hull_round(1 + 4 * bargmann)
    return numerator, bargmann, score_squared


def display(bounds):
    scale = 10**7
    lower = Q(floor(bounds.lo * scale), scale)
    upper = Q(ceil(bounds.hi * scale), scale)
    return f'[{float(lower):.7f}, {float(upper):.7f}]'


def certify_root(rotations, name, lower, upper, deleted, score_sign, crossing_sign=-1):
    bracket = Interval(lower, upper)
    _, left, _, _ = schur_data(rotations, interval(lower), deleted)
    _, right, _, _ = schur_data(rotations, interval(upper), deleted)
    assert (left.lo > 0 and right.hi < 0) or (left.hi < 0 and right.lo > 0)
    vector, _, derivative, minor = schur_data(rotations, bracket, deleted)
    assert not minor.lo <= 0 <= minor.hi
    assert not derivative.lo <= 0 <= derivative.hi
    crossing = hull_round(minor * derivative)
    if crossing_sign < 0:
        assert crossing.hi < 0
    else:
        assert crossing.lo > 0
    numerator, bargmann, score_squared = score_bounds(rotations, bracket, vector)
    if score_sign < 0:
        assert numerator.hi < 0
        assert score_squared.hi < 1
    else:
        assert numerator.lo > 0
        assert score_squared.lo > 1
    print(f'{name}: unique regular root t in [{lower}, {upper}].')
    print(f'  Rank-five minor: {display(minor)}; determinant derivative: {display(crossing)}.')
    print(f'  Bargmann score: {display(bargmann)}; quaternionic norm squared: {display(score_squared)}.')


def certify_transpose_comparison():
    """Use the existing all-elliptic fixture, without a second input.

    Transposing each rotation transposes the entire pencil for every p,
    so both determinant polynomials are identically equal. Each direction
    has a unique root in the same interval; therefore these are exactly
    the same algebraic parameter, not two nearby numerical roots.
    """
    from check_pair_nodes import chart_gates

    seed_path = Path(__file__).with_name('pair_nodes_fixture.json')
    seed = json.loads(seed_path.read_text())
    gates = chart_gates(seed)
    basis = hodge_basis()
    rotations = tuple(rotation(gate, basis) for gate in gates)
    transposed = tuple(transpose(matrix) for matrix in rotations)
    lower = Q(95138625, 10**8)
    upper = Q(95138628, 10**8)
    certify_root(rotations, 'All-elliptic fixture, forward', lower, upper, 2, -1, 1)
    certify_root(transposed, 'All-elliptic fixture, transpose', lower, upper, 2, 1, 1)
    print('Identical determinant polynomial and uniqueness certify the SAME root in both directions.')
    print('PASS: the entire determinant polynomial does not determine the forward threshold status.')


def main():
    rotations = fixture_rotations()
    certify_root(rotations, 'Subcritical', Q(-130865176, 10**8), Q(-130865174, 10**8), 4, -1)
    certify_root(rotations, 'Supercritical', Q(90716856, 10**8), Q(90716859, 10**8), 2, 1)
    print('PASS: opposite strict scores on one fiber, with the same negative determinant crossing.')
    certify_transpose_comparison()
    print('Scope: the exact canonical and existing all-elliptic fixtures; no universal assertion.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('certificate verification requires assertions')
    main()
