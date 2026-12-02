"""Exact modular witness for generic density in the strict spectral chart.

Uses only the standard library. Modular nonvanishing proves nonvanishing of
the exact characteristic-zero algebraic tests, not their signs.
"""

import importlib.util
from math import isqrt
from pathlib import Path


PRIME = 1_000_000_007
ZERO = (0, 0)
ONE = (1, 0)
IMAGINARY = (0, 1)


def add(a, b):
    return ((a[0] + b[0]) % PRIME, (a[1] + b[1]) % PRIME)


def neg(a):
    return ((-a[0]) % PRIME, (-a[1]) % PRIME)


def multiply(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) % PRIME,
            (a[0] * b[1] + a[1] * b[0]) % PRIME)


def inverse(a):
    norm = (a[0] * a[0] + a[1] * a[1]) % PRIME
    assert norm != 0
    reciprocal = pow(norm, -1, PRIME)
    return (a[0] * reciprocal % PRIME, -a[1] * reciprocal % PRIME)


def rational(value):
    denominator = value.denominator % PRIME
    assert denominator != 0
    return (value.numerator * pow(denominator, -1, PRIME) % PRIME, 0)


def gaussian(value):
    return add(rational(value[0]), multiply(IMAGINARY, rational(value[1])))


def identity(size):
    return [[ONE if i == j else ZERO for j in range(size)] for i in range(size)]


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def matrix_add(a, b):
    return [[add(x, y) for x, y in zip(row_a, row_b)]
            for row_a, row_b in zip(a, b)]


def scale(value, matrix):
    return [[multiply(value, entry) for entry in row] for row in matrix]


def matrix_product(a, b):
    result = []
    for row in a:
        output_row = []
        for column in zip(*b):
            entry = ZERO
            for x, y in zip(row, column):
                entry = add(entry, multiply(x, y))
            output_row.append(entry)
        result.append(output_row)
    return result


def trace(matrix):
    result = ZERO
    for i, row in enumerate(matrix):
        result = add(result, row[i])
    return result


def determinant(matrix):
    rows = [row[:] for row in matrix]
    result = ONE
    for column in range(len(rows)):
        pivot = next((i for i in range(column, len(rows))
                      if rows[i][column] != ZERO), None)
        if pivot is None:
            return ZERO
        if pivot != column:
            rows[pivot], rows[column] = rows[column], rows[pivot]
            result = neg(result)
        leading = rows[column][column]
        result = multiply(result, leading)
        reciprocal = inverse(leading)
        for i in range(column + 1, len(rows)):
            factor = multiply(rows[i][column], reciprocal)
            rows[i] = [add(x, neg(multiply(factor, y)))
                       for x, y in zip(rows[i], rows[column])]
    return result


def exterior_square(matrix):
    pairs = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    return [[add(multiply(matrix[a][c], matrix[b][d]),
                 neg(multiply(matrix[a][d], matrix[b][c])))
             for c, d in pairs] for a, b in pairs]


def real_basis_change():
    """Unnormalized fixed-Hodge basis; its adjoint times itself is 2I."""
    basis = [[ZERO for _ in range(6)] for _ in range(6)]
    for i, (a, b, sign) in enumerate(((0, 5, 1), (1, 4, -1), (2, 3, 1))):
        basis[a][2 * i] = ONE
        basis[b][2 * i] = (sign % PRIME, 0)
        basis[a][2 * i + 1] = IMAGINARY
        basis[b][2 * i + 1] = (0, -sign % PRIME)
    adjoint = transpose([[(a, -b % PRIME) for a, b in row] for row in basis])
    assert matrix_product(adjoint, basis) == scale((2, 0), identity(6))
    return basis, adjoint


def lift(matrix, normalization):
    basis, adjoint = real_basis_change()
    exterior = scale(inverse(normalization), exterior_square(matrix))
    result = scale(inverse((2, 0)), matrix_product(matrix_product(adjoint, exterior), basis))
    assert matrix_product(transpose(result), result) == identity(6)
    assert determinant(result) == ONE
    return result


def evaluate_tests(rotations):
    unit = identity(6)
    half = inverse((2, 0))
    tests = []
    for i, j, k in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        relative = matrix_product(transpose(rotations[i]), rotations[j])
        other = matrix_product(transpose(rotations[i]), rotations[k])
        cosine = multiply(half, trace(relative))
        quadratic = matrix_add(matrix_product(relative, relative),
                               matrix_add(scale(neg(multiply((2, 0), cosine)), relative), unit))
        for sign in (-1, 1):
            denominator = multiply((4, 0), add(ONE, neg(multiply((sign % PRIME, 0), cosine))))
            assert denominator != ZERO
            projector = scale(inverse(denominator), matrix_product(
                matrix_add(unit, scale((sign % PRIME, 0), relative)), quadratic))
            assert matrix_product(projector, projector) == projector
            assert projector == transpose(projector)
            assert trace(projector) == (2, 0)
            compressed = matrix_product(matrix_product(projector, other), projector)
            discriminant = add(multiply((2, 0), trace(matrix_product(compressed, compressed))),
                               neg(multiply(trace(compressed), trace(compressed))))
            assert discriminant != ZERO
            tests.extend((denominator, discriminant))
    for sign_one in (-1, 1):
        for sign_two in (-1, 1):
            first = matrix_add(rotations[1], scale((-sign_one % PRIME, 0), unit))
            second = matrix_add(rotations[2], scale((-sign_two % PRIME, 0), unit))
            gram = matrix_add(matrix_product(transpose(first), first),
                              matrix_product(transpose(second), second))
            value = determinant(gram)
            assert value != ZERO
            tests.append(value)
    return tests


def chart_matrices():
    assert PRIME % 4 == 3
    assert all(PRIME % divisor for divisor in range(2, isqrt(PRIME) + 1))
    path = Path(__file__).parent / 'feedback-chart' / 'instance.py'
    spec = importlib.util.spec_from_file_location('pencil_exact_instance', path)
    instance = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(instance)
    encodings, q = instance.exact_encodings()
    q_mod = rational(q)
    radicand = add(multiply(q_mod, q_mod), neg(ONE))[0]
    candidate = pow(radicand, (PRIME + 1) // 4, PRIME)
    if candidate * candidate % PRIME == radicand:
        square_root = (candidate, 0)
    else:
        candidate = pow(-radicand % PRIME, (PRIME + 1) // 4, PRIME)
        square_root = (0, candidate)
    assert multiply(square_root, square_root) == (radicand, 0)
    for sheet in (-1, 1):
        root = multiply((sheet % PRIME, 0), square_root)
        matrices = [[[add(gaussian(a), multiply(root, gaussian(b))) for a, b in row]
                     for row in matrix] for matrix in encodings]
        w = matrices[1][2][2]
        t = add(q_mod, root)
        yield sheet, matrices, w, t


def main():
    norm = ONE
    for sheet, matrices, w, t in chart_matrices():
        rotations = [lift(matrices[0], ONE), lift(matrices[1], w), lift(matrices[2], t)]
        tests = evaluate_tests(rotations)
        sheet_product = ONE
        for value in tests:
            sheet_product = multiply(sheet_product, value)
        norm = multiply(norm, sheet_product)
        print(f'Sheet {sheet:+}: all {len(tests)} exact modular factors nonzero; product {sheet_product}.')
    assert norm != ZERO
    # The product over the quadratic sheets and constant complex conjugation
    # is a rational norm. Its residue is nonzero in the prime field.
    full_norm = multiply(norm, (norm[0], -norm[1] % PRIME))
    assert full_norm[1] == 0 and full_norm[0] != 0
    print(f'Nonzero rational norm residue modulo {PRIME}: {full_norm[0]}.')
    print('PASS: exceptional tests have empty interior on the entire strict chart, on both sheets.')


if __name__ == '__main__':
    main()
