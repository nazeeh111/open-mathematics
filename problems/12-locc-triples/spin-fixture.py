"""Exact quaternionic fixture defeating every quaternionic binary first plane.

Only standard-library rational arithmetic is used. A quaternion is the tuple
(real, i, j, k). Both normalized quaternionic unitary encodings and every
certificate matrix have rational coefficients. The complete input is stored
as small integers in fixture_encodings(); no auxiliary data or approximations are needed.

For both orders (I,W,V) and (I,W*,V*) this verifies
    n^T ((I+R_W+R_V)^T(I+R_W+R_V)-I) n > ||n||^2/4
on the entire nonzero orthogonality-preserving quaternionic projector kernel.
Thus ||n+R_W n+R_V n||^2 > 5/4 for every unit vector in that kernel.

The separable-continuation obstruction is proved in spin-branch.md. This
checker makes no claim excluding nonquaternionic projectors, general first
POVMs, or PPT continuations.
"""

from fractions import Fraction


ZERO = (Fraction(0),) * 4
ONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
QUATERNION_BASIS = tuple(
    tuple(Fraction(i == j) for j in range(4)) for i in range(4)
)
IDENTITY = ((ONE, ZERO), (ZERO, ONE))


def quaternion_add(left, right):
    return tuple(x + y for x, y in zip(left, right))


def quaternion_negate(value):
    return tuple(-coordinate for coordinate in value)


def quaternion_scale(scalar, value):
    return tuple(scalar * coordinate for coordinate in value)


def quaternion_conjugate(value):
    real, i, j, k = value
    return real, -i, -j, -k


def quaternion_product(left, right):
    a0, a1, a2, a3 = left
    b0, b1, b2, b3 = right
    return (
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    )


def quaternion_matrix_product(left, right):
    """Multiply 2-by-2 quaternionic matrices, retaining factor order."""
    return tuple(
        tuple(
            quaternion_add(
                quaternion_product(left[i][0], right[0][j]),
                quaternion_product(left[i][1], right[1][j]),
            )
            for j in range(2)
        )
        for i in range(2)
    )


def quaternion_matrix_scale(scalar, matrix):
    return tuple(
        tuple(quaternion_scale(scalar, value) for value in row)
        for row in matrix
    )


def quaternion_matrix_adjoint(matrix):
    return tuple(
        tuple(quaternion_conjugate(matrix[j][i]) for j in range(2))
        for i in range(2)
    )


def real_quaternion_trace(matrix):
    return matrix[0][0][0] + matrix[1][1][0]


# Fixed order: the diagonal coordinate, then off-diagonal 1, i, j, k.
# These satisfy ReTr(Gamma_a Gamma_b) = 2 delta_ab. In the complex
# 4-by-4 representation this trace and normalization both double.
GAMMA = (((ONE, ZERO), (ZERO, quaternion_negate(ONE))),) + tuple(
    ((ZERO, value), (quaternion_conjugate(value), ZERO))
    for value in QUATERNION_BASIS
)


def rational_null_space(matrix):
    """Return a row basis for the real null space by exact RREF.

    Columns are visited in their fixed order. Free variables are set to one
    in increasing order, so the resulting certificate basis is deterministic.
    """
    reduced = [list(row) for row in matrix]
    column_count = len(reduced[0])
    pivot_columns = []
    pivot_row = 0
    for column in range(column_count):
        source = next(
            (row for row in range(pivot_row, len(reduced))
             if reduced[row][column]),
            None,
        )
        if source is None:
            continue
        reduced[pivot_row], reduced[source] = reduced[source], reduced[pivot_row]
        pivot = reduced[pivot_row][column]
        reduced[pivot_row] = [value / pivot for value in reduced[pivot_row]]
        for row in range(len(reduced)):
            if row != pivot_row:
                factor = reduced[row][column]
                reduced[row] = [
                    value - factor * pivot_value
                    for value, pivot_value in zip(reduced[row], reduced[pivot_row])
                ]
        pivot_columns.append(column)
        pivot_row += 1
        if pivot_row == len(reduced):
            break

    basis = []
    for free_column in range(column_count):
        if free_column not in pivot_columns:
            vector = [Fraction(0)] * column_count
            vector[free_column] = Fraction(1)
            for row, column in enumerate(pivot_columns):
                vector[column] = -reduced[row][free_column]
            basis.append(vector)
    return basis


def adjoint_rotation(unitary):
    """R_ab = ReTr(Gamma_a U Gamma_b U*) / 2, in the fixed basis."""
    adjoint = quaternion_matrix_adjoint(unitary)
    rotation = []
    for left in GAMMA:
        row = []
        for right in GAMMA:
            image = quaternion_matrix_product(unitary, right)
            image = quaternion_matrix_product(image, adjoint)
            pairing = quaternion_matrix_product(left, image)
            row.append(real_quaternion_trace(pairing) / 2)
        rotation.append(row)
    return rotation


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def rational_matrix_product(left, right):
    return [
        [sum(x*y for x, y in zip(row, column)) for column in zip(*right)]
        for row in left
    ]


def assert_positive_definite_two_by_two(matrix):
    """Sylvester's criterion, with strict exact rational inequalities."""
    assert matrix[0][1] == matrix[1][0]
    assert matrix[0][0] > 0
    determinant = matrix[0][0]*matrix[1][1] - matrix[0][1]**2
    assert determinant > 0


def verify_direction(w, v, name):
    relative = quaternion_matrix_product(quaternion_matrix_adjoint(w), v)
    constraints = [
        [real_quaternion_trace(quaternion_matrix_product(gamma, gate))
         for gamma in GAMMA]
        for gate in (w, v, relative)
    ]
    kernel = rational_null_space(constraints)
    assert len(kernel) == 2
    assert all(
        sum(row[i]*vector[i] for i in range(5)) == 0
        for row in constraints for vector in kernel
    )

    rotations = tuple(adjoint_rotation(gate) for gate in (IDENTITY, w, v))
    identity_five = [[Fraction(i == j) for j in range(5)] for i in range(5)]
    for rotation in rotations:
        assert rational_matrix_product(transpose(rotation), rotation) == identity_five

    total_rotation = [
        [sum(rotation[i][j] for rotation in rotations) for j in range(5)]
        for i in range(5)
    ]
    greater_matrix = rational_matrix_product(transpose(total_rotation), total_rotation)
    for i in range(5):
        greater_matrix[i][i] -= 1

    kernel_transpose = transpose(kernel)
    restricted = rational_matrix_product(
        rational_matrix_product(kernel, greater_matrix), kernel_transpose
    )
    gram = rational_matrix_product(kernel, kernel_transpose)
    assert_positive_definite_two_by_two(gram)
    margin_matrix = [
        [restricted[i][j] - gram[i][j]/4 for j in range(2)]
        for i in range(2)
    ]
    assert_positive_definite_two_by_two(margin_matrix)
    print(name + ': exact kernel dimension 2; restricted M - Gram/4 is positive definite.')


def fixture_encodings():
    """Return the exact quaternionic matrices (identity, W, V)."""
    w = quaternion_matrix_scale(
        Fraction(1, 5), (((3, 4, 0, 0), ZERO), (ZERO, (-3, -4, 0, 0)))
    )
    v = quaternion_matrix_scale(
        Fraction(1, 494),
        (((0, 95, -95, 0), (408, 229, -59, -60)),
         ((408, -59, 229, -60), (0, 95, -95, 0))),
    )
    return IDENTITY, w, v


def main():
    _, w, v = fixture_encodings()
    assert quaternion_matrix_product(w, quaternion_matrix_adjoint(w)) == IDENTITY
    assert quaternion_matrix_product(v, quaternion_matrix_adjoint(v)) == IDENTITY
    relative = quaternion_matrix_product(quaternion_matrix_adjoint(w), v)
    assert real_quaternion_trace(w) == 0
    assert real_quaternion_trace(v) == 0
    assert real_quaternion_trace(relative) == 0

    # The complex representation of q is [[q0+i q1, q2+i q3],
    #                                    [-q2+i q3, q0-i q1]].
    # W has four distinct diagonal eigenvalues +/- (3+/-4i)/5. Every
    # complex entry of V is nonzero, so a diagonal matrix commuting with
    # both gates is scalar. This proves complex irreducibility.
    assert all(any(value[:2]) and any(value[2:]) for row in v for value in row)
    print('Verified exact orthogonal quaternionic unitary encodings and irreducibility.')
    print('Both normalized encoding matrices have rational quaternion coefficients.')
    verify_direction(w, v, 'Alice first')
    verify_direction(
        quaternion_matrix_adjoint(w), quaternion_matrix_adjoint(v),
        'Bob first (inverse encoding)',
    )
    print('Both quaternionic OP projector circles and both complementary outcomes lie strictly on the greater side.')


if __name__ == '__main__':
    main()
