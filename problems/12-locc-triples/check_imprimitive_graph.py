"""Exact rational test for imprimitive-graph.md, including singular M."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def quaternion_conjugate(value):
    return value[0], -value[1], -value[2], -value[3]


def quaternion_product(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def multiply(left, right):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*right)]
            for row in left]


def identity(size):
    return [[Q(i == j) for j in range(size)] for i in range(size)]


def subtract(left, right):
    return [[x-y for x, y in zip(row, other)] for row, other in zip(left, right)]


def rref(matrix):
    reduced = [[Q(x) for x in row] for row in matrix]
    pivots = []
    target = 0
    for column in range(len(reduced[0])):
        source = next((i for i in range(target, len(reduced)) if reduced[i][column]), None)
        if source is None:
            continue
        reduced[target], reduced[source] = reduced[source], reduced[target]
        pivot = reduced[target][column]
        reduced[target] = [x/pivot for x in reduced[target]]
        for row in range(len(reduced)):
            if row != target:
                factor = reduced[row][column]
                reduced[row] = [x-factor*y for x, y in zip(reduced[row], reduced[target])]
        pivots.append(column)
        target += 1
        if target == len(reduced):
            break
    return reduced, pivots


def inverse(matrix):
    size = len(matrix)
    augmented = [list(row)+unit for row, unit in zip(matrix, identity(size))]
    reduced, pivots = rref(augmented)
    assert pivots == list(range(size))
    return [row[size:] for row in reduced]


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j * matrix[0][j] * determinant(
        [row[:j]+row[j+1:] for row in matrix[1:]]) for j in range(len(matrix)))


def null_space(matrix):
    reduced, pivots = rref(matrix)
    basis = []
    for free in range(len(matrix[0])):
        if free not in pivots:
            vector = [Q(0)]*len(matrix[0])
            vector[free] = Q(1)
            for row, pivot in enumerate(pivots):
                vector[pivot] = -reduced[row][free]
            basis.append(vector)
    return basis


def pseudoinverse(matrix):
    """Full-rank factorization M=C R gives M+=R+ C+, rationally."""
    matrix = [list(row) for row in matrix]
    _, pivots = rref(matrix)
    if not pivots:
        result = [[Q(0) for _ in matrix] for _ in matrix[0]]
    else:
        columns = [[row[j] for j in pivots] for row in matrix]
        columns_t = transpose(columns)
        columns_plus = multiply(inverse(multiply(columns_t, columns)), columns_t)
        rows = multiply(columns_plus, matrix)
        rows_t = transpose(rows)
        rows_plus = multiply(rows_t, inverse(multiply(rows, rows_t)))
        result = multiply(rows_plus, columns_plus)
    left = multiply(matrix, result)
    right = multiply(result, matrix)
    assert multiply(left, matrix) == matrix
    assert multiply(right, result) == result
    assert left == transpose(left) and right == transpose(right)
    return result


SWAP = [[Q(int((i, j) in ((0, 1), (1, 0))) -
                int((i, j) in ((2, 3), (3, 2)))) for j in range(4)] for i in range(4)]
PLANE = [[Q(i == j) for j in range(2)] for i in range(4)]


def positive_definite(matrix):
    if len(matrix) == 1:
        return matrix[0][0] > 0
    assert len(matrix) == 2 and matrix == transpose(matrix)
    return matrix[0][0] > 0 and determinant(matrix) > 0


def graph_feasible(matrix):
    plus = pseudoinverse(matrix)
    target = multiply(multiply(SWAP, matrix), PLANE)
    consistency = multiply(subtract(identity(4), multiply(matrix, plus)), target)
    allowed = null_space(consistency)
    if not allowed:
        return False
    inputs = transpose(allowed)
    outputs = multiply(multiply(plus, target), inputs)
    input_gram = multiply(transpose(inputs), inputs)
    output_gram = multiply(transpose(outputs), outputs)
    return not positive_definite(subtract(output_gram, input_gram))


def one_way_feasible(matrix):
    """Unit output in (4), using the simple-W hypothesis from the note."""
    if determinant(matrix) == 0:
        # A consistent ball solution can be extended to the unit sphere
        # along the nonzero kernel, orthogonal to its least-norm solution.
        return graph_feasible(matrix)
    transform = multiply(multiply(inverse(matrix), SWAP), matrix)
    restriction = multiply(transform, PLANE)
    margin = subtract(multiply(transpose(restriction), restriction), identity(2))
    negative_margin = [[-x for x in row] for row in margin]
    return not positive_definite(margin) and not positive_definite(negative_margin)


def imprimitive_fixture_blocks():
    """Return the canonical exact unit-quaternion blocks B,C,D."""
    b = tuple(Q(x, 5) for x in (4, -3, 0, 0))
    c = tuple(Q(x, 10) for x in (-1, 3, -3, -9))
    d = tuple(Q(x, 14) for x in (-5, 9, -9, -3))
    return b, c, d


def fixture_encodings():
    """Return exact quaternionic matrices I,diag(B,-B),offdiag(C,D)."""
    zero = (Q(0),)*4
    one = (Q(1), Q(0), Q(0), Q(0))
    b, c, d = imprimitive_fixture_blocks()
    first = ((one, zero), (zero, one))
    second = ((b, zero), (zero, tuple(-x for x in b)))
    third = ((zero, c), (d, zero))
    return first, second, third


def verify_quaternionic_twist():
    """Compare the standard and alternate antiunitaries, exactly in Q."""
    path = Path(__file__).with_name('spin-fixture.py')
    spec = spec_from_file_location('imprimitive_spin_helpers', path)
    assert spec is not None and spec.loader is not None
    helper = module_from_spec(spec)
    spec.loader.exec_module(helper)
    unit, w, standard_v = fixture_encodings()
    _, c, d = imprimitive_fixture_blocks()
    twisted_v = ((helper.ZERO, c), (helper.quaternion_negate(d), helper.ZERO))
    product = helper.quaternion_matrix_product
    adjoint = helper.quaternion_matrix_adjoint
    real_product = helper.rational_matrix_product
    for twisted, v in ((False, standard_v), (True, twisted_v)):
        assert product(v, adjoint(v)) == unit
        for inverse_direction in (False, True):
            gates = (unit, adjoint(w), adjoint(v)) if inverse_direction else (unit, w, v)
            _, first, second = gates
            relative = product(adjoint(first), second)
            relatives = (first, second, relative)
            assert all(helper.real_quaternion_trace(gate) == 0 for gate in relatives)
            constraints = [[helper.real_quaternion_trace(product(gamma, gate))
                            for gamma in helper.GAMMA] for gate in relatives]
            kernel = helper.rational_null_space(constraints)
            assert len(kernel) == 2
            rotations = tuple(helper.adjoint_rotation(gate) for gate in gates)
            identity_five = [[Q(i == j) for j in range(5)] for i in range(5)]
            for rotation in rotations:
                assert real_product(helper.transpose(rotation), rotation) == identity_five
            total = [[sum(rotation[i][j] for rotation in rotations) for j in range(5)]
                     for i in range(5)]
            greater = subtract(real_product(helper.transpose(total), total), identity_five)
            kernel_transpose = helper.transpose(kernel)
            restricted = real_product(real_product(kernel, greater), kernel_transpose)
            gram = real_product(kernel, kernel_transpose)
            helper.assert_positive_definite_two_by_two(gram)
            if twisted:
                margin = [[-restricted[i][j]-gram[i][j]/25 for j in range(2)]
                          for i in range(2)]
            else:
                margin = [[restricted[i][j]-gram[i][j]/50 for j in range(2)]
                          for i in range(2)]
            helper.assert_positive_definite_two_by_two(margin)
    print('Standard symmetry: squared support sum > 51/50 on both OP circles.')
    print('Alternate symmetry: squared support sum < 24/25 on both OP circles.')


def main():
    b, c, d = imprimitive_fixture_blocks()
    for value in (b, c, d):
        assert sum(x*x for x in value) == 1
    # I,W,V are orthogonal: W has opposite diagonal blocks; V and W*V
    # are off diagonal. W's complex eigenvalues are distinct. Every entry
    # of each complex block C,D is nonzero, proving irreducibility.
    assert all(any(value[:2]) and any(value[2:]) for value in (c, d))
    bar_c = quaternion_conjugate(c)
    matrix = [tuple(-x for x in bar_c), d,
              tuple(-x for x in quaternion_product(bar_c, b)),
              quaternion_product(quaternion_conjugate(b), d)]
    assert determinant(matrix) == -Q(972, 6125)
    transform = multiply(multiply(inverse(matrix), SWAP), matrix)
    restricted = multiply(transform, PLANE)
    gram = multiply(transpose(restricted), restricted)
    assert gram == [[Q(206897, 18225), -Q(46253, 6075)],
                    [-Q(46253, 6075), Q(14147, 2025)]]
    margin = subtract(gram, identity(2))
    assert margin[0][0] == Q(188672, 18225)
    assert determinant(margin) == Q(72959, 18225)
    assert positive_definite(margin)
    stronger = subtract(gram, [[Q(6, 5)*x for x in row] for row in identity(2)])
    assert positive_definite(stronger)
    assert not graph_feasible(matrix)
    assert not one_way_feasible(matrix)
    # A second exact imprimitive input has a strict crossing of 1.
    crossing_c = tuple(Q(x, 23) for x in (-5, -12, 18, 6))
    crossing_d = tuple(Q(x, 19) for x in (-1, 0, -18, -6))
    assert sum(x*x for x in crossing_c) == sum(x*x for x in crossing_d) == 1
    crossing_bar_c = quaternion_conjugate(crossing_c)
    crossing_matrix = [tuple(-x for x in crossing_bar_c), crossing_d,
                       tuple(-x for x in quaternion_product(crossing_bar_c, b)),
                       quaternion_product(quaternion_conjugate(b), crossing_d)]
    assert determinant(crossing_matrix) == Q(108864, 954845)
    crossing_transform = multiply(multiply(inverse(crossing_matrix), SWAP), crossing_matrix)
    crossing_restriction = multiply(crossing_transform, PLANE)
    crossing_gram = multiply(transpose(crossing_restriction), crossing_restriction)
    assert crossing_gram == [[Q(21593, 178605), -Q(1429, 11907)],
                             [-Q(1429, 11907), Q(393319, 39690)]]
    assert determinant(subtract(crossing_gram, identity(2))) == -Q(778619, 99225)
    assert graph_feasible(crossing_matrix) and one_way_feasible(crossing_matrix)
    # Singular and equality cases exercise the general criterion.
    assert graph_feasible(identity(4))
    assert graph_feasible([[Q(0)]*4 for _ in range(4)])
    assert one_way_feasible(identity(4))
    assert one_way_feasible([[Q(0)]*4 for _ in range(4)])
    inconsistent = [[Q(1), Q(0), Q(0), Q(0)], [Q(0)]*4,
                    [Q(0), Q(1), Q(0), Q(0)], [Q(0)]*4]
    assert not graph_feasible(inconsistent)
    print('Verified unit quaternion blocks, trace orthogonality, and irreducibility.')
    print('Exact M determinant: -972/6125.')
    print('T_E^T T_E - (6/5)I is positive definite: no graph density or phases exist.')
    print('Verified a rational strict-crossing example admitting a one-way projective protocol.')
    print('Verified the singular-consistency and endpoint-equality cases.')
    verify_quaternionic_twist()


if __name__ == '__main__':
    main()
