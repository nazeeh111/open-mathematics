"""Certify the nonquaternionic projective-first protocols on the named fixtures."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from math import floor, isqrt
from pathlib import Path
from runpy import run_path
import json
import sys

HERE = Path(__file__).resolve().parent
CHART = HERE.parent / "feedback-chart"
sys.path.insert(0, str(CHART))
sys.path.insert(0, str(CHART / "projective-continuation"))

from check_continuation import (
    PAULIS,
    adjugate,
    certified_weights,
    coordinates,
    determinant_two,
    inverse,
    product,
    solve,
    trace,
)
from check_joint import Interval, interval
from check_projective import positive_definite
from instance import adjoint, conjugate, mul, scale


SCALE = 10**12
PAIRS = tuple(combinations(range(3), 2))
UPPER = tuple(combinations(range(4), 2))
FIXTURES = {
    "spin": ("spin-fixture.py", "spin_glue_rational.json"),
    "imprimitive": ("check_imprimitive_graph.py", "imprimitive_glue_rational.json"),
}


def complex_encoding(quaternion_matrix):
    """Embed each quaternionic entry as a complex two-by-two block."""
    def representation(quaternion):
        a, b, c, d = quaternion
        return (((a, b), (c, d)), ((-c, d), (a, -b)))

    rows = []
    for row in quaternion_matrix:
        blocks = tuple(map(representation, row))
        for index in range(2):
            rows.append(tuple(entry for block in blocks for entry in block[index]))
    return tuple(rows)


def identity(size):
    return tuple(tuple((Q(i == j), Q(0)) for j in range(size)) for i in range(size))


def kronecker(a, b):
    return tuple(tuple(mul(x, y) for x in row for y in lower_row)
                 for row in a for lower_row in b)


def lift(matrix):
    return tuple(tuple(tuple(interval(x) for x in entry) for entry in row) for row in matrix)


def linear_combination(coeffs, matrices):
    return tuple(tuple(tuple(sum(coeff * matrix[i][j][k] for coeff, matrix in zip(coeffs, matrices))
                             for k in range(2))
                       for j in range(len(matrices[0][0])))
                 for i in range(len(matrices[0])))


def solve_rational(matrix, target):
    """Solve a square rational system by exact Gauss-Jordan elimination."""
    rows = [list(row) + [rhs] for row, rhs in zip(matrix, target)]
    for column in range(len(rows)):
        pivot = next(i for i in range(column, len(rows)) if rows[i][column] != 0)
        rows[column], rows[pivot] = rows[pivot], rows[column]
        divisor = rows[column][column]
        rows[column] = [value / divisor for value in rows[column]]
        for index, row in enumerate(rows):
            if index != column:
                factor = row[column]
                rows[index] = [value - factor * pivot_value
                               for value, pivot_value in zip(row, rows[column])]
    return [row[-1] for row in rows]


def hermitian(coeffs):
    upper = dict(zip(UPPER, zip(coeffs[4::2], coeffs[5::2])))
    return tuple(tuple((coeffs[i], 0) if i == j else
                       upper[i, j] if i < j else conjugate(upper[j, i])
                       for j in range(4)) for i in range(4))


def complex_positive_definite(matrix):
    re = [[interval(entry[0]) for entry in row] for row in matrix]
    im = [[interval(entry[1]) for entry in row] for row in matrix]
    real_form = [r + [-x for x in v] for r, v in zip(re, im)]
    real_form += [v + r for v, r in zip(im, re)]
    return positive_definite(real_form)


def kramers_conjugate(matrix):
    unitary = kronecker(PAULIS[0], (((0, 0), (1, 0)), ((-1, 0), (0, 0))))
    conjugated = tuple(tuple(conjugate(entry) for entry in row) for row in matrix)
    return product(product(unitary, conjugated), adjoint(unitary))


def gate_fixture(name="spin"):
    encoding_file, _ = FIXTURES[name]
    fixture = run_path(str(HERE.parent / encoding_file))
    gates = tuple(map(complex_encoding, fixture["fixture_encodings"]()))
    assert all(product(gate, adjoint(gate)) == gates[0] for gate in gates)
    assert all(kramers_conjugate(gate) == gate for gate in gates)
    assert all(trace(product(adjoint(gates[i]), gates[j])) == (0, 0) for i, j in PAIRS)
    return gates


def get_plane(gates, seed):
    i2, sx, sy, sz = PAULIS
    gamma = (kronecker(sx, i2), kronecker(sz, i2), kronecker(sy, sx),
             kronecker(sy, sy), kronecker(sy, sz))
    # Verify the exact Clifford algebra used to show that the normalized
    # product is a traceless involution.
    i4 = identity(4)
    for a, g in enumerate(gamma):
        assert g == adjoint(g) and trace(g) == (0, 0) and product(g, g) == i4
        assert kramers_conjugate(g) == g
        for h in gamma[:a]:
            anti = linear_combination([1, 1], [product(g, h), product(h, g)])
            assert all(entry == (0, 0) for row in anti for entry in row)
    x = [Q(v, SCALE) for v in seed["x"]]
    assert len(x) == 5 and any(x)
    gx = linear_combination(x, gamma)
    columns = [tuple(tuple(mul((0, 1), entry) for entry in row)
                     for row in product(gx, g)) for g in gamma]
    relations = [product(adjoint(gates[i]), gates[j]) for i, j in PAIRS]
    overlap_rows = [tuple(trace(product(matrix, relation))[1] for matrix in columns)
                    for relation in relations]
    assert all(trace(product(matrix, relation))[0] == 0
               for matrix in columns for relation in relations)
    constraints = overlap_rows + [x]
    active = seed["y_active"]
    assert len(active) == len(set(active)) == 4 and all(0 <= i < 5 for i in active)
    free, = set(range(5)) - set(active)
    y = [Q(0)] * 5
    y[free] = Q(seed["y_sign"])
    assert abs(y[free]) == 1
    matrix = [[row[j] for j in active] for row in constraints]
    target = [-row[free] * y[free] for row in constraints]
    for index, value in zip(active, solve_rational(matrix, target)):
        y[index] = value
    assert all(sum(a * b for a, b in zip(row, y)) == 0 for row in constraints)
    # Exact square-root enclosure for the positive Clifford normalization.
    norm_squared = sum(value**2 for value in x) * sum(value**2 for value in y)
    denominator = 10**24
    scaled = norm_squared * denominator**2
    root = isqrt(scaled.numerator // scaled.denominator)
    lower, upper = Q(root, denominator), Q(root + 1, denominator)
    assert 0 < lower and lower**2 <= norm_squared < upper**2
    inv_norm = inverse(Interval(lower, upper))
    raw = linear_combination(y, columns)
    assert raw == adjoint(raw) and trace(raw) == (0, 0)
    projector = linear_combination([interval(Q(1, 2)), inv_norm * Q(1, 2)],
                                   [lift(i4), lift(raw)])
    pivots = seed["frame_columns"]
    assert len(pivots) == len(set(pivots)) == 2 and all(0 <= j < 4 for j in pivots)
    frame = tuple(tuple(row[j] for j in pivots) for row in projector)
    metric = product(adjoint(frame), frame)
    assert determinant_two(metric)[0].lo > 0
    return frame, metric


def images_for_terminal_basis(gates, frame, metric, z):
    h = (((interval(1), interval(0)),), ((interval(z[0]), interval(z[1])),))
    g = product(metric, h)
    perpendicular = ((scale(-1, conjugate(g[1][0])),), (conjugate(g[0][0]),))
    images = []
    for ray in (h, perpendicular):
        image_columns = [product(gate, product(frame, ray)) for gate in gates]
        images.append(tuple(tuple(column[k][0] for column in image_columns) for k in range(4)))
    return images


def verify_atom(gates, frame, metric, data, hermitians):
    assert len(data["z"]) == 2
    z = [Q(value, SCALE) for value in data["z"]]
    ys = images_for_terminal_basis(gates, frame, metric, z)
    operator = []
    for y in ys:
        compressions = [product(adjoint(y), product(h, y)) for h in hermitians]
        operator.extend(tuple(aha[i][j][part] for aha in compressions)
                        for i, j in PAIRS for part in range(2))
    operator.append(tuple(trace(h)[0] for h in hermitians))
    active, fixed = data["active"], data["fixed"]
    assert len(active) == 13 and len(fixed) == len(data["coeffs"]) == 3
    assert sorted(active + fixed) == list(range(16))
    coeffs = [interval(0)] * 16
    for i, value in zip(fixed, data["coeffs"]):
        coeffs[i] = interval(Q(value, SCALE))
    rhs = [interval(int(i == 12)) - sum(row[j] * coeffs[j] for j in fixed)
           for i, row in enumerate(operator)]
    matrix = [[row[j] for j in active] for row in operator]
    for index, result in zip(active, solve(matrix, rhs)):
        coeffs[index] = result
    effect = hermitian(coeffs)
    assert complex_positive_definite(effect)
    return coordinates(effect)


def certify(gates, frame, metric, seed):
    hermitians = [hermitian([interval(int(i == j)) for i in range(16)]) for j in range(16)]
    images = [product(gate, frame) for gate in gates]
    overlaps = [product(product(images[j], adjugate(metric)), adjoint(images[i])) for i, j in PAIRS]
    constraint_columns = [
        tuple(part for overlap in overlaps for part in trace(product(h, overlap)))
        for h in hermitians
    ]
    gram = [[sum(column[i] * column[j] for column in constraint_columns)
             for i in range(6)] for j in range(6)]
    assert positive_definite(gram)

    assert len(seed["atoms"]) == 10
    atoms = [verify_atom(gates, frame, metric, atom, hermitians) for atom in seed["atoms"]]
    rows = seed["completion_rows"]
    assert len(rows) == len(set(rows)) == 10 and all(0 <= j < 16 for j in rows)
    basis = list(zip(*atoms))
    return certified_weights([basis[j] for j in rows], [Q(j < 4, 4) for j in rows])


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fixture", nargs="?", choices=FIXTURES, default="spin")
    name = parser.parse_args().fixture
    _, seed_file = FIXTURES[name]
    seed = json.loads((HERE / seed_file).read_text())
    gates = gate_fixture(name)
    frame, metric = get_plane(gates, seed)
    margin = certify(tuple(map(lift, gates)), frame, metric, seed)
    displayed = floor(margin * 10**8)
    print("Verified ten positive-definite effects and completeness "
          f"(minimum weight > {displayed / 10**8:.8f}).")
    print("Kramers conjugation supplies the complementary Alice branch.")


if __name__ == "__main__":
    main()
