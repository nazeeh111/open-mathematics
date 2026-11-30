"""Rational interval witness for a subcritical isoclinic strict-chart plane."""

from itertools import combinations, permutations
from fractions import Fraction as Q
from pathlib import Path
from math import ceil, floor, isqrt
import sys

CHART = Path(__file__).resolve().parents[1]
for folder in (
    CHART,
    CHART / "projective-continuation",
    CHART.parent / "spin-continuation",
):
    sys.path.insert(0, str(folder))

from check_continuation import hull_round, inverse, product, solve, trace
from check_joint import Interval, interval
from check_spin_glue import linear_combination, solve_rational
from instance import add, adjoint, encodings, mul, scale

WEDGE = tuple(combinations(range(4), 2))
SO = tuple(combinations(range(6), 2))
SQRT_SCALE = 10**24
INPUT_RADIUS = Q(1, 10**12)


def sqrt_enclosure(value):
    def endpoint(q):
        y = q * SQRT_SCALE**2
        return isqrt(y.numerator // y.denominator)

    return Interval(
        Q(endpoint(max(0, value.lo)), SQRT_SCALE), Q(endpoint(value.hi) + 1, SQRT_SCALE)
    )


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def subtract(left, right):
    return add(left, scale(-1, right))


def determinant(gate):
    value = (interval(0), interval(0))
    for p in permutations(range(4)):
        term = (interval(1), interval(0))
        for i, j in enumerate(p):
            term = mul(term, gate[i][j])
        parity = (-1) ** sum(p[i] > p[j] for i, j in WEDGE)
        value = add(value, scale(parity, term))
    return value


def exterior(gate):
    return tuple(
        tuple(
            subtract(mul(gate[a][c], gate[b][d]), mul(gate[a][d], gate[b][c]))
            for c, d in WEDGE
        )
        for a, b in WEDGE
    )


def exterior_derivative(a):
    return tuple(
        tuple(
            subtract(
                add(scale(int(j == l), a[i][k]), scale(int(i == k), a[j][l])),
                add(scale(int(j == k), a[i][l]), scale(int(i == l), a[j][k])),
            )
            for k, l in WEDGE
        )
        for i, j in WEDGE
    )


def hodge_basis():
    columns = []
    for a, b, sign in ((0, 5, 1), (1, 4, -1), (2, 3, 1)):
        columns += [
            tuple((int(j == a) + sign * int(j == b), 0) for j in range(6)),
            tuple((0, int(j == a) - sign * int(j == b)) for j in range(6)),
        ]
    return tuple(zip(*columns))


def rotation(gate, hodge):
    real, imag = determinant(gate)
    c = sqrt_enclosure((interval(1) + real) * Q(1, 2))
    assert c.lo > 0
    phase = (c, -imag * inverse(c) * Q(1, 2))
    values = product(adjoint(hodge), product(exterior(gate), hodge))
    entries = tuple(tuple(scale(Q(1, 2), mul(phase, z)) for z in row) for row in values)
    assert all(x[1].lo <= 0 <= x[1].hi for row in entries for x in row)
    return tuple(tuple(hull_round(x[0]) for x in row) for row in entries)


def spin_generators():
    h = []
    for i, j in WEDGE:
        h.append(
            tuple(
                tuple((Q((a, b) in ((i, j), (j, i))), Q(0)) for b in range(4))
                for a in range(4)
            )
        )
        h.append(
            tuple(
                tuple(
                    (Q(0), Q(int((a, b) == (j, i)) - int((a, b) == (i, j))))
                    for b in range(4)
                )
                for a in range(4)
            )
        )
    for i in range(3):
        h.append(
            tuple(
                tuple((Q(int(a == b == i) - int(a == b == 3)), Q(0)) for b in range(4))
                for a in range(4)
            )
        )
    return h


def lift_map(hodge):
    generators = spin_generators()
    derivatives = []
    for h in generators:
        ih = tuple(tuple(mul((0, 1), x) for x in row) for row in h)
        rhs = product(adjoint(hodge), product(exterior_derivative(ih), hodge))
        assert all(x[1] == 0 for row in rhs for x in row)
        derivatives.append([Q(rhs[i][j][0], 2) for i, j in SO])
    matrix = list(zip(*derivatives))
    inverses = [
        solve_rational(matrix, [Q(i == j) for i in range(15)]) for j in range(15)
    ]
    return generators, tuple(zip(*inverses))


def bivector_spin(a, b, lift_map):
    generators, inv = lift_map
    coordinates = [b[i] * a[j] - a[i] * b[j] for i, j in SO]
    return linear_combination([2 * dot(row, coordinates) for row in inv], generators)


def mv(a, b):
    return tuple(dot(row, b) for row in a)


def pull(rotation, w):
    return mv(tuple(zip(*rotation)), w)


def find_plane():
    centers, error = encodings()
    radius = error + INPUT_RADIUS
    gates = tuple(
        tuple(
            tuple(tuple(hull_round(interval(x, radius)) for x in z) for z in row)
            for row in gate
        )
        for gate in centers
    )
    hodge = hodge_basis()
    rotations = tuple(rotation(gate, hodge) for gate in gates)
    lift = lift_map(hodge)
    equations = tuple(
        tuple(interval(i == j) - rotations[2][j][i] for j in range(6)) for i in range(6)
    )
    pivot_columns = (5, 1, 2, 3)
    pivot_rows = (5, 1, 3, 0)
    matrix = [[equations[i][j] for j in pivot_columns] for i in pivot_rows]

    def witness(t):
        output = [None] * 6
        output[0], output[4] = interval(1), t
        rhs = [-(equations[i][0] + t * equations[i][4]) for i in pivot_rows]
        for j, v in zip(pivot_columns, solve(matrix, rhs)):
            output[j] = v
        return tuple(output)

    def missing(t):
        w = witness(t)
        J = bivector_spin(w, pull(rotations[1], w), lift)
        return trace(product(J, gates[2]))[0]

    lower, upper = Q(165951634, 10**8), Q(165951654, 10**8)
    assert missing(interval(lower)).lo > 0
    assert missing(interval(upper)).hi < 0
    w = witness(Interval(lower, upper))
    norm = inverse(sqrt_enclosure(dot(w, w)))
    w = tuple(value * norm for value in w)
    vs = [pull(rotation, w) for rotation in rotations]
    a = vs[0]
    component = dot(a, vs[1])
    residual = tuple(x - component * y for x, y in zip(vs[1], a))
    norm = inverse(sqrt_enclosure(dot(residual, residual)))
    b = tuple(value * norm for value in residual)
    J = tuple(tuple(bi * aj - ai * bj for bj, aj in zip(b, a)) for bi, ai in zip(b, a))
    target = tuple(
        sum(values)
        for values in zip(
            *(mv(rotation, mv(J, v)) for rotation, v in zip(rotations, vs))
        )
    )
    score_squared = dot(target, target)
    assert score_squared.hi < Q(1, 4)
    lower_bound = floor(score_squared.lo * 10**8) / 10**8
    upper_bound = ceil(score_squared.hi * 10**8) / 10**8
    print("Strict-chart isoclinic projector verified; score < 1/2.")
    print(f"Squared score enclosure [{lower_bound:.8f}, {upper_bound:.8f}].")
    print(
        "Scope: normalized trace-orthogonal unitary triples within 1e-12 "
        "of the exact fixture per real and imaginary coordinate."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    find_plane()
