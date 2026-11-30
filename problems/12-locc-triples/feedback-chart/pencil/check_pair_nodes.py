"""Certify that an interior pencil point succeeds where every pair node fails.

At a forced pair node the left kernel has dimension two. For every axis in
that kernel, a nonparallel third pull determines the only candidate plane.
The missing overlap has a homogeneous quadratic numerator in the two kernel
coordinates. Every orthogonality-preserving axis must zero its selected real
or imaginary component. The same quadratic includes any all-parallel axis
because the unnormalized bivector vanishes there.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor
from pathlib import Path
import json

from check_endpoint import (
    bivector_spin,
    dot,
    hodge_basis,
    lift_map,
    mv,
    pull,
    rotation,
    sqrt_enclosure,
)
from check_continuation import inverse, product, solve, trace
from check_joint import Interval, interval
from instance import add, adjoint, conjugate, inverse as exact_inverse, mul, scale


HERE = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(3), 2))
WEDGE = tuple(combinations(range(4), 2))
NODES = tuple((i, j, sign) for i, j in PAIRS for sign in (-1, 1))


def cayley_frame(seed):
    denominator = seed["scale"]
    assert type(denominator) is int and denominator > 0
    assert len(seed["diagonal"]) == 4 and len(seed["upper"]) == 6
    upper = dict(zip(WEDGE, seed["upper"]))

    def skew_entry(i, j):
        if i == j:
            return Q(0), Q(seed["diagonal"][i], denominator)
        if i < j:
            return tuple(Q(value, denominator) for value in upper[i, j])
        return scale(-1, conjugate(skew_entry(j, i)))

    def shifted(sign):
        return tuple(
            tuple(
                add((Q(i == j), Q(0)), scale(sign, skew_entry(i, j))) for j in range(4)
            )
            for i in range(4)
        )

    return product(shifted(-1), exact_inverse(shifted(1)))


def diagonal(values):
    zero = (interval(0), interval(0))
    return tuple(
        tuple(values[i] if i == j else zero for j in range(4)) for i in range(4)
    )


def chart_gates(seed):
    frame = cayley_frame(seed)
    expected_identity = tuple(
        tuple((Q(i == j), Q(0)) for j in range(4)) for i in range(4)
    )
    assert product(frame, adjoint(frame)) == expected_identity
    probabilities = [[a * a + b * b for a, b in row] for row in frame]

    def contrast(i, j):
        p = probabilities
        return p[i][j] - p[i][j + 1] - p[i + 1][j] + p[i + 1][j + 1]

    a, b, c, d = [contrast(i, j) for i in (0, 2) for j in (0, 2)]
    q = (c * c + d * d - a * a - b * b) / (2 * (a * b - c * d))
    assert -1 < q < 1
    phase_v = interval(q), sqrt_enclosure(interval(1 - q * q))
    numerator = add((interval(a), interval(0)), scale(b, phase_v))
    denominator = add((interval(c), interval(0)), scale(d, phase_v))
    phase_w = scale(
        -inverse(dot(denominator, denominator)), mul(conjugate(numerator), denominator)
    )
    unit = (interval(1), interval(0))
    frame = tuple(
        tuple(tuple(interval(x) for x in entry) for entry in row) for row in frame
    )
    w = diagonal((unit, scale(-1, unit), phase_w, scale(-1, phase_w)))
    v = product(
        product(frame, diagonal((unit, scale(-1, unit), phase_v, scale(-1, phase_v)))),
        adjoint(frame),
    )
    return diagonal((unit,) * 4), w, v


def complete_coordinates(matrix, pivot_rows, free_values):
    free = sorted(free_values)
    pivot_columns = [i for i in range(6) if i not in free]
    assert len(set(pivot_rows)) == len(pivot_columns) == len(pivot_rows)
    assert all(0 <= i < 6 for i in pivot_rows)
    subsystem = [[matrix[i][j] for j in pivot_columns] for i in pivot_rows]
    rhs = [-sum(matrix[i][j] * free_values[j] for j in free) for i in pivot_rows]
    results = dict(zip(pivot_columns, solve(subsystem, rhs))) | free_values
    return tuple(results[j] for j in range(6))


def plane_bivector(a, b):
    return tuple(tuple(y * u - x * v for u, v in zip(a, b)) for x, y in zip(a, b))


def squared_area(a, b):
    matrix = plane_bivector(a, b)
    return sum(matrix[i][j] * matrix[i][j] for i in range(6) for j in range(i))


def squared_score(rotations, w, a, b):
    pulls = [pull(rotation, w) for rotation in rotations]
    bivector = plane_bivector(pulls[a], pulls[b])
    output = [
        mv(rotation, mv(bivector, vector)) for rotation, vector in zip(rotations, pulls)
    ]
    summed = tuple(map(sum, zip(*output)))
    area = squared_area(pulls[a], pulls[b])
    assert area.lo > 0
    return dot(summed, summed) * inverse(dot(w, w) * area)


def compressed_discriminant(rotations, i, k, basis):
    """Bound the discriminant of the compressed third rotation at a pair node."""
    gram = [[dot(a, b) for b in basis] for a in basis]
    acted = [mv(rotations[k], pull(rotations[i], vector)) for vector in basis]
    form = [[dot(vector, image) for image in acted] for vector in basis]
    first, second = [solve(gram, column) for column in zip(*form)]
    difference = first[0] - second[1]
    return difference * difference + 4 * first[1] * second[0]


def check_nodes(gates, rotations, spin_lift, records):
    assert len(records) == len(NODES)
    discriminants = []
    for (i, j, sign), record in zip(NODES, records):
        k = 3 - i - j
        matrix = tuple(
            tuple(a + sign * b for a, b in zip(left, right))
            for left, right in zip(zip(*rotations[i]), zip(*rotations[j]))
        )
        assert len(record["cols"]) == 4
        first, second = sorted(set(range(6)) - set(record["cols"]))
        rows = record["rows"]
        # Antipodal spectra supply nullity at least two. The rank-four solve
        # therefore describes the whole fixed-axis kernel.
        w0 = complete_coordinates(
            matrix, rows, {first: interval(1), second: interval(0)}
        )
        w1 = complete_coordinates(
            matrix, rows, {first: interval(0), second: interval(1)}
        )
        tangent = compressed_discriminant(rotations, i, k, (w0, w1))
        assert tangent.hi < 0
        discriminants.append(tangent.hi)

        relative = product(adjoint(gates[i]), gates[j])
        part = record["component"]
        assert part in (0, 1)

        def missing(w):
            generator = bivector_spin(
                pull(rotations[i], w), pull(rotations[k], w), spin_lift
            )
            return trace(product(generator, relative))[part]

        a, c = missing(w1), missing(w0)
        b = missing(tuple(x + y for x, y in zip(w0, w1))) - a - c
        # The quadratic has no real root, including its projective point at
        # infinity. An all-parallel candidate would also be a root.
        assert not a.lo <= 0 <= a.hi
        assert (b * b - 4 * a * c).hi < 0

    return max(discriminants)


def check_interior(rotations, seed):
    fixed = seed["fixed"]
    rows = seed["rows"]
    (missing,) = set(range(6)) - set(rows)
    s = Q(seed["s"])
    lower, upper = map(Q, seed["t"])

    def solve_rows(t):
        matrix = tuple(
            tuple(a + t * b + s * c for a, b, c in zip(row0, row1, row2))
            for row0, row1, row2 in zip(*(zip(*r) for r in rotations))
        )
        w = complete_coordinates(matrix, rows, {fixed: interval(1)})
        return w, dot(matrix[missing], w)

    _, left = solve_rows(interval(lower))
    _, right = solve_rows(interval(upper))
    assert left.hi < 0 < right.lo or right.hi < 0 < left.lo
    w, _ = solve_rows(Interval(lower, upper))
    pulled = [pull(rotation, w) for rotation in rotations]
    assert all(squared_area(pulled[i], pulled[j]).lo > 0 for i, j in PAIRS)
    value = squared_score(rotations, w, 0, 2)
    assert value.hi < 1
    return value.hi


def verify_direction(gates, seed, name):
    hodge = hodge_basis()
    rotations = tuple(rotation(gate, hodge) for gate in gates)
    discriminant = check_nodes(gates, rotations, lift_map(hodge), seed["endpoints"])
    upper = check_interior(rotations, seed["interior"])
    displayed = ceil(discriminant * 10**8) / 10**8
    print(f"{name}: all six nodes elliptic, discriminants < {displayed:.8f}.")
    print("No orthogonality-preserving axis at any pair node.")
    print(f"Interior squared score < {ceil(upper * 10**8) / 10**8:.8f}.")


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    seed = json.loads((HERE / "pair_nodes_fixture.json").read_text())
    gates = chart_gates(seed)
    directions = seed["directions"]
    assert len(directions) == 2
    verify_direction(gates, directions[0], "Alice first")
    verify_direction(tuple(map(adjoint, gates)), directions[1], "Bob first")


if __name__ == "__main__":
    main()
