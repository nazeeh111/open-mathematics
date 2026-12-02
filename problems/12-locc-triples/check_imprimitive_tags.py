"""Exact two-message Bell-tag construction on the rational imprimitive fixture."""

from fractions import Fraction as Q
from itertools import combinations
from math import floor
from pathlib import Path
from runpy import run_path
import sys

HERE = Path(__file__).resolve().parent
CHART = HERE / "feedback-chart"
sys.path.insert(0, str(CHART))
sys.path.insert(0, str(CHART / "projective-continuation"))

from check_continuation import PAULIS, inverse, product, trace
from check_joint import Interval, interval
from instance import adjoint, conjugate, scale


def representation(entries, denominator):
    a, b, c, d = [interval(Q(x, denominator)) for x in entries]
    return (((a, b), (c, d)), ((-c, d), (a, -b)))


def combine(coefficients, matrices):
    return tuple(
        tuple(
            tuple(
                sum(
                    coef * matrix[i][j][k]
                    for coef, matrix in zip(coefficients, matrices)
                )
                for k in range(2)
            )
            for j in range(2)
        )
        for i in range(2)
    )


def align_blocks(b, c, d, t):
    """Compute the unnormalized spin vectors for the three conditional tags."""
    unit = interval(1)
    zero = (interval(0), interval(0))
    reciprocal = inverse(unit + t * t)
    forward = ((unit - t * t) * reciprocal, 2 * t * reciprocal)
    h = ((forward, zero), (zero, conjugate(forward)))
    ch = product(c, h)
    overlap = product(adjoint(ch), product(adjoint(h), d))
    pauli = PAULIS[1:]
    axis = [trace(product(sigma, overlap))[1] * Q(1, 2) for sigma in pauli]
    bloch = combine(axis, pauli)
    result = []
    for gate in (PAULIS[0], b, ch):
        rotated = product(product(gate, bloch), adjoint(gate))
        result.append([trace(product(sigma, rotated))[0] * Q(1, 2) for sigma in pauli])
    return tuple(zip(*result))


def cross(a, b):
    return tuple(
        a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3]
        for i in range(3)
    )


def determinant(rows):
    return sum(coef * value for coef, value in zip(rows[0], cross(rows[1], rows[2])))


def verify(gates, bracket, name):
    lower, upper = [Q(x) for x in bracket]
    at_lower, at_upper = [
        determinant(align_blocks(*gates, interval(x))) for x in (lower, upper)
    ]
    assert at_lower.hi < 0 < at_upper.lo or at_upper.hi < 0 < at_lower.lo
    rows = align_blocks(*gates, Interval(lower, upper))
    for i, j in combinations(range(3), 2):
        kernel = cross(rows[i], rows[j])
        if all(entry.lo > 0 for entry in kernel):
            break
        if all(entry.hi < 0 for entry in kernel):
            kernel = tuple(-entry for entry in kernel)
            break
    else:
        raise ArithmeticError("No certified positive cofactor vector.")
    weights = [entry * inverse(sum(kernel)) for entry in kernel]
    minimum = floor(min(weight.lo for weight in weights) * 10**5) / 10**5
    print(
        f"{name}: continuous determinant root and strictly positive exclusion weights > {minimum:.5f}."
    )


def check_equator(b, c, d):
    # All Bloch vectors carry the same omitted factor 1/sqrt(5).
    u = combine([interval(k) for k in (1, 2, 0)], PAULIS[1:])
    v = combine([interval(k) for k in (-2, 1, 0)], PAULIS[1:])
    def rotate(gate, axis):
        return product(product(gate, axis), adjoint(gate))
    for weights, axes in [
        ((39, 25, 40), (u, rotate(b, u), rotate(c, v))),
        ((7, 25, 24), (v, rotate(b, v), rotate(d, u))),
    ]:
        result = combine(weights, axes)
        assert all(x.lo == x.hi == 0 for row in result for entry in row for x in entry)
    print("Exact equatorial branch weights (39,25,40)/104 and (7,25,24)/56.")


def check_line_obstructions(blocks):
    spin = run_path(str(HERE / "spin-fixture.py"))
    b, c, d = blocks
    zero = spin["ZERO"]
    negate = spin["quaternion_negate"]
    adj = spin["quaternion_matrix_adjoint"]
    w = ((b, zero), (zero, negate(b)))
    for sign, bottom in (("standard", d), ("twisted", negate(d))):
        v = ((zero, c), (bottom, zero))
        spin["verify_direction"](w, v, f"{sign}, Alice starts")
        spin["verify_direction"](adj(w), adj(v), f"{sign}, Bob starts")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires assertions.")
    data = (((3, 4, 0, 0), 5), ((-2, 1, 0, 2), 3), ((0, 2, -1, 2), 3))
    blocks = [tuple(Q(t, den) for t in row) for row, den in data]
    assert all(sum(t*t for t in block) == 1 for block in blocks)
    check_line_obstructions(blocks)
    b, c, d = [representation(row, den) for row, den in data]
    check_equator(b, c, d)
    verify((b, c, d), ("-0.30148590", "-0.30148588"), "Alice first")
    verify(
        (adjoint(b), adjoint(d), adjoint(c)),
        ("-0.26811462", "-0.26811460"),
        "Bob first",
    )
