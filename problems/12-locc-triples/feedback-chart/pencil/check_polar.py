"""Certify a strict subcritical critical point of the elliptic pencil projection."""

from fractions import Fraction as Q
from math import ceil
import json

from check_endpoint import dot, hodge_basis, mv, pull, rotation
from check_joint import (
    contraction_bound,
    displacement_bound,
    interval,
    preconditioner,
)
from check_pair_nodes import HERE, PAIRS, chart_gates, squared_area, squared_score
from check_continuation import solve


CENTER = (Q("-0.98566813477689"), Q("0.20789836262899"))
RADIUS = Q(1, 10**8)
PIVOT = 3
COLUMNS = (0, 1, 2, 4, 5)
FORWARD_ROWS = (4, 5, 0, 1, 2)
REVERSE_ROWS = (4, 5, 0, 2, 1)


def add_vectors(*vectors):
    return tuple(map(sum, zip(*vectors)))


def weighted_matrices(*terms):
    return tuple(
        tuple(sum(weight * matrix[i][j] for weight, matrix in terms) for j in range(6))
        for i in range(6)
    )


def pencil(rotations, s, t):
    """Return the transposed pencil for the chart p=(1,1+t*s,s)."""
    a, b, c = [tuple(zip(*r)) for r in rotations]
    return weighted_matrices((1, a), (1 + t * s, b), (s, c))


def pinned_solve(matrix, rows, rhs, fixed):
    """Solve the five selected equations with the sixth coordinate pinned."""
    pivot = [[matrix[i][j] for j in COLUMNS] for i in rows]
    target = [rhs[i] - fixed * matrix[i][PIVOT] for i in rows]
    solution = dict(zip(COLUMNS, solve(pivot, target))) | {PIVOT: fixed}
    return tuple(solution[j] for j in range(6))


def schur_derivatives(rotations, s, t):
    """Return (f,f_s), its Jacobian, and the pinned left-axis candidate."""
    matrix = pencil(rotations, s, t)
    rows = FORWARD_ROWS
    (missing,) = set(range(6)) - set(rows)
    _, rt1, rt2 = [tuple(zip(*r)) for r in rotations]
    m_s = weighted_matrices((t, rt1), (1, rt2))
    m_t = weighted_matrices((s, rt1))
    w = pinned_solve(matrix, rows, (interval(0),) * 6, interval(1))

    def respond(source):
        motion = pinned_solve(matrix, rows, tuple(-x for x in source), interval(0))
        residue = source[missing] + dot(matrix[missing], motion)
        return motion, residue

    w_s, f_s = respond(mv(m_s, w))
    w_t, f_t = respond(mv(m_t, w))
    _, f_ss = respond(tuple(2 * x for x in mv(m_s, w_s)))
    _, f_st = respond(add_vectors(mv(rt1, w), mv(m_s, w_t), mv(m_t, w_s)))
    f = dot(matrix[missing], w)
    return (f, f_s), ((f_s, f_t), (f_ss, f_st)), w


def certify_root(rotations):
    box = tuple(interval(center, RADIUS) for center in CENTER)
    residual, _, _ = schur_derivatives(rotations, *map(interval, CENTER))
    _, jacobian, w = schur_derivatives(rotations, *box)
    scale = 10**14
    inverse = preconditioner(jacobian, scale)
    contraction = contraction_bound(inverse, scale, jacobian)
    displacement = displacement_bound(inverse, scale, residual)
    assert contraction < 1
    assert displacement + contraction * RADIUS < RADIUS

    # The nonzero f_t gives a smooth graph t=t(s). At the root f_s=0
    # and f_ss,f_t are positive, so t''=-f_ss/f_t is negative.
    f_t = jacobian[0][1]
    f_ss = jacobian[1][0]
    assert f_t.lo > 0 and f_ss.lo > 0
    assert box[0].hi < 0
    return box, w


def certified_score(rotations, w):
    pulled = [pull(rotation, w) for rotation in rotations]
    assert all(squared_area(pulled[i], pulled[j]).lo > 0 for i, j in PAIRS)
    score = squared_score(rotations, w, 0, 1)
    assert score.hi < 1
    return ceil(score.hi * 10**8) / 10**8


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    seed = json.loads((HERE / "pair_nodes_fixture.json").read_text())
    gates = chart_gates(seed)
    hodge = hodge_basis()
    rotations = tuple(rotation(gate, hodge) for gate in gates)
    box, forward_axis = certify_root(rotations)
    forward_score = certified_score(rotations, forward_axis)

    # Swapping parties replaces the gates by their adjoints after conjugating
    # matrix descriptions. The determinants agree, hence the root is shared.
    reverse = tuple(tuple(zip(*rotation)) for rotation in rotations)
    reverse_matrix = pencil(reverse, *box)
    reverse_axis = pinned_solve(
        reverse_matrix, REVERSE_ROWS, (interval(0),) * 6, interval(1)
    )
    reverse_score = certified_score(reverse, reverse_axis)
    print("Certified a regular strict local maximum of the projection t=(p1-p0)/p2.")
    print(f"Alice-first squared score < {forward_score:.8f}.")
    print(f"Bob-first squared score < {reverse_score:.8f}.")


if __name__ == "__main__":
    main()
