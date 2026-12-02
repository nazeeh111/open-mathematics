"""Verify the canonical spin fiber's constant-split score by quaternion arithmetic."""

from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path


PROBLEM = Path(__file__).resolve().parent
fixture = run_path(str(PROBLEM / "spin-fixture.py"))
multiply = fixture["quaternion_matrix_product"]
adjoint = fixture["quaternion_matrix_adjoint"]
scale = fixture["quaternion_matrix_scale"]
add = fixture["quaternion_add"]
ZERO = fixture["ZERO"]
trace = fixture["real_quaternion_trace"]
IDENTITY = fixture["IDENTITY"]


def sum_quaternions(values):
    result = ZERO
    for value in values:
        result = add(result, value)
    return result


def plus(*matrices):
    return tuple(
        tuple(sum_quaternions(entries) for entries in zip(*rows))
        for rows in zip(*matrices)
    )


def inner(left, right):
    return trace(multiply(left, right)) / 2


def conjugate(gate, matrix):
    return multiply(multiply(gate, matrix), adjoint(gate))


def verify(w, v, expected, name):
    # E and O are the unnormalized diagonal and off-diagonal parts at the
    # canonical fixture. Their squared norms give the normalization factors.
    even = ((v[0][0], ZERO), (ZERO, v[1][1]))
    odd = ((ZERO, v[0][1]), (v[1][0], ZERO))
    e, o = Q(25, 338), Q(313, 338)
    assert multiply(w, adjoint(w)) == IDENTITY
    assert multiply(adjoint(even), even) == scale(e, IDENTITY)
    assert multiply(adjoint(odd), odd) == scale(o, IDENTITY)
    assert plus(multiply(adjoint(even), odd), multiply(adjoint(odd), even)) == scale(
        0, IDENTITY
    )
    assert adjoint(even) == scale(-1, even)
    assert all(
        trace(matrix) == 0
        for matrix in (
            w,
            even,
            odd,
            multiply(adjoint(w), even),
            multiply(adjoint(w), odd),
        )
    )

    f = scale(Q(1, 2), plus(odd, adjoint(odd)))
    norm = inner(f, f)
    assert norm > 0 and trace(f) == 0
    assert multiply(f, f) == scale(norm, IDENTITY)
    assert multiply(f, even) == multiply(even, f)
    assert multiply(f, odd) == multiply(odd, f)
    inverse_pull = conjugate(adjoint(w), f)
    forward_pull = conjugate(w, f)
    cosine = inner(f, inverse_pull) / norm
    assert cosine == -Q(7873, 9025)
    denominator = norm * (1 - cosine**2)
    assert denominator > 0

    constant = plus(inverse_pull, scale(-1, forward_pull), scale(-cosine, f))
    even_pull = scale(1 / e, conjugate(even, inverse_pull))
    odd_pull = scale(1 / o, conjugate(odd, inverse_pull))
    m0 = plus(constant, odd_pull)
    m1 = plus(even_pull, scale(-1, odd_pull))
    m2 = plus(
        multiply(multiply(even, inverse_pull), adjoint(odd)),
        multiply(multiply(odd, inverse_pull), adjoint(even)),
    )

    # For x=t², numerator matrix M(t) = m0 + x m1
    # + t sqrt(1-x) m2 / sqrt(eo). Terms proportional to the radical vanish.
    assert inner(m0, m2) == inner(m1, m2) == 0
    m2_norm = inner(m2, m2) / (e * o)
    margin = (
        denominator - inner(m0, m0),
        -2 * inner(m0, m1) - m2_norm,
        -inner(m1, m1) + m2_norm,
    )
    assert margin == (expected * denominator, -expected * denominator, Q(0))
    # Multiply the three unit support directions by the same denominator.
    n0 = plus(inverse_pull, scale(-cosine, f))
    n1 = plus(scale(cosine, f), scale(-1, forward_pull))
    n2_cross = plus(multiply(multiply(even, n0), adjoint(odd)),
                    multiply(multiply(odd, n0), adjoint(even)))
    assert inner(n0, n2_cross) == inner(n1, n2_cross) == 0
    for endpoint, norm_sq in ((even, e), (odd, o)):
        ab = inner(n0, n1) / denominator
        ac = inner(n0, conjugate(endpoint, n0)) / (denominator * norm_sq)
        bc = inner(n1, conjugate(endpoint, n0)) / (denominator * norm_sq)
        assert 1 - ab**2 > 0 and 1 + 2*ab*ac*bc - ab**2 - ac**2 - bc**2 > 0

    # Ordinary quaternionic lines: W forces a zero diagonal, and the other
    # two constraints on the four off-diagonal coordinates depend only on O.
    gamma = fixture["GAMMA"][1:]
    rows = [[trace(multiply(x, u)) for x in gamma]
            for u in (odd, multiply(adjoint(w), odd))]
    basis = fixture["rational_null_space"](rows)
    assert len(basis) == 2
    dirs = [plus(*(scale(v, x) for v, x in zip(row, gamma))) for row in basis]
    fixed = [plus(y, conjugate(w, y)) for y in dirs]
    for z in fixed:
        for y in dirs:
            cross = plus(multiply(multiply(even, y), adjoint(odd)),
                         multiply(multiply(odd, y), adjoint(even)))
            assert inner(z, cross) == 0
    def excess(endpoint, norm_sq):
        vals = [scale(1/norm_sq, conjugate(endpoint, y)) for y in dirs]
        return [[inner(z, zz) + inner(z, vv) + inner(zz, v)
                 for zz, vv in zip(fixed, vals)] for z, v in zip(fixed, vals)]
    def det(a):
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    a, end = excess(odd, o), excess(even, e)
    b = [[v-u for u,v in zip(x,y)] for x,y in zip(a,end)]
    coeff = [det(a), det(end)-det(a)-det(b), det(b)]
    exact = [8900733614686546400, 12714549086441349360, -25327238428240207209]
    assert coeff[0] > 0 and sum(exact) < 0 and a[0][0] > 0 and end[0][0] > 0
    assert all(v*exact[0] == coeff[0]*k for v,k in zip(coeff,exact))
    print(f"{name}: exact squared score = 1 - ({expected}) (1 - t²).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires assertions.")
    _, w, v = fixture["fixture_encodings"]()
    def top_complex_norm(q):
        return q[0]**2 + q[1]**2
    diag_weight = sum(top_complex_norm(v[i][i]) for i in (0,1)) / Q(25,338)
    odd_weight = sum(top_complex_norm(v[i][1-i]) for i in (0,1)) / Q(313,338)
    assert diag_weight == 1 and odd_weight == Q(194425,112993)
    assert top_complex_norm(v[0][1]) != top_complex_norm(v[1][0])
    verify(w, v, Q(7560, 22223), "Alice first")
    verify(adjoint(w), adjoint(v), Q(81720, 155561), "Bob first")
