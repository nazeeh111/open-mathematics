"""Exact tests of the signed-plane construction, including both endpoint cases.

Only the Python standard library is needed.  All traces and characteristic
polynomials are over the rationals.  Each test uses a single pair T,S of real
exterior rotations.  The family of examples does not enter the proof.
"""

from fractions import Fraction as Q

from balanced_inputs import encodings
from check_directional import rotation
from check_imprimitive_graph import multiply, transpose
from check_node_traces import plus, trace


def prod(*matrices):
    a, *tail = matrices
    for b in tail:
        a = multiply(a, b)
    return a


def scale(c, a):
    return [[c * x for x in row] for row in a]


def diag(*entries):
    return [[Q(x if i == j else 0) for j in range(6)] for i, x in enumerate(entries)]


I = diag(1, 1, 1, 1, 1, 1)
ZERO = scale(0, I)


def rotate(i, j, u, s):
    assert u * u + s * s == 1
    a = [row[:] for row in I]
    a[i][i] = a[j][j] = Q(u)
    a[j][i], a[i][j] = Q(s), -Q(s)
    return a


def data(x):
    assert prod(x, transpose(x)) == I
    u = trace(x) / 2
    assert abs(u) < 1
    b = plus(x, transpose(x), -1)
    p = scale(-1 / (4 * (1 - u * u)), prod(b, b))
    assert trace(p) == 2 and prod(p, p) == p
    assert prod(x, p) == plus(scale(u, p), b, Q(1, 2))
    return u, b, p


def check(t, s):
    r = prod(s, transpose(t))
    u, a, pg = data(t)
    v, b, ph = data(s)
    w, c, pk = data(r)

    # det(X) multiplied by 4 s_H s_K, with positive s_H,s_K.
    def det_x(x):
        return -trace(prod(b, x, c, transpose(x))) / 2

    delta = (det_x(plus(I, a)) - det_x(I) - det_x(a)) ** 2 - 4 * det_x(I) * det_x(a)
    assert delta < 0  # no nontrivial singular pencil member
    sign = 1 if det_x(I) < 0 else -1
    e = scale(Q(1, 2), plus(plus(I, pg, -1), prod(t, plus(I, pg, -1)), sign))
    assert prod(t, e) == scale(sign, e) and prod(e, e) == e and trace(e) == 2
    d = plus(scale(Q(sign, 2), I), a, 1 / (4 * (1 - sign * u)))
    assert prod(plus(scale(sign, I), t, -1), d) == plus(I, e, -1)
    assert sign * det_x(d) < 0
    f = prod(ph, d, pk)
    m = prod(e, transpose(s), e)
    ah = -sign * trace(prod(b, d)) / 2 - v
    ak = sign * trace(prod(c, d)) / 2 - w
    # These are (2 s_H) alpha(M) and (2 s_K) beta(M) on the signed plane.
    left = plus(m, e, ah)
    right = plus(scale(sign, m), e, ak)
    assert prod(f, c, e) == scale(-1, prod(ph, left))
    assert prod(transpose(f), b, e) == scale(-1, prod(pk, right))
    assert prod(left, right) == scale(-det_x(d), e)
    # Compare the monic polynomials by their coefficients.
    tr = trace(m)
    det = (tr * tr - trace(prod(m, m))) / 2
    assert ah + sign * ak == -tr and sign * (ah * ak + det_x(d)) == det
    assert tr * tr - 4 * det > 0
    endpoints = [x for x in (-1, 1) if x * x - tr * x + det == 0]
    return sign, prod(e, b, e) == ZERO, endpoints


def singular(sine, cosine, hinge):
    # Each diagonal matrix has two negative entries. Both rotations and
    # their relative have determinant one.
    t = prod(rotate(0, 1, 0, 1), diag(1, 1, 1, 1, -1, -1))
    change = prod(rotate(0, 2, cosine, sine), rotate(2, 3, *hinge))
    s = prod(
        change,
        rotate(0, 1, Q(3, 5), Q(4, 5)),
        diag(1, 1, 1, -1, 1, -1),
        transpose(change),
    )
    return t, s


def check_signs(t, s, zero_skew, endpoints):
    # Rephasing W by i reverses T and R in the real exterior square.
    # The chosen signed plane and its compression stay the same.
    assert check(t, s) == (1, zero_skew, endpoints)
    assert check(scale(-1, t), s) == (-1, zero_skew, endpoints)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    gates = encodings((2, 3, 4, 1, 2, 3, Q(-3, 2), 2, -3))
    base, *others = [rotation(g) for g in gates]
    t, s = (prod(transpose(base), x) for x in others)
    check_signs(t, s, False, [])
    print("Nonzero skew compression: transfer and characteristic polynomial verified.")
    for sine, cosine, hinge, endpoints in (
        (0, 1, (1, 0), [-1, 1]),
        (Q(5, 13), Q(12, 13), (1, 0), [-1]),
        (Q(5, 13), Q(12, 13), (Q(4, 5), Q(3, 5)), []),
    ):
        check_signs(*singular(sine, cosine, hinge), True, endpoints)
        print("Zero skew compression, both signs verified, endpoint eigenvalues", endpoints)
