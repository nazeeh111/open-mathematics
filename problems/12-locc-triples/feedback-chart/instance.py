"""Exact Cayley chart point and rational enclosures, with no external dependencies."""
from fractions import Fraction as Q
from math import isqrt


K_SCALE = 10**8
K_DIAGONAL = (158466509, 459279353, 581489868, 411096647)
K_UPPER = {
    (0, 1): (26797760, -181981770), (0, 2): (-98296247, 267210438),
    (0, 3): (193782048, 133017744), (1, 2): (316612916, -302663260),
    (1, 3): (-517617688, 27783793), (2, 3): (250420673, -347659058),
}
ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(k, a):
    return k * a[0], k * a[1]


def conjugate(a):
    return a[0], -a[1]


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def norm_squared(a):
    return a[0]**2 + a[1]**2


def matrix_product(a, b, addition=add, multiplication=mul, zero=ZERO):
    def dot(row, col):
        value = zero
        for x, y in zip(row, col):
            value = addition(value, multiplication(x, y))
        return value
    return tuple(tuple(dot(row, col) for col in zip(*b)) for row in a)


def adjoint(a, conjugation=conjugate):
    return tuple(tuple(conjugation(v) for v in col) for col in zip(*a))


def inverse(matrix):
    n = len(matrix)
    rows = [list(row) + [ONE if i == j else ZERO for j in range(n)]
            for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = next(i for i in range(col, n) if rows[i][col] != ZERO)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        leading = rows[col][col]
        reciprocal = scale(1 / norm_squared(leading), conjugate(leading))
        rows[col] = [mul(reciprocal, a) for a in rows[col]]
        for i, row in enumerate(rows):
            if i != col and row[col] != ZERO:
                factor = scale(-1, row[col])
                rows[i] = [add(a, mul(factor, b)) for a, b in zip(row, rows[col])]
    return tuple(tuple(row[n:]) for row in rows)


def cayley():
    def entry(i, j):
        if i == j:
            return Q(0), Q(K_DIAGONAL[i], K_SCALE)
        if i < j:
            return tuple(Q(value, K_SCALE) for value in K_UPPER[i, j])
        return scale(-1, conjugate(entry(j, i)))
    k = tuple(tuple(entry(i, j) for j in range(4)) for i in range(4))
    assert adjoint(k) == tuple(tuple(scale(-1, a) for a in row) for row in k)
    identity = tuple(tuple(ONE if i == j else ZERO for j in range(4)) for i in range(4))
    plus = tuple(tuple(add(a, b) for a, b in zip(row, k[i])) for i, row in enumerate(identity))
    minus = tuple(tuple(add(a, scale(-1, b)) for a, b in zip(row, k[i]))
                  for i, row in enumerate(identity))
    r = matrix_product(minus, inverse(plus))
    assert matrix_product(r, adjoint(r)) == identity and all(v != ZERO for row in r for v in row)
    return r, identity


def sqrt_bounds(radicand):
    denominator = 10**24
    scaled_squared = radicand * denominator**2
    floor = isqrt(scaled_squared.numerator // scaled_squared.denominator)
    lower, upper = Q(floor, denominator), Q(floor+1, denominator)
    assert lower**2 <= radicand < upper**2
    return lower, upper


def exact_encodings():
    """Return (I,U,V) as a+b*s, where a,b are Gaussian rationals and s²=q²−1."""
    r, identity = cayley()
    contrast = lambda i, j: (norm_squared(r[i][j]) - norm_squared(r[i+1][j])
                             - norm_squared(r[i][j+1]) + norm_squared(r[i+1][j+1]))
    a, b, c, d = (contrast(i, j) for i in (0, 2) for j in (0, 2))
    assert ((a+b)**2 - (c+d)**2) * ((a-b)**2 - (c-d)**2) < 0
    q = (c*c + d*d - a*a - b*b) / (2*(a*b-c*d))
    assert -1 < q < 1
    # The quadratic basis 1,s is independent over the Gaussian rationals.
    radicand = 1 - q*q
    assert (isqrt(radicand.numerator)**2 != radicand.numerator
            or isqrt(radicand.denominator)**2 != radicand.denominator)

    def lift(value):
        return value, ZERO

    def plus(x, y):
        return add(x[0], y[0]), add(x[1], y[1])

    def times(x, y):
        return (add(mul(x[0], y[0]), scale(q*q-1, mul(x[1], y[1]))),
                add(mul(x[0], y[1]), mul(x[1], y[0])))

    def star(x):
        return conjugate(x[0]), scale(-1, conjugate(x[1]))

    def diagonal(values):
        return tuple(tuple(values[i] if i == j else lift(ZERO) for j in range(4))
                     for i in range(4))

    t = (q, Q(0)), ONE
    numerator = (a+b*q, Q(0)), (b, Q(0))
    denominator = (c+d*q, Q(0)), (d, Q(0))
    den_norm = times(denominator, star(denominator))
    assert den_norm[0][0] > 0 and den_norm[0][1] == 0 and den_norm[1] == ZERO
    denominator_inverse = times(star(denominator), lift((1 / den_norm[0][0], Q(0))))
    w = star(times(lift(scale(-1, ONE)), times(numerator, denominator_inverse)))
    assert times(w, star(w)) == times(t, star(t)) == lift(ONE)
    assert t[1] != ZERO and w[1] != ZERO

    def neg(x):
        return scale(-1, x[0]), scale(-1, x[1])

    def multiply(x, y):
        return matrix_product(x, y, plus, times, lift(ZERO))

    u = diagonal((lift(ONE), lift(scale(-1, ONE)), w, neg(w)))
    lifted_r = tuple(tuple(lift(x) for x in row) for row in r)
    v = multiply(multiply(lifted_r, diagonal((lift(ONE), lift(scale(-1, ONE)), t, neg(t)))),
                 adjoint(lifted_r, star))
    id4 = tuple(tuple(lift(x) for x in row) for row in identity)
    enc = (id4, u, v)
    assert all(multiply(m, adjoint(m, star)) == id4 for m in enc)
    def trace(mat):
        return plus(plus(mat[0][0], mat[1][1]), plus(mat[2][2], mat[3][3]))

    for i, j in ((0, 1), (0, 2), (1, 2)):
        assert trace(multiply(adjoint(enc[i], star), enc[j])) == lift(ZERO)

    # For a traceless 4x4 unitary, the characteristic polynomial is even:
    # its cubic coefficient vanishes and its linear coefficient is the
    # conjugate of the cubic coefficient times its determinant. For U*V,
    # check that the quadratic in lambda^2 has distinct roots using the
    # discriminant tr((U*V)^4)-tr((U*V)^2)^2/4 from Newton's identities.
    relative = multiply(adjoint(u, star), v)
    relative_squared = multiply(relative, relative)
    trace_second = trace(relative_squared)
    trace_fourth = trace(multiply(relative_squared, relative_squared))
    discriminant = plus(trace_fourth, times(lift((-Q(1, 4), Q(0))),
                                         times(trace_second, trace_second)))
    assert discriminant != lift(ZERO)
    # Unitarity excludes a zero root. Thus every relative spectrum is simple.
    # U and V have the standard basis and R's columns as their eigenbases.
    # Since R is dense, they share no nontrivial invariant subspace.

    # A common product-unitary representation would make this commutator
    # a tensor product of two qubit commutators, up to common conjugation.
    # Each qubit commutator is unitary with determinant one, so its two
    # eigenvalues are conjugates and its trace is real. Their tensor
    # product has real trace as well.
    commutator = multiply(multiply(multiply(u, v), adjoint(u, star)), adjoint(v, star))
    constant, coefficient = trace(commutator)
    lower, upper = sqrt_bounds(radicand)
    imag_enclosure = sorted(constant[1] + coefficient[0]*endpoint for endpoint in (lower, upper))
    assert Q(42, 100) < imag_enclosure[0] <= imag_enclosure[1] < Q(43, 100)
    return enc, q


def encodings():
    """Return rational center matrices (I,U,V) and a uniform entry error."""
    exact, q = exact_encodings()
    lower, upper = sqrt_bounds(1 - q*q)
    midpoint = (lower + upper) / 2
    # Each entry is a + b i sqrt(1-q²). Round only the enclosure midpoint.
    rounded = []
    error = Q(0)
    for matrix in exact:
        rows = []
        for row in matrix:
            entries = []
            for a, b in row:
                re = a[0] - b[1] * midpoint
                im = a[1] + b[0] * midpoint
                approx = tuple(Q(round(value * 10**18), 10**18) for value in (re, im))
                error = max(error, abs(re-approx[0]) + abs(b[1])*(upper-lower)/2,
                            abs(im-approx[1]) + abs(b[0])*(upper-lower)/2)
                entries.append(approx)
            rows.append(tuple(entries))
        rounded.append(tuple(rows))
    assert error <= Q(1, 10**15)
    return tuple(rounded), error


if __name__ == "__main__":
    encodings()
    print("Verified the exact Cayley construction and rational encoding enclosures.")
    print("The imaginary part of the commutator trace lies strictly between 0.42 and 0.43.")
