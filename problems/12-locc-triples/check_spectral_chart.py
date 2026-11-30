"""Exact dense spectral-chart fixture with one rational quadratic field."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product


def transpose(a):
    return tuple(zip(*a))


def mul(a, b, zero):
    return tuple(tuple(sum((x * y for x, y in zip(row, col)), zero)
                       for col in transpose(b)) for row in a)


def householder(vector):
    squared_norm = sum(x*x for x in vector)
    return tuple(tuple(Q(i == j) - Q(2*x*y, squared_norm)
                       for j, y in enumerate(vector)) for i, x in enumerate(vector))


def contrast(r, i, j):
    return r[i][j]**2 - r[i][j+1]**2 - r[i+1][j]**2 + r[i+1][j+1]**2


# The rational root obtained from the fixture contrasts.
Q_REAL = Q(-691, 735)
ROOT_SQUARED = Q_REAL**2 - 1


@dataclass(frozen=True)
class Quadratic:
    """a + b sqrt(q² - 1), with the square root of positive imaginary part."""
    a: Q = Q(0)
    b: Q = Q(0)

    def __add__(self, other):
        return Quadratic(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Quadratic(-self.a, -self.b)

    def __mul__(self, other):
        return Quadratic(self.a*other.a + ROOT_SQUARED*self.b*other.b,
                         self.a*other.b + self.b*other.a)

    def conjugate(self):
        return Quadratic(self.a, -self.b)

    def inverse(self):
        norm = (self * self.conjugate()).a
        return Quadratic(self.a / norm, -self.b / norm)


def diagonal(values):
    return tuple(tuple(x if i == j else Quadratic() for j in range(len(values)))
                 for i, x in enumerate(values))


def adjoint(a):
    return tuple(tuple(x.conjugate() for x in row) for row in transpose(a))


def trace(a):
    return sum((row[i] for i, row in enumerate(a)), Quadratic())


def check_common_lines(w):
    """A noncommuting example with the two common lines forced by rigidity."""
    zero, one = Quadratic(), Quadratic(Q(1))
    c, s = Quadratic(Q(3, 5)), Quadratic(Q(4, 5))
    cc, ss = c*c, s*s
    w_bar = w.conjugate()
    numerator = one + cc + ss*w_bar
    denominator = ss + (one + cc)*w_bar
    t = -numerator * denominator.inverse()
    assert t * t.conjugate() == one
    assert len({one, -one, t, -t}) == 4
    basis = ((one, zero, zero, zero), (zero, c, zero, -s),
             (zero, zero, one, zero), (zero, s, zero, c))
    u = diagonal((one, -one, w, -w))
    v = mul(mul(basis, diagonal((one, -one, t, -t)), zero), adjoint(basis), zero)
    identity = diagonal((one,) * 4)
    assert mul(adjoint(v), v, zero) == identity
    assert trace(u) == trace(v) == trace(mul(adjoint(u), v, zero)) == zero
    assert mul(u, v, zero) != mul(v, u, zero)
    common_lines = [i for i in range(4) if all(v[j][i] == zero
                                                for j in range(4) if j != i)]
    assert common_lines == [0, 2]


def main():
    r = mul(householder((1, 2, 3, 4)), householder((1, 2, -1, 1)), Q(0))
    id4 = tuple(tuple(Q(i == j) for j in range(4)) for i in range(4))
    assert mul(r, transpose(r), Q(0)) == id4
    assert all(x for row in r for x in row)
    a, b, c, d = (contrast(r, i, j) for i, j in product((0, 2), repeat=2))
    assert (a, b, c, d) == (Q(19, 147), Q(43, 75), Q(-11, 21), Q(-1433, 1575))
    delta_plus = (a + b)**2 - (c + d)**2
    delta_minus = (a - b)**2 - (c - d)**2
    assert delta_plus * delta_minus < 0 and a*b != c*d
    q = (c*c + d*d - a*a - b*b) / (2 * (a*b - c*d))
    assert q == Q_REAL and -1 < q < 1

    zero, one = Quadratic(), Quadratic(Q(1))
    t = Quadratic(q, Q(1))
    numerator = Quadratic(a) + Quadratic(b)*t
    denominator = Quadratic(c) + Quadratic(d)*t
    assert denominator != zero
    w_bar = -numerator * denominator.inverse()
    w = w_bar.conjugate()
    assert numerator + w_bar*denominator == zero
    assert w * w_bar == t * t.conjugate() == one
    assert len({one, -one, w, -w}) == len({one, -one, t, -t}) == 4

    r_quad = tuple(tuple(Quadratic(x) for x in row) for row in r)
    u = diagonal((one, -one, w, -w))
    v = mul(mul(r_quad, diagonal((one, -one, t, -t)), zero), adjoint(r_quad), zero)
    identity = diagonal((one,) * 4)
    assert mul(adjoint(u), u, zero) == mul(adjoint(v), v, zero) == identity
    assert trace(u) == trace(v) == trace(mul(adjoint(u), v, zero)) == zero
    # Both spectra are simple. A common invariant subspace would be spanned
    # by a subset of each eigenbasis. Density of R excludes a proper subset.
    check_common_lines(t)
    print(f"Verified a dense irreducible chart triple with q = {q} and a separate two-common-line triple.")


if __name__ == "__main__":
    main()
