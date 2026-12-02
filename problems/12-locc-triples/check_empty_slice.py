"""Exact strict-chart fixture with no singularity at p=(1,t,1/2)."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


Q_REAL = Q(-103673, 145095)
RADICAND = 1 - Q_REAL**2


def sign(x):
    return (x > 0) - (x < 0)


@dataclass(frozen=True)
class Real:
    """a + b sqrt(radical), with the positive square root."""
    a: Q = Q(0)
    b: Q = Q(0)

    radical: Q = RADICAND

    def __post_init__(self):
        if not self.b and self.radical != RADICAND:
            object.__setattr__(self, "radical", RADICAND)

    def common_field(self, other):
        if self.b and other.b and self.radical != other.radical:
            raise ValueError("incompatible quadratic extensions")
        return self.radical if self.b else other.radical

    def __add__(self, other):
        return Real(self.a + other.a, self.b + other.b, self.common_field(other))

    def __neg__(self):
        return Real(-self.a, -self.b, self.radical)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        radical = self.common_field(other)
        return Real(self.a * other.a + radical * self.b * other.b,
                    self.a * other.b + self.b * other.a, radical)

    def __truediv__(self, other):
        norm = other.a**2 - other.radical * other.b**2
        return self * Real(other.a / norm, -other.b / norm, other.radical)

    def sign(self):
        a, b = sign(self.a), sign(self.b)
        if a * b >= 0:
            return a or b
        return a * sign(self.a**2 - self.radical * self.b**2)


@dataclass(frozen=True)
class Complex:
    re: Real = Real()
    im: Real = Real()

    def __add__(self, other):
        return Complex(self.re + other.re, self.im + other.im)

    def __neg__(self):
        return Complex(-self.re, -self.im)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        return Complex(self.re * other.re - self.im * other.im,
                       self.re * other.im + self.im * other.re)

    def adjoint(self):
        return Complex(self.re, -self.im)

    def inverse(self):
        norm = self.re * self.re + self.im * self.im
        return Complex(self.re / norm, -self.im / norm)


def rc(x):
    return Complex(Real(Q(x)))


def matmul(a, b):
    zero = type(a[0][0])()
    return tuple(tuple(sum((x * y for x, y in zip(row, col)), zero)
                       for col in zip(*b)) for row in a)


def diagonal(values):
    zero = type(values[0])()
    return tuple(tuple(x if i == j else zero for j in range(len(values)))
                 for i, x in enumerate(values))


def adjoint(a):
    return tuple(tuple(x.adjoint() for x in col) for col in zip(*a))


def householder(v):
    norm = sum(x*x for x in v)
    return tuple(tuple(Q(i == j) - Q(2*x*y, norm) for j, y in enumerate(v))
                 for i, x in enumerate(v))


def special_chart():
    r = matmul(householder((-2, -3, 0, 2)), householder((3, -2, -2, 3)))
    return frame_chart(r, Q_REAL, -1)


def frame_chart(r, q, exterior_sign):
    radical = 1 - q*q
    assert radical > 0 and (isqrt(radical.numerator)**2 != radical.numerator
                            or isqrt(radical.denominator)**2 != radical.denominator)
    assert all(x for row in r for x in row)
    assert matmul(r, tuple(zip(*r))) == diagonal((Q(1),) * 4)
    a, b, c, d = (r[i][j]**2 - r[i+1][j]**2 - r[i][j+1]**2 + r[i+1][j+1]**2
                   for i in (0, 2) for j in (0, 2))
    assert ((a+b)**2 - (c+d)**2) * ((a-b)**2 - (c-d)**2) < 0
    assert q == (c*c+d*d-a*a-b*b) / (2*(a*b-c*d))
    assert -1 < q < 1
    t = Complex(Real(q), Real(Q(0), Q(1), radical))
    w = (-(rc(a) + rc(b)*t) * (rc(c) + rc(d)*t).inverse()).adjoint()

    for phase in (w, t):
        assert phase * phase.adjoint() == rc(1)
        assert phase.im.sign() != 0
    assert exterior_sign in (-1, 1)
    u = diagonal((rc(1), rc(-1), w, -w))
    r_complex = tuple(tuple(rc(x) for x in row) for row in r)
    v = matmul(matmul(r_complex, diagonal((rc(1), rc(-1), t, -t))), adjoint(r_complex))
    identity = diagonal((rc(1),) * 4)
    assert matmul(adjoint(u), u) == matmul(adjoint(v), v) == identity
    relative = matmul(adjoint(u), v)
    assert all(sum((m[i][i] for i in range(4)), Complex()) == Complex()
               for m in (u, v, relative))
    # On exterior squares, rephasing to SU(4) multiplies by 1/w or -1/t.
    # These are the signs from the principal argument of each determinant.
    return (u, w.adjoint()), (v, rc(exterior_sign)*t.adjoint())


def exterior_rotation(gate, phase):
    pairs = tuple(combinations(range(4), 2))
    exterior = tuple(tuple(phase * (gate[a][c]*gate[b][d] - gate[a][d]*gate[b][c])
                           for c, d in pairs) for a, b in pairs)
    columns = []
    i_unit = Complex(Real(), Real(Q(1)))
    for a, b, s in ((0, 5, 1), (1, 4, -1), (2, 3, 1)):
        columns.append(tuple(rc(1) if j == a else rc(s) if j == b else Complex()
                             for j in range(6)))
        columns.append(tuple(i_unit if j == a else rc(-s)*i_unit if j == b else Complex()
                             for j in range(6)))
    basis = tuple(zip(*columns))
    raw = matmul(matmul(adjoint(basis), exterior), basis)
    assert all(x.im == Real() for row in raw for x in row)
    result = tuple(tuple(x.re * Real(Q(1, 2)) for x in row) for row in raw)
    assert matmul(result, tuple(zip(*result))) == diagonal((Real(Q(1)),) * 6)
    return result


def characteristic(matrix):
    """Newton identities, with resulting coefficients in ascending power order."""
    n = len(matrix)
    power = diagonal((Real(Q(1)),) * n)
    traces = [Real()]
    coefficients = [Real(Q(1))]
    for k in range(1, n+1):
        power = matmul(power, matrix)
        traces.append(sum((power[i][i] for i in range(n)), Real()))
        coefficients.append(-sum((coefficients[j] * traces[k-j]
                                  for j in range(k)), Real()) / Real(Q(k)))
    return coefficients[::-1]


def negative_remainder(a, b):
    a = a[:]
    while a and len(a) >= len(b):
        gap = len(a) - len(b)
        leading = a[-1] / b[-1]
        for i, value in enumerate(b):
            a[i+gap] = a[i+gap] - leading * value
        while a and a[-1] == Real():
            a.pop()
    return [-x for x in a]


def sturm_signs(coefficients):
    derivative = [Real(Q(i)) * a for i, a in enumerate(coefficients) if i]
    sequence = [coefficients, derivative]
    while len(sequence[-1]) > 1:
        remainder = negative_remainder(sequence[-2], sequence[-1])
        assert remainder, "the polynomial has repeated roots"
        sequence.append(remainder)
    pos = tuple(poly[-1].sign() for poly in sequence)
    neg = tuple((-1)**(len(poly)-1)*s for poly, s in zip(sequence, pos))
    return neg, pos


def variations(values):
    assert all(x != 0 for x in values)
    return sum(a != b for a, b in zip(values, values[1:]))


def main():
    assert (isqrt(RADICAND.numerator)**2 != RADICAND.numerator
            or isqrt(RADICAND.denominator)**2 != RADICAND.denominator)
    u, v = (exterior_rotation(*data) for data in special_chart())
    assert characteristic(u)[0] == characteristic(v)[0] == Real(Q(1))
    # The pencil determinant equals the monic characteristic polynomial
    # of -A_1^T (I + A_2/2), since A_1 is special orthogonal.
    offset = tuple(tuple(Real(Q(i == j)) + Real(Q(1, 2))*v[i][j] for j in range(6))
                   for i in range(6))
    negative_offset = tuple(tuple(-x for x in row) for row in offset)
    polynomial = characteristic(matmul(tuple(zip(*u)), negative_offset))
    assert len(polynomial) == 7 and polynomial[-1] == Real(Q(1))
    negative, positive = sturm_signs(polynomial)
    assert variations(negative) == variations(positive)
    print(f"Strict chart q={Q_REAL}, exact Sturm signs {negative} and {positive}.")
    print("The fixed pencil determinant is strictly positive for all real t.")


if __name__ == "__main__":
    main()
