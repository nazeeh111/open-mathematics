"""Exact polynomial checks for the imprimitive graph norm proof."""

from collections import defaultdict
from fractions import Fraction as Q


class Polynomial:
    """Sparse polynomial with rational coefficients and sorted variable names."""

    def __init__(self, terms):
        self.terms = {monomial: Q(coef) for monomial, coef in terms.items() if coef}

    @classmethod
    def scalar(cls, value):
        return value if isinstance(value, cls) else cls({(): value})

    def __add__(self, other):
        result = defaultdict(Q, self.terms)
        for monomial, coef in self.scalar(other).terms.items():
            result[monomial] += coef
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({monomial: -coef for monomial, coef in self.terms.items()})

    def __sub__(self, other):
        return self + -self.scalar(other)

    def __rsub__(self, other):
        return self.scalar(other) + -self

    def __mul__(self, other):
        result = defaultdict(Q)
        for left, a in self.terms.items():
            for right, b in self.scalar(other).terms.items():
                result[tuple(sorted(left + right))] += a * b
        return Polynomial(result)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        assert type(exponent) is int and exponent >= 0
        result = self.scalar(1)
        for _ in range(exponent):
            result *= self
        return result


def variables(names):
    return tuple(Polynomial({(name,): 1}) for name in names.split())


def transpose(matrix):
    return tuple(zip(*matrix))


def product(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col, strict=True))
                       for col in transpose(b)) for row in a)


def difference(a, b):
    return tuple(tuple(x - y for x, y in zip(row, other, strict=True))
                 for row, other in zip(a, b, strict=True))


def scale(a, factor):
    return tuple(tuple(factor * x for x in row) for row in a)


a, b, c, d, e, f, k = variables("a b c d e f k")
beta_squared = b**2 + f**2
g_squared = c**2 + e**2


def reduce_unit_rows(poly):
    """Substitute a²=1−b²−f², d²=1−c²−e², keeping odd powers."""
    result = Polynomial.scalar(0)
    for monomial, coef in Polynomial.scalar(poly).terms.items():
        pa, pd = monomial.count("a"), monomial.count("d")
        remainder = tuple(x for x in monomial if x not in ("a", "d"))
        result += (Polynomial({remainder: coef}) * a**(pa % 2) * d**(pd % 2)
                   * (1 - beta_squared)**(pa // 2) * (1 - g_squared)**(pd // 2))
    return result


def assert_zero(poly):
    assert not reduce_unit_rows(poly).terms


def assert_same_matrix(a, b):
    for row in difference(a, b):
        for entry in row:
            assert_zero(entry)


def check_blocks():
    # The dual input is (Re f1, Re f2, Im f1, Im f2).
    # These matrices are F^T and G^T in the proof's gauges.
    f_dual = (
        (a, c, 0, e),
        (0, -e, a, c),
        (b, d, f, 0),
        (f, 0, -b, d),
    )
    g_dual = (
        (c, a, e - 2*k*c, 2*k*a),
        (-e, 0, c + 2*k*e, a),
    )
    q = difference(product(transpose(f_dual), f_dual), product(transpose(g_dual), g_dual))

    s, t = 2*a*(e-k*c), d*f
    u, v = 2*k*g_squared, 2*k*a**2
    p = ((d**2, b*d), (b*d, beta_squared))
    n = ((u, t+s), (t-s, -v))
    j1 = ((d**2 - 4*k**2*g_squared, -b*d - 2*k*s),
          (-b*d - 2*k*s, beta_squared - 4*k**2*a**2))
    expected = tuple(left + right for left, right in zip(p, n, strict=True))
    expected += tuple(left + right for left, right in zip(transpose(n), j1, strict=True))
    assert_same_matrix(q, expected)
    assert_zero(p[0][0]*p[1][1] - p[0][1]*p[1][0] - t**2)
    return p, n, j1, s, t, u, v


def check_restriction(p, n, j1, s, t, u, v):
    n0 = ((0, t), (t, 0))
    m0 = ((-b*d, beta_squared), (d**2, -b*d))
    j = ((1, 0), (0, -1))
    jpj = product(j, product(p, j))
    assert_same_matrix(product(p, m0), scale(n0, t))
    assert_same_matrix(product(transpose(n0), m0), scale(jpj, t))
    delta = difference(n, n0)
    product_term = product(transpose(m0), delta)
    scaled_r = difference(difference(scale(difference(j1, jpj), t), product_term),
                          transpose(product_term))

    # t R has entries as below. After rescaling, these are respectively
    # t d² Rtilde_11, t beta² Rtilde_22, and t d beta Rtilde_12.
    # The entries on the right come from the displayed dimensionless
    # formulas by substituting alpha=u/d², gamma=v/beta², etc.
    assert_zero(scaled_r[0][0] - (-2*k*u*t + 2*b*d*u + 2*s*d**2))
    assert_zero(scaled_r[1][1] - (-2*k*v*t - 2*b*d*v - 2*s*beta_squared))
    assert_zero(scaled_r[0][1] - (-2*k*s*t + d**2*v - beta_squared*u))
    assert_zero(scaled_r[1][0] - scaled_r[0][1])
    # chi²(1+h²)=1, after clearing beta².
    assert_zero(f**2 + b**2 - beta_squared)


def check_final_algebra():
    alpha, gamma, sigma, h, chi, q, root, mag_h, mag_chi = variables(
        "alpha gamma sigma h chi q root mag_h mag_chi")
    x, y = alpha+gamma, alpha-gamma
    diagonal1 = -2*k*alpha + 2*h*alpha + 2*sigma
    diagonal2 = -2*k*gamma - 2*h*gamma - 2*sigma
    m = -k*x + h*y
    difference = -k*y + h*x + 2*sigma
    chi_r = -2*k*chi**2*sigma - y
    assert_zero(diagonal1 - m - difference)
    assert_zero(diagonal2 - m + difference)
    assert_zero(chi_r + k*chi**2*difference
                - (-(1+k**2*chi**2)*y + k*chi**2*h*x))
    assert_zero(root**2 - mag_chi**2*mag_h*q - mag_chi*root*(mag_h-q)
                - (root-mag_chi*mag_h)*(root+mag_chi*q))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("identity verification requires assertions")
    check_restriction(*check_blocks())
    check_final_algebra()
    print("Verified the imprimitive graph block, restriction, and factorization identities exactly.")
