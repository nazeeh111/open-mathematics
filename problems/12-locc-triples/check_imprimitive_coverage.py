"""Exact real-polynomial verification of the quaternionic mean, using the standard library."""
from fractions import Fraction

from check_imprimitive_norm import Polynomial, variables


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def neg(z):
    return -z[0], -z[1]


def conjugate(z):
    return z[0], -z[1]


def multiply(z, w):
    return z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0]


def check():
    a, b, x, y, v, w, h, t = variables("a b x y v w h t")
    g, c, d = (h, t), (x, y), (v, w)
    # All eliminated variables have independent monic quadratic relations.
    squares = {"a": 1-b*b, "x": 1-y*y-v*v-w*w, "h": 1-t*t}

    def vanishes(poly):
        total = Polynomial.scalar(0)
        for monomial, coefficient in Polynomial.scalar(poly).terms.items():
            remainder = list(monomial)
            value = Polynomial.scalar(coefficient)
            for name, replacement in squares.items():
                count = remainder.count(name) // 2
                value *= replacement ** count
                for _ in range(2*count):
                    remainder.remove(name)
            total += value * Polynomial({tuple(remainder): 1})
        assert not total.terms

    a0, b0 = (a, 0), (b, 0)
    k1 = add(a0, c)
    k2 = add(multiply(g, a0), neg(multiply(conjugate(g), c)))
    l1 = add(b0, neg(conjugate(d)))
    l2 = multiply(g, add(b0, conjugate(d)))
    delta = add(multiply(k1, conjugate(k2)), neg(multiply(k2, conjugate(k1))))
    ac = multiply(a0, c)
    phase = multiply(ac, conjugate(g))
    mass = a*a + x*x + y*y
    eta = -mass*t + 2*phase[1]
    vanishes(delta[0])
    vanishes(delta[1] - 2*eta)
    # Cramer's rule gives m*delta and n*delta. delta is purely imaginary.
    def numerator(l, other):
        return add(neg(multiply(conjugate(k2), l)), multiply(conjugate(k1), other))
    m_delta = numerator(l1, l2)
    n_delta = numerator(conjugate(l1), conjugate(l2))
    coeff_delta = add(add(multiply(multiply(b0, c), m_delta),
                          multiply(multiply(a0, d), conjugate(n_delta))),
                      neg(multiply(ac, delta)))
    # eta*L = eta*t + Re((M*delta)/g)/2.
    lhs = eta*t + Fraction(1, 2)*multiply(coeff_delta, conjugate(g))[0]
    rhs = mass*h*h - 2*phase[0]**2 + 2*phase[0]*b*v*h
    vanishes(lhs - rhs)
    print("Verified the overlap determinant and the twist-invariant mean identity.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    check()
