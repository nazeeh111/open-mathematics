"""Rational checks of the second-order coefficient for gamma examples.

Here a is a positive integer, n=d+2 and Y is gamma with shape a and rate 1.
For a homogeneous potential on a factor and a uniform law on its complement,
A(y)=E exp((1-U)y) with U of density n*u^(n-1). The exact comparison is
    n^2 (a - log E [exp(qY) A(Y)^(-q)] / q),  q=2/n.
All bounds below are deterministic. Only printed decimals are rounded.
"""
from fractions import Fraction as F
from math import prod, factorial
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING


def add(p, r):
    out = [F(0)] * max(len(p), len(r))
    for source in (p, r):
        for i, x in enumerate(source):
            out[i] += x
    return out


def mul(p, r):
    out = [F(0)] * (len(p) + len(r) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(r):
            out[i+j] += x*y
    return out


def scaled(p, c):
    return [c*x for x in p]


def binomial_polynomial(B, q, degree):
    # Taylor in B about 0 for (1+B)^(-q). Odd truncations are lower
    # bounds and even ones upper bounds, by the sign of the next derivative.
    term = [F(1)]
    total = term
    for i in range(1, degree+1):
        term = scaled(mul(term, B), -(q+i-1)/i)
        total = add(total, term)
    return total


def tilted_integral(poly, a, rate):
    # E exp((1-rate)*Y) poly(Y), Y ~ gamma(a,1).
    assert rate > 0
    weight = F(1) / rate**a
    result = F(0)
    for i, coeff in enumerate(poly):
        result += coeff*weight
        weight *= (a+i)/rate
    return result


def moment_bounds(n, a):
    # The tail and polynomial cutoffs here are sized for these twelve inputs.
    assert n in (256, 1024, 4096) and a in (1, 2, 4, 8)
    q = F(2, n)
    # On Y <= n/4 successive E[(1-U)^j] Y^j / j! terms of A
    # decrease by a factor at most 1/4. Use a geometric remainder.
    coeff = [F(1, prod(range(n+1, n+1+j))) for j in range(9)]
    lo_B = [F(0)] + coeff[1:8]
    hi_B = lo_B + [F(4,3)*coeff[8]]
    below = binomial_polynomial(hi_B, q, 7)
    above = binomial_polynomial(lo_B, q, 6)
    assert sum(F(1, factorial(j)) for j in range(5)) > F(8,3)
    # On Y>n/4 bound the absolute difference from A^(-q) <= 1
    # by 1+the coefficientwise absolute polynomial, and tilt by 1/2.
    def bound(poly, sign):
        tail = F(3,8)**(n//8) * tilted_integral(
            add([F(1)], [abs(x) for x in poly]), a, F(1,2)-q)
        return tilted_integral(poly, a, 1-q) + sign*tail
    lo = bound(below, -1)
    hi = bound(above, 1)
    assert 1 < lo <= hi < 2
    return lo, hi


def log_partial(x, degree):
    return sum((-1)**(j+1) * (x-1)**j/j for j in range(1, degree+1))


def scaled_gap(n, a):
    lo, hi = moment_bounds(n, a)
    return (n**2*(a-F(n,2)*log_partial(hi, 11)),
            n**2*(a-F(n,2)*log_partial(lo, 12)))


def outward(x, direction):
    with localcontext() as ctx:
        ctx.prec = 10
        ctx.rounding = direction
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def coefficient():
    # Coefficients in z=1/n are polynomials in Y. Compute log(A)
    # through degree two and exp(2z*(Y-log A)) through degree three.
    y = [F(0), F(1)]
    y2 = mul(y, y)
    l1 = y
    l2 = add(add(y2, scaled(y, -1)), scaled(y2, F(-1,2)))
    e1, e2, e3 = scaled(y, 2), scaled(l1, -2), scaled(l2, -2)
    g2 = add(e2, scaled(mul(e1, e1), F(1,2)))
    g3 = add(add(e3, mul(e1, e2)), scaled(mul(mul(e1, e1), e1), F(1,6)))
    # E[Y^k]=a(a+1)...(a+k-1). The output is a polynomial in a.
    def gamma_average(p):
        out, h = [F(0)], [F(1)]
        for j, value in enumerate(p):
            out = add(out, scaled(h, value))
            h = mul(h, [F(j), F(1)])
        return out
    a1, a2, a3 = map(gamma_average, (e1, g2, g3))
    assert a1 == [0,2]
    assert add(a2, scaled(mul(a1, a1), F(-1,2))) == [0,0,0]
    last = add(add(a3, scaled(mul(a1, a2), -1)), scaled(mul(mul(a1, a1), a1), F(1,3)))
    assert scaled(last, F(-1,2)) == [0,F(1,6),F(1,2),0]
    print("formal series in 1/n, symbolic shape a, coefficients 0, 0, a/6 + a^2/2")


def main():
    coefficient()
    for a in (1,2,4,8):
        target = F(a*a,2)+F(a,6)
        prev = None
        for n in (256,1024,4096):
            lo, hi = scaled_gap(n, a)
            assert 0 < lo <= hi
            err = max(abs(lo-target), abs(hi-target))
            assert prev is None or err < prev/2
            prev = err
            assert hi-lo < F(1,1000)
            print("a=%d n=%d  scaled gap in [%s, %s]  limit=%s" %
                  (a, n, outward(lo, ROUND_FLOOR), outward(hi, ROUND_CEILING), target))
        assert prev < target/100


if __name__ == "__main__":
    main()
