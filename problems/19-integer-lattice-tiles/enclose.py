#!/usr/bin/env python3
"""Enclose the multiscale surface-area constant by integer arithmetic.

The analytic proof does not use this program. Every interval endpoint in
the quadrature loop is an integer divided by D. The only square-root
primitive is Python's exact integer square root.
"""
from fractions import Fraction as F
from math import factorial, isqrt


D = 10**44
CUT = 12
PANELS = 3072


def up(a, b):
    return -(-a // b)


def atan_inv(q):
    # The last positive term is omitted in the lower bound.
    lo = sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(40))
    return lo, lo + F(1, 81*q**81)


def constants():
    a, b = atan_inv(5)
    c, d = atan_inv(239)
    # Machin's identity.
    pi_low, pi_high = 16*a-4*d, 16*b-4*c
    e_low = sum(F(1, factorial(k)) for k in range(50))
    e_high = e_low + F(2, factorial(50))
    assert pi_low*e_low > 8 and e_low > F(27, 10)
    return (int(D*pi_low*e_low/4), int(D*pi_high*e_high/4)+1,
            int(D*e_low), int(D*e_high)+1)


P, Q, E, H = constants()


def loss(j, steps):
    """Bounds for D times -log erf(sqrt(pi*e*(1+j/steps)/4))."""
    x, y = steps+j, steps
    lo, hi = P*x//y, up(Q*x, y)
    assert 0 < lo <= hi < 28*D
    # Taylor bounds on integral_0^1 exp(-t u^2) du, where lo/D <= t <= hi/D.
    # Terms are t^k / (k! (2k+1)). Odd and even truncations bound the
    # exponential from below and above on the entire nonnegative half-line.
    a = b = left = right = D
    for k in range(1, 161):
        den = D*k*(2*k+1)
        a = a*lo*(2*k-1)//den
        b = up(b*hi*(2*k-1), den)
        if k % 2:
            left -= b
            right -= a
        else:
            if k < 160:
                left += a
            right += b
    assert 0 < left <= right
    qlo = isqrt(E*D*x//y)*left//D
    qhi = min(D, up((isqrt(H*D*x//y)+1)*right, D))
    assert 0 < qlo <= qhi <= D
    # -log(1-z) = sum z^k/k. Bound the remaining terms by a geometric series.
    zlo, zhi = D-qhi, D-qlo
    low = high = 0
    a = b = D
    for k in range(1, 21):
        a = a*zlo//D
        b = up(b*zhi, D)
        low += a//k
        high += up(b, k)
    high += up(b*zhi, 21*qlo)
    return low, high


def enclose(panels=PANELS):
    assert panels % CUT == 0
    steps = 2*panels//CUT
    mid = trap = 0
    for j in range(2*panels+1):
        lo, hi = loss(j, steps)
        if j % 2:
            mid += lo
        else:
            trap += hi if j in (0, 2*panels) else 2*hi
    # The loss is convex. Composite midpoint and trapezoidal sums give
    # lower and upper bounds. Its tail integral is <= 2 exp(-2(1+CUT)).
    low = mid*CUT//panels
    high = up(trap*CUT, 2*panels) + up(2*D*10**(2*(1+CUT)), 27**(2*(1+CUT)))
    assert 0 < low < high
    return isqrt((2*D+4*low)*D), isqrt((2*D+4*high)*D)+1


if __name__ == "__main__":
    lower, upper = enclose()
    assert 143681*D < lower*100000 < upper*100000 < 143682*D
    print(f"{lower // 10**35} / 10^9 < surface factor < {up(upper, 10**35)} / 10^9")
