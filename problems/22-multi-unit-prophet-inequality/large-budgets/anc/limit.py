"""Rational check of the lower test from Section 5 of the earlier
growing-budgets paper. This version uses a uniform partition,
positive series and a separate threshold at each midpoint.
"""
from fractions import Fraction as Q
from functools import lru_cache

P = 10**64
D = 10**32
K = Q(39894228040143267793994605993438, D)
H = Q(23, 8)
C = H*H-1


def check(ok):
    if not ok:
        raise ArithmeticError('invalid bound')


def down(x):
    return Q((x*D)//1, D)


def up(x):
    return -down(-x)


def pi_check():
    # Alternating partial sums at 1/5 and 1/239.
    def part(m, n):
        return sum(Q((-1)**j, (2*j+1)*m**(2*j+1)) for j in range(n))
    lo = 16*part(5, 36)-4*part(239, 37)
    hi = 16*part(5, 37)-4*part(239, 36)
    check(0 < lo < hi and 2*hi*K*K < 1 < 2*lo*(K+Q(1, D))**2)
    check(Q(7, 108)/lo < Q(143636, 10**6)**2)


def bounds(x, gaussian):
    # The consecutive ratios are x^2/(2j+1) or x^2/(2j), j>=1.
    # Keep interval endpoints in multiples of 1/P and include
    # the entire tail by comparison with a geometric series.
    check(0 <= x <= 9)
    if gaussian:
        a = (P*x)//1
        b = -((-P*x)//1)
    else:
        a = b = P
    low, high = a, b
    q = x*x
    for j in range(1, 221):
        n, m = q.numerator, q.denominator*(2*j+int(gaussian))
        a, b = a*n//m, (b*n+m-1)//m
        low += a
        high += b
    check(2*n <= m)
    return Q(low, P), Q(high+b, P)


@lru_cache(None)
def normal(x):
    # Phi(x)-1/2 = phi(x) * sum x^(2j+1)/(2j+1)!!.
    el, eh = bounds(x, False)
    sl, sh = bounds(x, True)
    l, u = K/eh, (K+Q(1, D))/el
    lo, hi = down(Q(1, 2)-u*sh), up(Q(1, 2)-l*sl)
    check(0 < lo <= hi <= Q(1, 2))
    return lo, hi, down(l), up(u)


def excess(z):
    # exp(C*z^2/2) = phi(z)/phi(H*z)
    q, r, d, e = normal(z)
    Qh, Rh, Dh, Eh = normal(H*z)
    lo, hi = (H*d*Qh/Eh-r)/C, (H*e*Rh/Dh-q)/C
    check(0 < lo <= hi)
    return down(lo), up(hi)


def threshold(z):
    # The choice only affects tightness. Any nonnegative number
    # bounds the corresponding product by a call plus a linear term.
    l, _, _, u = normal(H*z)
    target = 1-H*z*l/u
    left, right = 0, 4000
    while right-left > 1:
        pick = (left+right)//2
        if 2*normal(Q(pick, 1000))[1] <= target:
            right = pick
        else:
            left = pick
    return Q(right, 1000)


def run():
    pi_check()
    grid = 80
    corr = Q(0)
    for i in range(3*grid+1):
        z = Q(i, grid)
        width = normal(z)[1]
        mass = excess(z)[1]
        if i < 3*grid:
            w = Q(i+1, grid)
            width -= normal(w)[0]
            mass -= excess(w)[0]
            q = threshold((w+z)/2)
        else:
            q = Q(14, 5)
        low, _, _, density = normal(q)
        call = density-q*low
        check(min(q, call, width, mass) > 0)
        corr += 2*call*width+mass*q
    t = (H-1)/(H+1)
    logarithm = 2*sum(t**(2*j+1)/(2*j+1) for j in range(32))
    first = 2*H*K*logarithm/C
    check(first-corr > Q(15515, 10**5))
    print('Intervals including the infinite tail', 3*grid+1)
    print('First moment lower in units of 10^-12', (first*10**12)//1)
    print('Coupling upper in units of 10^-12', -((-corr*10**12)//1))
    print('Difference lower in units of 10^-12', ((first-corr)*10**12)//1)
    print('Asymptotic comparison above 0.0115')


if __name__ == '__main__':
    run()
