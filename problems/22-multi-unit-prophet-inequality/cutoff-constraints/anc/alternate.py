"""Independent finite binomial and variance-integral checks.
The Poisson approximations in the example are not needed here.
"""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise SystemExit("assertions required")

R = 1 << 1200


def power(n, d, exponent):
    # Outward rounding at each squaring.
    assert 0 < n < d and exponent >= 0
    a, b = n*R//d, -(-n*R//d)
    l = u = R
    while exponent:
        if exponent & 1:
            l, u = l*a//R, -(-u*b//R)
        a, b = a*a//R, -(-b*b//R)
        exponent >>= 1
    return F(l, R), F(u, R)


def counts(trials, prob):
    x, y = prob.as_integer_ratio()
    a, b = power(y-x, y, trials-1)
    f = 2 + (trials-2)*prob
    return 2-f*b, 2-f*a


def pair():
    M = 2**512
    n = M+2
    m = n//2
    a, b = F(8, 5), F(66, 25)
    lp, hp = power(5*n-8, 5*n, m-1)
    lq, hq = power(25*n-66, 25*n, m-1)
    A = counts(m, a/n)[0]
    # E[min(2,S)] = 2 - 2 P(0) - P(1) in two unequal blocks.
    t = 2*(1-a/n)*(1-b/n) + a/2*(1-b/n) + b/2*(1-a/n)
    B = 2-t*hp*hq
    assert A > F(741, 1000) and B > F(301, 200)
    L = A/a + (B-A)/b
    assert L > F(94, 125)
    P = counts(n, F(11, 5*n))[1]
    Q = counts(n, b/n)[1]
    assert P < F(192, 125) and Q < F(167, 100)
    assert L*a > F(3, 4)*P
    assert A + (B-A)*F(11, 5)/b > F(3, 4)*Q
    print("Live fraction and total selections in millionths",
          L*10**6//1, B*10**6//1)
    p = F(256, M)
    assert M*power(M-256, M, n)[0] > 1
    # A rational upper sum for log(2).
    log2 = sum(F(1, j) for j in range(4096, 8192))
    g = 1-(1+7*log2)/128
    u = M//128
    h = power(M-256, M, u)[0]
    assert g > F(953, 1000) and h > F(27, 200)
    low = sum(comb(u+i-1, i)*h*p**i*(u*p*g-i*(1-p)) for i in (0, 1))
    assert low > F(504, 1000)
    print("Cost exceeds half, lower bound in millionths", low*10**6//1)


def pi_bounds():
    # Machin's formula. tan(4 atan(1/5))=120/119.
    assert (F(120, 119)-F(1, 239))/(1+F(120, 119*239)) == 1
    def angle(n):
        h = sum(F((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(9))
        return h-F(1, 19*n**19), h
    a, b = angle(5)
    c, d = angle(239)
    return 16*a-4*d, 16*b-4*c


def phase():
    # At z=1/x compute the integral on [z,1] from the positive
    # coefficients in psi(1-u), and subtract from the full integral.
    a, b = pi_bounds()
    assert F(7, 54) < 2*a*F(14365, 100000)**2
    # Work directly with (sqrt(7)-1) / sqrt(108 pi) in the lower bound.
    limit = (2*F(96, 1000)-2*F(3107, 20000)/3)
    assert 0 < limit and F(26457, 10000)**2 < 7
    assert 108*b*limit**2 < F(16457, 10000)**2
    print("Calibrated leading cost exceeds 0.096")
    for index, x in enumerate((F(116979, 100000), F(30061, 25000))):
        v = 1-1/x
        l = sum(v**i/i for i in range(1, 21))
        h = l + v**21/(1-v)
        w = {i: F(1, i*(i-1)) for i in range(2, 21)}
        s = sum(c*d*v**(i+j+1)/(i+j+1)
                for i, c in w.items() for j, d in w.items())
        # Both the polynomial and the series are in [0,1].
        upper = x*(F(7, 54)-s)
        lower = upper - 2*x*v**22/(1-v)
        if index == 0:
            assert upper < 2*a*F(3107, 20000)**2
            assert x-1-h > F(1296, 100000)
        else:
            assert lower > 2*b*F(63, 400)**2
            assert x-1-l < F(1809, 100000)
        print("x and bounds for J in trillionths", x, lower*10**12//1, -(-upper*10**12//1))


if __name__ == "__main__":
    pair()
    phase()
