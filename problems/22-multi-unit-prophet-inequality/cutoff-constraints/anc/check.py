"""Exact checks for the two-slot example and transition constants."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise SystemExit("run with assertions enabled")


def exponential(x):
    x = Q(x)
    assert 0 <= x < 25
    lo = sum(x**j / factorial(j) for j in range(25))
    hi = lo + (x**25 / factorial(25)) / (1-x/26)
    return lo, hi


def logarithm(x):
    x = Q(x)
    assert 1 <= x <= 2
    s = (x-1)/(x+1)
    lo = 2*sum(s**(2*j+1)/(2*j+1) for j in range(16))
    hi = lo + 2*s**33/(33*(1-s*s))
    return lo, hi


def atan(x):
    assert 0 < x < 1
    lo = sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(30))
    return lo, lo + x**61/61


def constants():
    # arctan(1/2)+arctan(1/3)=pi/4
    a, b = atan(Q(1, 2))
    c, d = atan(Q(1, 3))
    pl, ph = 4*(a+c), 4*(b+d)
    assert Q("3.14159265") < pl < ph < Q("3.14159266")
    assert Q(7, 108) < pl * (Q(".15535") - Q(".0117"))**2
    assert 1 - Q(3, 2) + Q(17, 27) == Q(7, 54)
    assert Q(1, 2) + Q(2, 4) + Q(2, 8) == Q(5, 4)
    # h(s)=psi(1-s), including the residual after subtracting 2s/3.
    e = Q(1, 4) - (Q(1, 2)-Q(1, 3)-Q(1, 9))
    assert e == Q(7, 36)
    assert Q(7, 54) - 4*e/3 + Q(4, 27) == Q(1, 54)
    assert 108*ph*Q(".14363")**2 < 7 and 108*pl*Q(".05430")**2 > 1
    assert (Q(".14363") + Q(".15535")*2/3 - Q(".05430"))/2 > Q(".096")
    assert 1-Q(1, 6)**2/Q(1, 20) == Q(4, 9)
    print("Brownian variance, residual variance and regression ratio", Q(7, 54), Q(1, 54), Q(4, 9))
    for x, target, lower in [(Q("1.16979"), Q(".15535"), True),
                             (Q("1.20244"), Q(".1575"), False)]:
        z = 1/x
        l, u = logarithm(x)
        lo = 1-z*(u+Q(3, 2)) + z*z*(l*l/3+8*l/9+Q(17, 27))
        hi = 1-z*(l+Q(3, 2)) + z*z*(u*u/3+8*u/9+Q(17, 27))
        if lower:
            gap = 2*pl*target**2-hi
            assert x-1-u > Q(".01296")
        else:
            gap = lo-2*ph*target**2
            assert x-1-l < Q(".01809")
        assert gap > Q(1, 10**7)
        print("x, I(x) in millionths rounded down, squared test margin in billionths",
              x, (x-1-u)*10**6//1, gap*10**9//1)
    print("Leading coefficient below 0.14365 and transition strictly between 0.01296 and 0.01809")


def check_pair():
    m = 2**512
    n = m+2
    u, v = Q("1.6"), Q("2.64")
    a, b = Q(".741"), Q("1.505")
    for x, y in [(u/2, a), ((u+v)/2, b)]:
        assert 2-(2+x)/exponential(x)[0] > y
    for x, y in [(Q("2.2"), Q("1.536")), (v, Q("1.670"))]:
        assert 2-(2+x)/exponential(x)[1] + x*x/n < y
    live = Q(".752")
    assert u < v and a/u + (b-a)/v > live
    tests = (live, u*live/Q("1.536"), (a+(b-a)*Q("2.2")/v)/Q("1.670"), b/2)
    assert min(tests) > Q(3, 4)
    print("Least guaranteed two-slot ratio", min(tests))
    l, h = logarithm(2)
    assert Q(".69") < l < h < Q(".70")
    assert exponential(".69")[1] < 2 < exponential(".70")[0]
    p, length = Q(256, m), m//128
    assert n*p/(1-p) < 257 < 512*l
    assert p*length == 2 and 2/(1-p) < Q("2.001")
    assert Q(".135") * exponential("2.001")[1] < 1
    assert 1-(1+7*h)/128 > Q(".953")
    cost = Q(".135")*(6*Q(".953")-2)
    assert cost > Q(1, 2)
    print("Lower bound on the two-slot relaxation", cost)


if __name__ == "__main__":
    check_pair()
    constants()
