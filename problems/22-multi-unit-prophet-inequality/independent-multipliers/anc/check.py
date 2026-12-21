"""Exact layer, perturbation and optimum checks. Python standard library only."""
from fractions import Fraction as Q
from math import comb, factorial

if not __debug__:
    raise SystemExit("enable assertions")


def capped(q, n, k):
    return sum(min(i, k)*comb(n, i)*q**i*(1-q)**(n-i) for i in range(n+1))


def defect(q, law, k, m):
    assert sum(p for p, _ in law) == 1
    assert sum(p*v for p, v in law) == 1
    assert all(p >= 0 and 0 <= v <= m for p, v in law)
    n = k+m
    lhs = m*capped(q, n-1, k)
    for p, v in law:
        b = 1-v/m
        a = 1-q+q*b
        lhs -= m*p*(a*capped(q*b/a, n, k) + q*(1-b)*k)
    return lhs


def layers():
    law = [(Q(5,16), Q(0)), (Q(11,16), Q(16,11))]
    assert sum(p*v**2 for p, v in law) == Q(16,11) < Q(3,2)
    gap = defect(Q(1,20), law, 2, 3)
    assert gap == Q(5227154733,430014874240000)
    assert 20*gap == Q(5227154733,21500743712000)
    print("Two choices and five draws, positive layer defect", gap)
    print("Lower bound for the debit", 20*gap)
    count = 0
    for k in range(1, 8):
        for m in range(2, 9):
            for j in range(1, 16):
                assert defect(Q(j,16), [(Q(1), Q(1))], k, m) <= 0
                count += 1
    print("Constant-removal layer checks", count)


def exp(x):
    assert 0 < x <= 8
    lo = sum(x**j/factorial(j) for j in range(54))
    hi = lo + x**54/factorial(54)/(1-x/55)
    return lo, hi


def atan(x):
    assert 0 < x < 1
    lo = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(30))
    return lo, lo + x**61/61


def pi():
    # Two angles whose sum has tangent 1.
    a, b = atan(Q(1,2))
    c, d = atan(Q(1,3))
    lo, hi = 4*(a+c), 4*(b+d)
    assert Q("3.14159265358979") < lo < hi < Q("3.14159265358980")
    return lo, hi


def optimum():
    pl, ph = pi()
    lo, hi = Q("3.97488612219"), Q("3.97488612220")
    l0, l1 = exp(2*lo)
    u0, u1 = exp(2*hi)

    def coth(v):
        return 1+2/(v-1)

    def csch2(v):
        return 4*v/(v-1)**2

    assert lo*coth(l0)+lo**2*csch2(l0) < 4
    assert hi*coth(u1)+hi**2*csch2(u1) > 4
    assert hi*coth(l0) < 4
    assert hi**2*(Q(1,3)+csch2(l0)) < 6
    a = (coth(u1)/hi-csch2(l0))/2
    b = (coth(l0)/lo-csch2(u1))/2
    assert Q("0.125172558") < a < b < Q("0.125172559")
    assert Q("0.14114471793")**2*2*ph < a
    assert b < Q("0.14114471795")**2*2*pl
    assert 16*ph*Q(".14")**2 < 1
    assert (Q(1,2)-Q(1,5))**2 > Q(1,12)
    assert Q(".14") > Q(".1575")*4/5
    print("Parameter in (3.97488612219, 3.97488612220)")
    print("Optimal quadratic cost in (0.14114471793, 0.14114471795)")


def perturbation():
    # Exact coefficients of (8z-1)^2 sum_{j=0}^6 (7-j)(8z)^j.
    c = [0]*9
    for i, a in enumerate([1, -16, 64]):
        for j in range(7):
            c[i+j] += a*(7-j)*8**j
    assert c == [7, -64]+[0]*6+[64*262144]
    pl, ph = pi()
    eps = Q(1,1000)
    assert 4 < exp(Q(7,5))[0] and 8*Q(7,5)+eps < 12
    assert 1+12/2 <= 7
    error = Q(262144,10**15)*(1+2*7*3000+49*12*10**6)
    assert error < Q(1,2)
    assert 2*ph*Q(7,54)*Q("1.10")**2 < 1
    assert 2*pl*Q(7,54)*Q("1.12")**2 > 1
    assert exp(eps)[1]**2 < 2*pl*Q(".4")**2
    assert exp(eps)[1] < (2*Q(".501"))**2
    assert Q(3,4)-Q(7,5)/4 == Q(".4")
    assert 16*Q(7,64) == Q(7,4)
    assert 16*262144*Q(1,4)**16 == Q(1,1024)
    margin = (Q("1.10")*Q(".4") - Q(7,4)*Q("1.12")*eps
              - Q(3,4)*Q(".4") - (256*Q(".501")+Q("1.12"))/1024)
    assert margin > Q(".011")
    assert 3/(16*eps)+Q(1,64) < 188
    assert Q(188**2,2)*exp(eps)[1] < 17710
    shifts = [(Q(-7,64), 0), (Q(1), 1), (-Q(262144), 8)]
    assert sum(a*a/16**j for a, j in shifts) < 17
    assert max(abs(a)/4**j for a, j in shifts)/64 == Q(1,16)
    assert Q("1.12")+256*Q(".501") < 130
    assert 17710*130*17*eps + Q("1.12")/(2*16**2) < 40000
    assert sum(Q((-1)**j*comb(3,j),4+j) for j in range(4)) == Q(1,140)
    assert Q(".011")*Q(".998")*eps/(16*140) > Q("4.9e-9")
    assert Q("4.9e-9")-40000*Q("1e-15") == Q("4.86e-9")
    print("Strict improvement exceeds 4.86e-9 times delta for sigma and twice zeta")
    print("Perturbation curvature error at most", error)
    print("Uniform lower bound for the derivative test", margin)


if __name__ == "__main__":
    layers()
    optimum()
    perturbation()
