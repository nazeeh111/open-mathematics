"""Exact checks for the credit and for the two endpoints of the jump."""
from fractions import Fraction as Q
from math import comb, factorial


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def price(v):
    return Q(17, 4)*v+8*v*v


def pay(z):
    return max(0, z-Q(17, 4))**2/32


def test_endpoint():
    def height(j, i):
        return max(0, Q(i-5*j, 16)-(4-j))

    def risk(g):
        return (height(1, 57-g)-height(2, 41)
                + g*(height(2, 42)-height(2, 41)))
    require(risk(16) == 0 and risk(0) == Q(1, 4), 'jump endpoints')
    require(price(risk(0)) > 0 == price(risk(16)), 'zero time increment')
    print('Zero-jump discrepancy at the initial boundary', risk(0))


def test_bill():
    ell, cap, forced = Q(17, 4), Q(1, 3), Q(5, 16)
    require(price(cap) <= 120*(cap-forced), 'terminal price')
    require(sum(ell**i/factorial(i) for i in range(16)) > 70, 'exponential')
    for n in range(120, 125):
        p, q = ell/n, 1-ell/n
        s = n-120
        r = Q(n*(n-1), 3)*p**3+3*n*p*p*q+12*p*q*q+20*q**3/(n+1)
        # Direct integration by monomials, with the original beta law.
        m = n-4
        a = sum(comb(3, j)*p**(3-j)*q**j*factorial(j+2)
                *factorial(m-1)/factorial(j+m+2) for j in range(4))
        require(comb(n-1, 3)*m*n*a == r, 'beta integral')
        b = (Q(1354439, 2)+Q(5519839, 96)*s
             + Q(52431, 64)*s*s+Q(619, 192)*s**3)
        require(n*n*(n+1)*(154*q*q-n*r) == b, 'price numerator')
    diagonal = Q(9, 10)*154/(32*70)
    require(diagonal < Q(62, 1000), 'pooled cost')
    dmin = Q(983, 500)
    require(dmin*dmin <= Q(4*116, 120), 'minimum D')
    dmax = Q(69, 4000)
    require(dmax*116 >= 2, 'upper d')
    lower = (Q(15265, 100000)+Q(1175, 10000)*dmin/4-Q(15, 4000)
             - dmax/20-Q(103, 1000)*dmax*dmax)
    require(lower >= Q(2056, 10000) and dmin*lower > Q(404, 1000), 'loss')
    margin = Q(2, 3)*Q(404, 1000)-Q(187, 1000)-Q(62, 1000)
    require(margin > Q(1, 50), 'final gap')
    print('Five rational checks of the cubic identity and truncated moment')
    print('Pooled upper bound', diagonal)
    print('Slack over 1/50', margin-Q(1, 50))


def fixed_law(n):
    # Uniform law on 0, 1, 2 with four choices. The state always uses the
    # old row, allowing at most one acceptance of the current observation.
    v = [Q(0)]*5
    for _ in range(n):
        v = [Q(0)]+[sum(max(v[j], x+v[j-1]) for x in range(3))/3
                    for j in range(1, 5)]
    offline = sum(sum(min(i, 4)*comb(n, i)*p**i*(1-p)**(n-i)
                      for i in range(n+1)) for p in (Q(1, 3), Q(2, 3)))
    return v[4]/offline


if __name__ == '__main__':
    test_endpoint()
    test_bill()
    a, b = fixed_law(8), fixed_law(9)
    require(a < b, 'fixed-law increase')
    print('Fixed-law ratios at eight and nine draws', a, b)
