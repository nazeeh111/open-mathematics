"""Exact checks of the rational estimates in the Gaussian comparison.

Every arithmetical comparison uses fractions. The checks of the two
transition moments include their identities as polynomials, using
a rectangular interpolation set of the appropriate size.
"""
from fractions import Fraction as F
from math import factorial
from itertools import product


def certify(ok, name):
    if not ok:
        raise ArithmeticError(name)


def positive(s, x):
    certify(x > 0, s)
    print(s, x)


def skew_and_shifts():
    # Degrees in p, g, c, h are bounded by 5, 6, 2, 4. Check the
    # exact moment identities on a rational interpolation grid.
    grids = [[F(j, d) for j in range(d+1)] for d in (5, 6, 2, 4)]
    count = 0
    for p, g, c, h in product(*grids):
        q = 1-p
        u = h*g
        steps = ((p, -q*u, q*g), (q, p*u, 1-p*g))
        E = lambda f: sum(w*f(d, x, c*x*u*u) for w, d, x in steps)
        certify(E(lambda d, x, l: d) == 0, 'martingale')
        certify(E(lambda d, x, l: x) == q, 'clock')
        certify(E(lambda d, x, l: d*d-l) == q*u*u*(p-c), 'variance')
        certify(E(lambda d, x, l: d**3-3*l*d) ==
                p*q*u**3*(2*p-1-3*c*(1-g)), 'skewness')
        certify(E(lambda d, x, l: d**4) == p*q*(p**3+q**3)*u**4, 'fourth')
        certify(E(lambda d, x, l: l*d*d) == c*p*q*u**4*(p+g*(1-2*p)),
                'mixed')
        certify(E(lambda d, x, l: l*l) == c*c*q*u**4*(1-p*g*(2-g)),
                'time')
        count += 1
    print('Interpolation points for seven polynomial identities', count)


def beta(k, m):
    # Independent raw beta moments by rising factorials.
    n = k+m
    a = F(k, n)
    b = 1-a
    x = [F(1)]
    for i in range(4):
        x.append(x[-1]*(k+i)/(n+i))
    cen = [sum(F(factorial(j), factorial(i)*factorial(j-i))*x[i]*
               (-a)**(j-i) for i in range(j+1)) for j in range(5)]
    for j in range(1, 4):
        certify((n+j)*cen[j+1] == j*(a*b*cen[j-1]+(1-2*a)*cen[j]),
                'moment recurrence')
    D2 = F(k*m, n)
    scale2 = a*b/n
    certify(cen[4] <= 3*(1+2/D2)*scale2**2, 'uniform moment')
    return cen[4]/scale2**2


def run():
    h = F(1, 50)
    d = F(1, 18)
    p = F(2, 5)
    J = F(41, 1000)
    rate = 1+3*h
    variance = d*d+F(7, 54)
    V = d*d+rate*(F(7, 54)+2*h*h)
    positive('Initial variance slack', F(142, 1000)-V)
    positive('Variance ratio slack', 1-h*h/d**2-F(93, 100)**2)
    positive('Inverse cube slack', F(5, 4)-F(100, 93)**3)
    # The exponential series at one gives the bound on the slope.
    e = sum(F(1, factorial(i)) for i in range(11))
    positive('Derivative comparison', (6*J)**2*e-p*p)
    lower = sum(F(385, 100)**i/factorial(i) for i in range(20))
    positive('Logarithm slack', lower-F(142, 1000)/d**2)
    positive('Fourth moment slack', F(301, 100)-3*(1+2*h*h))
    marginal = p/(2*d)+J*h/d**2+F(7, 60)*h*h/d**3
    positive('Marginal price slack', F(83, 20)-marginal)
    positive('Pooled cost slack', F(49, 1000)-F(83*301, 20*100*256))
    base, left, right = F(14575, 100000), F(216, 1000), F(117, 100)
    positive('Squared constant slack', base**2-p**2*variance)
    positive('Squared linear slack', 2*base*left-p*p*3*F(7, 54))
    positive('Squared clock slack', 2*base*right-p*p*2*rate)
    # Collect terms and use a*h+e=h.
    c0 = F(15265, 100000)-base
    c1 = left+F(49, 1000)-F(1175, 10000)
    c2 = right+36*F(13, 80)*rate
    c3 = F(103, 1000)+36*F(1, 60)
    c4 = J*F(385, 100)
    certify(c0 == F(69, 10000), 'constant coefficient')
    positive('Absorption slack', c1-c2*h)
    positive('Final coefficient slack', F(32, 100)-c4-c1-c3*h)
    certify(c0-F(32, 100)*h == F(1, 2000), 'first range')
    positive('Beyond the uniform estimate at D=56', c0-F(32, 5600)-F(23, 20000))
    positive('Beyond 1/200 at D=169', c0-F(32, 16900)-F(1, 200))
    budgets = (4, 50, 2499, 2500, 2501, 4999, 5000, 5001, 6275000, 10**9)
    ratios = [beta(k, m) for k in budgets for m in budgets]
    print('Independent beta moment checks', len(ratios))
    # A Gaussian fourth moment of exactly 3 times the variance bound
    # would not be enough, even on the minimum eligible value of D.
    certify(F(2501*6252500, 2501+6252500) == 2500, 'D=50')
    positive('Excess over 3 at D=50', beta(2501, 6252500)-3)
    skew_and_shifts()


if __name__ == '__main__':
    run()
