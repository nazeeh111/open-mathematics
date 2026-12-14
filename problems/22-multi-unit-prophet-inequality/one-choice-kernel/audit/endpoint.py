"""An independent quadrature on a quadratic grid and an endpoint series test."""
from fractions import Fraction as Q
from math import ceil

D = 10**30


def logs(i, m):
    # Bound -log(i/m) for 1/2 <= i/m <= 1 using positive terms.
    if i > m or 2*i < m:
        raise ArithmeticError('domain')
    z = m-i
    x = y = D
    low = high = 0
    for t in range(1, 81):
        x = x*z//m
        y = -((-y*z)//m)
        low += x//t
        high -= (-y)//t
    return low, high + ceil(Q(y*z, 81*i))


def base(i, m):
    if i == 0:
        return 0, 0
    j = i
    while 2*j < m:
        j *= 2
    s = j.bit_length()-i.bit_length()
    u, v = logs(j, m)
    lo, hi = logs(1, 2)
    return i*(D+u+s*lo)//m, -((-i)*(D+v+s*hi)//m)


def constants(n=4096):
    # Integrate on cells [(t/n)^2, ((t+1)/n)^2].
    a = 3414889*D//(10**7)
    b = 3414891*D//(10**7)
    ill = iuu = jll = juu = 0
    for t in range(n):
        w = (t+1)**2-t*t
        _, u = base(2*t*t+w, 2*n*n)
        ill += w*(D**2//(a+u))
        jll += w*(D**3//(b+u)**2)
        for i in (t, t+1):
            l, _ = base(i*i, n*n)
            iuu += w*ceil(Q(D**2, b+l))
            juu += w*ceil(Q(D**3, (a+l)**2))
    lower_test, upper_test = Q(ill, D*n*n), Q(iuu, 2*D*n*n)
    if not upper_test < 1 < lower_test:
        raise ArithmeticError('root bracket')
    lo = Q(D, D+b)**2 / (2*Q(juu, 2*D*n*n))
    hi = Q(D, D+a)**2 / (2*Q(jll, D*n*n))
    if not Q(243548, 10**6) < lo <= hi < Q(243549, 10**6):
        raise ArithmeticError('slope')
    print('Independent lower and upper bounds on d', lo, hi)


def series(n=4096, depth=26):
    total = -D//4
    for j in range(2, n+1):
        den = 2*j-1
        z = den**3
        for k in range(1, depth+1):
            total += D*k//(3*(2*k+1)*(2*k+3)*z)
            z *= den*den
    # For j <= n the first omitted power is 2*depth+3. Sum a geometric
    # upper bound using t <= 1/3, and add one rounding unit per term.
    omitted = Q(9*(n-1), 8*45*3**(2*depth+3))
    rounding = Q((n-1)*depth, D)
    # The remaining j-tail is bounded above in the paper. For the lower
    # bound, take just t^3/45 and compare to t^3/(45(1-t^2)^2).
    tail = Q(1, 720*n*n)
    low = Q(total, D)+tail*(1-Q(1, (2*n+1)**2))**2
    high = Q(total, D)+tail+omitted+rounding
    if not Q(-24875447703378427, 10**17) < low <= high < Q(-24875447703378426, 10**17):
        raise ArithmeticError('endpoint series')
    print('Endpoint sigma in (-0.24875447703378427, -0.24875447703378426)')


if __name__ == '__main__':
    series()
    constants()
