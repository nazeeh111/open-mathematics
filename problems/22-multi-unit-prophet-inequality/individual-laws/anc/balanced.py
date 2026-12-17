"""Exact comparisons for the mean-preserving odds transform.

For every row the short and long laws are paired by the transform.
The intervals concern those individual ratios.
"""
from fractions import Fraction as F


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def count(n, k, x):
    """Expected capped number of successes by a binomial recurrence."""
    a, d = x.numerator, x.denominator
    b = d-a
    require(0 < a < d and 0 <= k <= n, "binomial data")
    v = b**n
    deficit = 0
    for j in range(k):
        deficit += (k-j)*v
        v, rem = divmod(v*(n-j)*a, (j+1)*b)
        require(rem == 0, "nonintegral count")
    return k-F(deficit, d**n)


def best_last(c, m, bits=72):
    """Bound f by isolating the unique stationary point in gamma."""
    D = 1 << bits
    lo, hi = 0, D
    b = c.numerator
    d = c.denominator-b
    # g^m d^m g - b^m (D-g)^m (mD+g)
    def below(g):
        return (d*g)**m*g < (b*(D-g))**m*(m*D+g)
    while hi-lo > 1:
        g = (lo+hi)//2
        if below(g):
            lo = g
        else:
            hi = g
    require(below(lo) and not below(hi) and F(hi, D) >= c, "root")
    def f(g):
        return 1-F((m+1)*g, m*D+g)
    return f(hi), f(lo)


def bracket(n, m, den=3):
    N = n+1
    k = n-m
    c = F(1, m)
    theta = c*n/m
    t = F(1, n**12)
    s = 1-c
    p = 1-F(m, den*n)
    require(0 < t < p < s < 1 and 0 < k < n, "parameters")
    P = count(n, k, s)+c/t*count(n, k, t)
    P1 = P+(P-k)/m
    require(k <= P <= n and k <= P1 <= N, "prophets")
    D = n*c+s+count(n-1, k-1, s)
    lower, upper = best_last(c, m)
    a = 1+c/m*(1-(p*c/(s*(1-p)))**m)
    short_lo, short_hi = D-n*n*t, D
    long_lo = N*c+s+c/m*lower+a*count(n-1, k-1, p)-N*N*t
    long_hi = N*c+s+c/m*upper+(1+c/m)*(k-1)
    require(0 < short_lo <= short_hi and 0 < long_lo <= long_hi, "interval order")
    scale = n**3/theta**2
    require(0 < long_hi <= P1 or long_hi-P1 <= (n+1)**2*t, "long prophet")
    lo = scale*(long_lo/P1-short_hi/P)
    hi = scale*(long_hi/P1-short_lo/P)
    return lo, hi


def compare(n, m, den=3):
    a,b = bracket(n, m, den)
    return (n, m, n-m, den, (10**7*a).__floor__(), (10**7*b).__ceil__())


def main():
    cases = [(64, 20), (128, 31), (256, 47), (512, 70), (1024, 104)]
    print('n m k early-denominator lower upper in units of 1/10^7')
    for n, m in cases:
        left, right = compare(n, m), compare(n, m+1)
        require(left[5] < 0 and right[4] > 0, 'claimed sign')
        print(*left)
        print(*right)
    print('Five negative and five positive paired-law differences certified.')


if __name__ == '__main__':
    main()
