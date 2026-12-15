"""Independent certificates from a rational comparison law.
This program never inverts the matched-count equation. It works in
deficits from k times the highest reward and checks Bellman values.
"""
from fractions import Fraction as F
from math import comb


def verify(x, fail):
    if not x:
        raise ArithmeticError(fail)


def losses(k, n, low, zero, bonus):
    # Work in integer units of 1 / (w^n * v).
    w, v = zero.denominator*low.denominator, bonus.denominator
    a, b = int(w*low), int(w*zero)
    verify(0 < b < a < w and low == F(a, w) and zero == F(b, w), 'masses')
    drop = bonus.numerator
    # At a forced state the expected missed premium is a/w times
    # the premium. The missed unit is b/w.
    power = [1]
    for _ in range(n):
        power.append(power[-1]*w)
    head = [0]*(n-k+1)
    for j in range(1, k+1):
        prev = head
        head = [j*(drop*a+b*v)*power[j-1]]
        for r in range(1, n-k+1):
            c, d = prev[r], head[-1]
            unit = power[j+r-1]
            head.append((w-a)*min(c, d)+(a-b)*min(c+unit*drop, d)
                        + b*min(c+unit*(v+drop), d))
    return F(head[-1], v*power[n])


def admissible(k, n, N):
    return 1 <= k < n < N and not (k == 1 and N % n == 0)


def prove(k, n, N):
    b, B = n-k+1, N-k+1
    a, A = comb(n, b), comb(N, B)
    m = (B-1)//b+1
    d = B-m
    # Strict upper endpoint for (a/A)^(1/B). Only integer powers occur.
    w = 10**9
    lo, hi = 0, w+1
    while lo+1 < hi:
        c = (lo+hi)//2
        if A*c**B > a*w**B:
            hi = c
        else:
            lo = c
    u = F(hi, w)
    for j in [1, 2, 3, 4, 6, 8, 10, 16, 24, 32]:
        t = F(1, 10**j)
        s = t**B
        X, Y = u*t**b, u*t**(2*b)
        h = F(11*k, 10)*s*s
        if 12*k*s > 1 or A*(1-X)**(k-1)*u**B <= a:
            continue
        # The same inequality with Y <= X holds at the lower layer.
        # Hence the matched law dominates the comparison law.
        g = a*(1-s)**(k-1)*s**(b+1)
        p = A*X**d*Y**m+h*comb(k+d, d+1)*X**(d+1)
        if b*m == B:
            p -= X**(d-1)*(X-Y)*(comb(k+m-1, m)*Y**m -
                 h*(1+(k-1)*X)-comb(k+m-1, m+1)*Y**(m+1))
        if p >= g:
            continue
        v = losses(k, n, s, s*s, h)
        z = losses(k, N, X, Y, h)
        verify(0 < z <= p < g <= v, 'loss bounds')
        return j, p/g
    raise ArithmeticError((k, n, N, 'increase precision'))


def run():
    total = 0
    worst = F(0)
    largest = 0
    first = []
    for k in range(1, 13):
        for n in range(k+1, 13):
            for N in range(n+1, 14):
                if not admissible(k, n, N):
                    continue
                a, r = prove(k, n, N)
                total += 1
                worst = max(worst, r)
                largest = max(largest, a)
                if (k, n, N) in [(1, 2, 3), (2, 3, 5), (3, 5, 8)]:
                    first.append((k, n, N, a))
    print('Verified by comparison laws', total)
    print('Largest decimal exponent parameter', largest)
    print('Maximum loss bound ratio in units of 10^-9 rounded up', -((-worst*10**9)//1))
    print('Examples (k, n, N, j)', *first)


if __name__ == '__main__':
    run()
