"""Finite certificates of failure for layer matching.

Use no arguments for the test suite. For a single triple run
    python3 -I -B anc/certify.py k n N
All comparisons are integer or rational. No root is treated as rational.
"""
from fractions import Fraction as Q
from math import comb
from sys import argv


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def lost(k, n, a, w):
    # The expected deficit from k when the failure probability is
    # a/w, multiplied by w^n. Index by the number of successes.
    return sum((k-i)*comb(n, i)*(w-a)**i*a**(n-i) for i in range(k))


def deficit(k, n, x):
    return Q(lost(k, n, x.numerator, x.denominator), x.denominator**n)


def bracket(k, n, N, x, digits):
    # Compare to the exact deficit of the shorter experiment.
    t = deficit(k, n, x)
    w = 1 << digits
    rhs = t.numerator*w**N
    lo, hi = 0, w
    while hi-lo > 1:
        c = (lo+hi)//2
        if lost(k, N, c, w)*t.denominator < rhs:
            lo = c
        else:
            hi = c
    a, b = Q(lo, w), Q(hi, w)
    require(0 <= a < b <= 1 and deficit(k, N, a) < t <= deficit(k, N, b), 'bracket')
    return a, b


def online(k, n, s, q, h):
    # Rewards 0, 1, 1+h with probabilities q, s-q, 1-s.
    w = max(s.denominator, q.denominator)
    a, b = int(w*q), int(w*s)
    require(0 < q < s < 1 and Q(a, w) == q and Q(b, w) == s, 'law')
    v = [0]*(k+1)
    scale = 1
    for _ in range(n):
        medium = h.denominator*scale
        high = (h.denominator+h.numerator)*scale
        v = [0]+[a*max(v[j], v[j-1]) +
                 (b-a)*max(v[j], medium+v[j-1]) +
                 (w-b)*max(v[j], high+v[j-1]) for j in range(1, k+1)]
        scale *= w
    return Q(v[k], h.denominator*scale)


def prophet(k, n, s, q, h):
    return k*(1+h)-deficit(k, n, q)-h*deficit(k, n, s)


def positive(k, n, N):
    return n == k or (k == 1 and N % n == 0)


def attempt(k, n, N, j, guard_bits=48):
    b, B = n-k+1, N-k+1
    m = (B+b-1)//b
    d = B-m
    s = Q(1, 2**(j*B))
    q = s*s
    h = Q(11*k, 10)*q
    if s > Q(1, 12*k):
        return None
    # The scaled variables have finite positive limits.
    x, X = bracket(k, n, N, s, j*b+guard_bits+j)
    y, Y = bracket(k, n, N, q, 2*j*b+guard_bits+j)
    # A first attempt may enclose a nonzero root by an interval
    # beginning at zero. Only proceed once both are strictly interior
    # and ordered. The relative mesh sizes tend to zero.
    if not (0 < y < Y < x < X < 1):
        return None
    short = comb(n, b)*(1-s)**(k-1)*(s**(b-1)-q**(b-1))*q
    base = k*h*comb(N, d+1)*X**(d+1)+comb(N, B)*X**d*Y**m
    long = base
    if B % b == 0:
        # Special action on an initial run of d ones.
        long -= comb(N-d, m)*(x-Y)**d*y**m
        long += (X-y)**d*(comb(N-d, m+1)*Y**(m+1)+h*(1+(N-d)*X))
    if long >= short:
        return None
    v = online(k, n, s, q, h)
    p = prophet(k, n, s, q, h)
    z = online(k, N, X, Y, h)
    require(0 < long < short <= p-v, 'analytic margin')
    if z <= v:
        return None
    require(z < p, 'direct Bellman comparison')
    same = online(k, n+1, s, q, h)
    bench = prophet(k, n+1, s, q, h)
    require(0 < 2*(1-same/bench) <= 1-v/p, 'same-law contraction')
    return dict(j=j, s=s, q=q, h=h, s_lo=x, s_hi=X, q_lo=y, q_hi=Y,
                upper_fraction=long/short, unmodified=base/short,
                bellman_fraction=(z-v)/short)


def certificate(k, n, N):
    if not 1 <= k <= n < N:
        raise ValueError('require 1 <= k <= n < N')
    if positive(k, n, N):
        return None
    j = 1
    while True:
        item = attempt(k, n, N, j)
        if item is not None:
            return item
        j *= 2


def run():
    count = integers = adjacent = accept = 0
    max_step = 0
    least = None
    most = Q(0)
    for N in range(2, 14):
        for n in range(1, N):
            for k in range(1, n+1):
                c = certificate(k, n, N)
                if c is None:
                    accept += 1
                    continue
                count += 1
                adjacent += int(n+1 == N)
                integer = (N-k+1) % (n-k+1) == 0
                if integer:
                    require(c['unmodified'] >= 1, 'missing integer obstruction')
                    integers += 1
                max_step = max(max_step, c['j'])
                value = c['bellman_fraction']
                least = value if least is None else min(least, value)
                most = max(most, c['upper_fraction'])
    print('Triples tested', accept+count)
    print('Universal cases by identity or grouping', accept)
    print('Strict increases certified', count, 'of which adjacent', adjacent)
    print('Integer cases using the initial run', integers)
    print('Maximum dyadic exponent parameter', max_step)
    print('Largest ratio of regret bounds rounded up in units of 10^-9', -((-most*10**9)//1))
    print('Smallest normalized Bellman increase rounded down in units of 10^-9', (least*10**9)//1)


if __name__ == '__main__':
    if len(argv) == 1:
        run()
    elif len(argv) == 4:
        item = certificate(*(int(z) for z in argv[1:]))
        if item is None:
            print('Universal comparison by identity or grouping')
        else:
            for key, value in item.items():
                if isinstance(value, Q) and max(value.numerator.bit_length(),
                                                value.denominator.bit_length()) > 1800:
                    print(key, hex(value.numerator), '/', hex(value.denominator))
                else:
                    print(key, value)
    else:
        raise SystemExit('Supply k n N, or use no arguments for the test suite.')
