#!/usr/bin/env python3
"""Exact controls for the prefix Gram criterion. Python 3.10+, no dependencies.

python3 matrix_check.py --max-length 8 --alternating
python3 matrix_check.py --max-length 6 --languages records/words.jsonl

The optional JSONL file supplies longer words. Each selected word is checked
directly for binary entries and all nonzero lags before its use.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import factorial, isqrt
from pathlib import Path
from time import process_time
import json


def require(ok, *info):
    if not ok:
        raise ValueError(info)


def gram(x, y, size):
    a = [[0] * size for _ in range(size)]
    for i in range(size):
        for j in range(i + 1):
            a[i][j] = a[j][i] = ((x[i]*x[j] + y[i]*y[j])//2
                                 + (a[i-1][j-1] if j else 0))
    return a


def dets(a):
    """Bareiss pivots are leading minors, nonzero for positive definite a."""
    b = [r[:] for r in a]
    ds = [1]
    for i in range(len(b)):
        row = b[i]
        s = row[i]
        require(s > 0, 'nonpositive pivot', s)
        for h in range(i + 1, len(b)):
            low = b[h]
            for k in range(h, len(b)):
                q, r = divmod(s * low[k] - low[i]*row[k], ds[-1])
                require(not r, 'nonexact pivot')
                low[k] = b[k][h] = q
        ds.append(s)
    return ds


def inverse_h(x):
    """Use the power-series inverse, then reverse the rows."""
    t = [x[0]]
    for i in range(1, len(x) - 1):
        t.append(-x[0]*sum(x[j]*t[i-j] for j in range(1, i + 1)))
    return [t[:i+1][::-1] + [0]*(len(t)-1-i) for i in reversed(range(len(t)))]


def multiply(a, b):
    bt = tuple(zip(*b))
    return [[sum(map(int.__mul__, row, col)) for col in bt] for row in a]


def lags(x, y):
    return [sum(x[j]*x[j+h]+y[j]*y[j+h] for j in range(len(x)-h))
            for h in range(1, len(x))]


def test_pair(x, y):
    n = len(x)
    N, m = n-1, n//2
    require(n == len(y) == 2*m and set(x+y) <= {1, -1}, 'signs')
    require(x[0]*x[-1] == -y[0]*y[-1], 'endpoints')
    golay = not any(lags(x, y))
    g, gp = gram(x, y, N), gram(x, y[::-1], N)
    ds, dps = dets(g), dets(gp)
    inv = inverse_h(x)
    z = multiply(multiply(g, inv), multiply(gp, inv))
    identity = all(v == (m if i == j else 0) for i, row in enumerate(z)
                   for j, v in enumerate(row))
    tr = sum(row[i] for i, row in enumerate(z))
    determinant = ds[N]*dps[N] == m**N
    require(golay == identity == (determinant and tr == m*N), 'criterion', x, y)
    # Coefficients of -Y Y# / X modulo z^N, computed by long division.
    u = []
    for i in range(N):
        u.append(-x[0]*(sum(y[j]*y[N-i+j] for j in range(i+1))
                       + sum(x[i-j]*u[j] for j in range(i))))
    require(all(t % 2 for t in u), 'parity')
    require(4*tr == 3*n*N//2 + sum((N-i)*t*t for i, t in enumerate(u)), 'trace')
    require((tr == m*N) == all(abs(t) == 1 for t in u), 'equality case')
    if golay:
        require(all(dps[j]*ds[N] == m**j*ds[N-j] for j in range(N+1)), 'minors')
        # The matrix inputs ignore this last sign. The last lag now fails.
        require(lags(x[:-1] + (-x[-1],), y)[-1] != 0, 'endpoint control')
    return golay, determinant, tr == m*N


def poly_gcd(x, y, p):
    a, b = ([s % p for s in row] for row in (x, y))
    while b:
        q = pow(b[-1], -1, p)
        while len(a) >= len(b):
            c = q*a[-1] % p
            for j in range(len(b)):
                a[-j-1] = (a[-j-1] - c*b[-j-1]) % p
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return a


def p_profile(a, p, e):
    """Compute Smith valuations by unit pivots over successive local rings."""
    m = p**(e+1)
    b = [[v % m for v in row] for row in a]
    profile = []
    for depth in range(e+1):
        while b:
            pivot = next(((i, j) for i, r in enumerate(b)
                          for j, s in enumerate(r) if s % p), None)
            if pivot is None:
                break
            i, j = pivot
            row = b.pop(i)
            inv = pow(row.pop(j), -1, m)
            for h, r in enumerate(b):
                c = r.pop(j)*inv % m
                if c:
                    b[h] = [(v-c*w) % m for v, w in zip(r, row)]
            profile.append(depth)
        b = [[v//p for v in row] for row in b]
        m //= p
    require(not b, 'Smith valuation exceeds e')
    return profile


def smith(x, y, p):
    n, N = len(x), len(x)-1
    e = 0
    t = n//2
    while t % p == 0:
        t //= p
        e += 1
    require(e and not any(lags(x, y)), 'invalid Smith input')
    g = poly_gcd(x, y, p)
    d = n-len(g)
    dp = n-len(poly_gcd(x, y[::-1], p))
    defect = len(poly_gcd(g, g[::-1], p))-1
    require(defect == N-d-dp, 'common reciprocal part')
    v = p_profile(gram(x, y, N), p, e)
    vp = p_profile(gram(x, y[::-1], N), p, e)
    require(vp == [e-s for s in v[::-1]], 'dual Smith profiles')
    require(v.count(0) == d and v.count(e) == dp, 'degree counts')
    print('Smith', n, p, 'd,dprime,defect', d, dp, defect, 'profile', dict(Counter(v)))


def check_long(path):
    samples = {}
    for line in path.read_text().splitlines():
        p, w, length, f, states, active, a, b = json.loads(line)
        if len(f) == 1 and length in (10, 20, 26, 40):
            samples.setdefault(length, (a, b))
    for length in (10, 20, 26, 40):
        a, b = samples[length]
        parse = lambda row: tuple({'+': 1, '-': -1}[s] for s in row)
        x, y = map(parse, a)
        require(test_pair(x, y)[0] and len(x) == length, 'language control')
        smith(x, y, 13 if length == 26 else 5)
        if length == 10:
            other = tuple(map(parse, b))
            pair = []
            for r in range(2):
                expanded = ()
                for i, j in zip(x, y):
                    block = (x, y)[r] if i == j else other[r]
                    expanded += tuple(i*s for s in block)
                pair.append(expanded)
            require(test_pair(*pair)[0], 'length 100 composition')
            smith(*pair, 5)


def prime_checks():
    primes = [p for p in range(5, 74, 4)
              if all(p % i for i in range(2, isqrt(p)+1))]
    lower = {p: next(d for d in range(p) if p**(p-1-d) <= factorial(p-1))
             for p in primes}
    require(lower == {5:3, 13:5, 17:6, 29:8, 37:10, 41:11, 53:13, 61:15, 73:17},
            'prime cutoffs', lower)
    print('minimum degree from factorial', lower)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--max-length', type=int, default=6)
    parser.add_argument('--languages', type=Path)
    parser.add_argument('--alternating', action='store_true',
                        help='also normalize X[1] by multiplying both rows by (-1)^i')
    args = parser.parse_args()
    prime_checks()
    for n in range(2, args.max_length + 1, 2):
        count = Counter()
        for bits in product((1, -1), repeat=2*n-3):
            if args.alternating and bits[0] < 0:
                continue
            x = (1,) + bits[:n-1]
            y = (1,) + bits[n-1:] + (-x[-1],)
            count[test_pair(x, y)] += 1
        print('length', n, 'pairs', sum(count.values()), 'Golay/determinant/trace',
              dict(count), flush=True)
    if args.languages:
        check_long(args.languages)
    print('CPU seconds', round(process_time(), 4))


if __name__ == '__main__':
    main()
