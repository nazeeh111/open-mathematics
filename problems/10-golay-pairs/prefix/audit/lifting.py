"""Check the first failure and the lifting threshold without interpolation."""
from collections import Counter
from itertools import product
from math import factorial
from pathlib import Path
import json
import sys

from matrix_check import gram, dets, require, lags, poly_gcd
from split_check import count_divisible, direct_prefixes, roots
from verify import conv, rank


def satisfies(a, b, w, root, m, width):
    return all((x-root*y) % m == 0 for x, y in
               zip(conv(a, w[::-1])[:width], conv(b, w)[:width]))


def lifts(a, b, w, p, t, k, width):
    """Brute force, for one level beyond the prime field."""
    require(k == 2, 'brute force level')
    z = next(u for u in range(t, p*p, p) if (u*u+1) % (p*p) == 0)
    for v in product(range(p), repeat=len(w)-2):
        h = (1,) + tuple(x+p*y for x, y in zip(w[1:], v)) + (z,)
        if satisfies(a, b, h, z, p*p, width):
            yield h


def binary():
    p = 5
    prefixes = direct_prefixes(6, p)[0]
    counts = Counter()
    for (a, b), (d, root, w) in prefixes.items():
        j = len(a)
        g = gram(a, b, j)
        h = list(lifts(a, b, w, p, root, 2, j))
        ok = count_divisible(g, p, 2) == j-d
        require(len(h) == int(ok), 'lift or count failure', a, b, h, ok)
        counts[ok] += 1
        if ok:
            require(dets(g)[j] % (25**(j-d)) == 0, 'prime power determinant')
        # Force a first failure in position j at the given filter.
        x, y = a+(1,), b+(1,)
        if satisfies(x, y, w, root, p, j+1):
            y = b+(-1,)
        require(not satisfies(x, y, w, root, p, j+1), 'first mismatch')
        order = 2*j-d
        x += (1,)*(order-len(x))
        y += (-1,)*(order-len(y))
        for size in range(d, order+1):
            require(rank(gram(x, y, size), p) == d+2*max(0, size-j),
                    'rank recovery', size, d, j, x, y)
    print('binary lift counts modulo 25', dict(counts), 'recovery tests', len(prefixes))
    require(all(counts[t] for t in (False, True)), 'missing controls')


def synthetic():
    counts = Counter()
    for p in (5, 13, 17):
        z = list(roots(p, 4))[-1]
        for d in (1, 2, 3, 5, 7):
            for ell in (d, d+1, d+4):
                for expected in (1, 2, 3):
                    # The first d equations fix W=1+z X^d.
                    # Change the prescribed next coefficient by p^expected.
                    # Use doubled Gram matrices for these nonsign controls.
                    n = ell+3
                    a, b = [0]*n, [0]*n
                    a[0] = b[0] = 1
                    a[d], b[d] = z, -z
                    b[ell] += p**expected
                    m = [[sum(a[i-h]*a[j-h]+b[i-h]*b[j-h] for h in range(min(i, j)+1))
                          for j in range(n)] for i in range(n)]
                    for k in range(1, 5):
                        good = count_divisible(m, p, k) == n-d
                        require(good == (k <= expected), 'threshold', p, d, ell, k, expected)
                        counts[k, good] += 1
    print('synthetic levels', dict(sorted(counts.items())))


def long_tests(path):
    x, y = None, None
    for record in path.read_text().splitlines():
        p, w, n, f, _, _, a, b = json.loads(record)
        if (p, n, len(w)) == (5, 10, 5):
            parse = lambda rows: [[1 if x=='+' else -1 for x in row] for row in rows]
            x, y = parse(a)
            alt = parse(b)
            break
    require(x and not any(lags(x, y)), 'length ten')
    pair = [[], []]
    for i, j in zip(x, y):
        for a in range(2):
            block = (x, y)[a] if i == j else alt[a]
            pair[a].extend(i*s for s in block)
    require(not any(lags(*pair)), 'length one hundred')
    for u, v in ((x, y), tuple(pair)):
        n = len(u)
        for b in (v, v[::-1]):
            m = n//2
            g = poly_gcd(u, b, 5)
            defect = len(poly_gcd(g, g[::-1], 5))-1
            d = n-len(g)
            q = gram(u, b, n-1)
            extra = 1+d
            pad = [0]*extra
            full = gram(u+pad, b+pad, n+d)
            for i in range(n-1, len(full)):
                require(all(x == n*(i == j) for j, x in enumerate(full[i])), 'zero extension')
            require(count_divisible(q, 5, 1) == n-1-d, 'first rank')
            k = 1 if n == 10 else 2
            require((count_divisible(q, 5, k) == n-1-d) == (not defect), 'defect lift')
            ds = dets(q)
            require(all(0 < h <= factorial(i) and h % 5**max(i-d, 0) == 0
                        for i, h in enumerate(ds)), 'factorial or divisibility')
            print('Golay', n, 'degree', d, 'defect', defect, 'full lift', not defect)


if __name__ == '__main__':
    binary()
    synthetic()
    long_tests(Path(sys.argv[1]))
