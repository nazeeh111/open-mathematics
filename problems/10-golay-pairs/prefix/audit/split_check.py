#!/usr/bin/env python3
"""Check the kernel refinement. Run python3 -B split_check.py [--languages records/words.jsonl]."""
from argparse import ArgumentParser
from itertools import product, permutations
from pathlib import Path
from time import process_time
import json

from matrix_check import gram, dets, require, multiply
from verify import rank, prime_root, conv, primitive, check_filter


def matrices(a, b, n):
    # M(t) = X - tY for X = L(A)J and Y = L(B).
    x = [[a[i+j+1-n] if i+j+1 >= n else 0 for j in range(n)] for i in range(n)]
    y = [[b[i-j] if i >= j else 0 for j in range(n)] for i in range(n)]
    return x, y


def factor_control(a, b):
    """Check the order of the noncommuting factors on integer matrices."""
    n = len(a)
    h, y = matrices(a, b, n)
    x = [row[::-1] for row in h]
    # Series for T = X^{-1}Y, with A_0 a unit sign.
    quotient = []
    for i in range(n):
        quotient.append(a[0]*(b[i]-sum(a[k]*quotient[i-k] for k in range(1, i+1))))
    s = matrices(quotient, b, n)[0]
    trans = lambda z: [list(col) for col in zip(*z)]
    require(s == trans(s), 'symmetry')
    require([row[::-1] for row in multiply(x, s)] == y, 'XSJ = Y')
    t = 2
    z = [[int(i == j)-t*s[i][j] for j in range(n)] for i in range(n)]
    m = [[h[i][j]-t*y[i][j] for j in range(n)] for i in range(n)]
    require([row[::-1] for row in multiply(x, z)] == m, 'X(I-tS)J')
    require(multiply(m, h) == multiply(h, trans(m)), 'intertwining')
    sq = multiply(s, s)
    for i in range(n):
        sq[i][i] += 1
    require(multiply(multiply(x, sq), trans(x)) ==
            [[2*v for v in row] for row in gram(a, b, n)], 'Gram factorization')
    # A deliberately misordered product is a negative control.
    return multiply(z, h) != m


def gaussian(a, b):
    n = len(a)
    x, y = matrices(a, b, n)
    real = imag = 0
    for indices in permutations(range(n)):
        inversions = sum(ci > cj for i, ci in enumerate(indices) for cj in indices[i+1:])
        r, s = (-1)**inversions, 0
        for i, j in enumerate(indices):
            u, v = x[i][j], -y[i][j]
            r, s = r*u-s*v, r*v+s*u
        real += r
        imag += s
    for _ in range(n):
        require((real-imag) % 2 == 0, 'division by 1+i', a, b)
        real, imag = (real+imag)//2, (imag-real)//2
    require(real*real + imag*imag == dets(gram(a, b, n))[-1], 'norm', a, b)


def nullity(a, b, p, t, n):
    x, y = matrices(a, b, n)
    return n - rank([[u-t*v for u, v in zip(r, s)] for r, s in zip(x, y)], p)


def modular_det(a, b, p, t, n):
    x, y = matrices(a, b, n)
    m = [[(u-t*v) % p for u, v in zip(r, s)] for r, s in zip(x, y)]
    out = 1
    for j in range(n):
        h = next((i for i in range(j, n) if m[i][j]), None)
        if h is None:
            return 0
        if h != j:
            out = -out
            m[j], m[h] = m[h], m[j]
        out = out*m[j][j] % p
        inv = pow(m[j][j], -1, p)
        for i in range(j+1, n):
            c = m[i][j]*inv % p
            if c:
                for k in range(j+1, n):
                    m[i][k] = (m[i][k]-c*m[j][k]) % p
    return out


def next_letter(a, b, d, p, lam):
    t = lam*b[0]*pow(a[0], -1, p) % p
    x = [v*pow(a[0], -1, p) % p for v in a]
    y = [v*pow(b[0], -1, p) % p for v in b]
    minor = modular_det(x, y, p, t, d-1)
    require(minor, 'zero leading interpolation determinant')
    for da, db in ((0, 0), (1, 0), (0, 1), (-1, -1)):
        u, v = x[:], y[:]
        u[d] += da
        v[d] += db
        det = modular_det(u, v, p, t, d+1)
        require((det + t*(da-db)*minor) % p == 0, 'last row update', d, p)


def split(a, b, w, p, lam):
    d = len(w)-1
    require(primitive(w, p), 'primitive control', p, w)
    next_letter(a, b, d, p, lam)
    if d > 1:
        require(nullity(a, b, p, lam, d-1) == 0, 'interpolation', p, w)
    for h in (0, 1, 2, 5):
        n = d+h
        pos = nullity(a, b, p, lam, n)
        neg = nullity(a, b, p, -lam, n)
        require((pos, neg) == ((h+1)//2, h//2), 'split', p, w, h, pos, neg)
    # Inflate W by a common factor g=1+sign*z^s. It is self-reciprocal
    # for sign=1, anti-reciprocal for sign=-1. The adjusted root is sign*lam.
    for s in range(1, 5):
        for sign in (-1, 1):
            g = [1] + [0]*(s-1) + [sign]
            inflated = conv(w, g)
            aw = conv(a, inflated[::-1])
            bw = conv(b, inflated)
            require(all((x-sign*lam*y) % p == 0 for x, y in zip(aw, bw)), 'inflation')
            predicted = s//2 if sign == 1 else (s-1)//2
            got = nullity(a, b, p, sign*lam, d+s-1)
            require(got == predicted, 'common factor', p, w, s, sign, got)
            plus = sum(inflated) % p
            minus = sum((-1)**i*c for i, c in enumerate(inflated)) % p
            require(got or not plus or not minus, 'common root', p, w, s, sign)


def count_divisible(a, p, k):
    """Count Smith entries divisible by p^k via successive unit pivots."""
    m = p**k
    b = [[v % m for v in row] for row in a]
    for _ in range(k):
        while b:
            pivot = next(((i, j) for i, row in enumerate(b)
                          for j, v in enumerate(row) if v % p), None)
            if pivot is None:
                break
            i, j = pivot
            lead = b.pop(i)
            inv = pow(lead.pop(j), -1, m)
            for i, row in enumerate(b):
                scale = row.pop(j)*inv % m
                if scale:
                    b[i] = [(s-scale*t) % m for s, t in zip(row, lead)]
        b = [[v//p for v in row] for row in b]
        m //= p
    return len(b)


def roots(p, levels):
    t = prime_root(p)
    for k in range(1, levels+1):
        m = p**(k-1)
        t = next(t+h*m for h in range(p) if ((t+h*m)**2+1) % (m*p) == 0)
        yield t


def prime_powers(a, b, n, p, levels):
    x, y = matrices(a, b, n)
    g = gram(a, b, n)
    counts = []
    for k, t in enumerate(roots(p, levels), 1):
        total = count_divisible(g, p, k)
        split_counts = []
        for root in (t, -t):
            matrix = [[u-root*v for u, v in zip(r, s)] for r, s in zip(x, y)]
            split_counts.append(count_divisible(matrix, p, k))
        plus, minus = split_counts
        require(plus+minus == total and abs(plus-minus) <= 1,
                'prime power', n, p, k, total, split_counts)
        counts.append((total, plus, minus))
    return counts


def direct_prefixes(n, p):
    """Enumerate primitive polynomials, then force B letter by letter."""
    prefixes, complete = {}, {}
    root = prime_root(p)
    for d in range(1, n):
        for t in (root, p-root):
            inv = pow(t, -1, p)
            for interior in product(range(p), repeat=d-1):
                w = (1,) + interior + (t,)
                if not primitive(w, p):
                    continue
                for signs in product((-1, 1), repeat=n-1):
                    a = (1,) + signs
                    b = []
                    for k in range(n):
                        v = inv*sum(a[k-i]*w[d-i] for i in range(min(d, k)+1))
                        v -= sum(b[k-i]*w[i] for i in range(1, min(d, k)+1))
                        v %= p
                        if v not in (1, p-1):
                            break
                        b.append(1 if v == 1 else -1)
                        if k < d:
                            continue
                        pair = (a[:k+1], tuple(b))
                        if pair in prefixes:
                            require(prefixes[pair] == (d, t, w), 'prefix uniqueness', pair)
                            continue
                        prefixes[pair] = d, t, w
                        left, right = conv(pair[0], w[::-1]), conv(pair[1], w)
                        if all((x-t*y) % p == 0 for x, y in zip(left, right)):
                            complete[pair] = d
    return prefixes, complete


def full_bound(a, b, p, degree, limits, periodic=False):
    n = len(a)
    size = n+max(limits)
    x, y = (list(z) + (list(z) if periodic else [0]*n) for z in (a, b))
    g = gram(x, y, size)
    for cutoff in limits:
        width = n+cutoff
        r = rank([row[:width] for row in g[:width]], p)
        exists = degree is not None and degree <= cutoff
        require((r <= cutoff) == exists, 'finite bound', p, n, degree, cutoff, r)
        if exists:
            require(r == degree, 'finite rank', p, degree, r)


def inert_controls(n=6):
    """Factor every Gram determinant through n for normalized sign rows."""
    tested = misordered = 0
    seen = set()
    for j in range(1, n+1):
        for signs in product((-1, 1), repeat=2*j-2):
            a, b = (1,)+signs[:j-1], (1,)+signs[j-1:]
            if j <= 4:
                misordered += factor_control(a, b)
            value = dets(gram(a, b, j))[-1]
            tested += 1
            for t in range(2, value+1):
                if t*t > value:
                    break
                while value % t == 0:
                    seen.add(t)
                    value //= t
            if value != 1:
                seen.add(value)
    require(all(q % 4 != 3 for q in seen), 'inert prime divisors', seen)
    require(n < 2 or misordered > 0, 'misordered factor test did not discriminate')
    print('factored determinants', tested, 'distinct primes', sorted(seen),
          'misordered products rejected', misordered)


def binary_controls(n=6, p=5):
    prefixes, complete = direct_prefixes(n, p)
    root = prime_root(p)
    ranks = {((), ()): 0}
    jumps = 0
    for j in range(1, n+1):
        for signs in product((-1, 1), repeat=2*j-2):
            a, b = (1,) + signs[:j-1], (1,) + signs[j-1:]
            g = gram(a, b, j)
            r = rank(g, p)
            ranks[a, b] = r
            previous = ranks[a[:-1], b[:-1]]
            positive = nullity(a, b, p, root, j)
            negative = nullity(a, b, p, -root, j)
            require(positive+negative == j-r and abs(positive-negative) <= 1,
                    'kernel difference', a, b)
            if r < j:
                require(r-previous in (0, 2), 'singular increment', a, b)
                jumps += (r-previous == 2)
            found = prefixes.get((a, b))
            require((r == previous) == bool(found) == (r < j and dets(g)[r] % p != 0),
                    'prefix criterion', a, b, r, previous, found)
            if found:
                require(found[0] == r, 'primitive degree', a, b, found)
            full_bound(a, b, p, complete.get((a, b)), range(j) if j <= 4 else [j-1])
    print('normalized binary prefixes', len(ranks)-1, 'primitive plateaus',
          len(prefixes), 'singular jumps by two', jumps, 'complete words', len(complete))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--languages', type=Path)
    path = parser.parse_args().languages
    inert_controls()
    binary_controls()
    exact = 0
    for n in range(1, 5):
        for row in product((-1, 1), repeat=2*n-2):
            gaussian((1,) + row[:n-1], (1,) + row[n-1:])
            exact += 1
    # Integral controls with 1+t^2 divisible by p^4.
    for p in (5, 13, 61):
        t = list(roots(p, 4))[-1]
        x, y = [1, 0, t] + [0]*4, [1, 0, -t] + [0]*4
        counts = prime_powers(x, y, 7, p, 4)
        require(all(v == 5 for v, u, w in counts), 'synthetic lift')
        print('power-four control', p, counts)
    tested = 0
    for p in (5, 13, 61):
        for d in (1, 2, 3, 4, 5, 8, 13, 14, 15, 16):
            lam = (-1)**d*prime_root(p) % p
            w = [1] + [0]*(d-1) + [lam]
            f = [1, 2, 0, 1, 3, 2]
            a = conv(w, f)
            b = [v*pow(lam, -1, p) % p for v in conv(w[::-1], f)]
            split(a, b, w, p, lam)
            tested += 1
    inputs = set()
    if path:
        for line in path.read_text().splitlines():
            p, w, n, f, count, live, pair, second = json.loads(line)
            key = p, len(w)-1
            if key in inputs:
                continue
            inputs.add(key)
            a, b = [[{'+':1, '-':-1}[s] for s in row] for row in pair]
            check_filter((a, b), w, p)
            if key == (5, 4):
                alternate = [[{'+':1, '-':-1}[s] for s in row] for row in second]
                outer = [[], []]
                for x, y in zip(a, b):
                    for k in (0, 1):
                        block = (a, b)[k] if x == y else alternate[k]
                        outer[k].extend(x*v for v in block)
                counts = prime_powers(*outer, 99, 5, 3)
                require([v for v, u, h in counts] == [95, 50, 0], 'length 100 profile')
                print('length 100 at 5', counts)
            d = len(w)-1
            for periodic in (False, True):
                full_bound(a, b, p, d, [d-1, d, n-1], periodic)
            # Repeat complete signs to provide at least d+5 coefficients.
            split(a*2, b*2, w, p, prime_root(p))
    print('exact Gaussian controls', exact, 'synthetic series', tested,
          'binary degree-prime classes', len(inputs), 'common-factor cases',
          8*(tested+len(inputs)))
    print('CPU seconds', round(process_time(), 4))


if __name__ == '__main__':
    main()
