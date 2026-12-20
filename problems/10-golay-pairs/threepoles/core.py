"""Exact arithmetic on the forced subproducts from threepoles.tex.

Gaps are encoded as powers of five. No frequency digit exceeds four.
The outer sign rotations are counted symbolically, not truncated.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
from pathlib import Path

from arithmetic import data, generate, label, patterns, triples

ROOT = Path(__file__).resolve().parent
SIMPLE = {4, 6, 7, 8, 9, 10}
FIVE = sorted(set(range(19)) - SIMPLE - {5})


def words():
    ans = list(generate())
    lines = ['triples ' + str(len(list(triples()))),
             'two directions ' + str(len(list(patterns())))]
    lines += [f'{i} {h} {r} {label(s)}'
              for i, s in enumerate(ans) for h, r in [data(s)]]
    assert '\n'.join(lines) + '\n' == (ROOT / 'words.txt').read_text()
    assert len(ans) == 19
    return ans


def negative_reverse(seq):
    return [-x for x in reversed(seq)]


def partner(a, b, p):
    picks = [c for c in (b, -b) if (a+c).numerator % p == 0]
    assert len(picks) == 1 and (a*a+1).numerator % p == 0
    return picks[0]


def five(s, i, k):
    """All signs and positions for a five-rotation core with k intervening H's."""
    j = 1 if i in (16, 17) else 0
    p = 17 if i in (14, 15) else 5
    q = 13 if i < 12 else (29 if i < 16 else 313)
    adj = int(i == 3)
    extra = s[:j] + s[j+5+adj:]
    for signs in product((1, -1), repeat=k+2):
        a, b = s[j] * signs[0], s[j+1] * signs[1]
        c = partner(a, s[j+2], p)
        d = partner(b, s[j+3], q)
        e = partner(c, s[j+4+adj], 5)
        f = list(map(F, signs[2:]))
        r = negative_reverse(f)
        h = [5**l for l in range(k+1)]
        gaps = (h + h[::-1]) * 2
        for pos in range(k if adj else 1):
            last = r[:]
            if adj:
                # The required sign is fixed by -1/4 = 1 in F_5.
                last[pos] *= F(-1, 4)
                assert (last[pos] - r[pos]).numerator % 5 == 0
            w = [a, *f, b, *r, c, *f, d, *last, e]
            assert tuple(abs(x) for x in w if abs(x) != 1) == s[j:j+5+adj]
            yield w, gaps, extra


def seven(k, v):
    for signs in product((1, -1), repeat=k+v+3):
        a, b, c = (F(t, d) for t, d in zip(signs, (2, 5, 13)))
        f = list(map(F, signs[3:3+k]))
        g = list(map(F, signs[3+k:]))
        left = [a, *f, b, *negative_reverse(f), -a, *g]
        half = [5**i for i in range(k+1)]
        gaps = half + half[::-1] + [5**(k+1+i) for i in range(v+1)]
        yield left + [c] + negative_reverse(left), gaps + gaps[::-1], ()


def matrix(w, gaps):
    """First column as integer polynomials divided by a common denominator."""
    assert len(gaps)+1 == len(w)
    a, b, d = [1], [0], 1
    for x, l in reversed(list(zip(w, [*gaps, 0]))):
        u, q = x.numerator, x.denominator
        d *= q
        a.extend([0]*l)
        b = [0]*l + b
        a, b = ([q*v-u*y for v, y in zip(a, b)],
                [u*v+q*y for v, y in zip(a, b)])
    g = gcd(d, *a, *b)
    return d//g, [x//g for x in a], [x//g for x in b]


def measures(w, gaps, extra):
    d, a, b = matrix(w, gaps)
    z = [abs(x) for x in a+b if x]
    for x in extra:
        z = [v*t for v in z for t in (x.numerator, x.denominator)]
        d *= x.denominator
    n = prod(1+x*x for x in [*w, *extra])
    assert sum(t*t for t in z) == d*d*n
    single = F(len(z) + z.count(d), 2)
    def bound(k):
        return F(sum(abs((k*t+d) % (2*d) - d) for t in z), d)
    # The displayed multipliers are sufficient. Each is an odd integer.
    ks = (1, 3, 5, 7, 15, 33, 77, 161)
    val, k = min((bound(k), k) for k in ks)
    return n, single, k, val


def summary(rows, expect):
    classes = Counter(measures(*r) for r in rows)
    assert classes and all((min(n1, mass) < n) == expect
                           for n, n1, k, mass in classes)
    return ' | '.join(f'{cnt} x {n} {n1} {k} {mass}'
                      for (n, n1, k, mass), cnt in sorted(classes.items()))


def order(a, p):
    return next(i for i, x in enumerate(a) if x % p)


def check_local(i, w, g):
    d, a, b = matrix(w, g)
    if i in (14, 16, 17):
        assert d % 5 == 0
        h = 2 if i == 16 else 1
        assert [order(x, 5) for x in (a, b, a[::-1], b[::-1])] == [h]*4
    elif i in (13, 15, 18):
        assert d == (8 if i == 13 else 16)
        assert sum(x*x for x in a+b) == (170 if i == 13 else 680)
    elif i in (0, 2, 12):
        assert d == 4
        assert sum(x*x for x in a+b) == {0:68, 2:40, 12:34}[i]
        h = 2 if i == 12 else 1
        mask = lambda row: sum((x % 2) << j for j, x in enumerate(row))
        z = 1 if i == 12 else 5
        assert [mask(x) for x in (a, b, b[::-1], a[::-1])] == [
            z << (2*h), z << h, z << h, z]
        if i in (0, 2):
            # Second row of U D H/2 in increasing order. The left
            # calculation is its transposed counterpart.
            for x, y in ((b, a[::-1]), ([-t for t in b[::-1]], a[::-1])):
                for e in (1, -1):
                    pair = [(u+e*v, v-e*u) for u,v in zip(x+[0], [0]+y)]
                    assert all(u % 2 == v % 2 == 0 for u,v in pair)
                    assert sorted(mask([uv[j]//2 for uv in pair]) for j in (0,1)) == (
                        [23,29] if i == 2 else [19,25])


def run():
    seq = words()
    print('case k [v] : count x norm singleton_bound odd_multiplier residue_bound')
    for i in FIVE:
        for k in range(int(i == 3), 3):
            cases = list(five(seq[i], i, k))
            fail = k > 0 or i in (1, 11)
            print(i, k, ':', summary(cases, fail))
            if not fail:
                for w, g, _ in cases:
                    check_local(i, w, g)
    for v in (0, 1):
        print(5, 1, v, ':', summary(seven(1, v), True))
    for w, _, _ in seven(0, 0):
        d, a, b = matrix(w, [1]*6)
        assert d == 8 and sum(x*x for x in a+b) == 170
    print('Local matrix checks passed.')


if __name__ == '__main__':
    run()
