"""Check actual sign pairs, the terminal factors and the four power sums."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import sys

from positions import alternatives, split
from delays import column, force, initial, projected, signed
from magnitudes import odd, primes

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from deflate import pair_from_quads, variants
from rational_lattice import extract

X = (0, 1, 3, 6, 7, 10, 12, 13)
Y = (0, 1, 4, 5, 6, 8, 9, 12, 13)


def binary(n, a, b, p):
    x, y = ([1-2*((u >> j) & 1) for j in range(n)] for u in (a, b))
    for d in range(1, n):
        assert sum(x[i]*x[i+d] + y[i]*y[i+d] for i in range(n-d)) == 0
    t = extract(x, y)
    nonzero = [i for i, value in enumerate(t) if value]
    assert nonzero[-1] == n-2 and abs(t[-1]) == 1
    w = tuple(t[i] for i in nonzero[:-1])
    steps = [j-i for i, j in zip(nonzero, nonzero[1:])]
    start, g, end = nonzero[0]+1, steps[:-1], steps[-1]
    assert start+sum(g)+end == n-1
    for q in {r for x in w for r in primes(odd(x.denominator))}:
        for group in alternatives(tuple(map(abs, w)), q):
            def valid(option):
                eq, signs = option
                return (all(sum(i*j for i, j in zip(row, g)) == 0 for row in eq)
                        and all((w[i]*w[j] > 0) == (s == 1) for i, j, s in signs))
            assert any(map(valid, group))
    seq = tuple((x.numerator, x.denominator) for x in w)
    if n == 10:
        assert force(initial(2, []), 0, seq, 2) == (((1, 1),),)
    upper, lower = column(seq, g)
    assert all(abs(x) == prod(y for _, y in seq) for x in (*upper.values(), *lower.values()))
    places = list(upper)+[start+i for i in lower]
    assert sorted(places+[n-1-j for j in places]) == list(range(n))
    assert projected(tuple((i,) for i in upper), tuple((i,) for i in lower), p, n)


def direct(word, gaps):
    """Dense multiplication from left to right with all four entries."""
    matrix = [[[1], [0]], [[0], [1]]]
    scale = 1
    for (u, d), g in zip(word, [0, *gaps], strict=True):
        scale *= d
        for row in matrix:
            left, right = row[0]+[0]*g, [0]*g+row[1]
            row[0] = [d*x+u*y for x, y in zip(left, right)]
            row[1] = [d*y-u*x for x, y in zip(left, right)]
    assert all(x in (0, scale, -scale) for row in matrix for poly in row for x in poly)
    return tuple(tuple(j for j, x in enumerate(row[0]) if x) for row in matrix)


def factors():
    for end in (False, True):
        base = "1 1/2 2/5 5/29 121/433 22/41 4/5 1/2 1"
        gaps = [3, 2, 1, 1, 1, 1, 1, 3]
        seq = tuple(map(F, base.split()))
        if end:
            seq = seq[::-1]
            gaps.reverse()
        w = (F(1), F(1, 2), F(1), *seq)
        links = []
        for q in (5, 29, 41, 433):
            s, t, _ = split(w, q)
            for j in t:
                a, b = max(i for i in s if i < j), min(i for i in s if i > j)
                links.append((a, b, 1 if (w[a]+w[b]).numerator % q == 0 else -1))
        count = 0
        out = set()
        for word in signed(w, links):
            p = direct(word[:3], [1, 1])
            q = direct(word[3:], gaps)
            assert set(p) == {(0, 1, 2), (0, 2)}
            assert X in q
            assert Y in q or tuple(13-x for x in Y[::-1]) in q
            out.add((p, q))
            count += 1
        assert (count, len(out)) == (64, 8)
        print("factors", "reversed" if end else "forward", count, len(out))


def moments():
    u, v = (tuple((2*j-13) % 17 for j in row) for row in (X, Y))
    exponents = (2, 4, 6, 8)
    tab = {(z, k, b): sum(pow(x+b, k, 17) for x in z) % 17
           for z in (u, v) for k in exponents for b in range(17)}
    count = Counter()
    for a, e in product(range(9), range(17)):
        def half(row, x, shift, k):
            offsets = (a+e, a-e, -a+e, -a-e, shift)
            return sum(tab[row, k, (x+j) % 17] for j in offsets)
        for x, y in product(range(17), repeat=2):
            for k in exponents:
                val = (half(u, x, e, k)+half(v, y, -e, k)) % 17
                if k == 2:
                    assert val == (6*x*x+11*y*y+7*y+15+(2-x-y)*e) % 17
                if val:
                    break
                count[k] += 1
    remaining = [count[k] for k in exponents]
    assert remaining == [2448, 144, 7, 0]
    print("moments", *remaining)


if __name__ == "__main__":
    for n, seed, p in [(10, "P P -P Q Q*", 5),
                       (26, "P P P Q -P P P -Q -P P -P Q Q*", 13)]:
        pairs = set(variants(pair_from_quads(seed.split()), n))
        for a, b in pairs:
            binary(n, a, b, p)
        print("binary", n, len(pairs))
    factors()
    moments()
