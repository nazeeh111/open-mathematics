"""Release check. Reproduce the second review's one-row samples (seed 0xa914).

Enumerate all proper signed residues by the two choices of origin. Independently
minimize the integer area multiplier over the admissible orders. This check uses
small moduli for its oracle. The public tests do not enumerate inverse residues.
"""
from itertools import product
from math import gcd
from random import Random

import inverse_areas as areas


def multiplier(x, y, a, b, k):
    """Smallest sufficient multiplier times p, from the statement alone."""
    p = a*b
    costs = []
    for (X, Y), (m, c), sig, tau in product(
            ((x, y), (y, x)), ((a, b), (b, a)), (1, -1), (1, -1)):
        if (tau*X % c, tau*Y % c) != (k, 1):
            continue
        r, s = sig*X % m, sig*Y % m
        if r*s != k:
            continue
        f = next(t for t in range(1, m) if c*t % m == r)
        inv = next(t for t in range(1, c) if m*t % c == 1)
        A, B = c*(m-f), m*inv
        for u, v in ((A, B), (p-A, p-B)):
            costs.append(p + 4*s*max(u, v))
    return min(costs)


def check():
    rng, seen = Random(0xa914), set()
    ties = nonminimal = 0
    for _ in range(10000):
        m, c = rng.sample(range(2, 42), 2)
        if gcd(m, c) != 1:
            continue
        r = rng.randrange(1, min(m, c))
        s = rng.randrange(1, min(m, 1 + (c-1)//r))
        k, p = r*s, m*c
        sig, tau = rng.choice((1, -1)), rng.choice((1, -1))
        # Each of the two chosen congruences has one solution in a period.
        X = next(x for x in range(sig*r % m, p, m) if x % c == tau*k % c)
        Y = next(y for y in range(sig*s % m, p, m) if y % c == tau % c)
        if rng.randrange(2):
            X, Y = Y, X
        a, b = sorted((m, c))
        key = (a, b, X, Y, k)
        if key in seen:
            continue
        seen.add(key)
        ties += r+s == m or k+1 == c
        nonminimal += r+s > m

        base = 10**17*p
        H = base + Y
        numerator = base**2 * multiplier(X, Y, a, b, k)
        # First W = X + ip with pWH >= numerator.
        i = -((p*H*X - numerator) // (p*p*H))
        W = X + i*p
        assert p*H*(W-p) < numerator <= p*H*W
        assert not areas.one_row_sufficient(W-p, H, a, b, k)
        assert not areas.one_row_sufficient(W+p, H-p, a, b, k)
        n, rem = divmod(W*H, p)
        assert rem == k == areas.waste(W, H, a, b)
        for x, y, u, v in ((W, H, a, b), (H, W, b, a)):
            assert areas.one_row_sufficient(x, y, u, v, k)
            for count in (1, n-1, n, n+1):
                assert areas.decide(x, y, u, v, count) is (count <= n), key

    assert (len(seen), ties, nonminimal) == (5760, 980, 334)
    print("distinct residue cases", len(seen), "ties", ties, "nonminimal", nonminimal)
    print("five-input comparisons at 1, n-1, n and n+1 in both orders", 8*len(seen))


if __name__ == "__main__":
    check()
