"""Direct checks of the multiplicative convolution and its finite system.

Run with Python 3.10+ without -O. Tiny systems are diagnostics for the
identities in the paper. The contraction estimate is asymptotic.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement as tuples
from math import gcd, pi, prod, sin, sqrt
from functools import lru_cache

ALPHA = (1-1/sqrt(3))/2


def solve(matrix, rhs):
    """Elimination with partial pivoting, also used over the rationals."""
    a = [list(row)+[y] for row, y in zip(matrix, rhs)]
    for i in range(len(a)):
        t = max(range(i, len(a)), key=lambda j: abs(a[j][i]))
        a[t], a[i] = a[i], a[t]
        pivot = a[i][i]
        assert pivot
        a[i] = [x/pivot for x in a[i]]
        for j, row in enumerate(a):
            if i != j:
                a[j] = [x-row[i]*y for x, y in zip(row, a[i])]
    return [row[-1] for row in a]


def test(U, primes, depth, exact):
    def b(k):
        if exact:
            return F((k % 5) + 1, 5)
        return sin(2*pi*ALPHA*k)

    def s(k):
        return b(k)/k

    # Keep prime factors with multiplicity and include the empty product.
    pool = [(prod(tup), prod(b(q) for q in tup), level)
            for level in range(depth+1) for tup in tuples(primes, level)]

    @lru_cache(None)
    def kernel(u, v, l):
        return sum((wt*s(v*k) for k, wt, level in pool
                    if l == level and gcd(k, u) == 1), F(0))

    coeff = defaultdict(lambda: F(0))
    for m in range(1, U+1):
        matrix, rhs = [], []
        for r in range(depth):
            matrix.append([kernel(m, 1, n-r) for n in range(1, depth+1)])
            rhs.append(int(m == 1 and r == 0) -
                       sum(kernel(u, m//u, n-r)*coeff[u, n]
                           for u in range(1, m) if m % u == 0
                           for n in range(1, depth+1)))
        for n, v in enumerate(solve(matrix, rhs), 1):
            coeff[m, n] = v
    support = {F(u, j): w*coeff[u, l]
               for j, w, l in pool if l
               for u in range(1, U+1) if gcd(u, j) == 1}
    count, linear, repeated = 0, 0, 0
    for t, bt, r in pool + [(11, 0, 1)]:
        for m in range(1, U*2+2):
            if gcd(m, t) != 1:
                continue
            x = F(m, t)
            direct = F(0)
            for z, c in support.items():
                ratio = x/z
                if ratio.denominator == 1:
                    direct += c*s(ratio.numerator)
            via = bt*sum(kernel(u, m//u, n-r)*coeff[u, n]
                         for u in range(1, U+1) if m % u == 0
                         for n in range(1, depth+1))
            tol = 0 if exact else 1e-9
            assert abs(via-direct) <= tol, (m, t, via, direct)
            count += 1
            if any(t % (q*q) == 0 for q in primes):
                repeated += 1
            if m <= U and r < depth:
                assert abs(direct-int(x == 1)) <= tol, (x, direct)
                linear += 1
    print(f"U={U} primes={primes} depth={depth} exact={exact}"
          f" comparisons={count} repeated={repeated} solved={linear}")


if __name__ == "__main__":
    for args in [(1, [2], 1), (4, [2, 3], 3), (9, [2, 3, 5], 4)]:
        for choice in [True, False]:
            test(*args, choice)
