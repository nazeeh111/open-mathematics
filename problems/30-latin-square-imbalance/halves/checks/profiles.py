"""Formula checks for the four-block construction, using only the standard library.

No numerical test is used as a proof of an asymptotic statement.
Run with assertions enabled. The complete order-88 computation is in order88.cpp.
"""
from cmath import exp
from collections import Counter
from itertools import combinations, product
from math import gcd, pi, prod, sqrt
from random import Random


def folded_powers(p):
    """Return a generator and the ranks 1,...,m in exponent coordinates."""
    m = (p - 1) // 2
    for g in range(2, p):
        ranks = [min(x, p-x) for x in (pow(g, j, p) for j in range(m))]
        if sorted(ranks) == list(range(1, m+1)):
            return g, ranks
    raise ValueError(p)


def units(m):
    return [a for a in range(1, m) if gcd(a, m) == 1]


def distance(y, z):
    return sum(abs(u-v) for u, v in zip(y, z))


def sample_tables(p, rng):
    _, ranks = folded_powers(p)
    m = len(ranks)
    n = 2*m
    residues = range(m)
    parameters = list(product(residues, units(m), units(m), (1, -1)))
    if p == 5:
        # All assignments, including equivalent descriptions.
        cases = product(combinations(range(n), m), product(parameters, repeat=4))
    else:
        cases = [(sorted(rng.sample(range(n), m)), rng.choices(parameters, k=4))
                 for _ in range(8)]
        for rank_set in (range(m), range(0, n, 2)):
            cases.append((rank_set, rng.choices(parameters, k=4)))

    def rank(index, sign):
        return ranks[index % m] - 1 if sign == 1 else m - ranks[index % m]

    def entry(i, r, j, s):
        c, u, v, sign = modes[2*i+j]
        return sets[i ^ j][rank(c + r*u + s*v, sign)]

    def profile(row, column, alpha, beta):
        # Express the B argument as x + d*z when z is the A argument.
        a = column
        b = 1 - a
        ca, ua, va, sign_a = modes[2*a+column]
        cb, ub, vb, sign_b = modes[2*b+column]
        d = vb * pow(va, -1, m) % m
        rows = (alpha, beta)
        x = (cb + ub*rows[b] - d*(ca+ua*rows[a])) % m
        total = sum(abs(sets[0][rank(z, sign_a)]-sets[1][rank(x+d*z, sign_b)])
                    for z in residues)
        assert total == distance(row[column*m:(column+1)*m],
                                 table[m+beta][column*m:(column+1)*m])
        return x, total

    number = 0
    for A, modes in cases:
        sets = (list(A), sorted(set(range(n))-set(A)))
        table = [[entry(i, r, j, s) for j in range(2) for s in residues]
                 for i in range(2) for r in residues]
        assert all(sorted(x) == list(range(n)) for x in table)
        assert all(sorted(x) == list(range(n)) for x in zip(*table))
        W = sum((2*sum(x < t for x in A) - t)**2 for t in range(1, n+1))
        for alpha in residues:
            first = table[alpha]
            total = 0
            indices = {}
            for beta in residues:
                x, d0 = profile(first, 0, alpha, beta)
                y, d1 = profile(first, 1, alpha, beta)
                indices[x] = y
                assert d0+d1 == distance(first, table[m+beta])
                total += d0+d1
            assert len(indices) == m
            v = (indices[1] - indices[0]) % m
            assert gcd(v, m) == 1
            assert all(indices[i] == (indices[0]+i*v) % m for i in residues)
            assert 3*total == m*(n*n-1) + 3*W

        triple, sum_gap = 0, 0
        a = (n*(n+1)-2)//3
        for i, row in enumerate(table):
            ds = [distance(row, other) for other in table]
            assert all(d % 2 == 0 for d in ds)
            assert 3*sum(ds) == n**3-n
            for d in ds[i+1:]:
                triple += abs(3*d - n*(n+1))
                sum_gap += 2*max(0, a-d) + max(0, d-a-2)
        if n % 3 == 1:
            assert 3*triple - 4*n*(n-1) == 6*sum_gap
        if n == 88:
            assert triple >= 23408
        number += 1
    return number


def check_characters(p):
    """Gauss products, short sine expansions and exact reductions of Jacobi sums."""
    _, ranks = folded_powers(p)
    m = len(ranks)
    log = {x: i for i, y in enumerate(ranks) for x in (y, p-y)}
    roots = [exp(2j*pi*k/m) for k in range(m)]
    ch = lambda k, x: roots[k*log[x] % m] if x else 0
    eta = [sum(ch(i, x)*exp(2j*pi*x/p) for x in range(1, p))/sqrt(p)
           for i in range(m)]
    for i in range(1, m):
        assert abs(abs(eta[i])-1) < 1e-11
        prefix = 0
        for j in range(m+1):
            prefix += ch(i, j)
            approx = eta[i] / sqrt(p) * sum(
                ch(-i, t) * (exp(1j*pi*(2*j+1)*t/p).imag / exp(1j*pi*t/p).imag)
                for t in range(1, m+1))
            assert abs(prefix-approx) < 1e-10

    # Check the projected powers in the product formula for every proper divisor.
    twists = 0
    for r in range(2, m):
        if m % r:
            continue
        for d in units(m):
            z = lambda i: eta[i % m]*eta[-d*i % m]
            for i in range(1, m):
                if (r*i) % m == 0:
                    continue
                lhs = prod(z(i + j*(m//r)) for j in range(r))
                rhs = ch(i*r*(d-1), r) * z(i*r)
                assert abs(lhs-rhs) < 1e-10
                twists += 1

    # At every order h, compare direct Jacobi evaluations and their product.
    reductions = 0
    for h in range(3, m+1):
        if m % h or h > 24:
            continue
        U = units(h)
        tab = {}
        for a, b in product(U, repeat=2):
            if (a+b) % h == 0:
                continue
            i, j = a*(m//h), b*(m//h)
            val = sum(ch(i, x)*ch(j, (1-x) % p) for x in range(1, p))
            assert abs(val/sqrt(p) - eta[i]*eta[j]/eta[(i+j) % m]) < 1e-10
            e = (p-1)//h
            tab[a,b] = sum(pow(x, e*(h-a), p)*pow(1-x, e*(h-b), p)
                           for x in range(p)) % p
            assert (tab[a,b] != 0) == (a+b < h)
        for a, b, c in product(U, repeat=3):
            d = -(a+b+c) % h
            if d not in U or not (a+b) % h:
                continue
            assert (tab[a,b]*tab[c,d] % p != 0) == (a+b+c+d == h)
            reductions += 1
    return twists, reductions
def exceptional(p):
    """Compare the two counts of the exceptional fibers without character sums."""
    number = 0
    for a, b in ((1, 1), (1, 3), (2, 1), (2, 5), (5, 3)):
        observed = Counter()
        for x in range(1, p):
            for y in range(1, p):
                z = (1-x-y) % p
                if z:
                    observed[pow(x*y, a, p)*pow(z, b, p) % p] += 1
        sq = Counter(x*x % p for x in range(p))
        for t in range(1, p):
            u, z = next((pow(t, i, p), pow(t, j, p))
                        for i in range(-b, b+1) for j in range(-a, a+1) if i*a+j*b == 1)
            count = sum(sq[((pow(s, a, p) - z)**2 - 4*u*pow(s, 2*a+b, p)) % p]
                        for s in range(1, p))
            assert count == observed[t]
            assert abs(count-(p-1)) <= (2*a+b-1)*sqrt(p)+1
            number += 1
    return number


def covariance():
    """Test the one-dimensional case with exactly scaled integer correlations."""
    count = high = 0
    for a in range(1, 29):
        for b in range(a, 29):
            for c in range(-56, 29):
                d = -(a+b+c)
                v = [a, b, c, d]
                if not c*d or gcd(gcd(a, b), c) > 1 or any(-x in v for x in v):
                    continue
                scale = abs(prod(v))
                corr = sum(gcd(x, y)**2*(scale//(x*y)) for x, y in combinations(v, 2))
                if corr > scale:
                    top = sorted(x for x in v if x > 0)
                    assert len(top) == 3 and sum(top) % 2 and len(set(top)) < 3
                    high += 1
                count += 1
    return count, high


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    rng = Random(881104)
    primes = (5, 7, 11, 17, 19, 29, 41, 43, 53, 71, 89, 131)
    print("Latin tables", sum(sample_tables(p, rng) for p in primes), flush=True)
    totals = [check_characters(p) for p in primes]
    print("twists and reductions", *map(sum, zip(*totals)), flush=True)
    print("exceptional fibers", sum(exceptional(p) for p in primes))
    print("primitive vectors and cases above 1/4", *covariance())
