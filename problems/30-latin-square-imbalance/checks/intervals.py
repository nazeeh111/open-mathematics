"""Exact tests for the shifted Williams construction and the first moment proof.

Uses integer arithmetic. No estimate is inferred from a finite range of primes.
Run with Python 3.10 or later, without -O.
"""
from math import gcd, isqrt


def primes(bound):
    for p in range(3, bound + 1, 2):
        if all(p % d for d in range(3, isqrt(p)+1, 2)):
            yield p


def profiles(p):
    # Construct W by its rank order, independently of the formula using tau.
    order = [0] + [x % p for i in range(1, (p+1)//2) for x in (-i, i)]
    w = [order.index(i) for i in range(p)]
    assert w == [(min(4*i+1, 4*p-4*i-1)-1)//2 for i in range(p)]
    successes = []
    checks = 0
    distances = []
    for deleted, shift in enumerate(order):
        b = min(deleted, p-1-deleted)
        raw = w[shift:] + w[:shift]
        rank = [u - int(u > deleted) for u in raw]
        assert raw[0] == deleted and sorted(rank[1:]) == list(range(p-1))
        if deleted == b:
            # Compare with the odd-radius convention in the Lean formalization.
            for i in range(1, p):
                t = (4*i-2*b-1) % (4*p)
                c = min(t, 4*p-t) - 2*int(i > b)
                assert c == 2*rank[i if b % 2 else p-i]+1
        ds = []
        for c in range(2, p):
            full = sum(abs(raw[i]-raw[c*i % p]) for i in range(p))
            d = sum(abs(rank[i]-rank[c*i % p]) for i in range(1, p))
            inter = sum(1 <= c*i % p <= b for i in range(1, b+1))
            assert full-d == 2*(b-inter)
            if c == p-1:
                assert d == p-1 + 2*b*(p-2-b)
                assert 3*d-p*(p-1) == -(p*(p-1)-6*b*p+6*b*b)+3*(p-1-4*b)
            else:
                assert 3*full == p*p-1
                assert 3*d-p*(p-1) == p-1-6*b+6*inter
                if c == 2:
                    assert inter == b//2
            ds.append(d)
            checks += 1
        assert 3*sum(ds) == (p-1)*p*(p-2)
        if deleted != b:
            assert distances[b] == ds
        distances.append(ds)
        if p % 3 == 2 and all(3*d-p*(p-1) in (-2, 4) for d in ds):
            successes.append(deleted)
    if p % 3 == 2:
        assert bool(successes) == (p in (5, 11))
        if p in (5, 11):
            assert {5: 1, 11: 2}[p] in successes
    return checks


def euclid(p, c):
    rprev, r, qprev, q, sign = p, c, 0, 1, 1
    pairs = set()
    while r:
        assert rprev*q + r*qprev == p
        assert (c*q - sign*r) % p == 0 and gcd(q, r) == 1
        # Recurrence of the two shifts, cleared of denominators.
        assert sign*r*qprev-sign*p == -sign*rprev*q
        if 2*r*q < p:
            pairs.add((r, q, sign))
        a = rprev//r
        rprev, r, qprev, q, sign = r, rprev-a*r, q, qprev+a*q, -sign
    assert q == p
    return pairs


def index_sets(p):
    brute = [set() for _ in range(p)]
    for q in range(1, (p+1)//2):
        for r in range(1, (p-1)//(2*q)+1):
            if gcd(r, q) == 1:
                for sign in (-1, 1):
                    c = sign*r*pow(q, -1, p) % p
                    brute[c].add((r, q, sign))
    for c in range(1, p):
        assert brute[c] == euclid(p, c)


def centered(p):
    # The half-open interval representation is exact. Check it before
    # applying the bounded endpoint correction in the manuscript.
    for b in range(p+1):
        z = [((i-b) % p)-i for i in range(p)]
        assert z == [p*int(i < b)-b for i in range(p)]
        for c in range(1, p):
            prod = sum(z[i]*z[c*i % p] for i in range(p))
            cnt = sum(c*i % p < b for i in range(b))
            assert prod == p*p*cnt-p*b*b
            if b < p:
                other = sum(1 <= c*i % p <= b for i in range(1, b+1))
                assert abs(cnt-other) <= 2



def block_checks(p):
    """Use the nearest residue in the finite discrepancy estimate."""
    n = p-1
    b = max(j for j in range(n//2+1) if 6*j*(p-j) <= p*n)
    assert b < n//2 and 0 <= p*n-6*b*(p-b) < 6*p
    triples = sum(n//i//j for i in range(1,p) for j in range(1,p))
    assert triples <= n*n.bit_length()**2
    total, signed = 0, []
    for c in range(1,p):
        values = [c*i % p for i in range(p)]
        radius = [min(y, p-y) for y in values]
        def potential(B):
            return sum(min(B, n//radius[i])//i for i in range(1,p))
        total += potential(n)
        for B in (n,b):
            while B:
                q = min(range(1,B+1), key=lambda i: radius[i])
                e = values[q] if values[q] == radius[q] else values[q]-p
                assert abs(e)*(B+1) <= p
                assert potential(B) > potential(B-q)
                indices = [(q*values[i]-e*i)//p-int(e<0)
                           for i in range(B-q+1,B+1) if values[i] <= b]
                assert len(set(indices)) == len(indices)
                assert all(0 <= idx <= q*b//p for idx in indices)
                assert p*sum(y <= b for y in values[1:B+1]) <= b*B+p*potential(B)
                B -= q
        if c == 1:
            continue
        if c == n:
            d = n+2*b*(p-2-b)
            assert 3*d-p*n <= 3*n
        else:
            matches = sum(y <= b for y in values[1:b+1])
            d = (p*p-1)//3-2*(b-matches)
            assert 3*d-p*n <= 6+6*potential(b)
        signed.append(3*d-p*n)
    # Distances 1,...,n/2 occur twice. The omitted n/2 distances
    # contribute just the summand at q=1 to the full divisor sum.
    assert total == 2*triples-n
    assert sum(signed) == 0
    assert sum(map(abs,signed)) <= 6*(3*n+4*triples)
    return len(signed)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    total = sum(profiles(p) for p in [*primes(113), 233])
    print(f"Checked {total} distances before and after compression, including reflection.")
    for p in primes(53):
        centered(p)
    print("Checked centered indicators and endpoint changes through prime 53.")
    indices = 0
    for p in primes(503):
        index_sets(p)
        indices += p-1
    print(f"Verified {indices} Euclidean index sets by direct enumeration.")
    rows = sum(block_checks(p) for p in [*primes(157), 233, 499])
    print(f"Checked the integer block bound at {rows} nonidentity multipliers.")
