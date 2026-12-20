"""Check signed odd exchanges on actual Williams permutations.

The six frequencies here make a short finite test, independently of the
asymptotic prime-product construction. The displayed rounded coefficients
came from minimizing the largest error in the linear model on u <= 14
with |Fhat| <= 2 for k=1,...,6. The checks require no optimizer.
"""
from random import Random
from math import floor, cos, pi, sqrt

from response import K, ratios, variation, direct
from williams import actual, base, latin, primes


def exchange(p, gap):
    bins = len(gap)
    b, q, previous = base(p)
    updated = previous.copy()
    by_rank = [0]*p
    for x, y in enumerate(q):
        by_rank[y] = x

    def positive(i):
        x = by_rank[i]
        return (4*x+2*b+1) % (4*p) < 2*p

    def index(i):
        return bins*(2*i+1)//(2*p)

    assert all(positive(i) != positive(i+1) for i in range(p-1))
    swapped = set()
    for i in range(p):
        if i == b or not positive(i):
            continue
        j = i+gap[index(i)]
        if j < 0 or j >= p or index(i) != index(j) or (i-b)*(j-b) <= 0:
            continue
        assert not positive(j)
        x, y = by_rank[i], by_rank[j]
        assert x not in swapped and y not in swapped
        swapped.update((x, y))
        updated[x], updated[y] = previous[y], previous[x]

    assert updated[0] == -1 and sorted(updated[1:]) == list(range(p-1))
    shift = [u-v for u, v in zip(updated, previous)]
    for x in range(1, p):
        i = q[x]
        change = gap[index(i)]*(1 if positive(i) else -1)
        j = i+change
        active = 0 <= j < p and index(i) == index(j) and (i-b)*(j-b) > 0
        assert shift[x] == (change if active else 0)
    assert sum(shift) == 0
    assert sum(abs(a-b) for a, b in zip(shift, shift[1:]+[0])) <= 32*bins*max(map(abs, gap))
    return updated


def example(p, rng):
    b, _, old = base(p)
    F = dict(enumerate([-.204621, -.182494, -.160951, -.128097, -.115477, -.002613], 1))
    error = max(abs(variation(u, v, F) + 2*K(u, v)/(u*v)) for u, v in ratios(14))
    assert error < .067
    minus = (p-1+2*b*(p-2-b)-p*(p-1)/3)/p
    F[0] = -(minus+direct(1, -1, F)[1])*sqrt(3)/2
    assert abs(minus+direct(1, -1, F)[1]) < 1e-12
    bins = 24
    jumps = []
    for i in range(bins):
        w = (i+.5)/bins
        a = F[0] + sum(2*c*cos(pi*w*k) for k, c in F.items() if k)
        lo = 2*floor((a-1)/2)+1
        jumps.append(lo+2*(rng.random() < (a-lo)/2))
    new = exchange(p, jumps)
    if p < 90:
        latin(p, new)
    maxima = []
    for q in old, new:
        D = actual(p, q)
        assert all(v % 2 == 0 and D[pow(c, -1, p)] == v for c, v in D.items())
        assert 3*sum(D.values()) == p*(p-1)*(p-2)
        maxima.append(max(abs(3*v-p*(p-1)) for v in D.values()))
    print("p", p, "three times the maximum error before and after", *maxima)
    return maxima


def test():
    rng = Random(260308322)
    count = 0
    for p in primes(113):
        for bins in [1, 2, 5, 13, p+2]:
            for k in [-9, -3, -1, 1, 3, 9, None]:
                gap = [k or 2*rng.randrange(-5, 5)+1 for _ in range(bins)]
                exchange(p, gap)
                count += 1
    print("Odd signed exchanges", count)
    results = [example(p, rng) for p in (89, 251, 503, 1013)]
    assert results == [[184, 80], [328, 238], [220, 512], [1228, 1256]]


if __name__ == "__main__":
    test()
