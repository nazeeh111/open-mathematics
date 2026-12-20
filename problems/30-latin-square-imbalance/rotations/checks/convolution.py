"""Test the elimination and four-origin formulas in the integral group ring.

The letter p denotes a permutation in lexicographic group order.
The distance and the correlations are evaluated by separate loops.
No floating-point Fourier calculations or tolerance comparisons are used.
"""
from itertools import product
from random import Random


def check(base, p, r, m, h):
    G = list(product(*(range(b) for b in base)))
    n = len(G)
    assert sorted(p) == list(range(n)) and 0 < r < m < n
    add = [[G.index(tuple((u+v) % b for u, v, b in zip(x, y, base)))
            for y in G] for x in G]
    inv = [row.index(0) for row in add]

    def flip(f):
        return [f[j] for j in inv]

    def times(f, g):
        q = [0]*n
        for i, a in enumerate(f):
            if a:
                for j, b in enumerate(g):
                    q[add[i][j]] += a*b
        return q

    def diff(f, g):
        return [x-y for x, y in zip(f, g)]

    def translate(k):
        return [(a-k) % n for a in p]

    def dist(q):
        return [sum(abs(q[x]-q[y]) for x, y in enumerate(row)) for row in add]

    def corr(q):
        return times(q, flip(q))

    initial = dist(p)

    def error(k):
        diff_d = diff(initial, dist(translate(k)))
        assert all(b % 2 == 0 for b in diff_d)
        e = [b//2 for b in diff_d]
        assert sum(e) == 0
        assert diff(corr(translate(k)), corr(p)) == [n*b for b in e]
        return e

    def indicators(k):
        return [int(x < k) for x in p]

    A, C, H = map(indicators, (r, m, h))
    B = diff(C, A)
    Q = times(times(A, C), flip(B))
    D = r*m*(m-r)
    delta = diff(times(flip(A), C), times(A, flip(C)))
    assert sum(Q) == D and sum(delta) == 0 and min(Q) >= 0
    assert all(x+y == 0 for x, y in zip(delta, flip(delta)))
    ea, ec, eh = map(error, (r, m, h))
    rem = diff(times(C, ea), times(A, ec))
    N = [u+v for u, v in zip(Q, times(delta, H))]
    assert times(delta, p) == [n*q-D+w for q, w in zip(Q, rem)]
    assert times(delta, translate(h)) == [n*q-D+w for q, w in zip(N, rem)]
    a, b = times(delta, p), times(delta, translate(h))
    assert diff(corr(b), corr(a)) == [n*d for d in times(corr(delta), eh)]
    if not any(ea+ec+eh):
        assert corr(Q) == corr(N)
    return int(any(delta)), int(not any(ea+ec+eh))


if __name__ == "__main__":
    rand = Random(48019)
    count = skew = exact = 0
    for base in ((4,), (7,), (10,), (13,), (4, 4), (2, 2, 2, 2), (5, 5),
                 (2, 2, 7), (2, 16), (7, 7), (61,)):
        n = len(list(product(*(range(b) for b in base))))
        p = list(range(n))
        for rep in range(9):
            if rep:
                rand.shuffle(p)
            r, m = sorted(rand.sample(range(1, n), 2))
            h = rand.randrange(n)
            d, e = check(base, p, r, m, h)
            count += 1
            skew += d
            exact += e
    # Three close ranks and an arbitrary fourth on a long standard cycle.
    # The equal-distance-across-origins identity also holds without attainment.
    for n in (31, 64, 97):
        assert check((n,), list(range(n)), 1, 2, n//2) == (1, 1)
    print(count, "group-ring checks,", skew, "nonzero determinants,", exact,
          "zero-error cases, plus three translation tests")
