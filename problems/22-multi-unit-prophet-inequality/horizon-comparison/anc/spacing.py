"""Exact certificate for nine choices and separated survival odds.

Only the Python standard library is needed. Polynomials are represented by
integer coefficient lists, constant term first. The two infima range over
the same class and are taken separately.
"""

from fractions import Fraction as F
from math import comb

K, N = 9, 24
A, B = 508, 523                  # target A/B
CUTS = "1/3 9/20 3/5 47/50 111/100 57/50 297/250 63/50 2 4 16/3"
# In order of increasing places, each entry is the largest pass budget
# for the middle cutoff. When j >= 3 and 1 <= b <= e use the widest cutoff.
RULES = [
    ((2, 6, 12, 15, 15, 15, 15, 15, 15),
     (2, 6, 12, 15, 15, 15, 15, 15, 15), 3),
    ((1, 5, 8, 12, 15, 15, 15, 15, 15),
     (1, 5, 8, 12, 15, 15, 15, 15, 15), 1),
    ((1, 4, 8, 11, 15, 15, 15, 15, 15),
     (1, 3, 5, 7, 10, 12, 14, 15, 15), 0),
    ((1, 4, 6, 10, 13, 15, 15, 15, 15),
     (1, 3, 6, 9, 11, 14, 15, 15, 15), 0),
    ((1, 3, 6, 9, 11, 14, 15, 15, 15),
     (1, 3, 5, 8, 11, 14, 15, 15, 15), 0),
    ((1, 3, 6, 8, 11, 14, 15, 15, 15),
     (1, 3, 5, 8, 11, 13, 15, 15, 15), 0),
    ((1, 3, 5, 8, 11, 13, 15, 15, 15),
     (0, 3, 5, 8, 10, 13, 15, 15, 15), 0),
    ((1, 3, 5, 7, 10, 13, 15, 15, 15),
     (0, 2, 5, 7, 9, 11, 14, 15, 15), 0),
    ((1, 2, 5, 7, 9, 11, 13, 15, 15),
     (0, 1, 3, 4, 5, 6, 7, 8, 9), 0),
    ((0, 1, 2, 3, 4, 5, 5, 6, 7),
     (0, 1, 2, 3, 4, 5, 5, 6, 7), 0),
]


def three_values(n, x, y, weights):
    total = sum(weights)
    atoms = list(zip((0, x, y), weights, strict=True))
    v = [F(0)]*(K+1)
    for _ in range(n):
        v = [F(0)]+[sum(w * max(v[j], reward + v[j-1])
                         for reward, w in atoms)/total
                    for j in range(1, K+1)]

    def capped(p):
        return sum(min(i, K)*comb(n, i)*p**i*(1-p)**(n-i) for i in range(n+1))
    p, q = F(weights[1]+weights[2], total), F(weights[2], total)
    return v[K]/(x*capped(p) + (y-x)*capped(q))


def short():
    ratio = three_values(N-1, 7, 46, (39, 45, 7))
    assert ratio == F(5101072509944976927695340056185867252903979,
                      5251708289092429952435408411079145710372617)
    assert ratio < F(A, B) - F(1, 400000)
    assert three_values(N, 1, 3, (5, 3, 1)) < F(971, 1000) < ratio
    print("23 draws", ratio)
    print("Separation at least", F(A, B)-ratio, "which exceeds 1/400000")


def add(*rows):
    out = [0]*max(map(len, rows))
    for row in rows:
        for i, x in enumerate(row):
            out[i] += x
    return out


def mul(p, *factors):
    for q in factors:
        if isinstance(q, int):
            p = [x*q for x in p]
        else:
            z = [0]*(len(p)+len(q)-1)
            for i, x in enumerate(p):
                for j, y in enumerate(q):
                    z[i+j] += x*y
            p = z
    return p


def power(p, n):
    return mul([1], *([p]*n))


def check(lo, hi, first, second, e):
    # x = X/Y maps the nonnegative line to the cell, up to its right endpoint.
    X = [lo.numerator, hi.numerator]
    Y = [lo.denominator, hi.denominator]
    low, mid, high = add(X, mul(Y, 16)), add(X, Y), add(mul(X, 16), Y)
    H = mul(low, mid, high)
    take = [mul(X, mid, high), mul(X, low, high), mul(X, low, mid, 16)]
    skip = [add(H, mul(t, -1)) for t in take]
    powers = [[1]]
    for _ in range(N):
        powers.append(mul(powers[-1], H))

    # At the upper end also require the stronger count K*A/B for the
    # middle cutoff. This handles the case with no central reward level.
    if hi == F(16, 3):
        prophet = mul(powers[N], K)
    else:
        count = add(*(mul(power(X, i), power(Y, N-i), min(i, K)*comb(N, i))
                      for i in range(N+1)))
        prophet = mul(count, power(mul(low, high), N))

    def margins(cut):
        assert len(cut) == K and all(0 <= s <= N-K for s in cut)
        # Three coordinates at each state, multiplied by H^(j+b).
        # Expected number in top p, expected live draws, number in top r.
        force = (take[1], H, take[2])
        row = [([0], [0], [0])]
        for j in range(1, K+1):
            row.append(tuple(mul(a, j, powers[j-1]) for a in force))
        for b in range(1, N-K+1):
            for j in range(1, K+1):
                i = 2 if j >= 3 and b <= e else int(b <= cut[j-1])
                now = (take[min(1, i)], H, take[i])
                row[j] = tuple(add(mul(z, powers[j+b-1]), mul(take[i], s),
                                   mul(skip[i], t))
                               for z, s, t in zip(now, row[j-1], row[j]))
        benchmarks = (prophet, mul(powers[N], N), mul(powers[N], K))
        return [add(mul(u, B), mul(v, -A)) for u, v in zip(row[K], benchmarks)]

    l, w, u = margins(first)
    f, g, h = margins(second)
    det = add(mul(l, g), mul(w, f, -1))
    assert all(len(v) == 3*N+1 and min(v) >= 0 for v in (l, g, u, h))
    assert len(det) == 6*N+1 and min(det) >= 0
    print("Covered", lo, "through", hi)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    short()
    ends = list(map(F, CUTS.split()))
    assert ends[0] == F(1, 3) and ends[-1] == F(16, 3)
    for lo, hi, row in zip(ends[:-1], ends[1:], RULES, strict=True):
        assert lo < hi
        check(lo, hi, *row)
    print("24 draws, uniform guarantee at least", F(A, B))


if __name__ == "__main__":
    main()
