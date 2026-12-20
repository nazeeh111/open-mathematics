"""Test the elementary grid mixture and the digit construction separately."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random
from baseline import dx


def signs(n):
    for pos in combinations(range(n), n//2):
        yield tuple(1 if i in pos else -1 for i in range(n))


def grid(d):
    t = d*d
    tensor = [tuple(a[i//d] * b[i % d] for i in range(t))
              for a, b in product(signs(d), repeat=2)]
    assert all(sum(s) == 0 for s in tensor)
    # The full uniform component is enumerated at t <= 16.
    uniform = list(signs(t)) if t <= 16 else None
    corr = lambda rows, i, j: Fraction(sum(s[i]*s[j] for s in rows), len(rows))
    high = Fraction(1, (d-1)**2)
    low = Fraction(-1, t-1)
    prob = (-low-low)/(high-low)
    assert 0 < prob < 1
    same = Fraction(sum(abs(x-y) for x in range(t//2) for y in range(t//2)),
                    (t//2)*(t//2-1))
    other = Fraction(sum(abs(x-y) for x in range(t//2) for y in range(t//2, t)),
                     (t//2)**2)
    count = 0
    for i, j in combinations(range(t), 2):
        if i//d == j//d or i % d == j % d:
            continue
        c = corr(tensor, i, j)
        assert c == high
        if uniform is not None:
            assert corr(uniform, i, j) == low
        c = prob*c + (1-prob)*low
        assert ((1+c)*same+(1-c)*other)/2 == Fraction(t, 3)
        count += 1
    return count


def digits(t, l, seed):
    # The list here is arbitrary. Test the identity before imposing the mixture.
    rng = Random(seed)
    orders = [rng.sample(range(t), t) for _ in range(l)]
    m = 2*l**t
    B = t*m
    width = m//l
    base = [None]*B
    used = Counter()
    band = [None]*B
    for j in range(m//2):
        for i in range(t):
            a = (j//(l**i) + int(i in (t-1, t-2))) % l
            c = a*t+orders[a][i]
            x = i+t*j
            band[x] = band[x+B//2] = a
            base[x] = width*c+used[c]
            base[x+B//2] = width*(c+1)-1-used[c]
            used[c] += 1
    assert sorted(base) == list(range(B))
    assert all(band[i] == 0 for i in (0, 1, -1, -2))
    ntests = 0
    for s in range(1, B):
        h = s % t
        if not h:
            continue
        for i in range(t):
            counts = Counter((band[x], band[(x+s) % B]) for x in range(i, B, t))
            assert len(counts) == l*l
            assert all(v*l*l == m for v in counts.values())
        total = t*t*l*(l*l-1)//3 + sum(dx(row, h) for row in orders)
        assert dx(base, s)*l*l == total*width*m
        ntests += 1
    return ntests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print("grid pairs", sum(grid(d) for d in (2, 4, 6, 8)))
    print("digit shifts", sum(digits(t, l, 911+t) for t, l in ((4, 2), (4, 3), (6, 2))))
