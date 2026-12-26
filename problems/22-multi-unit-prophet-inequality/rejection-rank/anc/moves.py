"""Optimal dependent repairs with a free or a Markov realization of the flow."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
from runpy import run_path

repair = run_path(str(Path(__file__).with_name("repair.py")))
lib = repair["lib"]
K, M, N = 5, 24, 29
S = 10**26
W = M * S * 10**6
I = F(".2514"), F(".2524")
J = F(".2494"), F(".2504")
u = F(".25183169")
v = F(".24993705")
C = (1, 4, 7, 10, 13)
E = (1, 4, 7, 10, 14)
w1 = (2, 5, 8, 11, 14)
w2 = (2, 5, 8, 11, 15)
lo, hi = repair["lo"], repair["hi"]
slack = F(1, 10**10)
tangents = repair["tangents"]


def profile(w, c):
    # The coefficient pair (a,b) of a(1-q)-bq relative to rank 1.
    result = [(0, 0)]
    j = 0
    a = b = 0
    for d in range(1, M):
        while j < K and w[j] < d:
            j += 1
        k = j
        while j < K and w[j] == d:
            a += int(c[j] + 1 == d)
            j += 1
        b += int((c[k - 1] if k else 0) < d <= (c[j - 1] if j else 0))
        result.append((a, b))
    return result


def cells(w, d):
    # Represent the shorter word by coordinates 0..229 (alternating
    # selection, rejection). The forced count has coordinate -1.
    cells = {}
    b = M - 1
    for j in reversed(range(K)):
        target = w[j] - int(d <= w[j])
        while b > target:
            cells[2 * (j * (M - 1) + b - 1) + 1] = 1
            b -= 1
        if b:
            cells[2 * (j * (M - 1) + b - 1)] = 1
        else:
            cells[-1] = j + 1
            break
    return cells


def unit_move(w, s, t):
    effect = Counter(cells(w, t))
    effect.subtract(cells(w, s))
    return {i: r for i, r in effect.items() if r}


def interval_add(lower, upper, change, x, y):
    assert 0 <= x <= y
    for i, r in change.items():
        lower[i] += r * (x if r > 0 else y)
        upper[i] += r * (y if r > 0 else x)


def uniform():
    x, y, f = repair["data"]()
    rows, g = repair["lines"](x, y, f, [F(1, M)] * M)
    numbers = [v for pair in rows for v in pair] + [g]
    lower, upper = [], []
    for z in numbers:
        a = F(z * 10**16 // 1, 10**16)
        lower.append(a - F(7, 10**13))
        upper.append(a + F(7, 10**13))
    return lower, upper


def cut(data, c):
    a, b = F(), data[-1]
    for i in range(K * (M - 1)):
        j, t = divmod(i, M - 1)
        if t < c[j]:
            b += data[2 * i] + data[2 * i + 1]
        else:
            a += data[2 * i]
    return a, b


def control(lower, upper, both):
    assert all(0 <= a <= b for a, b in zip(lower, upper))
    items = []
    for i in range(K * (M - 1)):
        j, t = divmod(i, M - 1)
        x, y = lower[2 * i : 2 * i + 2]
        h, k = upper[2 * i : 2 * i + 2]
        items.append((x, y))
        for c, (l, r) in [(C, I), (E, J)] if both else [(C, I)]:
            if t < c[j]:
                assert (1 - r) * x > r * k
            else:
                assert (1 - l) * h < l * y
    # Outside the indicated intervals the optimum has a strict margin.
    parts = [(0, J[0]), (J[1], I[0]), (I[1], 1)] if both else [(0, I[0]), (I[1], 1)]
    return tangents(repair["envelope"](items, lower[-1]), slack, parts)


def contact(c, interval, q, lower, upper, worst, best):
    # worst and best are additions to the affine cut at the two ends
    # of the proposed bracket. They include all transport effects.
    a, b = cut(upper, c)
    assert a + worst[0] + (b + worst[1]) * q < lo * repair["cap"](q)
    x, y = cut(lower, c)
    tangents([(*interval, x + best[0], y + best[1])], slack, [interval])


def path(w):
    b = M
    for j in reversed(range(K)):
        while b > w[j]:
            yield j * M + b - 1, False
            b -= 1
        if b:
            yield j * M + b - 1, True


def free():
    # u0 is the minimum aggregate number of pivotal selections to add.
    x, y, _ = repair["data"]()
    for w in (w1, w2):
        for i, t in path(w):
            assert (y[i] if t else x[i] - y[i]) > F(1, 50)
    lower, upper = uniform()
    l, h = F(".000196678"), F(".000196679")
    a, b = F(".000041749"), F(".000041751")
    contact(C, I, u, lower, upper, (l, -l), (h, -h))
    contact(E, J, v, lower, upper, (9 * a - l, -5 * a), (9 * b - h, -5 * b))
    for w, z, g, worst in [
        (w1, l - 4 * b, h - 4 * a, 15),
        (w2, 5 * a - h, 5 * b - l, 16),
    ]:
        shift = unit_move(w, 1, 24)
        for t in range(worst, M + 1):
            for s in (1, 2):
                assert unit_move(w, s, t) == shift
        assert 0 < z <= g < F(1, 2000)
        interval_add(lower, upper, shift, z, g)
    print("Free realization distance strictly between", a, b)
    print("Free realization external intervals", control(lower, upper, True))


def rates():
    s, _, ids, p, *_ = lib["read"]()
    W0, x, y, _ = lib["bracket"]()
    assert min(x) * 20000 >= W0 and min(y) * 2 * 10**6 >= W0
    assert min(a - b for a, b in zip(x, y)) * 20000 >= W0
    # Relative error of path probabilities. The estimation errors in x,y
    # are each 10^-13, and those of the rejection masses at most twice that.
    e = F(1, 10**13)

    def mult(low, num):
        return (
            (1 + num * e / low) / (1 - e * 20000),
            (1 - num * e / low) / (1 + e * 20000),
        )

    a, b = mult(F(1, 2 * 10**6), 1)
    c, d = mult(F(1, 20000), 2)
    assert a**5 * c**24 <= 1 + F(2, 10**6) and b**5 * d**24 >= 1 - F(2, 10**6)
    return s, dict(zip(ids, p))


def groups():
    s, p = rates()
    groups = Counter()
    low = [Counter(), Counter()]
    high = [Counter(), Counter()]
    seen = 0
    for w in combinations_with_replacement(range(M + 1), K):
        if sum(a == b for a, b in zip(w, w1)) < 3:
            continue
        seen += 1
        a = profile(w, C)
        b = profile(w, E)

        def key(i, a=a, b=b):
            return a[i][0], -a[i][1], b[i][0], -b[i][1]

        t = max(range(M), key=key)
        weight = S
        for i, take in path(w):
            weight = weight * (p[i] if take else s - p[i]) // s
        for j in range(t):
            h = a[t][0] - a[j][0]
            k = a[t][1] - a[j][1]
            # At the common marginal price take only donors that
            # also give at least three gains at the other test.
            if h < 4 and (
                (h, k) != (3, 0) or b[t][0] - b[j][0] < 3 or b[t][1] != b[j][1]
            ):
                continue
            assert (h, k) in ((3, 0), (4, 0), (4, 1), (5, 0))
            assert weight > 0
            groups[h, k, 0] += weight * 999998
            groups[h, k, 1] += (weight + N) * 1000002
            interval_add(
                low[int(h == 3)],
                high[int(h == 3)],
                unit_move(w, j + 1, t + 1),
                weight * 999998,
                (weight + N) * 1000002,
            )
    print("Words with at least three pivotal selections", seen)
    return groups, low, high


def markov():
    g, m, n = groups()
    lower, upper = uniform()
    a, b = F(".000056148"), F(".000056153")
    special = ((4, 0), (4, 1), (5, 0))

    def extra(d, side):
        f = 3 * d + sum((h - 3) * F(g[h, k, side], W) for h, k in special)
        if side == 0:
            # Split the increments as (1-q), (1-2q), 2(1-q),
            # all positive throughout I.
            assert 2 * I[1] < 1
        return f, -f - F(g[4, 1, side], W)

    contact(C, I, u, lower, upper, extra(a, 1), extra(b, 0))

    def fraction(d, side):
        return F(d * W - sum(g[h, k, side] for h, k in special), g[3, 0, side])

    l, h = fraction(a, 1), fraction(b, 0)
    assert 0 < l < h < 1
    for i in range(-1, 2 * K * (M - 1)):
        lower[i] += F(m[0][i], W) + F(m[1][i], W) * (l if m[1][i] >= 0 else h)
        upper[i] += F(n[0][i], W) + F(n[1][i], W) * (h if n[1][i] >= 0 else l)
    print("Markov distance strictly between", a, b)
    print("Markov external intervals", control(lower, upper, False))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    free()
    markov()
