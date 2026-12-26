"""Integer certificate for flow location, strict prices and the first failure."""

from fractions import Fraction
from math import comb
from pathlib import Path

S = 10**50
Q = 10**40


def records(name="input.txt"):
    lines = iter(
        Path(__file__).with_name(name).read_text(encoding="ascii").splitlines()
    )
    for header in lines:
        k, n, s, c, *bonus = map(int, header.split())
        assert 1 <= k < n and s == S and c > 0
        rows = [tuple(map(int, next(lines).split())) for _ in range(k * (n - k))]
        yield k, n, c, rows, *bonus


def counts(k, n, t):
    base = S**n
    b = k * base
    u = 0
    for j in range(k):
        x = t**j * (S - t) ** (n - j - 1)
        b -= (k - j) * comb(n, j) * x * (S - t)
        u += n * comb(n - 1, j) * x
    return b, u


def flows(k, n, p):
    m = n - k
    w = S**n
    x = [0] * (k * m)
    y = x.copy()
    visit = [0] * (k - 1) + [w]
    for b in range(m - 1, -1, -1):
        for j in range(k - 1, -1, -1):
            i = j * m + b
            x[i] = visit[j]
            y[i], rem = divmod(x[i] * p[i], S)
            assert rem == 0
            visit[j] -= y[i]
            if j:
                visit[j - 1] += y[i]
    f = sum((j + 1) * a for j, a in enumerate(visit))
    assert sum(y) + f == k * w and min(x) * 10**5 > w and min(y) * 10**8 > w
    return w, x, y, f


def certify(k, n, c, rows, bonus=0):
    m = n - k
    cells = k * m
    ids, p, t, d = map(list, zip(*rows))
    assert sorted(ids) == list(range(cells))
    assert 0 < p[0] and p == sorted(p) and p[-1] < S
    assert all(l + S // 10**6 < u < v - S // 10**6 for l, u, v in zip([0] + t, p, t))
    assert t[-1] + S // 10**14 < S
    assert d[-1] > 0 and d == sorted(d, reverse=True)
    weights = [a - b for a, b in zip(d, d[1:] + [0])]
    tied = [(ids[j], ids[j + 1]) for j, l in enumerate(weights) if not l]
    assert len(tied) <= 1 and (
        bool(tied) == (bool(bonus) or (k == 2 and n in (12, 14, 37)))
    )
    if tied:
        a, b = sorted(tied[0])
        assert k == 2 and a < m <= b and b - m > a
    small = min([c] + [l for l in weights if l])
    assert 10**6 * small >= S
    w, x, y, f = flows(k, n, dict(zip(ids, p)))
    slope = sum(x) + f
    low = Q * slope // (n * w)
    assert low * 2 > Q
    mass = 0
    values = []
    for i, s, left, right, prev, lam in zip(ids, t, p, p[1:] + [S], [0] + t, weights):
        b, u = counts(k, n, s)
        values.append(b)
        slope -= x[i]
        mass += y[i]
        # Locate each optimum cutoff well inside its trial interval.
        assert 10**9 * x[i] * min(left - prev, s - left) > 2 * S * w
        for q in (0, S):
            gap = Q * (S * mass + slope * q) - low * S * (b + (q - s) * u)
            assert gap >= 0
            if not lam and not bonus:
                assert gap * 10000 > Q * S * w
    assert slope == f and mass + f == k * w
    # Path prices in units S^-2.
    skip, take = [0] * cells, [0] * cells
    price = c * S
    for i, l, s, z in zip(ids, weights, t, d):
        skip[i] = price
        take[i] = price + S * z
        price += l * s
    v = [j * price for j in range(k + 1)]
    v[k] += bonus * S
    residual = 0
    for b in range(m):
        for j in range(k):
            i = j * m + b
            a = v[j] + take[i]
            y0 = v[j + 1] + skip[i]
            residual = max(residual, abs(a - y0))
            v[j + 1] = max(a, y0)
    den = c * n * w + sum(l * b for l, b in zip(weights, values))
    if bonus:
        assert k == 2 and (n == 41 and bonus > 0 or n == 42 and bonus < 0)
        return (
            (w, x, y, low),
            Fraction(den, S * w),
            Fraction(v[k], S * S),
            Fraction(abs(bonus), S),
        )
    error = Q * w * v[k] - low * S * den
    assert 0 <= error < S * den
    assert error * 10**32 < small * S * Q * w
    # Bounds on the coordinate errors, in units 10^-18.
    assert 4 * (1000 + 5 * n * (n - 1) + 1) < 10**5
    assert (18 * m + 4) < 1000
    radius = S // 10**14
    for i in ids:
        j, b = divmod(i, m)
        if j and b + 1 < m:
            assert ids.index(i - m + 1) < ids.index(i)
    for q in t:
        assert 10**4 * n * (n - 1) * comb(n - 2, k - 1) * (q - radius) ** (k - 1) * (
            S - q - radius
        ) ** (m - 1) > 4 * S ** (n - 2)
    gamma = (S - t[-1] - radius) ** (n - 1)
    bound = n * residual + n * (6 * d[0] + 2 * n * c) * radius
    assert 2 * bound * S ** (n - 1) < small * gamma * S
    assert residual * 10**47 < S * S
    assert 2 * 10**6 * gamma > S ** (n - 1)
    print(k, n, low, low + 1, "ties", tied)
    return w, x, y, low


def adjacent(k, n, long, short, joint=False):
    m = n - k
    w, x, y, lo = long
    v, u, t, ls = short
    assert ls > lo + 1
    best = free = w * v
    index = None
    for j in range(k):
        now = y[(j + 1) * m - 1] * v
        prior = 0
        for b in range(m - 1, 0, -1):
            prior += t[j * (m - 1) + b - 1] * w
            rest = now + y[j * m + b - 1] * v
            for sign, margin in enumerate((prior - now, rest - prior)):
                if margin < best:
                    best, index = margin, (j + 1, b, sign)
            now = rest
        for left in range(1, m):
            a = j * m + left - 1
            value = (x[a] - y[a]) * v
            for right in range(left, m):
                a += 1
                i = j * (m - 1) + right - 1
                value += (x[a] - y[a]) * v - (u[i] - t[i]) * w
                free = min(free, value)
    assert free * 10000 > w * v
    # Allow 100 edge errors of 10^-10 in each test.
    if joint:
        assert (k, n) == (2, 42) and best > 0
        return
    if (k, n) == (2, 42):
        assert index == (2, 1, 1) and best * 10**8 < -3721 * w * v
        for d, s, width in [(long, 40349, m), (short, 40312, m - 1)]:
            scale, _, ys, _ = d
            r = scale - sum(ys[-width:])
            assert (s * 100 + 1) * scale < 10**8 * r < (s * 100 + 99) * scale
    elif (k, n) == (7, 21):
        assert index == (7, 13, 0) and best * 10**8 < -52826 * w * v
        assert 31789001 * w < 10**8 * y[-1] < 31789099 * w
        assert 31736201 * v < 10**8 * t[-1] < 31736299 * v
    else:
        assert best * 10**7 > w * v
    if (k, n) == (5, 29):
        # In an independent optimal transport, the shift fraction
        # conditional on selection at b=2 must be identical in all rows.
        for j, low, high in [(0, 70, 73), (4, 144, 149)]:
            change = v * sum(y[j * m + 1 : (j + 1) * m]) - w * sum(
                t[j * (m - 1) + 1 : (j + 1) * (m - 1)]
            )
            z = y[j * m + 1] * v
            assert low * z + w * v // 10**6 < 1000 * change < high * z - w * v // 10**6
    return best * 10**12 // (w * v), free * 10**12 // (w * v)


def main():
    done = {}
    for k, n, c, rows in records():
        assert (k, n) not in done
        done[k, n] = certify(k, n, c, rows)
    pairs = [(2, i) for i in range(4, 43)] + [(5, 29), (7, 21)]
    assert set(done) == set(pairs) | {(2, 3), (5, 28), (7, 20)}
    for k, n in pairs:
        print(
            "Minimum trial margins in trillionths",
            k,
            n,
            *adjacent(k, n, done[k, n], done[k, n - 1]),
        )
    print("All 44 horizons and 41 nontrivial adjacent pairs passed")
    radius(done)


def radius(done):
    lower = Fraction(4385535361009756167496, 10**30)
    upper = lower + Fraction(1, 10**30)
    both = list(records("joint.txt"))
    assert [(k, n) for k, n, *_ in both] == [(2, 41), (2, 42)]
    trials = {}
    barrier = 0
    for k, n, c, rows, sigma in both:
        trend, den, price, tilt = certify(k, n, c, rows, sigma)
        base = done[k, n][-1]
        assert Fraction(base + 1 - trend[-1], Q) < upper
        barrier += ((Fraction(base, Q) - lower) * den - price) / tilt
        trials[n] = trend
    assert barrier > 0
    adjacent(2, 42, trials[42], trials[41], joint=True)
    print("Joint loss between", lower, "and", upper)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    main()
