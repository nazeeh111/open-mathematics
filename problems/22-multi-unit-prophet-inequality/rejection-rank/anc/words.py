"""Replay dependent transports using explicit words and their deleted traces."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("replay.py")))
D, P, M, K, Q, L = [lib[x] for x in ("D", "P", "M", "K", "Q", "L")]
I, J, A, B = [lib[x] for x in ("I", "J", "C1", "C2")]
W = P * 24 * 10**9
U = W // 10**9
chords = lib["chords"]


def candidates():
    # Generate only words that can tie or exceed the price of a
    # transfer gaining three pivotal selections at the first cut.
    result = set()
    for fixed in combinations(range(5), 3):
        for x, y in combinations_with_replacement(range(M + 1), 2):
            rest = iter((x, y))
            w = tuple(A[i] + 1 if i in fixed else next(rest) for i in range(5))
            if w == tuple(sorted(w)):
                result.add(w)
    assert len(result) == 604
    return sorted(result)


def decisions(w):
    b = M
    actions = []
    for h in reversed(w):
        actions += [0] * (b - h) + [1]
        b = h
    actions += [0] * b
    assert len(actions) == 29
    return actions


def trace(actions):
    j, b = K, len(actions) - K
    out = Counter()
    for a in actions:
        if not j:
            break
        out[j, b, a] += 1
        j -= a
        b -= 1 - a
    assert j == 0 and b >= 0
    return out


def short(actions):
    return [
        trace(actions[:i] + actions[i + 1 :])
        for i in reversed(range(29))
        if actions[i] == 0
    ]


def rate(w, mass):
    lo = hi = W
    for j, b, a in trace(w):
        if not b:
            continue
        r, s = mass[j, b][1 - a]
        other = mass[j, b][a]
        lo = lo * r // (r + other[1])
        hi = -(-hi * s // (s + other[0]))
    return lo // 24, -(-hi // 24)


def points(edges, c):
    x = y = 0
    for (j, b, a), z in edges.items():
        if b <= c[j - 1]:
            y += z
        elif a:
            x += z
    return x, y


def diff(a, b):
    v = Counter(a)
    v.subtract(b)
    return v


def uniform(mass, force):
    low, high = Counter(), Counter()
    low[1, 0, 1] = force[0] * (W // P)
    high[1, 0, 1] = force[1] * (W // P)
    for d in range(1, M + 1):
        for (j, b, a), cell in lib["route"](mass, d).items():
            if cell is None:
                continue
            x, y = mass[j, b][1 - a]
            low[cell[0], cell[1], a] += x * (W // (P * M))
            high[cell[0], cell[1], a] += y * (W // (P * M))
    return low, high


def add(low, high, v, r, s):
    for k, p in v.items():
        low[k] += min(p * r, p * s)
        high[k] += max(p * r, p * s)


def exterior(low, high, free):
    assert all(0 <= low[k] <= high[k] for k in low.keys() | high.keys())
    suffix = sum(low[j, 0, 1] for j in range(1, 6))
    intervals = [(0, J[0]), (J[1], I[0]), (I[1], D)] if free else [(0, I[0]), (I[1], D)]
    pairs = []
    for j, b in product(range(1, 6), range(1, M)):
        a = low[j, b, 1]
        r = low[j, b, 0]
        for (l, h), c in [(I, A), (J, B)] if free else [(I, A)]:
            if b <= c[j - 1]:
                assert a * (D - h) > high[j, b, 0] * h
            else:
                assert high[j, b, 1] * (D - l) < r * l
        pairs.append((a, r))
    return chords(28, W, pairs, suffix, L + 1, W // 10**10, intervals)


def opposite(base, c, it, x, atlow, athigh):
    # At one endpoint a single failing quantile, at the other an
    # affine lower bound valid on the entire interval.
    num = 10**8
    h, k = points(base[1], c)
    assert it[0] * num < x * D < it[1] * num
    f = (h + atlow[0]) * num + (k + atlow[1]) * x
    assert Q * f * num**27 < L * W * lib["top"](28, x, num)
    a, b = points(base[0], c)
    a += athigh[0]
    b += athigh[1]
    assert 10 * it[0] >= D
    # min(a,10*a*q) is identically a on the test interval.
    chords(28, W, [(a, 9 * a)], b, L + 1, W // 10**10, [it])


def flexible(base, mass):
    low, high = map(Counter, base)
    u, v = 196678 * U, 196679 * U
    l, h = 41749 * U, 41751 * U
    opposite(base, A, I, 25183169, (u, -u), (v, -v))
    opposite(base, B, J, 24993705, (9 * l - u, -5 * l), (9 * h - v, -5 * h))
    for i, (a, b) in enumerate(((u - 4 * h, v - 4 * l), (5 * l - v, 5 * h - u))):
        assert 0 < a < b < W // 2000
        word = decisions((2, 5, 8, 11, 14 + i))
        for j, z, t in trace(word):
            assert z and mass[j, z][1 - t][0] * 50 > P
        family = short(word)
        shift = diff(family[-1], family[0])
        assert points(shift, A) == [(5, -5), (4, -4)][i]
        assert points(shift, B) == [(4, -5), (5, -5)][i]
        for d in range(14 + i, 24):
            assert family[d] == family[-1] and family[0] == family[1]
        add(low, high, shift, a, b)
    print("Exact word shifts verified. Exterior leaves", exterior(low, high, True))


def fixed(base, mass):
    low, high = map(Counter, base)
    pool, cap = Counter(), Counter()
    # Strictly profitable and marginal transfers are separated by
    # the first cut. Choose the largest second score when tied.
    size = [0, 0]
    band = [0, 0]
    extra = [[0, 0], [0, 0]]
    number = 0
    for w in candidates():
        word = decisions(w)
        l, h = rate(word, mass)
        group = short(word)
        a = [points(e, A) for e in group]
        b = [points(e, B) for e in group]
        t = max(
            range(M),
            key=lambda i, a=a, b=b: (
                4 * a[i][0] + a[i][1],
                4 * b[i][0] + b[i][1],
                a[i][0],
                b[i][0],
            ),
        )
        for s in range(M):
            m = a[t][0] - a[s][0]
            n = a[t][1] - a[s][1]
            # Check all possible recipients against the claimed envelope.
            if (m, n) in ((5, -5), (4, -4), (4, -5)):
                assert t > s
                for x in I:
                    assert max(r * D + v * x for r, v in a) == a[t][0] * D + a[t][1] * x
                for side, z in enumerate((l, h)):
                    size[side] += z
                    extra[side][0] += z * (m - 3)
                    extra[side][1] += z * (n + 3)
                add(low, high, diff(group[t], group[s]), l, h)
                number += 1
            else:
                for x in I:
                    assert max(
                        (r - a[s][0]) * D + (v - a[s][1]) * x for r, v in a
                    ) <= 3 * (D - x)
                z = b[t][0] - b[s][0]
                if (m, n) == (3, -3) and z >= 3 and b[t][1] - b[s][1] == -z:
                    assert t > s
                    band[0] += l
                    band[1] += h
                    add(pool, cap, diff(group[t], group[s]), l, h)
    x, y = 56148 * U, 56153 * U
    opposite(
        base,
        A,
        I,
        25183169,
        (3 * x + extra[1][0], -3 * x + extra[1][1]),
        (3 * y + extra[0][0], -3 * y + extra[0][1]),
    )
    i = (x - size[1]) * W // band[1]
    j = -(-(y - size[0]) * W // band[0])
    assert 0 < i < j < W
    for e in pool.keys() | cap.keys():
        low[e] += min(i * pool[e], j * pool[e]) // W
        high[e] -= min(-i * cap[e], -j * cap[e]) // W
    print(
        "Strict donors",
        number,
        "and Markov exterior leaves",
        exterior(low, high, False),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    m, f = lib["check_long"]()
    init = uniform(m, f)
    flexible(init, m)
    fixed(init, m)
