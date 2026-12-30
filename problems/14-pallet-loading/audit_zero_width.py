"""Read the submitted layouts in original coordinates and check the line argument."""

from bisect import bisect_left
from collections import Counter
from math import gcd
from random import Random

import zero_width as Z


def branch(F):
    hi = Z.range_e(F.s, F.q)[1]
    lo = Z.range_e(F.s, F.q)[0]
    return str(int(hi > lo and F.e == hi))


def sweep(F, width, n, stats):
    P = F.full
    raw = width, P.height, P.a, P.b, n
    code = branch(F)
    assert Z.verify(*raw, code)
    assert Z.decide(*raw) == (True, code)
    assert Z.decide(*raw[:-1], n + 1) == (False, None)
    events = []
    for j in range(n):
        x, y, w, h = Z.lookup(*raw, code, j)
        assert 0 <= x < x + w <= width and 0 <= y < y + h <= P.height
        assert {w, h} == {P.a, P.b}
        events.append((x, 1, y, y + h, j))
        events.append((x + w, 0, y, y + h, j))
    active = []
    for x, start, y, top, j in sorted(events):
        key = y, top, j
        i = bisect_left(active, key)
        if start:
            if i:
                assert active[i - 1][1] <= y
                stats["comparisons"] += 1
            if i < len(active):
                assert top <= active[i][0]
                stats["comparisons"] += 1
            active.insert(i, key)
        else:
            assert active.pop(i) == key
    assert not active
    stats["tiles"] += n
    stats["sweeps"] += 1
    for j in (0, n // 2, n - 1):
        x, y, w, h = Z.lookup(*raw, code, j)
        for k in (1, 11):
            assert Z.lookup(
                k * P.height + k - 1,
                k * width + k - 1,
                k * P.b,
                k * P.a,
                j + 1,
                code,
                j,
            ) == (k * y, k * x, k * h, k * w)
            stats["swapped prefixes"] += 1


def lines(F, stats):
    P = F.full
    W, H, a, b, N = P.base, P.height, P.a, P.b, P.count
    q, s, t = F.q, F.s, P.t
    p = q + 1
    m = q + s
    assert gcd(a, b) == 1
    assert W * H - (N - 1) * a * b == b * (1 + F.e * s)
    for i in range(W // a + 1):
        j = (W - i * a) // b
        cost = p * q * t - q * i - p * j
        assert cost >= int(i > 0)
        if cost == 0:
            assert i == 0 and j * b == W
        stats["row capacities"] += 1
    for l in range(H // b + 1):
        k = (H - l * b) // a
        gap = H - l * b - k * a
        assert k + l <= m and (k + l < m or l <= s)
        assert gap >= (s + 1) * (m - k - l)
        stats["column capacities"] += 1
    by_b, by_a = divmod(W, b), divmod(W, a)
    assert by_b == (q * t, 0) and by_a == (p * t - 1, a - t)
    n = N - 1
    survived = []
    for l in range(n + 1):
        k = n - l
        deficit = m * W - k * b - l * a
        if deficit < 0 or deficit * (s + 1) > W * H - n * a * b:
            continue
        charge = p * q * t * H - q * l * b - p * k * a
        z = l - s * p * t + 1
        assert deficit == 1 + s * (F.e + z) and charge == q * b + z
        cap = charge // b
        if l * a > W * s + max(0, cap - s) * deficit:
            continue
        if deficit < b and m * by_b[0] - k > by_b[0] * s:
            continue
        need = l - s * by_a[0]
        if need > 0 and deficit < t:
            continue
        stats["last candidates"] += 1
        if not charge % b and (H - charge) % a:
            cap -= 1
        if need > 0 and deficit * max(0, cap - s) < t * need:
            continue
        if need > 0 and cap > s and deficit < t * ((need + cap - s - 1) // (cap - s)):
            continue
        survived.append(l)
    assert not survived, (F, survived)
    stats["sample systems"] += 1


def endpoints(F, rng, stats):
    s, q = F.s, F.q
    P = F.full
    W, H, N = P.base, P.height, P.count
    base = s + q - P.k + 1
    D = (s * P.t + base - 1) // base
    R = ((s + 1) * P.t + s + q - 1) // (s + q)
    assert 1 <= D <= P.necessary <= F.onset <= R <= s
    assert F.onset - P.necessary <= 1
    assert F.left <= W and F.right == W + s
    if q == 2 * s - 1:
        area_x = (W * H - (N - 2) * P.a * P.b) // H
        missing = area_x - (W - F.left)
        assert 0 <= missing <= 7, (F, missing)
        stats["largest area gap"] = max(stats["largest area gap"], missing)
        if F.shifted:
            stats["middle construction"] += 1
    if q == 2 * s - 1:
        target = (2 * s + 2) // 3
        if F.e == 2 and s in (5, 8, 11):
            target -= 1
        if F.e == 1 and s % 3 == 0 and s >= 12:
            target += 1
        assert target == P.necessary == F.onset, (F, target, P.necessary, F.onset)
    for width, lo, hi in (
        (F.left, N - 2, N - 2),
        (W, N - 2, N - 2),
        (W + 1, N - 1, N - 1),
        (W + P.necessary - 1, N - 1, N - 1),
        (W + F.onset, N, N),
        (W + s, N, N),
    ):
        data = width, H, P.a, P.b
        assert Z.bounds(*data) == (lo, hi)
        code = branch(F)
        assert Z.verify(*data, lo, code)
        assert Z.decide(*data, hi + 1) == (False, None)
        stats["matched endpoints"] += 1
    if F.onset > P.necessary:
        assert Z.decide(W + P.necessary, H, P.a, P.b, N) is None
        stats["open endpoints"] += 1
    if (s < 25 and rng.randrange(20) == 0) or s.bit_length() > 120:
        for width, nn in ((F.left, N - 2), (W + 1, N - 1), (W + F.onset, N)):
            data = width, H, P.a, P.b, nn
            ans = Z.decide(*data)
            assert ans and ans[0]
            for i in (0, rng.randrange(nn), nn - 1):
                x, y, w, h = Z.lookup(*data, ans[1], i)
                assert (
                    0 <= x < x + w <= width
                    and 0 <= y < y + h <= H
                    and {w, h} == {P.a, P.b}
                )
                stats["sample addresses"] += 1
    stats["parameters"] += 1
    for lab, z in (("count", N), ("width", W), ("height", H)):
        stats[lab + " bits"] = max(stats[lab + " bits"], z.bit_length())


def main():
    rng = Random(3447)
    S = Counter()
    for s in range(5, 26):
        for q in range(s + 4, 2 * s):
            for e in (1, 2):
                lines(Z.Family(s, q, e), S)
    print("arithmetic", dict(S), flush=True)
    for s in list(range(5, 26)) + [35, 54, 79, 100, 137, 1001, 2**255 + 5]:
        for q in sorted({s + 4, 2 * s - 1, rng.randrange(s + 4, 2 * s)}):
            for e in (1, 2):
                F = Z.Family(s, q, e)
                endpoints(F, rng, S)
    for s in range(7, 1001):
        for e in (1, 2):
            F = Z.Family(s, 2 * s - 1, e)
            P = F.full
            cost, j, _, _ = F.middle
            assert cost <= 2 * j + 1 and cost + s + 1 >= (2 * (P.t - 2) + 2) // 3
            assert 2 * j - 3 >= (s - 2 * j + 1) // 2 + 1
            assert (
                max(
                    0,
                    ((P.base * P.height - (P.count - 2) * P.a * P.b) // P.height)
                    - (P.base - F.left),
                )
                <= 7
            )
            S["shift bounds"] += 1
    print("thresholds", dict(S), flush=True)
    for s, q, e in (
        (5, 9, 1),
        (5, 9, 2),
        (6, 10, 2),
        (8, 15, 2),
        (8, 15, 1),
        (11, 21, 2),
    ):
        F = Z.Family(s, q, e)
        P = F.full
        print(
            "example",
            s,
            q,
            e,
            F.left,
            P.base,
            P.base + F.onset,
            F.right,
            P.height,
            P.count,
            flush=True,
        )
        for W, loss in ((F.left, 2), (P.base + 1, 1), (P.base + F.onset, 0)):
            sweep(F, W, P.count - loss, S)
        print("through", s, q, e, dict(S), flush=True)
    for s, e in ((12, 2), (14, 1), (17, 2), (18, 1), (19, 2)):
        F = Z.Family(s, 2 * s - 1, e)
        if F.shifted:
            sweep(F, F.left, F.full.count - 2, S)
            print("shifted", s, e, dict(S), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
