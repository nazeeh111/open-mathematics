"""Numerical cross-checks for cover-prices.tex. The production reader uses no arrays.

The test expands the mark lists of §§5–6 of track-bound.tex, transports
them to the two packet types, and tests all words and all continuous
interval choices by dynamic programming. It does not assume minimum
covers or single-gapped tracks in either of those optimizations.
"""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import accumulate, pairwise
from math import gcd

import cover_bounds

from cover_prices import budget, decide, terminal, thresholds

# f, s, t, a, b, H, n, W
CASES = (
    (10, 15, 65, 616, 657, 16015, 25350, 640617),
    (14, 21, 119, 1555, 1629, 55979, 89964, 4070946),
    (83, 133, 197, 129949, 130926, 28198925, 5685617, 3430393110),
    (23, 36, 69, 12428, 12773, 745672, 149040, 31728484),
)


def slots(k, f, e, flip=False):
    """Defect lists for the short mark prices, by greedy slot matching."""
    gap = k * e - f
    if gap < 0:
        return [[]]
    assert 0 < gap < e
    lower = slots(k, e, gap, not flip)
    weights = [[u * gap + x for u, x, _ in cells] for cells in lower]
    colors = {z for cells in lower for _, _, z in cells}
    qty = k * len(lower) - len(colors)

    def turn(u):
        return k - 1 - u if flip else u

    for tick in range(gap + 1):
        current = []
        for row in range(k):
            val = turn(row) * gap + tick
            for z, prior in enumerate(weights):
                x = val - bisect_left(prior, val)
                assert 0 <= x < e
                current.append((row, x, z))
        if tick == 0:
            paths = [[v] for v in sorted(current)]
            continue
        revised = []
        for v in sorted(current):
            n = len(revised)
            if n < len(paths) and paths[n][-1][:2] < v[:2]:
                revised.append(paths[n] + [v])
        paths = revised
    assert len(paths) >= qty
    paths = paths[:qty]
    for z in range(len(lower)):
        seq = sorted(
            (turn(u), j, x)
            for path in paths
            for j, (u, x, c) in enumerate(path)
            if c == z
        )
        assert all(p[:2] < q[:2] and p[2] <= q[2] for p, q in pairwise(seq))
    return paths


def tables(k, f, e, plus=False):
    """Auxiliary arrays before restoring a cell on each label."""
    gap = k * e - f
    assert 0 < gap < e
    if k * gap < e:
        return [
            [
                (u, x, u)
                for u in range(k)
                for x in range(e)
                if u or (x < e - gap if plus else x >= gap)
            ]
        ]
    lower = tables(k, e, gap, not plus)
    holes = [{} for _ in range(e)]
    missing = defaultdict(list)
    for i, lab in enumerate(lower):
        for x, (v, j, c) in enumerate(lab):
            u = k - 1 - v if plus else v
            assert (u, c) not in holes[x]
            holes[x][u, c] = i
            missing[c].append((u, x, j))
    extra = set()
    for c, lst in missing.items():
        seq = sorted(lst)
        assert all(p[2] + 1 == q[2] for p, q in pairwise(seq))
        front = seq[0][2]
        back = gap - 1 - seq[-1][2]
        for u, n in ((0, front), (k - 1, back)):
            if n:
                assert all(v == k - 1 - u for v, _, _ in lst)
                start = e - n if ((u == 0) == plus) else 0
                extra.update((u, c, y) for y in range(start, start + n))
    labels = [[] for _ in range(len(missing))]
    free = [
        (u, c) for u in range(k) for c in range(len(missing)) if (u, c) not in holes[0]
    ]
    colors = {cell: t for t, cell in enumerate(free)}
    for x in range(e):
        if x:
            prev = {i: slot for slot, i in holes[x - 1].items()}
            moves = {slot: prev[z] for slot, z in holes[x].items() if slot != prev[z]}
            assert all(key in colors for key in moves)
            colors = {moves.get(pos, pos): c for pos, c in colors.items()}
        for (u, c), z in colors.items():
            if (u, c, x) not in extra:
                labels[c].append((u, x, z))
    assert all(len(a) == f for a in labels)
    return [sorted(a) for a in labels]


def restored(k, f, e):
    """Restore a vacancy at the exceptional root and at each transfer."""
    labels = tables(k, f, e)
    rails = defaultdict(list)
    for i, seq in enumerate(labels):
        for u, x, z in seq:
            rails[z].append((x, u, i))
    adj = defaultdict(list)
    initial = {}
    for z, lst in rails.items():
        row = sorted(lst)
        if len(row) < e:
            x, u, i = row[0]
            assert not initial
            initial[i] = (u, x - 1 if x else len(row), z)
        for (x, u, i), (y, v, j) in pairwise(row):
            assert x + 1 == y
            if i != j:
                adj[i].append((j, (v, x, z)))
                adj[j].append((i, (u, y, z)))
    queue = list(initial)
    for i in queue:
        for j, claim in adj[i]:
            if j in initial:
                continue
            initial[j] = claim
            queue.append(j)
    assert len(initial) == len(labels)
    rows = [sorted(seq + [initial[i]]) for i, seq in enumerate(labels)]
    counts = defaultdict(list)
    for seq in rows:
        assert len({pair[:2] for pair in seq}) == f + 1
        for j, (u, x, z) in enumerate(seq):
            assert 0 <= u < k and 0 <= x < e
            counts[z].append((k - 1 - u, j, x))
    for seq in counts.values():
        assert all(p[:2] < q[:2] and p[2] <= q[2] for p, q in pairwise(sorted(seq)))
    return rows


def prices(f, s):
    depth, k, e, _Q, R, C = terminal(f, s)
    L = f - 1
    short = Counter()
    paths = slots(k, f, e)
    assert len(paths) == R
    for seq in paths:
        defects = [u * e + x for u, x, _ in seq]
        for ell in range(k):
            for x in range(e + 1):
                prior = ell * L - x
                target = (k - 1 - ell) * e + x
                rank = target - bisect_left(defects, target)
                assert 0 <= rank < f
                if 0 <= prior <= s:
                    short[rank, prior] += 1
    if (f, s) == (10, 15):
        assert set(short) == {(6, 0), (6, 6), (5, 7), (4, 8), (3, 9), (3, 15)}
    tall = Counter()
    data = Counter()
    rows = restored(k, f, e) if depth else []
    assert len(rows) == C
    for seq in rows:
        for j, (u, x, z) in enumerate(seq):
            if u == k - 1:
                data[1, z, 0] = max(data[1, z, 0], x)
            elif u:
                data[k - 1 - u, z, j] = x
    for z in range(R):
        last = 0
        for ell in range(1, k - 1):
            for j in range(f + 1):
                last = max(last, data[ell, z, j])
                tall[ell * L - last, j] += 1
    if (f, s) == (14, 21):
        for j in range(15):
            assert Counter({n: tall[n, j] for n in range(1, s + 1)}) == Counter(
                (9, 13, max(9, min(13, 18 - j)))
            )
    return short, tall


def word(cols, rows, price, mode):
    dp = [0] * rows
    for i in range(cols):
        dp = list(accumulate((dp[j] + price(i, j) for j in range(rows)), mode))
    return dp[-1]


def dynamic(f, s, counts):
    depth, k, e, Q, R, _C = terminal(f, s)
    A = Q - R
    a = s + 1
    b = s + 2
    H = f * a + s * b
    short, tall = prices(f, s)
    mx = word(f, s + 1, lambda i, j: Q + short[i, j], max)
    mn = word(s, f + 1, lambda i, j: A - tall[i + 1, j], min)
    assert mx <= Q * f + R and mn >= A * s - (k - 2) * R
    intervals = sorted(
        (i * a + j * b, Q + short[i, j]) for i in range(f) for j in range(s + 1)
    )
    heap = [(0, 0)]
    for x, cost in intervals:
        while heap and heap[0][1] < x:
            heappop(heap)
        if heap:
            heappush(heap, (heap[0][0] + cost, x + a))
    cheapest = min(val for val, end in heap if end == H)
    assert cheapest >= Q * (k * f - e + 1)
    intervals = sorted(
        (i * b + j * a, A - tall[i + 1, j]) for i in range(s) for j in range(f + 1)
    )
    ends, dp = [0], [0]
    for x, score in intervals:
        p = bisect_right(ends, x) - 1
        dp.append(max(dp[-1], dp[p] + score))
        ends.append(x + b)
    best = dp[-1]
    assert best <= A * (s + f - 1) - (k - 1) * R
    counts["prices checked"] += f * (s + 1) + s * (f + 1)
    counts["interval instances"] += 1
    counts["max depth dynamic"] = max(depth, counts["max depth dynamic"])
    if any((f, s) == pair[:2] for pair in CASES):
        print("cost tests", f, s, "short", mx, cheapest, "tall", mn, best, flush=True)


def example(row, stats):
    f, s, t, a, b, H, n, W = row
    p, q = s + 1, s
    plan = cover_bounds.Plan(f, s, t, p, q, a, b)
    assert (plan.count, plan.height, plan.upper) == (n, H, W)
    assert (
        plan.lower < W
        and max(est.lower for est in thresholds(W, H, a, b, n) if est.plan == plan) == W
    )
    assert (W - 1) * H >= n * a * b
    scores = [(q * i + p * ((W - 1 - i * a) // b), i) for i in range((W - 1) // a + 1)]
    assert max(scores) == (q * p * t, p * (plan.upper_cost - 1))
    assert all(
        i * a + j * b != H or (i, j) == (f, s)
        for i in range(f + s + 1)
        for j in range(f + s + 1 - i)
    )
    for mult in (1, 17):
        for w, yes in ((W - 1, False), (W, True)):
            X, Y = (w + 1) * mult - 1, (H + 1) * mult - 1
            for pW, pH in ((X, Y), (Y, X)):
                args = pW, pH, b * mult, a * mult, n
                response = decide(*args)
                assert response is not None and response.fits == yes
                if yes:
                    code = cover_bounds.encode(*args, response.witness)
                    assert cover_bounds.read(*args, code) == response.witness
                stats["scaled decisions"] += 1
    prev = []
    for lane in range(t):
        at = lane * (f * q + s * p)
        first = at
        y = 0
        jobs = []
        while at < first + f * q + s * p:
            X, Y, w, h = plan.tile(at)
            assert Y == y and {w, h} == {a, b}
            length = q if h == a else p
            assert plan.tile(at + length - 1) == (X + (length - 1) * w, Y, w, h)
            assert 0 <= X and X + length * w <= W
            jobs.append((Y, Y + h, X, X + length * w))
            stats["packets"] += 1
            at += length
            y += h
        assert at == first + f * q + s * p and y == H and len(jobs) == f + s
        i = j = 0
        while i < len(prev) and j < len(jobs):
            y0, y1, _, z = prev[i]
            y2, y3, x, _ = jobs[j]
            assert max(y0, y2) < min(y1, y3) and z <= x
            i += y1 <= y3
            j += y3 <= y1
            stats["neighbor comparisons"] += 1
        prev = jobs
    print("checked", row, "count width", plan.lower, "fixed width", W, flush=True)


def family(k, depth, mode):
    Q, R, C = k, 1, 0
    for _ in range(depth):
        Q, R, C = k * Q - R, Q, R
    A = Q - R
    h, j, x, y = (Q + 2, 1, Q + 1, 1) if mode == 0 else (1, A, 1, A + 1)
    f, e = h * Q + j * R, h * R + j * C
    c, g = x * Q + y * R, x * R + y * C
    s = (k - 1) * (f - 1) - e
    t = k * c - g
    d = t - c + 1
    u = (d - 1) * Q + 1
    a = s * u + Q
    b = a + u
    plan = cover_bounds.Plan(f, s, t, s + 1, s, a, b)
    assert terminal(f, s) == (depth, k, e, Q, R, C)
    assert gcd(a, b) == 1 and plan.lower_cost == d - 1 and plan.cycle_cost == d
    assert budget(f, s, t) == d and plan.upper_cost == d
    assert terminal(f, s).limits(f, t)[mode] == c - 1
    return plan


def arithmetic(stats):
    for k in (3, 4, 7, 11):
        for depth in range(1, 34):
            for mode in range(2):
                p = family(k, depth, mode)
                assert decide(p.upper, p.height, p.a, p.b, p.count).fits
                assert not decide(p.upper - 1, p.height, p.a, p.b, p.count).fits
                stats["family cases"] += 1
    for mode in range(2):
        p = family(3, 680, mode)
        data = p.upper, p.height, p.a, p.b, p.count
        assert not decide(p.upper - 1, *data[1:]).fits
        cert = cover_bounds.encode(*data, p)
        assert cover_bounds.read(*data, cert) == p
        print(
            "deep case",
            mode,
            "depth",
            680,
            "width bits",
            p.upper.bit_length(),
            "count bits",
            p.count.bit_length(),
            "certificate bits",
            len(cert),
            flush=True,
        )


if __name__ == "__main__":
    totals = Counter()
    for row in CASES:
        dynamic(*row[:2], totals)
        example(row, totals)
    for k in (3, 4, 5, 7):
        Q, R, C = k, 1, 0
        for depth in range(6):
            for h, j in ((1, 1), (2, 1), (1, 2), (3, 4)):
                f, e = h * Q + j * R, h * R + j * C
                s = (k - 1) * (f - 1) - e
                if f * s <= 60000:
                    dynamic(f, s, totals)
            Q, R, C = k * Q - R, Q, R
    arithmetic(totals)
    print(dict(totals))
