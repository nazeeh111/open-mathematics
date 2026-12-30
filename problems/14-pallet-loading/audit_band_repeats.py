"""Finite replays for Exact widths from repeated bands in pallet loading.

These are test oracles. Only band_repeats.py is needed for a decision.
Run with Python 3.10 or later, assertions enabled.
"""

import re
from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import pairwise, product
from pathlib import Path
from random import Random

import band_repeats as br


def _ceil(n, d):
    return -(-n // d)


def compare_widths(count):
    for k, e, J in product(range(3, 15), range(1, 10), range(1, 24)):
        f = k * e + J
        R = f - 1
        s = (k - 1) * R - e
        b = br.profile(f, s)
        if J % max(1, R - e - k * J):
            assert b is None
            continue
        assert (b.K, b.R, b.J, b.e) == (k, R, J, e)
        for A in (1, 2, 3, 5, 11, 19, 2**121 + 13):
            u = (-b.C * A) % b.h
            c = _ceil(b.C * A, b.h)
            D = e * c - R * A
            r = k - 2
            used = _ceil(u, r)
            cuts = b.groups(A)
            g = max(1, b.B - k * J)
            assert (cuts is not None) == (
                not u
                or (
                    used <= D
                    and (used - 1) * (e - 1) < b.B
                    and (not r % g or used == D)
                )
            )
            if A == 1:
                assert (cuts is not None) == ((e - 1) * c < R)
            count["usable tests"] += 1
            if cuts is not None:
                assert sum(n * z for i, n, z in cuts) == u
                assert sum(n for i, n, z in cuts) == D
                assert all(z <= r and J + e * z < b.B for i, n, z in cuts)
                obj = br._Block(b, A)
                assert obj.through(k) == obj.t and obj.through(-obj.stop) == 0
                count["moment totals"] += 1
        for t in (1, k - 1, k, k + 1, 19, 53, 691, 2**53 + 3, 2**413 + 5):
            c = b.C * t // (k * b.C - b.h)
            possible = br.supported(f, s, t)
            if e <= k or (e - 1) * b.least(1) < R:
                assert possible
            if not possible:
                continue
            parts = list(b.pieces(t))
            assert len(parts) <= 4
            assert sum(n * w for n, A, w, c0 in parts) == t
            assert sum(n * c0 for n, A, w, c0 in parts) == c
            for n, A, w, c0 in parts:
                assert n > 0 and w > 0 and c0 >= 0
                if A:
                    block = br._Block(b, A)
                    assert (w, c0) == (block.t, block.t - block.d)
            count["decompositions"] += 1


def literal(k, e, J, A, count, figures=False):
    """Recover ordinary tracks from rank equalities without prefix formulas."""
    f = k * e + J
    R = f - 1
    s = (k - 1) * R - e
    b = br.profile(f, s)
    c = _ceil(b.C * A, b.h)
    u = b.h * c - b.C * A
    D = e * c - R * A
    t = k * c - A
    B = R - e
    r = k - 2
    grow = [max(0, min(r, u - i * r)) for i in range(D)]
    assert sum(grow) == u
    labels = [i for i in range(D) for _ in range(J + e * grow[i])]
    assert len(labels) == (D - A) * B
    gaps = set()
    for pos, i in enumerate(labels):
        left, x = divmod(pos, B)
        row = k + labels[left * B] - i
        assert 0 <= row <= k
        if grow[i]:
            assert row >= k - 1
            if row == k - 1:
                assert x > 0
        gaps.add((i, row, x + 1))
    assert len(gaps) == len(labels)
    paths = []
    raw = Counter()

    def track(rows):
        assert rows[0][0] == 1 and rows[-1][0] == s + f
        for (r, n, z), (rr, nn, zz) in pairwise(rows):
            if z == zz:
                assert rr == r + 1 and nn > n
            else:
                assert zz == z - 1 and rr == r + 2
        paths.append(rows)

    for i in range(D):
        orders = []
        for row in range(k + 1):
            for x in range(1, 1 + (R if 0 < row <= grow[i] else B)):
                if (i, row, x) in gaps:
                    continue
                if row == 0:
                    z = -i
                    n = x
                    rr = n
                elif row == k:
                    z = -i - 2
                    n = (k - 2) * R + x
                    rr = n + f
                else:
                    z = -i - 1
                    n = (row - 1) * R + x
                    rr = len(orders) + 2
                    assert 0 < rr - n < f
                orders.append((rr, n, z))
                raw[z, n] += 1
        assert len(orders) == s + f - 2
        track(orders)
    levels = range(-D - k, k + 1)
    w = Counter()
    for n in range(1, s):
        if n % R:
            for z in levels:
                w[z + 1, n + R] = w[z, n] + raw[z, n] - raw[z, n + 1]
    for n in range((k - 2) * R, 0, -R):
        for z in levels:
            w[z, n] = w[z + 1, n + R] - raw[z, n] + raw[z, n + 1]
    for (z, p), freq in sorted(w.items()):
        if not freq:
            continue
        assert R <= p <= s and freq > 0
        for _ in range(freq):
            track(
                [(n, n, z) for n in range(1, p + 1)]
                + [(n + f, n, z - 1) for n in range(p - R + 1, s + 1)]
            )
    assert len(paths) == t - c

    hist = defaultdict(list)
    seen = Counter()
    for path in paths:
        start = path[0][2]
        last = {}
        for rr, n, z in path:
            hist[z, n].append(rr - n)
            last[z] = rr
        for z in levels:
            for rr in range(1, s + f + 1):
                if start < z or z in last and last[z] < rr:
                    seen[z, rr] += 1
    out = []
    obj = br._Block(b, A)
    for z in levels:
        size = len(hist[z, 1])
        for n in range(1, s + 1):
            hist[z, n].sort()
            assert len(hist[z, n]) == size
        for i in range(size):
            prior = [hist[z, n][i] for n in range(1, s + 1)]
            assert prior == sorted(prior)
            selected = {n + j for n, j in enumerate(prior, 1)}
            lane = []
            oracle = obj.locate(len(out))
            assert oracle.z == z and oracle.local == i
            for rr in range(1, f + s + 1):
                step = (rr in selected, seen[z, rr])
                lane.append(step)
                seen[z, rr] += int(step[0])
                assert oracle.packet(rr) == step
                count["packets"] += 1
            out.append(lane)
    assert len(out) == t
    before = []
    for lane in out:
        y = 0
        now = []
        for long, left in lane:
            top = y + s + 1 + long
            assert 0 <= left <= t - c - long
            for low, high, right in before:
                if low < top and y < high:
                    assert right <= left
                    count["adjacent pairs"] += 1
            now.append((y, top, left + long))
            y = top
        assert y == (s + 1) * (s + f) + s
        before = now
    count["literal blocks"] += 1
    count["multiple extension labels"] += int(sum(z > 0 for z in grow) > 1)
    if figures:
        return out, sorted(gaps)


def original(count):
    tests = [
        (7, 10, 41, 12),
        (7, 10, 11, 10),
        (5, 11, 23, 12),
        (7, 17, 35, 17),
        (6, 19, 34, 19),
        (8, 13, 7, 13),
    ]
    for f, s, t, q in tests:
        b = br.profile(f, s)
        d = t - b.saving(t)
        u = max(1, d - 1)
        a = q * u + 1
        v = a + u
        W = t * q * v + d
        H = f * a + s * v
        N = t * (f * q + s * (q + 1))
        for scale, flip, rev in product((1, 5), (False, True), (False, True)):
            h = scale * H + scale - 1
            for w in (scale * W - 1, scale * W, scale * W + scale - 1):
                args = (
                    *((h, w) if flip else (w, h)),
                    *((scale * v, scale * a) if rev else (scale * a, scale * v)),
                    N,
                )
                res = br.decide(*args)
                assert res is not None and res.fits == (w >= scale * W)
                if res.fits:
                    p = res.witness
                    bits = br.encode(*args, p)
                    assert br.read(*args, bits) == p
                    for i in (0, N // 2, N - 1):
                        x, y, u0, v0 = p.tile(i)
                        assert 0 <= x <= args[0] - u0 and 0 <= y <= args[1] - v0
                        assert {u0, v0} == set(args[2:4])
                else:
                    assert res.upper == N - 1
                count["raw decisions"] += 1
        plan = br.decide(W, H, a, v, N).witness
        assert plan.width == W and plan.d == d
        events = []
        for i in range(N):
            x, y, U, V = plan.tile(i)
            assert 0 <= x <= W - U and 0 <= y <= H - V and {U, V} == {a, v}
            events.extend(((y, 1, x, x + U), (y + V, 0, x, x + U)))
        active = []
        for y, start, x, X in sorted(events):
            i = bisect_left(active, (x, X))
            if start:
                assert i == 0 or active[i - 1][1] <= x
                assert i == len(active) or active[i][0] >= X
                active.insert(i, (x, X))
            else:
                assert active.pop(i) == (x, X)
        assert not active
        count["tiles swept"] += N
        print(
            "first width",
            W,
            H,
            a,
            v,
            N,
            "budget",
            d,
            "residual at prior",
            (W - 1) * H - N * a * v,
            flush=True,
        )


def giant(count):
    R = Random(913)
    for power in (29, 137, 510):
        m = 2**power
        for K, e, J, t in [
            (3, 2, 1, 30 * m + 11),
            (m + 3, 1, m + 1, m * m + 21),
            (m + 4, m + 1, (m + 3) * (m + 1) - 1 + m, m**3 + 5),
        ]:
            f = K * e + J
            s = (K - 1) * (f - 1) - e
            spec = br.profile(f, s)
            assert spec is not None and br.supported(f, s, t)
            q = s + 1
            a = q * t + 1
            b = a + t
            plan = br.Plan(f, s, t, q + 1, q, a, b)
            x = (plan.width, plan.height, a, b, plan.count)
            assert br.decide(*x).fits and not br.decide(x[0] - 1, *x[1:]).fits
            assert br.read(*x, br.encode(*x, plan)) == plan
            count["max target bits"] = max(
                count["max target bits"], plan.count.bit_length()
            )
            for i in (0, plan.count // 2, plan.count - 1, R.randrange(plan.count)):
                X, Y, W, H = plan.tile(i)
                assert (
                    0 <= X <= plan.width - W
                    and 0 <= Y <= plan.height - H
                    and {W, H} == {a, b}
                )
                count["huge lookups"] += 1


def figures(count):
    out, gaps = literal(3, 2, 1, 1, Counter(), True)
    text = Path(__file__).with_name("repeated-bands.tex").read_text()
    runs = re.findall(r"\\drawlane\{([0-9]+)\}\{([0-9,/]+)\}", text)
    assert len(runs) == len(out)
    for i, (n, items) in enumerate(runs):
        assert i == int(n)
        expect = []
        for item in items.split(","):
            size, flag, offset = map(int, item.split("/"))
            expect.extend([(bool(flag), offset)] * size)
        assert expect == out[i]
        count["figure packets"] += len(expect)
    assert gaps == [(0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 2, 4)]


def main():
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    count = Counter()
    compare_widths(count)
    print("arithmetic", dict(count), flush=True)
    for z in [
        (3, 2, 2, 1),
        (3, 2, 1, 1),
        (3, 2, 1, 2),
        (3, 2, 1, 3),
        (4, 1, 1, 1),
        (4, 1, 1, 2),
        (4, 1, 3, 1),
        (5, 1, 1, 1),
        (5, 1, 1, 2),
        (5, 2, 6, 1),
        (5, 2, 3, 2),
        (5, 2, 8, 1),
        (6, 2, 6, 1),
        (5, 3, 10, 1),
        (4, 3, 2, 1),
        (4, 2, 2, 1),
        (4, 2, 3, 1),
        (4, 2, 4, 1),
        (3, 3, 4, 2),
        (3, 5, 3, 1),
        (4, 7, 5, 1),
        (4, 6, 6, 1),
        (5, 5, 8, 1),
        (5, 6, 6, 1),
    ]:
        b = br.profile(z[0] * z[1] + z[2], (z[0] - 1) * (z[0] * z[1] + z[2] - 1) - z[1])
        if b and b.groups(z[-1]) is not None:
            literal(*z, count)
    print("rank reconstruction", dict(count), flush=True)
    original(count)
    giant(count)
    figures(count)
    print("passed", dict(count))


if __name__ == "__main__":
    main()
