"""Checks of the literal tables, the nine cones, and the original five inputs.

Run with Python 3.10 or later and assertions enabled. For a slower check of
individual addresses of the opening example, pass --every-tile.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from itertools import accumulate, pairwise
from math import gcd
from random import Random

import repeated_blocks as reader


def sweep(events):
    live = []
    comparisons = 0
    for y, tag, interval in sorted(events):
        i = bisect_left(live, interval)
        if tag < 0:
            assert live.pop(i) == interval
        else:
            if i:
                assert live[i - 1][1] <= interval[0]
                comparisons += 1
            if i < len(live):
                assert interval[1] <= live[i][0]
                comparisons += 1
            live.insert(i, interval)
    assert not live
    return comparisons


def symbolic(t, stats):
    """Rebuild the offsets by unit heights, check neighboring orders by signs."""
    d, line, cuts = reader.BLOCKS[t]
    assert len(line) == t and sum(v for _, v in cuts) == 166
    profile = [0] * 383
    last = []
    old = []
    charge = Counter()
    for i, name in enumerate(line):
        P = [int(x, 21) for x in reader.WORDS[name]]
        jumps = [p + j for j, p in enumerate(P)]
        flags = [int(r in jumps) for r in range(31)]
        assert len(jumps) == sum(flags) == 11
        highs = list(accumulate((12 + z for z in flags), initial=0))
        positions = []
        new = []
        face = []
        p = q = 0
        old_short = old_long = 0
        for (y, end), z in zip(pairwise(highs), flags):
            left = max(profile[y:end])
            assert left + z <= d
            face += [left + z] * (end - y)
            mass = sum(v for x, v in cuts if y <= x < end)
            for x, _ in cuts:
                if y <= x < end and z:
                    charge[x] += 1
            at = old_short + old_long, p + q, old_long, q
            p += (1 - z) * mass
            q += z * mass
            old_short += 1 - z
            old_long += z
            stop = old_short + old_long, p + q, old_long, q
            new.append((at, stop, left + z))
            positions.append((left, z, mass))
            for start0, stop0, right0 in old:
                if right0 <= left:
                    continue
                # Lex order of the two affine clocks must hold for integers m>=0.
                # If the round difference is zero at m=0 and increases strictly,
                # then only the base value of the long-rank comparison matters.
                def weak(x, y):
                    if y[0] < x[0] or y[1] < x[1]:
                        return False
                    if x[0] < y[0]:
                        return True
                    return x[2] <= y[2] and (x[1] < y[1] or x[3] <= y[3])
                assert weak(stop0, at) or weak(stop, start0)
                stats["affine comparisons"] += 1
        assert (old_short, old_long, p, q) == (20, 11, 103, 63)
        assert tuple(positions) == reader._seed(t)[i]
        profile, old = face, new
        last.append(positions)
    if t == 166:
        assert set(charge.values()) == {d} and len(charge) == len(cuts)
    print("block", t, d, "height sum of exposed offsets", sum(profile),
          "clock entries", len(cuts))
    stats["template packets"] += t * 31
    stats["templates"] += 1
    return last


def original(t, v, u, stats, every=False):
    d = (63 * t + 165) // 166
    assert u >= d
    s, f = 11 + 63 * v, 20 + 103 * v
    q, p = f, f + 1
    a = f * u + 1
    b = a + u
    W = t * q * b + d
    H = f * a + s * b
    N = (f * q + s * p) * t
    data = (W, H, a, b, N)
    assert gcd(a, b) == 1 and p * a - q * b == 1
    assert reader.decide(W - 1, H, a, b, N) == (False, None)
    assert reader.decide(W, H, b, a, N + 1) == (False, None)
    assert reader.decide(W + u - d, H, a, b, N + 1) == (False, None)
    assert reader.decide(H, W, a, b, 1)[0]
    yes, code = reader.decide(*data)
    assert yes
    plan = reader.read(*data, code)
    assert plan and plan.count == N and plan.v == v and plan.t == t
    assert len(code) == 1 + 4 * max(W, H).bit_length()
    for n in (1, N // 2, N):
        raw = H, W, b, a, n
        other = reader.write(*raw, plan._replace(transpose=True))
        x, y, w, z = reader.lookup(*data, code, n - 1)
        assert reader.lookup(*raw, other, n - 1) == (y, x, z, w)
        stats["prefix queries"] += 1
    # At the preceding width enumerate the full horizontal score envelope,
    # whenever its length is suitable for direct enumeration.
    if W // a <= 125000:
        scores = [q * i + p * ((W - 1 - i * a) // b)
                  for i in range((W - 1) // a + 1)]
        assert max(scores) == p * q * t
        assert [i for i, x in enumerate(scores) if x == p * q * t] == [
            p * j for j in range(d)
        ]
        stats["row supports"] += len(scores)
    if v <= 1 and t <= 166:
        events = []
        j = 0
        while j < N:
            x, y, w, z = reader.lookup(*data, code, j)
            assert (w, z) in ((a, b), (b, a))
            width = 1 if every else (p if w == a else q)
            assert 0 <= x < x + width * w <= W and 0 <= y < y + z <= H
            if not every:
                assert reader.lookup(*data, code, j + width - 1) == (
                    x + (width - 1) * w, y, w, z)
            events.extend(((y, 1, (x, x + w * width)),
                           (y + z, -1, (x, x + w * width))))
            j += width
        assert j == N
        stats["sweep comparisons"] += sweep(events)
        stats["individual tiles" if every else "tiles in packets"] += j
    else:
        for j in (0, N // 2, N - 1):
            x, y, w, z = reader.lookup(*data, code, j)
            assert {w, z} == {a, b} and 0 <= x < x+w <= W and 0 <= y < y+z <= H
            stats["large addresses"] += 1
    stats["boards"] += 1
    if t == 166 and not v:
        print("opening", *data, code, reader.lookup(*data, code, 12345))
    return data


def charges(v, stats):
    """Exact extrema along all words and all short-interval covers at small v."""
    import heapq

    s = 11 + 63 * v
    f = 20 + 103 * v
    h = 4 + 23 * v
    a, b = s + 1, s + 2
    H = f * a + s * b
    times = []
    best = [0] * (s + 1)
    for n in range(1, f + 1):
        costs = []
        for j in range(s + 1):
            mark = s + 1 - max(0, min(h - 1, j - h))
            val = 5 + int(n == s + 1) + int(n == f - s) + int(n == mark)
            times.append(((n - 1) * a + j * b, val))
            costs.append(val)
        best = [x + y for x, y in zip(accumulate(best, max), costs)]
    assert max(best) == 103 * (1 + 5 * v)
    heap = [(0, 0)]
    for start, val in sorted(times):
        while heap and heap[0][1] < start:
            heapq.heappop(heap)
        if heap:
            heapq.heappush(heap, (heap[0][0] + val, start + a))
    assert min(c for c, y in heap if y == H) == 166 * (1 + 5 * v)
    stats["short jobs"] += len(times)


def main():
    if not __debug__:
        raise SystemExit("enable assertions")
    args = ArgumentParser()
    args.add_argument("--every-tile", action="store_true")
    flags = args.parse_args()
    stats = Counter()
    for t in reader.BLOCKS:
        symbolic(t, stats)
    rng = Random(5503)
    for t in [*range(1, 10001), *(rng.getrandbits(1350) + 1 for _ in range(64))]:
        terms = list(reader.groups(t))
        assert len(terms) in (1, 2) and min(m for m, a, b in terms) > 0
        assert sum(m * a for m, a, b in terms) == t
        assert sum(m * b for m, a, b in terms) == (63 * t + 165) // 166
        stats["budgets"] += 1
    for t, (d, _, _) in reader.BLOCKS.items():
        original(t, 0, max(63, d), stats, flags.every_tile and t == 166)
    print("templates and ordinary", dict(stats), flush=True)
    for v in range(7):
        charges(v, stats)
    original(166, 1, 93, stats)
    for bits in (4, 8, 50, 128, 513, 1024):
        v = 1 << bits
        data = original(166 * v**2, v, 64 * v**2, stats)
        print("input bits", *(x.bit_length() for x in data), flush=True)
    print("all", dict(stats))


if __name__ == "__main__":
    main()
