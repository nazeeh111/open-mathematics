"""Check coordinates from unit edge flows, then replay original binary inputs."""

from collections import Counter, defaultdict
from dataclasses import replace
from math import gcd
from random import Random

from track_bounds import Plan, decide, verify

from audit_stretch import expand
from track_stretch import Neighbor, pieces, tile


def compare(k, d, g, s, h, rng, stats):
    R = Neighbor(k, d, g, s, h)
    labels, colors, E, L = expand(R.table)
    n = s + R.f
    elems = defaultdict(list)
    visits = defaultdict(list)
    ends = Counter()
    for w, seq in enumerate(colors):
        P = [u + b - x for x, u, b, c in seq]
        assert 0 <= P[0] and P[-1] <= R.f and P == sorted(P)
        elems[L[w]].append(P)
    for c, row in enumerate(labels):
        for u in range(k):
            seq = [b + u for b, (v, x, w) in enumerate(row) if v == u]
            assert seq and seq == list(range(seq[0], seq[-1] + 1))
            visits[E[c] + u].append(seq[0])
        ends[E[c] + k - 1] += 1
    i = 0
    q = R.f
    p = q + 1
    a = q * (d + 1) + 1
    b = a + d + 1
    U = q * b
    size = q * R.f + p * s
    prev = []
    for z in sorted(elems):
        front = [
            sum(v for end, v in ends.items() if end < z) + sum(x > r for x in visits[z])
            for r in range(n)
        ]
        rank_order = [sorted(group, reverse=True) for group in zip(*elems[z])]
        for lane in zip(*rank_order):
            long = {j + p0 for j, p0 in enumerate(lane)}
            assert len(long) == s
            m = y = pos = 0
            here = []
            for r in range(n):
                typ = int(r in long)
                off = front[r]
                assert R.packet(i, r) == (typ, off, m), (
                    k,
                    d,
                    g,
                    s,
                    h,
                    i,
                    r,
                    R.packet(i, r),
                    (typ, off, m),
                )
                width, height, num = (a, b, p) if typ else (b, a, q)
                x = i * U + off
                assert 0 <= x < x + num * width <= R.t * U + d
                if rng.randrange(32) == 0 or (not i and not r):
                    loc = rng.randrange(num)
                    index = i * size + q * r + (p - q) * m + loc
                    assert R.tile(a, b, p, q, index) == (
                        x + width * loc,
                        y,
                        width,
                        height,
                    )
                    stats["tile addresses"] += 1
                while pos < len(prev) and prev[pos][1] <= y:
                    pos += 1
                j = pos
                while j < len(prev) and prev[j][0] < y + height:
                    assert prev[j][2] <= x
                    stats["adjacent checks"] += 1
                    j += 1
                here.append((y, y + height, x + num * width))
                stats["packets"] += 1
                stats["represented tiles"] += num
                m += typ
                front[r] += typ
                y += height
            assert y == q * a + s * b and m == s
            i += 1
            prev = here
    assert i == R.t
    stats["expanded blocks"] += 1


def original(P, stats, all_tiles):
    W, H, a, b, N = P.upper, P.height, P.a, P.b, P.count
    data = W, H, a, b, N
    assert verify(*data, P)
    assert not verify(W - 1, H, a, b, N, P)
    assert not verify(W, H - 1, a, b, N, P)
    assert not verify(W, H, a, b, N + 1, P)
    result = decide(*data)
    assert result and result.fits and result.witness == P
    parts = list(pieces(P))
    assert 1 <= len(parts) <= 2
    assert sum(r * d for r, d, g in parts) == P.layered
    assert sum(r * (P.k * d - g) for r, d, g in parts) >= P.t
    if P.minimum is not None:
        reply = decide(W - 1, H, a, b, N)
        assert reply and not reply.fits and reply.upper == N - 1
        stats["sharp neighbors"] += 1
    stats["inputs"] += 1
    stats["blocks " + str(len(parts))] += 1
    if P.use_rotation:
        stats["rotations"] += 1
    else:
        stats["layered"] += 1
        if not P.direct:
            stats["newly indexed"] += 1
    for Q, factor in (
        (replace(P, transpose=True), 1),
        (replace(P, a=5 * P.a, b=5 * P.b), 5),
    ):
        dims = (H, W) if Q.transpose else (5 * W + 4, 5 * H + 4)
        assert verify(*dims, Q.b, Q.a, N, Q)
        for j in (0, N // 2, N - 1):
            x, y, w, v = tile(P, j)
            expected = (y, x, v, w) if Q.transpose else (5 * x, 5 * y, 5 * w, 5 * v)
            assert tile(Q, j) == expected
            stats["transforms"] += 1
    prev = []
    index = 0
    for _ in range(P.t):
        here = []
        pos = y = 0
        for _ in range(P.s + P.f):
            x, bottom, w, v = tile(P, index)
            assert y == bottom and {w, v} == {a, b}
            num = P.p if w == a else P.q
            assert 0 <= x < x + num * w <= W
            for loc in range(1, num) if all_tiles else (num - 1,):
                assert tile(P, index + loc) == (x + w * loc, y, w, v)
                stats["row queries"] += 1
            while pos < len(prev) and prev[pos][1] <= y:
                pos += 1
            j = pos
            while j < len(prev) and prev[j][0] < y + v:
                assert prev[j][2] <= x
                stats["adjacent checks"] += 1
                j += 1
            here.append((y, y + v, x + num * w))
            y += v
            index += num
            stats["rows"] += 1
        assert y == H
        prev = here
    assert index == N
    stats["represented tiles"] += N


def example(k, s, h, t):
    f = (k - 1) * (s + 1) - h
    step = t + 5
    return Plan(k, s, h, t, f * step + 1, (f + 1) * step + 1, f + 1, f)


def main():
    small = Counter()
    seed = Plan(3, 8, 3, 13, 121, 129, 16, 15)
    assert not seed.direct
    assert (seed.upper, seed.height, seed.count) == (25160, 2847, 4589)
    assert tile(seed, 3000) == (16515, 1355, 129, 121)
    original(seed, small, True)
    print("opening", dict(small), flush=True)
    inputs = Counter()
    for row in (
        (3, 21, 8, 34),
        (3, 13, 5, 17),
        (3, 17, 7, 14),
        (4, 15, 4, 21),
        (3, 42, 16, 89),
        (4, 15, 4, 9),
        (3, 11, 4, 29),
        (3, 30, 8, 172),
    ):
        original(example(*row), inputs, False)
    rng = Random(231979)
    for k in (3, 4, 5):
        for _ in range(18):
            s = rng.randint(2, 13)
            h = rng.randrange(1, s)
            t = rng.randint(1, k * s + 2)
            original(example(k, s, h, t), inputs, False)
    print("originals", dict(inputs), flush=True)
    stats = Counter()
    for k in (3, 4, 5):
        pairs = [
            (d, g)
            for d in range(2, 20)
            for g in range(1, d)
            if gcd(d, g) == 1 and d * d + g * g - k * d * g <= 1
        ]
        rng.shuffle(pairs)
        for d, g in pairs[:30]:
            c = pow(g, -1, d)
            e = (c * g - 1) // d
            m = rng.choice([1, 2])
            delta = rng.choice([1, 2, 3])
            compare(k, d, g, m * d + delta * c, m * g + delta * e, rng, stats)
        print("through K", k, dict(stats), flush=True)
    for row in (
        (3, 5, 2, 8, 3),
        (3, 13, 5, 21, 8),
        (3, 17, 7, 22, 9),
        (3, 21, 8, 29, 11),
    ):
        compare(*row, rng, stats)
    print("all", dict(stats), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
