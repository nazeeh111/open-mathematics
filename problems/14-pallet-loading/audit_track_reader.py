"""Direct-access tests with comparison to all expanded packets and very large indices."""

from collections import Counter
from random import Random

from track_arrays import layered
from track_bounds import admissible
from track_index import Primitive

rng = Random(55)
stats = Counter()


def replay(k, d, g, scale, h):
    s = d * scale
    R = Primitive(k, d, g, scale, h)
    q = R.f
    p = q + 1
    a = q * (d + 5) + 1
    b = p * (d + 5) + 1
    n = q * R.f + p * s
    for i, seq in enumerate(layered(k, s, h, d, g)):
        j = 0
        for r, (kind, x) in enumerate(seq):
            v = R.packet(i, r)
            assert v == (kind, x, j), (k, d, g, s, h, i, r, v, (kind, x, j))
            stats["packet replays"] += 1
            if rng.randrange(80) == 0:
                loc = rng.randrange(p if kind else q)
                k0 = i * n + r * q + j + loc
                wid, hei = (a, b) if kind else (b, a)
                exp = i * q * b + x + loc * wid, r * a + j * (b - a), wid, hei
                assert R.tile(a, b, p, q, k0) == exp
                stats["tile replays"] += 1
            j += kind
        assert j == s
    stats["literal cases"] += 1


def large(k, d, g, scale, h):
    d * scale
    R = Primitive(k, d, g, scale, h)
    n = R.f + R.s
    q = R.f
    p = q + 1
    a = q * (d + 1) + 1
    b = p * (d + 1) + 1
    W = q * b * R.t + d
    H = R.f * a + R.s * b
    N = R.t * (q * R.f + p * R.s)
    for tile in (0, N - 1, N // 2):
        x, y, w, v = R.tile(a, b, p, q, tile)
        assert 0 <= x < x + w <= W and 0 <= y < y + v <= H and {w, v} == {a, b}
        stats["large tiles"] += 1
    for i in (0, R.t // 3, R.t - 2):
        r = rng.randrange(1, n - 1)
        b0, o0, z0 = R.packet(i, r)
        assert R.previous(i, r + 1) == z0 + b0 and 0 <= o0 <= d - b0
        for rr in range(r - 1, r + 2):
            b1, o1, z1 = R.packet(i + 1, rr)
            if r * a + z0 * (b - a) < (rr + 1) * a + (z1 + b1) * (
                b - a
            ) and rr * a + z1 * (b - a) < (r + 1) * a + (z0 + b0) * (b - a):
                assert o0 + b0 <= o1
        stats["large neighbor triples"] += 1
    print(
        "Large input bit lengths K,d,g,W,H,N",
        *(x.bit_length() for x in (k, d, g, W, H, N)),
        flush=True,
    )


if __name__ == "__main__":
    for k in range(3, 6):
        for d in range(2, 13):
            for g in range(1, d):
                if (d, g) != admissible(k, d, g):
                    continue
                replay(k, d, g, 1, g)
                if d <= 5:
                    replay(k, d, g, 2, max(1, 2 * g - 1))
        print("Through K", k, dict(stats), flush=True)
    for k, d, g in ((3, 21, 8), (3, 34, 13), (4, 15, 4), (4, 26, 7), (5, 24, 5)):
        assert (d, g) == admissible(k, d, g), (k, d, g, admissible(k, d, g))
        replay(k, d, g, 1, g)
    print("Compared", dict(stats), flush=True)
    d, g = 3, 1
    for _ in range(22):
        d, g = 3 * d - g, d
    large(3, d, g, 1, g)
    E = (1 << 511) + 3
    large(3, 2 * E + 1, E, 1, E)
    large(E, E, 1, 1, 1)
    print("Pass", dict(stats), flush=True)
