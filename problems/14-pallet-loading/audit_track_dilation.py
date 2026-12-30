"""Test nonintegral stretches that need the simultaneous rounding lemma."""

from collections import Counter
from math import gcd
from random import Random

from track_arrays import layered
from track_bounds import Plan, decide, sharp, verify


def check(k, s, h, d, g, c, rng):
    assert d * h <= s * g and (s // d) * g < h and gcd(d, g) == 1 and sharp(k, d, g)
    f = (k - 1) * (s + 1) - h
    t = k * d - g
    a = f * (d - 1) + 1
    b = a + d - 1
    P = Plan(k, s, h, t, a, b, f + 1, f)
    H = P.height
    U = f * b
    W = t * U + d
    proof = decide(W, H, a, b, P.count)
    if proof is not None:
        assert proof.fits and verify(W, H, a, b, P.count, proof.witness)
        c["recognized positives"] += 1
    prev = []
    ct = 0
    N = 0
    target = rng.randrange(P.count)
    for i, word in enumerate(layered(k, s, h, d, g)):
        here = []
        pos = y = 0
        for typ, off in word:
            wid, z, size = (a, b, f + 1) if typ else (b, a, f)
            l = i * U + off
            r = l + wid * size
            assert 0 <= l < r <= W
            while pos < len(prev) and prev[pos][1] <= y:
                pos += 1
            x = pos
            while x < len(prev) and prev[x][0] < y + z:
                assert prev[x][2] <= l
                c["adjacent comparisons"] += 1
                x += 1
            here.append((y, y + z, r))
            if (
                N <= target < N + size
                and P.layered == d
                and P.necessary == d
                and not P.direct
            ):
                assert P.tile(target, expand=True) == (
                    l + wid * (target - N),
                    y,
                    wid,
                    z,
                )
                c["expanded reads"] += 1
            N += size
            c["packets"] += 1
            y += z
        assert y == H
        prev = here
        ct += 1
    assert ct == t and N == P.count
    c["boards"] += 1
    c["tiles in packets"] += N


def main():
    rng = Random(210855)
    stats = Counter()
    for k in range(3, 7):
        pool = []
        for d in range(3, 20):
            for g in range(1, d):
                if gcd(d, g) > 1 or not sharp(k, d, g):
                    continue
                for e in range(1, d):
                    for m in (1, 2):
                        s = m * d + e
                        h = s * g // d
                        if m * g < h and s * (g - 1) < h * d:
                            pool.append((k, s, h, d, g))
        rng.shuffle(pool)
        for row in pool[:45]:
            check(*row, stats, rng)
    check(3, 8, 3, 5, 2, stats, rng)
    check(3, 21, 8, 13, 5, stats, rng)
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
