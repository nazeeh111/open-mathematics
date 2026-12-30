"""Check the score plateau and the one-tile column exchange in original units."""

from collections import Counter
from itertools import pairwise
from math import gcd
from random import Random

from track_stretch_code import (
    deficiency_tile,
    exact_family,
    family,
    family_tile,
    lookup,
    plateau,
    read,
)


def check_rows(v, stats):
    P = family(v)
    W, H = P.base + 1, P.height
    a, b, N = P.a, P.b, P.count
    bands = []
    Y = {0, H}
    # Compress the literal tiles only after testing each one.
    for i in range(N - 1):
        x, y, w, z = deficiency_tile(v, i)
        assert 0 <= x < x + w <= W and 0 <= y < y + z <= H and {w, z} == {a, b}
        assert family_tile(H, W, b, a, N - 1, i) == (y, x, z, w)
        if bands and bands[-1][1:] == (x, y, y + z):
            bands[-1] = (bands[-1][0], x + w, y, y + z)
        else:
            bands.append((x, x + w, y, y + z))
            Y.update((y, y + z))
        stats["deficiency tiles"] += 1
    for y in sorted(Y)[:-1]:
        line = sorted(
            (left, right) for left, right, bottom, top in bands if bottom <= y < top
        )
        assert all(r <= l for (_, r), (l, _) in pairwise(line))
        stats["swept lines"] += 1
    stats["row bands"] += len(bands)
    for W in range(P.base + 1, P.base + 4 * v + 1):
        actual = N - (W < P.upper)
        assert exact_family(W, H, a, b, N) == exact_family(H, W, b, a, 1) == actual
        for i in (0, actual // 2, actual - 1):
            x, y, w, z = family_tile(W, H, b, a, actual, i)
            assert {w, z} == {a, b} and 0 <= x < x + w <= W and 0 <= y < y + z <= H
            stats["family queries"] += 1
    for W in (P.base, P.base + 4 * v + 1):
        assert exact_family(W, H, a, b, N) is None
    stats["deficiency boards"] += 1


def check_score(k, s, h, t, extra, rng, stats):
    f = (k - 1) * (s + 1) - h
    d = (s * t + k * s - h - 1) // (k * s - h)
    u = d + extra
    a = f * u + 1
    b = a + u
    W0 = t * f * b
    H = f * a + s * b
    N = t * (f * f + s * (f + 1))
    assert gcd(a, b) == 1 and s * u < a
    for width, limit in ((W0 + d - 1, N - 1), (W0 + d, N), (W0 + u, N)):
        for n in (N, N + 1) if limit < N else (1, N // 2, N, N + 1):
            A, B, c, e = (width, H, a, b) if rng.randrange(2) == 0 else (H, width, b, a)
            ans = plateau(A, B, c, e, n)
            assert ans is not None and ans[0] == (n <= limit), (
                k,
                s,
                h,
                t,
                d,
                u,
                A,
                B,
                c,
                e,
                n,
                ans,
            )
            stats["raw decisions"] += 1
            if ans[0]:
                P = read(A, B, c, e, n, ans[1])
                assert P and P.count >= n
                if rng.randrange(32) == 0:
                    x, y, w, z = lookup(A, B, c, e, n, ans[1], rng.randrange(n))
                    assert (
                        {w, z} == {a, b} and 0 <= x < x + w <= A and 0 <= y < y + z <= B
                    )
                    stats["score queries"] += 1
    for width in (W0 + d - 1, W0 + u):
        best = max(f * i + (f + 1) * ((width - a * i) // b) for i in range(f + 1))
        assert best == f * (f + 1) * t
        stats["score checks"] += 1
    stats["score examples"] += 1


def main():
    rng = Random(992211)
    stats = Counter()
    for k in range(3, 7):
        for s in range(2, 23):
            for h in range(1, s):
                if s * s + h * h - k * s * h > gcd(s, h) ** 2:
                    continue
                check_score(
                    k, s, h, rng.randrange(1, 12 * s), rng.randrange(19), rng, stats
                )
    print("plateaus", dict(stats), flush=True)
    for v in (2, 3, 4, 5):
        check_rows(v, stats)
    for v in (2**160 + 55, 2**510 + 17):
        P = family(v)
        for i in (0, P.count // 2, P.count - 2):
            x, y, w, z = deficiency_tile(v, i)
            assert (
                {w, z} == {P.a, P.b}
                and 0 <= x < x + w <= P.base + 1
                and 0 <= y < y + z <= P.height
            )
            stats["large exchange addresses"] += 1
    print("all", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
