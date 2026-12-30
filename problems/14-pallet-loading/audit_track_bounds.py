"""Reconstruct the bounds and original dimensions of the examples in track-bound.tex.

Use --full to sweep all packet positions in the small public-interface tests.
No external solver or companion code is used.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

from track_arrays import layered
from track_bounds import (
    Plan,
    admissible,
    blocks,
    decide,
    lower,
    rates,
    sharp,
    thresholds,
    verify,
)
from track_index import Extended

# K, s, h, lane count, required integer budget
EXAMPLES = (
    (3, 3, 1, 8, 3),
    (3, 8, 3, 21, 8),
    (3, 21, 8, 55, 21),
    (3, 34, 13, 89, 34),
    (4, 56, 15, 209, 56),
    (3, 11, 4, 29, 12),
    (3, 29, 11, 76, 30),
    (3, 30, 8, 172, 64),
)


def board(k, s, h, t, d):
    f = (k - 1) * (s + 1) - h
    u = max(1, d - 1)
    return Plan(k, s, h, t, f * u + 1, (f + 1) * u + 1, f + 1, f)


def raw(P):
    return P.upper, P.height, P.a, P.b, P.count


def verify_row_price(P):
    """Check every congruence class of the number of vertical tiles.

    Replacing p short widths with q long ones preserves the score and saves
    positive width. The maximum is therefore attained with fewer than p short widths.
    """
    assert P.f > P.s and P.p == P.q + 1 and P.delta == 1
    assert (P.f - 1) * (P.b - P.a) < P.a
    assert P.minimum is not None
    w = P.minimum - 1
    high = max(
        P.q * x + P.p * ((w - P.a * x) // P.b) for x in range(P.p) if P.a * x <= w
    )
    assert high == P.p * P.q * P.t
    assert (P.b + pow(P.q, -1, P.p) * P.delta) // P.p == P.necessary


def audit_original(P, count, all_tiles=False):
    data = raw(P)
    W, H, a, b, N = data
    assert P in thresholds(*data)
    assert verify(*data, P)
    result = decide(*data)
    assert result and result.fits and result.witness == P
    assert not verify(W - 1, H, a, b, N, P)
    assert not verify(W, H - 1, a, b, N, P)
    assert not verify(W, H, a, b, N + 1, P)
    if P.lower == P.upper:
        z = decide(W - 1, H, a, b, N)
        assert z and not z.fits and z.upper == N - 1
    for A, B, c, e, flip, scale in [
        (W, H, a, b, False, 1),
        (H, W, b, a, True, 1),
        (5 * W + 4, 5 * H + 4, 5 * b, 5 * a, False, 5),
    ]:
        decision = decide(A, B, c, e, N)
        assert decision and decision.fits
        reader = decision.witness
        assert verify(A, B, c, e, N, reader)
        assert reader.transpose == flip
        for i in {0, N // 2, N - 1}:
            x, y, w, z = P.tile(i, expand=True)
            if flip:
                x, y, w, z = y, x, z, w
            assert reader.tile(i, expand=True) == (
                scale * x,
                scale * y,
                scale * w,
                scale * z,
            )
            count["queries under scaling and reflection"] += 1
    # The rows in each lane give a partition of the height. Sweep adjacent
    # lanes in original coordinates. Disjointness propagates in lane order.
    j = 0
    prev = []
    for _ in range(P.t):
        here = []
        bottom = 0
        pos = 0
        for _ in range(P.f + P.s):
            x, y, w, z = P.tile(j, expand=True)
            assert {w, z} == {a, b} and y == bottom
            number = P.p if w == a else P.q
            right = x + w * number
            assert 0 <= x < right <= W
            for loc in range(number) if all_tiles else (number - 1,):
                assert P.tile(j + loc, expand=True) == (x + w * loc, y, w, z)
                count["subdivision queries"] += 1
            while pos < len(prev) and prev[pos][1] <= y:
                pos += 1
            m = pos
            while m < len(prev) and prev[m][0] < y + z:
                assert prev[m][2] <= x
                count["adjacent-lane comparisons"] += 1
                m += 1
            here.append((y, y + z, right))
            j += number
            bottom += z
            count["packets"] += 1
        assert bottom == H
        prev = here
    assert j == N
    count["pallets"] += 1
    count["tiles certified by packet intervals"] += N


def literal_schedule(P):
    """Rebuild the same blocks without bit-indexing them."""
    k, s, h = P.k, P.s, P.h
    for rep, d, g in blocks(k, s, h, P.t):
        for _ in range(rep):
            if d == 1:
                for lane in range(k - 1):
                    z = lane * (s + 1)
                    yield [(int(z <= r < z + s), int(r < z)) for r in range(P.f + s)]
            elif s % d == 0 or (s // d) * g < h:
                yield from layered(k, s, h, d, g)
            else:
                B = Extended(k, d, g, s, h)
                for w in range(k * d - g):
                    yield [B.packet(w, r)[:2] for r in range(P.f + s)]


def count_tests():
    """Compare the arithmetic branches against an independent descent."""
    cases = Counter()
    for K in range(3, 13):
        for s in range(2, 120):
            for h in range(1, s):
                x, y = s, h
                A, B = 1, 0
                while (K - 1) * y < x < K * y:
                    x, y = y, K * y - x
                    A, B = K * A - B, A
                assert sharp(K, s, h) == (x <= K * y)
                a, b = admissible(K, s, h)
                assert gcd(a, b) == 1 and a * h <= b * s and sharp(K, a, b)
                if x > K * y:
                    assert (a, b) == (K * A - B, A)
                t = K * s - h
                assert lower(K, s, h, t) == s + int(x > K * y)
                assert max(rates(K, s, h)) <= Fraction(a, K * a - b)
                cases["rates"] += 1
    k, s, h = 3, 4, 1
    for _ in range(1000):
        s, h = k * s - h, s
    assert lower(k, s, h, k * s - h) == s + 1
    print(
        "Arithmetic",
        dict(cases),
        "1000 iterations, s has",
        s.bit_length(),
        "bits",
        flush=True,
    )


def small(full):
    stats = Counter()
    rng = Random(141421)
    for k in (3, 4, 5):
        for s in range(2, 10):
            for h in range(1, s):
                for t in sorted(
                    {1, k - 1, k + 3, k * s - h, (k * s - h) // 2, 2 * (k * s - h) + 3}
                ):
                    P = board(k, s, h, t, t + 1)
                    if full or t < 7:
                        audit_original(P, stats)
                    elif not P.use_rotation:
                        for j, row in enumerate(literal_schedule(P)):
                            if j == t:
                                break
                            assert sum(kind for kind, offset in row) == s
                            stats["literal lanes"] += 1
                        for index in {0, P.count - 1, rng.randrange(P.count)}:
                            x, y, w, z = P.tile(index, expand=True)
                            assert (
                                0 <= x < x + w <= P.upper and 0 <= y < y + z <= P.height
                            )
                            stats["wall tests"] += 1
                    stats["inputs"] += 1
                    stats["direct" if P.direct else "explicit"] += 1
    print("Small", dict(stats), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    opts = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    count_tests()
    stats = Counter()
    for k, s, h, t, d in EXAMPLES:
        P = board(k, s, h, t, d)
        assert P.necessary == d and P.minimum == P.upper
        verify_row_price(P)
        audit_original(P, stats, all_tiles=P.count < 800)
        print(
            "K,s,h,t,d",
            k,
            s,
            h,
            t,
            d,
            "W,H,a,b,N",
            *raw(P),
            "upper costs",
            P.layered,
            P.rotated,
            "direct",
            P.direct,
            flush=True,
        )
    print("Examples", dict(stats), flush=True)
    small(opts.full)


if __name__ == "__main__":
    main()
