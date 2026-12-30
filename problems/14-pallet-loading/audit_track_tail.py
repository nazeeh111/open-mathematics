from collections import Counter
from random import Random

from track_bounds import admissible
from track_index import Extended

stats = Counter()
rng = Random(127)


def check(k, d, g, s, h, literal=False):
    P = Extended(k, d, g, s, h)
    f = P.f
    p = f + 1
    q = f
    a = q * d + 1
    b = p * d + 1
    H = f * a + s * b
    W = q * b * P.t + d
    prev = []
    n = 0
    for i in range(P.t):
        row = []
        ix = 0
        y = 0
        j0 = 0
        for r in range(f + s):
            typ, o, j = P.packet(i, r)
            assert j == j0 and 0 <= o <= d - typ
            l = i * q * b + o
            w, z, pkt = (a, b, p) if typ else (b, a, q)
            assert l + pkt * w <= W
            while ix < len(prev) and prev[ix][1] <= y:
                ix += 1
            pos = ix
            while pos < len(prev) and prev[pos][0] < y + z:
                assert prev[pos][2] <= l, (
                    k,
                    d,
                    g,
                    s,
                    h,
                    i,
                    r,
                    prev[pos],
                    (y, y + z, l),
                )
                pos += 1
            if literal and rng.randrange(80) == 0:
                base = rng.randrange(pkt)
                assert P.tile(a, b, p, q, n + base) == (l + w * base, y, w, z)
                stats["tile addresses"] += 1
            y += z
            row.append((y - z, y, l + pkt * w))
            j0 += typ
            n += pkt
            stats["packet checks"] += 1
        assert y == H and j0 == s
        prev = row
    assert n == (f * q + s * p) * P.t
    stats["stretched pallets"] += 1


if __name__ == "__main__":
    for k in (3, 4, 5):
        for d in range(2, 9):
            for g in range(1, d):
                if (d, g) != admissible(k, d, g):
                    continue
                for s, h in ((d + 1, g), (2 * d - 1, g), (2 * d + 1, 2 * g - 1)):
                    check(k, d, g, s, h, True)
        print("Through", k, dict(stats), flush=True)
    for u in ((3, 13, 5, 25, 5), (3, 21, 8, 47, 16), (4, 15, 4, 24, 4)):
        check(*u, True)
    print("Passed", dict(stats), flush=True)
