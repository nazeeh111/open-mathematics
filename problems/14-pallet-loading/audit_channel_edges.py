"""Check the short-slab charge and actual endpoint-preserving replacements."""

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import pairwise
from random import Random

from join_channels import core, join, records, runs

rng = Random(670385)
stats = Counter()


def generate(width, height, a, b, cap):
    # Divide each P-tall strip by a separate exact width composition.
    ok = [True]
    for x in range(1, width + 1):
        ok.append(any(x >= d and ok[x - d] for d in (a, b)))
    assert ok[-1]
    P = a * b
    tiles = []
    for j in range(0, height, P):
        x = 0
        while x < width:
            w = rng.choice([d for d in (a, b) if width - x >= d and ok[width - x - d]])
            h = P // w
            for y in range(j, j + P, h):
                tiles.append((x, y, w, h))
            x += w
    holes = []
    for _ in range(cap):
        holes.append(tiles.pop(rng.randrange(len(tiles))))
    return tiles, holes


def collapse(W, a, b, tiles, holes):
    P = a * b

    def crt(x):
        return x * pow(a, -1, b) % b, x * pow(b, -1, a) % a

    labels = [0, W] + [z for x, y, w, h in holes for z in (x, x + w)]
    I, J = [sorted({crt(x)[k] for x in labels}) for k in (0, 1)]

    def phi(x):
        i, j = crt(x)
        k, r = divmod(x - a * i - b * j, P)
        assert not r
        return k * P + a * I[bisect_right(I, i) - 1] + b * J[bisect_right(J, j) - 1]

    assert all(phi(u) == u for u in labels)
    adj = []
    edges = defaultdict(set)
    for x, y, w, h in tiles:
        l, r = phi(x), phi(x + w)
        assert 0 <= l <= r <= W and (r - l) % w == 0
        if l == r:
            stats["collapsed tiles"] += 1
            continue
        stats["expanded grids"] += r - l > w
        if w == a:
            assert crt(l)[1] == crt(r)[1]
            assert I[(I.index(crt(l)[0]) + 1) % len(I)] == crt(r)[0]
        else:
            assert crt(l)[0] == crt(r)[0]
            assert J[(J.index(crt(l)[1]) + 1) % len(J)] == crt(r)[1]
        for z in range(y, y + h):
            edges[z].update([l, r])
        adj.extend((v, y, w, h) for v in range(l, r, w))
    return adj, edges, I, J


def columns(W, H, tiles, holes):
    out = [[] for _ in range(W)]
    for k, T in enumerate((tiles, holes)):
        for x, y, w, h in T:
            assert 0 <= x < x + w <= W and 0 <= y < y + h <= H
            for c in range(x, x + w):
                out[c].append((y, x, w, h, k))
    for seq in out:
        seq.sort()
        p = 0
        for y, x, w, h, k in seq:
            assert p == y
            p += h
        assert p == H
    return out


def faces(cols, H, a, b):
    q = H // (a * b)
    covered = defaultdict(list)
    for cut in range(1, len(cols)):
        L = cols[cut - 1]
        R = cols[cut]
        fixed = [z for z in L if z[1] + z[2] > cut]
        assert fixed == [z for z in R if z[1] < cut]
        low = 0
        for top, x, w, h, k in fixed + [(H, 0, 0, 0, 0)]:
            if top > low:
                pieces = [[t for t in line if low <= t[0] < top] for line in (L, R)]
                if not any(t[-1] for word in pieces for t in word):
                    u, v = [sum(t[2] == b for t in word) for word in pieces]
                    if u != v:
                        assert (u - v) % b == 0 and top - low >= a * b
                        covered[cut].append((low, top))
            low = top + h
        assert len(covered.get(cut, ())) <= q
    return covered


def physical(W, H, a, b, tiles, holes):
    P = a * b
    q = H // P
    t = len(holes)
    R = 2 * q + 4 * t + 2
    T = 2 * R + 1
    times = sorted({0, W} | {u for x, y, w, h in holes for u in (x, x + w)})
    old = columns(W, H, tiles, holes)
    oldcost = sum(map(len, faces(old, H, a, b).values()))
    tiles, edges, I, J = collapse(W, a, b, tiles, holes)
    M = max(len(I), len(J))
    cols = columns(W, H, tiles, holes)
    raw = faces(cols, H, a, b)
    reducedcost = sum(map(len, raw.values()))
    assert reducedcost <= oldcost
    for x, gaps in raw.items():
        assert x * pow(a, -1, b) % b in I and x * pow(b, -1, a) % a in J
        for low, top in gaps:
            n = sum(x in edges[y] for y in range(low, top))
            assert n >= P
            stats["tight face charge"] += n == P
    for col in cols:
        w = tuple((int(w == a), x % w) for y, x, w, h, ishole in col if not ishole)
        assert sum(runs(w)) <= R
        stats["checked columns"] += 1
    fixed = set(tiles)
    slab_target = []
    for lo, hi in pairwise(times):
        if hi - lo <= T * P:
            target = (T - 1) * M + len(I) + len(J) - 1
            expected = sum(len(v) for x, v in raw.items() if lo < x < hi)
            count = [sum(lo < x < hi for x in edges[y]) for y in range(H)]
            assert max(count) <= target
            assert expected * P <= sum(count) <= target * H
            stats["short slab interior transfers"] += expected
            stats["short slabs"] += 1
            continue
        y0 = 0
        budget = 0
        walls = [z for z in cols[lo] if z[-1]]
        for y1, x, w, h, k in walls + [(H, 0, 0, 0, 1)]:
            if y1 > y0:

                def word(c):
                    return tuple(
                        (int(w == a), x % w) for y, x, w, h, k in cols[c] if y0 <= y < y1
                    )

                src, dst = word(lo), word(hi - 1)
                assert core(src, a, b) == core(dst, a, b)
                events = join(src, dst, a, b, lo, hi - 1)
                active = src
                j = 0
                # Remove every old tile strictly interior to the slab and add
                # the physically reconstructed image, leaving the ends fixed.
                fixed = {
                    p for p in fixed if not (y0 <= p[1] < y1 and lo < p[0] and p[0] + p[2] < hi)
                }
                for c in range(lo, hi):
                    if j < len(events) and c == events[j][0]:
                        active = events[j][2]
                        j += 1
                    for x, y, w, h0 in records(active, a, b, c):
                        tile = (x, y + y0, w, h0)
                        if x <= lo or x + w >= hi:
                            assert tile in fixed
                            stats["overhanging endpoints"] += x < lo or x + w > hi
                        fixed.add(tile)
                cap = (y1 - y0) // P
                budget += 2 * cap + int(cap > 0)
                stats["long channels"] += 1
            y0 = y1 + h
        slab_target.append((lo, hi, budget))
    new = columns(W, H, fixed, holes)
    final = faces(new, H, a, b)
    for lo, hi, budget in slab_target:
        assert sum(len(g) for x, g in final.items() if lo < x < hi) <= budget <= 3 * q
    for x in times[1:-1]:
        assert raw.get(x) == final.get(x)
    stats["initial transfers"] += oldcost
    stats["collapsed transfers"] += reducedcost
    stats["final transfers"] += sum(map(len, final.values()))
    stats["physical boards"] += 1


def main():
    for a, b in [(2, 3), (2, 5), (3, 4), (3, 5)]:
        P = a * b
        for _ in range(30):
            W = rng.randrange(1, 12) * P
            H = rng.randrange(1, 4) * P
            tiles, holes = generate(W, H, a, b, rng.randrange(5))
            physical(W, H, a, b, tiles, holes)
        for _ in range(6):
            W = 48 * P
            H = 2 * P
            tiles, holes = generate(W, H, a, b, 0)
            choices = [z for z in tiles if z[0] <= P and z[1] >= P]
            marker = rng.choice(choices)
            tiles.remove(marker)
            physical(W, H, a, b, tiles, [marker])
    print(dict(stats))
    print("PASS")


if __name__ == "__main__":
    main()
