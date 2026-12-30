"""Literal covers, words and layouts independent of the arithmetic index."""

from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import pairwise

import short_covers as sc


def ceil(n, d):
    return -(-n // d)


def explicit(K, h, J, g, e):
    assert K >= 3 and h > 0 and J > 0 and g >= 1 and e >= 2 - K
    s = K * h + J
    L = s + 1
    B = L - h
    f = (K - 1) * L - h
    M = f + s
    assert e * ((K - 1) * h + 1) <= (K - 1) * g * J
    d = K * g + e
    t = K * d - g
    q = ceil(e, K - 1)
    u = (K - 1) * q - e
    m = g + q
    assert 0 <= u <= K - 2 and J % max(1, B - K * J) == 0
    # Fill q successive paths of B omissions.
    labels = []
    start = 0
    holes = [set() for i in range(m)]
    first = None
    for i in range(m):
        marked = u * (i == 0)
        end = min(
            start + J + (marked * h // max(1, B - K * J)) * max(1, B - K * J), q * B
        )
        for pos in range(start, end):
            x = pos % B + 1
            if x == 1:
                first = i
            ell = K + first - i
            assert 0 <= ell <= K and (not marked or ell)
            holes[i].add((ell, x))
        labels.append((marked, start, end))
        start = end
    assert start == q * B
    # Reservoir of candidate short jobs in each layer z at each short rank n.
    jobs = defaultdict(list)

    def add(z, n, j, c):
        assert 1 <= n <= f and 0 <= j <= s, (z, n, j, c)
        jobs[z, n].append((j, c))

    paths = defaultdict(list)
    P = Counter()
    R = Counter()
    A = Counter()

    def include(z, n, j, c, assigned=True):
        add(z, n, j, c if assigned else None)
        if assigned:
            paths[c].append((n + j, j, z, n))

    for i, (special, _, _) in enumerate(labels):
        # Middle slots excess is trimmed from the end.
        skip = J + h * special - len(holes[i])
        suffix = B - sum(l == K for l, x in holes[i])
        last = M - suffix + 1
        miss = 0
        unused = 0
        for ell in range(K + 1):
            v = max(0, min(K - 2, ell - 1))
            Z = -i - ell
            for x in range(1, 1 + B + int(1 <= ell <= special) * h):
                if (ell, x) in holes[i]:
                    miss += 1
                    continue
                j = (
                    0
                    if ell == 0
                    else s
                    if ell == K
                    else s - ell * h - miss + h * min(max(ell - 1, 0), special)
                )
                n = v * L + x
                active = not (0 < ell < K and n + j > last)
                unused += not active
                include(Z + v, n, j, i, active)
                A[Z, v, x] += 1
                if x == 1:
                    P[Z] += 1
                if x == L:
                    R[Z] += 1
        assert unused == skip

    # Prefix jobs of simple covers by diagonal.
    def V(v, Z, x):
        return sum(A[Z, k, x] for k in range(v))

    def make(z, p, N):
        assert N >= 0, (z, p, N)
        for _ in range(N):
            c = len(paths)
            for n in range(1, p + 1):
                include(z, n, 0, c)
            for n in range(p - s, f + 1):
                include(z - 1, n, s, c)

    for Z in range(-m - K, 1):
        for x in range(1, L + 1):
            assert V(K - 1, Z, x) == (P[Z] if x <= B else R[Z])
        for v in range(1, K - 1):
            z = Z + v
            make(z, v * L, P[Z] - V(v, Z, 1) - R[Z + 1] + V(v - 1, Z + 1, L))
            for x in range(1, B + 1):
                make(z, v * L + x, V(v, Z, x) - V(v, Z, x + 1))
    assert len(paths) == t - d, (len(paths), t, d)
    # Validate active cover paths.
    first = Counter()
    ends = defaultdict(Counter)
    for c, p in paths.items():
        assert p[0][:2] == (1, 0) and p[-1][:2] == (M, s)
        first[p[0][2]] += 1
        for (a, b, z, n), (A1, B1, Z, N) in pairwise(p):
            assert (a == A1 and b < B1 and Z == z - 1) or (
                a + 1 == A1 and b >= B1 and Z == z
            ), (a, b, z, n, A1, B1, Z, N)
            if z > Z:
                ends[z][a] += 1
    # Build short counts, assign each job to a column, count credits.
    layers = sorted({z for z, n in jobs})
    ans = []
    left = 0
    for z in layers:
        tot = len(jobs[z, 1])
        assert tot == sum(P[z - v] - R[z - v] for v in range(K - 1)) - R[z + 1], (
            z,
            tot,
        )
        assert tot > 0
        lanes = [{} for i in range(tot)]
        prev = {}
        for n in range(1, f + 1):
            # Prefer a continuing active cover at the same earlier-long count.
            curr = {}

            def key(jc, prev=prev, tot=tot):
                j, c = jc
                return (j, c is None, prev.get((j, c), tot))

            assert len(jobs[z, n]) == tot
            for i, (j, c) in enumerate(sorted(jobs[z, n], key=key)):
                if n > 1:
                    assert j >= last[i], (z, n, j, i, last[i])
                if c != None:
                    if (j, c) in prev:
                        assert i <= prev[j, c]
                    curr[j, c] = i
                lanes[i][n + j] = (0, c != None)
            prev = curr
            last = [j for j, c in sorted(jobs[z, n])]
        prof = []
        v = left
        for y in range(1, M + 1):
            prof.append(v)
            v += ends[z][y]
        for lane in lanes:
            out = []
            for y in range(1, M + 1):
                long, active = lane.get(y, (1, False))
                out.append((long, len(ans) - prof[y - 1]))
                prof[y - 1] += active
            assert all(a <= b for a, b in pairwise(prof)), (z, len(ans), prof)
            ans.append(out)
        left += first[z]
    assert len(ans) == t
    return d, ans


def check_rows(K, h, J, d, ans):
    s = K * h + J
    f = (K - 1) * (s + 1) - h
    a = s + 1
    b = s + 2
    H = f * a + s * b
    prev = []
    for lane in ans:
        assert sum(v for v, x in lane) == s and len(lane) == s + f
        p = y = 0
        following = []
        for v, x in lane:
            assert 0 <= x <= x + v <= d
            end = y + a + v
            if prev:
                while prev[p][0] <= y:
                    p += 1
                q = p
                while q < len(prev):
                    assert prev[q][1] <= x, (q, prev[q][1], x, p, v)
                    if prev[q][0] >= end:
                        break
                    q += 1
            following.append((end, x + v))
            y = end
        assert y == H
        prev = following
    return d


def compare(K, h, J, g, e, stats):
    d, rows = explicit(K, h, J, g, e)
    check_rows(K, h, J, d, rows)
    block = sc._Block(K, h, J, g, e)
    assert len(rows) == block.t
    for i, lane in enumerate(rows):
        fast = block.locate(i)
        n = j = 0
        for r, target in enumerate(lane, 1):
            assert fast.packet(r) == target
            assert fast.offset(r, j) == target[1]
            if r in (1, block.M // 2, block.M):
                size = 7 if target[0] else 4
                k = n * 4 + j * 7
                for col in (0, size - 1):
                    assert fast.address(k + col, 7, 4) == (*target, n, j, col)
                    stats["tile addresses"] += 1
            n += not target[0]
            j += target[0]
            stats["packets"] += 1
    stats["blocks"] += 1
    stats["extension rows"] += block.u
    stats["adjusted allowances"] += block.extra != block.u * block.h


def raw(data, stats):
    W, H, a, b, n = data
    ans = sc.decide(W, H, a, b, n)
    assert ans.fits and sc.verify(*data, ans.witness)
    assert not sc.decide(W - 1, H, a, b, n).fits
    slots = defaultdict(list)
    for index in range(n):
        x, y, w, r = ans.witness.tile(index)
        assert (w, r) in ((a, b), (b, a)) and 0 <= x <= W - w and 0 <= y <= H - r
        slots[y].append((1, x, x + w))
        slots[y + r].append((-1, x, x + w))
    active = []
    for y in sorted(slots):
        for sign, x, X in sorted(slots[y]):
            if sign == -1:
                active.remove((x, X))
            else:
                pos = bisect_left(active, (x, X))
                assert pos == 0 or active[pos - 1][1] <= x
                assert pos == len(active) or X <= active[pos][0]
                active.insert(pos, (x, X))
    assert not active
    stats["original boards"] += 1
    stats["expanded tiles"] += n
    print("board", *data, "at exact threshold", flush=True)


def large(K, h, J, t, stats):
    s = K * h + J
    f = (K - 1) * (s + 1) - h
    d = sc.budget(K, h, J, t)
    q = f
    p = f + 1
    a = f * d + 1
    b = a + d
    N = t * (f * q + s * p)
    W = t * q * b + d
    H = f * a + s * b
    data = (W, H, a, b, N)
    ans = sc.decide(*data)
    assert ans.fits and sc.verify(*data, ans.witness)
    assert not sc.decide(W - 1, *data[1:]).fits
    for index in {0, N // 3, N // 2, N - 1}:
        x, y, w, r = ans.witness.tile(index)
        assert (w, r) in ((a, b), (b, a)) and 0 <= x <= W - w and 0 <= y <= H - r
        stats["large addresses"] += 1
    stats["large boards"] += 1
    stats["largest count bits"] = max(stats["largest count bits"], N.bit_length())


def main():
    stats = Counter()
    for data in [
        (84509, 4910, 161, 169, 15250),
        (57433, 2188, 133, 145, 6516),
        (26305, 2190, 86, 91, 7361),
        (32629, 2733, 96, 101, 9197),
    ]:
        raw(data, stats)
    for K, h, J in [
        (3, 1, 1),
        (3, 1, 2),
        (3, 2, 4),
        (3, 4, 3),
        (3, 7, 6),
        (3, 7, 5),
        (4, 1, 2),
        (4, 5, 4),
        (4, 3, 7),
        (5, 1, 3),
        (6, 1, 1),
    ]:
        for g in (1, 2, 3):
            hi = (K - 1) * g * J // ((K - 1) * h + 1)
            for e in sorted({(2 - K) if g == 1 else 0, 0, 1 if hi else 0, hi}):
                compare(K, h, J, g, e, stats)
        print("indexed", K, h, J, dict(stats), flush=True)
    for exponent in (32, 128, 256, 512):
        u = 1 << exponent
        large(3, 2, 4, u, stats)
        large(u + 1, u - 1, u + 7, u**3 + 19, stats)
        large(u + 2, u + 3, u + 2, u**2 + 5, stats)
    print("totals", dict(stats))


if __name__ == "__main__":
    main()
