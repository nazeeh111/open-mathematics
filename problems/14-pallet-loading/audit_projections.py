"""Finite replay for Completing two projections of a pallet packing.

Only a small-instance audit. Enumerates slots and runs uncompressed 2-SAT,
so it is not the binary complexity algorithm. Run python3 -B audit_projections.py.
"""

from collections import Counter
from itertools import combinations, pairwise, product
from random import Random


def meet(x, a, y, b):
    return max(x, y) < min(x + a, y + b)


def marked(N, p, b, first, other, a):
    P = list(range(p, N, b))
    marks = {-1, len(P) - 1}
    for i in range(len(P) - 1):
        if any(i + 1 in (s, s + c) for s, c, _, _ in first):
            marks.add(i)
        if any(P[i] <= x <= P[i + 1] for _, _, l, d in other for x in (l, l + d * a)):
            marks.add(i)
    keep = sorted({k for i in marks for k in (i, i + 1) if 0 <= k < len(P)})
    return P, marks, keep


def expand(blocks, a):
    return tuple(
        (j, x + k * a)
        for l, c, x, d in blocks
        for j in range(l, l + c)
        for k in range(d)
    )


def valid(W, H, a, B, C, p, t, h, v):
    if not (1 <= a <= B <= W and a <= C <= H and 0 <= p < B and 0 <= t < C):
        return False
    for blocks, first, last, sample, period in ((h, W, H, p, B), (v, H, W, t, C)):
        for i, c, x, d in blocks:
            if (
                i < 0
                or c < 1
                or sample + (i + c - 1) * period >= first
                or x < 0
                or d < 1
                or x + a * d > last
            ):
                return False
        for (i, c, x, d), (j, e, y, f) in combinations(blocks, 2):
            if meet(i, c, j, e) and meet(x, d * a, y, f * a):
                return False
    return True


def solve(W, H, a, B, C, p, t, h, v, trim=False):
    if not valid(W, H, a, B, C, p, t, h, v):
        return False
    P, mx, kx = marked(W, p, B, h, v, a)
    R, my, ky = marked(H, t, C, v, h, a)
    h0, v0 = expand(h, a), expand(v, a)
    if any(meet(P[i], 1, x, a) and meet(R[j], 1, y, a) for i, y in h0 for j, x in v0):
        return False
    if not trim:
        kx, ky = list(range(len(P))), list(range(len(R)))
    h = [(i, y) for i, y in h0 if i in kx]
    v = [(j, x) for j, x in v0 if j in ky]
    domains = [B] * len(h) + [C] * len(v)
    # A positive literal encodes an offset at least d. Its negation is negative.
    graph = {}
    rev = {}

    def edge(u, w):
        graph.setdefault(u, []).append(w)
        graph.setdefault(w, [])
        rev.setdefault(w, []).append(u)
        rev.setdefault(u, [])

    def clause(x, y=None):
        if y is None:
            y = x
        edge(-x, y)
        edge(-y, x)

    def ge(i, d):
        return i * (max(B, C) + 2) + max(1, min(d, domains[i] + 1))

    for i, D in enumerate(domains):
        clause(ge(i, 1))
        clause(-ge(i, D + 1))
        for s in range(1, D + 1):
            clause(-ge(i, s + 1), ge(i, s))

    def avoid(i, P, D, x, end):
        # Disjointness with [x,end) given occupancy of P.
        if end <= P:
            return ge(i, end - P + D)
        if x > P:
            return -ge(i, x - P + 1)
        return -ge(i, 1)

    for group, opposite, pos, original, k, indices, D, N in (
        (h, v0, P, R, 0, kx, B, W),
        (v, h0, R, P, len(h), ky, C, H),
    ):
        rank = {j: idx for idx, j in enumerate(indices)}
        for u, (i, y) in enumerate(group, k):
            clause(ge(u, D - pos[i]))
            clause(-ge(u, N - pos[i] + 1))
            for j, x in opposite:
                if y <= original[j] < y + a:
                    clause(avoid(u, pos[i], D, x, x + a))
            for w, (j, z) in enumerate(group, k):
                if rank[j] == rank[i] + 1 and meet(y, a, z, a):
                    for s in range(1, D + 1):
                        clause(-ge(u, s), ge(w, s))

    def portions(l, end, p0, unit, m):
        if not trim:
            return [(l, end)]
        return [
            (max(l, p0 + i * unit), min(end, p0 + (i + 1) * unit))
            for i in m
            if max(l, p0 + i * unit) < min(end, p0 + (i + 1) * unit)
        ]

    for u, (i, y) in enumerate(h):
        for w, (j, x) in enumerate(v, len(h)):
            for xl, xr in portions(x, x + a, p, B, mx):
                for yl, yr in portions(y, y + a, t, C, my):
                    clause(avoid(u, P[i], B, xl, xr), avoid(w, R[j], C, yl, yr))
    seen = set()
    order = []
    for root in graph:
        todo = [(root, False)]
        while todo:
            z, post = todo.pop()
            if post:
                order.append(z)
            elif z not in seen:
                seen.add(z)
                todo.append((z, True))
                todo.extend((w, False) for w in graph[z] if w not in seen)
    comp = {}
    for root in reversed(order):
        todo = [root]
        while todo:
            z = todo.pop()
            if z not in comp:
                if comp.get(-z) == root:
                    return False
                comp[z] = root
                todo.extend(rev[z])
    return True


def raw(W, H, a, B, C, p, t, h, v):
    # Enumerate physical coordinates independently, without the formula.
    families = []
    for i, y in expand(h, a):
        P = p + i * B
        families.append(
            [(x, y, B, a) for x in range(max(0, P - B + 1), min(P, W - B) + 1)]
        )
    for j, x in expand(v, a):
        R = t + j * C
        families.append(
            [(x, y, a, C) for y in range(max(0, R - C + 1), min(R, H - C) + 1)]
        )
    families.sort(key=len)

    def rec(i, used):
        if i == len(families):
            return True
        return any(
            rec(i + 1, used + [(x, y, w, d)])
            for x, y, w, d in families[i]
            if all(not (meet(x, w, z, r) and meet(y, d, g, s)) for z, g, r, s in used)
        )

    return rec(0, [])


def reduce_x(W, H, a, B, C, p, t, h, v):
    P, _, kx = marked(W, p, B, h, v, a)
    _, _, ky = marked(H, t, C, v, h, a)
    cuts = {0, 1, B, B - p, W - P[-1]}
    for _, _, x, d in v:
        for z in (x, x + d * a):
            cuts.add((z - p) % B)
    T = 3 + (len(kx) + 1) * (len(ky) * a + 1)
    lut = {0: 0}
    cuts = sorted(cuts)
    for lo, hi in pairwise(cuts):
        length = hi - lo
        lut[hi] = lut[lo] + (length if length < T else T + (length - T) % a)
    bb = lut[B]
    pp = bb - lut[B - p]

    def f(x):
        i, z = divmod(x - p, B)
        return pp + i * bb + lut[z]

    vv = [(j, c, f(x), (f(x + d * a) - f(x)) // a) for j, c, x, d in v]
    return (f(W), H, a, bb, C, pp, t, h, vv)


def transpose(x):
    W, H, a, B, C, p, t, h, v = x
    return H, W, a, C, B, t, p, v, h


def short(x):
    return transpose(reduce_x(*transpose(reduce_x(*x))))


def check(x, counts, physical=True):
    assert valid(*x), x
    truth = solve(*x)
    if physical:
        assert truth == raw(*x), x
    assert truth == solve(*x, trim=True), x
    small = short(x)
    if small != x:
        assert valid(*small) and solve(*small) == solve(*small, trim=True) == truth, (
            x,
            small,
            truth,
        )
    counts["feasible" if truth else "infeasible"] += 1
    if physical:
        counts["literal"] += 1
    if small[:7] != x[:7]:
        counts["resized"] += 1
    _, _, K = marked(x[0], x[5], x[3], x[7], x[8], x[2])
    _, _, J = marked(x[1], x[6], x[4], x[8], x[7], x[2])
    if len(K) < len(range(x[5], x[0], x[3])) or len(J) < len(range(x[6], x[1], x[4])):
        counts["with_omissions"] += 1


def sets(N, M, a, d, q):
    data = [(i, 1, x, 1) for i in range(len(range(q, N, d))) for x in range(M - a + 1)]
    return [
        z
        for k in range(3)
        for z in combinations(data, k)
        if all(
            i != j or not meet(x, a, y, a)
            for (i, _, x, _), (j, _, y, _) in combinations(z, 2)
        )
    ]


def blocks(N, M, a, d, q, rnd):
    n = len(range(q, N, d))
    out = []
    for _ in range(rnd.randrange(1, 5)):
        i, x = rnd.randrange(n), rnd.randrange(M - a + 1)
        c = rnd.randrange(1, n - i + 1)
        f = rnd.randrange(1, min((M - x) // a, 5) + 1)
        if all(
            not (meet(i, c, j, e) and meet(x, f * a, z, g * a)) for j, e, z, g in out
        ):
            out.append((i, c, x, f))
    return out


def mixed_cells(instance, sigma, tau):
    """Read the offset choices as physical rectangles on the original board."""
    W, H, a, B, C, p, t, h, v = instance
    assert valid(*instance)
    covered = [set(), set()]
    for seen, slots, horizontal in ((covered[0], h, True), (covered[1], v, False)):
        for i, u in expand(slots, a):
            if horizontal:
                x, y, w, d = p + i * B - B + sigma(i, u), u, B, a
                assert x <= p + i * B < x + w
            else:
                x, y, w, d = u, t + i * C - C + tau(i, u), a, C
                assert y <= t + i * C < y + d
            assert 0 <= x <= W - w and 0 <= y <= H - d
            cells = set(product(range(x, x + w), range(y, y + d)))
            assert seen.isdisjoint(cells), (x, y, w, d)
            seen.update(cells)
    return covered[0] & covered[1]


def check_diagrams():
    """Check the exact geometry and transfer times of the first four figures."""
    for delta in (0, -1):
        data = (12, 14, 2, 3, 3, 0, 0, [(0, 2, 12 + delta, 1)], [(0, 4, 0, 2)])
        overlap = mixed_cells(data, lambda i, y: 3, lambda j, x: 3)
        assert overlap == ({(x, 11) for x in range(4)} if delta else set())
        assert not any(x % 3 == 0 and y % 3 == 0 for x, y in overlap)
        assert raw(*data) == solve(*data) == (delta == 0)

    # Both boundary selections use offset 6. The only mixed collision is in
    # the unmarked strip. Clipping only the bottom tile would break order.
    data = (16, 16, 2, 7, 7, 1, 3, [(0, 2, 0, 1)], [(0, 2, 0, 8)])
    P, marks, _ = marked(16, 1, 7, data[7], data[8], 2)
    assert P == [1, 8, 15] and 0 not in marks
    overlap = mixed_cells(data, lambda i, y: 7, lambda j, x: 4 if x == 4 else 6)
    assert overlap == set(product(range(4, 6), range(2)))
    assert all(P[0] < x < P[1] and y not in (3, 10) for x, y in overlap)
    bounds = [(max(1, 7 + 2 - row), min(7, 16 - row)) for row in (3, 10)]
    assert bounds == [(6, 7), (1, 6)]
    clipped = []
    for j in range(2):
        low = max(lo for lo, hi in bounds[: j + 1])
        high = min(hi for lo, hi in bounds[j:])
        clipped.append(min(high, max(low, 4)))
    assert clipped == [6, 6]
    assert not mixed_cells(
        data, lambda i, y: 7, lambda j, x: clipped[j] if x == 4 else 6
    )
    assert solve(*data, trim=True)

    # A single horizontal tile at P_1=8 transfers at time 3.
    cols = [1 + (z < 3) * 7 + z for z in range(7)]
    assert cols == [8, 9, 10, 4, 5, 6, 7] and sorted(cols) == list(range(4, 11))

    # The time of a vertical change on track 1 is measured from the sample B.
    old = (58, 12, 2, 29, 5, 0, 2, [(1, 1, 0, 1)], [(0, 2, 0, 29)])
    new = (38, 12, 2, 19, 5, 0, 2, [(1, 1, 0, 1)], [(0, 2, 0, 19)])
    assert reduce_x(*old) == short(old) == new
    for data, events in ((old, (8, 12, 15, 19, 23)), (new, (2, 4, 5, 7, 9))):
        B = data[3]
        up_high, up_low, drop, down_low, down_high = events
        assert 1 < up_high < up_low < drop < down_low < down_high < B
        start = (up_low, up_high)
        end = (B + down_low, B + down_high)
        assert all(x % 2 == 0 for x in start + end)

        def height(j, x, start=start, end=end):
            return 5 if start[j] <= x < end[j] else 3

        assert not mixed_cells(data, lambda i, y, drop=drop: drop, height)
        assert solve(*data) and solve(*data, trim=True)
        for row in range(2):
            assert height(row, B - 1) == height(row, B) == 5
            assert (height(row, 0), height(row, 2 * B - 2)) == (3, 3)
    print("Opening, clipping, track and resizing diagrams checked")


def four_blocks(data):
    """Independent physical test for the four-block family in the review.

    Put horizontal runs at their sampled starts. Each vertical tile is placed
    as high as its sampled row, the wall and its successors permit. An
    intersection below a sampled row at a compulsory horizontal column is
    unavoidable at every earlier start. In any other inconclusive case fail
    the audit instead of inferring infeasibility.
    """
    W, H, a, B, C, p, t, h, v = data
    assert valid(*data)
    # Batch each horizontal run into one physical rectangle.
    hboxes = [(p + i * B, y, B, d * a) for i0, c, y, d in h for i in range(i0, i0 + c)]
    assert all(0 <= x <= W - w and 0 <= y <= H - height for x, y, w, height in hboxes)
    assert all(
        not (meet(x, w, p0, k) and meet(y, h0, q, l))
        for (x, y, w, h0), (p0, q, k, l) in combinations(hboxes, 2)
    )
    rows = {}
    for j, x in expand(v, a):
        rows.setdefault(j, []).append(x)
    heights = {}
    for j in sorted(rows, reverse=True):
        sample = t + j * C
        for x in rows[j]:
            y = min(
                [sample, H - C]
                + [
                    heights[j + 1, q] - C
                    for q in rows.get(j + 1, [])
                    if meet(x, a, q, a)
                ]
            )
            assert 0 <= x <= W - a and 0 <= y <= sample < y + C <= H
            heights[j, x] = y
            for X, Y, w, height in hboxes:
                if meet(X, w, x, a) and meet(Y, height, y, C):
                    assert x <= X < x + a and Y + height <= sample
                    return False
    return True


def check_both_axes():
    """Retain the reviewer's fixtures with simultaneous omissions and reductions."""
    counts = Counter()
    for a, I, J, delta, o in product(range(1, 6), (6, 9), (7, 10), (0, 1), range(5)):
        B, C = 75 * a + 9 + o, 96 * a + 13 - o
        p = (2 * a, 2 * a + 1, B - a - 1, B - a, B // 2)[o]
        t = (3 * a + 1, 3 * a, C - a, C - a - 1, C // 2 + 1)[o]
        W, H = p + I * B, t + J * C - delta
        h = [(0, I, t - a, 1), (0, 1, t + C, ((J - 1) * C - delta) // a)]
        v = [(0, 1, 0, W // a), (1, J - 1, p - a, 1)]
        full = (W, H, a, B, C, p, t, h, v)
        once = reduce_x(*full)
        small = short(full)
        assert once[3] < B and small[4] < C
        expected = delta == 0 or p % a == 0
        for state in (full, once, small):
            width, height, _, period_x, period_y, left, bottom, rows, cols = state
            assert len(marked(width, left, period_x, rows, cols, a)[2]) < I
            assert len(marked(height, bottom, period_y, cols, rows, a)[2]) < J
            assert four_blocks(state) == expected, (state, expected)
        counts["feasible" if expected else "infeasible"] += 1
    print("Both axes omitted and reduced, three layouts per case", dict(counts))


def main():
    if not __debug__:
        raise RuntimeError("Run this audit without Python optimization")
    check_diagrams()
    check_both_axes()
    stats = Counter()
    for W, H, a, B, C in [(4, 4, 2, 3, 3), (5, 4, 2, 3, 4), (5, 5, 2, 4, 3)]:
        for p, t in product(range(B), range(C)):
            for h, v in product(sets(W, H, a, B, p), sets(H, W, a, C, t)):
                check((W, H, a, B, C, p, t, h, v), stats)
    print("Exhaustive projections up to two slots per orientation", stats, flush=True)
    rand = Random(72762)
    stats = Counter()
    for _ in range(500):
        a = rand.randrange(1, 4)
        B, C = rand.randrange(a + 1, a + 5), rand.randrange(a + 1, a + 5)
        W, H = rand.randint(2 * B, 7 * B), rand.randint(2 * C, 7 * C)
        p, t = rand.randrange(B), rand.randrange(C)
        h = blocks(W, H, a, B, p, rand)
        v = blocks(H, W, a, C, t, rand)
        check((W, H, a, B, C, p, t, h, v), stats, physical=False)
    print("Repeated blocks", stats, flush=True)
    stats = Counter()
    for _ in range(75):
        a = rand.randrange(1, 4)
        B, C = rand.randrange(70, 103), rand.randrange(60, 97)
        W, H = rand.randint(B, 2 * B), rand.randint(C, 2 * C)
        p, t = rand.randrange(B), rand.randrange(C)
        h = blocks(W, H, a, B, p, rand)
        v = blocks(H, W, a, C, t, rand)
        check((W, H, a, B, C, p, t, h, v), stats, physical=False)
    print("Long slabs", stats, flush=True)


if __name__ == "__main__":
    main()
