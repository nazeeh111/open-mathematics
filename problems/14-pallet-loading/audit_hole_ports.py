"""Expand small records into physical tiles and audit all cuts, including ports."""

if not __debug__:
    raise SystemExit("Enable assertions.")

from collections import Counter, defaultdict
from itertools import product
from random import Random

from phase_strands import Layout
from single_spare import rows, solve
from waste_kernel import Grid

from hole_ports import Instance, Spec, _process, read, verify, verify_pallet
from lift_hole_ports import reconstruct
from record_hole_ports import encode


def explicit(z, specs, bits, budget=None):
    """Recover individual tiles for numerical test cases only."""
    _, report, m = _process(z, specs, bits, budget)
    R = m.rel
    a, b = z.a, z.b
    tiles = set()

    def write(x, low, high, word, shift=0):
        y = low
        for value in word:
            w, h, r = (b, a, value) if value >= 0 else (a, b, ~value)
            start = x - (x - r - shift) % w
            tiles.add((start, y, w, h))
            y += h
        assert y == high

    def repeats(token):
        i, s = token
        return min(k for k in R.tokens[i][2] if k > s) - s

    def order(A, B, asked):
        out = []
        j = 0
        for t in A:
            while j < len(B) and asked(t, B[j]):
                out.extend([~R.phase(B[j][0])] * repeats(B[j]))
                j += 1
            assert all(not asked(t, u) for u in B[j:])
            out.extend([R.phase(t[0])] * repeats(t))
        for u in B[j:]:
            out.extend([~R.phase(u[0])] * repeats(u))
        return out

    for first, last, L, U, lo, hi in R.ordinary:
        A, B = R.atomic[first]
        edges = defaultdict(set)
        pins = {}
        for i, j in product(range(len(A)), range(len(B))):
            for x in range(L, U):
                if j:
                    edges[x, i, j].add((x, i, j - 1))
                if i + 1 < len(A):
                    edges[x, i, j].add((x, i + 1, j))
                if x > L and not (R.renew(A[i][0], x) and R.renew(B[j][0], x)):
                    edges[x - 1, i, j].add((x, i, j))
                    edges[x, i, j].add((x - 1, i, j))
            for x, s in ((L, first), (U - 1, last)):
                val = (s, A[i], B[j]) in R.truth
                assert pins.setdefault((x, i, j), val) == val
        queue = [t for t, v in pins.items() if v]
        yes = set(queue)
        while queue:
            y = queue.pop()
            for t in edges[y]:
                if t not in yes:
                    queue.append(t)
                    yes.add(t)
        assert all((t in yes) == v for t, v in pins.items())
        for x in range(L, U):
            word = order(
                A,
                B,
                lambda u, v, x=x, A=A, B=B, yes=yes: (x, A.index(u), B.index(v)) in yes,
            )
            write(x, lo, hi, word)

    for first, last, core, pre, post, L, U, lo, hi in R.ports:
        A, B = R._expand(core)

        def project(words, w, L=L):
            return tuple(
                (R.phase(i[0]) - L) % w for i in words for _ in range(repeats(i))
            )

        def actual(vertices):
            return tuple(sum(n - s for _, s, n in y) for y in vertices)

        def shuffle(s, A=A, B=B):
            return tuple(
                sum(repeats(u) for u in B if (s, t, u) in R.truth)
                for t in A
                for _ in range(repeats(t))
            )

        middle = rows(
            a,
            b,
            project(A, b),
            project(B, a),
            actual(pre),
            actual(post),
            U - L,
            shuffle(first),
            shuffle(last),
        )
        assert middle is not None and len(middle) == U - L
        for i, word in enumerate(middle):
            write(L + i, lo, hi, word, L)

    assert len(tiles) == z.n
    generated = reconstruct(z, specs, bits, budget=budget)
    assert generated is not None and generated.vacancies == report.holes
    masks = [0] * z.W
    for x, y, w, h in tuple(tiles) + report.holes:
        assert 0 <= x < x + w <= z.W and 0 <= y < y + h <= z.H
        mask = ((1 << h) - 1) << y
        for i in range(x, x + w):
            assert not masks[i] & mask
            masks[i] |= mask
    assert all(mask == (1 << z.H) - 1 for mask in masks)
    return report


def fixture(a, b, A, B, X, Y, d, left, right):
    """A real strip, two opposite exterior excesses, and a few rectangular holes."""
    core = rows(a, b, A, B, X, Y, d, left, right)
    assert core is not None and len(core) == d and d > 0
    p = a * b
    h = p + a * len(A) + b * len(B)
    x0 = 4 * b
    x1 = x0 + d
    W = x1 + 4 * b
    out = set()
    holes = []

    def physical(x, word):
        y = 0
        for t in word:
            w, z, q = (b, a, t) if t >= 0 else (a, b, ~t)
            start = x - (x - q) % w
            tile = (x0 + start, y, w, z)
            out.add(tile)
            yield tile
            y += z
        assert y == h

    for x, word in enumerate(core):
        tuple(physical(x, word))
    for ranks, orders, source, x in ((X, left, core[0], -1), (Y, right, core[-1], d)):
        seq = []
        j = 0
        for ph, k in zip(A, orders):
            seq.extend(~q for q in B[j:k])
            seq.append(ph)
            j = k
        seq.extend(~q for q in B[j:])
        phase = 0 if x < 0 else d
        excess = (
            [(phase % b)] * b
            if sum(t >= 0 for t in source) == len(A)
            else [~(phase % a)] * a
        )
        loc = sum(ranks)
        seq[loc:loc] = excess
        for xx, y, w, z in physical(x, seq):
            if x < 0:
                holes.append((b, y, xx - b, z))
            else:
                holes.append((xx + w, y, W - xx - w, z))

    # Retain all phase indices through an exterior margin only.
    holes.extend((0, y, 1, 1) for y in range(h))
    holes.extend((x, 0, 1, h) for x in range(1, b))
    z = Instance(W, h, a, b, len(out))
    lay = Layout(tuple(Grid(*t, 1, 1) for t in sorted(out)), tuple(holes))
    return z, lay


def ordinary(rng):
    a, b = rng.choice(((2, 3), (2, 5), (3, 4), (3, 5), (4, 5), (5, 7)))
    h = rng.randrange(1, 32)
    w = rng.randrange(1, 26)
    empty = {(i, j) for i in range(w) for j in range(h)}
    grids = []
    holes = []
    while empty:
        x, y = min(empty)
        shapes = [(a, b), (b, a)] if rng.randrange(4) else []
        rng.shuffle(shapes)
        for c, d in shapes + [(1, 1)]:
            zone = {(i, j) for i in range(x, x + c) for j in range(y, y + d)}
            if zone <= empty:
                if c == 1:
                    holes.append((x, y, 1, 1))
                else:
                    grids.append(Grid(x, y, c, d, 1, 1))
                empty -= zone
                break
    return Instance(w, h, a, b, len(grids)), Layout(tuple(grids), tuple(holes))


def huge(k):
    a, b = 2**k + 1, 2**k + 2
    p = a * b
    u, v = a - 1, b - 3
    h = p + u * a + v * b
    bars = 2 ** (k + 1) + 3
    w = bars * p
    grids = (
        Grid(0, 0, b, a, a, b + u),
        Grid(0, (b + u) * a, a, b, b, v),
        Grid(p, 0, b, a, (bars - 2) * a, u),
        Grid(p, u * a, a, b, (bars - 2) * b, v + a),
        Grid(w - p, 0, b, a, a, b + u),
        Grid(w - p, (b + u) * a, a, b, b, v),
    )
    return Instance(w, h, a, b, bars * h), Layout(grids, ())


def explicit_exposure(z, lay):
    value = 0
    for col in range(z.W):
        occupied = sorted(
            (y, y + h) for x, y, w, h in lay.vacancies if x <= col < x + w
        )
        low = 0
        for y, end in occupied + [(z.H, z.H)]:
            height = y - low
            m = sum((height - z.a * i) % z.b == 0 for i in range(1 + height // z.a))
            value += max(0, m - 2)
            low = end
    return value


def huge_mask(k):
    small, lay = huge(k)
    gap = (1 << (3 * k + 10)) + 2
    w, h, a, b, n = small
    lifted = tuple(Grid(x, y + h + gap, u, v, c, r) for x, y, u, v, c, r in lay.grids)
    return Instance(w, 2 * h + gap, a, b, 2 * n), Layout(
        lay.grids + lifted, ((0, h, w, gap),)
    )


def shifted():
    """The order-free index map need not preserve a prescribed exposure."""
    z = Instance(35, 70, 5, 7, 68)
    holes = ((14, 0, 7, 5), (5, 63, 5, 7))
    grids = (
        Grid(0, 0, 7, 5, 2, 1),
        Grid(21, 0, 7, 5, 2, 1),
        Grid(0, 5, 7, 5, 5, 6),
        Grid(0, 35, 5, 7, 7, 4),
        Grid(0, 63, 5, 7, 1, 1),
        Grid(10, 63, 5, 7, 5, 1),
    )
    specs = (Spec(7, 5, None, 0), Spec(5, 7, None, 63))
    return z, specs, Layout(grids, holes)


def main():
    rng = Random(400)
    stats = Counter()

    def check(z, lay, mode, mutate=False):
        holes = tuple(
            Spec(w, h, x if mode & 1 else None, y if mode & 2 else None)
            for x, y, w, h in lay.vacancies
        )
        bits = encode(z, holes, lay)
        s = explicit(z, holes, bits)
        if mode == 0:
            ordered = encode(z, holes, lay, ordered=True)
            other = explicit(z, holes, ordered)
            assert other.exposure == explicit_exposure(z, lay)
            stats["ordered extractions"] += 1
        assert s == read(z, holes, bits)
        stats["base records"] += 1
        stats["tiles"] += z.n
        stats["ports"] += s.ports
        stats["orders tested"] += s.comparisons
        stats["exposure"] += s.exposure
        if (
            mode == 0
            and z.W >= z.H
            and z.n > 0
            and all(t.width == t.height == 1 for t in holes)
        ):
            assert verify_pallet(*z, bits)
            g = 1 << 1001
            assert verify_pallet(z.H * g + 5, z.W * g + 1, z.a * g, z.b * g, z.n, bits)
            stats["scaled five-integer tests"] += 1
        for bad in ("", None, bits + "0", bits[:-1], "x" + bits[1:]):
            assert not verify(z, holes, bad)
            stats["malformed rejected"] += 1
        if mutate:
            field = (100000 * (1 + len(holes))).bit_length()
            for _ in range(4):
                j = min(
                    len(bits) - 1,
                    rng.randrange(max(1, len(bits) // field)) * field
                    + field
                    - rng.randrange(1, 4),
                )
                other = bits[:j] + str(1 - int(bits[j])) + bits[j + 1 :]
                if verify(z, holes, other):
                    explicit(z, holes, other)
                    stats["mutations accepted and replayed"] += 1
                else:
                    stats["mutations rejected"] += 1
        return s

    for k in (2, 3, 7, 64, 257, 4096):
        z, lay = huge(k)
        bits = encode(z, (), lay)
        s = read(z, (), bits)
        assert s.ports == 1 and s.groups < 20
        assert verify_pallet(*z, bits)
        print(
            "Large case",
            k,
            z.n.bit_length(),
            len(bits),
            s,
            len(reconstruct(z, (), bits).grids),
        )
        t, masked = huge_mask(k)
        gap = masked.vacancies[0][3]
        hints = (Spec(t.W, gap),)
        for ordered in (False, True):
            data = encode(t, hints, masked, budget=0, ordered=ordered)
            checked = read(t, hints, data, budget=0)
            assert checked.ports == 2 and checked.exposure == 0
            assert len(data) <= 5000 + (k + 2 if ordered else 0)
            print(
                "Huge mask",
                k,
                t.H.bit_length(),
                len(data),
                ordered,
                checked.groups,
                len(reconstruct(t, hints, data, budget=0).grids),
            )
    z, ss, lay = shifted()
    for ordered in (False, True):
        B = 23 if ordered else 26
        bits = encode(z, ss, lay, budget=B, ordered=ordered)
        s = explicit(z, ss, bits, B)
        assert s.exposure == B and s.holes[0][0] == (14 if ordered else 7)
        print("Retaining the order", ordered, s.exposure, s.holes)
    # A central or ordinary transfer aligned with a remote hole side.
    for r in (1, 2, 5):
        z = Instance(5, 6 * r + 3, 2, 3, 5 * r + 1)
        holes = ((0, 6 * r, 5, 1), (3, 6 * r + 1, 2, 2))
        specs = tuple(Spec(w, h, x, y) for x, y, w, h in holes)
        lay = Layout(
            (
                Grid(0, 0, 3, 2, 1, 3 * r),
                Grid(3, 0, 2, 3, 1, 2 * r),
                Grid(0, 6 * r + 1, 3, 2, 1, 1),
            ),
            holes,
        )
        exposure = 5 * (r - 1)
        data = encode(z, specs, lay, budget=exposure)
        s = explicit(z, specs, data, exposure)
        assert s.exposure == exposure and s.ports == int(r == 1)
        if exposure:
            assert not verify(z, specs, data, budget=exposure - 1)
        print("Tied cuts", r, s.ports, s.exposure)
    for mode in (0, 1, 2, 3):
        check(
            Instance(5, 5, 2, 3, 4),
            Layout(
                (
                    Grid(0, 0, 3, 2, 1, 1),
                    Grid(3, 0, 2, 3, 1, 1),
                    Grid(0, 2, 2, 3, 1, 1),
                    Grid(2, 3, 3, 2, 1, 1),
                ),
                ((2, 2, 1, 1),),
            ),
            mode,
            True,
        )
    z, lay = fixture(3, 4, (0,), (1, 2), (0, 1), (1, 1), 12, (2,), (0,))
    for mode in (0, 3):
        s = check(z, lay, mode, True)
        print(
            "Intermediate shifts",
            mode,
            s.groups,
            s.ports,
            s.comparisons,
            s.implications,
        )
    for _ in range(18):
        a, b = rng.choice(((2, 3), (3, 4), (3, 5), (5, 7)))
        A = tuple(rng.randrange(b) for _ in range(rng.randrange(b)))
        B = tuple(rng.randrange(a) for _ in range(rng.randrange(a)))
        X, Y = [
            (rng.randrange(len(A) + 1), rng.randrange(len(B) + 1)) for k in range(2)
        ]
        d = rng.randrange(1, 6 * a * b)
        orders = solve(a, b, A, B, X, Y, d)
        if orders:
            z, lay = fixture(a, b, A, B, X, Y, d, *orders)
            for mode in (3, 0):
                s = check(z, lay, mode, True)
                assert s.ports >= 1
    print("After port cases", dict(stats))
    for _ in range(28):
        z, lay = ordinary(rng)
        for mode in (3, 0):
            check(z, lay, mode, True)
    print(dict(stats))
    print("PASS")


if __name__ == "__main__":
    main()
