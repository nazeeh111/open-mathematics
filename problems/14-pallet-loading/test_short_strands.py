"""Public checks for the short fixed-endpoint reader. Python 3.10+."""

import unittest
from collections import Counter
from itertools import product
from random import Random

from waste_kernel import Grid

import short_strands as sc
from short_strands import (
    Band,
    Hole,
    Instance,
    Layout,
    bit_bound,
    encode,
    extract,
    read,
    recover,
    verify,
)


def check_rectangles(z, L):
    """Endpoint sweep and exact gap count, independent of the grouping routine."""
    boxes = []
    n = 0
    for x, y, w, h, c, r in L.grids:
        assert (w, h) in ((z.a, z.b), (z.b, z.a)) and min(c, r) > 0
        boxes.append((x, x + w * c, y, y + h * r, w, h, r))
        n += c * r
    assert n == z.n
    for x, y, w, h in L.vacancies:
        boxes.append((x, x + w, y, y + h, 0, 0, 0))
    for l, u, s, t, *_ in boxes:
        assert 0 <= l < u <= z.W and 0 <= s < t <= z.H
    times = sorted({x for b in boxes for x in b[:2]})
    assert times[0] == 0 and times[-1] == z.W
    old = []
    edits = 0
    for x in times[:-1]:
        new = sorted((q for q in boxes if q[0] <= x < q[1]), key=lambda q: q[2])
        assert [r[2] for r in new] + [z.H] == [0] + [r[3] for r in new]
        if old:
            spans = [q for q in new if q[0] < x and (not q[4] or (x - q[0]) % q[4])]
            for start, stop in zip([0] + [q[3] for q in spans], [q[2] for q in spans] + [z.H]):

                def counts(seq, start=start, stop=stop):
                    value = Counter()
                    for q in seq:
                        if start <= q[2] < stop:
                            if not q[4]:
                                return None
                            value[q[5]] += q[6]
                    return value

                l, r = counts(old), counts(new)
                edits += int(l is not None and r is not None and l != r)
        old = new
    return edits


def board(W, H, a, b, grids, holes):
    return Instance(W, H, a, b, sum(g.cols * g.rows for g in grids)), Layout(
        tuple(grids), tuple(holes)
    )


def skyline(rng, W, H, a, b):
    """Make a complete input by tiling where possible, otherwise inserting holes."""
    y = [0] * W
    grids = []
    holes = []
    while min(y) < H:
        z = min(y)
        x = y.index(z)
        u = x + 1
        while u < W and y[u] == z:
            u += 1
        options = [(i, j) for i, j in ((a, b), (b, a)) if i <= u - x and z + j <= H]
        if options and rng.randrange(5):
            w, h = rng.choice(options)
            c = rng.randint(1, max(1, (u - x) // w))
            r = rng.randint(1, max(1, (H - z) // h))
            grids.append(Grid(x, z, w, h, c, r))
            width, height = c * w, r * h
        else:
            width = rng.randint(1, u - x)
            height = rng.randint(1, H - z)
            holes.append((x, z, width, height))
        y[x : x + width] = [z + height] * width
    rng.shuffle(holes)
    rng.shuffle(grids)
    return board(W, H, a, b, grids, holes)


def audit(z, L, free=False, events=()):
    e = check_rectangles(z, L)
    times, holes, bits = extract(z, L, free_y=free, events=events)
    auto = {0, z.W} | {v for h in holes for v in h[:2]}
    extra = len(set(times) - auto)
    assert len(bits) <= bit_bound(len(holes), e, extra)
    assert set(events) - {0, z.W} <= set(times)
    assert len(holes) == len(L.vacancies)
    open_y = set(range(len(holes))) if free is True else set(free or ())
    for i, ((x, y, w, h), new) in enumerate(zip(L.vacancies, holes)):
        assert new == Hole(x, x + w, h, None if i in open_y else y)
    result = read(z, times, holes, bits, max_edits=e)
    count = check_rectangles(z, result)
    assert count <= e, (count, e, z, L, result)
    if z.H < z.a * z.b:
        assert e == 0
    if not open_y:
        assert result.vacancies == tuple(sorted(L.vacancies))
    else:
        fixed = Counter(p for i, p in enumerate(L.vacancies) if i not in open_y)
        assert not (fixed - Counter(result.vacancies))
        assert Counter((x, w, h) for x, y, w, h in result.vacancies) == Counter(
            (x, w, h) for x, y, w, h in L.vacancies
        )
    assert verify(z, times, holes, bits, max_edits=e)
    if e:
        assert not verify(z, times, holes, bits, max_edits=e - 1)
    return times, holes, bits


def published():
    """Physical replay of the project's 300-tile perforated layout."""
    import verify_61
    from run_packets import read as packet
    from waste_kernel import normalize

    z = normalize(*verify_61.member(2))
    reader = packet(*verify_61.member(2), verify_61.word())
    original = Layout(
        tuple(Grid(*reader.tile(i), 1, 1) for i in range(z.n)),
        tuple((27 * i, 28 * i - 1, 1, 1) for i in range(1, 5)),
    )
    t = audit(z, original)
    print(
        "published",
        z,
        "bits",
        len(t[2]),
        "grid count",
        len(read(z, *t).grids),
        flush=True,
    )


class ShortTests(unittest.TestCase):
    def test_public(self):
        z, L = board(12, 5, 2, 3, [Grid(0, 0, 3, 2, 4, 2)], [(0, 4, 12, 1)])
        t = audit(z, L)
        self.assertEqual(t[0], ())
        self.assertEqual(t[1], (Hole(0, 12, 1, 4),))
        self.assertEqual(t[2], encode(z, t[0], t[1], recover(z, *t)))
        self.assertFalse(verify(z, t[0], (Hole(0, 12, 1, 3),), t[2]))
        print("one fixed hole", t, flush=True)

    def test_supplied_bands(self):
        z = Instance(6, 5, 2, 3, 4)
        holes = [Hole(0, 6, 1, 2)]
        rec = [Band("A", 0, 6, 1, 0), Band("V", 0, 6, 1, 1, 2), Band("A", 0, 6, 1, 2)]
        bits = encode(z, [], holes, rec)
        self.assertEqual(read(z, [], holes, bits).vacancies, ((0, 2, 6, 1),))

    def test_empty_or_unit(self):
        for a, b in ((2, 3), (1, 1), (1, 9)):
            z, L = board(8, 6, a, b, [], [(3, 0, 5, 6), (0, 0, 3, 6)])
            audit(z, L)
            audit(z, L, True, (2, 5))
        z, L = board(6, 5, 1, 1, [Grid(0, 0, 1, 1, 6, 5)], [])
        audit(z, L)

    def test_simultaneous(self):
        z, L = board(
            12,
            7,
            2,
            3,
            [Grid(0, 0, 3, 2, 2, 3), Grid(6, 1, 2, 3, 3, 2)],
            [(6, 0, 6, 1), (0, 6, 6, 1)],
        )
        for free in (False, True, {0}, {1}):
            audit(z, L, free, (9, 6, 4, 0, 12, 6))
        # The grid spanning x=6 has a tile seam there, so the edits coalesce.
        z, L = board(
            14,
            15,
            2,
            3,
            [
                Grid(0, 0, 3, 2, 2, 3),
                Grid(6, 0, 2, 3, 4, 2),
                Grid(0, 6, 2, 3, 7, 1),
                Grid(0, 9, 3, 2, 2, 3),
                Grid(6, 9, 2, 3, 4, 2),
            ],
            [],
        )
        self.assertEqual(check_rectangles(z, L), 1)
        audit(z, L)

    def test_edits(self):
        # A static separator of width three covering a cut at x=4.
        z, L = board(
            12,
            14,
            2,
            3,
            [
                Grid(0, 0, 2, 3, 2, 2),
                Grid(4, 0, 3, 2, 2, 3),
                Grid(10, 0, 2, 3, 1, 2),
                Grid(0, 6, 3, 2, 4, 1),
                Grid(0, 8, 2, 3, 2, 2),
                Grid(4, 8, 3, 2, 2, 3),
                Grid(10, 8, 2, 3, 1, 2),
            ],
            [],
        )
        self.assertEqual(check_rectangles(z, L), 4)
        times, holes, bits = audit(z, L)
        self.assertEqual(times, (4, 10))
        self.assertFalse(verify(z, (3, 10), holes, bits))

    def test_repeated_crossings(self):
        z = Instance(60, 6, 2, 3, 50)
        rec = [Band("A", 0, 60, 1, 0), Band("B", 0, 60, 1, 0)]
        intervals = [
            (0, 3, 1, 2),
            (3, 10, 0, 0),
            (10, 14, 0, 3),
            (14, 21, 0, 0),
            (21, 27, 1, 2),
            (27, 34, 0, 0),
            (34, 38, 0, 3),
            (38, 45, 0, 0),
            (45, 51, 1, 2),
            (51, 58, 0, 0),
            (58, 60, 0, 3),
        ]
        rec.extend(Band("V", x, t, 1, p, y) for x, t, p, y in intervals)
        original = sc.ps.solve(z, rec)
        for free in (False, True, {2, 4}):
            audit(z, original, free, (5, 11, 13, 60))

    def test_random(self):
        rng = Random(377)
        tally = Counter()
        for a, b in ((1, 1), (1, 4), (2, 3), (2, 5), (3, 4), (4, 7), (11, 13)):
            for case in range(15):
                W = rng.randint(1, 30)
                H = rng.randint(1, 24)
                z, L = skyline(rng, W, H, a, b)
                for mode in (False, True, set(range(1, len(L.vacancies), 2))):
                    audit(z, L, mode, (rng.randrange(W),))
                    tally["cases"] += 1
                    tally["holes"] += len(L.vacancies)
                    tally["large H"] += H >= a * b
                    tally["tile count"] += z.n
        print("randomized", dict(tally), flush=True)

    def test_replay(self):
        published()

    def test_large_periods(self):
        # These three boards all use the same short binary word. The
        # coordinates and numbers of complete periods are supplied or solved.
        words = []
        for k in (4, 257, 8192):
            a, b = 11, 13
            r = 1 << k
            y = a * (r * b + 3)
            W = a * b * (r + 3)
            top = b * ((r + 1) * a + 2)
            H = y + top + 1
            z, L = board(
                W,
                H,
                a,
                b,
                [
                    Grid(0, 0, b, a, W // b, y // a),
                    Grid(0, y + 1, a, b, W // a, top // b),
                ],
                [(0, y, W, 1)],
            )
            inp = audit(z, L)
            words.append(inp[2])
            self.assertEqual(sc.header(inp[2]), (0, 2))
            self.assertEqual(read(z, *inp).vacancies, L.vacancies)
            self.assertTrue(verify(z, inp[0], inp[1], words[0]))
            # Without a pin both columns are identical. Full periods may
            # be pooled and the mobile marker can choose a new ordinate.
            audit(z, L, True)
        self.assertEqual(len(set(words)), 1)
        print(
            "same word for arbitrary height",
            "n bits",
            z.n.bit_length(),
            "word bits",
            len(words[0]),
        )

    def test_large_coordinates(self):
        a = 2**1031 + 7
        b = a + 2
        P = a * b
        q = 1 << 433
        W = 4 * P * q
        h = q
        arrays = []
        for j in range(4):
            w, k = (a, b) if j % 2 else (b, a)
            arrays.append(Grid(j * q * P, 0, w, k, q * k, q * w))
        z, L = board(W, q * P + h, a, b, arrays, [(0, q * P, W, h)])
        inp = audit(z, L, False, (1, 2, P + 23, W - 2))
        self.assertEqual(sc.header(inp[2])[0], 3)
        self.assertLess(len(inp[2]), z.n.bit_length())

    def test_matrix(self):
        # A nonunimodular minor, a tie of two columns, and a negative RHS.
        M = ((1, 1, 0), (0, 1, 1), (1, 0, 1))
        with self.assertRaises(ValueError):
            sc._periods(M, (1, 1, 1), (0, 1, 2), ())
        self.assertEqual(sc._periods(M, (3, 5, 6), (0, 1, 2), ()), [2, 1, 4])
        with self.assertRaises(ValueError):
            sc._periods(((1, 1),), (3,), (0, 1), ())
        with self.assertRaises(ValueError):
            sc._periods(((1,),), (-1,), (0,), ())
        for n in range(1, 4):
            cap = 4
            self.assertEqual(
                set(sc._small_codes(n, cap)),
                {
                    x
                    for x in product(range(2 ** (cap + 1) - 1), repeat=n)
                    if sum((v + 1).bit_length() - 1 for v in x) <= cap
                },
            )
        rng = Random(13)
        for size in (2, 3, 4):
            for _ in range(15):
                rows = tuple(
                    tuple(rng.choice((-1, 0, 1)) for j in range(5)) for i in range(size)
                )
                ref = tuple((1 << 257) + rng.randrange(100) for _ in range(5))
                target = tuple(sc._dot(row, ref) for row in rows)
                J, remaining = sc._short_periods(rows, target, ref)
                self.assertLessEqual(
                    sum((v + 1).bit_length() - 1 for v in remaining),
                    2 * size * (size + 6).bit_length(),
                )
                candidate = sc._periods(rows, target, J, remaining)
                self.assertTrue(all(t >= 0 for t in candidate))
                self.assertEqual(target, tuple(sc._dot(row, candidate) for row in rows))

    def test_corruption(self):
        z, L = board(12, 5, 2, 3, [Grid(0, 0, 3, 2, 4, 2)], [(0, 4, 12, 1)])
        times, holes, bits = extract(z, L)
        for x in [
            None,
            True,
            b"",
            bits + "0",
            bits + "1",
            bits + " ",
            bits + "٢",
            "0" * 9000,
            "0" * 16384 + "1" * 16385,
            "1" * 100000,
        ]:
            self.assertFalse(verify(z, times, holes, x))
        for i in range(len(bits)):
            self.assertFalse(verify(z, times, holes, bits[:i]))
        for i in range(len(bits)):
            raw = bits[:i] + ("0" if bits[i] == "1" else "1") + bits[i + 1 :]
            if verify(z, times, holes, raw):
                other = read(z, times, holes, raw)
                self.assertEqual(other.vacancies, L.vacancies)
                check_rectangles(z, other)
        for bad in (
            [(0, 12, 1, 4)],
            [Hole(0, 12, True, 4)],
            [Hole(0, 12, 1, False)],
            [Hole(0, 13, 1, 4)],
            iter(holes),
        ):
            self.assertFalse(verify(z, times, bad, bits))
        for bad in ([-1], [13], ["7"], [True], None):
            self.assertFalse(verify(z, bad, holes, bits))
        for bad in (
            z._replace(n=True),
            z._replace(n=-1),
            z._replace(n=4.0),
            z._replace(a=0),
            z._replace(a=3),
            z._replace(b=4),
            list(z),
        ):
            self.assertFalse(verify(bad, times, holes, bits))
        for bad in (-1, True, 0.0):
            self.assertFalse(verify(z, times, holes, bits, max_edits=bad))
        for bad in ("", "0" * 121 + "1", "0001111", "1", 0, None, bits + "*"):
            with self.assertRaises(ValueError):
                sc.header(bad)

    def test_internal_edits(self):
        z, L = board(
            12,
            8,
            2,
            3,
            [Grid(0, 0, 3, 2, 2, 3), Grid(6, 1, 2, 3, 3, 2)],
            [(0, 6, 6, 2), (6, 0, 6, 1), (6, 7, 6, 1)],
        )
        ts, hs, bits = extract(z, L, free_y={1})
        self.assertTrue(verify(z, ts, hs, bits, max_edits=0))
        accepted = 0
        for i, b in enumerate(bits):
            alternate = bits[:i] + str(1 - int(b)) + bits[i + 1 :]
            if verify(z, ts, hs, alternate):
                other = read(z, ts, hs, alternate)
                self.assertIn(L.vacancies[0], other.vacancies)
                self.assertIn(L.vacancies[2], other.vacancies)
                self.assertLessEqual(check_rectangles(z, other), sc.header(alternate)[0])
                accepted += 1
        print("one-bit mutations", len(bits), "alternate accepted", accepted)
        I = sc._input(z, ts, hs)
        record, system = sc._decode(I, bits, None)
        edit = record.shape.batches[0][0]
        for face in [edit._replace(old=(0, 0, 0, 0)), edit._replace(new=(1, 0, 0, 0))]:
            shape = record.shape._replace(batches=((face,),))
            forged = sc._encode(I, record._replace(shape=shape), system)
            self.assertFalse(verify(z, ts, hs, forged))

    def test_random_nonwords(self):
        z, L = board(6, 6, 2, 3, [Grid(0, 0, 3, 2, 2, 3)], [])
        t = extract(z, L)
        rng = Random(142)
        tally = Counter()
        for _ in range(1200):
            n = rng.randrange(1, 150)
            raw = f"{rng.getrandbits(n):0{n}b}"
            ok = verify(z, (), (), raw)
            tally[ok] += 1
            if ok:
                check_rectangles(z, read(z, (), (), raw))
        self.assertGreater(tally[False], 1170)
        self.assertTrue(verify(z, *t))

    def test_mixed_marker_order(self):
        z, L = board(
            12,
            8,
            2,
            3,
            [Grid(0, 1, 3, 2, 4, 1), Grid(0, 4, 2, 3, 6, 1)],
            [(0, 7, 12, 1), (0, 0, 12, 1), (0, 3, 12, 1)],
        )
        for free in (False, True, {0, 1}, {2}):
            times, holes, bits = audit(z, L, free, (2, 5, 6))
            self.assertEqual([q.height for q in holes], [1, 1, 1])
            self.assertTrue(verify(z, times, holes, bits))
            weighted = recover(z, times, holes, bits)
            enc = encode(z, times, holes, weighted)
            self.assertTrue(verify(z, times, holes, enc))


if __name__ == "__main__":
    unittest.main()
