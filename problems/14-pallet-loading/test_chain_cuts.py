"""Actual five-field packings, malformed words and binary repetition."""

from math import gcd
import unittest

from chain_cuts import Cut, Move, Node, Reader, Repeat, Strip, decode, encode, staircase, verify


def literal(A, B, a, b, reader):
    occupied = set()
    for j in range(reader.count):
        t = reader.tile_at(j)
        assert (t.w, t.h) in ((a, b), (b, a))
        assert t.columns == t.rows == 1
        assert 0 <= t.x <= A - t.w and 0 <= t.y <= B - t.h
        for x in range(t.x, t.x + t.w):
            for y in range(t.y, t.y + t.h):
                assert (x, y) not in occupied
                occupied.add((x, y))
    assert len(occupied) == reader.count * a * b


def opening():
    x = Node(66, 35, (Move(2, 3, 3),), True)
    y = Node(69, 31, (Move(3, 5),), True)
    return staircase((x, y), 69, 66, 3, 8, (Repeat(0), Repeat(1)))


def sharp(m):
    """One width alternative and a peak costing m+2 in units of a."""

    assert m >= 3
    b = m**2 + m - 1
    a = m * (m-1)
    x, y = m + 1, m + 2
    W = (b + y) * a
    first = Node((b+x)*a, (a-2*m+1)*b + m*(a-4)*a,
                 (Move(m-1, a-4, m),), True)
    second = Node(W, (2*m-1)*b + (m-1)*(2*m+3)*a,
                  (Move(m, 2*m+3, m-1),), True)
    H = first.height + second.height
    plan = staircase((first, second), W, H, a, b, (Repeat(0), Repeat(1)))
    return (W, H, a, b, W * H // (a * b)), plan


class CheckCuts(unittest.TestCase):
    def test_example(self):
        plan = opening()
        self.assertEqual(len(encode(plan)), 203)
        for g in (1, 2, 3):
            for flip in (False, True):
                A, B = (69 * g + g - 1, 66 * g)
                if flip:
                    A, B = B, A
                for a, b in ((3*g, 8*g), (8*g, 3*g)):
                    sample = A, B, a, b
                    bits = encode(plan, flip)
                    self.assertEqual(decode(bits), (plan, flip))
                    self.assertTrue(verify(*sample, 189, bits))
                    self.assertFalse(verify(*sample, 190, bits))
                    r = Reader.from_bits(*sample, bits)
                    self.assertEqual(r.count, 189)
                    literal(*sample, r)
                    self.assertRaises(IndexError, r.tile_at, r.count)
                    self.assertRaises(IndexError, r.tile_at, True)

    def test_sharp(self):
        for m in (3, 4, 5, 13, 41, 2**82 + 1, 2**4096 + 79):
            data, plan = sharp(m)
            W, H, a, b, n = data
            self.assertEqual(gcd(a, b), 1)
            self.assertEqual(W//(a*b), 1)
            self.assertEqual(H//(a*b), m)
            self.assertEqual(W * H - n * a * b, a * (m + 2))
            bits = encode(plan)
            self.assertTrue(verify(*data, bits))
            self.assertFalse(verify(W, H, a, b, n + 1, bits))
            self.assertLess(len(bits), 20 * sum(v.bit_length() for v in data))
            r = Reader.from_bits(*data[:-1], bits)
            for k in (0, 1, r.count // 2, r.count - 1):
                t = r.tile_at(k)
                self.assertIn((t.w, t.h), ((a, b), (b, a)))
                self.assertTrue(0 <= t.x <= W - t.w and 0 <= t.y <= H - t.h)

    def test_binary_multiplicities(self):
        copies = 2**2001 + 57
        plan = opening() + (Cut(69, 66 * copies, (Repeat(4, copies),)),)
        bits = encode(plan)
        data = 69, 66 * copies, 3, 8
        self.assertTrue(verify(*data, 189 * copies, bits))
        r = Reader.from_bits(*data, bits)
        for k in (0, 27, 188):
            u, v = r.tile_at(k), r.tile_at(k + 189 * (copies - 1))
            self.assertEqual((u.x, u.y + 66 * (copies - 1)), (v.x, v.y))

    def test_parser(self):
        plan = opening()
        bits = encode(plan)
        for j in range(len(bits)):
            self.assertFalse(verify(69, 66, 3, 8, 189, bits[:j]))
        for bad in (bits + "0", "2", "0" * 25000, "1" + "0"*3000 + "1" * 3001,
                    None, 0, bits.encode(), "0110011", "001100111011", encode(())):
            self.assertFalse(verify(69, 66, 3, 8, 189, bad))
        for bad_n in (None, -1, 0, True, 1.0):
            self.assertFalse(verify(69, 66, 3, 8, bad_n, bits))
        self.assertFalse(verify(68, 66, 3, 8, 1, bits))
        self.assertFalse(verify(69, 65, 3, 8, 1, bits))

    def test_bad_geometry(self):
        x = Strip(3, 7)
        bad = [
            (x, Cut(6, 7, (Repeat(0), Repeat(1)), True)),
            (x, Cut(6, 7, (Repeat(0),), True)),
            (x, Cut(6, 7, (Repeat(0, 2),))),
            (x, Cut(3, 7, (Repeat(0, 1), Repeat(0, 0)))),
            (x, Node(6, 7, (Move(2, 100000, 1, 0),))),
            (x, Node(6, 7, (Move(2, -100000, 1, 0),))),
            (Strip(3, 8),),                 # inexpressible height
            (Strip(7, 3),),                 # wrong orientation
            (Strip(3, 21), Strip(7, 21, True),
             Cut(10, 21, (Repeat(0), Repeat(1)), True),
             Cut(13, 21, (Repeat(2), Repeat(0)), True)),  # mixed, p unchanged
        ]
        for nodes in bad:
            self.assertFalse(verify(100, 100, 3, 7, 1, encode(nodes)))
        # The same mixed child is admitted when one alternative is spent.
        plan = bad[-1][:-1] + (Cut(31, 21, (Repeat(2), Repeat(0, 7)), True),)
        self.assertTrue(verify(31, 21, 3, 7, 31, encode(plan)))

    def test_legacy(self):
        nodes = (Node(2, 16, (Move(1, 1), Move(0, 1))),
                 Node(7, 16, (Move(1, 0), Move(0, 8, 1, 0)), True))
        reader = Reader(7, 16, 2, 5, nodes)
        self.assertEqual(reader.count, 11)
        literal(7, 16, 2, 5, reader)

    def test_chain_references_cut(self):
        x = opening()
        # Full-width negative gaps in order (8,3). Height residue r=0.
        outer = Node(69, 132, (Move(-6, 22, 2, 4),), True)
        r = Reader(69, 132, 3, 8, x + (outer,))
        self.assertEqual(r.count, 378)
        literal(69, 132, 3, 8, r)


if __name__ == "__main__":
    unittest.main()
