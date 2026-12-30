"""Independent checks for the last three sections of packet-lanes.tex."""

from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import re
import unittest

from cyclic import verify_grids
from packet_limits import decide_unequal, _block
from sample_split import fits
from scale_bounds import orientations


def stats(d):
    """Read all grids in a small layout and check adjoining lane offsets."""
    grids, events = [], {}
    for i in range(d.t):
        old = 0
        for j in range(13):
            g = d.packet(i, j)
            grids.append(g)
            left, start = (g.y, g.x) if d.axis else (g.x, g.y)
            right = left + (g.h*g.rows if d.axis else g.w*g.columns)
            old, previous = start+(g.w if d.axis else g.h), old
            if previous != start:
                raise AssertionError("discontinuous lane")
            events.setdefault(start, []).append((i,left,right))
        if old != 9*d.a+4*d.b:
            raise AssertionError("incorrect word length")
    active = [None]*d.t
    for h in sorted(events):
        for i, l, r in events[h]:
            active[i] = (l, r)
        if active[0][0] < 0 or active[-1][1] > (d.W, d.H)[d.axis]:
            raise AssertionError("wall violation")
        if any(f[1] > g[0] for f, g in zip(active, active[1:])):
            raise AssertionError("intersection")
    if sum(g.columns*g.rows for g in grids) != d.count:
        raise AssertionError("wrong count")
    return grids


class PacketLimits(unittest.TestCase):
    def test_marks(self):
        mark_table = ("00", "01", "01", "01", "013", "13", "03", "03",
                      "02", "023", "23", "234", "344")
        marks = [5*h+int(x) for h, line in enumerate(mark_table) for x in line]
        self.assertEqual(len(marks), 30)
        for pos in combinations(range(13), 4):
            observed = [sum(5*h+j <= y < 5*h+j+6 for y in marks)
                        for j, h in enumerate(pos)]
            i, k = pos[1]-1, pos[2]-2
            self.assertEqual(observed, [3, 2+(i <= 4), 2+(k >= 5), 3])
            self.assertGreaterEqual(sum(observed), 11)

    def test_slot_permutations(self):
        # Count all random orders and compare the two exact load functions.
        for t in range(2, 11):
            for d in range(1, t):
                for U, V in ((1, 2), (2, 7), (5, 6)):
                    wide = [0]*((t-d)*U+d*V)
                    for w in combinations(range(t), d):
                        x = 0
                        for i in range(t):
                            if i in w:
                                for j in range(x, x+V):
                                    wide[j] += 1
                                x += V
                            else:
                                x += U
                    orders = comb(t,d)
                    for f in wide:
                        F = Fraction(f, orders*d)
                        G = Fraction(orders-f, orders*(t-d))
                        self.assertGreaterEqual(F, G)
                        self.assertEqual(d*F+(t-d)*G, 1)

    def test_blocks(self):
        expected = {1: "11", 2: "12222", 3: "12333333",
                    7: "1234555555667777777", 11: "123455555566789"}
        for cost, prefix in expected.items():
            peak = ""
            # Start times are pairs (number of letters, number of B's).
            # This checks the formula by direct interval intersections.
            end = []
            for i, lane in enumerate(_block(cost)[:len(prefix)]):
                actual = []
                s = 0
                for j, (B, prior, h) in enumerate(lane):
                    lo, hi = (j, s), (j+1, s+int(B))
                    self.assertEqual(prior, s)
                    left = max([0]+[w for a,b,w in end if a < hi and lo < b])
                    self.assertEqual(h, left)
                    actual.append((lo, hi, h+int(B)))
                    s += B
                self.assertEqual(s, 4)
                end = actual
                peak += str(max(h for a,b,h in end))
            self.assertEqual(peak, prefix)
            if cost == 11:
                steps = []
                for (j, r), _, h in end:
                    if not steps or h != steps[-1][1]:
                        steps.append((5*j+r, h))
                self.assertEqual(steps, [(0,9),(18,8),(24,6),(34,5),(44,3),(49,2)])
        last = _block(-1)
        hits = [(i,j) for i, lane in enumerate(last)
                for j, (B, prior, h) in enumerate(lane) if h+int(B)>4]
        self.assertEqual(hits, [(10, 9)])

    def test_source_array(self):
        src = Path(__file__).with_name("packet-lanes.tex").read_text()
        data = re.findall(r"\\foreach \\x/\\y/\\B in \{%(.*?)\}", src, re.S)
        self.assertEqual(len(data), 1)
        actual = [tuple(map(int, row))
                  for row in re.findall(r"(\d+)/(\d+)/(\d+)", data[0])]
        expected = [(3*i+h, 5*j+k, int(B))
                    for i,row in enumerate(_block(11))
                    for j,(B,k,h) in enumerate(row)]
        self.assertEqual(actual, expected)

    def test_thresholds(self):
        checked = counted = 0
        for t in range(1, 121):
            q = 9+t%13
            D = -(-11*t//30)
            E = -(-5*t//14)
            u = max(1, D-1)
            a = q*u+1
            p, b = q+1, a+u
            H = 9*a+4*b
            n = (9*q+4*p)*t
            W = t*q*b+D
            d = decide_unequal(W, H, b, a, n)
            self.assertTrue(d.fits)
            self.assertEqual((d.count,d.minimum,d.sample_minimum), (n,W,t*q*b+E))
            counted += len(stats(d))
            if t in (1, 8, 11, 19, 29, 30, 31):
                self.assertTrue(verify_grids(W, H, a, b, n, stats(d)))
            narrow = decide_unequal(H, W-1, b, a, n)
            self.assertFalse(narrow.fits)
            if t%30 == 11:
                self.assertEqual(narrow.count, n-1)
                counted += len(stats(narrow))
            else:
                self.assertIsNone(narrow.count)
            if t <= 31 or t%11 == 0:
                args = H, a, b, n
                k = 9*q*t
                M = d.sample_minimum
                self.assertTrue(fits(M, *args, k))
                self.assertIsNone(orientations(M-1, *args))
                checked += 1
        print("120 exact width tests,", counted, "grids,", checked, "sample thresholds")

    def test_two_totals(self):
        d = decide_unequal(4063,497,37,41,1331)
        self.assertEqual((d.minimum,d.sample_minimum,d.count), (4064,4063,1330))
        self.assertTrue(verify_grids(4063,497,37,41,1330,stats(d)))
        self.assertTrue(fits(4063,497,37,41,1331,891))
        self.assertEqual(orientations(4063,497,37,41,1331), (891,891))
        self.assertIsNone(orientations(4063,497,37,41,1332))

    def test_long_gap(self):
        m = 1 << 2000
        q, t, u = m+9, 210*m, 77*m
        a, b = q*u+1, (q+1)*u+1
        W = t*q*b+77*m
        d = decide_unequal(9*a+4*b,W,a,b,t*(13*q+4))
        self.assertEqual(d.minimum-d.sample_minimum, 2*m)
        self.assertEqual(d.axis,1)
        for i in (0, 29, 30, t//2, t-1):
            g = d.packet(i,12)
            self.assertEqual(g.x+g.w, 9*a+4*b)
            self.assertLessEqual(g.y+g.h*g.rows, W)

    def test_domain(self):
        args = 4063,497,37,41,1331
        d = decide_unequal(*args)
        for pair in ((11, 1), (10, 13), (-1, 0), (False, 1)):
            with self.assertRaises(IndexError):
                d.packet(*pair)
        self.assertIsNone(decide_unequal(*args[:4],1332))
        self.assertIsNone(decide_unequal(*args[:4],1331*2))
        with self.assertRaises(ValueError):
            decide_unequal(*args[:4],0)
        no = decide_unequal(4062,*args[1:])
        with self.assertRaises(ValueError):
            no.packet(0,0)


if __name__ == "__main__":
    unittest.main()
