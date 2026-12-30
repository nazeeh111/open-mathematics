"""Independent checks for the packet schedule theorem and threshold reader.

From the project directory run python3 -B -m unittest -v test_face_lanes.
All checks use integers, including the cell search on 7 by 10 tiles.
"""

from functools import lru_cache
from itertools import combinations
from math import gcd
import unittest

from cyclic import Grid, verify_grids
from face_lanes import decide, row_boundary, Schedule


def marks(r, a, b):
    return ([i*a for i in range(r+1)]
            + [(r-1)*b+i*a for i in range(1, r+1)]
            + [r*b+(r-1)*a])


def intervals(r, a, b, pos):
    return [(i*a+j*(b-a), i*a+j*(b-a)+b) for j, i in enumerate(pos)]


def hits(blocks, probes):
    return [sum(lo <= y < hi for y in probes) for lo, hi in blocks]


def exact_cells(W, H, a, b, n):
    """Try leaving a hole or covering the first undecided cell.

    In the latter case the lower left corner must be at that cell. A bit
    set in mask denotes an occupied cell ahead of the scan. No schedule
    or profile assumptions are used.
    """
    if W > H:
        W, H = H, W
    if W*H < a*b*n:
        return False
    shapes = []
    for w, h in ((a, b), (b, a)):
        if w <= W:
            tiles = ((1 << w)-1)*sum(1 << (W*y) for y in range(h))
            shapes.append((W-w, h, tiles))

    @lru_cache(maxsize=100000)
    def search(left, mask, waste):
        if mask & 1:
            occupied = (~mask & -~mask).bit_length()-1
            mask >>= occupied
            left -= occupied
        if left == waste+mask.bit_count():
            return True
        x = (-left) % W
        for last, h, tiles in shapes:
            if x <= last and h*W <= left+x and not mask & tiles:
                if search(left, mask | tiles, waste):
                    return True
        return waste > 0 and search(left-1, mask >> 1, waste-1)

    answer = search(W*H, 0, W*H-a*b*n)
    search.cache_clear()
    return answer


def packets(d):
    return [d.packet(i, j) for i in range(d.schedule.t)
            for j in range(2*d.schedule.r)]


def verified(d):
    """Verify against the existing flat-grid verifier in normalized units."""
    g = gcd(d.a, d.b)
    grids = []
    total = horizontal = 0
    for v in packets(d):
        if any(x % g for x in (v.x, v.y, v.w, v.h)):
            return False
        total += v.columns*v.rows
        if v.w > v.h:
            horizontal += v.columns*v.rows
        grids.append(Grid(v.x//g, v.y//g, v.w//g, v.h//g, v.columns, v.rows))
    return (total == d.n and horizontal == d.horizontal and
            verify_grids(d.W, d.H, d.a, d.b, d.n, grids))


def row_cap(a, b, p, q, t, width):
    """Direct integer maximum over one row, with no modular inverse."""
    return max(q*((width-j*b)//a)+p*j for j in range(width//b+1)) <= p*q*t


class FaceLanes(unittest.TestCase):
    def test_marks(self):
        for r in range(2, 10):
            for u, v in ((1, 1), (5, 2)):
                a = r*u+v
                b = a+u
                H = r*(a+b)
                general = marks(r, a, b)
                shorter = ([i*b-u for i in range(1, r)] +
                           [H-i*b for i in range(1, r)])
                cyclic = ([i*a for i in range(1, r+1, 2)]
                          + [r*a+i*b for i in range(2, r, 2)])
                self.assertEqual(len(set(general)), 2*r+2)
                self.assertEqual(len(set(shorter)), 2*r-2)
                for pos in combinations(range(2*r), r):
                    blocks = intervals(r, a, b, pos)
                    self.assertEqual(hits(blocks, general), [2]+[1]*(r-2)+[2])
                    pure = pos == tuple(range(r)) or pos == tuple(range(r, 2*r))
                    self.assertEqual(sum(hits(blocks, shorter)), r-pure)
                    if r % 2 and sum((i+1) % (2*r) not in pos for i in pos) == 1:
                        self.assertEqual(sum(hits(blocks, cyclic)), r//2+1)

    def test_all_lanes(self):
        # Independent sweep. Every start and end of an actual packet is
        # examined, even when several lanes change at the same time.
        for r in range(2, 17):
            for t in range(1, 4*r+8):
                plan = Schedule(r, t)
                d = plan.d
                self.assertTrue((2*r+2)*(d-1) < (r+2)*t <= (2*r+2)*d)
                a, b = 3*r+1, 3*r+4
                events = {}
                for i in range(t):
                    y = count = 0
                    for j in range(2*r):
                        B, prior, h = plan.at(i, j)
                        self.assertEqual(prior, count)
                        self.assertTrue(0 <= h <= h+B <= d)
                        events.setdefault(y, []).append((i, h, int(B)))
                        count += B
                        y += b if B else a
                    self.assertEqual((count, y), (r, r*(a+b)))
                active = [None]*t
                peak = 0
                for y in sorted(events):
                    for i, h, B in events[y]:
                        active[i] = h, h+B
                    for i in range(1, t):
                        self.assertLessEqual(active[i-1][1], active[i][0])
                    peak = max(peak, sum(q-p for p, q in active))
                self.assertEqual(peak, d)

    def test_row_hypothesis(self):
        trials = covered = 0
        for r in range(2, 7):
            for a in range(r+1, 19):
                for b in range(a+1, a+(a-1)//r+1):
                    H = r*(a+b)+min(b-a, a-r*(b-a))-1
                    for total in range(2, 78):
                        possible = set()
                        lo, rem = divmod(total*b, a+b)
                        for P in range(lo, lo+1+bool(rem)):
                            Q = total-P
                            if not P or not Q:
                                continue
                            t = gcd(P, Q)
                            p, q = P//t, Q//t
                            if p*a >= q*b:
                                D = -(-t*(r+2)//(2*r+2))
                            else:
                                D = (t+1)//2
                            threshold = t*min(p*a, q*b)+D*abs(p*a-q*b)
                            if row_cap(a, b, p, q, t, threshold-1):
                                possible.add(threshold)
                        trials += 1
                        # A wall of length 1 rules out recognition after swapping.
                        d = decide(1, H, a, b, r*total)
                        self.assertEqual(d is not None, bool(possible))
                        if not possible:
                            continue
                        self.assertEqual(len(possible), 1)
                        threshold, = possible
                        covered += 1
                        self.assertEqual((d.minimum, d.axis, d.fits),
                                         (threshold, 0, False))
                        n = r*total
                        self.assertFalse(decide(threshold-1, H, a, b, n).fits)
                        yes = decide(threshold, H, b, a, n)
                        self.assertTrue(yes.fits)
                        if covered % 29 == 0:
                            self.assertTrue(verified(yes))
        self.assertGreater(trials, 5000)
        self.assertGreater(covered, 500)
        print("direct row comparisons", trials, "recognized", covered)

    def test_parametric(self):
        # Recover generating parameters using only the five original inputs.
        for r in range(2, 13):
            for t in range(1, 2*r+6):
                D = -(-t*(r+2)//(2*r+2))
                v, u = 3, max(3, 3*(D-1))
                a, b = r*u+v, (r+1)*u+v
                W, H, n = r*t*b+D*v, r*(a+b)+2, r*(2*r+1)*t
                d = decide(W, H, a, b, n)
                self.assertEqual((d.fits, d.minimum), (True, W))
                self.assertEqual(d.schedule, Schedule(r, t))
                self.assertFalse(decide(W-1, H, a, b, n).fits)
                if t in (1, 2*r+2):
                    self.assertTrue(verified(d))
                if r%2 and t == 2*r+2:
                    self.assertLess((2*(r//2)+1)*D, (r//2+1)*t)

    def test_first_figure(self):
        a, b, H = 68, 89, 471
        width, n = 2161, 168
        self.assertEqual((width-1)*H-n*a*b, 624)
        bars = []
        for m in (a, b):
            x, y = (width-1)%m, H%m
            bars.append(min(x*y, (m-x)*(m-y)))
        self.assertEqual(bars, [80, 624])
        for W, height in ((width, H), (H, width), (width+41, H+4)):
            self.assertTrue(verified(decide(W, height, a, b, n)))
        self.assertFalse(decide(width-1, H, a, b, n).fits)
        self.assertFalse(decide(H, width-1, b, a, n).fits)
        d = decide(width, H, b, a, n)
        self.assertEqual((d.horizontal, d.p, d.q), (72, 4, 3))
        expected = ("AAABBB", "BBAAAB", "AAABBB", "BBABAA",
                    "AABABB", "BBBAAA", "BAAABB", "BBBAAA")
        for i, word in enumerate(expected):
            observed = ''.join("B" if d.packet(i, j).h == b else "A"
                               for j in range(6))
            self.assertEqual(observed, word)
        for y in marks(3, a, b):
            self.assertEqual(sum(g.h == b and g.y <= y < g.y+b
                                 for g in packets(d)), 5)

    def test_cell_oracle(self):
        for W in (103, 104):
            d = decide(W, 34, 7, 10, 50)
            self.assertEqual(d.minimum, 104)
            self.assertEqual(d.fits, exact_cells(W, 34, 7, 10, 50))

    def test_two_answers(self):
        # Two different packet shapes attain the same first width. Both
        # row bounds have advanced at that width, so neither is attained.
        d = decide(54, 42, 9, 12, 20)
        self.assertEqual(d.minimum, 54)
        self.assertEqual((d.p, d.q, d.schedule.t), (3, 2, 2))
        self.assertTrue(verified(d))
        self.assertIsNone(row_boundary(54, 42, 9, 12, 3, 2))
        self.assertIsNone(row_boundary(54, 42, 9, 12, 1, 1))

    def test_equal_widths_and_large_prices(self):
        # At zero width difference the layout fills the entire board.
        for r in (2, 3, 7):
            a, b = r+2, r+3
            d = decide(2*a*b, r*(a+b), a, b, 2*r*(a+b))
            self.assertEqual((d.p, d.q, d.minimum), (b, a, 2*a*b))
            self.assertTrue(verified(d))
            # Prices at or above the upper endpoint of the slope interval.
            for p in range(2, r+1):
                n = r*(2*p-1)
                d = decide(p*a, r*(a+b), a, b, n)
                self.assertEqual((d.p, d.q, d.minimum), (p, p-1, p*a))
                self.assertTrue(verified(d))
                self.assertFalse(decide(p*a-1, r*(a+b), a, b, n).fits)

    def test_weighted_boundary(self):
        from scale_bounds import orientations
        trials = accepted = probes = 0
        for a, b, r in ((3, 4, 2), (4, 5, 3), (7, 9, 3), (12, 14, 4)):
            H = r*(a+b)
            for W in range(a, 16*a+1):
                for p in range(1, 9):
                    for q in range(1, 9):
                        if gcd(p, q) != 1:
                            continue
                        trials += 1
                        M = max(q*((W-j*b)//a)+p*j for j in range(W//b+1))
                        yes = row_boundary(W, H, b, a, 3*p, 3*q)
                        t, rem = divmod(M, p*q)
                        if rem:
                            self.assertIsNone(yes)
                            continue
                        D = -(-t*(r+2)//(2*r+2)) if p*a >= q*b else (t+1)//2
                        want = t*min(p*a, q*b)+D*abs(p*a-q*b)
                        self.assertEqual(yes is not None, W >= want)
                        k, l = r*q*t, r*p*t
                        if trials % 13 == 0:
                            probes += 1
                            allowed = orientations(W, H, a, b, k+l)
                            self.assertEqual(yes is not None, allowed is not None
                                             and allowed[0] <= k <= allowed[1])
                        if yes is None:
                            continue
                        accepted += 1
                        self.assertEqual((yes.p, yes.q), (p, q))
                        self.assertEqual((yes.horizontal, yes.n), (k, k+l))
                        self.assertEqual(p*a*k+q*b*l, H*M)
                        self.assertTrue(verified(yes))
        print("weighted boundaries", trials, "packed", accepted,
              "comparisons with modular tests", probes)

    def test_short_wide(self):
        for r in range(2, 12):
            # q = p = 1. The taller board may have normalized slack.
            a, b = 5*r+3, 5*r+8
            for t in range(1, 2*r+1):
                H, n = r*(a+b)+2, 2*r*t
                W = t*a+5*((t+1)//2)
                d = decide(W, H, a, b, n)
                self.assertEqual(d.minimum, W)
                self.assertTrue(verified(d))
                self.assertFalse(decide(W-1, H, a, b, n).fits)
                self.assertTrue(verified(row_boundary(W, H, b, a, 1, 1)))
        for r in range(2, 9):
            a = r*r+r-1
            b = a+r
            p, q = r+2, r+1
            # qb-pa = 1, with prices strictly between 1 and b/a.
            H, t = r*(a+b), 2*r-1
            n = r*(p+q)*t
            W = t*p*a+(t+1)//2
            self.assertEqual(q*b-p*a, 1)
            d = decide(W, H, b, a, n)
            self.assertEqual(d.minimum, W)
            self.assertTrue(verified(d))
            self.assertFalse(decide(W-1, H, b, a, n).fits)

    def test_diagram_sources(self):
        from pathlib import Path
        import re
        src = Path(__file__).with_name("packet-lanes.tex").read_text()
        data = re.findall(r"\\foreach \\i/\\y/\\B/\\h in \{%(.*?)\}", src, re.S)
        self.assertEqual(len(data), 3)
        for block, r, t, a, b in zip(data, (3, 4, 3), (8, 5, 8),
                                      (68, 5, 4), (89, 6, 5)):
            actual = [tuple(map(int, row))
                      for row in re.findall(r"(\d+)/(\d+)/(\d+)/(\d+)", block)]
            expected = []
            plan = Schedule(r, t)
            for i in range(t):
                for j in range(2*r):
                    B, count, h = plan.at(i, j)
                    expected.append((i, j*a+count*(b-a), int(B), h))
            self.assertEqual(actual, expected)

    def test_area_example(self):
        from fractions import Fraction
        from scale_bounds import Scale, inequality
        d = decide(198, 69, 10, 13, 105)
        self.assertFalse(d.fits)
        self.assertEqual(d.minimum, 199)
        self.assertTrue(verified(decide(199, 69, 10, 13, 105)))
        x = max((198-j*13)//10+Fraction(79*j, 60) for j in range(16))
        y = max((69-j*13)//10+Fraction(3*j, 2) for j in range(6))
        self.assertEqual((x, y), (Fraction(199, 10), Fraction(15, 2)))
        self.assertEqual(x*y, Fraction(45*79, 60)+90)
        rule = inequality(198, 69, 10, 13, Scale(False, 79, 60, 3, 2))
        self.assertEqual(Fraction(rule.h*45+rule.v*60-rule.bound, 120),
                         Fraction(1, 20))

    def test_binary_addresses(self):
        N = 1 << 2000
        for r in (N, N+1):
            t = (2*r+2)*N+2*r-3
            D = -(-(r+2)*t//(2*r+2))
            u = D
            a, b = r*u+1, (r+1)*u+1
            H, W, n = r*(a+b), r*t*b+D, r*(2*r+1)*t
            d = decide(W, H, a, b, n)
            self.assertEqual((d.minimum, d.horizontal), (W, r*r*t))
            self.assertFalse(decide(W-1, H, a, b, n).fits)
            for i in (0, r-1, r, r+1, 2*r+1, t//2, t-1):
                self.assertEqual(d.packet(i, 0).y, 0)
                last = d.packet(i, 2*r-1)
                self.assertEqual(last.y+last.h, H)
                for j in (0, 1, r-1, r, r+1, r+2, 2*r-2):
                    g, f = d.packet(i, j), d.packet(i, j+1)
                    self.assertEqual(g.y+g.h, f.y)
                    self.assertTrue(0 <= g.x < g.x+g.columns*g.w <= W)

    def test_domain(self):
        for args in ((8, 15, 3, 4, 9), (8, 5, 3, 3, 1),
                     (8, 14, 3, 4, 1), (1, 14, 3, 4, 2)):
            self.assertIsNone(decide(*args))
        for bad in (0, -1, False, 1.5, '7', None):
            with self.assertRaises(ValueError):
                decide(8, 14, 3, 4, bad)
        with self.assertRaises(ValueError):
            decide(8, 14, 3, 4, 10).packet(0, 0)
        with self.assertRaises(ValueError):
            row_boundary(1, 14, 3, 4, 3, 2)
        with self.assertRaises(ValueError):
            row_boundary(10, 15, 3, 4, 3, 2)
        plan = Schedule(3, 8)
        for i, j in ((-1, 0), (8, 0), (0, 6), (0, -1), (True, 1), (1, 2.0)):
            with self.assertRaises(IndexError):
                plan.at(i, j)


if __name__ == '__main__':
    unittest.main()
