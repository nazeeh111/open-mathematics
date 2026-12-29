"""Pure Python tests for shifted_walls.py. No external modules or files."""
from dataclasses import replace
from functools import lru_cache
from itertools import product
import unittest

from shifted_walls import Grid, OneUnit, Plan, bounds, excluded, verify


def arguments(record):
    a, b, W, H = record.a, record.b, record.W, record.H
    if record.transpose:
        W, H = H, W
    return W, H, a, b


def replay(test, shape, plan, tiles=False):
    """Check disjoint grids directly without using the constructor's count."""
    W, H, a, b = shape
    active = []
    boxes = []
    total = 0
    cells = set() if tiles else None
    for i in range(plan.groups):
        g = plan.grid_at(i)
        test.assertIn((g.w, g.h), ((a, b), (b, a)))
        test.assertTrue(g.rows > 0 and g.columns > 0)
        right, end = g.x+g.columns*g.w, g.y+g.rows*g.h
        test.assertTrue(0 <= g.x < right <= W and 0 <= g.y < end <= H)
        boxes.append((g.x, right, g.y, end))
        total += g.columns*g.rows
        if tiles:
            for u in range(g.columns):
                for v in range(g.rows):
                    cells.add((g.x+g.w*u, g.y+g.h*v, g.w, g.h))
    for x, right, y, end in sorted(boxes):
        active = [(r, u, v) for r, u, v in active if r > x]
        test.assertTrue(all(v <= y or end <= u for r, u, v in active))
        active.append((right, y, end))
    test.assertEqual(total, plan.count)
    if tiles:
        test.assertEqual(len(cells), total)
        for i in range(total):
            g = plan.tile_at(i)
            test.assertEqual((g.rows, g.columns), (1, 1))
            cells.remove((g.x, g.y, g.w, g.h))
        test.assertFalse(cells)


def exact_by_first_cell(W, H, a, b, n):
    """Independent small check by the first uncovered cell with a waste budget."""
    W, H = sorted((W, H))
    masks = [(c, r, sum(((1 << c)-1) << (W*j) for j in range(r)))
             for c, r in ((a, b), (b, a))]
    board = W*H

    @lru_cache(maxsize=50000)
    def go(i, used, waste):
        # All cells before i have already been assigned or left empty.
        while used & 1:
            i += 1
            used >>= 1
        if i == board:
            return waste == 0
        for c, r, mask in masks:
            if i%W+c <= W and i//W+r <= H and not used & mask:
                if go(i+1, (used | mask) >> 1, waste):
                    return True
        return bool(waste and go(i+1, used >> 1, waste-1))

    return go(0, 0, W*H-a*b*n)


class ShiftedWallTests(unittest.TestCase):
    def test_integer_periods_and_introductory_examples(self):
        # These walls would give K=6/5, despite both being integers.
        self.assertEqual(bounds(97, 97, 5, 16), (None, None))
        for shape, n in (((176, 601, 6, 25), 704), ((176, 751, 6, 25), 881),
                         ((134, 571, 6, 19), 670), ((97, 321, 5, 16), 389),
                         ((50, 106, 6, 7), 126)):
            cap, plan = bounds(*shape)
            self.assertEqual((cap, plan.count), (n, n))
            replay(self, shape, plan, tiles=True)

    def test_one_unit(self):
        for a in (5, 6, 8, 9, 12, 17, 31):
            for d, k in product((1, a-3, a-2, a+1), (1, a-2, a-1, a+2)):
                f = OneUnit(a, d, k)
                shape = arguments(f)
                n = k*f.W+1
                self.assertEqual(f.W*f.H-n*a*f.b, f.b+1)
                cap, p = bounds(*shape)
                self.assertEqual(p, f)
                self.assertEqual(cap, n-int(k < a-1 or d < a-2))
                self.assertEqual(excluded(*shape, n), k < a-1)
                self.assertTrue(verify(*shape, cap, p))
                self.assertFalse(verify(*shape, cap+1, p))
                self.assertFalse(verify(*shape, cap, replace(f, d=d+1)))
                if a <= 6:
                    replay(self, shape, p, tiles=True)
        for a, d, k in ((5, 3, 4), (6, 5, 7), (8, 6, 7), (9, 10, 8)):
            f = OneUnit(a, d, k, True)
            replay(self, arguments(f), f, tiles=True)
        a = (1 << 250)+1
        for d, k in ((a-2, a-1), (a+1, a+3), (a-3, a)):
            f = OneUnit(a, d, k)
            self.assertTrue(verify(*arguments(f), f.count, f))
            for getter, n in ((f.tile_at, f.count), (f.grid_at, f.groups)):
                for z in (0, 1, n//2, n-2, n-1):
                    g = getter(z)
                    self.assertTrue(0 <= g.x < g.x+g.columns*g.w <= f.W)
                    self.assertTrue(0 <= g.y < g.y+g.rows*g.h <= f.H)

    def test_numerical_examples(self):
        rows = [
            (300, 668, 11, 23, 791, 792),
            (300, 921, 11, 23, 1092, 1092),
            (1026, 2134, 20, 41, 2669, 2670),
            (1026, 2954, 20, 41, 3696, 3696),
            (1587, 5357, 31, 63, 4352, 4353),
            (1587, 7310, 31, 63, 5940, 5940),
        ]
        for W, H, a, b, optimum, area in rows:
            for shape in ((W, H, a, b), (H, W, a, b)):
                cap, plan = bounds(*shape)
                self.assertEqual((cap, plan.count), (optimum, optimum))
                self.assertEqual((W*H)//(a*b), area)
                self.assertEqual(excluded(*shape, area), area > optimum)
                replay(self, shape, plan, tiles=True)

    def test_arithmetic_and_geometry(self):
        for h, y in product(range(2, 6), range(1, 4)):
            for ell in (h*y, h*y+1, 2*h*y):
                threshold = (y-1)*ell*(h-1)+y-2
                for x, d, k in product(
                        sorted({1, 2, max(1, threshold-1), max(1, threshold)}),
                        sorted({1, h-1, h+2}), sorted({1, h-1, h, h+1})):
                    f = Plan(h, ell, x, y, d, k)
                    W, H, a, b = shape = arguments(f)
                    self.assertEqual((W%b, H%b), (x, y))
                    N, waste = divmod(W*H, a*b)
                    self.assertEqual(waste, y*(b+x))
                    self.assertEqual(N, f.area_bound)
                    short_bar = min((W%a)*(H%a), (-W%a)*(-H%a))
                    self.assertEqual(short_bar, y*((h-1)*a+x+1))
                    self.assertEqual(short_bar <= waste, d >= h-1)
                    self.assertEqual(excluded(*shape, N), k < h)
                    self.assertFalse(excluded(*shape, N-1))
                    top, plan = bounds(*shape)
                    self.assertIn(top-plan.count, (0, 1))
                    if k >= h:
                        self.assertEqual((top, plan.count), (N-int(d < h-1),)*2)
                    else:
                        # Independent computation by shrinking the lengths and
                        # appending actual full strips to the changed pallet.
                        z = min(x, y)
                        c, D = a-z, d*(a-z)+1
                        Q, R = W//b, H//b
                        W2, H2 = (Q+x-z)*D, (R+y-z)*D
                        extra = d*(R*(x-z)+Q*(y-z))
                        high, free = divmod(W2*H2, c*D)
                        self.assertEqual(free % D, 0)
                        self.assertIn(high-extra-top, (0, 1))
                        self.assertIn(high-extra-plan.count, (0, 1))
                        self.assertLess(top, N)
                        if k == 1 or x == y or (x <= y and k*x % h == 0):
                            self.assertEqual(top, plan.count)
                    self.assertTrue(N-min(x, y) <= plan.count <= top)
                    if min(x, y) == 1 or a-y >= (ell+1)*(h-k)*y:
                        self.assertEqual(plan.count, top)
                        if k < h:
                            self.assertEqual(top, N-1)
                    self.assertTrue(verify(*shape, plan.count, plan))
                    self.assertFalse(verify(*shape, plan.count+1, plan))
                    if plan.attained or plan.groups < 50:
                        replay(self, shape, plan)

    def test_frame_and_staggered_regions(self):
        # Each case requires the marked horizontal blocks of the frame.
        for h, ell, x, y, d, k in ((2, 4, 3, 2, 1, 1), (2, 4, 3, 2, 4, 1),
                                   (3, 6, 3, 2, 1, 2), (4, 8, 5, 2, 2, 2),
                                   (4, 12, 2, 3, 1, 3)):
            for flip in (False, True):
                f = Plan(h, ell, x, y, d, k, flip)
                shape = arguments(f)
                W, H, a, b = shape
                original = 7*W+1, 7*H+6, 7*b, 7*a
                cap, plan = bounds(*original)
                self.assertEqual(f, plan)
                self.assertEqual(plan.groups, 3*(k-1)+4+(a-y)*(ell+1))
                self.assertEqual(cap, plan.count)
                self.assertEqual(cap, W*H//(a*b)-1)
                self.assertTrue(verify(*original, cap, plan))
                self.assertFalse(verify(*original, cap+1, plan))
                replay(self, shape, plan, tiles=True)
        top, p = bounds(172, 236, 12, 13)
        self.assertEqual((p.count, top, p.area_bound), (259, 259, 260))
        expected = {(0, 0, 13, 12, 4, 9), (52, 0, 12, 13, 4, 8),
                    (61, 104, 13, 12, 3, 11), (100, 0, 12, 13, 6, 18)}
        self.assertEqual({tuple(vars(p.grid_at(i)).values()) for i in range(50, 54)},
                         expected)

    def test_frame_with_loss_two(self):
        # Here e=19 < m=28. The row array fits 40668 tiles. The frame
        # attains 40669 with m'=15-2, including one earlier region.
        for flip, walls in ((False, (14655, 35745)), (True, (35745, 14655))):
            shape = *walls, 80, 161
            upper, plan = bounds(*shape)
            self.assertEqual(plan, Plan(5, 15, 4, 3, 2, 2, flip))
            self.assertEqual((plan.area_bound, upper, plan.count), (40671, 40669, 40669))
            self.assertTrue(verify(*shape, 40669, plan))
            self.assertFalse(verify(*shape, 40670, plan))
            # The first shifted strip takes 31 rows from the cap.
            self.assertEqual(plan.groups, 1239)
            strip = Grid(12400, 0, 161, 80, 145, 31)
            cap = Grid(12397, 7055, 161, 80, 145, 95)
            self.assertEqual(plan.grid_at(1234), strip if flip else strip.swap())
            self.assertEqual(plan.grid_at(1238), cap if flip else cap.swap())
            replay(self, shape, plan, tiles=True)

    def test_reduced_waste_and_open_counts(self):
        for W, H, a, b, lo, hi in (
                (158, 194, 11, 12, 230, 230),   # height exclusion only
                (1520, 3628, 36, 37, 4138, 4138),  # color exclusion only
                (682, 1190, 26, 27, 1154, 1154),   # zero reduced waste
                (552, 750, 21, 22, 894, 894),   # direct array at a loss of two
                (1225, 2775, 32, 33, 3217, 3218),
                (1149, 2421, 30, 31, 2989, 2990)):
            shape = W, H, a, b
            cap, plan = bounds(*shape)
            self.assertEqual((plan.count, cap), (lo, hi))
            self.assertTrue(verify(*shape, lo, plan))
            self.assertFalse(verify(*shape, lo+1, plan))
            self.assertFalse(excluded(*shape, lo+1))
            replay(self, shape, plan, tiles=True)

    def test_huge_frame_boundaries(self):
        h = 1 << 300
        ell, k, x, y, d = 2*h, h-1, 3, 2, h+1
        f = Plan(h, ell, x, y, d, k)
        shape = arguments(f)
        top, plan = bounds(*shape)
        self.assertEqual(f, plan)
        self.assertEqual(top, f.area_bound-1)
        self.assertEqual(plan.count, top)
        self.assertTrue(verify(*shape, top, plan))
        P, Q = f.a-y, f.W//f.b
        step = P*(d*Q+1)+ell
        first = step*(k-1)
        last = first+P*(d*ell+1)
        self.assertEqual(plan.groups, 3*(k-1)+4+P*(ell+1))
        for get, bounds_ in (
                (plan.tile_at, (0, step, first, first+d*ell+1, last, top)),
                (plan.grid_at, (0, 2, 3*(k-1)-1, plan.groups-5, plan.groups))):
            for i in bounds_:
                for pos in (i-1, i, i+1):
                    if pos < 0 or pos >= bounds_[-1]:
                        with self.assertRaises(IndexError):
                            get(pos)
                        continue
                    g = get(pos)
                    self.assertTrue(0 <= g.x < g.x+g.w*g.columns <= f.W)
                    self.assertTrue(0 <= g.y < g.y+g.h*g.rows <= f.H)

    def test_loss_table(self):
        # Section 8 gives the loss from the area bound.  Include d and K
        # too large for an explicit construction.
        for d in (1, 2, 3, 4, 1 << 301):
            for k in (1, 2, 3, 4, 5, 1 << 300):
                p = Plan(4, 8, 3, 2, d, k)
                cap, plan = bounds(*arguments(p))
                if k == 1 or (k == 2 and d == 1):
                    expected = (2, 2)
                elif k == 2:
                    expected = (1, 2)
                elif k == 3 or d < 3:
                    expected = (1, 1)
                else:
                    expected = (0, 0)
                self.assertEqual((p.area_bound-cap, p.area_bound-plan.count), expected)

    def test_reader_with_unequal_steps_and_extra_periods(self):
        for h, ell, x, y, d, k in ((2, 2, 1, 1, 1, 4), (3, 6, 2, 2, 5, 4),
                                   (4, 8, 3, 2, 2, 5), (3, 7, 4, 2, 7, 3),
                                   (3, 6, 11, 2, 6, 2), (3, 4, 8, 1, 1, 5)):
            for flip in (False, True):
                plan = Plan(h, ell, x, y, d, k, flip)
                shape = arguments(plan)
                cap, pack = bounds(*shape)
                self.assertEqual(pack, plan)
                self.assertLessEqual(pack.count, cap)
                replay(self, shape, plan, tiles=True)

    def test_forced_vacancies(self):
        for f in (Plan(2, 2, 1, 1, 1, 2), Plan(3, 6, 1, 2, 2, 3),
                  Plan(3, 3, 4, 1, 3, 3), Plan(2, 4, 2, 2, 2, 5)):
            # The two extra-period grids can be placed above the staircase
            # but this might change the forced orientation count. Check it.
            W, H, a, b = arguments(f)
            row = (1 << W)-1
            free = [row]*H
            vertical = 0
            for i in range(f.count):
                g = f.tile_at(i)
                if g.h == b:
                    vertical += 1
                    self.assertLessEqual(g.y%b, f.y)
                mask = ((1 << g.w)-1) << g.x
                for j in range(g.y, g.y+g.h):
                    self.assertEqual(free[j] & mask, mask)
                    free[j] ^= mask
            self.assertEqual(vertical, f.M*f.R)
            table = [[0]*b for j in range(b)]
            for j, mask in enumerate(free):
                while mask:
                    bit = mask & -mask
                    table[(bit.bit_length()-1)%b][j%b] += 1
                    mask ^= bit
            for i, line in enumerate(table):
                for j, value in enumerate(line):
                    self.assertEqual(value, int(j < f.y)*(1+int(i < f.x)))

    def test_small_obstruction_outside_family(self):
        for shape in ((21, 6, 4, 5), (21, 26, 4, 5)):
            N = shape[0]*shape[1]//20
            self.assertEqual(bounds(*shape), (None, None))
            self.assertTrue(excluded(*shape, N))
            self.assertFalse(exact_by_first_cell(*shape, N))
            self.assertTrue(exact_by_first_cell(*shape, N-1))

    def test_huge_parameters_without_expansion(self):
        r = 1 << 250
        for x, y in ((r, 1), (1, r), (r, r), (r**4, r)):
            for d, k in product((r-1, 2*r+1), (r-1, r, r+1)):
                f = Plan(r, r*y, x, y, d, k)
                W, H, a, b = shape = arguments(f)
                top, plan = bounds(*shape)
                self.assertEqual(plan, f)
                self.assertTrue(verify(*shape, f.count, plan))
                self.assertEqual(excluded(*shape, f.area_bound), k < r)
                if x == r**4 or min(x, y) == 1:
                    self.assertEqual(top, plan.count)
                for getter, n in ((f.tile_at, f.count), (f.grid_at, f.groups)):
                    for idx in (0, 1, n//2, n-2, n-1):
                        g = getter(idx)
                        self.assertIn((g.w, g.h), ((a, b), (b, a)))
                        self.assertTrue(0 <= g.x < g.x+g.w*g.columns <= W)
                        self.assertTrue(0 <= g.y < g.y+g.h*g.rows <= H)

    def test_rejects_bad_certificates(self):
        original = 2103, 4679, 161, 77
        upper, p = bounds(*original)
        self.assertEqual(upper, 791)
        self.assertTrue(verify(*original, 791, p))
        self.assertFalse(verify(*original, 792, p))
        self.assertFalse(verify(*original, 791, object()))
        self.assertFalse(verify(2100, 4676, 77, 161, 791, replace(p, x=True)))
        self.assertFalse(verify(2100, 4676, 77, 161, 791, replace(p, transpose=0)))
        for name, value in vars(p).items():
            other = (not value) if type(value) is bool else value+1
            self.assertFalse(verify(*original, 1, replace(p, **{name: other})))
        for getter, n in ((p.grid_at, p.groups), (p.tile_at, p.count)):
            for z in (True, 1.0, -1, n):
                with self.assertRaises(IndexError):
                    getter(z)
        for bad in (False, True, 0, -1, 1.0, "5"):
            with self.assertRaises(ValueError):
                verify(*original, bad, p)
        for shape in ((1, 2, 3, 4), (300, 668, 11, 24), (301, 668, 11, 23)):
            self.assertEqual(bounds(*shape), (None, None))


if __name__ == "__main__":
    unittest.main()
