"""Deterministic local checks. Invoke using sh verify_uniform.sh --extended."""
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from random import Random
from unittest import TestCase, main

from cyclic import footprint, verify_array
from paired import _List
from panel_replay import replay, Output
import panel_replay
from unittest.mock import patch
from pumping import C, MATCHES, PANEL, classify, inverse, rounded, threshold
from pumping_program import Cuts, Program, ArrayStep
from equal_area import match, area, split_corner


def partition(originals, parts):
    """Check the rectangular indicator functions by their signed discrete derivatives."""
    delta = Counter()
    for sign, pieces in ((1, originals), (-1, parts)):
        for p in pieces:
            if p.w <= 0 or p.h <= 0:
                return False
            delta[p.parent, p.left, p.bottom] += sign
            delta[p.parent, p.left + p.w, p.bottom] -= sign
            delta[p.parent, p.left, p.bottom + p.h] -= sign
            delta[p.parent, p.left + p.w, p.bottom + p.h] += sign
    return all(c == 0 for c in delta.values())


def check_equal(first, second):
    a, b = _List(first, ()), _List(second, ())
    left, right = [], []
    for p, q in match(a, b, a.original, b.original):
        assert area(p) == area(q) > 0
        a.pop(p)
        b.pop(q)
        left.append(p)
        right.append(q)
    assert not a.items and not b.items
    assert partition(a.original, left) and partition(b.original, right)
    assert len(left) <= MATCHES and max(a.maximum, b.maximum) <= 100
    assert max(a.depth, b.depth) <= 16
    return len(left), max(a.maximum, b.maximum), max(a.depth, b.depth)


def read_grid_count(a):
    for n in (0, a.count - 1, a.count // 2):
        t = a.step(n)
        if isinstance(t, ArrayStep):
            z = t.local.array
            u = z.grid_at(z.R - 1, z.T, a.a, a.b)
            assert u.columns > 0 and u.rows > 0
            assert 0 <= u.x and u.x + u.w * u.columns <= z.width
            assert 0 <= u.y and u.y + u.h * u.rows <= z.height


def collections(t):
    """Three integral rectangles of a prescribed total area by slicing factors."""
    x, y = t
    for i in range(1, x):
        yield [(i, y), (x - i, y)]
    for i in range(1, y):
        yield [(x, i), (x, y - i)]
    yield [t]


def verify_program(s):
    assert s.k == footprint(s.W, s.H, s.a, s.b)
    assert s.count <= 180000 * s.J
    t = tuple(s.all_groups())
    assert t[0][0].before == s.first and t[-1][0].after == s.last
    assert all(x[0].after == y[0].before for x, y in zip(t, t[1:]))
    for i, source in enumerate(s.sources):
        assert partition(_List(*source).original, [pieces[i] for _, pieces in t if pieces])
    loss = lengths = prefixes = 0
    for step, pair in t:
        for move in (step, step.reflect(), step.reflect(True), step.reflect(True).reflect()):
            assert move.valid(s.a, s.b, s.state_limit, s.conjugator_limit + int(move != step))
            lengths = max(lengths, len(move.before), len(move.after))
            prefixes = max(prefixes, len(move.g))
            if isinstance(move, ArrayStep):
                z = move.local.array
                assert verify_array(move.c, move.d, s.a, s.b, z.area_covered // (s.a*s.b), z)
                assert (move.c, move.d) == (z.width, z.height)
                assert z.waste == area(pair[0])
        actual = step.local.array.waste if isinstance(step, ArrayStep) else step.c * step.d
        assert actual == (area(pair[0]) if pair else 0)
        loss += actual
    assert loss == s.k
    assert s.depth <= 16 and s.peak <= 100
    return len(t), s.peak, s.depth, lengths, prefixes


class _Boxes:
    """Append-only destination for one stream in the physical audit."""
    def __init__(self, owner, empty):
        self.owner, self.empty = owner, empty
        self.count = self.covered = 0

    def append(self, piece):
        plan = self.owner.plan
        if self.empty:
            x,y,w,h = piece
        else:
            assert (piece.w,piece.h) in ((plan.a,plan.b),(plan.b,plan.a))
            assert piece.columns>0 and piece.rows>0
            x,y = piece.x,piece.y
            w,h = piece.w*piece.columns,piece.h*piece.rows
        assert 0 <= x < x+w <= plan.W and 0 <= y < y+h <= plan.H
        self.covered += w*h
        self.count += 1
        self.owner.account(x,y,w,h,1)

    def __len__(self):
        return self.count


class _CheckOutput(Output):
    """Exact partition test by signed corner differences of all output boxes.

    The two-dimensional prefix sum of the four corner differences recovers
    the indicator of a half-open rectangle. If the accumulated differences
    vanish, every cell has multiplicity exactly one, including the gaps.
    """
    def __init__(self, plan):
        super().__init__(plan)
        self.pending = {}
        self.grids, self.holes = _Boxes(self, False), _Boxes(self, True)
        self.account(0,0,plan.W,plan.H,-1)

    def account(self,x,y,w,h,weight):
        for key,sign in (((x,y),1),((x+w,y+h),1),((x+w,y),-1),((x,y+h),-1)):
            value = self.pending.get(key,0)+sign*weight
            if value:
                self.pending[key] = value
            else:
                del self.pending[key]

    def verify(self):
        assert not self.pending
        assert self.grids.covered == self.plan.W*self.plan.H - self.plan.k
        assert self.holes.covered == self.plan.k


class Audit(TestCase):
    def test_corner(self):
        count = pieces = 0
        for h in (1, 2, 4, 8, 16, 32, 64):
            for b in (4*h, 8*h):
                for x in range(1, b*h + 1):
                    for y in {1, b*h // x, max(1, b*h // x - 1)}:
                        a = _List([(x, y)], ())
                        blocks = list(split_corner(a, a.original[0], b, h))
                        self.assertLessEqual(len(blocks), 4)
                        self.assertLessEqual(sum(i for _, i in blocks), 4*h)
                        self.assertTrue(all(area(p) % i == 0 and area(p) // i <= b for p, i in blocks))
                        self.assertTrue(partition(a.original, [p for p, _ in blocks]))
                        count += 1
                        pieces += len(blocks)
        print("corner tests", count, "pieces", pieces, flush=True)

    def test_shared_ends(self):
        gen = Random(732654)
        checks = 0
        for _ in range(1200):
            data = [[(gen.randrange(1, 13), gen.randrange(1, 25)) for _ in range(gen.randrange(11))]
                    for _ in (0, 1)]
            ends = []
            for runs in data:
                values = [0]
                for repeat, step in runs:
                    for _ in range(repeat):
                        values.append(values[-1] + step)
                ends.append(values)
            ends0, ends1 = ends
            clipped = sorted(x for x in set(ends0 + ends1) if x <= min(ends0[-1], ends1[-1]))
            cuts = Cuts(data)
            self.assertEqual(cuts.count, len(clipped) - 1)
            self.assertEqual([cuts.select(i) for i in range(len(clipped))], clipped)
            checks += len(clipped)
        print("rank selections", checks, flush=True)

    def test_collections(self):
        gen = Random(34781)
        count = total = maximum = peak = depth = 0

        def run(a, b):
            nonlocal count, total, maximum, peak, depth
            k, p, d = check_equal(a, b)
            count += 1
            total += k
            maximum = max(maximum, k)
            peak = max(peak, p)
            depth = max(depth, d)

        small = {}
        for length in (1, 2, 3):
            for rs in combinations_with_replacement([(i, j) for i in range(1, 6)
                                                       for j in range(1, 6)], length):
                n = sum(x*y for x, y in rs)
                small.setdefault(n, []).append(rs)
        for rs in small.values():
            for _ in range(50):
                run(gen.choice(rs), gen.choice(rs))

        for bits in (20, 80, 170, 250, 600, 1500):
            for _ in range(240):
                x = gen.getrandbits(bits) | 1
                y = gen.getrandbits(bits) | 1
                x, y = max(5, x), max(5, y)
                first = [(x-3, y-1), (x-3, 1), (3, y)]
                u, v = gen.randrange(1, x), gen.randrange(1, y)
                last = [(v, x), (u, y-v), (x-u, y-v)]
                run(first, last)
                run([(1, x*y)], last)
                run(first, [(x*y, 1)])
                run([(1, x*y-1), (1, 1)], [(x*y-1, 1), (1, 1)])
        print("equal-area collections", count, "pairs", total, "maximum", maximum,
              "pending", peak, "inherited depth", depth, flush=True)

    def test_programs(self):
        gen = Random(65479)
        cases = total = peak = depth = size = prefix = maximum = 0
        for a, b in [(2, 3), (5, 7), (9, 17), (15, 16), (15, 31), (32, 49),
                     (54, 109), (65, 66), (129, 257), (255, 511), (502, 503),
                     (1024, 1025), (2051, 4103), (4094, 4095), (1999, 2000)]:
            p = a * b
            for _ in range(35):
                W, H = 101*p + gen.randrange(p), 55*p + gen.randrange(p)
                s = Program(W, H, a, b)
                k, pp, d, z, f = verify_program(s)
                cases += 1
                total += k
                peak, depth = max(peak, pp), max(depth, d)
                size, prefix, maximum = max(size, z), max(prefix, f), max(maximum, k)
        print("projected programs", cases, "nonpadding transitions", total, "max program", maximum,
              "pending", peak, "depth", depth, "state", size, "conjugator", prefix, flush=True)

    def test_uniform(self):
        checked = 0
        for a in range(2, 200):
            for b in range(a + 1, 300):
                if gcd(a, b) > 1:
                    continue
                J, N, D = inverse(a, b)
                self.assertTrue(1 <= D <= a//2 and b < 6*J*D and 2*D*N <= a*b)
                self.assertTrue((N % a == 0 and N % b == 1) or (N % b == 0 and N % a == 1))
                W, H = J*C*a*b, C*a*b
                self.assertTrue(threshold(W, H, a, b))
                self.assertFalse(threshold(W-1, H, a, b))
                self.assertTrue(classify(W, H, a, b, W*H//(a*b)))
                self.assertFalse(classify(W, H, a, b, 1+W*H//(a*b)))
                checked += 1
        print("threshold boundary cases", checked, flush=True)

    def test_large(self):
        gen = Random(1531)
        checked = scale = 0
        for bits in (40, 175, 330, 640):
            a = 2**bits - 3
            for b in (a+1, 2*a+1, 3*a-1, 2*a+2, (1 << bits) * a + 1):
                J, _, _ = inverse(a, b)
                p = a*b
                W, H = C*p*J + gen.randrange(p), C*p + gen.randrange(p)
                k = rounded(W, H, a, b)
                n = (W*H - k)//p
                self.assertTrue(classify(13*H+4, 13*W+2, 13*b, 13*a, n))
                self.assertFalse(classify(13*H+4, 13*W+2, 13*b, 13*a, n+1))
                plan = Program(max(W,H), min(W,H), a, b)
                read_grid_count(plan)
                self.assertGreaterEqual(W*H, plan.count * (PANEL*p)**2)
                for i in {0, plan.count - 1, plan.full.count, plan.count//2,
                          gen.randrange(plan.count), max(0, plan.full.count-1)}:
                    if i == plan.count:
                        continue
                    t = plan.step(i)
                    self.assertTrue(t.valid(a, b, plan.state_limit, plan.conjugator_limit))
                    if i + 1 < plan.count:
                        self.assertEqual(t.after, plan.step(i+1).before)
                    checked += 1
                scale = max(scale, plan.count.bit_length())
        print("large indexed reads", checked, "maximum schedule bits", scale, flush=True)

    @patch.object(panel_replay, "Output", _CheckOutput)
    def test_physical(self):
        gen = Random(72647)
        grids = holes = count = turned = padded = 0
        for a, b, w, h in [(2, 3, 1, 2), (3, 5, 12, 5), (8, 9, 6, 5),
                           (17, 18, 13, 7), (37, 38, 3, 7), (65, 66, 13, 11),
                           (127, 255, 133, 101)]:
            p = a * b
            for j in range(3):
                W = 2000 * PANEL * p + (w if not j else gen.randrange(p))
                H = (10 if j == 1 else 1) * PANEL * p + (h if not j else gen.randrange(p))
                s = Program(W, H, a, b)
                finite = s.finite(500)
                out = replay(finite, limit=500)
                out.verify()
                print("checked board",a,b,j,"boxes",len(out.grids),"vacancies",len(out.holes),flush=True)
                turned += int(finite.panels[1] > 1)
                count += 1
                grids += len(out.grids)
                holes += len(out.holes)
        # One actual run with all 734 positions kept.
        p = 65*66
        s = Program(2000*PANEL*p + 9, 30*PANEL*p + 13, 65, 66)
        self.assertEqual(s.count, MATCHES)
        out = replay(s, limit=MATCHES)
        out.verify()
        padded += len(out.grids)
        print("physical replays", count, "including turns", turned, "grid boxes", grids,
              "holes", holes, "one padded replay grid boxes", padded, flush=True)


if __name__ == "__main__":
    main(verbosity=2)
