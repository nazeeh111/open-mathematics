"""Replay exact and partial decisions from the interval matching argument."""
from dataclasses import asdict, replace
import json
from math import gcd
import unittest
from unittest.mock import patch

from audit_packets import direct
from audit_turns import check
from classify import classify
from cyclic import verify_grids
from effective import decide
from packet_bounds import Plan, bounds, edge_grids, four_grids, level_grids, verify
from packet_cost import Demand, Packets, _hull, _progression


class SampleTests(unittest.TestCase):
    def test_four(self):
        for W, H, a, b, n in ((118, 97, 11, 15, 68), (910, 691, 11, 114, 500),
                              (442318, 691, 11, 114, 243732)):
            g = four_grids(W, H, a, b)
            self.assertTrue(verify_grids(W, H, a, b, n, g))
            self.assertEqual(sum(x.columns*x.rows for x in g), n)
            self.assertEqual(classify(W, H, a, b, n+1).result, "NO")
            self.assertTrue(decide(W, H, a, b, n))
            self.assertFalse(decide(W, H, a, b, n+1))
            args = 17*H+12, 17*W+16, 17*b, 17*a
            check(*args, n, four_grids(*args))
        self.assertIsNone(four_grids(119, 97, 11, 15))

    def test_any_width(self):
        for W, H, a, b, n in ((32, 34, 5, 8, 26), (1139, 271, 14, 67, 328),
                              (4810, 1854, 11, 370, 2190)):
            g = edge_grids(W, H, a, b)
            self.assertTrue(verify_grids(W, H, a, b, n, g))
            self.assertEqual(sum(x.columns*x.rows for x in g), n)
            self.assertEqual(classify(W, H, a, b, n+1).result, "NO")
            self.assertTrue(decide(W, H, a, b, n))
            self.assertFalse(decide(W, H, a, b, n+1))
        self.assertIsNone(edge_grids(10, 7, 3, 4))

    def test_whole_at_wall(self):
        # z=beta=3 for b=7. The extra column advances every band.
        for q in (1, 6, 26):
            W, H, a, b = 7*q, 31, 5, 7
            gs = edge_grids(W, H, a, b)
            self.assertEqual(len(gs), 2 if q == 1 else 3)
            check(W, H, a, b, q*2+3*(W//5)+1, gs)

    def test_intersection(self):
        W, H, a, b = 233731, 503, 8, 83
        maximum, p = bounds(W, H, a, b)
        self.assertEqual(maximum, 177058)
        self.assertEqual(p.packets, Packets(3, 3, 1))
        self.assertTrue(verify(W, H, a, b, maximum, p))
        gs = list(p.grids())
        self.assertTrue(verify_grids(W, H, a, b, maximum, gs))
        self.assertEqual(len(gs), 158)
        self.assertEqual(classify(W, H, a, b, maximum).result, "YES")
        self.assertFalse(decide(W, H, a, b, maximum+1))
        trans = 11*H+7, 11*W+1, 11*b, 11*a
        _, pt = bounds(*trans)
        self.assertTrue(pt.transpose)
        check(*trans, maximum, list(pt.grids()))

    def test_large_layouts(self):
        for data, expected in (
            ((887206, 1474, 10, 163), Packets(7, 7, 7)),
            ((185139211, 26129, 71, 1857), Packets(7, 0, 0, 3)),
            ((59039922, 23276, 25, 1056), Packets(17, 0, 0, 3)),
            ((612871245, 168931, 51, 4120), Packets(37, 37, 37, 0, 2)),
            ((566724, 1052, 9, 131), Packets(6))
        ):
            n, p = bounds(*data)
            self.assertEqual(p.packets, expected)
            check(*data, n, list(p.grids()))

    def test_unavailable_last_tile(self):
        for data, n in (
            ((1535058, 1523, 17, 217), 633746),
            ((725500, 1337, 9, 148), 728222),
            ((13960068, 10515, 19, 618), 12501286),
            ((442318, 691, 11, 114), 243732)
        ):
            upper, p = bounds(*data)
            self.assertEqual((upper, p.count), (n, n))
            check(*data, n, list(p.grids()))
            self.assertFalse(verify(*data, n+1, p))

    def test_limits(self):
        data = 144718751, 47745, 43, 1988
        hi, p = bounds(*data)
        self.assertEqual((hi, p.count), (80829123, 80829122))
        self.assertTrue(verify(*data, hi-1, p))
        self.assertFalse(verify(*data, hi, p))
        self.assertIsNone(bounds(8*114-2, 691, 11, 114)[1])
        self.assertEqual(bounds(18, 17, 3, 8), (None, None))

    def test_view(self):
        args = 233731, 503, 8, 83
        n, p = bounds(*args)
        for bad in (None, replace(p, extra=True), replace(p, e=p.e+1),
                    replace(p, transpose=0), replace(p, beta=4),
                    replace(p, packets=Packets(3, 3, 2)),
                    replace(p, packets=Packets(3, 3, True)),
                    replace(p, packets=Packets(3, 3, 1, 0, False)),
                    replace(p, packets=0)):
            self.assertFalse(verify(*args, n, bad))
        for idx in ((p.moves+1, 0, 0), (p.moves, 3, 0), (0, 3, 5),
                    (0, 0, 1), (-1, 0, 0), (False, 0, 0)):
            with self.assertRaises(IndexError):
                p.grid_at(*idx)
        self.assertIsNone(p.grid_at(p.moves, 0, 0))
        with self.assertRaises(ValueError):
            verify(*args, False, p)

    def test_progressions(self):
        for a in range(4, 15):
            for b in range(1, a):
                if gcd(a, b) > 1:
                    continue
                for n in range(1, a):
                    t = min(i*b % a for i in range(1, n+1))
                    hi = min(a-1, 2*t-1)
                    z, step, last = _progression(a, b, n, t, hi)
                    self.assertEqual([z+i*step for i in range(last+1)],
                                     [i for i in range(1, n+1) if i*b % a <= hi])

    def test_hull(self):
        for m in range(2, 24):
            for p in range(1, m):
                n, q = m+3, m//2
                s = set(_hull(n, -p, q, m))
                for sign in (-1, 1):
                    h = []
                    for x in range(n+1):
                        y = sign*((q-p*x)//m)
                        while len(h) >= 2:
                            (a, b), (i, j) = h[-2:]
                            if (i-a)*(y-b) > (x-a)*(j-b):
                                break
                            h.pop()
                        h.append((x, y))
                    self.assertTrue({x for x, y in h} <= s)

    def test_hull_with_choice_of_intersection(self):
        for a, b, B, r, D, k, e in ((71, 11, 13, 37, 25, 2, 9),
                                   (25, 6, 21, 22, 18, 2, 5),
                                   (43, 28, 20, 22, -40, 1, 13)):
            d = Demand(a, b, B, k, r, D, e)
            for z in range(B):
                for w in range(z+1):
                    p = d._fixed(z, w, e)
                    self.assertEqual(bool(p), bool(direct(d, z, w, e)))
                    if p:
                        self.assertTrue(d.accepts(p))

    def test_reviewed_signs(self):
        n, p = bounds(9682949, 1602, 100, 401)
        self.assertEqual((n, p.sign, p.count), (386835, -1, 386835))
        self.assertEqual(bounds(4123, 1523, 17, 217), (1701, None))
        for args in ((32570423, 20071, 26, 1003, 25067909),
                     (450081, 701, 11, 116, 247261),
                     (69640, 127, 7, 23, 54933)):
            W, H, a, b, n = args
            high, p = bounds(W, H, a, b)
            self.assertEqual(high, n)
            check(*args, list(p.grids()))
            self.assertEqual(classify(W, H, a, b, n+1).result, "NO")
        # Below the uniform long-side threshold a packing can be absent
        # from the output even though the upper bound still applies.
        self.assertIsNone(bounds(118, 97, 11, 15)[1])

    def test_reviewed_prices(self):
        d = Demand(163, 7569, 23, 2, 132, 83, 22)
        self.assertEqual(d.search(), (Packets(7, 7, 7, 2), True))
        self.assertEqual(direct(d, 7, 7, 22), Packets(7, 7, 7, 2))
        q = Demand(119, 4616, 19, 25, 57, -112, 19)
        self.assertEqual(q._fixed(14, 14, 19), Packets(14, 14, 10, 1))
        self.assertEqual(direct(q, 14, 14, 19), Packets(14, 14, 10, 1))
        for h in (9, 11):
            self.assertFalse(q.accepts(Packets(14, 14, h, 1)))
        self.assertEqual(Demand(15, 184, 6, 1, 8, 0, 3).search(), (None, True))

    def test_reviewed_endpoints(self):
        data = 48, 26, 5, 8
        gs = edge_grids(*data)
        check(*data, 31, gs)
        self.assertEqual(len(gs), 3)

        def one(w, h):
            return max(w//5 * (h//8), w//8 * (h//5))

        two = max([one(x, 26)+one(48-x, 26) for x in range(49)] +
                  [one(48, y)+one(48, 26-y) for y in range(27)])
        self.assertEqual(two, 30)
        args = 4337386, 2993, 16, 297
        n, p = bounds(*args)
        self.assertEqual(n, 2731859)
        altered = replace(p, packets=Packets(2, 2, 2, 1))
        check(*args, n, list(altered.grids()))

    def test_strict_fields(self):
        d = Demand(8, 83, 5, 1, 3, 3, 2)
        self.assertTrue(d.accepts(Packets(3, 3, 1)))
        for bad in (Packets(3, 3, 0), Packets(6), Packets(3, 3, 1, -1),
                    Packets(3, 3, True), Packets(3, 3, 1, 0, 3), None):
            self.assertFalse(d.accepts(bad))
        args = 233731, 503, 8, 83
        n, p = bounds(*args)
        for t in ("W", "grid_at", "whole", "extra_attr"):
            data = json.loads(json.dumps(asdict(p)))
            data["packets"] = Packets(**data["packets"])
            q = Plan(**data)
            self.assertTrue(verify(*args, n, q))
            if t == "W":
                del vars(q)[t]
            elif t == "whole":
                del vars(q.packets)[t]
            else:
                vars(q)[t] = None
            self.assertFalse(verify(*args, n, q))

    def test_more_windows(self):
        for W, H, a, b, n, fn in ((627, 303, 29, 35, 186, four_grids),
                                   (120523, 38026, 71, 1651, 39096, level_grids),
                                   (2930694, 240, 11, 37, 1728172, four_grids)):
            data = W, H, a, b
            check(*data, n, fn(*data))
            self.assertEqual(bounds(*data)[0], n)
            for args in (data, (5*H+1, 5*W+3, 5*b, 5*a)):
                check(*args, n, fn(*args))
                self.assertEqual(classify(*args, n+1).result, "NO")
                self.assertEqual(classify(*args, n).result, "YES")
                self.assertTrue(decide(*args, n))
                self.assertFalse(decide(*args, n+1))
        self.assertEqual(bounds(101260, 37860, 57, 1511)[0], 44511)
        self.assertTrue(Demand(57, 1511, 24, 2, 28, 23, 11).separated_arcs())

    def test_window_boundaries(self):
        # The positive row is excluded but a negative row attains the tie.
        data = 403266, 50, 7, 9
        W, H, a, b = data
        B = H*pow(b, -1, a) % a
        k = (H-B*b)//a-b//a
        self.assertTrue(Demand(a, b, B, k, W % a, W % b,
                               (B*W+W % b) % a).separated_arcs())
        hi, plan = bounds(*data)
        self.assertEqual((hi, plan.sign), (320052, -1))
        check(*data, hi, list(plan.grids()))
        # Raising k to the exact threshold kt=a-h*lambda permits one more.
        data = 2930694, 251, 11, 37
        self.assertIsNone(four_grids(*data))
        hi, plan = bounds(*data)
        self.assertEqual((hi, plan.count), (1807381, 1807381))
        check(*data, hi, list(plan.grids()))

    def test_large_windows(self):
        for power in (32, 128, 512, 1024, 2048):
            g = 2**power
            for h in (2, g):
                p = h*g+1
                lam = p+1
                for z, fn in ((2*h-1, four_grids), (2*h, level_grids)):
                    a = z*lam-1
                    b = a+lam
                    B = g*z+2
                    Q = h+(a+1)//2 if z % 2 else h+a
                    W = Q*b-(lam//2 if z % 2 else 0)
                    H = 2*a+B*b
                    n = 2*Q+B*(W//a)+p-1
                    args = 3*H+2, 3*W+1, 3*b, 3*a
                    gs = fn(*args)
                    self.assertTrue(verify_grids(*args, n, gs))
                    check(*args, n, gs)

    def test_binary(self):
        t = 2**1200+1
        a = 4*t+1
        beta = a-2
        b = 2*beta*a+2*t
        W, H = (500*a**4+t)*b, beta*b+(2*beta+1)*a
        with patch.object(Plan, "grid_at", side_effect=AssertionError), \
             patch.object(Plan, "grids", side_effect=AssertionError):
            n, p = bounds(W, H, a, b)
            self.assertTrue(verify(W, H, a, b, n, p))
            self.assertEqual(p.packets, Packets(whole=t))
            self.assertEqual(n, (W*H-b*t)//(a*b))
        for idx in ((0, 1, beta), (1, beta+2, 2), (p.moves, 0, 0)):
            g = p.grid_at(*idx)
            if g:
                self.assertTrue(verify_grids(W, H, a, b, 1, [g]))


if __name__ == "__main__":
    unittest.main()
