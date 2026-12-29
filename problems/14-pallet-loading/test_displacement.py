"""Regression tests for the displacement bounds, upper flags and indexed plans."""
from dataclasses import replace
from math import gcd
from unittest import TestCase
from unittest.mock import patch

import displacement as disp
from audit_turns import check
from classify import classify
from cyclic import verify_grids
from inverse_stacks import Inverse
from side_three import side_three
from test_cyclic import can_place
from two import two_maximum


class DisplacementTests(TestCase):
    def exact(self, args, target):
        with patch.object(Inverse, "reader", side_effect=AssertionError), \
                patch.object(disp.Plan, "tile_at", side_effect=AssertionError):
            z = disp.bounds(*args)
            self.assertTrue(z.exact)
            self.assertEqual((z.lower, z.upper), (target, target))
            p = z.plan
            with patch.object(disp, "_passes", side_effect=AssertionError):
                self.assertTrue(disp.verify(*args, target, p))
                self.assertTrue(disp.verify(*args, 1, p))
                self.assertFalse(disp.verify(*args, target+1, p))
                for bad in (replace(p, count=p.count+1), replace(p, W=p.W-1),
                            replace(p, transpose=int(p.transpose)),
                            replace(p, transpose=not p.transpose),
                            replace(p, method="other"), replace(p, cut=p.cut+1),
                            replace(p, a=p.a+1), replace(p, H=True), object()):
                    self.assertFalse(disp.verify(*args, 1, bad))
        for i in (0, target//2, target-1):
            self.assertTrue(verify_grids(*args, 1, [p.tile_at(i)]))
        for i in (-1, target, True, 0.0):
            with self.assertRaises(IndexError):
                p.tile_at(i)
        return z

    def test_reported_optima(self):
        for W, H, a, b, n in (
                (992, 1613, 21, 32, 2380), (992, 1634, 21, 32, 2412),
                (1584, 4176, 19, 48, 7252), (899, 1479, 19, 29, 2412),
                (4233, 6690, 33, 83, 10338), (4233, 6723, 33, 83, 10390),
                (2349, 7189, 20, 81, 10423), (2349, 7209, 20, 81, 10453)):
            for args in ((W, H, a, b), (11*H+9, 11*W+6, 11*b, 11*a)):
                self.exact(args, n)

    def test_fixed_upper_is_separate(self):
        for W, H, n in ((899, 1479, 2412), (899, 1460, 2381)):
            for args in ((W, H, 19, 29), (7*H+5, 7*W+3, 203, 133)):
                z = disp.bounds(*args)
                plain = disp.bounds(*args, use_fixed=False)
                self.assertTrue(z.fixed)
                self.assertFalse(plain.fixed)
                self.assertEqual(z.plan, plain.plan)
                self.assertEqual((z.lower, z.upper, plain.upper), (n, n, n+1))
                self.assertTrue(disp.verify(*args, n, plain.plan))
                self.assertFalse(disp.verify(*args, n+1, plain.plan))
        self.assertTrue(disp.path_test(899, 1479, 19, 29))
        for H in (1478, 1480, 1498):
            z = disp.bounds(899, H, 19, 29)
            self.assertFalse(z and z.fixed)

    def test_necessary_conditions(self):
        self.assertFalse(disp.path_test(432, 528, 13, 24, visits=False))
        self.assertFalse(disp.path_test(432, 216 + 13*2**700, 13, 24))
        for args in ((4233, 6690, 33, 83), (2349, 7189, 20, 81)):
            self.assertTrue(disp.path_test(*args, visits=False))
            self.assertFalse(disp.path_test(*args))
            self.assertIsNone(disp.path_test(args[1], args[0], *args[2:]))
        # Here C0=e=2 but eta=5. The threshold is necessary only.
        before = disp.bounds(1260, 2881, 26, 35)
        at = disp.bounds(1260, 2907, 26, 35)
        self.assertEqual((before.upper, at.upper), (3988, 4025))
        self.assertEqual((before.lower, at.lower), (3987, 4023))
        self.assertFalse(at.exact)
        self.assertFalse(disp.verify(1260, 2881, 26, 35, 3988, before.plan))

    def test_positive_product_progression(self):
        for R in (0, 1, 23, 24, 25, 2**700):
            args = 432, 216+13*R, 13, 24
            n = 298+18*R
            p = self.exact(args, n).plan
            self.assertEqual(p.method, "corner rows")
            self.assertEqual(p.cut, 143)
            self.assertEqual(p.tile_at(216).x, 312)
            self.assertEqual(p.tile_at(271).y, 143)
            if R:
                self.assertEqual(p.tile_at(298).y, 216)
            if R < 30:
                check(*args, n, (p.tile_at(i) for i in range(n)))

    def test_actual_height_and_group_count(self):
        # The first case uses the actual height in the visit bound. The
        # second also needs the count by groups at delta=0.
        for args, n in (((5198, 6577, 28, 113), 10804),
                        ((28756, 70225, 63, 316), 101435)):
            z = self.exact(args, n)
            self.assertEqual(z.proof, "displacement and path bounds")
            self.assertTrue(disp.path_test(*args, visits=False))
            self.assertFalse(disp.path_test(*args))

    def test_shortened_backward_prefix(self):
        for W, H, a, b in ((54, 28, 5, 9), (143, 235, 10, 13), (290, 523, 7, 29)):
            for extra in (0, 1):
                args = W, H+a*extra, a, b
                n = W*args[1]//(a*b)
                z = self.exact(args, n)
                self.assertEqual(z.plan.method, "backward steps and rows")
                self.assertEqual(z.plan.cut, H)
                check(*args, n, (z.plan.tile_at(i) for i in range(n)))

    def test_large_backward_prefix(self):
        # A positive excess above the complementary product. The strides
        # of the backward grids need not have equal widths.
        z = 2**153
        xi = z*z+1
        a = z*z*xi+1
        b = z*(a-xi)+a
        W = (a+z*xi)*b
        cut = (z+1)*(a-z*z)*b+z
        for H in (cut, cut+a*(10*b+1)):
            args = W, H, a, b
            p = self.exact(args, W*H//(a*b)).plan
            self.assertEqual(p.method, "backward steps and rows")
            self.assertEqual(p.cut, cut)

    def test_nontrivial_integer_sections(self):
        # Neither endpoint of the first deficit interval works. One family
        # has an interior witness, the other needs the complementary product.
        for bits in (5, 151, 511):
            z = 1 << bits
            for a, b, s, t, delta, success in (
                    (6*z+1, 9*z+2, 3, 3*z+1+2*(1+z//100), 0, True),
                    (5*z, 10*z+1, 2*z, 5*z-2, -1, False)):
                visits = []
                solve = disp.feasible

                def observe(planes):
                    answer = solve(planes)
                    visits.append(answer is not None)
                    return answer

                args = (a+s)*b, (a+t)*b + delta*a, a, b
                with patch.object(disp, "feasible", side_effect=observe):
                    self.assertTrue(disp.path_test(*args))
                self.assertEqual(visits, [success])

    def test_all_layout_methods(self):
        for args, n, kind in (
                ((42, 18, 5, 6), 24, "rows"),
                ((20, 10, 3, 5), 13, "columns"),
                ((20, 13, 3, 5), 17, "corner rows"),
                ((130, 37, 7, 10), 68, "corner columns"),
                ((20, 20, 3, 5), 26, "backward steps and rows"),
                ((899, 1460, 19, 29), 2381, "period and rows"),
                ((130, 250, 9, 10), 361, "complementary steps")):
            z = self.exact(args, n)
            self.assertEqual(z.plan.method, kind)
            check(*args, n, (z.plan.tile_at(i) for i in range(n)))

    def test_other_classifier(self):
        for args, n in (((42, 18, 5, 6), 24), ((992, 1613, 21, 32), 2380),
                        ((899, 1479, 19, 29), 2412)):
            z = disp.bounds(*args)
            self.assertEqual((z.lower, z.upper), (n, n))
            for count, target in ((n, "YES"), (n+1, "NO")):
                self.assertIn(classify(*args, count).result, (target, "UNKNOWN"))

    def test_large_complementary_steps(self):
        for z in (2, 2**257):
            x = z*z+1
            a = z*z*x+1
            b = z*(a-x)
            s, t = z*x, a-z**3
            R = z*b - (z*z-1)*z
            W, H = (a+s)*b, t*b+a*R
            for extra in (0, 1, 2**301):
                args = W, H+a*extra, a, b
                n = W*args[1]//(a*b)
                p = self.exact(args, n).plan
                self.assertEqual(p.cut, H)
                rows = a-z*z
                vertical = b//z*(z+1)*rows
                hand = s*((rows*b+z)//a)
                end = z*(vertical+hand)
                for j in (0, z//2, z-1):
                    start = j*(vertical+hand)
                    for i in (start, start+vertical, start+vertical+hand-1):
                        self.assertTrue(verify_grids(*args, 1, [p.tile_at(i)]))
                self.assertEqual(p.tile_at(end).x, a*b)
                if extra:
                    self.assertEqual(p.tile_at(end+hand).y, H)

    def test_large_between(self):
        for z in (2, 2**39):
            x, t = z*(3*z+1), 3*z**3+1
            a = 9*z**3+3*z*z+3
            b = (x+1)*a + pow(z, -1, a)
            W, H = (a+z*x)*b, (z*a+t)*b
            for offset in (-1, 0):
                args = W, H+a*offset, a, b
                n = W*args[1]//(a*b)+offset
                z0 = self.exact(args, n)
                self.assertFalse(z0.fixed)
                self.assertEqual(disp.path_test(*args), offset == 0)

    def test_small_transfer(self):
        for b, states in ((8, 5), (11, 6)):
            p = disp.transfer(2*b, 3, b)
            self.assertEqual((p.T, p.start, p.states), (b, 0, states))
            self.assertEqual(p.tail_count(0), 0)
            for X in range(1, 3*b+1):
                truth = sum(g.rows*g.columns for g in side_three(2*b, X, 3, b))
                self.assertEqual(p.tail_count(X), truth)
        b = 3*(1 << 800)+2
        p = disp.transfer(2*b, 3, b)
        self.assertEqual(p.states, 3*(1 << 799)+2)
        self.assertEqual(p.tail_count(b)-p.tail_count(b-3), 3)

    def test_transfer(self):
        for b, T, states in ((81, 7209, 3609), (101, 8989, 4500)):
            p = disp.transfer(29*b, 20, b)
            self.assertEqual((p.T, p.states, p.deterministic_states), (T, states, T+1))
            self.assertEqual(p.last_failure, T-20)
            self.assertIsNone(p.tail_count(p.start-1))
            self.assertEqual(p.tail_count(T)-p.tail_count(T-20), 30)
            for X in (p.start, T-19, T, T+2**200):
                self.assertEqual(p.tail_count(X), 29*X//20)
        p = disp.transfer(1200, 19, 48)
        self.assertEqual(p.last_failure, 2429)
        self.assertIsNone(p.states)
        self.assertIsNone(p.deterministic_states)
        for M in (12, 2**75):
            h = M-2
            x = 2*M-1
            a, t = 4*M*M-8*M+1, 2*M*M-3*M-1
            b = x*a + pow(h, -1, a)
            W = (a+h*x)*b
            p = disp.transfer(W, a, b)
            T = (M*a+t)*b
            self.assertEqual(p.T, T)
            self.assertTrue(T < 2*p.states < T+a)
            self.assertEqual(p.deterministic_states, T+1)
            for X in (p.start, p.last_failure, p.T, p.T+a):
                z = disp.bounds(W, X, a, b)
                self.assertTrue(z.exact)
                self.assertEqual(p.tail_count(X), z.lower)

    def test_independent_small_optima(self):
        for a in (2, 3, 4):
            for b in range(a+1, 10):
                if gcd(a, b) != 1:
                    continue
                for s in range(1, a):
                    W = (a+s)*b
                    for t in range(a):
                        for R in range(3*b+1):
                            H = t*b + a*R
                            if H == 0:
                                continue
                            z = disp.bounds(W, H, a, b)
                            if a == 2:
                                truth = two_maximum(W, H, a, b)
                            elif a == 3:
                                truth = sum(g.rows*g.columns for g in side_three(W, H, a, b))
                            else:
                                truth = None
                            if truth is not None:
                                self.assertTrue(z.lower <= truth <= z.upper)
                            if W*H <= 128:
                                self.assertTrue(can_place(H, W, a, b, z.lower))
                                self.assertFalse(can_place(H, W, a, b, z.upper+1))

    def test_different_wall_orders(self):
        result = disp.bounds(528, 432, 13, 24)
        self.assertFalse(result.plan.transpose)
        self.assertIsNone(disp.path_test(528, 432, 13, 24))
        self.assertIs(disp.path_test(432, 528, 13, 24), False)
        self.assertEqual((result.lower, result.upper), (730, 730))
        self.assertTrue(disp.verify(528, 432, 13, 24, 730, result.plan))

    def test_domains(self):
        for args in ((3, 4, 1, 2), (12, 9, 4, 4), (3, 5, 2, 7), (20, 1, 3, 5)):
            self.assertIsNone(disp.bounds(*args))
            self.assertIsNone(disp.path_test(*args))
        self.assertIsNone(disp.transfer(4698, 40, 162))
        self.assertIsNone(disp.transfer(2350, 20, 81))
        for bad in (False, 0, -1, 1.5):
            with self.assertRaises(ValueError):
                disp.bounds(bad, 1479, 19, 29)
            with self.assertRaises(ValueError):
                disp.verify(899, 1479, 19, 29, bad, None)
        with self.assertRaises(ValueError):
            disp.bounds(899, 1479, 19, 29, use_fixed=1)
        with self.assertRaises(ValueError):
            disp.path_test(899, 1479, 19, 29, visits=1)
