"""Exercise positive records, price guards and invalid claims."""
import unittest
from math import gcd

import repeated_blocks as b


class TestRepeatedBlocks(unittest.TestCase):
    data = 4395743, 39784, 1261, 1324, 104746
    plan = b.Plan(False, 0, 166, 21, 20, 1261, 1324)

    def test_opening(self):
        A, B, a, c, n = self.data
        self.assertEqual(b.decide(A - 1, B, a, c, n), (False, None))
        yes, code = b.decide(*self.data)
        self.assertTrue(yes)
        self.assertEqual(b.read(*self.data, code), self.plan)
        self.assertEqual(b.lookup(*self.data, code, 12345),
                         (519013, 21689, 1324, 1261))
        self.assertEqual(b.check_table(), 18011)
        self.assertEqual(len(code), 93)

    def test_size_and_type(self):
        plan = self.plan
        for bad in (plan._replace(transpose=0), plan._replace(v=True),
                    plan._replace(p=22), plan._replace(q=19), tuple(plan),
                    tuple.__new__(b.Plan, ()), object()):
            self.assertFalse(b.verify(*self.data, bad))
        code = b.write(*self.data, plan)
        for bad in (code[:-1], '0' + code, code[:-1] + 'x', code.encode(),
                    None, '1' * len(code), '0' * len(code)):
            self.assertIsNone(b.read(*self.data, bad))
        for bad in (-1, True, self.data[-1], 2.0):
            self.assertRaises(IndexError, b.lookup, *self.data, code, bad)

    def test_count_and_slack(self):
        A, B, a, c, n = self.data
        for factor in (2, 3, 128):
            W, H = factor * A, factor * B
            u, v = factor * a, factor * c
            self.assertTrue(b.decide(H + factor - 1, W, u, v, n)[0])
            self.assertEqual(b.decide(H + factor - 1, W - 1, u, v, n),
                             (False, None))
            self.assertEqual(b.decide(W, H, u, v, n + 1), (False, None))
            self.assertTrue(b.decide(W, H, u, v, n - 1)[0])
            self.assertTrue(b.decide(W + 100 * c * factor, H, u, v, n)[0])

    def test_positive_without_price(self):
        P = b.Plan(False, 8, 521, 17, 7, 600, 601)
        raw = P.width, P.height, P.a, P.b, P.count
        self.assertTrue(b.verify(*raw, P))
        self.assertIsNone(b.decide(*raw))
        bits = b.write(*raw, P)
        for i in (0, P.count // 2, P.count - 1):
            x, y, w, h = b.lookup(*raw, bits, i)
            self.assertTrue(0 <= x < x+w <= P.width)
            self.assertTrue(0 <= y < y+h <= P.height)
            self.assertEqual({w, h}, {P.a, P.b})

    def test_nonunit_slope(self):
        examples = 0
        for p, q in ((43, 41), (63, 61), (64, 61), (85, 81)):
            self.assertEqual(gcd(p, q), 1)
            for u in range(15, 41):
                a = (q * u) // (p - q) + 1
                P = b.Plan(False, 0, 5, p, q, a, a + u)
                if P.budget * P.delta * p > P.b + pow(q, -1, p) * P.delta:
                    continue
                raw = P.width, P.height, a, P.b, P.count
                self.assertTrue(b.decide(*raw)[0])
                self.assertEqual(b.decide(P.width - 1, *raw[1:]), (False, None))
                examples += 1
        self.assertGreater(examples, 10)

    def test_binary_inputs(self):
        for bad in (0, False, 1.5, -1):
            self.assertRaises(ValueError, b.decide, bad, *self.data[1:])
        self.assertIsNone(b.decide(5, 7, 1, 1, 2))
        self.assertIsNone(b.decide(23, 17, 4, 5, 7))

    def test_large_lookup(self):
        v = 1 << 1261
        f = 20 + 103 * v
        t = 166 * v * v
        u = 64 * v * v
        P = b.Plan(False, v, t, f + 1, f, f*u + 1, (f+1)*u + 1)
        raw = P.width, P.height, P.a, P.b, P.count
        self.assertEqual(P.budget, 63 * v * v)
        yes, bits = b.decide(*raw)
        self.assertTrue(yes)
        self.assertEqual(b.read(*raw, bits), P)
        self.assertEqual(b.lookup(*raw, bits, 0), (0, 0, P.a, P.b))


if __name__ == "__main__":
    unittest.main()
