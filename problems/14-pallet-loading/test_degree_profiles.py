"""Exact witnesses and edge cases for the degree-profile certificate."""
import unittest

from compare_cover import geometry
from degree_profiles import (canonical, compatible, cost, finite_witness, verify,
                             verify_short, _column_pair, _row_maximum)
import saturated_lines as sl


BASE = (
    (0, 0, 5, 11, 9, 4),
    (45, 0, 11, 5, 3, 9),
    (78, 0, 11, 5, 4, 14),
    (33, 45, 5, 11, 9, 2),
    (0, 44, 11, 5, 3, 16),
    (33, 67, 11, 5, 4, 7),
    (77, 70, 5, 11, 1, 3),
    (33, 102, 5, 11, 1, 2),
    (38, 103, 11, 5, 4, 2),
    (82, 70, 5, 11, 8, 4),
    (38, 113, 5, 11, 8, 1),
    (78, 114, 11, 5, 4, 2),
)


class DegreeProfiles(unittest.TestCase):
    def test_three_rounds(self):
        args = 32, 32, 4, 7, 35, 16
        self.assertEqual([sl.fits(*args, rounds=r) for r in range(1, 5)],
                         [True, True, False, False])
        self.assertFalse(sl.partition_fits(*args))
        self.assertIsNone(finite_witness(*args))
        self.assertEqual(sl._forced(32, 32, 4, 7, 16, 19, 0), 2)
        self.assertEqual(sl._forced(32, 32, 7, 4, 16, 19, 0), 0)
        self.assertEqual(sl._forced(32, 32, 7, 4, 16, 19, 2), 2)
        self.assertIsNone(sl._forced(32, 32, 4, 7, 16, 19, 2))
        self.assertEqual(canonical(32, 4, 7, 8, 19, 28), ((1, 1), (2, 5), (4, 2)))
        self.assertEqual(canonical(32, 4, 7, 8, 19, 29),
                         ((1, 3), (2, 2), (4, 3)))
        self.assertEqual(canonical(32, 4, 7, 8, 19, 30),
                         ((0, 1), (1, 3), (4, 4)))

    def test_profile_separation(self):
        args = 117, 92, 7, 12, 128, 80
        self.assertTrue(sl.partition_fits(*args))
        self.assertEqual([k for k in range(129) if sl.fits(*args[:-1], k, rounds=1)], [80])
        geometry(args[:4], 127, [
            (0, 0, 7, 12, 1, 7), (7, 0, 12, 7, 1, 13),
            (19, 0, 12, 7, 1, 1), (19, 7, 7, 12, 2, 7),
            (33, 0, 12, 7, 7, 8), (33, 56, 7, 12, 12, 3)])
        self.assertIsNone(finite_witness(*args))
        d = canonical(92, 12, 7, 9, 80, 22)
        e = canonical(117, 7, 12, 13, 80, 80)
        self.assertEqual(d, ((8, 7), (11, 1), (13, 1)))
        self.assertEqual(e, ((1, 3), (5, 1), (8, 9)))
        self.assertFalse(compatible(d, e))
        self.assertFalse(compatible(e, d))

    def test_two_point_endpoints(self):
        self.assertEqual(canonical(7, 5, 3, 4, 8, 0), ((2, 4),))
        self.assertEqual(canonical(7, 5, 3, 4, 3, 1), ((0, 1), (1, 3)))
        self.assertIsNone(canonical(7, 5, 3, 4, 9, 0))
        self.assertIsNone(canonical(7, 5, 3, 4, 8, 1))
        self.assertEqual(canonical(2, 1, 4, 3, 0, 6), ((0, 3),))

    def test_short_certificates(self):
        for W, H, a, b, n, k in ((122, 124, 5, 11, 275, 110),
                                (184, 34, 4, 21, 70, 52),
                                (34, 184, 21, 4, 70, 18),
                                (117, 92, 7, 12, 128, 80),
                                (37, 30, 3, 8, 46, 18),
                                (6, 7, 2, 3, 6, 6)):
            args = W, H, a, b, n, k
            proof = finite_witness(*args, short=True)
            wide = finite_witness(*args)
            self.assertEqual(proof is not None, wide is not None)
            self.assertEqual(verify_short(*args, proof), wide is not None)
            if wide:
                self.assertEqual(len(proof), 2)
                self.assertFalse(verify_short(*args, wide))
                for bad in (None, (), (True, 7), (0, 0), (-1, 1), (0, 1 << 1000)):
                    self.assertFalse(verify_short(*args, bad))

    def test_row_capacity_trade(self):
        layout = [(0, 0, 4, 21, 4, 1), (128, 13, 4, 21, 14, 1),
                  (16, 0, 21, 4, 8, 3), (16, 12, 21, 4, 5, 2),
                  (0, 22, 21, 4, 6, 3)]
        geometry((184, 34, 4, 21), 70, layout)
        self.assertEqual(sum(m*n for x, y, u, v, m, n in layout if u == 21), 52)
        pair = _column_pair(184, 34, 21, 4, 18, 52, 2)
        self.assertEqual(pair, (((3, 2), (7, 2), (8, 4)), ((3, 4), (8, 5))))
        self.assertEqual([_row_maximum(184, 21, 4, size, 52, (d,))
                          for size in (8, 9) for d in pair], [93, 92, 140, 141])
        for d, rows, c in [(pair[0], ((4, 1), (6, 2), (7, 4), (8, 1)), 93),
                           (pair[1], ((6, 4), (7, 4)), 92),
                           (pair[0], ((4, 4), (6, 2), (8, 3)), 140),
                           (pair[1], ((4, 5), (8, 4)), 141)]:
            self.assertTrue(compatible(d, rows))
            self.assertEqual(cost(184, 4, 21, rows), c)

    def test_integral_claims(self):
        args = 122, 124, 5, 11, 275, 110
        proof = finite_witness(*args)
        self.assertEqual(proof, (232, 257, 47, 58, 74, 85, 343, 368))
        self.assertTrue(verify(*args, proof))
        for invalid in (None, (), list(proof), proof[:-1], proof+(0,),
                        (False,)+proof[1:], (-1,)+proof[1:], (232.0,)+proof[1:],
                        (1 << 600,)+proof[1:], (231,)+proof[1:], (233,)+proof[1:]):
            self.assertFalse(verify(*args, invalid))
        self.assertTrue(verify(3, 3, 1, 3, 3, 3, ()))
        self.assertTrue(verify(4, 4, 2, 2, 4, 2, ()))
        self.assertFalse(verify(4, 4, 2, 2, 5, 2, ()))
        with self.assertRaises(ValueError):
            verify(4, 4, 2, 2, 5, -1, ())
        with self.assertRaises(ValueError):
            canonical(12, 5, 6, 0, 0, 0)

    def test_infinite_family(self):
        for m in (2, 3, 4, 9, 2**1024 + 1):
            W, H, n = 55*m+12, 124, 124*m+27
            grids = list(BASE)
            if m > 2:
                grids += [(122, 0, 11, 5, 5*(m-2), 16),
                          (122, 80, 5, 11, 11*(m-2), 4)]
            geometry((W, H, 5, 11), n-1, grids)
            for j in {1, m, m//2}:
                k = 25*m+5+55*j
                c0, c1 = 55*m+1+121*j, 10*m+2+25*j
                c2, c3 = 45*m+9-25*j, 209*m+46-121*j
                proof = (c0, c0+25, c1, c1+5*m+1,
                         c2, c2+11, c3, c3+11*m+3)
                self.assertTrue(verify(W, H, 5, 11, n, k, proof))
                self.assertTrue(verify(7*W+1, 7*H+3, 77, 35, n, k, proof))
                short = c1, (c2 if 5*m+1 <= 24 else c3)
                self.assertTrue(verify_short(W, H, 5, 11, n, k, short))
                if m < 10:
                    self.assertEqual(finite_witness(W, H, 5, 11, n, k), proof)

    def test_hand_tables(self):
        # Each of the two base splits has four column-row pairings per marking.
        data = [
            (110, 5, 11, (232, 257, 47, 58), (4, 10)),
            (110, 11, 5, (74, 85, 343, 368), (7, 6)),
            (165, 5, 11, (353, 378, 72, 83), (4, 13)),
            (165, 11, 5, (49, 60, 222, 247), (18, 4))]
        for k, u, v, (c, e, s, t), expected in data:
            J = 275-k if u == 5 else k
            cols = [canonical(124, u, v, 122//u+i, J, cap)
                    for i, cap in enumerate((c, e))]
            self.assertEqual([cost(124, u, v, d) for d in cols], [c, e])
            for i, cap in enumerate((s, t)):
                q = 124//v+i
                rows = canonical(122, v, u, q, J, cap)
                self.assertEqual(cost(122, v, u, rows), cap)
                slacks = []
                for profile in cols:
                    self.assertTrue(compatible(profile, rows))
                    self.assertTrue(compatible(rows, profile))
                    size = total = 0
                    for d, count in rows[:-1]:
                        size += count
                        total += count*d
                        slacks.append(total-sum(n*max(0, a-q+size)
                                                for a, n in profile))
                self.assertEqual(min(slacks), expected[i])


if __name__ == "__main__":
    unittest.main()
