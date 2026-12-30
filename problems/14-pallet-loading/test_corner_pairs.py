"""Checks at the complementary pair threshold on the actual pallet inputs."""

from math import gcd
import unittest

from chain_cuts import Reader, decode, verify
from corner_pairs import board, bounds, capacity


def literal(A, B, a, b, solution):
    r = Reader.from_bits(A, B, a, b, solution.bits)
    assert r.count == solution.lower
    assert verify(A, B, a, b, r.count, solution.bits)
    assert not verify(A, B, a, b, r.count + 1, solution.bits)
    g = gcd(a, b)
    cells = set()
    for j in range(r.count):
        grid = r.tile_at(j)
        assert grid.columns == grid.rows == 1
        assert (grid.w, grid.h) in ((a,b), (b,a))
        assert 0 <= grid.x <= A-grid.w and 0 <= grid.y <= B-grid.h
        assert grid.x % g == grid.y % g == 0
        for x in range(grid.x//g, (grid.x+grid.w)//g):
            for y in range(grid.y//g, (grid.y+grid.h)//g):
                assert (x,y) not in cells
                cells.add((x,y))
    return cells


def expanded(nodes):
    """Return node counts with repetitions, without expanding a tree."""
    size = []
    for n in nodes:
        size.append(1 + sum(m.copies*size[m.child] for m in n.moves if m.child >= 0))
    return size[-1]


class PairTests(unittest.TestCase):
    def test_opening(self):
        data = 846, 1439, 13, 15
        z = bounds(*data)
        self.assertEqual(board(13, 9, 3, 6), data+(6243,))
        self.assertEqual((z.p, z.q, z.t, z.threshold), (3, 6, 9, 9))
        self.assertEqual((z.upper, z.lower), (6243, 6243))
        self.assertTrue(z.class_answer(6243))
        r = Reader.from_bits(*data, z.bits)
        self.assertEqual([p.count for p in r._parts], [1050, 3312, 6243])
        nodes, flip = decode(z.bits)
        self.assertFalse(flip)
        self.assertEqual(expanded(nodes), 4)
        expected = [(454,451,[(7,6,4)]), (532,1214,[(-28,37,2)]),
                    (846,1439,[(8,7,1),(49,-74,1)])]
        self.assertEqual([(v.width, v.height, [(m.u,m.v,m.copies) for m in v.moves])
                          for v in nodes], expected)

    def test_next_board(self):
        data = board(13,10,3,6)
        self.assertEqual(data, (755,1349,13,15,5223))
        z = bounds(*data[:4])
        self.assertFalse(z.class_answer(5223))
        self.assertTrue(z.class_answer(5222))
        self.assertEqual((z.upper,z.lower), (5222,5222))

    def test_original_units(self):
        for p,q in ((1,2),(2,1),(3,4),(4,3)):
            X,Y,a,b,n = board(7,4,p,q)
            for g,flip in ((1,False),(2,True),(2**81+1,False)):
                w,h = X*g + g-1, Y*g
                if flip:
                    w,h = h,w
                args = w,h,b*g,a*g
                z = bounds(*args)
                self.assertEqual((z.p,z.q,z.transpose), (p,q,flip))
                self.assertEqual(z.class_answer(n), (p>=3 and q>=3))
                cells = literal(*args, z)
                self.assertEqual(len(cells), z.lower*a*b)

    def test_endpoint(self):
        for p,q in ((6,6),(6,8),(42,34),(2**1024,2**1025+2)):
            t = 1 + p*q//2
            data = board(t+2,t,p,q)
            z = bounds(*data[:4])
            self.assertEqual(z.threshold, t)
            self.assertEqual(z.lower, data[-1])
            nodes,_ = decode(z.bits)
            self.assertEqual(len(nodes), 3)
            self.assertEqual(expanded(nodes), 1+min(p,q)//2+p*q//4)
            self.assertLess(len(z.bits), 15*sum(x.bit_length() for x in data))
            r = Reader.from_bits(*data[:4], z.bits)
            for j in (0, 1, r.count//2, r.count-1):
                g = r.tile_at(j)
                self.assertTrue(0<=g.x<=data[0]-g.w and 0<=g.y<=data[1]-g.h)

    def test_small_counts(self):
        for p in range(9):
            self.assertEqual(capacity(p,0), 1)
            data = board(7, 3, p, 0)
            r = bounds(*data[:4])
            self.assertIsNone(r.bits)
            self.assertFalse(r.class_answer(data[-1]))
            self.assertIsNone(r.class_answer(data[-1]-1))

    def test_zero_width_periods(self):
        for t in range(2,8):
            for q in (1,2):
                X,Y,a,b,n = board(9,t,0,q)
                for args in ((X,Y,a,b),(Y,X,b,a),(2*Y+1,2*X,2*b,2*a)):
                    z = bounds(*args)
                    self.assertEqual(z.upper,n-1)
                    self.assertEqual(z.lower,n-1)
                    self.assertFalse(z.class_answer(n))
                    self.assertTrue(z.class_answer(n-1))
                    self.assertTrue(verify(*args,n-1,z.bits))
                    self.assertFalse(verify(*args,n,z.bits))
                    if args==(X,Y,a,b) and q==1:
                        self.assertEqual(len(literal(*args,z)),(n-1)*a*b)

    def test_shape(self):
        self.assertIsNone(bounds(10,22,7,8))
        self.assertIsNone(bounds(12,5,3,5))
        self.assertIsNone(bounds(21,13,2,4))
        self.assertRaises(ValueError, board, 8,2,3,4)
        self.assertRaises(ValueError, board, 7,6,3,4)
        self.assertRaises(ValueError, board, 7,2,3,-1)
        self.assertRaises(ValueError, capacity, True,0)
        self.assertRaises(ValueError, bounds, 0,1,2,3)


if __name__ == "__main__":
    unittest.main()
