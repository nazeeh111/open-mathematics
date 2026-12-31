"""Regression tests for the order word, omitted targets and signed digit search."""
from collections import Counter
from itertools import product
from random import Random
from unittest import TestCase, main

from diagonal_packets import Board, Packet
from run_examples import dense, layout, pattern
from run_packets import (read, verify, rectangle, select, encode, find_suffix,
                         _Pattern, _targets)
from small_rows import Equations
from verify_61 import member, word


class TestRunPackets(TestCase):
    def test_constant_word(self):
        for k in (2,3,13,2**90+71,2**4096+1):
            W,H,a,b,n = member(k)
            board = Board(W,H,a,b)
            bits = encode(W,H,a,b,[rectangle(board,Packet(0,0,1,1,2*k+1))])
            self.assertEqual(bits,word())
            self.assertEqual(find_suffix(W,H,a,b,bits[:50]),bits[50:])
            self.assertEqual(read(W,H,a,b,n,bits).tile(n-1),(W-b,H-a,b,a))
            self.assertFalse(verify(W,H,a,b,n+1,bits))
            self.assertFalse(verify(W-1,H,a,b,n,bits))
        for v in (None,False,123,[],word()+"0","2"+word(),"1"*2000):
            self.assertFalse(verify(*member(2),v))
        for i in range(61):
            self.assertFalse(verify(*member(2),word()[:i]))
        for bad in (0,-1,True,1.0):
            self.assertFalse(verify(*member(2)[:4],bad,word()))

    def test_missing_center(self):
        spec = member(2)
        board = Board(*spec[:4])
        boxes = [Packet(3*x,4*y,1,1) for y,x in enumerate([1,4,2,0,3])]
        marks = select(board,boxes)
        self.assertEqual(len(marks),4)
        self.assertEqual(Counter(_targets(board,marks)),Counter(boxes))
        bits = encode(*spec[:4],marks)
        self.assertEqual(len(bits),271)
        p = _Pattern(*spec[:4],bits)
        self.assertTrue(verify(*spec,bits[:p.end]+find_suffix(*spec[:4],bits[:p.end])))
        pos = read(*spec,bits)
        cells = set()
        for i in range(300):
            x,y,u,v = pos.tile(i)
            cells.update((a,b) for a in range(x,x+u) for b in range(y,y+v))
        self.assertEqual(len(cells),300*63)
        self.assertEqual([(x,y) for x in range(136) for y in range(139) if (x,y) not in cells],
                         [(27,83),(54,27),(81,111),(108,55)])

    def test_both_signs_and_scaling(self):
        for sg,flags in product([-1,1],range(4)):
            P,boxes = layout(pattern(3,4),sg)
            W,H = (P.H,P.W) if flags&2 else (P.W,P.H)
            a,b = (P.b,P.a) if flags&1 else (P.a,P.b)
            dims = 3*W+1,3*H+2,3*a,3*b
            marks = select(P,boxes)
            data = encode(*dims,marks,flags)
            reader = read(*dims,P.N,data)
            for i in (0,P.N//2,P.N-1):
                x,y,u,v = reader.tile(i)
                self.assertIn((u,v),((3*a,3*b),(3*b,3*a)))
                self.assertTrue(0<=x<=3*W-u and 0<=y<=3*H-v)
            with self.assertRaises(IndexError):
                reader.tile(P.N)

    def test_quadratic(self):
        for r,s in [(3,3),(5,5),(6,7)]:
            for sg in (1,-1):
                P,boxes = dense(r,s,sg)
                marks = select(P,boxes)
                self.assertEqual(len(marks),6*(r+s))
                self.assertEqual(len(boxes)-len(marks),(r-2)*(s-2)+(r-1)*(s-1)-4)
                self.assertEqual(Counter(_targets(P,marks)),Counter(boxes))
                word = encode(P.W,P.H,P.a,P.b,marks)
                self.assertTrue(verify(P.W,P.H,P.a,P.b,P.N,word))

    def test_arithmetic(self):
        rng = Random(55)
        for _ in range(480):
            n,b = rng.randrange(1,6),rng.randrange(3)
            A = Equations(n)
            for _ in range(rng.randrange(0,7)):
                terms = [(j,rng.choice((-1,1))) for j in
                         rng.sample(range(n),rng.randrange(min(n,3)+1))]
                A.equal(rng.randrange(-5,8),*terms)
            z = next((v for v in product(range(1<<b),repeat=n) if A.valid(v)),None)
            self.assertEqual(A.least(b),z)
            if z is not None:
                bits = A.describe(z)
                if bits is not None:
                    self.assertEqual(A.restore(bits),z)
        A = Equations(3)
        q = 2**4095+17
        A.equal(-q,(0,-1),(1,-1))
        A.equal(2*q,(1,1),(2,1))
        self.assertIsNone(A.describe((q//2,q-q//2,q+q//2)))
        z = A.least(4097)
        self.assertEqual(z,(0,q,q))
        self.assertEqual(A.restore(A.describe(z)),z)


if __name__=="__main__":
    main()
