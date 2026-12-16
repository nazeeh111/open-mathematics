"""Unfold small strip certificates independently and check both decisions."""
from dataclasses import replace
from functools import lru_cache
from math import gcd
from random import Random
import unittest
from unittest.mock import patch

from classify import classify
from cyclic import verify_grids
from test_cyclic import can_place, replay
from three import (ManyBands, OneBand, _many_bands, _one_band, _parts,
                   floor_hull, many_domain, optimal_strip,
                   optimum, verify_strip)


def expand(p):
    if type(p) is tuple:
        return p
    if p.slots>100:
        raise ValueError("small replays only")
    return [g for i in range(p.slots) if (g:=p.grid_at(i))]


def best_paths(a,b,r,h,k,U):
    @lru_cache(None)
    def solve(h,k):
        if not k:
            return 0 if not h else -10**9
        return max((b*j+r)//a+solve(h-j,k-1) for j in range(min(h,U)+1))
    return solve(h,k)


class StripLevels(unittest.TestCase):
    def test_floor_hull(self):
        rng = Random(316)
        for _ in range(540):
            n = rng.randint(1,50)
            p,t = rng.randint(-60,70),rng.randint(-80,90)
            k,U = rng.randint(1,8),rng.randint(0,14)
            h = rng.randint(0,k*U)
            runs = _parts(floor_hull(p,t,n,U),k,h)
            self.assertLessEqual(len(runs),3)
            self.assertEqual(sum(j*c for j,c in runs),h)
            self.assertEqual(sum(c for _,c in runs),k)
            score = sum(c*((j*p+t)//n) for j,c in runs)
            self.assertEqual(score,best_paths(n,p,t,h,k,U))
        f,g = 1,1
        for _ in range(1250):
            f,g = g,f+g
        hull = floor_hull(f,0,g,g)
        self.assertEqual(hull,((0,0),(g,f)))

    def test_signed_correction(self):
        rng = Random(1254)
        for a in range(2,10):
            for b in (a+1,2*a-1,3*a-1):
                for g in (1,a-1):
                    if g*(a-b%a)>=a:
                        continue
                    D=b//a
                    alpha=g*(D+1)
                    H=b+alpha*a
                    W=rng.randint(H,H+4*b)
                    plan=_one_band(W,H,a,b,False)
                    q,r=divmod(W,b)
                    J=lambda x:min(x//D,x//(D+1))
                    bounds=[]
                    for R in range(-2*alpha,3*alpha+1):
                        L,M=J(alpha-R),-J(-R)
                        if M<=q:
                            bounds.append(q*alpha+R+best_paths(a,b,r,q-M,L+M+1,q-M))
                    self.assertEqual(plan.count,max(bounds))
                    self.assertTrue(verify_grids(W,H,a,b,plan.count,expand(plan)))

    def test_cases(self):
        # Covers all three possibilities for beta, and a multiple representation.
        for W,H,a,b,n in ((32,26,3,11,24),(46,26,4,11,26),
                          (40,40,4,17,22),(35,27,5,12,15),(59,58,6,23,24),
                          (204,63,7,23,78),(11,7,2,3,12)):
            for A,B,u,v in ((W,H,a,b),(H,W,b,a)):
                p=optimal_strip(A,B,u,v)
                args=A,B,u,v,n
                self.assertEqual(optimum(p),n,args)
                self.assertTrue(verify_strip(*args,p))
                self.assertFalse(verify_strip(A,B,u,v,n+1,p))
                self.assertTrue(verify_strip(5*A+3,5*B+1,5*v,5*u,n,p))
                replay(self,*args,expand(p))
                self.assertEqual(classify(*args).result,"YES")
                self.assertEqual(classify(A,B,u,v,n+1).result,"NO")
        # Witness with a central vertical grid below the earlier raised group.
        p=OneBand(11,7,2,3,2,((0,1),(1,1),(0,1)))
        self.assertTrue(verify_strip(11,7,2,3,p.count,p))
        replay(self,11,7,2,3,p.count,expand(p))

    def test_exact_small(self):
        for a,b in ((1,3),(2,3),(3,4),(3,5),(4,5)):
            for H in range(2*b,min(3*b,13)):
                for W in range(H,14):
                    p=optimal_strip(W,H,a,b)
                    self.assertIsNotNone(p)
                    n=optimum(p)
                    args=W,H,a,b,n
                    replay(self,*args,expand(p))
                    self.assertFalse(can_place(W,H,a,b,n+1),args)
        self.assertEqual(optimum(optimal_strip(13,15,4,4)),9)
        self.assertEqual(optimum(optimal_strip(2,4,5,8)),0)

    def test_large(self):
        a=2**800
        b=2*a-1
        g=a//2
        H=b+2*g*a
        W=(2*g+7)*b+a+1
        p=optimal_strip(W,H,a,b)
        self.assertIsInstance(p,OneBand)
        self.assertGreater(p.slots,a)
        with patch.object(OneBand,"grid_at",side_effect=AssertionError):
            self.assertTrue(verify_strip(W,H,a,b,p.count,p))
            self.assertFalse(verify_strip(W,H,a,b,p.count+1,p))
            for t in (replace(p,T=p.T+1),replace(p,parts=((True,1),)),
                      replace(p,W=W+1),replace(p,transpose=0)):
                self.assertFalse(verify_strip(W,H,a,b,p.count,t))
        for i in (0,1,2,3,p.slots//2,p.slots-1):
            z=p.grid_at(i)
            if z:
                self.assertTrue(verify_grids(W,H,a,b,1,[z]))
        for i in (-1,p.slots,0.5,True):
            with self.assertRaises(IndexError):
                p.grid_at(i)

    def test_zero_capacity_and_reserve(self):
        # Exhausted width in the first layer must leave the next layers intact.
        p=ManyBands(488,247,23,67,0,((7,1),(0,3)))
        self.assertTrue(verify_strip(488,247,23,67,p.count,p))
        self.assertTrue(verify_grids(488,247,23,67,p.count,expand(p)))
        self.assertIsNone(p.grid_at(1))
        for bad in (replace(p,w=1),replace(p,runs=()),replace(p,runs=((7,5),)),
                    replace(p,runs=((False,4),)),replace(p,transpose=1)):
            self.assertFalse(verify_strip(488,247,23,67,1,bad))
        for i in (-1,p.slots,False):
            with self.assertRaises(IndexError):
                p.grid_at(i)

    def test_layer_budget(self):
        # Independent dynamic program: enumerate every reserve and all layer
        # choices in a small domain. This checks the hull optimization.
        rng=Random(881)
        for _ in range(180):
            a=rng.randint(2,11)
            b=rng.randint(a+1,5*a)
            if gcd(a,b)!=1:
                continue
            h=rng.randint(2,7)
            alpha=rng.randint(0,b//a)
            H=h*b+alpha*a
            W=rng.randint(H,2*H)
            q,m,D=W//b,W//a,b//a
            best=0
            for w in range(h//2+1):
                if w and (2*(b%a)<a or W%a<b%a):
                    continue
                table={0:0}
                for i in range(h+1):
                    wid=W-(i<2*w)*b
                    nxt={}
                    for X,Y in table.items():
                        for u in range(int(i==h and w>0),wid//b+1):
                            nxt[X+u]=max(nxt.get(X+u,-1),Y+(wid-u*b)//a)
                    table=nxt
                best=max(best,max(alpha*X+w*(2*D+1)+min(Y,h*m-2*w*D)
                                  for X,Y in table.items()))
            p=_many_bands(W,H,a,b,False)
            self.assertEqual(p.count,best,(W,H,a,b,p))
            self.assertTrue(verify_strip(W,H,a,b,best,p))
            self.assertTrue(verify_grids(W,H,a,b,best,expand(p)))
            if many_domain(H,a,b):
                self.assertEqual(optimum(optimal_strip(W,H,a,b)),best)

    def test_exponential_reserve(self):
        # h and the number of reserved bands grow exponentially. The
        # normalized dimensions are not bounded by a polynomial in bit size.
        h=2**530
        a=4*h+1
        b=a+2*h+1
        H=h*b
        W=(2*h)*a*b+(b%a)
        self.assertTrue(many_domain(H,a,b))
        p=optimal_strip(W,H,a,b)
        self.assertIsInstance(p,ManyBands)
        self.assertEqual(2*p.w,h)
        with patch.object(ManyBands,"grid_at",side_effect=AssertionError):
            self.assertTrue(verify_strip(W,H,a,b,p.count,p))
        for i in (0,1,2,3,p.slots//2,p.slots-1):
            z=p.grid_at(i)
            if z:
                self.assertTrue(verify_grids(W,H,a,b,1,[z]))

    def test_three_height_large(self):
        a=2**515+5
        for b in (a+1,3*a+2,2*a-1):
            self.assertEqual(gcd(a,b),1)
            for beta in range(3):
                H=beta*b+((2*b-beta*b+a-1)//a)*a
                W=2**950*b+b//2
                p=optimal_strip(W,H,a,b)
                self.assertTrue(verify_strip(W,H,a,b,optimum(p),p))
                self.assertLessEqual(len(expand(p)),11)
                self.assertTrue(verify_grids(W,H,a,b,optimum(p),expand(p)))


if __name__=="__main__":
    unittest.main()
