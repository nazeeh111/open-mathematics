import unittest
from dataclasses import replace
from math import gcd
from random import Random
from unittest.mock import patch

from coordinated import (paired_strip, reconstruct, verify_paired, _boundary,
                         _length, _through, _progressions)
from cyclic import footprint, verify_grids
from side_three import side_three
from two import two_maximum


def check_partition(test,args,boxes,gaps):
    """Independent sweep of the rectangles, including the uncovered parts."""
    A,B,u,v=args
    g=gcd(u,v)
    W,H=A//g,B//g
    events={}
    def add(x,y,w,h):
        test.assertTrue(0<=x<x+w<=W and 0<=y<y+h<=H)
        events.setdefault(x,[]).append((1,y,y+h))
        events.setdefault(x+w,[]).append((-1,y,y+h))
    for z in boxes:
        test.assertIn((z.w,z.h),((u//g,v//g),(v//g,u//g)))
        add(z.x,z.y,z.w*z.columns,z.h*z.rows)
    for blank in gaps:
        add(*blank)
    test.assertEqual((min(events),max(events)),(0,W))
    active=set()
    for x in sorted(events):
        for entering,i,j in sorted(events[x]):
            if entering==1:
                test.assertNotIn((i,j),active)
                active.add((i,j))
            else:
                active.remove((i,j))
        y=0
        for i,j in sorted(active):
            test.assertEqual(i,y)
            y=j
        test.assertEqual(y,H if x<W else 0)


class PairedTests(unittest.TestCase):
    def test_first_moves(self):
        W = 128*3*57+11
        for H,k,n,c,d in [(211,41,81064,6,2),(189,27,72612,3,1)]:
            args=(W,H,3,19)
            t=paired_strip(*args)
            blank=t.gap(0)
            self.assertEqual((t.waste,t.count,blank.width,blank.height),(k,n,c,d))
            v=blank.after.vertical
            self.assertEqual(v.early+v.late,3+(H*pow(19,-1,3)%3))
            out,holes=reconstruct(*args)
            check_partition(self,args,out,holes)
            expected=sum(z.rows*z.columns for z in side_three(*args))
            self.assertEqual(expected,n)
            self.assertEqual(sum(x*y for _,_,x,y in holes),k)

    def test_ap(self):
        rng=Random(551909)
        many=0
        phases=set()
        for a in range(2,13):
            for _ in range(28):
                b=rng.randrange(a+1,40*a)
                if gcd(a,b)!=1:
                    continue
                p=a*b
                W,H=30*a*p+rng.randrange(p),3*p+rng.randrange(p)
                t=paired_strip(W,H,a,b)
                self.assertIsNotNone(t)
                self.assertLess(4*t.steps,17*a)
                self.assertLessEqual(7*t.steps+1,30*a)
                self.assertEqual(sum(t.gap(i).width*t.gap(i).height for i in range(t.steps)),t.waste)
                self.assertEqual(t.waste,footprint(W,H,a,b))
                for i in range(t.steps):
                    self.assertLessEqual(t.gap(i).demand(a,b),H)
                for z in t.pairs:
                    ends=sorted({x for seq in (z.horizontal,z.vertical)
                                 for r,h,u in _progressions(seq) for x in range(r+h,u+1,h)})
                    if z.width%a==0:
                        phases.add("full")
                    elif z.width>1:
                        phases.add("paired")
                    else:
                        phases.add("unit")
                    self.assertEqual(len(ends),_through(z,_length(z)))
                    self.assertEqual([_boundary(z,i+1) for i in range(len(ends))],ends)
                many+=1
        self.assertEqual(phases,{"full","paired","unit"})
        self.assertGreater(many,160)

    def test_replay(self):
        rng=Random(10173)
        for a,b in [(2,7),(3,8),(4,5),(5,14),(7,64),(9,310),(13,2**257)]:
            p=a*b
            for i in range(12):
                z=rng.randrange(p)
                H=2*p+a*(z*pow(a,-1,b)%b)+b*(z*pow(b,-1,a)%a)
                W=30*a*p+rng.randrange(p)
                if i==0:
                    W,H=30*a*p,3*p
                if i==1:
                    W=30*a*p
                if i==2:
                    H=3*p
                args=(W,H,a,b) if i%2==0 else (11*H+7,11*W+5,11*b,11*a)
                t=paired_strip(*args)
                self.assertTrue(verify_paired(*args,t.count,t))
                self.assertFalse(verify_paired(*args,t.count+1,t))
                out,holes=reconstruct(*args)
                check_partition(self,args,out,holes)
                self.assertTrue(verify_grids(*args,t.count,out))
                if a==2:
                    self.assertEqual(t.count,two_maximum(*args))
                if a==3:
                    old=side_three(*args)
                    self.assertEqual(t.count,sum(z.columns*z.rows for z in old))

    def test_rows(self):
        paths=set()
        for args,n,expected in [
                ((1078,811,2,25),17484,(2,2,161)),
                ((24242,38183,539,33),52017,(4,1,384)),
                ((63787,88706,737,44),174456,(3,2,706)),
                ((4719,2304,6,25),72483,(6,1,519)),
                ((4095,2602,11,13),74511,(4,3,457))]:
            t=paired_strip(*args)
            self.assertEqual(t.count,n)
            self.assertEqual(t.schedule,expected)
            self.assertTrue(verify_paired(*args,n,t))
            self.assertFalse(verify_paired(*args,n+1,t))
            rows,span,R=expected
            self.assertEqual(t.blocks,t.steps+rows+1)
            for i in range(1,rows):
                c=t.gap(i*span).before
                paths.add(sum(v>0 for e in (c.horizontal,c.vertical) for v in (e.early,e.late)))
            out,gaps=reconstruct(*args)
            check_partition(self,args,out,gaps)
            self.assertEqual(sum(g.w*g.columns*g.h*g.rows for g in out),n*t.a*t.b)
            with self.assertRaises(IndexError):
                t.block(t.blocks)
        self.assertIn(3,paths)

    def test_large_square(self):
        M=2**259
        a=M*M
        b=2*a+1
        p=a*b
        W=20*M*p+a
        args=(W,W,a,b)
        t=paired_strip(*args)
        rows,span,R=t.schedule
        self.assertEqual(t.steps,a)
        self.assertEqual(t.waste,a*a)
        self.assertGreaterEqual(rows,M)
        self.assertGreaterEqual(span,M//5)
        self.assertEqual(R,2*p+a)
        with patch("coordinated._step",side_effect=AssertionError("expanded a row")):
            self.assertTrue(verify_paired(*args,(W*W-a*a)//p,t))
            self.assertFalse(verify_paired(*args,t.count+1,t))
        part=[]
        for i in [0,span-1,span,t.steps-1,t.steps,t.steps+1,t.steps+rows//2,t.blocks-1]:
            g,holes=t.block(i)
            self.assertLessEqual(len(g),50)
            part.extend(g)
        self.assertTrue(verify_grids(*args,1,part))

    def test_lower_threshold(self):
        kinds=set()
        for a,b,H,w in [
                (4,7,61,0),(4,9,77,3),(4,9,77,5),(4,9,79,1),(4,11,93,7),
                (5,7,81,0),(5,8,92,8),(5,9,103,4),(5,9,103,6),
                (5,9,106,9),(5,11,129,2),(5,14,161,8)]:
            p = a*b
            W = 30*a*p+w
            for args in [(W,H,a,b),(11*H+8,11*W+2,11*b,11*a)]:
                t = paired_strip(*args)
                self.assertIsNotNone(t)
                self.assertLess(4*t.steps,17*a)
                self.assertTrue(verify_paired(*args,t.count,t))
                self.assertFalse(verify_paired(*args,t.count+1,t))
                boxes,holes = reconstruct(*args)
                check_partition(self,args,boxes,holes)
                for i in range(t.steps):
                    g = t.gap(i)
                    e,l = g.before.heights(a,b)
                    f,k = g.after.heights(a,b)
                    if g.demand(a,b)>H:
                        self.assertGreater(g.height,1)
                        blanks=t.block(i)[1]
                        self.assertEqual(len(blanks),2)
                        sign=1 if f+l+g.height==H+p else -1
                        choice=blanks[1 if sign==1 else 0][2 if t.flipped else 3]
                        self.assertIn(choice,(1,2))
                        kinds.add(sign)
        self.assertEqual(kinds,{1,-1})

    def test_split_choices(self):
        # Both signs for d=2 force the first choice.
        for args,n,levels,holes in [
                ((9003,138,5,12),20706,(40,98,98,40),
                 ((588,39,1,1),(708,98,1,1))),
                ((9762,147,5,13),22077,(102,45,35,112),
                 ((636,101,1,1),(766,35,1,1)))]:
            t=paired_strip(*args)
            g=t.gap(1)
            self.assertEqual((t.count,g.height),(n,2))
            self.assertEqual(g.before.heights(t.a,t.b)+g.after.heights(t.a,t.b),levels)
            self.assertEqual(t.block(1)[1],holes)
            check_partition(self,args,*reconstruct(*args))
        for args,j,which in [((4321,79,4,9),1,1),((4323,77,4,9),2,0)]:
            t=paired_strip(*args)
            self.assertEqual(t.block(j)[1][which][3],2)
            check_partition(self,args,*reconstruct(*args))
        args=(5287,93,4,11)
        t=paired_strip(*args)
        self.assertEqual([(t.gap(j).width,t.gap(j).height) for j in range(t.steps)],
                         [(4,1),(4,5),(1,11)])
        check_partition(self,args,*reconstruct(*args))

        # Zero b-primary width, and positive returns following
        # a negative primary which consumes all the a-primaries.
        for W,n,parts in [(4329,9499,[(3,9)]),(4334,9510,[(1,1)]*2+[(1,2)]*3+[(1,9)]*2)]:
            args=(W,79,4,9)
            t=paired_strip(*args)
            self.assertEqual(t.count,n)
            self.assertEqual([(t.gap(j).width,t.gap(j).height) for j in range(t.steps)],parts)
            check_partition(self,args,*reconstruct(*args))

    def test_adjacent_heights(self):
        from three_cells import sharp_maximum, sharp_grids
        for args in [(49512,124,5,11),(1367,544634,121,55)]:
            self.assertIsNone(paired_strip(*args))
            self.assertEqual(sharp_maximum(*args),111626)
            out=sharp_grids(*args)
            self.assertTrue(verify_grids(*args,111626,out))
            self.assertFalse(verify_grids(*args,111627,out))
        args=(49512,125,5,11)
        t=paired_strip(*args)
        self.assertEqual(t.count,112527)
        self.assertTrue(verify_paired(*args,t.count,t))
        self.assertFalse(verify_paired(*args,t.count+1,t))
        check_partition(self,args,*reconstruct(*args))

    def test_sharp_cut(self):
        rng=Random(1955)
        many=0
        for a in [4,5,6,7,8,9,11,12,13,29]:
            for b in [a+1,2*a-1,2*a+1,41*a-1,a*2**105+1]:
                p=a*b
                H=(3*a-4)*b+4
                args=(30*a*p+rng.randrange(p),H,a,b)
                t=paired_strip(*args)
                self.assertIsNotNone(t)
                self.assertLess(4*t.steps,17*a)
                self.assertEqual(t.waste,footprint(*args))
                boxes,holes=reconstruct(*args,limit=125)
                check_partition(self,args,boxes,holes)
                many+=1
        self.assertEqual(many,50)

    def test_split(self):
        nsplit=0
        for a,b,H,w in ((3,7,46,4),(3,7,46,19),(3,8,53,4),(4,5,44,18)):
            p=a*b
            args=(50*a*p+w,H,a,b)
            t=paired_strip(*args)
            self.assertIsNotNone(t)
            for i in range(t.steps):
                out,blanks=t.block(i)
                s=t.gap(i)
                self.assertEqual(len(blanks),1+(s.demand(a,b)>H))
                self.assertEqual(sum(u*v for x,y,u,v in blanks),s.width*s.height)
                nsplit+=len(blanks)==2
            out,blanks=reconstruct(*args)
            check_partition(self,args,out,blanks)
        self.assertGreater(nsplit,0)

    def test_three_cells(self):
        from three_cells import sharp_grids, sharp_maximum
        for a in [5,6,7,11,2**702+1]:
            for b in [a+1,5*a+1,a*2**701+1]:
                for q in [3*a-4,4*a-4,a*2**711-4]:
                    for x,y in [(3,1),(1,3)]:
                        W,H=q*b+x,(3*a-4)*b+y
                        n=(W*H-3)//(a*b)-1
                        self.assertEqual(footprint(W,H,a,b),3)
                        for args in [(W,H,a,b),(11*H+2,11*W+5,11*b,11*a)]:
                            self.assertEqual(sharp_maximum(*args),n)
                            self.assertIsNone(paired_strip(*args))
                            g=sharp_grids(*args)
                            self.assertTrue(verify_grids(*args,n,g))
                            self.assertFalse(verify_grids(*args,n+1,g))
                            self.assertLessEqual(len(g),12 if x==3 else 14)
        for ex,num,size in [((739,1094,66,55),220,12),((761,1072,66,55),222,14)]:
            self.assertEqual(sharp_maximum(*ex),num)
            gs = sharp_grids(*ex)
            self.assertEqual(len(gs),size)
            self.assertTrue(verify_grids(*ex,num,gs))
            self.assertFalse(verify_grids(*ex,num+1,gs))
        self.assertIsNone(sharp_maximum(99,69,5,6))
        with self.assertRaises(ValueError):
            sharp_grids(98,67,5,6)

    def test_shorter_width(self):
        for args,W,count in [((97,99,3,4),97,800),((99,97,4,3),97,800),((30,90,5,6),30,90),
                             ((4000000,43,4,5),43,8600000)]:
            t=paired_strip(*args)
            self.assertEqual((t.W,t.count),(W,count))
            self.assertTrue(verify_paired(*args,count,t))
            self.assertFalse(verify_paired(*args,count+1,t))
            boxes,gaps=reconstruct(*args)
            check_partition(self,args,boxes,gaps)

    def test_exact_split(self):
        first=(1043,83,5,7)
        t=paired_strip(*first)
        self.assertEqual((t.steps,t.count,t.waste),(4,2473,14))
        self.assertEqual(t.gap(1).demand(5,7),118)
        self.assertEqual(t.block(1)[1],((343,24,1,1),(413,58,1,1)))
        other=(3154,46,3,7)
        s=paired_strip(*other)
        self.assertEqual(s.block(2)[1],((355,12,1,2),(397,32,1,1)))
        for example in (first,other):
            g,holes=reconstruct(*example)
            check_partition(self,example,g,holes)

    def test_input(self):
        self.assertIsNone(paired_strip(110,100,2,2))
        self.assertIsNone(paired_strip(4000002,43,4,5))
        args=(400002,62,4,5)
        t=paired_strip(*args)
        self.assertTrue(verify_paired(*args,t.count,t))
        for wrong in [False,None,replace(t,H=True),replace(t,flipped=0),
                      replace(t,W=t.W+1),replace(t,a=3)]:
            self.assertFalse(verify_paired(*args,1,wrong))
        for i in [-1,t.steps+1,False]:
            with self.assertRaises(IndexError):
                t.block(i)
        with self.assertRaises(IndexError):
            t.gap(t.steps)
        with self.assertRaises(ValueError):
            verify_paired(*args,0,t)
        with self.assertRaises(ValueError):
            reconstruct(100,100,4,9)

    def test_large_access(self):
        a=2**768
        b=2*a+1
        p=a*b
        W=30*a*p+a
        H=3*p+a
        args=(W,H,a,b)
        t=paired_strip(*args)
        self.assertGreaterEqual(t.steps,a)
        with patch("coordinated._step",side_effect=AssertionError("step expansion")):
            self.assertTrue(verify_paired(*args,t.count,t))
            with self.assertRaises(ValueError):
                reconstruct(*args)
        for i in (0,1,t.steps//3,t.steps-1,t.steps):
            out,gap=t.block(i)
            self.assertLessEqual(len(out),50)
            self.assertTrue(verify_grids(*args,1,out))
            for x,y,w,h in gap:
                self.assertTrue(0<=x<x+w<=W and 0<=y<y+h<=H)


if __name__=="__main__":
    unittest.main()
