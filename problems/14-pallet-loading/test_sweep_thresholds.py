"""Tests for both exact families, strict limits and the two front-page examples."""
from dataclasses import fields, replace
import unittest

from audit_turns import check
from cyclic import Grid, verify_grids
from grouped_sweeps import GroupedReader, plans, verify as verify_grouped
from interlaced_columns import bounds
from linear_sweeps import Reader, certificates
from sweep_thresholds import ThresholdReader, decide, threshold, verify
from test_interlaced_columns import boxes


def example(r,h,extra,*,many,j=0,periods=0):
    """Construct the smallest admissible Q plus full congruence periods.

    Extra is the excess e when beta=1, and the factor ell otherwise.
    """
    c=r*extra+2 if many else extra+1
    beta=c-1 if many else 1
    e=beta if many else extra
    tau=(r*r-1)*c+1
    a=(beta+1)*tau+c
    b=(r+1+j)*a+tau
    m=(r+1)*beta+r
    F=tau+(r+1)*c
    H=(m+beta)*b+F
    if many:
        delta=a//r
        lower=(2*r+2)*delta+1
        residue=1-(r+2)*delta
    else:
        delta=c
        lower=2*m+1
        residue=e-(m+1)*c
    Q=lower+(residue*pow(b,-1,a)-lower)%a+periods*a
    D=h*a+delta
    W=Q*b+D
    N,rem=divmod(W*H-D*F-b*e,a*b)
    assert not rem and D+F<b
    return (W,H,a,b),N-int(h<r)


class Tests(unittest.TestCase):
    def test_families(self):
        for many in (False,True):
            for r in range(3 if many else 2,12):
                for extra in ((1,2,7) if many else (0,1,r,101)):
                    for h in range(r+3):
                        args,N=example(r,h,extra,many=many,j=2,periods=r%4)
                        p=threshold(*args)
                        self.assertEqual((p.r,p.h,p.count),(r,h,N))
                        self.assertEqual(p.excess,p.beta if many else extra)
                        self.assertTrue(verify(*args,N,p))
                        self.assertFalse(verify(*args,N+1,p))
                        self.assertIs(decide(*args,N),True)
                        self.assertIs(decide(*args,N+1),False)
                        self.assertEqual(bounds(*args)[0],N)
                        if r<=5:
                            check(*args,N,list(boxes(ThresholdReader(*args))))

    def test_walls_and_scale(self):
        for r,h,extra,many in ((2,0,1,False),(2,2,1,False),(3,2,1,True),(3,3,1,True)):
            (W,H,a,b),N=example(r,h,extra,many=many)
            for s in (1,7,2**55):
                for swap in (False,True):
                    for reverse in (False,True):
                        A,B=(H,W) if swap else (W,H)
                        u,v=(b,a) if reverse else (a,b)
                        args=(s*A+s-1,s*B+s//2,s*u,s*v)
                        p=threshold(*args)
                        self.assertTrue(verify(*args,N,p))
                        self.assertIs(p.swapped,swap)
                        check(*args,N,list(boxes(ThresholdReader(*args))))

    def test_failures(self):
        for args in ((722,137,4,45),(4,4,4,4),(1062,343,16,55),
                     (1063,344,16,55),(529551,20324,210,883)):
            self.assertIsNone(threshold(*args))
            self.assertIsNone(decide(*args,1))
            with self.assertRaises(ValueError):
                ThresholdReader(*args)
        args=(530181,20324,210,881)
        p=threshold(*args)
        for f in fields(p):
            old=getattr(p,f.name)
            changed=not old if type(old) is bool else old+"X" if type(old) is str else old+1
            self.assertFalse(verify(*args,1,replace(p,**{f.name:changed})))
        self.assertFalse(verify(*args,1,replace(p,swapped=0)))
        self.assertFalse(verify(*args,1,None))
        for value in (False,0,-1,0.1,None):
            with self.assertRaises(ValueError):
                decide(*args,value)
            with self.assertRaises(ValueError):
                threshold(value,*args[1:])
        reader=ThresholdReader(*args)
        for i,j,k in ((-1,0,0),(1,0,0),(0,reader.parts(0),0),(0,1,1),(True,0,0)):
            with self.assertRaises(IndexError):
                reader.grid_at(i,j,k)

    def test_examples(self):
        for args,N in (((1063,343,16,55),413),((1079,343,16,55),420),
                       ((529551,20324,210,881),58172),
                       ((529761,20324,210,881),58195),
                       ((529971,20324,210,881),58218),
                       ((530181,20324,210,881),58242)):
            reader=ThresholdReader(*args)
            self.assertEqual(reader.count,N)
            check(*args,N,list(boxes(reader)))
        args=722,137,4,45
        p,=certificates(*args)
        self.assertEqual(p.count,549)
        grids=list(boxes(Reader(*args,p)))
        self.assertEqual(len(grids),7)
        self.assertTrue(verify_grids(*args,549,grids))
        check(*args,549,grids)

    def test_strict_minima(self):
        # At e = p+ or e = p-, respectively, the ordinary column argument fails.
        args=14,31,7,10
        self.assertEqual(bounds(*args)[0],6)
        check(*args,6,[Grid(0,0,7,10,2,3)])
        args=112,36,5,11
        self.assertEqual(bounds(*args)[0],73)
        p,=[p for p in certificates(*args) if p.method=="split"]
        self.assertEqual(p.count,73)
        check(*args,73,list(boxes(Reader(*args,p))))

    def test_large_queries(self):
        for many in (False,True):
            for r,extra in ((3,2**307),(2**300,3),(2**300,2**97)):
                for h in (0,r-1,r):
                    args,N=example(r,h,extra,many=many)
                    s=ThresholdReader(*args)
                    self.assertEqual(s.count,N)
                    self.assertTrue(verify(*args,N,s.plan))
                    self.assertFalse(verify(*args,N+1,s.plan))
                    selected=[]
                    for i in sorted({0,s.frames//2,s.frames-1}):
                        for j in sorted({0,s.parts(i)//2,s.parts(i)-1}):
                            for k in sorted({0,s.runs(i,j)-1}):
                                g=s.grid_at(i,j,k)
                                if g is not None:
                                    selected.append(g)
                    self.assertTrue(verify_grids(*args,1,selected))

    def test_joined_stages(self):
        for args,expected in (((416,204,7,25),484),((283,97,5,16),341),
                              ((297,148,7,18),348)):
            p=plans(*args)[1]
            self.assertEqual(p.count,expected)
            self.assertTrue(verify_grouped(*args,expected,p))
            self.assertFalse(verify_grouped(*args,expected+1,p))
            for broken in (None,replace(p,order=True),
                           replace(p,count=expected+1),replace(p,order=2)):
                self.assertFalse(verify_grouped(*args,1,broken))
                with self.assertRaises(ValueError):
                    GroupedReader(*args,broken)
            reader=GroupedReader(*args,p)
            check(*args,expected,list(boxes(reader)))
            for i,j,k in ((-1,0,0),(0,reader.slots,0),(0,0,-1),(True,0,0)):
                with self.assertRaises(IndexError):
                    reader.grid_at(i,j,k)

    def test_unreduced_width(self):
        for args,N,h in (((532911,20324,210,881),58541,16),
                         ((1143,343,16,55),444,6)):
            t=threshold(*args)
            self.assertEqual((t.h,t.count),(h,N))
            self.assertTrue(verify(*args,N,t))
            self.assertIs(decide(*args,N+1),False)
            W,H,a,b=args
            self.assertEqual(W*H//(a*b),N+1)
            self.assertIsNone(threshold(W+a,H,a,b))
            s=ThresholdReader(H,W,b,a)
            check(H,W,b,a,N,list(boxes(s)))
            strip=s.grid_at(s.frames-1,0)
            self.assertEqual(strip.rows,h-t.r)
            self.assertEqual(strip.columns,H//b)


if __name__=="__main__":
    unittest.main()
