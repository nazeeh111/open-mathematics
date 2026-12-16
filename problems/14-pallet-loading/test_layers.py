"""Endpoint decisions, direct access and geometry of split arrays."""
from dataclasses import replace
from math import gcd
from random import Random
import unittest

from bands import Bands, signed_cases
from classify import classify
from crossing import crossing_limit, interlace
from cyclic import bar_bound, representations, verify_grids
from layers import Layers, layers, parameters, threshold, verify_layers


def family(R,q):
    T=q*R-1
    a,b=T*(T+1)+1,T*T
    p=a*b
    W=(q+1)*p-(R+T)*a*(T-1)-R
    H=R*T*a+T*(T+1)*b
    return W,H,a,b,(W*H-R*b)//p


class LayerTests(unittest.TestCase):
    def check_geometry(self,z,W):
        n=(W*z.height-z.waste)//(z.a*z.b)
        args=W,z.height,z.a,z.b,n
        self.assertTrue(verify_layers(*args,z))
        seq=Layers(z,W)
        cols=[0]*z.T
        for i in range(1,z.R+1):
            row=0
            for j in range(1,z.T+1):
                p,v,c,l=seq.cell(i,j)
                self.assertEqual((p,v),(row,cols[j-1]))
                self.assertGreaterEqual(c,0)
                x,y=seq.meet(i,j)
                self.assertEqual(y-x,c*z.d)
                self.assertEqual(x%z.b,p*z.d%z.b)
                self.assertEqual(y%z.a,-v*z.d%z.a)
                row+=c
                cols[j-1]+=c
            self.assertEqual(row,z.T)
        self.assertEqual(cols,[z.R]*z.T)
        grids=[g for i in range(z.R+1) for j in range(z.T+1)
               for w in ('A','B') if (i if w=='A' else j) and (g:=seq.segment(w,i,j))]
        self.assertTrue(verify_grids(*args,grids))
        self.assertEqual(n,sum(g.rows*g.columns for g in grids))
        return grids

    def test_example(self):
        args=(1152,738,35,22,1104)
        z=layers(*args)
        self.assertEqual(z,Bands(35,22,3,8,1,70,66))
        self.assertEqual((threshold(z),z.ceiling,crossing_limit(z)),(1152,7,6))
        self.assertIsNone(interlace(*args))
        self.assertEqual(classify(*args).proof,"split bands")
        self.assertEqual(len(self.check_geometry(z,1152)),35)
        table=Layers(z,1152)
        self.assertEqual([[table.cell(i,j)[2] for j in range(1,9)] for i in range(1,4)],
                         [[0,0,0,2,0,3,3,0],[3,0,0,1,1,0,0,3],[0,3,3,0,2,0,0,0]])
        self.assertFalse(verify_layers(*args,replace(z,d=2)))
        self.assertFalse(verify_layers(*args,z,board=(1153,738)))
        self.assertFalse(verify_layers(1152,738,35,22,1105,z))
        self.assertFalse(verify_layers(1151,738,35,22,1104,z))
        self.assertFalse(verify_layers(*args,replace(z,transpose=True)))
        with self.assertRaises(IndexError):
            table.cell(3,9)

    def test_wrapped_product(self):
        z=Bands(17,14,2,3,2,17,14)
        self.assertEqual(parameters(z),(2,1,68,1))
        self.assertEqual(threshold(z),370)
        self.check_geometry(z,370)

    def test_mixed_sizes(self):
        rng=Random(569)
        seen=set()
        for _ in range(3600):
            a,b=rng.randrange(5,320),rng.randrange(5,320)
            if gcd(a,b)!=1:
                continue
            d=rng.randrange(1,4)
            R=rng.randrange(2,8)
            q=rng.randrange(R,3*R+2)
            M=a*(b//a+1)
            z=Bands(a,b,R,q*R-1,d,M,b)
            try:
                W=threshold(z)
            except ValueError:
                continue
            seen.add((d>1,parameters(z)[-1]>1))
            self.check_geometry(z,W+rng.randrange(2)*a*b)
            if len(seen)==4:
                break
        self.assertEqual(len(seen),4)

    def test_growth_and_neighbours(self):
        for R in (3,4,5,11,1024,2**278):
            for q in (R-1,R,2*R):
                W,H,a,b,n=family(R,q)
                args=W,H,a,b,n
                K=W*H-n*a*b
                self.assertEqual(K,bar_bound(W,H,a))
                self.assertEqual(K,bar_bound(W,H,b))
                self.assertEqual(representations(H,a,b),1)
                z=next(signed_cases(W,H,a,b,K))
                self.assertEqual(parameters(z)[:2],(q,1))
                if q<R:
                    self.assertIs(layers(*args),False)
                    self.assertEqual(classify(*args).result,"NO")
                    self.assertEqual(classify(W+a*b,H,a,b,n+H).result,"YES")
                else:
                    case=9*H+3,9*W+2,9*b,9*a,n
                    tt=replace(z,transpose=True)
                    self.assertEqual(layers(*case),tt)
                    self.assertTrue(verify_layers(*case,tt))
                    self.assertEqual(classify(*case).result,"YES")
                    self.assertEqual(classify(W-a*b,H,a,b,n-H).result,"NO")
                    seq=Layers(z,W)
                    for i,j in ((1,1),(R,z.T),(R//2,z.T//2)):
                        for w in ('A','B'):
                            g=seq.segment(w,i,j)
                            if g is not None:
                                self.assertTrue(verify_grids(W,H,a,b,1,[g]))

    def test_longer_separation(self):
        for args in [(10707,6305,153,56,7879),(212209,118665,678,245,151597)]:
            self.assertIsNone(interlace(*args))
            self.assertIs(layers(*args),False)
            self.assertEqual(classify(*args).proof,"column mass paths")
        for args in [(5991,3676,111,43,4614),(35937,26076,283,105,31536)]:
            z=layers(*args)
            self.assertEqual(parameters(z)[-1],2)
            self.check_geometry(z,args[0])

    def test_domain(self):
        with self.assertRaises(ValueError):
            layers(150,150,3,7,7)
        self.assertFalse(verify_layers(10,10,7,6,1,{}))
        self.assertFalse(verify_layers(10,10,7,6,1,Bands(1,1,2,3,1,2,1)))
        self.assertIsNone(layers(1513,993,25,33,1821))


if __name__=="__main__":
    unittest.main()
