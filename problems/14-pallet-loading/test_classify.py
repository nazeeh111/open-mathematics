import unittest
from dataclasses import replace
from itertools import product

from classify import classify, verify_recursive
from cyclic import Array, verify_array, verify_grids
from defect_family import construct, verify
from strip import strip_maximum
from test_cyclic import can_place
from triangle import _first, column_grids, columns


class ArithmeticTests(unittest.TestCase):
    def test_integer_program(self):
        for W in range(16):
            for a,b,u,v in product(range(1,5),repeat=4):
                candidates = [u*i+v*((W-a*i)//b) for i in range(W//a+1)]
                i,j = columns(W,a,b,u,v)
                self.assertLessEqual(a*i+b*j,W)
                self.assertEqual(u*i+v*j,max(candidates))
                for n in (0,1,max(candidates),max(candidates)+1):
                    first = next((i for i,k in enumerate(candidates) if k>=n),None)
                    self.assertEqual(_first(W,a,b,u,v,n),first)

    def test_triangles(self):
        from math import gcd
        for a,b in product(range(2,7),repeat=2):
            if gcd(a,b)!=1:
                continue
            for H in range(max(a,b),11):
                u,v = H//b,H//a
                fits = all(u*i+v*((H-a*i)//b) <= u*v for i in range(v+1))
                for W in range(H,13):
                    if not fits:
                        with self.assertRaises(ValueError):
                            column_grids(W,H,a,b,require_triangle=True)
                        continue
                    grids = column_grids(W,H,a,b,require_triangle=True)
                    n = sum(g.rows*g.columns for g in grids)
                    self.assertTrue(verify_grids(W,H,a,b,n,grids))
                    self.assertFalse(can_place(W,H,a,b,n+1))
        b = 2**400+1
        W,H = 2**1024+5,3*b
        gs = column_grids(W,H,b,3,require_triangle=True)
        self.assertTrue(verify_grids(W,H,b,3,W,gs))
        self.assertEqual(strip_maximum(35,25,6,13),10)
        self.assertEqual(strip_maximum(32,32,4,11),21)

    def test_five_inputs(self):
        for W in range(1,10):
            for H in range(1,W+1):
                for a in range(1,6):
                    for b in range(a,7):
                        for n in range(W*H//(a*b)+1,0,-1):
                            truth = can_place(W,H,a,b,n)
                            for args in [(W,H,a,b,n),(3*H+2,3*W+1,3*b,3*a,n)]:
                                out = classify(*args)
                                if out.result != "UNKNOWN":
                                    self.assertEqual(out.result, "YES" if truth else "NO",args)
                            if truth:
                                break
        with self.assertRaises(ValueError):
            classify(5,4,3,2,0)

    def test_array_access(self):
        for t in [8,2**256]:
            k = t-2
            args = ((k+1)*t+1,(k+1)*(t+1)-1,t+1,t,(k+1)**2)
            witness = classify(*args).witness
            self.assertIsInstance(witness,Array)
            self.assertTrue(verify_array(*args,witness))
        self.assertEqual(classify(14,13,3,4,15).result,"NO")
        self.assertEqual(classify(38,37,8,7,25).witness,Array(2,3,8,7,8,7))
        self.assertEqual(classify(531,124,13,24,211).result,"YES")
        self.assertEqual(classify(19,14,3,4,22).result,"YES")
        self.assertEqual(classify(165,132,9,13,186).result,"YES")
        self.assertEqual(classify(48,132,9,13,54).result,"NO")

    def test_original_recursive(self):
        for j in (0,1,8,128):
            packing = construct(j)
            n,k = verify(packing)
            part = packing.parts[-1]
            args = (part.width,part.height,packing.a,packing.b)
            self.assertTrue(verify_recursive(*args,n,packing))
            self.assertFalse(verify_recursive(*args,n+1,packing))
            self.assertFalse(verify_recursive(*args,n,replace(packing,a=1)))
            self.assertFalse(verify_recursive(args[0]-1,*args[1:],n,packing))
            self.assertTrue(verify_recursive(5*args[0]+4,5*args[1]+3,5*args[2],
                                             5*args[3],n,packing))
            self.assertFalse(verify_recursive(*args,n,replace(packing,parts=(None,))))
            part2 = replace(part,children=((0,0,True),))
            self.assertFalse(verify_recursive(*args,n,replace(packing,parts=(part2,))))
            self.assertEqual(k,2**j)


if __name__ == "__main__":
    unittest.main()
