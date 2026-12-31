"""Compare all exact conditional updates on small faces with enumeration."""
from itertools import combinations,product
from math import prod
from pathlib import Path
import json
import unittest

import compact
import kernel
import verify


HERE = Path(__file__).resolve().parent


class Conditional(unittest.TestCase):
    def test_all_faces(self):
        rows = [[x**2,-2,x] for x in range(-2,3)]
        weights = [5,17,3,11,1]
        m,n = 3,5
        top = kernel.initial(rows,weights)

        def det(labels):
            return verify.determinant([rows[i] for i in labels])

        for flags in product((-1,0,1),repeat=n):
            fixed = [i for i in range(n) if flags[i]==1]
            free = [i for i in range(n) if not flags[i]]
            r = m-len(fixed)
            if r<0 or r>len(free):
                continue
            v = top
            for i in reversed(range(n)):
                if flags[i]:
                    v = v.sub(i,flags[i]==1)
            self.assertEqual(set(v.h),set(free))
            z = sum(det(fixed+list(b))**2 * prod(weights[t] for t in b)
                    for b in combinations(free,r))
            self.assertEqual(z,v.z)
            for i,j in product(free,repeat=2):
                h = 0
                if r:
                    for b in combinations(free,r-1):
                        a = fixed+list(b)
                        h += det(a+[i])*det(a+[j])*prod(weights[t] for t in b)
                self.assertEqual(h,v.h[i][j])

    def test_denominator_scaling(self):
        from math import lcm
        a = [[1,i,i*i] for i in range(-2,3)]
        den = [5,2,6,10,11]
        unit = lcm(*den)
        w = [unit//d for d in den]
        x,y = kernel.initial(a,w,den),kernel.initial(a,w)
        for k,flag in ((2,True),(3,False),(4,False),(1,True),(0,True)):
            x,y = x.sub(k,flag),y.sub(k,flag)
            b = prod(den[i] for i in x.h)
            degree = sum(x.used(i) for i in x.h)//x.z
            self.assertEqual(x.z*(unit**degree),y.z*b)
            for i,j in product(x.h,repeat=2):
                self.assertEqual(x.h[i][j]*(unit**degree),y.h[i][j]*b*unit)

    def test_same_direct_lists(self):
        for path in sorted((HERE.parent/"orbits/unit").glob("*.json")):
            d = json.loads(path.read_text())
            self.assertEqual(compact.solve(d,moves=0),kernel.solve(d),path.name)

    def test_general_weights(self):
        rows = [[2,i,i*i] for i in range(6)]
        d = {"rows":rows}
        for w in ([1]*6,[2,21,3,9,8,1]):
            res = kernel.solve(d,w)
            self.assertTrue(verify.verify(d,res)["balanced"])
        for w in ([1]*5,[1]*7,[True]*6,[0]*6):
            with self.assertRaises(ValueError):
                kernel.solve(d,w)

    def test_infeasible(self):
        a = kernel.initial([[1,0],[1,0],[0,1]],[1,1,1])
        with self.assertRaises(ValueError):
            a.sub(2,False)
        with self.assertRaises(ValueError):
            a.sub(0,True).sub(1,True)


if __name__=="__main__":
    unittest.main()
