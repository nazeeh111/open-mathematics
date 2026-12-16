"""Replay the strip exchanges, including walk obstructions and phase returns."""
from dataclasses import replace
from math import gcd
import unittest
from unittest.mock import patch

from classify import classify
from cyclic import footprint, verify_grids
from exchanges import Exchanges, exchanges, strip_plan, verify_exchanges


def runs(plan):
    for i in range(plan.moves):
        for part in range(plan.beta+3):
            end = 0 if part==0 else 2*plan.beta if part<3 else 4
            for k in range(end+1):
                t=plan.grid_at(i,part,k)
                if t:
                    yield t


def instances():
    # Keep both wall residues from the original large search but reduce W.
    for W,H,a,b,recipe,loss in (
        (6000004,7,2,3,"single",0),(15000013,14,3,5,"single",1),
        (39000037,47,3,13,"low",0),(39000026,44,3,13,"high",0),
        (84000083,78,4,21,"repeat",1),(84000042,78,4,21,"short",0),
        (148000002,151,4,37,"short",1),(222000184,146,6,37,"repeat",0)):
        p=strip_plan(W,H,a,b)
        N = (p.alpha+p.D-1)//p.D if p.beta==1 else 4*p.v+4
        yield (N+1)*p.frame+W%(a*b),H,a,b,recipe,loss


class ExchangeTests(unittest.TestCase):
    def test_replay(self):
        for W,H,a,b,recipe,loss in instances():
            n=(W*H-footprint(W,H,a,b))//(a*b)-loss
            for A,B,u,v in ((W,H,a,b),(H,W,b,a)):
                args=A,B,u,v,n
                p=exchanges(*args)
                self.assertEqual(p.recipe,recipe)
                self.assertEqual(p.count,n)
                self.assertTrue(verify_exchanges(*args,p))
                self.assertTrue(verify_exchanges(7*A+1,7*B+3,7*v,7*u,n,p))
                self.assertIs(exchanges(A,B,u,v,n+1),False)
                self.assertFalse(verify_exchanges(A,B,u,v,n+1,p))
                boxes=list(runs(p))
                self.assertTrue(verify_grids(*args,boxes),args)
                self.assertEqual(sum(z.columns*z.rows for z in boxes),n)
                self.assertEqual(classify(*args).result,"YES")
                self.assertEqual(classify(A,B,u,v,n+1).result,"NO")

    def test_tied_counts(self):
        # The minus test fails, but the plus construction reaches the tie.
        W,H,a,b=95398,250,6,49
        n=(W*H-footprint(W,H,a,b))//(a*b)
        p=exchanges(W,H,a,b,n)
        self.assertEqual(p.recipe,"high")
        self.assertTrue(verify_grids(W,H,a,b,n,list(runs(p))))

    def test_one_band_upper(self):
        # Independently optimize the two simultaneous count inequalities
        # over signed corrections, including corrections outside [0,alpha].
        checked=0
        for a in range(2,8):
            for b in range(a+1,3*a+4):
                if gcd(a,b)!=1:
                    continue
                D=b//a
                for alpha in range(1,b):
                    g=alpha*a//b
                    if not (g and g*(a-b%a)<a):
                        continue
                    H=b+alpha*a
                    def J(x):
                        return min(x//D,x//(D+1))
                    for r in (0,1,b//2,b-1):
                        for s in range(a):
                            W=2000*a*b+r+(s-r)*pow(b,-1,a)%a*b
                            p=strip_plan(W,H,a,b)
                            expected=W//b*alpha+W//a+max(
                                R+(s+r*J(alpha-R)+(b-r)*J(-R))//a
                                for R in range(-3*alpha,3*alpha+1))
                            self.assertEqual(p.count,expected,(W,H,a,b,p))
                            checked+=1
        self.assertGreater(checked,500)

    def test_huge_indices(self):
        # beta and the number of returns are both exponential.
        a=2**512
        b=4*a**3+1
        beta=a//2
        D=b//a
        alpha=2*D
        H=beta*b+alpha*a
        W=1000*a**4*(a*b)+b-1
        p=strip_plan(W,H,a,b)
        self.assertGreater(p.moves,a)
        with patch.object(Exchanges,"grid_at",side_effect=AssertionError):
            self.assertTrue(verify_exchanges(W,H,a,b,p.count,p))
        for i in (0,p.moves//2,p.moves-1):
            for part,run in ((1,beta),(2,0),(3+beta//2,2),(2+beta,4)):
                z=p.grid_at(i,part,run)
                if z is not None:
                    self.assertTrue(verify_grids(W,H,a,b,1,[z]))

    def test_malformed(self):
        W,H,a,b,_,_=next(instances())
        p=strip_plan(W,H,a,b)
        for t in [None,False,replace(p,C=p.C+1),replace(p,recipe="high"),
                  replace(p,T=p.T+1),replace(p,alpha=False),replace(p,transpose=0),
                  replace(p,beta=True),replace(p,W=p.W+1)]:
            self.assertFalse(verify_exchanges(W,H,a,b,1,t))
        for idx in ((-1,0,0),(0,-1,0),(p.moves,0,0),(0,p.beta+3,0),
                    (0,1,2*p.beta+1),(0,0,1),(0,3,False)):
            with self.assertRaises(IndexError):
                p.grid_at(*idx)
        self.assertIsNone(exchanges(50,60,2,3,1))


if __name__=="__main__":
    unittest.main()
