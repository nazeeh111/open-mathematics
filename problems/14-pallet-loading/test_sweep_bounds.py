"""Production dispatch interface, binding checks and geometric replay."""
from dataclasses import replace
import unittest

from audit_turns import check
from cyclic import verify_grids
from sweep_bounds import Schedule, bounds, verify
from test_interlaced_columns import boxes
from test_sweep_thresholds import example


CASES=(
    ((14,13,3,4),14,"split"),
    ((722,137,4,45),549,"split"),
    ((416,204,7,25),484,"grouped"),
    ((530181,20324,210,881),58242,"threshold"),
    ((532911,20324,210,881),58541,"threshold"),
    ((1143,343,16,55),444,"threshold"),
    ((314375011,3021,5,503),377625013,"closed"),
)


class Combined(unittest.TestCase):
    def test_known(self):
        for (W,H,a,b),N,method in CASES:
            for swap in (False,True):
                for scale in (1,11):
                    A,B=(H,W) if swap else (W,H)
                    args=scale*A+scale//2,scale*B+scale-1,scale*b,scale*a
                    cap,p=bounds(*args)
                    self.assertEqual((cap,p.count,p.method),(N,N,method))
                    self.assertTrue(verify(*args,N,p))
                    self.assertFalse(verify(*args,N+1,p))
                    check(*args,N,list(boxes(Schedule(*args,plan=p))))

    def test_inconclusive(self):
        for args in ((3,2,3,4),(20,20,2,2)):
            self.assertEqual(bounds(*args),(None,None))
            with self.assertRaises(ValueError):
                Schedule(*args)
        cap,p=bounds(12,17,4,5)
        self.assertEqual((cap,p),(9,None))

    def test_invalid(self):
        args=416,204,7,25
        cap,p=bounds(*args)
        for bad in (None,replace(p,swapped=0),replace(p,order=bool(p.order)),
                    replace(p,count=cap+1),replace(p,method="threshold")):
            self.assertFalse(verify(*args,1,bad))
            if bad is not None:
                with self.assertRaises(ValueError):
                    Schedule(*args,plan=bad)
        for value in (True,0,-1,None,1.0):
            with self.assertRaises(ValueError):
                verify(*args,value,p)
        self.assertFalse(verify(722,137,4,45,1,p))

    def test_huge(self):
        r=1<<250
        for many in (False,True):
            args,N=example(r,r,3,many=many)
            cap,p=bounds(*args)
            self.assertEqual((cap,p.count),(N,N))
            layout=Schedule(*args,plan=p)
            i=layout.frames//2
            j=layout.parts(i)//2
            g=layout.grid_at(i,j,layout.runs(i,j)//2)
            if g:
                self.assertTrue(verify_grids(*args,1,[g]))


if __name__=="__main__":
    unittest.main()
