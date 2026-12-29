"""Discriminating grid counts and phase directions in the final reading."""
import unittest

from audit_turns import check
from grouped_sweeps import GroupedReader, plans
from linear_sweeps import Reader, certificates, verify
from test_interlaced_columns import boxes


class Review(unittest.TestCase):
    def test_preliminary_exchange(self):
        args=13419015,1801,7,200
        cases={p.method:p for p in certificates(*args)}
        for method,N in (("passes",17262602),("closed",17262603)):
            p=cases[method]
            self.assertEqual(p.count,N)
            self.assertTrue(verify(*args,N,p))
            self.assertFalse(verify(*args,N+1,p))
            reader=Reader(*args,p)
            self.assertEqual((reader.T,reader.s,reader.K,reader.S,reader.t.beta),
                             (2,1,3,2,4))
            base=5*reader.T+2*reader.s+4
            self.assertEqual(base,16)
            self.assertEqual(reader.parts(0),base+3*(method=="closed"))
            frame=[reader.grid_at(0,j) for j in range(reader.parts(0))]
            self.assertTrue(all(frame))
            if method=="closed":
                self.assertEqual([(g.x,g.y) for g in frame[-3:]],
                                 [(7015,400),(7215,0),(7215,1001)])
                self.assertEqual([(g.w,g.h) for g in frame[-3:]],
                                 [(200,7),(200,7),(7,200)])
            layout=list(boxes(reader))
            check(*args,N,layout)

    def test_order_of_phase_counts(self):
        cases=((530181,20324,210,881),(416,204,7,25))
        for i,args in enumerate(cases):
            reader=GroupedReader(*args,plans(*args)[1])
            t=reader.t
            self.assertEqual(reader.down,i==0)
            groups=[reader._group(j) for j in range(reader.T)]
            positions=[reader._cuts(j) for j in range(reader.T)]
            if reader.down:
                self.assertEqual(positions[-1][:2],(62300,62370))
                self.assertEqual(62370%t.a,0)
                self.assertEqual((-t.q*t.delta)%t.a,140)
            previous=0
            for phase in range(2):
                down=reader.down!=(phase==1)
                order=range(reader.T-1,-1,-1) if down else range(reader.T)
                for j in order:
                    x,y=positions[j][2*phase:2*phase+2]
                    above=sum(g[1] for g in groups[j+1:])
                    below=sum(not g[1] for g in groups[:j])
                    if down:
                        expected=above+(0 if phase==0 else t.n)
                    else:
                        expected=below+(0 if phase==0 else t.q)
                    self.assertEqual(previous,expected)
                    self.assertEqual(y%t.a,(-previous*t.delta)%t.a)
                    self.assertEqual(x!=y,groups[j][1]==down)
                    previous+=int(x!=y)
            self.assertEqual(previous,reader.T)
            check(*args,reader.count,list(boxes(reader)))


if __name__=="__main__":
    unittest.main()
