"""Run from the problem root: python3 -B -O -m unittest discover -s decoder"""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random
import unittest
import tempfile

import recover
import verify
import compare

ROOT=Path(__file__).resolve().parents[1]


def record(m):
    return json.loads((ROOT/'certificates'/'recovery'/f'pair-{m}.json').read_text())


class Cases(unittest.TestCase):
    def test_pair(self):
        z=record(2)
        self.assertEqual(recover.decode(z['observation']),z)
        self.assertIn('2 retained',verify.verify(z))
        self.assertEqual(compare.measure(z),[Q(1),Q(144,49)])
        self.assertEqual(z['bound'],'0')

    def test_recompute(self):
        z=record(4)
        self.assertEqual(recover.decode(z['observation']),z)
        self.assertIn('35 bases',verify.verify(z))
        self.assertEqual(list(map(compare.scaled_sqrt,compare.measure(z))),[999999,1979311])

    def test_reject(self):
        good=record(2)
        for k,v in [('bound','1/10'),('estimate',[0,10]),('weights',[[3,'1']]),
                    ('anchor',0),('least_squares',[0,-10]),('retained',1),('ls_mask',99)]:
            with self.assertRaises(ValueError):
                verify.verify(dict(good,**{k:v}))
        for k,v in [('data',[1,21,20]),('lower_squared','400001/1000000'),('lower_squared',0),
                    ('rows',[[1,0],[1,2],[1,2]]),('rows',[[1,0],[1,0],[1,-2]]),
                    ('rows',[[True,0],[1,2],[1,-2]])]:
            bad=deepcopy(good)
            bad['observation'][k]=v
            with self.assertRaises(ValueError):
                verify.verify(bad)

    def test_clipping_zeros_and_ties(self):
        o=record(2)['observation']
        for b in ([0,0,0],[-1,-2,-3],[-1,20,20],[1,0,0],[17,1,7]):
            z=recover.decode(dict(o,data=b))
            verify.verify(z)
            if b[0]<0:
                self.assertEqual(z['estimate'],recover.decode(dict(o,data=[max(0,x) for x in b]))['estimate'])
        self.assertEqual(recover.decode(dict(o,data=[0,0,0]))['retained'],0)
        self.assertEqual(recover.decode(dict(o,data=[0,20,20]))['estimate'],['0','-10'])

    def test_gray(self):
        rng=Random(717)
        for n in range(1,10):
            p=[[Q(rng.randint(-33,99),i+1) for _ in range(3)] for i in range(n)]
            h=[[Q(i+j+2,7) for i in range(3)] for j in range(3)]
            t=Q(11,15)
            h[0][0]+=4
            values=dict(recover.energies(p,h,t))
            self.assertEqual(set(values),set(range(1<<(n-1))))
            def actual(mask):
                y=[sum((-1)**(mask>>i&1)*r[k] for i,r in enumerate(p)) for k in range(3)]
                return sum(y[j]*y[k]*h[j][k] for j,k in product(range(3),repeat=2))-t
            denom=values[0]/actual(0)
            self.assertTrue(denom>0 and denom.denominator==1)
            for mask,v in values.items():
                self.assertEqual(v,actual(mask)*denom)

    def test_typed_resume(self):
        data=record(2)
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'result.json'
            recover.store(path,data)
            recover.store(path,data)
            for mode in range(3):
                other=deepcopy(data)
                if mode==0:
                    other['ls_mask']=float(data['ls_mask'])
                elif mode==1:
                    other['observation']['data'][0]=True
                else:
                    other['observation']['rows'][0][0]=1.
                self.assertEqual(data,other)
                old=json.dumps(other)
                path.write_text(old)
                with self.assertRaises(ValueError):
                    recover.store(path,data)
                self.assertEqual(old,path.read_text())

    def test_four_signals(self):
        d=record(4)['observation']
        rows=d['rows']
        rng=Random(153)
        for i in range(12):
            x=[rng.randint(-40,40) for _ in range(4)]
            b=[abs(sum(t*u for t,u in zip(r,x))) for r in rows]
            y=[a+rng.randint(-20000,20000)*i for a in b]
            z=recover.decode(dict(d,data=y))
            verify.verify(z)
            err=sum(Q((s-t)**2,sum(v*v for v in r)) for s,t,r in zip(b,y,rows))
            a=Q(d['lower_squared'])
            self.assertLess(3*err,a*sum(v*v for v in x))
            dist=min(sum((v-sign*Q(w))**2 for v,w in zip(x,z['estimate'])) for sign in (-1,1))
            self.assertLessEqual(a*dist,err)
