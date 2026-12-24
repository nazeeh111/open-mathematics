"""Check numerical screening against dense SVD and certifying recursion against rationals."""
import contextlib
import copy
import importlib.util
import io
import itertools
import json
import math
import os
from pathlib import Path
import random
import shutil
import tempfile
import unittest

from accelerate import build,count_lower,restrict,verify
from certify import positive_definite

ROOT=Path(__file__).resolve().parents[1]
NUMERIC=importlib.util.find_spec('numpy') and importlib.util.find_spec('scipy')
COMPILER=shutil.which(os.environ.get('CXX','c++'))


@unittest.skipUnless(COMPILER,'C++17 compiler with __int128 required')
class SchurChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp=tempfile.TemporaryDirectory()
        cls.executable=build(cls.temp.name)
        if NUMERIC:
            from active import Screen
            cls.screen=Screen(cls.temp.name)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def test_equal_and_indefinite(self):
        a=dict(format='bw-direction-v1',rows=[[1,0],[24,7],[24,-7]],
               witness=[0,1],lo=1,hi=2,den=10)
        self.assertIn('3 bases',verify(a,self.executable))
        for b in [dict(a,lo=2,hi=3),dict(a,lo=3,hi=4),dict(a,den=20)]:
            with self.assertRaises(ValueError):
                verify(b,self.executable)
        for family in ['frames','tight']:
            x=json.loads((ROOT/'certificates'/family/'m4.json').read_text())
            self.assertIn('35 bases',verify(x,self.executable))
            with self.assertRaises(ValueError):
                verify(dict(x,lo=x['hi'],hi=x['hi']+1),self.executable)

    def test_low_precision(self):
        h=[[int(i==j) for j in range(7)] for i in range(7)]
        self.assertEqual(count_lower(h,4,self.executable,bits=4),(35,35))
        self.assertEqual(count_lower(h,4,self.executable,bits=60),(35,0))
        for i in (0,2,5):
            b=copy.deepcopy(h)
            b[i][6]=b[6][i]=1
            for p in (4,60):
                with self.assertRaises(ValueError):
                    count_lower(b,4,self.executable,bits=p)

    def test_integer_grams(self):
        rng=random.Random(704)
        for i in range(36):
            m=2+i%4
            n=2*m-1
            rows=[[rng.randint(-50,50) for _ in range(m)] for _ in range(n)]
            h=[[sum(v*w for v,w in zip(x,y)) for y in rows] for x in rows]
            a=[[-1,-32,-500,0,17,43][(i//4+j)%6] for j in range(n)]
            for j in range(n):
                h[j][j]+=a[j]
            ref=all(positive_definite(restrict(h,t))
                    for t in itertools.combinations(range(n),m))
            for p in (6,60):
                if ref:
                    self.assertEqual(count_lower(h,m,self.executable,bits=p)[0],math.comb(n,m))
                else:
                    with self.assertRaises(ValueError):
                        count_lower(h,m,self.executable,bits=p)

    @unittest.skipUnless(NUMERIC,'NumPy and SciPy required')
    def test_screen_against_dense(self):
        import numpy as np
        from search import start,values,rowsets
        for m in range(2,8):
            a=start(m,'gaussian',523)
            ids=rowsets(a)
            s=values(a,ids)
            for z in (.25,.031,1.e-4):
                self.assertTrue(np.array_equal(self.screen.cuts(a,z),ids[s<z]))
            for cap in (1,8,128):
                v,w=self.screen.evaluate(a,.7,cap=cap)
                self.assertAlmostEqual(v,float(s.min()),places=10)
                self.assertTrue(np.array_equal(w,ids[s.argmin()]))
            a[1]=a[0]
            self.assertLess(self.screen.evaluate(a,1.e-4,cap=1)[0],1.e-10)

    @unittest.skipUnless(NUMERIC,'NumPy and SciPy required')
    def test_design_restart(self):
        from active import optimize
        from search import start
        source={'matrix':start(4,'gaussian',41).tolist()}
        for tight in (False,True):
            with tempfile.TemporaryDirectory() as t,contextlib.redirect_stdout(io.StringIO()):
                def run(k):
                    return optimize(source,Path(t),k,tight,self.screen,self.executable)
                first=run(2)
                self.assertEqual(run(2),first)
                cache=Path(t)/'candidate-2.json'
                other='bw-direction-v1' if tight else 'bw-balanced-v1'
                cache.write_text(json.dumps(dict(first,format=other)))
                with self.assertRaisesRegex(ValueError,'wrong normalization'):
                    run(2)
                cache.write_text(json.dumps(first))
                if tight:
                    # The same rows can have a valid independent direction
                    # certificate. A tight run still must not report it.
                    r=dict(first,format=other)
                    verify(r,self.executable)
                    cache.write_text(json.dumps(r))
                    with self.assertRaisesRegex(ValueError,'wrong normalization'):
                        run(2)
                    cache.write_text(json.dumps(first))
                with self.assertRaisesRegex(ValueError,'past the requested'):
                    run(1)
                last=run(5)
                self.assertLess(first['lo']*last['den'],last['hi']*first['den'])
                save=Path(t)/'checkpoint.json'
                state=json.loads(save.read_text())
                state['history'][-1]['value']+=.01
                save.write_text(json.dumps(state))
                with self.assertRaises(ValueError):
                    run(6)
