"""Run python -B -O -m unittest discover -s design from the problem directory."""
import contextlib
import copy
import importlib.util
import io
import json
import math
from pathlib import Path
import tempfile
import unittest
from certify import verify
from independent import replay
from check_cyclic import verify as check_cycle
from check_paley import verify as check_conference
from check_balance import verify as check_tight
from strip import width_ratio
from two_extra import bracket

ROOT=Path(__file__).resolve().parents[1]
NUMERIC=importlib.util.find_spec('numpy') and importlib.util.find_spec('scipy')


def load(path):
    return json.loads((ROOT/'certificates'/path).read_text())


class Checks(unittest.TestCase):
    def test_row_directions(self):
        r=load('frames/m4.json')
        self.assertIn('35 bases',verify(r))
        for key,value in [('lo',r['hi']),('hi',2),('den',0),('witness',[0]*4)]:
            with self.assertRaises(ValueError):
                verify(dict(r,**{key:value}))
        for row in [[1,2,3,False],[1,2,3,4.0],[0]*4,r['rows'][0]]:
            bad=copy.deepcopy(r)
            bad['rows'][1]=row
            with self.assertRaises(ValueError):
                verify(bad)

    def test_equal_endpoint(self):
        # cos=24/25 in the worst pair, hence the least singular value equals 1/5.
        r=dict(format='bw-direction-v1',rows=[[1,0],[24,7],[24,-7]],
               witness=[0,1],lo=1,hi=2,den=10)
        with tempfile.TemporaryDirectory() as d, contextlib.redirect_stdout(io.StringIO()):
            path=Path(d)/'eq.json'
            path.write_text(json.dumps(r))
            replay(path)
            verify(r)
            for a,b in [(2,3),(1,2)]:
                bad=dict(r,lo=a,hi=b,den=10 if a==2 else 20)
                path.write_text(json.dumps(bad))
                with self.assertRaises(ValueError):
                    verify(bad)
                with self.assertRaises(ArithmeticError):
                    replay(path)

    def test_cyclic(self):
        r=load('cyclic/cyclic-6.json')
        self.assertIn('26 basis orbits',check_cycle(r))
        for key,val in [('dual',r['dual'][:-1]),('left',r['left'][::-1]),('lo',r['hi'])]:
            with self.assertRaises(ValueError):
                check_cycle(dict(r,**{key:val}))
        for mut in ('support','primal','multiplier','integer','lower','upper'):
            bad=copy.deepcopy(r)
            if mut=='support':
                bad['dual'][0]['cuts'][0][1]=[1]*11
            elif mut=='primal':
                bad['primal']['weights'][0]=0
            elif mut=='multiplier':
                bad['dual'][0]['cuts'][0][0]=-1
            elif mut=='integer':
                bad['dual'][0]['modes'][0]=1.
            elif mut=='lower':
                bad.update(lo=bad['hi'],hi=bad['den'])
            else:
                bad.update(lo=1,hi=2)
            with self.assertRaises(ValueError):
                check_cycle(bad)

    def test_conference(self):
        r=load('paley/p13.json')
        self.assertIn('5 orbits',check_conference(r))
        for vals in [dict(p=9),dict(witness=-1),dict(representatives=r['representatives'][1:]),
                     dict(lo=r['hi'],hi=r['hi']+1),dict(lo=1,hi=2)]:
            with self.assertRaises(ValueError):
                check_conference(dict(r,**vals))

    def test_balanced(self):
        r=load('tight/m4.json')
        self.assertIn('35 bases',check_tight(r))
        for vals in [dict(inverse_radius=2),dict(inverse_gap=2),
                     dict(lo=r['hi'],hi=r['den']),dict(lo=3,hi=4)]:
            with self.assertRaises(ValueError):
                check_tight(dict(r,**vals))
        r['rows'][2]=[2*x for x in r['rows'][2]]
        with self.assertRaises(ValueError):
            check_tight(r)

    def test_small_exact(self):
        self.assertEqual(bracket(5,12),(358570173636,358570173637,10**12))
        for n in range(4,38):
            s=math.sin(math.pi/(2*n))
            z=math.sqrt(n/(n-2+(1/s-2*s)**2/(2*s*s)))
            a,b,d=bracket(n,10)
            self.assertTrue(a/d<z<b/d)
        for s in range(3,6):
            self.assertGreater(width_ratio(s),0)

@unittest.skipUnless(NUMERIC,'NumPy and SciPy required for numerical tests')
class NumericalChecks(unittest.TestCase):
    def test_weighted_and_two_extra(self):
        import itertools
        import numpy as np
        from spectral import frame
        for n in range(4,14):
            a=frame(n,n-2,'two')
            gram=a.T@a
            self.assertTrue(np.allclose((a*a).sum(axis=1),1))
            low=bracket(n,10)
            w=min(np.linalg.eigvalsh(gram-a[list(s)].T@a[list(s)])[0]
                  for s in itertools.combinations(range(n),2))
            self.assertAlmostEqual(math.sqrt(w),low[0]/low[2],8)
            for m in range(2,min(n,6)):
                for kind in ['equal','gaussian']:
                    a=frame(n,m,kind)
                    rows=np.array(list(itertools.combinations(range(n),m)))
                    sq=(np.linalg.inv(a[rows])**2).sum(axis=(1,2))
                    self.assertTrue(np.all(sq<=sq[0]*(1+1.e-10)))

    def test_constraint_derivatives(self):
        import numpy as np
        from search import start,subgrad
        from tight_search import eq_value_jac
        a=start(4,'gaussian',101)
        z=np.random.default_rng(18).normal(size=a.shape)
        eps=1.e-7
        grad=eq_value_jac(a)[1]@z.ravel()
        diff=(eq_value_jac(a+eps*z)[0]-eq_value_jac(a-eps*z)[0])/(2*eps)
        self.assertTrue(np.allclose(grad,diff,atol=2e-8))
        t=np.array([[0,1,2,4],[1,2,3,6]])
        _,g=subgrad(a,t)
        d=(subgrad(a+eps*z,t)[0]-subgrad(a-eps*z,t)[0])/(2*eps)
        self.assertTrue(np.allclose(d,np.sum(g*z[t],axis=(1,2)),atol=2e-8))

    def test_resume_and_export(self):
        from search import design
        from export import certificate
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/'state.json'
            h=design(3,'gaussian',13,3,4,path)
            self.assertGreater(h[-1],h[0])
            self.assertEqual(h,design(3,'gaussian',13,3,4,path))
            data=json.loads(path.read_text())
            verify(certificate(data['matrix']))
            with self.assertRaises(ValueError):
                design(3,'gaussian',14,3,4,path)
            data['history'][-1]+=0.02
            path.write_text(json.dumps(data))
            with self.assertRaises(ValueError):
                design(3,'gaussian',13,3,4,path)

    def test_projection_and_balancing(self):
        import numpy as np
        from search import start,values,rowsets
        from reduce import contract
        from balance import scale_rows,realize
        a=start(5,'gaussian',0)
        b=contract(a,2,4)
        self.assertGreaterEqual(min(values(b,rowsets(b))),min(values(a,rowsets(a)))-1e-13)
        t=scale_rows(b)
        self.assertTrue(np.allclose(t.T@t,7./4*np.eye(4)))
        self.assertTrue(np.allclose((t*t).sum(axis=1),1))
        r=load('tight/m4.json')
        y=realize(r)
        z=values(y,rowsets(y)).min()
        self.assertTrue(r['lo']/r['den']<z<r['hi']/r['den'])

    def test_noise_and_risk(self):
        import numpy as np
        from experiment import Decoder,check_decoder,distance,extremal
        from search import start,unit
        from risk import coefficients,factor,integral
        for h in [.01,.1,.25,.5,.9,.99]:
            self.assertAlmostEqual(factor(h)/integral(h),1,10)
        for m in range(2,6):
            a=start(m,'harmonic',0)
            n=2*m-1
            q,c=coefficients(a)
            self.assertAlmostEqual(q,m*m/n)
            u,v,w=extremal(a)
            self.assertAlmostEqual(distance(u[None],v[None])[0],1.)
            self.assertAlmostEqual(np.linalg.norm(abs(a@u)-abs(a@v)),w)
            bad=start(m,'gaussian',11)
            self.assertGreater(coefficients(bad)[0],q)
            self.assertGreater(coefficients(bad)[1],c)
            rng=np.random.default_rng(m)
            x=unit(rng.normal(size=(6,m)))
            b=np.maximum(0,abs(x@a.T)+.1*rng.normal(size=(6,n)))
            check_decoder(Decoder(a),x,b)


if __name__=='__main__':
    unittest.main()
