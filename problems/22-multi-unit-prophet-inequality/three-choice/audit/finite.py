if not __debug__:
    raise SystemExit("enable assertions")
from fractions import Fraction as R
from math import comb
from pathlib import Path
from collections import Counter
from itertools import product
from bisect import bisect_left
from functools import cache
import contextlib, io, runpy
S=1<<61

def test_exact(n):
    meta,q,t,p,x=[list(map(int,s.split())) for s in Path(f'{n}.witness').read_text().splitlines()]
    row,lo,hi=map(int,Path(f'{n}.row').read_text().split())
    assert n==meta[0]==row and lo==meta[2]
    b=n-3
    escape=R(meta[1],S)
    mass=[R(u-v,S) for u,v in zip(p,[0]+p)]+[1-R(p[-1],S)]
    body=list(zip(mass,[R(v,S) for v in x]+[0]))
    assert sum(mass)==1 and min(mass)>=0
    # Bellman in its original form. A fresh escape draw replaces the body
    # for the ordinary-law checks at the end of this function.
    def bellman(body,escape=0):
        v=[0]*4
        for r in range(1,n+1):
            v=[0]+[escape+sum(m*max(v[j],value+v[j-1]) for m,value in body) for j in range(1,4)]
        return v[-1]
    @cache
    def bin_count(v):
        return sum(min(3,i)*comb(n,i)*v**i*(1-v)**(n-i) for i in range(1,n+1))
    def prophet(body,escape=0):
        u=n*escape;prev=0
        for a in sorted(set(x for _,x in body if x>0)):
            u+=(a-prev)*bin_count(sum(m for m,val in body if val>=a));prev=a
        return u
    V=bellman(body,escape);P=prophet(body,escape)
    assert V*S<=P*hi and P*lo<=V*S
    # Independent backward recursion for every layer. Time and capacity
    # are the two axes, using the obvious forced and exhausted boundaries.
    q=[R(z,S) for z in q]; t=[R(z,S) for z in t]
    @cache
    def online(y):
        v=[0]*4
        for r in range(1,n+1):
            w=[0]
            for j in range(1,4):
                if r<=j: w.append(r*y)
                elif r-j>b: w.append(None)
                else:
                    a=q[(j-1)*b+r-j-1]
                    w.append(min(a,y)+a*v[j-1]+(1-a)*v[j])
            v=w
        return v[-1]
    knots=sorted(q)+[R(1)]
    assert online(knots[0])*S>=lo*n*knots[0] and online(1)==3
    minimum=None
    for left,right,a in zip(knots,knots[1:],t):
        # The slope is the probability that one extra success matters,
        # summed over n choices of the distinguished Bernoulli trial.
        slope=n*sum(comb(n-1,k)*a**k*(1-a)**(n-1-k) for k in range(3))
        for v in (left,right):
            diff=online(v)-R(lo,S)*(bin_count(a)+slope*(v-a))
            assert diff>=0
            minimum=diff if minimum is None else min(diff,minimum)
    if n in (4,5):
        for eps in (R(1,1<<7),R(1,1<<33)):
            real=[((1-eps)*m,x) for m,x in body]+[(eps,escape/eps)]
            direct=sum(__import__('math').prod(m for m,v in sample)*sum(sorted(v for m,v in sample)[-3:]) for sample in product(real,repeat=n))
            assert direct==prophet(real)
            r=bellman(real)/direct
            assert r>=R(lo,S)
            if eps==R(1,1<<33): assert abs(r-V/P)<R(1,1<<28)
    print('exact',n,'policy endpoint tests',len(t)*2,'least tangent slack',float(minimum),'exact law ratio',float(V/P),'upper slack in ulps',float(hi-S*V/P),flush=True)
def combine_checks():
    join=runpy.run_path('../combine.py')['join']
    files=[Path(f'{n}.row') for n in range(4,10)]
    with contextlib.redirect_stdout(io.StringIO()):
        z=join(files,4,9)
        assert z==''.join(f.read_text() for f in files)
        assert z==join(files+files,4,9)
        bad=Path('altered.txt')
        def reject(f):
            try: join(f,4,9)
            except (ValueError,ArithmeticError): pass
            else: raise AssertionError('accepted a bad range')
        reject(files[:-1])
        bad.write_text('4 1 2\n')
        reject(files+[bad])
        bad.write_text(f'4 {S-1} {S-1}\n')
        reject([bad]+files[1:])
        n,l,u=map(int,files[1].read_text().split())
        v=int(files[2].read_text().split()[-1])+1
        bad.write_text(f'5 {v} {u}\n')
        reject([files[0],bad]+files[2:])
        bad.write_text(files[1].read_text()+files[3].read_text())
        reject(files+[bad])
    print('combiner verified 4..9 + duplicated valid and five rejected cases')
for n in [4,5,6,7,8,9,11,17,32,55]:
    test_exact(n)
combine_checks()
