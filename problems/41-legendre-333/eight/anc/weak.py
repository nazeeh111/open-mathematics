"""Check coincidences of the spectrum of the signed disagreements.

For every one of the fourteen 37-column records, assign the eight
signed sites to rows modulo three. Repetition within one column is
allowed. Any remaining array must pass the independent integer checks
in retained.py and units.py. This file uses no factorization library.
"""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import json
import margins
import retained as R
import units as U

if not __debug__:raise RuntimeError("Enable assertions.")
HERE=Path(__file__).resolve().parent


def profiles():
    # Try every signed three-class total for the agreements. Permutation
    # of these three rows is induced by a common affine change of indices.
    out={}
    for i,j in product(range(-4,5),repeat=2):
        v=(i,j,-i-j)
        if sorted(v)!=list(v) or U.mass(v)>8:continue
        z=set()
        for u,w in product(range(-15,16),repeat=2):
            b=(u,w,1-u-w)
            if U.energy(b)+U.energy(v)!=223:continue
            if all((c+d)%2 for c,d in zip(b,v)):z.add(b)
        if z:out[v]=z
    assert len(out)==6 and all(len(G)==2 for G in out.values())
    return out


def tests(index,p,m,three):
    n=[p[:4].count(i)-p[4:].count(i) for i in range(37)]
    c=margins.ac(n)
    assert [u for u in range(1,37)
            if all((v-c[i*u%37])%3==0 for i,v in enumerate(c))]==[1,36]
    # Every row lift has both a missing column displacement and one
    # occurring just once among directed pairs of distinct columns.
    cnt=[sum((i-j)%37==d for i,j in product(p,p))for d in range(1,37)]
    assert 0 in cnt and 1 in cnt
    assert len(set(p[:4]+p[4:]))>=6
    sizes=Counter()
    cases=set()
    for ts in product(range(3),repeat=8):
        if any(p[i]==p[i-1]and ts[i]<ts[i-1]for i in range(1,8)):continue
        u=tuple(ts[:4].count(t)-ts[4:].count(t)for t in range(3))
        if u not in three:continue
        sizes[u]+=1
        v=Counter()
        for j,(r,t)in enumerate(zip(p,ts)):
            k=r+37*((t-r)%3)
            v[k]+=1 if j<4 else -1
        assert sum(map(abs,v.values()))==8
        c=Counter()
        for (i,h),(j,k) in product(v.items(),repeat=2):
            if (j-i)%3==1:c[(j-i)%37]+=h*k
        if any((c[j]-c[-j%37])%3 for j in range(1,19)):continue
        row=tuple(sorted(v.items()))
        assert row not in cases
        cases.add(row)
        # The norm of the projection of the partner at a cube root.
        # Nonzero modulo 37 makes its two 36th powers equal to 1.
        for b in three[u]:
            r=(3*U.energy(b)-1)//2
            assert r in (307,325) and r%37
    return sum(sizes.values()),cases


def verify(f):
    data=json.loads(Path(f).read_bytes())
    primes=U.prime_list(data['primes'])
    three=profiles()
    open_cases=set()
    columns=[]
    sizes=[]
    for i,p,m,_,_ in margins.prescribed_codes():
        columns.append(tuple(m))
        n,words=tests(i,p,m,three)
        sizes.append(n)
        open_cases.update((i,a)for a in words)
    assert len(open_cases)==10
    print('Sorted triples including ties',sum(sizes),sizes)
    kinds=Counter()
    for i,pairs,q,*r in data['cases']:
        row=tuple(map(tuple,pairs))
        open_cases.remove((i,row))
        x=[0]*111
        for j,c in row:x[j]=c
        assert U.mass(x)==8 and sum(x)==0
        t=U.target(x)
        assert R.mixed_norm(t)==q and 270**36<=q<=334**36 and gcd(q,666)==1
        assert r[0] in ('fixed','order','norm','symbol')
        assert not R.certify(x,t,q,primes,R.margin_norm(columns[i]),r)
        kinds[r[0]]+=1
    assert not open_cases
    assert kinds==dict(fixed=5,order=1,norm=3,symbol=1)
    print('Ten exclusions',dict(kinds),'additional prime certificates',len(data['primes']))


if __name__=='__main__':verify(HERE/'weak.json')
