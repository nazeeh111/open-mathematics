"""Independent integer checks over the eight signed disagreement sites.
Only recorded exclusions are counted. Uncovered indices are reported.
"""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from math import prod,gcd
import json
import ninth,margins,smaller
import units as U
if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent


def mixed_norm(t):
    # The 36 real power sums by Ramanujan sums at conductor 111.
    # No division by 3 is made for a disagreement.
    trace=[(3*int(i%3==0)-1)*(37*int(i%37==0)-1)for i in range(111)]
    work=[1]+[0]*110
    sums=[0]
    coeff=[1]
    support=[(i,v)for i,v in enumerate(t)if v]
    for k in range(1,37):
        work=[sum(c*work[j-i] for i,c in support)for j in range(111)]
        tr=sum(x*y for x,y in zip(work,trace))
        assert tr%2==0
        sums.append(tr//2)
        u,r=divmod(-sum(sums[j]*coeff[k-j]for j in range(1,k+1)),k)
        assert r==0
        coeff.append(u)
    return coeff[-1]


@cache
def margin_norm(m):
    c=margins.ac(m)
    return smaller.norm(c)


def options(x,q,f,margin):
    # The signs of the allowed row profiles do not affect the residue
    # at 37. In the two applications Y(w,1) has norm 307 or 325.
    bits=U.relative_at_two(x)
    possible=[(a,())for a in product(range(-1,2),repeat=2)if U.norm2(a)==1]
    for p,e in f:
        if p%3==2:
            assert e%2==0
            choices=[((p**(e//2),0),())]
        else:
            g,_=U.eisen(p)
            choices=[(U.mul(U.power(g,i),U.power(U.star(g),e-i)),((p,i),))for i in range(e+1)]
        possible=[(U.mul(a,b),key+v) for a,key in possible for b,v in choices]
    codes=set()
    for (c,d),code in possible:
        assert U.norm2((c,d))==q
        if (c%2,d%2)!=bits:continue
        if (c+d-margin)%3 or (c%37,d%37)!=(1,0):continue
        codes.add(code)
    return [dict(code)for code in sorted(codes)]


def fixed_prime(p):
    d=U.degree(p)
    return d%2==0 and pow(p,d//2,111)==110


def certify(x,t,q,primes,m,row):
    method,*rest=row
    if method in ('order','fixed'):
        p=rest[0]
        assert p in primes and q%p==0
        e=U.valuation(q,p)
        if method=='order':
            assert len(rest)==1 and pow(p,e,111)!=1
        else:
            assert len(rest)==2 and fixed_prime(p)
            assert U.verify_factors(t,p,rest[1])>e
        return []
    f,*args=rest
    assert f and len(f)==len(dict(f))
    assert all(p in primes and e>=1 and pow(p,e,111)==1 for p,e in f)
    assert prod(p**e for p,e in f)==q
    vals=options(x,q,f,m)
    if method=='norm':
        assert not vals and not args
        return []
    assert vals and method in ('symbol','vectors')
    fixed,parts,valid,*tail=args
    factors=dict(f)
    mandatory=[]
    for p,polys in fixed:
        assert fixed_prime(p) and U.verify_factors(t,p,polys)==factors.pop(p)
        mandatory.extend((p,g)for g in polys)
    pairs=U.pairs_for(t,q,list(factors.items()),[],parts)
    choices=U.admissible(pairs,vals)
    assert len(valid)==len(choices)and set(map(tuple,valid))==choices
    if method=='symbol':
        assert not tail and not choices
        return []
    vecs,=tail
    assert len(vecs)==len(valid)>0
    weight=U.preimage(x)
    gaps=[]
    for bits,b in zip(valid,vecs):
        assert len(b)==111 and all(type(a)is int for a in b)
        assert all(sum(b[j::m])==0 for m in (3,37)for j in range(m))
        assert all(U.divides(b,g,p)for p,g in mandatory)
        for i,(p,h,g) in zip(bits,pairs):assert U.divides(b,g if i else h,p)
        gap=270*weight(b)-U.energy(b)
        assert gap>0
        gaps.append(gap)
    return gaps


def verify(path):
    data=json.loads(Path(path).read_bytes())
    primes=U.prime_list(data['primes'])
    words=list(ninth.classes())
    assert len(words)==184
    columns=[tuple(m) for i,p,m,k,h in margins.prescribed_codes()]
    absent=set(range(len(words)))
    summary=Counter()
    gaps=[]
    for j,short,q,*row in data['cases']:
        absent.remove(j)
        k,v,count=words[j]
        assert list(map(list,v))==short
        x=[0]*111
        for r,s in v:x[r]=s
        assert U.mass(x)==8
        t=U.target(x)
        assert 270**36<=q<=334**36 and gcd(q,666)==1 and mixed_norm(t)==q
        gaps.extend(certify(x,t,q,primes,margin_norm(columns[k]),row))
        summary[row[0]]+=1
    print('Verified',len(data['cases']),dict(summary),
          'vectors',len(gaps),'minimum gap',min(gaps,default=None))
    print('Remaining projections',len(absent),'signed placements',
          sum(words[j][-1] for j in absent))
    return absent


if __name__=='__main__':
    import sys
    if len(sys.argv)!=2:raise SystemExit("Supply a certificate path or run weak.py.")
    verify(Path(sys.argv[1]))
