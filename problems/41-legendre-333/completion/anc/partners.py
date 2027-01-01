"""Classify all partners of the four-switch candidates, using only integers."""
from four import probe,invert,corr,conv,SPECIAL,HERE,main
from math import isqrt,prod,gcd
from itertools import product,combinations
from collections import Counter
import json
if not __debug__:raise RuntimeError('Run with assertions on.')

def data(name):return json.loads((HERE/name).read_bytes())

def four_supports():
    # 81 times the squared modulus of the four marks is at most 668.
    # Cauchy is unnecessary here. Use the same integer probes as in four.py.
    c=corr(probe())
    probes=[[c[(k*i)%37]for i in range(37)]for k in range(1,19)]
    remain=set()
    for a,b in combinations(range(2,37),2):
        if all(81*(4*p[0]+2*(p[1]+p[b-a]-p[a]-p[b]-p[a-1]-p[b-1]))<=668*p[0]for p in probes):
            remain.add((a,b))
    orbit=set()
    for i,j,k,l in ((0,1,2,4),(2,4,0,1)):
        for s,t in ((i,j),(j,i)):
            r=pow(t-s,-1,37)
            orbit.add(tuple(sorted(((k-s)*r%37,(l-s)*r%37))))
    assert remain==orbit and len(orbit)==4
    print('Negative marks after normalization',sorted(orbit))

def prime_set():
    proved={i for i in range(2,10000) if all(i%j for j in range(2,isqrt(i)+1))}
    count=0
    for p,a,fs in data('primes.json'):
        assert type(p)is int and type(a)is int and p not in proved
        assert 1<a<p and all(type(j)is int and j in proved for j in fs) and prod(fs)==p-1
        assert pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//r,p)-1,p)==1 for r in set(fs))
        count+=1;proved.add(p)
    assert count==644
    print('Lucas certificates',count)
    return proved

def value(x,r,m):
    out=0
    for v in reversed(x):out=(r*out+v)%m
    return out

def places(t,p,e):
    # Choose the first generator in a fixed order and pair it with its inverse.
    m=p**e
    for a in range(2,p):
        z=pow(a,(p-1)//37*p**(e-1),m)
        if z%p!=1:break
    assert z%p!=1 and pow(z,37,m)==1
    total=0
    for j in range(1,19):
        r=pow(z,j,m);s=pow(r,-1,m)
        h=value(t,r,m)
        assert h==value(t,s,m)
        k=0
        while k<e and h%p==0:
            h//=p;k+=1
        if k:
            total+=k
            yield p,r,s,k
    assert total==e

def check_at_73(t,q,roots):
    assert q%73**2==0 and q%73**3 and len(roots)==2 and len(set(roots))==2
    for u in roots:
        assert type(u)is int and 0<=u<73 and u!=2
        a,b=1,0
        x=y=0
        for v in t:
            x+=v*a;y+=v*b
            a,b=-b%73,(a+u*b)%73
        assert (a,b)==(1,0) and x%73==y%73==0

def orientations(parts):
    for choice in product(*(range(k+1)for p,r,s,k in parts)):
        opposite=tuple(k-v for v,(p,r,s,k)in zip(choice,parts))
        if choice<=opposite:yield choice

def divides(v,parts,choice):
    for a,(p,r,s,e) in zip(choice,parts,strict=True):
        if value(v,r,p**a) or value(v,s,p**(e-a)):return False
    return True

def valid(x):return len(x)==37 and sum(x)==1 and all(type(v)is int and v%2 and abs(v)<=9 for v in x)

def check_partner(y,t):
    assert valid(y)
    v=[(u+1)//2 for u in y]
    assert corr(v)==[c+5 for c in t]
    return v

def check(margins):
    prime=prime_set()
    cert=data('witnesses.json')
    assert len(cert)==len(margins)==269
    results=[];masses=Counter();counts=Counter()
    for j,(v,proof) in enumerate(zip(margins,cert)):
        x=[a+9*b for a,b in zip(v,SPECIAL)]
        old=[a-9*b for a,b in zip(v,SPECIAL)]
        assert valid(x) and valid(old) and corr(x)==corr(old)
        t=[(668*(k==0)+1-u)//4 for k,u in enumerate(corr(x))]
        assert sum(t)==176 and all(4*b+a==668*(k==0)+1 for k,(a,b)in enumerate(zip(corr(x),t)))
        inverse,q=invert(t)
        assert q%37==1
        if type(proof)is int:
            d=proof
            assert 1<d<q and q%d==0 and gcd(d,q//d)==1 and d%37!=1
            counts['coprime']+=1
            continue
        factors,witnesses=proof
        if factors=='inert':
            check_at_73(t,q,witnesses);counts['at 73']+=1
            continue
        counts['split']+=1
        assert len(factors)==len({p for p,e in factors})
        assert all(type(p)is int and p in prime and p%37==1 and type(e)is int and e>0 for p,e in factors)
        assert prod(p**e for p,e in factors)==q
        parts=[row for p,e in factors for row in places(t,p,e)]
        for w,choice in zip(witnesses,orientations(parts),strict=True):
            assert len(w)==37 and all(type(x)is int for x in w)
            if sum(w)==1:
                partner=check_partner(w,t)
                assert divides(partner,parts,choice) or divides(partner[:1]+partner[:0:-1],parts,choice)
                results.append([j,x,w]);counts['partners']+=1
            else:
                assert not sum(w) and divides(w,parts,choice)
                z=conv(inverse,corr(w))
                assert all(a%q==0 for a in z)
                h=[a//q for a in z]
                mass=sum(map(abs,h))
                assert h[0]==4 and not sum(h) and mass>16
                masses[mass]+=1
                counts['impossible']+=1
    print('Checks',dict(counts),'masses',sorted(masses.items()))
    assert counts==Counter(coprime=157,split=110,partners=6,impossible=329,**{'at 73':2})
    assert results==data('margins.json')
    return results

if __name__=='__main__':
    four_supports()
    check(main())
