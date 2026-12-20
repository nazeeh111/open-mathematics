"""Norms in the fields of degrees twelve and four, with both places over 3."""
from collections import Counter
from functools import cache,lru_cache
from hashlib import sha256
from pathlib import Path
from math import prod
import json
import ortho_symbols as ray
import one_charges as ch
import one_cases as cases
import quartic

if not __debug__:
    raise SystemExit('Enable assertions.')

E=cases.E
CL=quartic.CL
L=ray.idempotent
MASS=(2,2,-4,-4,8,-10)
ACTION={i*pow(3,j,37)%37:(i-1,pow(3,j,728))for i in (1,2)for j in range(18)}
assert len(ACTION)==36


def word(v):
    return [0]+[v[CL[j]%len(v)]for j in range(1,37)]


def circle():
    for n in range(1,3**12):
        w=word([n//3**i%3 for i in range(12)])
        g=ray.mul(L,ray.put(w))
        if g and all(ray.power(g,728//p)!=L for p in (2,7,13)):break
    a=L
    log={}
    for i in range(728):
        assert a not in log
        log[a]=i
        a=ray.mul(a,g)
    assert a==L
    return log


TABLE=circle()


def pair(w):
    return tuple(TABLE.get(ray.mul(L,ray.sub(w,j)))for j in (1,2))


def turn(v,h,m=28):
    def one(t):
        i,k=ACTION[t%37]
        return v[i]*k%m
    return one(h),one(2*h)


@cache
def order(p):
    return next(i for i in range(1,37)if pow(p,i,37)==1)


@cache
def multiplication(n):
    # All structure constants in the integral period basis.
    a=[[k for k in range(1,37) if CL[k]%n==i]for i in range(n)]
    def row(b,c):
        v=Counter((x+y)%37 for x in b for y in c)
        return tuple(v[orb[0]]-v[0]for orb in a)
    return [[row(b,c)for c in a]for b in a]


def certificate(p,d,g,v):
    quartic.prime(p)
    assert order(p)==d and d in (1,3,9)
    n=4 if d==9 else 12
    assert len(g)==len(v)==n and all(0<=x<p for x in g)
    assert sum(g)%p==p-1
    assert len({tuple(g[i:]+g[:i])for i in range(n)})==n
    if d==1:
        z=ch.root(p)
        for i in range(n):assert sum(pow(z,k,p)for k in range(1,37)if CL[k]==i)%p==g[i]
    for i,row in enumerate(multiplication(n)):
        for j,coeff in enumerate(row):
            assert sum(a*b for a,b in zip(coeff,g))%p==g[i]*g[j]%p
    w=word(v)
    assert all(sum(a*b for a,b in zip(w,w[i:]+w[:i]))==sum(a*a for a in w)-p
               for i in (1,2,4,8,16,32))
    assert all(sum(a*b for a,b in zip(v,g[i:]+g[:i]))%p==0 for i in range(n//2))
    # Take the quotient of the two adjacent conjugates. It has
    # valuations +1 and -1 at the first and opposite embeddings.
    a=pair(w)
    assert None not in a
    u=turn(a,1<<(n//2-1),728)
    t=turn(a,1<<(n//2),728)
    v=tuple((x-y)%728 for x,y in zip(u,t))
    assert all(y%26==0 for y in v)
    return g,tuple(y//26 for y in v)


def read(path):
    out={}
    with Path(path).open()as f:
        for line in f:
            p,d,g,v=json.loads(line)
            assert p not in out
            out[p]=certificate(p,d,g,v)
    return out


def unpack(i,key):
    t=[167-((key>>(9*j))&511)for j in reversed(range(6))]
    return [167-MASS[i]**2-6*sum(t)]+[t[CL[j]%6]for j in range(1,37)]


def scale(t,h):
    return [t[j*h%37]for j in range(37)]


def conv(a,b):
    return [sum(x*b[k-i]for i,x in enumerate(a))for k in range(37)]


def choices(t,ps,fixed,certs):
    # First locate the primes with positive valuation. For p of
    # order nine use the norm down to the field of degree four.
    output={(0,0)}
    for p,e in Counter(ps).items():
        d=order(p)
        if d not in (1,3,9):continue
        g,gen=certs[p]
        n=len(g)
        u=t
        if d==9:
            assert e%3==0
            e//=3
            u=conv(conv(t,scale(t,16)),scale(t,16*16))
        roots=[j for j in range(n//2)
               if (u[0]+sum(g[(j+h)%n]*u[pow(2,h,37)]for h in range(n)))%p==0]
        assert 0<len(roots)<=e
        k=e-len(roots)+1
        stride=3 if fixed or d!=1 else 1
        if p%3==2 and (len(roots)==1 or k==1):stride*=2
        for j in roots:
            x,y=turn(gen,pow(2,-j,37))
            output={((a+r*x)%28,(b+r*y)%28)
                    for a,b in output for r in range(-3*k,3*k+1,stride)}
    return output


@lru_cache(maxsize=40000)
def target(y):
    v=[2*int(z)-9 for z in y.zfill(13)]
    a=[v[12]]+word(v)[1:]
    return tuple(-3*x%28 if x is not None else None for x in pair(a))


def reduce_rows(tag,rows,primes,certs):
    @cache
    def domain(key,r,fixed):
        v=choices(unpack(tag,key),primes[key],fixed,certs)
        return {turn(a,1<<r)for a in v}
    def allowed(goal,key,r,fixed):
        return any((goal[0]is None or goal[0]==a)and(goal[1]is None or goal[1]==b)
                   for a,b in domain(key,r,fixed))
    for line in rows:
        p=line.split()
        if p[0]=='done':break
        if p[0]=='b':
            yield line
            continue
        assert p[0]=='m'
        k=int(p[3])
        r,div,x,y=map(int,p[5:])
        goal=target(p[4])
        assert (None in goal)==bool(div)
        f=x and allowed(goal,k,r,True)
        m=(y if div else y&1)and allowed(goal,k,r,False)
        if f or m:yield ' '.join([*p,str(int(f)),str(int(m))])+'\n'
