from itertools import product
from collections import Counter, defaultdict
from math import gcd
def parse(s):
    return tuple(1 if c=='+' else -1 for c in s)
def signs(s):
    return ''.join('+' if c==1 else '-' if c==-1 else '0' for c in s)
def neg(x):
    return tuple(-i for i in x)
def perp(x,y):
    return neg(y[::-1]), x[::-1]
def lag(x,t):
    return sum(a*b for a,b in zip(x,x[t:]))
def lagpair(x,y):
    return tuple(lag(x,t)+lag(y,t) for t in range(1,len(x)))
def conv(x,y):
    z=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                z[i+j]+=a*b
    return tuple(z)
def mul(c,a,mod):
    return tuple((c*v)%mod for v in a)
def trim(x,p):
    x=[v%p for v in x]
    while x and not x[-1]:
        x.pop()
    return tuple(x)
def divide(a,b,p):
    a=trim(a,p)
    b=trim(b,p)
    q=[0]*(len(a)-len(b)+1)
    while a and len(a)>=len(b):
        k=len(a)-len(b)
        q[k]=a[-1]*pow(b[-1],-1,p)%p
        a=trim(a[:k]+tuple(u-q[k]*v for u,v in zip(a[k:],b)),p)
    return tuple(q),a
def pgcd(a,b,p):
    while b:
        a,b=b,divide(a,b,p)[1]
    return mul(pow(a[0],-1,p),a,p)
def filter_of(x,y,p):
    common=pgcd(x,y,p)
    a,r=divide(x,common,p)
    b,t=divide(y,common,p)
    assert not (r or t)
    c=pow(a[0],-1,p)
    a,b=mul(c,a,p),mul(c,b,p)
    assert len(a)==len(b)
    lam=pow(b[-1],-1,p)
    assert mul(lam,b,p)==a[::-1] and (1+lam*lam)%p==0
    assert pgcd(a,a[::-1],p)==(1,)
    return a,lam
def accepts(f,x,y,p):
    w,lam=f
    return mul(1,conv(x,w[::-1]),p)==mul(lam,conv(y,w),p)
def load():
    pairs=defaultdict(set)
    for line in open('bases.txt'):
        x,y=map(parse,line.split())
        assert not any(lagpair(x,y))
        assert len(x)==len(y)
        assert (x,y) not in pairs[len(x)]
        pairs[len(x)].add((x,y))
    return pairs
def filters(pairs,p):
    fs=defaultdict(set)
    for x,y in pairs:
        f=filter_of(x,y,p)
        assert accepts(f,x,y,p)
        fs[f].add((x,y))
    return fs
if __name__=='__main__':
    pairs=load()
    for p in (5,13):
        fs=filters(pairs[2*p],p)
        print('prime',p,'bases',len(fs),'degrees',Counter(len(a)-1 for a,l in fs),'multiplicity',Counter(map(len,fs.values())))
    for q in sorted(pairs):
        for d in range(2,q):
            if q%d: continue
            def sparse(x):
                return sum((x[i:i+d]+(0,)*d for i in range(0,len(x),d)),())
            for x,y in sorted(pairs[q]):
                u,v=sparse(x),sparse(y)
                if any(lagpair(u,v)):
                    print('first unpacking failure',q,d,signs(x),signs(y),lagpair(u,v))
                    raise SystemExit
