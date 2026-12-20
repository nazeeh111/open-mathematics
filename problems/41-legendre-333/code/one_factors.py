"""Integer checks on the primitive norms and supplied prime divisors.

The full replay calls PARI/GP isprime on the distinct bases. Each line
corresponds to a primitive spectrum in increasing (projection,trit) order.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from math import prod
import subprocess

if not __debug__:
    raise SystemExit('Assertions must be enabled.')

CL={pow(2,i,37):i%6+1 for i in range(36)}
CL[0]=0
G=[[j for j in range(1,37) if CL[j]==k]for k in range(1,7)]


@cache
def coefficients():
    # Multiplication by W on the six period sums. Subtract the
    # coefficient at zero using 1 = -sum(periods).
    return [[[(CL[(s-j)%37],CL[-j%37]) for j in b] for b in G]
            for s in (1,2,4,8,16,32)]


def norm(w):
    a=[[sum(w[u]-w[v] for u,v in entry) for entry in row] for row in coefficients()]
    mult=d=1
    for k in range(5):
        if not a[k][k]:
            t=next((j for j in range(k+1,6) if a[j][k]),None)
            if t is None:return 0
            a[k],a[t]=a[t],a[k]
            mult=-mult
        z=a[k]
        for i in range(k+1,6):
            r=a[i]
            for j in range(k+1,6):
                q,rem=divmod(z[k]*r[j]-r[k]*z[j],d)
                assert rem==0
                r[j]=q
        d=z[k]
    return mult*a[-1][-1]


@cache
def splitting(g,residue):
    h=10+111*g
    if residue==3:return 1,False,True
    if residue==37:return 1,False,g==0
    D={pow(residue,k,333)for k in range(36)}
    H={pow(h,m,333)*v%333 for m in (0,1,2)for v in (1,73,260,332)}
    assert 1 in D and len(H)==12
    f=next(k for k in range(1,37) if pow(residue,k,333) in H)
    return f,332 in D,h in D


def classify(g,p,e):
    f,real,fixed=splitting(g,p if p in (3,37) else p%333)
    assert e%f==0
    if real and (e//f)%2:return -1
    if real or fixed:return 0
    return f


def unpack(g,n,line):
    if n<=0:
        assert line==b'-'
        return (),None
    if line[:1]==b'!':
        p=int(line[1:])
        assert p>=2 and n%p==0
        e=0
        while n%p==0:n//=p;e+=1
        assert classify(g,p,e)==-1
        return ((p,e),),None
    first=list(map(int,line.split()))
    k=prod(first)
    assert k and n%k==0
    ps=first+[n//k]
    assert ps==sorted(ps) and ps[0]>=2
    factors=tuple(Counter(ps).items())
    weak=[]
    for p,e in factors:
        f=classify(g,p,e)
        if f<0:return factors,None
        if f:weak.append((p,e,f))
    return factors,weak


def prime_check(values,evaluate=None):
    def default(query):
        data=('print('+query+')\n').encode('ascii')
        r=subprocess.run(['gp','-q','-f'],input=data,capture_output=True,check=True)
        assert not r.stderr
        return r.stdout.decode().strip()
    test=evaluate or default
    for i in range(0,len(values),512):
        v=values[i:i+512]
        assert all(type(p)is int and p>=2 for p in v)
        text=','.join(map(str,v))
        assert test('vecsum(apply(x->isprime(x),['+text+']))')==str(len(v))


def digest(s):
    return sha256(s).hexdigest()
