"""Recover ordinary sign rows from a word over F3 and test the original lags."""
from collections import Counter
from itertools import product
from pathlib import Path
from functools import cache
import sys

def add(x,y):
    """Positive and negative coefficient sets for addition modulo three."""
    p,n=x
    q,m=y
    return (p&~(q|m) | q&~(p|n) | n&m, n&~(q|m) | m&~(p|n) | p&q)

def shift(v,k):
    return (v[0]<<k,v[1]<<k)

def sign(v,b):
    return v[::-1] if b else v

def words(delays,edges,last):
    """Right-to-left first-column product of actual rotations and delays."""
    n=1+sum(delays)
    a=(1,0)
    b=sign((1<<delays[-1],0),last)
    for r,d in zip(reversed(edges),reversed(delays[:-1])):
        a,b=add(a,sign(b,1-r)), shift(add(sign(a,r),b),d)
    u,v=a[0]|a[1],b[0]|b[1]
    assert not (a[0]&a[1] or b[0]&b[1] or u&v)
    assert (u|v)==(1<<n)-1
    # Negative positions in X=C+E and Y=C-E
    return a[1]|b[1],a[1]|b[0]

def first_lag(n,x,y):
    """Nonzero value is half the ordinary combined autocorrelation."""
    for j in range(1,n):
        mask=(1<<(n-j))-1
        v=n-j-(((x^(x>>j))&mask).bit_count()+((y^(y>>j))&mask).bit_count())
        # At bit i the XOR counts unlike signs at i and i+j.
        if v:
            assert v%3==0
            return j,v
    return 0,0

def direct(n,x,y):
    def row(z):
        return [1-2*((z>>i)&1) for i in range(n)]
    a,b=row(x),row(y)
    for j in range(1,n):
        lag=sum(a[i]*a[i+j]+b[i]*b[i+j] for i in range(n-j))
        if lag:
            return j,lag//2
    return 0,0

@cache
def splits(delays):
    left=[1]
    for a in delays:
        left.append(left[-1] | left[-1]<<a)
    b=1
    spans=[]
    for j in reversed(range(1,len(delays))):
        b|=b<<delays[j]
        if b.bit_count()*left[j].bit_count()==1+sum(delays):
            spans.append((j,left[j].bit_count(),b.bit_count()))
    return tuple(reversed(spans))

def lift(delays,ell):
    """List all eight parameter presentations, with repetitions allowed."""
    s=len(delays)
    assert 0<=ell<1<<(s-2)
    for initial,last,transpose in product(range(2),repeat=3):
        edges=[initial]
        for i in range(s-2):
            edges.append(1^edges[-1]^((ell>>i)&1))
        if transpose:
            yield words(delays[::-1],[1-r for r in edges[::-1]],last)
        else:
            yield words(delays,edges,last)

def terminal(hit):
    a,b,*inside,h=hit
    delays=(a,*inside,b)
    assert 0<a<b and min(inside)>0
    n=1+sum(delays)
    assert n%2==0
    results=Counter()
    for x,y in lift(delays,h):
        j,v=first_lag(n,x,y)
        if not j:
            assert direct(n,x,y)==(0,0)
        results[j,v]+=1
    return n,splits(delays),results

def report(lines):
    bins={}
    for line in lines:
        if not line.startswith('hit '):
            continue
        n,h,r=terminal(tuple(map(int,line.split()[1:])))
        if n not in bins: bins[n]=Counter(),Counter()
        bins[n][0][h]+=1
        bins[n][1].update(r)
    for n,(splits_,regs) in bins.items():
        print(n,sum(splits_.values()),'no direct split',splits_[()],len(splits_),'types',
              sum(regs.values()),'presentations',regs[0,0],'exact',
              'first failures',len(regs),regs.most_common(6),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    for f in sys.argv[1:]:
        report(Path(f).read_text().splitlines())
