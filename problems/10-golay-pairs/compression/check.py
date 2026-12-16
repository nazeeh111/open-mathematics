"""Small exhaustive controls for order-preserving support compression.

Test the geometric characterization on every normalized mirror mask.
Separately enumerate binary rows by ordinary aperiodic lag vectors. In
this test no mirror, geometry or algebraic filter is used to find pairs.
"""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

from collections import Counter, defaultdict
from itertools import groupby
import argparse

def support(m,v):
    return sorted(i if v>>i&1 else 2*m-1-i for i in range(m))

def differences(s):
    image={}
    for i,a in enumerate(s):
        for j in range(i+1,len(s)):
            d=s[j]-a
            if image.setdefault(d,j-i)!=j-i:
                return False
    return True

def profile(n,s):
    assert len(s)*2==n
    a=set(s)
    runs=[len(list(g)) for _,g in groupby(i in a for i in range(n))]
    assert runs==runs[::-1] and len(runs)%2==0
    if len(runs)==2:
        return 'regular'
    u,r=runs[:2]
    if u>r+1 or len(set(runs[1:-1]))!=1:
        return 'other'
    if u==r:
        return 'regular'
    return 'truncated'

def geometry(m):
    counts=Counter()
    for v in range(1,1<<m,2):
        s=support(m,v)
        kind=profile(2*m,s)
        assert differences(s)==(kind!='other')
        counts[kind]+=1
    total=1+sum(1 for r in range(1,m) for q in range(1,m//r+1)
                if 1<=m-q*r<=r+1)
    assert counts['regular']+counts['truncated']==total
    assert counts['regular']==sum(m%d==0 for d in range(1,m+1))
    return [counts[k] for k in ('regular','truncated','other')]

def rows(n):
    # Normalize first entries to +1 by independent negation only.
    groups=defaultdict(list)
    for a in range(0,1<<n,2):
        values=tuple(n-d-2*(((a^(a>>d))% (1<<(n-d))).bit_count()) for d in range(1,n))
        groups[values].append(a)
    counts=Counter()
    for k,aa in groups.items():
        bb=groups.get(tuple(-d for d in k),[])
        for a in aa:
            for b in bb:
                x=[1-2*((a>>i)&1) for i in range(n)]
                y=[1-2*((b>>i)&1) for i in range(n)]
                for d in range(1,n):
                    assert sum(x[i]*x[i+d]+y[i]*y[i+d] for i in range(n-d))==0
                s=[i for i in range(n) if x[i]==y[i]]
                assert all((x[i]==y[i])!=(x[n-1-i]==y[n-1-i]) for i in range(n))
                # Check every cyclic interval for both choices of the
                # agreement color, using the actual positions.
                for sites in (s,[n-1-i for i in s]):
                    m=n//2
                    for d in range(3,n-1,2):
                        r=d//2
                        starts=[u for u in range(d)
                                if all((i-u)%d<=r for i in sites)]
                        if starts:
                            if d<=m:
                                assert (m,d)==(5,3)
                            else:
                                assert d==m+1
                                assert all((i in s)==(i//r%2==0) for i in range(n))
                kind=profile(n,s)
                assert differences(s)==(kind=='regular')
                if differences(s):
                    # Recover a binary pair and test all ordinary lags.
                    p=[x[i] for i in s]
                    r=[x[n-1-i] for i in s]
                    for d in range(1,n//2):
                        assert sum(p[i]*p[i+d]+r[i]*r[i+d] for i in range(n//2-d))==0
                counts[kind]+=1
    return [counts[k] for k in ('regular','truncated','other')]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-half',type=int,default=16)
    p.add_argument('--row-length',type=int,default=16)
    a=p.parse_args()
    print('n test regular truncated other')
    for m in range(1,a.max_half+1):
        print(2*m,'mirror',*geometry(m))
    for n in range(2,a.row_length+1,2):
        print(n,'binary',*rows(n))
