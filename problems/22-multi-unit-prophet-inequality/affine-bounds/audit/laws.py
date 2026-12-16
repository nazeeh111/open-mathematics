"""Test the quantitative theorem on earlier certificates without the word game.

Construct actual visit masses at the shorter horizon and bound every
coverage layer using convexity of the difference on each linear interval.
At the longer horizon solve the full Bellman recursion on an ordinary law.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from gzip import open as zipped
from itertools import product
from math import comb,isqrt,gcd
from pathlib import Path
import json
import sys
if not __debug__:raise SystemExit("assertions required")

def lcm(x,y):return x//gcd(x,y)*y
@lru_cache(None)
def benchmark(k,n,x):
    # Returns value and derivative of the truncated binomial count.
    a,b=x.as_integer_ratio()
    left=sum((k-i)*comb(n,i)*a**i*(b-a)**(n-i) for i in range(k))
    slope=sum(comb(n-1,i)*a**i*(b-a)**(n-1-i) for i in range(k))
    return k-F(left,b**n),F(n*slope,b**(n-1))

def ratio(k,N,record):
    t=record['n']
    values=defaultdict(F)
    for prob,_,mult in record['dual']:
        q=F(prob)
        assert 0<q<=1 and mult>0
        values[q]+=F(mult,record['scale'])/benchmark(k,t,q)[0]
    probUnit=valueUnit=1
    for q,w in values.items():
        probUnit=lcm(probUnit,q.denominator)
        valueUnit=lcm(valueUnit,w.denominator)
    level=sum(int(v*valueUnit) for v in values.values())
    law=[]
    old=0
    for q,w in sorted(values.items()):
        mass=int(q*probUnit)-old
        law.append((mass,level))
        old+=mass
        level-=int(w*valueUnit)
    law.append((probUnit-old,level))
    assert level==0 and all(p>=0 and y>=0 for p,y in law)
    assert sum(p for p,_ in law)==probUnit
    V=[0]*(k+1)
    factor=1
    for i in range(N):
        V=[0]+[sum(p*max(V[j],V[j-1]+factor*y) for p,y in law) for j in range(1,k+1)]
        factor*=probUnit
    offline=sum(w*benchmark(k,N,q)[0] for q,w in values.items())
    assert offline>0
    return F(V[k],valueUnit*factor)/offline

def lines(k,t,r):
    m=t-k
    size=r['scale']
    A=r['primal']
    assert len(A)==k*m and all(0<=a<=size for a in A)
    def corner(i,j):
        if i<0:return size
        if j<0:return 0
        return A[i*m+j]
    previous={(0,0):size}
    knots=defaultdict(int)
    for i in range(k):
        for j in range(m):
            yes=corner(i,j)-corner(i,j-1)
            no=corner(i-1,j)-corner(i,j)
            assert min(yes,no)>=0
            w=yes+no
            assert previous[i,j]==w
            if w>0:knots[F(yes,w)]+=w
            previous[i+1,j]=previous.get((i+1,j),0)+yes
            previous[i,j+1]=previous.get((i,j+1),0)+no
    forced=sum((k-i)*previous[i,m] for i in range(k))
    assert forced>=0
    knots[F(1)]+=forced
    c,s=F(0),F(sum(knots.values()),size)
    left=F(0)
    for right,w in sorted(knots.items()):
        if left<right:yield left,right,c,s
        s-=F(w,size)
        c+=right*F(w,size)
        left=right
    assert c==k and s==0

def covers(k,n,pieces,r):
    # On [a,b] the gap is c+s*x-r*B(x). At endpoints derivative tests
    # suffice outside a bracket for the minimum. Use an interior tangent
    # to bound the remaining interval.
    for a,b,c,s in pieces:
        def at(x):
            value,d=benchmark(k,n,x)
            return c+s*x-r*value,s-r*d
        va,da=at(a)
        vb,db=at(b)
        if min(va,vb)<0:return False
        if da>=0 or db<=0:continue
        for i in range(65):
            mid=(a+b)/2
            v,d=at(mid)
            if v<0:return False
            if v>=abs(d)*(b-mid):break
            if d>0:b=mid
            else:a=mid
        else:raise ArithmeticError('bracket')
    return True

def uniform(n):
    # Two different calculations on the same law, with ties.
    x,y=0,0
    for _ in range(n):
        x,y=sum(max(x,v) for v in range(3))*F(1,3),sum(max(y,x+v) for v in range(3))*F(1,3)
    p=F(sum(sum(sorted(path)[-2:]) for path in product(range(3),repeat=n)),3**n)
    assert p==sum(benchmark(2,n,q)[0] for q in (F(1,3),F(2,3)))
    return y,p

def test(path):
    assert uniform(4)==(F(26,9),F(250,81)) and uniform(5)==(F(256,81),F(272,81))
    assert F(117,125)<F(16,17)
    keys={}
    names=['triangle/certificates','through20/certificates',
           'horizon21/supplement','horizon22/certificates']
    for name in names:
        with zipped(path/(name+'.json.gz'),'rt') as f:
            for r in json.load(f):
                key=(r['k'],r['n'])
                assert key not in keys
                keys[key]=r
    assert len(keys)==162
    done=0
    for (k,t),rec in sorted(keys.items(),key=lambda i:i[0][::-1]):
        if t >= k+12:continue
        n=t+1
        upper=ratio(k,n,rec)
        parts=list(lines(k,t,rec))
        for source in [t,t+1]:
            if source!=t and (k,source) in keys:
                upper=min(upper,ratio(k,n,keys[k,source]))
            # d = sqrt(k/(n*(n-k))). Use separate upward roundings.
            U=10**14
            d=isqrt(k*U**2//(n*(n-k)))+1
            required=F(1+(U*upper).numerator//(U*upper).denominator,U)+F(d,400*t*U)
            if covers(k,t,parts,required):
                done+=1
                break
        else:
            print('unseparated',k,t,flush=True)
    print('Original-law checks',done,'of',sum(1 for k,t in keys if t<k+12))
    assert done==sum(1 for k,t in keys if t<k+12)

if __name__=='__main__':test(Path(sys.argv[1]))
