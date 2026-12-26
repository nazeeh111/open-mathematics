"""The weight-seven exception at length 111. Run with Python 3.10 or later.

Use no library for field arithmetic. Reconstruct both the norm and the
binary inverse independently of the program that found the short vectors.
"""
from collections import Counter
from itertools import product
from math import comb, prod
from pathlib import Path
import json

from separation import primality, require, valuation
from agreements111 import mixed_norm

BOOK=Path(__file__).resolve().parents[1]/'evidence'/'seven-columns.json'


def columns():
    # Enumerate the row totals of the two original odd words first.
    by_energy={}
    for a,b in product(range(-21,22,2),repeat=2):
        r=a,b,1-a-b
        by_energy.setdefault(sum(t*t for t in r),[]).append(r)
    totals={}
    for e,u in by_energy.items():
        for a,b in product(u,by_energy.get(446-e,[])):
            x=tuple((i+j)//2 for i,j in zip(a,b))
            if sum(map(abs,x))>7:continue
            totals.setdefault(x,set()).add(tuple(i-j for i,j in zip(a,x)))
    require({tuple(sorted(x)) for x in totals}=={(-3,2,2),(-1,0,2),(0,0,1)},'row totals')
    require({abs(y[0]) for y in totals[-3,2,2]}=={2},'central case')
    def candidates(s):
        return [r for r in product(range(-3,4),repeat=3) if sum(r)==s]
    # Every common permutation of the three coordinates is affine.
    # Sort the three rows of each 3-by-3 array. Also allow j -> -j.
    out=set()
    for a,b,c in product(candidates(1),candidates(0),candidates(0)):
        if sum(map(abs,a+b+c))!=7:continue
        if (b[1]+2*b[2]-c[1]-2*c[2])%3:continue
        if tuple(map(sum,zip(a,b,c))) not in totals:continue
        out.add(min(tuple(sorted(zip(a,b,c))),tuple(sorted(zip(a,c,b)))))
    require(len(out)==15,'number of column patterns')
    return out


def independent_norm(t):
    # Multiply all 36 conjugates, with cyclic reduction first.
    a=[1]+[0]*110
    for i in range(1,56):
        if not i%3 or not i%37:continue
        b=[(j*i%111,k) for j,k in enumerate(t) if k]
        a=[sum(k*a[h-j] for j,k in b) for h in range(111)]
    # Phi_111 = (1+X^37+X^74)/(1+X+X^2).
    # A cyclic array has zero mixed component iff it is the sum of
    # a row function and a column function. Take one rectangle difference.
    n=a[0]-a[37]-a[75]+a[1]
    a[0]-=n
    require(all(a[i]+a[0]==a[37*(i%3)]+a[75*i%111] for i in range(111)),'scalar norm')
    q,r=divmod(n,3**36)
    require(not r and q>0,'norm division')
    return q


def divides(a,f,p):
    b=a[:]
    d=len(f)-1
    while len(b)>d:
        h=b.pop()
        for j in range(d):b[j-d]=(b[j-d]-h*f[j])%p
    return not any(k%p for k in b)


def roots(t,p,ff):
    d=1 if p%111==1 else 2
    require(pow(p,d,111)==1 and len(set(map(tuple,ff)))==len(ff),'residue degree')
    pairs=[]
    for f in ff:
        require(len(f)==d+1 and f[-1]==1 and f[0]!=0 and
                all(type(c) is int and 0<=c<p for c in f),'factor')
        # In degree two explicitly test irreducibility by the discriminant.
        if d==2:require(pow((f[1]**2-4*f[0])%p,(p-1)//2,p)==p-1,'irreducible')
        for h in (3,37,111):
            require(divides([-1]+[0]*(h-1)+[1],f,p)==(h==111),'order 111')
        require(divides(t,f,p),'vanishing')
        g=[c*pow(f[0],-1,p)%p for c in reversed(f)]
        require(g in ff and (g==f)==(p%111==110),'reciprocal')
        if f<g:pairs.append((p,f,g))
    return d*len(ff),pairs


def preimage(x):
    # Solve binary equations x*v = b together with the two zero margins.
    n=111
    equations=[sum((x[i-j]%2)<<j for j in range(n))|(1<<(n+i)) for i in range(n)]
    for m in (3,37):
        equations.extend(sum(1<<i for i in range(j,n,m)) for j in range(m))
    for j in range(n):
        a=next(k for k in range(j,len(equations)) if equations[k]>>j&1)
        equations[j],equations[a]=equations[a],equations[j]
        for k,u in enumerate(equations):
            if k!=j and u>>j&1:equations[k]^=equations[j]
    require(all(r%(1<<n)==1<<j for j,r in enumerate(equations[:n])),'unique binary preimage')
    def weight(b):
        mask=sum((u%2)<<j for j,u in enumerate(b))
        v=[((r>>n)&mask).bit_count()%2 for r in equations[:n]]
        require(all(sum(v[i::d])%2==0 for d in (3,37) for i in range(d)),'binary margins')
        require(all((sum(x[i-j] for j,r in enumerate(v) if r)-b[i])%2==0
                    for i in range(n)),'binary convolution')
        return sum(v)
    return weight


def check(cols,data,prove):
    rows=list(zip(*cols))
    x=[0]*111
    for j,c in zip((0,1,-1),cols):
        for r,v in enumerate(c):x[(37*r+75*j)%111]=v
    t=[334*(i==0)-sum(x[j]*x[j-i] for j in range(111)) for i in range(111)]
    n=independent_norm(t)
    require(n==mixed_norm(dict(zip((0,1,-1),cols))) and n%3,'norm comparison')
    if data==[]:
        require(rows==[(-3,0,0),(2,0,0),(2,0,0)] and n==103**36,'central pattern')
        prove(103)
        require(pow(3,9,37)==36 and pow(103,6,111)==73,'decomposition groups')
        return 'central',0,None
    if len(data)==1:
        tag,p,*rest=data[0]
        prove(p)
        k=valuation(n,p,n.bit_length())
        require(p%111==110 and k,'self-conjugate prime')
        if tag=='bad':
            require(k%2==1 and not rest,'odd exponent')
        else:
            require(tag=='double' and len(rest)==1 and
                    roots(t,p,rest[0])[0]>k,'too many quadratic factors')
        return tag,0,None
    raw,groups=data
    e=valuation(n,37,n.bit_length())
    require(e<=2 and prod(p**k for p,k,_ in raw)*37**e==n,'all factors')
    require(len({p for p,k,_ in raw})==len(raw),'distinct primes')
    tests=[]
    for p,k,ff in raw:
        prove(p)
        size,pairs=roots(t,p,ff)
        require(k>=1 and p%111 in (1,38,73) and size==2*k,'simple divisors')
        tests.extend(pairs)
    weight=preimage(x)
    todo=set(product((0,1),repeat=len(tests)))
    count=len(todo)
    require(count==2*len(groups),'number of conjugate pairs')
    low=None
    for v in groups:
        require(len(v)==111 and all(type(a) is int for a in v),'vector')
        for b in (v,v[:1]+v[:0:-1]):
            require(all(sum(b[i::d])==0 for d in (3,37) for i in range(d)),'margins')
            require(all((b[j]-b[j-37])%3==0 for j in range(111)),'Taylor condition at 3')
            for r in range(3):
                for j in range(1,e+1):
                    require(sum(comb(i%37,j)*b[i] for i in range(r,111,3))%37==0,
                            'Taylor condition at 37')
            choices=[[i for i,f in enumerate(pair) if divides(b,f,p)] for p,*pair in tests]
            require(all(choices),'missing prime')
            todo.difference_update(product(*choices))
            gap=285*weight(b)-sum(a*a for a in b)
            require(gap>0,'vector inequality')
            low=gap if low is None else min(low,gap)
    require(not todo,'uncovered assignment')
    return 'vectors',count,low


def verify(book=BOOK):
    data=json.loads(book.read_bytes())
    prove=primality(data['lucas'])
    remaining=columns()
    counts=Counter()
    total=0
    gaps=[]
    for (a,b,c),case in data['cases']:
        key=min(tuple(sorted(zip(a,b,c))),tuple(sorted(zip(a,c,b))))
        require(all(len(v)==3 and all(type(h) is int for h in v) for v in (a,b,c)),'column length')
        remaining.remove(key)
        label,n,g=check((a,b,c),case,prove)
        counts[label]+=1
        total+=n
        if g is not None:gaps.append(g)
    require(not remaining,'missing columns')
    print('Seven at 111',dict(counts),'assignments',total,'minimum gap',min(gaps))


if __name__=='__main__':verify()
