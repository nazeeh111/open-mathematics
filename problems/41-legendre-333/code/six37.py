"""One-sided H6 theorem for odd length-37 projections.

Recalculate the six-dimensional norms and all 37th-power symbols.
verify() checks explicit examples. Checking that they exhaust the
order-three catalogue is part of replay.py --catalog.
"""
from collections import Counter
from itertools import product
from math import gcd,prod
from pathlib import Path
import json

from four import determinant,entries,key
from separation import primality
from lift import demand,check

E=Path(__file__).resolve().parents[1]/'evidence'
C=[tuple(pow(2,i+6*j,37)for j in range(6))for i in range(6)]
Z=[next(k for k,j in enumerate(C) if v in j) for v in range(1,37)]
DIGITS=range(-9,10,2)


def conjproduct(x):
    a=[0]+[(1-x[k])//2 for k in Z]
    demand(sum(a)==18)
    t=[167*(j==0)-sum(a[i]*a[(i+j)%37]for i in range(37)) for j in range(37)]
    mat=[[sum(t[(u-v)%37]-t[-v]for v in c) for c in C]for u in (1,2,4,8,16,32)]
    return t,determinant(mat)


def inputs():
    table=list(map(int,(E/'cosines.txt').read_text().split()))
    period=[sum(table[1+9*j]for j in c) for c in C]
    out={}
    count=0
    for t in product(DIGITS,repeat=5):
        a=-sum(t)
        if abs(a)>9:continue
        x=t+(a,)
        if sum(u*u for u in x)>102 or any(x>x[i:]+x[:i] for i in range(1,6)):continue
        count+=1
        if any(abs(1000000+sum(x[j]*period[(j+k)%6]for j in range(6)))>25846028
               for k in range(6)):continue
        v,q=conjproduct(x)
        if q>0:out[key(x)]=(v,q)
    print('length 37, H6 first:',count,'rotations,',len(out),'norms')
    return out


def primary():
    # Compute the unit to the 36th power modulo 37 squared in the
    # coefficient basis 1,z,...,z^35, eliminating the last coefficient.
    def times(x,y):
        u=[0]*37
        for i,a in enumerate(x):
            for j,b in enumerate(y):u[(i+j)%37]+=a*b
        return [(t-u[-1])%1369 for t in u[:-1]]
    def exp(x,n):
        r=[1]
        while n:
            if n%2:r=times(r,x)
            n//=2
            if n:x=times(x,x)
        return r
    u=[1]
    for a in range(1,37):
        u=times(u,exp([1]*a,pow(a,4,37)))
    u=exp(u,36)
    demand(u[0]%37==1 and all(t%37==0 for t in u[1:]) and sum(u)%1369==1)


def symbol(p,t):
    # Use a root of t in the prime field. Replacing it by a power
    # corresponding to another member of H6 only permutes the test.
    for a in range(2,p):
        w=pow(a,(p-1)//37,p)
        if w!=1:break
    roots=[j for j in range(1,37) if sum(b*pow(w,i*j,p)for i,b in enumerate(t))%p==0]
    demand(len(roots)==6 and set(roots)=={roots[0]*i%37 for i in C[0]})
    g=pow(w,roots[0],p)
    k=1
    v=0
    for i in range(1,37):
        v=(g*v+1)%p
        k=k*pow(v,pow(i,4,37),p)%p
    t=pow(k,(p-1)//37,p)
    power=next(i for i in range(37) if pow(g,i,p)==t)
    return power


def screen():
    primary()
    obj=json.loads((E/'six37.json').read_text())
    prove=primality(obj['lucas'])
    shapes=inputs()
    demand(set(shapes)==set(obj['facs']) and len(shapes)==128)
    kept=set()
    split={}
    for word,(t,q) in sorted(shapes.items()):
        f=obj['facs'][word]
        demand(q==prod(f) and q%37)
        for p in f:prove(p)
        failed=False
        for p,e in Counter(f).items():
            d=next(i for i in range(1,37) if pow(p,i,37)==1)
            h=d//gcd(6,d)
            demand(e%h==0)
            if d%2==0 and (e//h)%2:failed=True
        if failed:continue
        kept.add(word)
        special=[p for p in f if pow(p,4,37)==1]
        if not special:continue
        demand(len(set(special))==len(special) and all(p%37==1 for p in special))
        # One root from each of the three conjugate pairs above p.
        triples=[(c,10*c%37,26*c%37) for c in (symbol(p,t) for p in special)]
        yes=0
        for eps in product((1,-1),repeat=3*len(special)):
            if sum(a*b for a,b in zip(eps,sum(triples,())))%37:continue
            demand(all(len(set(eps[i:i+3]))==1 for i in range(0,len(eps),3)))
            yes+=1
        demand(yes==2**len(special))
        split[word]=[v[0]for v in triples]
    demand(len(kept)==64 and len(split)==14)
    print('retained',len(kept),'split symbols',split)
    return kept


def canonical(x,y):
    # x is encoded by six noncentral values, y by one central and twelve.
    a=x*3;b=y[1:]
    return min((a[i:i+6],y[0]+b[i:]+b[:i])for i in range(12))


def records():
    return [tuple(line.split())for line in (E/'six-three.pairs').read_text().splitlines()]


def verify():
    kept=screen()
    data=records()
    demand(len(data)==len(set(data))==94 and len(set(x for x,y in data))==61)
    for x,y in data:
        demand((x,y)==canonical(x,y) and x in kept)
        a,b=entries(x),entries(y)
        demand(len(a)==6 and len(b)==13)
        f=[1]+[a[i]for i in Z];g=[b[0]]*37
        for i in range(36):g[pow(2,i,37)]=b[1+i%12]
        check(f,g)
    print('94 pairs with first projection fixed by H6, 61 possible first marginals')


def subset(paths):
    # Compare the complete list with the H3 x H3 catalogue.
    got=set()
    for file in paths:
        with file.open() as f:
            for line in f:
                a,b=([int(j)for j in s.split()]for s in line.split('|'))
                for v,w in ((a,b),(b,a)):
                    if v[1:7]!=v[7:]:continue
                    demand(v[0]==1)
                    got.add(canonical(key(v[1:7]),key(w)))
    demand(got==set(records()))


if __name__=='__main__':
    verify()
