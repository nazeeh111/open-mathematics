"""Column erasure tests at length 333. Only exact integer arithmetic is used.

The Gaussian division test verifies supplied vectors without computing a
basis reduction. The counts in the two order-three lists are also checked
by a coefficient recurrence. Use replay.py --columns for the full join.
"""
from collections import Counter
from itertools import product, combinations, permutations
from pathlib import Path
import json

from lift import demand
from separation import primality
from symmetric_check import brackets

E=Path(__file__).resolve().parents[1]/'evidence'
B=10**6


def losses():
    _,cos=brackets(E/'cosines.txt')
    c=[[cos[9*(s*i%37)] for i in range(37)] for s in range(1,19)]
    def fails(pairs):
        k=sum(map(len,pairs))
        u=[(v[i]-v[j],1 if (2*i<len(v))==(2*j<len(v)) else -1)
           for v in pairs for i,j in combinations(range(len(v)),2)]
        for w in c:
            if 81*(B*k+2*sum(h*w[d]-1 for d,h in u))>668*B:
                return True
        return False
    part=[]
    for j,k in combinations(range(2,37),2):
        if not fails([(0,1,j,k)]):part.append((j,k))
    demand(part==[(2,4),(2,20),(18,36),(34,36)])
    for j,k in part:
        for i in range(1,19):demand(fails([(0,1,j,k),(0,i)]))
        for q,r in permutations((j,k)):
            for u,v in [*product((10,26),repeat=2),(36,36)]:
                demand(all(((q-c)+c*u)%37 or ((r-c)+(c-1)*v)%37 for c in range(37)))
    triples=set()
    n=0
    for a in range(2,37):
        t=min((k-i)*pow(j-i,-1,37)%37 for i,j,k in permutations((0,1,a)))
        triples.add(t)
    for a in sorted(triples):
        for b in combinations([i for i in range(2,37) if i!=a],3):
            demand(fails([(0,1,a,*b)]))
            n+=1
    demand(n==41888)
    print('four in one row:',part,'six in one row:',n,'all six-switch patterns excluded')


def product37(a,b):
    return [sum(a[j]*b[i-j] for j in range(37))for i in range(37)]


def coeffs(s):
    t=[668]+36*[0]
    for k in (1,s):
        if k:
            t[0]-=162
            t[2*k]+=81
            t[-2*k]+=81
    y=[1]+[0]*36
    for u in range(2,19):
        y=product37(y,[t[u*i%37] for i in range(37)])
    x=product37(y,t)
    demand(len(set(x[1:]))==1 and x[0]>x[1])
    return t,y,x[0]-x[1]


def local(p,w,r,quadratic,s):
    # Quadratic case uses a root of X^2+r[1]X+r[0] in F_(p^2).
    # Otherwise take the indicated scalar root.
    def times(a,b):
        x,y=a
        t,u=b
        return ((x*t-y*u*g)%p,(x*u+y*t-y*u*h)%p)
    g,h=r[:2] if quadratic else (0,0)
    if quadratic:
        demand(r[2]==1 and pow((h*h-4*g)%p,(p-1)//2,p)==p-1)
        a=(0,1)
    else:
        a=(r,0)
    demand(times(w,w)==(p-1,0))
    tr=[(2,0),a]
    for j in range(2,37):
        v=times(a,tr[-1])
        tr.append(tuple((i-k)%p for i,k in zip(v,tr[-2])))
    demand(all((int(k==0)+sum(v[k] for v in tr[1:19]))%p==0 for k in range(2)))
    demand(all((344*int(k==0)+81*(tr[2][k]+tr[2*s][k]))%p==0 for k in range(2)))
    def check(b):
        x,y=b[:18],b[18:]
        def value(a):
            return tuple(sum(v*(t[k]-2*int(k==0)) for t,v in zip(tr[1:19],a))%p
                         for k in range(2))
        return all((a+c)%p==0 for a,c in zip(value(x),times(w,value(y))))
    return check


def conditions(s,items,q,prove):
    test=[]
    cost=1
    for p,(w,r) in sorted((int(i),data)for i,data in items.items()):
        prove(p)
        demand(p>37)
        if len(w)==1:
            demand(len(r)>0 and all(0<=x<p for x in r) and len(set(r))==len(r))
            w=[w[0],0]
            roots=r
            cost*=p**len(roots)
            ext=False
        else:
            demand(len(w)==2 and len(r)==3)
            cost*=p*p
            roots=[r]
            ext=True
        for a in roots:
            test.append([local(p,[u*t%p for t in w],a,ext,s) for u in (1,-1)])
    demand(cost==q)
    return list(product(*test))


def expand(v):
    return [-2*sum(v),*v,*reversed(v)]


def parity(s,b,c):
    # Multiplication by [d1 ds; ds d1] on two even 37-vectors.
    a=[]
    z=0
    for side,lst in enumerate((b,c)):
        for j in range(37):
            row=0
            for r,k in enumerate((1,s) if side==0 else (s,1)):
                for i in (-k,k):
                    row^=1<<(37*r+(j+i)%37)
            a.append(row)
            z|=(lst[j]&1)<<(j+37*side)
    for j in range(2):a.append(((1<<37)-1)<<(j*37))
    a=[u|((z>>i&1)<<74) for i,u in enumerate(a)]
    for k in range(74):
        j=next(i for i in range(k,76) if a[i]>>k&1)
        a[j],a[k]=a[k],a[j]
        for i in range(76):
            if i!=k and a[i]>>k&1:a[i]^=a[k]
    demand(a[74:]==[0,0])
    return sum(u>>74 for u in a)


def quotient(b,y,q,t,s):
    demand(len(b)==36 and all(type(k)is int for k in b))
    v,w=expand(b[:18]),expand(b[18:])
    r=[u+k for u,k in zip(product37(v,v),product37(w,w))]
    z=product37(y,r)
    demand(all(a%q==0 for a in z))
    z=[a//q for a in z]
    demand(sum(z)==0 and product37(z,t)==r)
    m=parity(s,v,w)
    demand(0<z[0]<m)
    return m-z[0]


def gaussian():
    doc=json.loads((E/'switches.json').read_text())
    prove=primality(doc['lucas'])
    # Relative shifts j, -j, 1/j and -1/j are identified.
    rep={0}
    for j in range(1,37):
        rep.add(min(x%37 for x in (j,-j,pow(j,-1,37),-pow(j,-1,37))))
    data=doc['obstructions']
    demand(set(map(int,data))==rep-{1})
    z=0
    gaps=[]
    for s in sorted(rep):
        t,y,q=coeffs(s)
        if s==1:
            while q%2==0:q//=2
            demand(q%4==3)
        elif len(data[str(s)])==1:
            p,=data[str(s)]
            prove(p)
            demand(p%4==3 and q%p==0 and q%(p*p)!=0)
        else:
            items,vec=data[str(s)]
            tests=conditions(s,items,q,prove)
            demand(len(tests)==len(vec))
            for b in vec:
                gaps.append(quotient(b,y,q,t,s))
            demand(all(any(all(test(b)for test in case)for b in vec) for case in tests))
            z+=len(tests)
    print('uniform columns, reflection:',sorted(rep),z,'orientations, minimum gap',min(gaps))
    demand(z==20)


def confirm_shapes():
    sizes=Counter()
    # Signed exceptional value -b at 1; the other two entries equal b.
    for a,b in product((-5,1,7),(-9,9)):
        polys=Counter({(a+b,a*a+243):1})
        for j in range(11):
            nxt=Counter()
            for (k,e),v in polys.items():
                for t in range(-5,6,2):
                    if e+3*t*t<=373:nxt[k+3*t,e+3*t*t]+=v
            polys=nxt
        for (k,e),v in polys.items():
            if k==1:sizes[e]+=v
    p,h=255297337,120176940
    demand(pow(h,37,p)==1 and not sum(pow(h,i,p) for i in range(37))%p)
    demand(sorted(sizes.items())==list(zip(range(277,374,24),[660,7161,34507,117975,288563])))
    lines=(E/'collision.txt').read_text().splitlines()
    expect=[f'{j} {sizes[277+24*j]} {sizes[373-24*j]} {36*sizes[277+24*j]} {k} 0'
            for j,k in enumerate((36,84,188))]
    demand(lines==expect)
    print('order three: five list sizes and 308 failed modular matches recorded')


def verify():
    losses()
    gaussian()
    confirm_shapes()


def replay(cache):
    cache.job('column-collision',[cache.compile('collision')],out=(E/'collision.txt').read_bytes())


if __name__=='__main__':verify()
