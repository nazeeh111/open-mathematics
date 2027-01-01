"""Checks for more than four switches, and for two choices on each side.

Gaussian test vectors and their integer checks are from the preceding
multiplier-descent paper. The first test uses fixed integer vectors instead
of approximating any root of unity.
"""
from itertools import product,combinations,permutations
from math import isqrt,prod,gcd
from functools import cache
import json
from four import probe,corr,HERE

def demand(x):
    if not x:raise ValueError("Invalid corner certificate.")

def primality(proofs):
    @cache
    def check(p):
        if p<=100000:
            demand(p>=2 and all(p%d for d in range(2,isqrt(p)+1)))
            return
        a,fs=proofs[str(p)]
        demand(2<=a<p and prod(fs)==p-1 and pow(a,p-1,p)==1)
        for v in set(fs):
            demand(2<=v<p)
            check(v)
            demand(gcd(pow(a,(p-1)//v,p)-1,p)==1)
    return check

def support():
    u=corr(probe())
    tables=[[u[i*k%37]for i in range(37)]for k in range(1,19)]
    def possible(*rows):
        terms=[(i-j,1 if (2*a<len(w))==(2*b<len(w)) else -1)
            for w in rows for (a,i),(b,j)in combinations(enumerate(w),2)]
        n=sum(map(len,rows))
        return all(81*(n*z[0]+2*sum(s*z[j]for j,s in terms))<=668*z[0]for z in tables)
    four=[(0,1,a,b) for a,b in combinations(range(2,37),2)if possible((0,1,a,b))]
    demand(len(four)==4)
    for row in four:
        for j in range(1,19):demand(not possible(row,(0,j)))
    cases={min((c-a)*pow(b-a,-1,37)%37 for a,b,c in permutations((0,1,i)))
           for i in range(2,37)}
    count=0
    for k in sorted(cases):
        for a,b,c in combinations([i for i in range(2,37)if i!=k],3):
            demand(not possible((0,1,k,a,b,c)))
            count+=1
    demand(count==41888)
    print('Six changes',len(cases),count,'on one side,',18*len(four),'split')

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
    doc=json.loads((HERE/'switches.json').read_text())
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

if __name__=='__main__':
    support()
    gaussian()
