"""Construct witnesses of signed norm five, one for each possible line."""
from collections import defaultdict
from itertools import combinations,product



def candidates(k):
    for ix in combinations(range(2*k),5):
        for signs in product((-1,1),repeat=4):
            u=[0]*(2*k)
            for pos,x in zip(ix,(1,)+signs): u[pos]=x
            yield u[:k],u[k:]
    for a,b in product(range(2*k),repeat=2):
        if a==b:continue
        for t in (-2,2):
            u=[0]*(2*k)
            u[a]=1;u[b]=t
            yield u[:k],u[k:]


def admissible(p,q,s):
    n=len(p)
    return all(not sum(a[i]*a[(i+h)%n]*(s if i+h>=n else 1)
                     for i in range(n) for a in (p,q)) for h in range(1,n))


def mask(t):
    return sum((x%2)<<i for i,x in enumerate(t))


def slope(x,y):
    if x == y == 0:return None
    return 5 if not x else y*pow(x,-1,5)%5


def evaluate(p,x):
    return sum(a*pow(x,i,5) for i,a in enumerate(p))%5


def line(p,q,s):
    if s==1:
        return [slope(evaluate(p,x),evaluate(q,x)) for x in (1,4,2,3)]
    # In the quadratic field, y^2=2, (1/y)=3y
    def at(p,c):
        return ((p[0]+2*c*c*p[2])%5,(p[1]*c+2*c**3*p[3])%5)
    def frac(x,y):
        u,v=x; a,b=y
        if (u,v)==(0,0):return None if x==y else 25
        d=pow(u*u-2*v*v,-1,5)
        return ((a*u-2*b*v)*d)%5+5*(((b*u-a*v)*d)%5)
    return [frac(at(p,c),at(q,c)) for c in (1,3)]


def cover(s):
    if s==1:
        def swap(a):return 5 if a==0 else 0 if a==5 else (-pow(a,-1,5))%5
        L=[(a,b,c,swap(c)) for a,b,c in product([2,3],[2,3],range(6))]
    else:
        def swap(a):
            if a in (0,25):return 25-a
            u,v=a%5,a//5;d=pow(u*u-2*v*v,-1,5)
            return (-u*d)%5+5*((v*d)%5)
        L=[(c,swap(c)) for c in range(26)]
    info={}
    possible=defaultdict(set)
    for p,q in candidates(4):
        if not admissible(p,q,s):continue
        t=line(p,q,s)
        key=mask(p),mask(q)
        for i,u in enumerate(L):
            if all(x is None or x==y for x,y in zip(t,u)):possible[key].add(i);info[key,i]=p+q
    left=set(range(len(L)));hit=[]
    while left:
        key=max(sorted(possible),key=lambda k:len(left & possible[k]))
        assert left & possible[key]
        hit.append(key)
        for i in sorted(left&possible[key]):print(s,*key,i,*info[key,i])
        left-=possible[key]

    return hit


if __name__=='__main__':
    assert __debug__
    for s in (1,-1):cover(s)
