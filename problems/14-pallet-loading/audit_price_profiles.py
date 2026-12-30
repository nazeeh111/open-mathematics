"""Independent checks of entire equivalence classes for optimal price ranks."""
from fractions import Fraction
from collections import Counter
from itertools import product
from math import gcd

from audit_price_ranks import rank
import fixed_totals
import price_ranks as reader

stats=Counter()


def check(test,*what):
    if not test:
        raise ValueError(*what or ('profile check failed',))


def allowed(L,a,b):
    return {(i,j) for i in range(L//a+1) for j in range(L//b+1) if i*a+j*b<=L}


def price_matrix(p,rows,cols):
    m=[[p.price(x,y,x+1,y+1) for y in cols] for x in rows]
    from math import lcm
    denominator=lcm(*(v.denominator for row in m for v in row))
    return [[int(v*denominator) for v in row] for row in m]


def instance(t,A,B,a,b):
    args=A,B,b,a,16*t+10
    p=reader.recognize(*args,t)
    check(reader.verify(*args,p),args)
    check(reader.decide(*args))
    check(not reader.decide(*args[:4],args[4]+1))
    check(p.t==t and p.h==t and p.rank==t+2)
    W=4*(3*t+2)
    slots=[]
    # An independent table of all fitting sums, in both directions.
    for X in (A,B):
        sites=allowed(X,a,b)
        pairs=[(i*a+j*b,3*i+(3*t+2)*j) for i,j in sites]
        check(len(pairs)==len(allowed(W,3,3*t+2)))
        image=[max(k for z,k in pairs if z<=n) for n in range(X+1)]
        check(image[-1]==W)
        check([p._project(i) for i in range(X+1)]==image)
        stats['physical prefixes']+=X+1
        for j in {k for z,k in pairs if W-k in {u for v,u in pairs}}:
            check(j in image)
            stats['preserved boundaries']+=1
        slots.append([i for i in range(X) if image[i+1]>image[i]])
    check(rank(price_matrix(p,*slots))==p.rank)
    stats['profile ranks']+=1
    if t==4:
        for style in ('circle','subsets'):
            z=fixed_totals.choose(*args,style)
            check(z and fixed_totals.verify(*args,z))
            check(rank(price_matrix(z,*slots))==z.rank)
            stats['special profile ranks']+=1
    # Exact sweep using distinct physical tile endpoints.
    for fn,n in ((p.whole,p.target),(p.occurrence,p.occurrences)):
        events=Counter()
        xs,ys={0,A},{0,B}
        total=0
        for j in range(n):
            if fn==p.whole:
                q,r=fn(j),Fraction(1)
            else:
                q,r=fn(j)
            x,y,w,h=q
            check(r>0 and 0<=x<=A-w and 0<=y<=B-h and (w,h) in ((a,b),(b,a)))
            total+=r
            if fn==p.occurrence:
                check(p.price(x,y,x+w,y+h)==1)
            events[x,y]+=r
            events[x+w,y]-=r
            events[x,y+h]-=r
            events[x+w,y+h]+=r
            xs.update((x,x+w))
            ys.update((y,y+h))
            stats['whole' if fn==p.whole else 'fractional']+=1
        check(total==(p.target if fn==p.whole else p.optimum))
        loads=Counter()
        for x in sorted(xs):
            z=0
            for y in sorted(ys):
                loads[y]+=events[x,y]
                z+=loads[y]
                check(0<=z<=1)
            check(z==0)
    stats['nonsquare boards']+=int(A!=B)


def all_profiles():
    for t in (1,2,3,4):
        b0=3*t+2
        W=4*b0
        goal=allowed(W,3,b0)
        for a in range(2,12):
            for b in range(a+1,(t+1)*a+1):
                if gcd(a,b)>1:
                    continue
                low=max(i*a+j*b for i,j in goal)
                high=min([5*b]+[(1+max(i for i,k in goal if k==j))*a+j*b for j in range(5)])-1
                for L in {low-1,low,high,high+1}:
                    p=reader.recognize(L,L,a,b,1)
                    check((p is not None and p.t==t)==(allowed(L,a,b)==goal))
                    stats['wall tests']+=1
                if low<=high:
                    instance(t,low,high,a,b)
                    if low!=high:
                        instance(t,high,low,a,b)
        instance(t,2*W,2*W+1,6,2*b0)
    for t in (1,2,3,4):
        for u in (2,3):
            a=3*u+1
            b=(3*t+2)*u+t
            instance(t,4*b+2,4*b+2,a,b)

if __name__=='__main__':
    all_profiles()
    print('All checks passed')
    print(*sorted(stats.items()),sep='\n')
