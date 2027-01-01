"""Exhaust all left-depth states through the first repeated frontier below the threshold."""
from itertools import combinations,product
from collections import defaultdict,Counter
from math import comb
from thin_columns import feasible_side,construct
from rect_search import options,advance
from interfaces import raw
from audit_labeled import exact,shape,check
stats=Counter()


def projection(state,t,a):
    return tuple(tuple((t-d)%w for h,w,d in state if (h==a)==b) for b in (True,False))


def possible(a,b,H):
    for m in range(H//a+1):
        n,h=divmod(H-a*m,b)
        if h:continue
        U=(0,)*m;V=(0,)*n
        yield U,V
        for j in range(m-b+1):
            for r in range(1,b):yield U[:j]+(r,)*b+U[j+b:],V
        for j in range(n-a+1):
            for r in range(1,a):yield U,V[:j]+(r,)*a+V[j+a:]


def orbit(a,b,H):
    R=frozenset(tuple((h,w,0) for h,w in p) for p in options(a,b,H))
    t=0
    old=set()
    while (R,t%(a*b)) not in old or t<a*b:
        old.add((R,t%(a*b)))
        found=Counter(projection(s,t,a) for s in R)
        predicted={p for p in possible(a,b,H) if feasible_side(a,b,t,*p)}
        check(set(found)==predicted,(a,b,H,t,'forecast',set(found)^predicted))
        for (u,v),k in found.items():check(k==comb(len(u)+len(v),len(u)))
        stats['frontiers']+=1
        stats['classes']+=len(found)
        stats['states']+=len(R)
        R=frozenset(y for s in R for y in advance(s,a,b,H))
        t+=1


def main():
    for a,b in [(2,3),(2,5),(3,4),(3,5),(4,5)]:
        for H in range(1,2*a*b):orbit(a,b,H)
        print('One side',a,b,dict(stats),flush=True)
    for a,b in [(2,3),(2,5),(3,4)]:
        for W,H in product(range(1,a*b+1),range(1,2*a*b)):
            if W*H%(a*b):continue
            F=set(product(range(W),range(H)))
            Ts=list(exact(F,a,b))
            for t in range(W):
                target={raw(T,a,b,0,t,0,H) for T in Ts}
                got=set()
                for u,v in possible(a,b,H):
                    for choices in combinations(range(len(u)+len(v)),len(u)):
                        w=''.join("A" if i in choices else "B" for i in range(len(u)+len(v)))
                        T=construct(W,H,a,b,t,u,v,w)
                        if T is None:continue
                        check(len(T)*a*b==len(F) and shape(T)==F)
                        got.add(raw(T,a,b,0,t,0,H))
                check(got==target,(a,b,W,H,t))
                stats['rectangle interfaces']+=1
                stats['verified ranks']+=len(got)
    print('PASS',dict(stats))

if __name__=='__main__':main()
