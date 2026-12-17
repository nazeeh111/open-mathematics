"""Check every deletion in the complete order-10 through order-13 stream."""
from collections import Counter
from itertools import combinations, zip_longest
import json
import sys

def verify(ok):
    if not ok:raise ValueError("bad extended pole certificate")

def required(source):
    for line in source:
        g=line.strip()
        n=ord(g[0])-63
        if n<10:continue
        verify(n<=13)
        E=set()
        digits=iter(g[1:])
        t=0
        for y in range(n):
            for x in range(y):
                if t==0:
                    t=6
                    value=ord(next(digits))-63
                t-=1
                if value&(1<<t):E.add(frozenset((x,y)))
        adj=[{x for x in range(n) if frozenset((u,x)) in E} for u in range(n)]
        verify(all(len(A)==4 for A in adj))
        good=set(range(n))
        for a,b in E:
            for c in adj[a]&adj[b]:
                good&={a,b,c}
        for r in sorted(good):
            yield g,r,adj[r],{e for e in E if r not in e}


def validate(routes,T,edges,s):
    verify(len(routes)==(2 if s<=10 else 1))
    first=None
    for P,Q,C in routes:
        verify({P[0],P[-1],Q[0],Q[-1]}==T)
        partition={frozenset((P[0],P[-1])),frozenset((Q[0],Q[-1]))}
        if partition!=first:
            verify(set(P).isdisjoint(Q))
        else:
            verify(len(P)%2==len(Q)%2==0)  # odd numbers of edges
        first=partition
        verify(all(len(c)%2==0 and len(c)>=4 for c in C))
        for w in [P,Q,*C]:verify(len(w)==len(set(w)))
        observed=Counter()
        for w in [P,Q]+[c+[c[0]] for c in C]:
            for i in range(1,len(w)):
                observed[frozenset(w[i-1:i+1])]+=1
        verify(observed==Counter(edges))


with open(sys.argv[1]) as f,open(sys.argv[2]) as cert:
    count=Counter()
    for item,row in zip_longest(required(f),cert):
        verify(item and row)
        g,r,T,E=item
        h,z,routes=json.loads(row)
        verify((g,r)==(h,z))
        s=ord(g[0])-64
        validate(routes,T,E,s)
        count[s]+=1
    verify(count=={9:22,10:41,11:226,12:1035})
    print("Verified extended poles",sorted(count.items()))
