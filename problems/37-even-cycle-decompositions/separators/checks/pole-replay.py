"""Check every deletion in the complete order-10 and order-11 stream."""
from collections import Counter
from itertools import combinations, zip_longest
import json
import sys

def verify(ok):
    if not ok:raise ValueError("bad short-pole certificate")

def required(source):
    for line in source:
        g=line.strip()
        n=ord(g[0])-63
        if n<10:continue
        verify(n<=11)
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

with open(sys.argv[1]) as f,open(sys.argv[2]) as cert:
    count=Counter()
    for item,row in zip_longest(required(f),cert):
        verify(item and row)
        g,r,T,left=item
        h,z,P,Q,C=json.loads(row)
        verify((g,r)==(h,z) and set(P).isdisjoint(Q))
        verify({P[0],P[-1],Q[0],Q[-1]}==T)
        verify(all(len(c)%2==0 and len(c)>=4 for c in C))
        for w in [P,Q,*C]:verify(len(w)==len(set(w)))
        for w in [P,Q]+[c+[c[0]] for c in C]:
            for i in range(1,len(w)):left.remove(frozenset(w[i-1:i+1]))
        verify(not left)
        count[ord(g[0])-64]+=1
    verify(sum(count.values())==63)
    print(sorted(count.items()))
