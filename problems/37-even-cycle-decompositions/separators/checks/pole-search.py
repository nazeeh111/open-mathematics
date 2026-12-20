"""One disjoint pair of passages for each short pole with distinct tips."""
from functools import cache
from itertools import combinations
import json
import sys

def roots(g):
    n=ord(g[0])-63
    bits=''.join(bin(ord(b)+1)[3:] for b in g[1:])
    # Graph6 payload plus 64 has an extra leading bit.
    E=[(i,j) for j in range(n) for i in range(j) if bits[j*(j-1)//2+i]=='1']
    for r in range(n):
        R=[e for e in E if r not in e]
        if any(all(e in R for e in combinations(tr,2)) for tr in combinations(range(n),3)):
            continue
        T=sorted(x+y-r for x,y in E if r in (x,y))
        yield r,R,T

def find(E,T):
    full=(1<<len(E))-1
    adj=[[] for i in range(11)]
    for i,(u,v) in enumerate(E):
        adj[u].append((v,1<<i))
        adj[v].append((u,1<<i))

    def paths(x,y,m,avoid):
        if x==y:
            yield [x],m
            return
        for v,b in adj[x]:
            if m&b and v not in avoid:
                for q,k in paths(v,y,m^b,avoid|{v}):
                    yield [x]+q,k

    @cache
    def close(m):
        if not m:return []
        b=m&-m
        u,v=E[b.bit_length()-1]
        for q,k in paths(u,v,m^b,{u}):
            if len(q)%2==0:
                ans=close(k)
                if ans!=None:return [q]+ans
        return None
    for j in T[1:]:
        x,y=[v for v in T[1:] if v!=j]
        for p,u in paths(T[0],j,full,{T[0],x,y}):
            for q,m in paths(x,y,u,{x,*p}):
                extra=close(m)
                if extra!=None:
                    return p,q,extra
    raise ValueError((E,T))

for line in sys.stdin:
    g=line.strip()
    if g[0] in 'IJ':
        for r,E,T in roots(g):
            print(json.dumps([g,r,*find(E,T)],separators=(',',':')))
