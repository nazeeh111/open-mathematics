"""Disjoint passages and, if needed, a second way to repair a pairing."""
from functools import cache
from itertools import combinations
import json
import sys

def roots(g):
    n=ord(g[0])-63
    bits=''.join(bin(ord(b)+1)[3:] for b in g[1:])
    # Graph6 payload plus 64 has an extra leading bit.
    E=[(i,j) for j in range(n) for i in range(j) if bits[j*(j-1)//2+i]=='1']
    # The root meets every triangle. Intersect via two-step wedges.
    neighbours=[set() for v in range(n)]
    for u,v in E:
        neighbours[u].add(v)
        neighbours[v].add(u)
    banned=set()
    for x in range(n):
        for a,b in combinations(neighbours[x],2):
            if a in neighbours[b]:
                banned.update(set(range(n))-{a,b,x})
    for r in range(n):
        if r in banned:continue
        R=[e for e in E if r not in e]
        T=sorted(x+y-r for x,y in E if r in (x,y))
        yield r,R,T

def find(E,T,both=False):
    full=(1<<len(E))-1
    adj=[[] for i in range(13)]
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
    def one(j,disjoint):
        x,y=[v for v in T[1:] if v!=j]
        block={T[0],x,y} if disjoint else {T[0]}
        for p,u in paths(T[0],j,full,block):
            if not disjoint and len(p)%2: continue
            for q,m in paths(x,y,u,{x,*p} if disjoint else {x}):
                if m.bit_count()%2: continue
                extra=close(m)
                if extra is not None:
                    return p,q,extra

    for j in T[1:]:
        first=one(j,True)
        if first is None: continue
        if not both: return [first]
        for k in T[1:]:
            if k!=j and (second:=one(k,True)):
                return [first,second]
        if second:=one(j,False):
            return [first,second]
    raise ValueError((E,T))


for line in sys.stdin:
    g=line.strip()
    if g[0] in 'IJKL':
        for r,E,T in roots(g):
            print(json.dumps([g,r,find(E,T,g[0] in 'IJ')],separators=(',',':')))
