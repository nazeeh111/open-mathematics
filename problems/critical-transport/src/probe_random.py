"""Falsification attempt on small nonconvex polyiamonds. No stochastic limits inferred."""
import random,math,sys,json
import numpy as np
from collections import defaultdict
from itertools import combinations
from geometry import graph
def poly(cells):
    # coordinates of elementary triangles in an oriented tiling
    border={};paired={};g=[[] for _ in cells]
    for i,(x,y,d) in enumerate(cells):
        tri=((x,y),(x+1,y),(x,y+1)) if not d else ((x+1,y),(x+1,y+1),(x,y+1))
        for p,q in zip(tri,tri[1:]+tri[:1]):
            if (q,p) in paired:
                j=paired.pop((q,p));g[i].append(j);g[j].append(i)
            else:paired[p,q]=i
    for (p,q),i in paired.items():
        if p in border:return
        border[p]=(q,i)
    k=min(border);start=k;marks=[]
    for _ in range(len(border)):
        k,i=border[k]
        if len(g[i])==2:marks.append(i)
        if k==start:break
    if k!=start or len(set(marks))!=len(marks) or len(marks)<5:return
    if _!=len(border)-1:return
    # Skip dangling trees to focus on simple polygons with single marks.
    if min(map(len,g))<2:return
    return g,marks
def generate(rng):
    # Connected clusters of honeycomb faces, then take the induced tiling.
    pts={(0,0)}
    for _ in range(rng.randint(3,9)):
        x,y=rng.choice(sorted(pts))
        pts.add((x+rng.choice((-1,0,1)),y+rng.choice((-1,0,1))))
    tris=set()
    for i,j in pts:tris.update(((i,j,0),(i-1,j,0),(i,j-1,0),(i-1,j-1,1),(i-1,j,1),(i,j-1,1)))
    return sorted(tris)
def alltests(g,m,x):
    n=len(m)
    ids={u:i for i,u in enumerate(m)}
    Z=np.zeros((n,n));hits=np.zeros((n,n,n))
    for i,a in enumerate(m):
        def visit(u,used,sequence,w):
            if u in ids:
                j=ids[u]
                if j>i:
                    Z[i,j]+=w
                    for k in sequence:hits[k,i,j]+=w
                sequence=sequence+(j,)
            for v in g[u]:
                if not (used>>v)&1:visit(v,used|(1<<v),sequence,w*x)
        visit(a,1<<a,(),1.)
    Z+=Z.T.copy();hits+=hits.transpose(0,2,1).copy()
    if not Z[np.triu_indices(n,1)].all():return None
    R=1-hits/np.where(Z,Z,1)
    largest=(-1,None)
    for a,b,c,d in combinations(range(n),4):
        val=Z[a,c]*Z[b,d]/min(Z[a,b]*Z[c,d],Z[a,d]*Z[b,c])-1
        if val>largest[0]:largest=float(val),(a,b,c,d)
    miss=(-1,None)
    for k in range(n):
        for l in range(1,n):
            p=(k+l)%n
            for j in range(l+1,n-1):
                t=(k+j)%n;u=(t+1)%n
                val=R[k,p,u]-R[k,p,t]
                if val>miss[0]:miss=float(val),(k,p,t,u)
    return largest,miss
def main():
    rng=random.Random(105731)
    seen=set();cases=0
    ans={}
    for _ in range(2500):
        cells=generate(rng)
        if tuple(cells) in seen:continue
        seen.add(tuple(cells))
        data=poly(cells)
        if not data:continue
        cases+=1
        for x in (1/math.sqrt(2+math.sqrt(2)),.75,1.):
            if x not in ans:ans[x]=[None,None]
            if all(ans[x]):continue
            r=alltests(*data,x)
            if not r:continue
            for k in range(2):
                if r[k][0]>1e-7 and ans[x][k] is None:
                    ans[x][k]=dict(cells=cells,marks=data[1],delta=r[k][0],witness=r[k][1])
        if cases>=350 or all(all(v) for v in ans.values()):break
    print(json.dumps({'tested':cases,'counterexamples':ans},separators=(',',':')))
if __name__=='__main__':main()
