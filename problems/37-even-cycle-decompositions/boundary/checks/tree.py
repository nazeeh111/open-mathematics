"""Rebuild the example from the printed cycles and enumerate small cuts."""
from collections import Counter
from math import comb
from pathlib import Path
import json
import re
import sys

def verify(text,obj):
    data=text.split(r"\begin{align*}")[-1].split(r"\end{align*}")[0]
    parts=data.split(r"\\[3pt]")
    if len(parts)!=2:
        raise ValueError("need exactly two displayed layers")
    layers=[[list(map(int,t.split(","))) for t in re.findall(r"\((\d+(?:,\d+)+)\)",p)] for p in parts]
    if layers!=obj["layers"]:
        raise ValueError("displayed cycles differ from certificate")
    n=33
    tree=[]
    edges=[]
    parent=list(range(n))
    def root(i):
        while i!=parent[i]:
            i=parent[i]
        return i
    for cycles in layers:
        for w in cycles:
            if len(w)!=len(set(w)) or len(w)<4 or len(w)%2:
                raise ValueError("simple even cycle")
            for u,v in zip(w,w[1:]+w[:1]):
                if not 0<=u<n or not 0<=v<n:
                    raise ValueError("vertex")
                r,s=root(u),root(v)
                if r!=s:
                    tree.append((u,v))
                    parent[r]=s
                edges.append(tuple(sorted((u,v))))
    if len(tree)!=32 or len(set(edges))!=66 or sorted(edges)!=list(map(tuple,obj["edges"])):
        raise ValueError("edges or tree")
    # Flip the component not containing 0 for each single cut tree edge.
    directions=[]
    for e in tree:
        S={0}
        for _ in range(n):
            for x,y in tree:
                if (x,y)!=e and (x in S or y in S):
                    S.update((x,y))
        vmask=sum(1<<x for x in range(n) if x not in S)
        emask=sum(1<<k for k,(x,y) in enumerate(edges) if (x in S)!=(y in S))
        if sum((emask>>edges.index(tuple(sorted(a)))) & 1 for a in tree)!=1:
            raise ValueError("fundamental cut")
        directions.append((vmask,emask))
    profile=Counter()
    visits=0
    def walk(j,budget,vmask,emask):
        nonlocal visits
        visits+=1
        b=emask.bit_count()
        if b<8:
            u=vmask.bit_count()
            profile[(b,min(u,n-u))]+=1
        if budget:
            for i in range(j,len(directions)):
                a,bits=directions[i]
                walk(i+1,budget-1,vmask^a,emask^bits)
    walk(0,6,0,0)
    if profile!=Counter({(0,0):1,(4,1):33,(6,2):66}) or visits!=sum(comb(32,j) for j in range(7)):
        raise ValueError((profile,visits))
    print("tree subsets",visits,"cut profile",sorted(profile.items()))
    return layers

if __name__=="__main__":
    file=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'example.tex'
    obj=json.loads(Path(__file__).with_name('graph33.json').read_text())
    text=file.read_text()
    verify(text,obj)
    try:
        verify(text.replace('(0,3,15,17','(1,3,15,17'),obj)
    except ValueError as e:
        if str(e)!="displayed cycles differ from certificate":
            raise
        print("changed display rejected")
    else:
        raise ValueError("failed control")
