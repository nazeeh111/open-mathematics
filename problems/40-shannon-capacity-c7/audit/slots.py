#!/usr/bin/env python3
"""Second replay for the version using a separate mark in each right slot.

The right table is reconstructed directly from its state numbers.
Conditional comparisons use three signed labels per row and a separate
test of all remaining pairs. The positive orders are counted by
substitution in the same equations as the first matching construction.
"""
from pathlib import Path
from collections import Counter
from math import prod
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from marked import (read,input_books,expressions,triples,systems,
                    frame_lists,unpack)
from stationary import short_lists
from matching import solve

if not __debug__:raise RuntimeError('assertions required')
ROOT=Path(__file__).resolve().parents[1]


def cross_check(doc,plan,S,contact,switch):
    width=[]
    assert 0<len(plan['policies'])<=256
    for actions in plan['policies']:
        dims=set()
        for n,j,*w in actions:
            assert all(type(x) is int for x in (n,j,*w))
            dims.add(1+(abs(w[j])-1)%9)
        k,=dims
        width.append(k)
    replacement=dict()
    for col,x,y in switch:
        assert 0<=col<3 and S[x][0]==S[y][0] and S[y][5]!=0
        assert (col,x) not in replacement
        replacement[col,x]=y
    packet=[]
    bins=[]
    changes=0
    for i,block in enumerate(doc['blocks']):
        value=Counter()
        for _,raw,_ in block:
            row=tuple(replacement.get((p,u),u) for p,u in enumerate(raw))
            changes+=sum(a!=b for a,b in zip(raw,row))
            assert [S[t][0] for t in row]==[7,13,10]
            selected=plan['tags'][len(packet)]
            sig=[]
            code=[0]*3
            for j,t in enumerate(row):
                e=S[t][5]
                if not e:continue
                g=selected[len(sig)]
                assert type(g) is int and 0<=g<len(width) and width[g]==abs(e)
                sig.append((g,int(e>0)))
                code[j]=(g+1)*(1 if e>0 else -1)
            assert len(sig)==len(selected)<=2
            packet.append((row,i,code))
            value[tuple(sig)]+=prod(S[v][4] for v in row)
        bins.append({s:unpack(y,30-sum(width[g] for g,a in s)) for s,y in value.items()})
    assert len(packet)==len(plan['tags'])==6329
    # A triple of contacts requires opposite signs of one policy in
    # one common slot. Isolate the candidates by indexing the first
    # coordinates before testing the other two directly.
    buckets={}
    for row,b,code in packet:
        buckets.setdefault((b,row[0]),[]).append((row,code))
    graph={(0,1),(0,3),(1,4),(2,3),(2,4)}
    hits=Counter()
    for i,(a,x) in enumerate(buckets):
        for j,(b,y) in enumerate(buckets):
            if i<j or a!=b and (min(a,b),max(a,b)) not in graph:continue
            if not contact(x,y):continue
            for u,(r,g) in enumerate(buckets[a,x]):
                for v,(s,h) in enumerate(buckets[b,y]):
                    if i==j and u<=v:continue
                    if not contact(r[1],s[1]) or not contact(r[2],s[2]):continue
                    sites=[l for l in range(3) if g[l] and g[l]==-h[l]]
                    assert sites
                    hits[sites[0]]+=1
    print('rewrites',changes,'right table',list(map(len,bins)),
          'conditional comparisons',sorted(hits.items()),flush=True)
    return bins


def execute():
    data=ROOT/'matching'
    plan=read(data/'slots-plan.json')
    totals=read(data/'slots-totals.json')
    doc=read(ROOT/'marks'/'ingredients.json.gz')
    switch=read(data/'slots.json')
    cubes,stats,books=input_books(doc)
    S,contact=expressions(doc,cubes,books)
    left=triples(doc,S,contact,True)
    right=cross_check(doc,plan,S,contact,switch)
    frames=systems(doc['auxiliary'],cubes,stats)
    req={tuple(z[2:]) for v in plan['policies'] for z in v}
    joint=frame_lists(doc,frames,True,{w for w in req if len(w)>1})
    joint.update(short_lists(doc,books,unpack,{w for w in req if len(w)==1 and w[0]<=9}))
    for w in req:
        if len(w)!=1 or w[0]<=9:continue
        h=w[0]-9
        assert 2<=h<=9
        n,e,d=map(len,doc['factors'][1:4])
        total=(n+e+d)**h
        signed=(n-e-d)**h
        joint[w]={(0,):{h:(total+signed)//2},(1,):{h:(total-signed)//2}}
    assert set(joint)==req
    solve(left,right,doc['scheme']['rows'],joint,plan,totals,ordinary=True)


if __name__=='__main__':execute()
