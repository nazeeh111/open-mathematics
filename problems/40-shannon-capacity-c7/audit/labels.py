#!/usr/bin/env python3
"""Check equal labels up to the first left difference, then exact totals.

The C pair checker uses a signed number encoding slot, width and label.
For every right list this script strips the labels to compute its code
once, then restores them to count the orders, including repetitions.
"""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from marked import (read,input_books,expressions,triples,systems,
                    frame_lists,unpack)
from stationary import short_lists
from slots import cross_check
from matching import solve

if not __debug__:raise RuntimeError('assertions required')
ROOT=Path(__file__).resolve().parents[1]


def verify():
    d=ROOT/'matching'
    assert len(sys.argv) in (3,5)
    plan=read(Path(sys.argv[3]) if len(sys.argv)==5 else d/'labels-plan.json')
    doc=read(ROOT/'marks'/'ingredients.json.gz')
    size=read(Path(sys.argv[4]) if len(sys.argv)==5 else d/'labels-totals.json')
    size['total']=int(size['total'],16)
    for k in ('basis','demand'):size[k]=[int(a,16) for a in size[k]]
    assert len(plan['x'])==36
    assert all(type(c)==int and c in range(1,19) for row in plan['left'] for c in row)
    # A labelled width c is treated on the left like a policy numbered
    # c-1 with unique physical width. Its identification at each row
    # is checked by the generic signed-tag comparison.
    allocation={'policies':[[[1,0,1+k%9]] for k in range(18)],
                'tags':[[j-1 for j in row] for row in plan['left']]}
    cubes,stats,books=input_books(doc)
    S,touch=expressions(doc,cubes,books)
    old=triples(doc,S,touch,True,allocation)
    left=[{tuple((k+1,q) for k,q in sig):p for sig,p in cell.items()} for cell in old]
    right=cross_check(doc,plan,S,touch,read(d/'slots.json'))
    frames=systems(doc['auxiliary'],cubes,stats)
    physical={}
    for actions in plan['policies']:
        for n,j,*w in actions:
            assert type(j)==int and 0<=j<len(w)<=4
            if len(w)==1:
                assert 1<=w[0]<=9 or -9<=w[0]<0 or 11<=w[0]<=18
                physical[tuple(w)]=tuple(w)
            else:
                assert 1<=w[j]<=9 and all(1<=c<=18 for c in w)
                physical[tuple(w)]=tuple(k if k<=9 else k-9 for k in w)
    dims=set(physical.values())
    mixed=frame_lists(doc,frames,True,{w for w in dims if len(w)>1})
    mixed.update(short_lists(doc,books,unpack,{w for w in dims if len(w)==1 and w[0]<=9}))
    for w in dims:
        if len(w)>1 or w[0]<=9:continue
        k=w[0]-9
        even,odd=1,0
        for _ in range(k):
            even,odd=322*even+45*odd,45*even+322*odd
        mixed[w]={(0,):{k:even},(1,):{k:odd}}
    assert set(mixed)==dims
    print('left bins',list(map(len,left)),'instruction counts',
          Counter(len(z)-2 for row in plan['policies'] for z in row),flush=True)
    print('lists',len(physical),'physical profiles',len(dims),
          sum(map(len,mixed.values())),flush=True)
    joint={w:mixed[p] for w,p in physical.items()}
    solve(left,right,doc['scheme']['rows'],joint,plan,size,ordinary=True,labels=18)


if __name__=='__main__':verify()
