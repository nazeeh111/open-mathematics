#!/usr/bin/env python3
"""Exact matching with separately labelled pools of equal physical width."""
import argparse
from collections import defaultdict, Counter
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import sys

from slots import (ROOT, check, prepare, inputs, released, codebooks, policies,
                   EDGE, DEN, balance, prove)
from raw import times
from flow import PROB, G, scale, cross, valuation, digest


def width(c):
    check(type(c) is int and c>0, 'positive label')
    return (c-1)%9+1


def tagged(doc, g, marks, plan, labels):
    """Check the physical location and pool through the first difference."""
    bins=[]
    positions=[]
    ids=[0]*5
    masks=[defaultdict(int) for _ in range(3)]
    for i,block in enumerate(doc['blocks']):
        counts=defaultdict(Counter)
        for _,row,order in block:
            index=len(positions)
            ids[i]|=1<<index
            tags=[]
            for j,c in zip(order,plan['left'][index],strict=True):
                k,a=marks[row[j]]
                check(c<=labels and k==width(c),'left label')
                tags.append((j,c,a))
            sig=tuple((c,a) for j,c,a in tags)
            for j,r in enumerate(row):masks[j][r]|=1<<index
            counts[sig].update(times(*(g.value[r] for r in row)))
            positions.append((i,row,tags))
        bins.append({sig:dict(p) for sig,p in counts.items()})
    check(len(positions)==len(plan['left'])==6329,'left addresses')
    linked=[sum(mask for j,mask in enumerate(ids) if i==j or (min(i,j),max(i,j)) in EDGE)
            for i in range(5)]
    separated=[{x:sum(m for y,m in col.items() if g.gap(x,y)) for x in col} for col in masks]
    hist=Counter()
    for i,(b,row,tags) in enumerate(positions):
        candidates=((1<<i)-1)&linked[b]
        for j,r in enumerate(row):
            candidates&=~separated[j][r]
        while candidates:
            bit=candidates&-candidates
            candidates^=bit
            other=positions[bit.bit_length()-1][2]
            for d,(a,c) in enumerate(zip(tags,other)):
                if a==c: continue
                check(a[:2]==c[:2] and a[2]!=c[2],'left alignment')
                hist[d]+=1
                break
            else:raise ValueError('missing left witness')
    print('left',list(map(len,bins)),'conditional witnesses',dict(hist),flush=True)
    return bins


def decode(plan,labels):
    def word(b):
        if len(b)==1:return b
        check(all(c<=labels for c in b),'partner label')
        return tuple(map(width,b))
    new=[]
    for options in plan['policies']:
        row=[]
        for n,j,*b in options:
            check(0<=j<len(b) and (len(b)==1 or 1<=b[j]<=9),'output width')
            row.append([n,j,*word(tuple(b))])
        new.append(row)
    check(len(plan['x'])==labels*2 and all(type(k) is int and 0<k<2*DEN
                                          for k in plan['x']),'prices')
    physical={**plan,'x':plan['x'][:18],'policies':new}
    widths,need=policies(physical)
    return word,widths,need


def weighted(doc,left,right,terms,plan,word,types):
    wt=valuation(plan['numerator'])
    prices=dict(zip(types,plan['x'],strict=True))
    values=defaultdict(list)
    zero=(0,)*(len(types)+1)
    for g,actions in enumerate(plan['policies']):
        for n,j,*w in actions:
            for roles,p in terms[word(tuple(w))].items():
                req=[(v,a) for i,(v,a) in enumerate(zip(w,roles,strict=True)) if i!=j]
                d=n*wt(p)*prod(prices[t] for t in req)//(PROB*DEN**len(req))
                check(d>0,'request rounding')
                vec=(1,)+tuple(req.count(t) for t in types)
                values[g,roles[j]].append(scale(d,vec))

    def total(parts):
        count=list(zero)
        for v in parts:
            for i,n in enumerate(v):count[i]+=n
        return tuple(count)
    orders={key:total(h) for key,h in values.items()}
    def term(sig,p):
        v=(G**(2-len(sig))*wt(p),)+zero[1:]
        for t in sig:v=cross(v,orders.get(t,zero))
        return v
    masses=[total(term(s,p) for s,p in row.items()) for row in right]
    res=defaultdict(list)
    for i,j in doc['scheme']['rows']:
        for sig,p in left[i].items():
            res[sig].append(scale(wt(p),masses[j]))
    return {s:total(r) for s,r in res.items()}


def inspect(doc,prepared,plan,edits):
    labels=len(plan['x'])//2
    check(labels in (9,18),'pool count')
    types=tuple((k,r) for k in range(1,labels+1) for r in (0,1))
    _,_,frames,g,marks,sides=prepared
    word,widths,need=decode(plan,labels)
    left=tagged(doc,g,marks,plan,labels)
    right=released(doc,plan,g,marks,edits,widths)
    check(tuple(map(tuple,doc['scheme']['rows']))==((0,0),(1,2),(2,3),(3,4),(4,1)),
          'index pairs')
    for t in types:
        check(any((t,) in left[i] and () in right[j] for i,j in doc['scheme']['rows']),
              'one-mark completion')
    terms=codebooks(doc,frames,sides,need)
    print('policies',len(widths),'lists',len(terms),'classes',
          sum(map(len,terms.values())),digest(right,terms),flush=True)
    v=weighted(doc,left,right,terms,plan,word,types)
    out=prove(v,balance(v,plan,types),plan,types)
    if labels>9:
        out['total']=hex(out['total'])
        for field in ('demand','basis'):out[field]=[hex(x) for x in out[field]]
    print('total SHA-256',sha256(str(out['total']).encode()).hexdigest(),flush=True)
    return out


def trial():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan',type=Path,default=ROOT/'labels-plan.json')
    parser.add_argument('--save',type=Path,help='write totals for a new proposal')
    args=parser.parse_args()
    plan=json.loads(args.plan.read_bytes())
    doc=inputs()
    data=inspect(doc,prepare(doc,True),plan,json.loads((ROOT/'slots.json').read_bytes()))
    t=data['threshold']
    old=json.loads((ROOT/'slots-plan.json').read_bytes())['numerator']
    check(t>old and 100*3**99*(t-old)>DEN,'comparison')
    prior=json.loads((ROOT.parent/'marks'/'comparisons.json').read_bytes())
    sizes=[(int(r['M']),r['dimension']) for r in prior.values()]+[(367,5),(134753,10)]
    check(len(sizes)==20 and all(t**d>m*DEN**d for m,d in sizes),'earlier sizes')
    if args.save:
        with args.save.open('x') as f:json.dump(data,f,indent=1); f.write('\n')
    else:
        check(json.loads((ROOT/'labels-totals.json').read_bytes())==data,'totals')
    print('PASS labelled matching',t)


if __name__=='__main__':trial()
