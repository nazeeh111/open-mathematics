"""Variant with a right policy specified per physical slot.

The two sides can have different row sets. The first side has the same
ordered marks as before. A required right comparison may use any slot
with a marked pair of different roles and the same policy.
"""
from collections import Counter,defaultdict
from math import comb
from pathlib import Path
import json
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
sys.path.insert(0,str(ROOT.parent/'marks'))
from flow import EDGE, TYPES, DEN, inputs, prepare, check, instructions, books, digest
from raw import times
from matching.check import balance, prove, local_sums


def policies(plan):
    # Check the common simplex conditions after decoding the positive
    # singleton labels 11 to 18 for ordinary products of the seed.
    numeric=[]
    need=set()
    for rows in plan['policies']:
        revised=[]
        for n,j,*b in rows:
            need.add(tuple(b))
            if len(b)==1 and b[0]>9:
                check(11<=b[0]<=18,'ordinary power')
                b=[b[0]-9]
            revised.append([n,j,*b])
        numeric.append(revised)
    w,_=instructions({**plan,'policies':numeric})
    check(len(w)<=256,'reservation budget')
    return w,need


def codebooks(doc,frames,sides,need):
    extra={b for b in need if len(b)==1 and b[0]>9}
    built=books(doc,frames,sides,need-extra)
    _,n,a,d,*_=doc['factors']
    for b in extra:
        k=b[0]-9
        p,q=len(n),len(a)+len(d)
        # The product is a code. Its even and odd parts have roles P,Q.
        coeff=[0,0]
        for i in range(k+1):
            coeff[i%2]+=comb(k,i)*p**(k-i)*q**i
        built[b]={(i,):{k:v} for i,v in enumerate(coeff)}
    return built


def released(doc,plan,state,mark,changes,widths):
    edits={(j,r):t for j,r,t in changes}
    check(len(edits)==len(changes),'duplicate replacement')
    seen=set()
    masks=[defaultdict(int) for _ in range(3)]
    tickets=[defaultdict(int) for _ in range(3)]
    ids=[0]*5
    heads=[]
    products=[]
    counters=Counter()
    for i,rows in enumerate(doc['blocks']):
        table=defaultdict(Counter)
        for _,v,_ in rows:
            t=tuple(edits.get((j,r),r) for j,r in enumerate(v))
            q=len(heads)
            ids[i]|=1<<q
            check(all(type(y) is int and 0<=y<len(mark) for y in t)
                  and [state.width[y] for y in t]==[7,13,10],'slot widths')
            tags=[]
            order=[]
            for j,r in enumerate(t):
                masks[j][r]|=1<<q
                if t[j]!=v[j]:
                    seen.add((j,v[j]))
                    counters['edits']+=1
                if mark[r] is not None:
                    k,a=mark[r]
                    g=plan['tags'][q][len(tags)]
                    check(type(g) is int and 0<=g<len(widths) and widths[g]==k,'right policy')
                    tickets[j][g,a]|=1<<q
                    order.append((j,g,a))
                    tags.append((g,a))
            check(len(tags)==len(plan['tags'][q])<=2,'right marks')
            counters[len(tags)]+=1
            table[tuple(tags)].update(times(*(state.value[r] for r in t)))
            heads.append((i,t,order))
        check(() in table and len(table)<10000,'right table')
        products.append({k:dict(v) for k,v in table.items()})
    check(len(heads)==len(plan['tags'])==6329 and seen==set(edits),'address set')
    linked=[sum(b for j,b in enumerate(ids) if i==j or (min(i,j),max(i,j)) in EDGE)
            for i in range(5)]
    tests=[{t:sum(m for s,m in group.items() if state.gap(t,s)) for t in group}
           for group in masks]
    hist=[0]*3
    for q,(i,row,order) in enumerate(heads):
        pending=((1<<q)-1)&linked[i]
        for j,t in enumerate(row):pending&=~tests[j][t]
        for j,g,a in order:
            hit=pending&tickets[j][g,1-a]
            hist[j]+=hit.bit_count()
            pending^=hit
        check(pending==0,'missing right comparison in row '+str(q))
    print('slot replacements',counters['edits'],'marks',[counters[j] for j in range(3)],
          'witnesses',hist,'tables',list(map(len,products)),flush=True)
    return products


def inspect(doc,prepared,plan,changes):
    left,plain,frames,g,marks,sides=prepared
    widths,need=policies(plan)
    right=released(doc,plan,g,marks,changes,widths)
    check(tuple(map(tuple,doc['scheme']['rows']))==((0,0),(1,2),(2,3),(3,4),(4,1)),
          'outer rows')
    for t in TYPES:
        check(any((t,) in left[i] and () in right[j] for i,j in doc['scheme']['rows']),
              'one-mark completion')
    terms=codebooks(doc,frames,sides,need)
    print('slot policies',len(widths),'lists',len(terms),'role classes',
          sum(map(len,terms.values())),digest(right,terms),flush=True)
    v=local_sums(doc,left,right,terms,plan)
    return prove(v,balance(v,plan),plan)


if __name__=='__main__':
    doc=inputs()
    plan=json.loads((ROOT/'slots-plan.json').read_bytes())
    changes=json.loads((ROOT/'slots.json').read_bytes())
    result=inspect(doc,prepare(doc,True),plan,changes)
    check(result==json.loads((ROOT/'slots-totals.json').read_bytes()),'result')
    print('PASS slot allocation',result['threshold'],flush=True)
