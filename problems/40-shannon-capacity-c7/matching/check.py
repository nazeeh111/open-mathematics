#!/usr/bin/env python3
"""Count all first and second marks in one exact balance calculation.

An unnormalized row count is an integer multiplier times the entire
integer weight of its local choices. Division into every constituent
alternative, including repeated requests, is then exact.
"""
import json
from collections import Counter, defaultdict
from math import gcd,prod
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'marks'))
from flow import (TYPES, DEN, G, check, inputs, prepare, instructions,
                  entries, books, digest, valuation, requests, add, unit, cross, scale)


def divide(n,d):
    a,b=divmod(n,d)
    check(b==0,'nonintegral elimination')
    return a


def solution(system):
    # Bareiss elimination. A row is an equation, the final entry is
    # the right hand side. Return a common multiple of the solution.
    dim=len(system)
    last=1
    for i in range(dim):
        if not system[i][i]:
            k=next(k for k in range(i+1,dim) if system[k][i])
            system[i],system[k]=system[k],system[i]
        row=system[i]
        pivot=row[i]
        for j in range(i+1,dim):
            r=system[j]
            before=r[i]
            for k in range(i+1,dim+1):
                r[k]=divide(pivot*r[k]-before*row[k],last)
            r[i]=0
        last=pivot
    den=abs(last)
    z=[0]*dim
    for i in reversed(range(dim)):
        r=system[i]
        z[i]=divide(den*r[-1]-sum(a*b for a,b in zip(r[:-1],z,strict=True)),r[i])
    return den,z


def balance(V,plan,types=TYPES):
    """Choose integer row multipliers. No estimate of a root is needed."""
    check(len(plan['u'])==len(types) and all(type(v) is int and 0<v<2*DEN for v in plan['u']),
          'row coefficients')
    u=dict(zip(types,plan['u'],strict=True))
    # Fix ratios at zero and two marks. Adjust the singleton factors
    # to get the exact same count on the two ends of each type.
    given={s:DEN**(2-len(s))*prod(u[t] for t in s) for s in V if len(s)!=1}
    check(set(V)-set(given)=={(t,) for t in types},'all singles')
    eq=[]
    for k,t in enumerate(types):
        lhs=[int(w==t)*V[w,][0]-V[w,][k+1] for w in types]
        rhs=sum(m*(V[s][k+1]-s.count(t)*V[s][0]) for s,m in given.items())
        eq.append(lhs+[rhs])
    den,freedom=solution(eq)
    c={s:v*den for s,v in given.items()}
    c.update({(t,):v for t,v in zip(types,freedom,strict=True)})
    common=gcd(*c.values())
    check(common>0 and min(c.values())>0,'nonpositive factor')
    return {s:n//common for s,n in c.items()}


def prove(V,c,plan,types=TYPES,degree=4,parameters=None):
    check(set(c)==set(V) and len(c)<=10**4,'rows covered')
    check(all(type(x) is int and x>0 for x in c.values()),'multipliers')
    slots=Counter()
    total=0
    for s,v in V.items():
        n=c[s]*v[0]
        check(n>0,'nonempty local sum')
        total+=n
        for t in s:slots[t]+=n
    check(min(slots[t] for t in types)>0,'nonzero supply')
    for j,t in enumerate(types):
        check(slots[t]==sum(c[s]*v[j+1] for s,v in V.items()),'ticket total')
    # Gain factor for a left signature s is
    # total / (c[s] * G^degree) times the product of
    # (role frequency among slots of this width) / (price).
    x=dict(zip(types,plan['x'],strict=True))
    ratios={}
    for s in V:
        top=total*prod(slots[t]*DEN for t in s)
        bot=c[s]*G**degree*prod((slots[k,0]+slots[k,1])*x[k,a] for k,a in s)
        ratios[s]=10**35*(top-bot)//bot
    lo=min(ratios.values())
    where=min(ratios,key=ratios.get)
    print('counts',len(c),'multiplier bits',max(v.bit_length() for v in c.values()),
          'total bits',total.bit_length(),'least relative gain',lo,'at',where,flush=True)
    check(lo>10**23,'common gain')
    check(3*DEN<plan['numerator']<4*DEN,'rate')
    ordered=sorted(V)
    check(ordered[0]==(),'unmarked row')
    return {'threshold':plan['numerator'],'total':total,'demand':[slots[t] for t in types],
            'basis':parameters or [c[()]]+[c[t,] for t in types],
            'gains':[ratios[s] for s in ordered]}


def local_sums(doc,left,right,joint,plan):
    wt=valuation(plan['numerator'])
    active=requests(plan,joint,wt)
    def right_row(sig,poly):
        v=unit(wt(poly)*G**(2-len(sig)))
        for t in sig:v=cross(v,active.get(t,unit(0)))
        return v
    R=[add(right_row(s,v) for s,v in block.items()) for block in right]
    out=defaultdict(list)
    for i,j in doc['scheme']['rows']:
        for s,poly in left[i].items():out[s].append(scale(wt(poly),R[j]))
    return {s:add(v) for s,v in out.items()}


def inspect(doc,prepared,plan):
    left,plain,frames,g,tags,sides=prepared
    widths,need=instructions(plan)
    right=entries(doc,plan,g,tags,widths)
    check(len(widths)<=512 and all(len(row)<=10000 for row in right),'width layout')
    for t in TYPES:
        check(any((t,) in left[i] and () in right[j] for i,j in doc['scheme']['rows']),
              'dummy position with one first mark')
    joint=books(doc,frames,sides,need)
    print('policies',len(widths),'lists',len(joint),'profiles',sum(map(len,joint.values())),
          digest(right,joint),flush=True)
    V=local_sums(doc,left,right,joint,plan)
    c=balance(V,plan)
    return prove(V,c,plan)


if __name__=='__main__':
    doc=inputs()
    proof=json.loads((ROOT/'plan.json').read_bytes())
    out=inspect(doc,prepare(doc,True),proof)
    check(out==json.loads((ROOT/'totals.json').read_bytes()),'balance statement')
    t=out['threshold']
    previous=3258850165564000000000000000000
    check(t==3258850315248000000000000000000 and (t-previous)*100*3**99>DEN,'threshold')
    source=ROOT.parent/'marks'
    records=json.loads((source/'comparisons.json').read_bytes())
    check(len(records)==18,'prior codes')
    checks=[(int(r['M']),r['dimension']) for r in records.values()]+[(367,5),(134753,10)]
    check(all(m>0 and t**d>m*DEN**d for m,d in checks),'previous lengths')
    print('PASS balanced mark supply',out['threshold'],flush=True)
