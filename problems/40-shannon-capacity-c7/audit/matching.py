#!/usr/bin/env python3
"""Substitute the short vector of integer factors into the matching equations.

This replay expands the right alternatives, counts the orders actually
issued and checks each supply balance. It uses no derivatives, pivot
sequence, search or programs in the marks or matching directories.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from marked import (read,input_books,expressions,triples,systems,
                    frame_lists,unpack)
from stationary import short_lists

if not __debug__:raise RuntimeError('assertions required')
ROOT=Path(__file__).resolve().parents[1]
TYPES=list(product(range(1,10),range(2)))
G=10**45
DEN=10**30
P=10**42


def solve(left,right,links,joint,plan,witness,ordinary=False,labels=9):
    types=list(product(range(1,labels+1),range(2)))
    a=plan['numerator']
    assert a==witness['threshold'] and 3*DEN<a<4*DEN
    # Evaluate each coefficient exactly at the rational test point.
    # The result is independent of the extra downward grid roundings.
    @lru_cache(None)
    def monomials(d):
        return [DEN**(5*k)*a**(5*(d-k)) for k in range(d+1)]
    def amount(poly):
        d=max(poly)
        assert 0<=d<=60 and min(poly)>=0 and min(poly.values())>0
        table=monomials(d)
        return sum(w*table[k] for k,w in poly.items())*G//table[0]

    assert len(plan['x'])==len(plan['u'])==len(types)
    assert all(type(v) is int and 0<v<2*DEN for v in plan['x']+plan['u'])
    price=dict(zip(types,plan['x']))
    u=dict(zip(types,plan['u']))
    orders=defaultdict(list)
    assert 0<len(plan['policies'])<=512
    for g,seq in enumerate(plan['policies']):
        assert 0<len(seq)<=512 and sum(c[0] for c in seq)==P
        for cnt,j,*width in seq:
            assert cnt>0 and 0<=j<len(width)<=4
            assert ((len(width)==1 and -9<=width[0]<=-1)
                    or (ordinary and len(width)==1 and 11<=width[0]<=18)
                    or all(k in range(1,labels+1) for k in width))
            for roles,poly in joint[tuple(width)].items():
                num=amount(poly)*cnt
                den=P
                partners=[]
                for h,t in enumerate(zip(width,roles,strict=True)):
                    if h!=j:
                        num*=price[t]
                        den*=DEN
                        partners.append(t)
                mass=num//den
                assert mass>0
                orders[g,roles[j]].append((mass,partners))
    factors={g:sum(n for n,_ in row) for g,row in orders.items()}
    # The empty and one-mark multipliers are given. Recover the others
    # as prescribed scalar multiples of the empty multiplier.
    basis=witness['basis']
    assert len(basis)==len(types)+1 and min(basis)>0
    mult={():basis[0],**{(t,):v for t,v in zip(types,basis[1:])}}
    for block in left:
        for sig in block:
            if len(sig)<2:continue
            assert len(sig)==2
            n,r=divmod(basis[0]*prod(u[t] for t in sig),DEN**2)
            assert n>0 and r==0
            mult[sig]=n
    assert len(mult)==len(witness["gains"]) and len(mult)<=10000
    assert all(any((t,) in left[i] and () in right[j] for i,j in links) for t in types)
    assert all(len(s)<=10000 and () in s for s in right)

    # An alternative is an index pair with one right signature. Pool
    # after accumulating contributions to each right block. In particular
    # this calculation counts repeated requests with full multiplicity.
    left_counts=Counter()
    required=Counter()
    parts=0
    for i,j in links:
        base={s:amount(v)*mult[s] for s,v in left[i].items()}
        subtotal=sum(base.values())
        used=0
        for tau,p in right[j].items():
            w=amount(p)*G**(2-len(tau))*prod(factors.get(z,0) for z in tau)
            if w:
                parts+=len(base)
                used+=w
                for z in tau:required[z]+=w*subtotal
        for s,n in base.items():left_counts[s]+=n*used
    assert min(left_counts.values())>0 and set(left_counts)==set(mult)
    total=sum(left_counts.values())
    assert total==witness['total']
    supplied=Counter()
    for sig,n in left_counts.items():
        for t in sig:supplied[t]+=n
    assert [supplied[t] for t in types]==witness['demand']
    consumed=Counter()
    for z,N in required.items():
        q,r=divmod(N,factors[z])
        assert r==0
        for v,orderset in orders[z]:
            for s in orderset:consumed[s]+=q*v
    assert consumed==supplied
    print('exact division and agreement of',len(types),'parent totals,',parts,
          'positive index and signature choices',flush=True)

    bywidth=Counter()
    for (k,r),n in supplied.items():bywidth[k]+=n
    assert 0<sum(bywidth.values())<2*total
    assert len(witness['gains'])==len(mult)
    for sig,stored in zip(sorted(mult),witness['gains']):
        numerator=total
        denominator=G**4*mult[sig]
        for tag in sig:
            numerator*=DEN*supplied[tag]
            denominator*=price[tag]*bywidth[tag[0]]
        assert denominator>0 and numerator*10**12>denominator*(10**12+1)
        assert (numerator*10**35)//denominator-10**35==stored
    print('matching total SHA-256',sha256((str(total) if labels==9 else hex(total)).encode()).hexdigest(),flush=True)
    print('PASS',a,'least of',len(mult),'gain floors',min(witness['gains']),flush=True)


def run():
    doc=read(ROOT/'marks'/'ingredients.json.gz')
    plan=read(ROOT/'matching'/'plan.json')
    totals=read(ROOT/'matching'/'totals.json')
    cubes,stats,books=input_books(doc)
    G0,hit=expressions(doc,cubes,books)
    left=triples(doc,G0,hit,True)
    right=triples(doc,G0,hit,True,plan)
    frames=systems(doc['auxiliary'],cubes,stats)
    widths={tuple(a[2:]) for policy in plan['policies'] for a in policy}
    joint=frame_lists(doc,frames,True,{w for w in widths if len(w)>1})
    joint.update(short_lists(doc,books,unpack,widths))
    assert widths==set(joint)
    assert len(widths)==40 and sum(map(len,joint.values()))==319
    solve(left,right,doc['scheme']['rows'],joint,plan,totals)


if __name__=='__main__':run()
