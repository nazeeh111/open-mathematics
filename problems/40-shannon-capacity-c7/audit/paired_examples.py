#!/usr/bin/env python3
"""Examples and failure controls from the independent paired-code review."""
from pathlib import Path
from runpy import run_path
from itertools import product, combinations
from functools import cache
from copy import deepcopy

reader=run_path(str(Path(__file__).resolve().with_name('paired.py')))
if __name__ == '__main__':
    reader['core']()
plans=reader['plans']
near=reader['near']
mask=reader['mask']
bits=reader['bits']
sep=reader['sep']
contact_product=reader['contact_product']
classify=reader['classify']
joint_products=reader['joint_products']


def confusable(x,y):
    return all(a is None or b is None or (near(a)>>b)&1 for a,b in zip(x,y,strict=True))


@cache
def examples(node):
    # One concrete partial word of each contact mask that occurs.
    if node.key is None and node.products is None:
        return {3:(None,)*node.width}
    out={}
    if node.key is not None:
        for p in node.points:
            out.setdefault(mask(p),(p,))
    else:
        for x,y in node.products:
            for (mx,u),(my,v) in product(examples(x).items(),examples(y).items()):
                out.setdefault(contact_product(mx,my),u+v)
    assert bool(node.classes[0])==bool(1 in out or 3 in out)
    assert bool(node.classes[1])==bool(2 in out)
    return out


def role(word):
    value=1
    for x in word:
        value=contact_product(value,3 if x is None else mask(x))
    return int(not (value&1))


@cache
def compatible_examples(x,y):
    # A witness in each realizable pair of contact masks, restricting to common splits.
    assert x.width==y.width
    if sep(x,y):
        return {}
    if x is y:
        return {(m,m):(word,word) for m,word in examples(x).items()}
    if (x.key is None and x.products is None) or (y.key is None and y.products is None):
        return {(r,s):(a,b) for (r,a),(s,b) in product(examples(x).items(),examples(y).items())}
    out={}
    if x.key is not None:
        for a in x.points:
            for b in bits(near(a)&y.points_bits):
                out.setdefault((mask(a),mask(b)),((a,),(b,)))
    elif x.products[0][0].width==y.products[0][0].width:
        for (xl,xr),(yl,yr) in product(x.products,y.products):
            if sep(xl,yl) or sep(xr,yr):
                continue
            left=compatible_examples(xl,yl)
            right=compatible_examples(xr,yr)
            for ((m,n),(a,b)),((u,v),(c,d)) in product(left.items(),right.items()):
                key=contact_product(m,u),contact_product(n,v)
                out.setdefault(key,(a+c,b+d))
    return out


def single_separation(keys,i,j,pos):
    for (name,x),(other,y) in combinations(joint_products(keys),2):
        if tuple(k for k,(a,b) in enumerate(zip(x,y)) if sep(a,b))!=(pos,):
            continue
        choices=[]
        for k,(u,v) in enumerate(zip(x,y)):
            if k==pos:
                choices.append([(next(iter(examples(u).values())),next(iter(examples(v).values())))])
            else:
                choices.append(list(compatible_examples(u,v).values()))
        for trial in product(*choices):
            first,second=zip(*trial)
            xroles=tuple(map(role,first))
            yroles=tuple(map(role,second))
            c,d=classify(i,j,xroles),classify(i,j,yroles)
            if c==d:
                continue
            assert tuple(k for k,(u,v) in enumerate(trial) if not confusable(u,v))==(pos,)
            print('entry',pos,'alone separates two joint words of distinct kinds',c,d,'in',name,other,flush=True)
            print(' ',first,'\n ',second,flush=True)
            return True
    return False


def show_star_and_parent():
    plan=plans['rebalance']
    desc,=[c for c in plan['couplings'] if 495 in c['rows']]
    assert desc==dict(rows=[495,496,1664,4272],slots=[2,1],query=[1,0,6,8,3,39])
    assert reader['rows'][495][1][1]==1241
    assert reader['prefix'](1241)==('*',6)
    i,j,*keys=desc['query']
    prod_row,=[n for label,n in joint_products(tuple(keys)) if label=='BBBB']
    first=tuple(examples(n)[1] for n in prod_row)
    second=(examples(prod_row[j])[2],)+first[1:]
    assert tuple(map(role,first))==(0,0,0,0) and tuple(map(role,second))==(1,0,0,0)
    assert classify(i,j,tuple(map(role,first)))==classify(i,j,tuple(map(role,second)))==0
    assert [(a,b) for a,b in zip(first,second) if a!=b]==[(first[j],second[j])]
    assert not confusable(first[j],second[j])
    print('star omission collapses two legal BBBB alternatives at row 495. Ordered slot roles PP and PQ.',flush=True)
    print('  differing entry',first[j],second[j],'shared entries',first[1:],flush=True)
    for entry in (2,3):
        exists=single_separation(tuple(keys),i,j,entry)
        if not exists:
            print('no single-separation example located for entry',entry,flush=True)
    for what in ('width','index','duplicate'):
        p=deepcopy(plan)
        d,=[d for d in p['couplings'] if 495 in d['rows']]
        if what=='width':
            d['query'][2]=7
        elif what=='index':
            d['query'][0]=d['query'][1]
        elif what=='duplicate':
            p['couplings'].append(d.copy())
        try:
            reader['groups_for'](p)
        except AssertionError:
            print('rejected modified',what,flush=True)
        else:
            raise AssertionError(('unexpected acceptance',what))


def equal_width():
    data=plans['rebalance']
    d,=[c for c in data['couplings'] if 526 in c['rows']]
    i,j,*keys=d['query']
    assert keys[i]==keys[j]==9 and (i,j)==(2,1)
    by_role=reader['joint'](tuple(keys))
    rnd=reader['rounder'](data['numerator'])
    lhs=rnd(by_role[2,0,1])
    rhs=rnd(by_role[2,1,0])
    print('equal local widths in row 526, ordered QP and PQ integer masses',lhs,rhs,'different',lhs!=rhs,flush=True)
    assert classify(i,j,(2,0,1))==1 and classify(i,j,(2,1,0))==0


show_star_and_parent()
equal_width()
print('PASS local controls',flush=True)
