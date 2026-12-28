"""Reconstruct the possible first margins and the three-row totals."""
from collections import Counter
from functools import cache
from itertools import product
from math import prod, isqrt, gcd
import json

from runtime import where,run
from cosines import table
if not __debug__:
    raise RuntimeError('Enable assertions.')


def project(x,d):
    return tuple(sum(x[i::d])for i in range(d))


def corr(x,s):
    return sum(v*x[i-s] for i,v in enumerate(x))


def decode(s):
    assert len(s)==111 and set(s)<=set("0123")
    return [2*int(x)-3 for x in s]


def encode(a):
    return ''.join(str((x+3)//2)for x in a)


def cube():
    return product(range(-3,4,2),repeat=3)


def energy(a):
    return sum(t*t for t in a)


def expand(a):
    y=[a[0]]+[None]*36
    for i in range(36):
        y[pow(2,i,37)]=a[1+i%(len(a)-1)]
    return tuple(y)


def pure(x):
    return tuple(corr(x,d)for d in (0,1,2))


def complements(data):
    e,a,b=data
    return 650-e,-18-a,-18-b


@cache
def small_partner():
    # Recompute this list. Then compare the full labelled set with
    # the expansions of the earlier independent length-37 census.
    *lines,last=run('margins').splitlines()
    values=set()
    for line in lines:
        label,*t=line.split()
        assert label=='margin' and len(t)==13
        y=expand(tuple(map(int,t)))
        assert sum(y)==1 and all(1<=abs(i)<=9 and i%2 for i in y)
        assert pure(y)==(613,-15,-19)
        assert all(corr(y,j)==(-15 if pow(j,18,37)==1 else -19) for j in range(1,37))
        values.add(y)
    other=set()
    for line in (where/'small.txt').read_text().splitlines():
        x,y=[tuple(map(int,s.split())) for s in line.split('|')]
        if x[1:5]*3!=x[1:]:continue
        for i in range(12):
            t=expand(y)
            w=tuple(t[j*pow(2,i,37)%37]for j in range(37))
            if pure(w)==(613,-15,-19):other.add(w)
    assert values==other and len(values)==len(lines)
    assert last.split()[0]=='totals' and int(last.split()[-1])==len(lines)
    print('Energy 613',last,flush=True)
    return tuple(sorted(values))


def pure_test(goal):
    e,a,b=goal
    assert e+18*(a+b)==1 and (a-b)%4==0
    c,d=e-(a+b)//2,(a-b)//2
    n,r=divmod(c*c-37*d*d,16)
    assert r==0 and n%37
    if n<0:return 'negative'
    assert c>0
    orders=[]
    for p in range(2,n+1):
        if n==1:break
        if n%p:continue
        m=0
        while not n%p:n//=p;m+=1
        f=next(i for i in range(1,37)if pow(p,i,37)==1)
        if f%2==0 and m%2:return 'valuation'
        orders.append(f)
    assert n==1 and orders and all(f%3==0 for f in orders)
    return 'nine' if all(f%9==0 for f in orders) else 'three'


def all_weights():
    for a,b,c in product(range(-7,8,2),repeat=3):
        w=(a,b,c,-a-b-c)
        if energy(w)<=68:yield w


def priority(w):
    return tuple(abs(a) if a<0 else a+9 for a in w)


def key(w):
    return min((w[i:]+w[:i]for i in range(4)),key=priority)


@cache
def pure_list():
    pool={}
    tally=Counter()
    inputs=list(all_weights())
    first=sorted(set(map(key,inputs)))
    assert len(inputs)==164 and len(first)==42
    keep=[]
    for w in first:
        x=expand((1,)+w)
        goal=complements(pure(x))
        kind=pure_test(goal)
        tally[kind]+=1
        if kind=='three':
            assert goal==(613,-15,-19)
            ys=small_partner()
        elif kind=='nine':
            ys=tuple(sorted(expand((1,)+v) for v in inputs if pure(expand((1,)+v))==goal))
        else:
            continue
        if not ys:continue
        for y in ys:
            assert sum(y)==1
            assert all(y[i]==y[(i*10)%37] for i in range(37))
            assert sum(i*z for i,z in enumerate(y))%37==0
            assert {c for c in range(37)if all((y[(10*i+c)%37]-y[i])%3==0
                        for i in range(37))}=={0}
            assert all(corr(y,d)+corr(x,d)==668*(d==0)-18 for d in range(37))
        if goal in pool:assert pool[goal]==ys
        pool[goal]=ys
        keep.append(w)
    assert tally=={'negative':16,'valuation':9,'nine':16,'three':1}
    assert len(keep)==11
    print('First weights',dict(tally),'with partners',len(keep),flush=True)
    return keep,pool


@cache
def triples():
    groups={}
    for i,j in product(range(-21,22,2),repeat=2):
        r=(i,j,1-i-j)
        if i<=j<=r[2] and energy(r)<=443:
            groups.setdefault(energy(r),[]).append(r)
    return {u:sorted(groups[446-k])for k,L in groups.items()if 446-k in groups for u in L}


def profiles():
    ans=set()
    for s in triples():
        for c in cube():
            w=[i-j for i,j in zip(s,c)]
            if sum(c)==1 and all(b%6==0 and (b-w[0])%18==0 for b in w):ans.add(s+c)
    order=[(-1,-1,3),(-5,-3,9),(-9,-5,15),(-5,-5,11),(-13,5,9),
           (-7,-3,11),(-13,7,7),(-7,-5,13)]
    assert len(ans)==len(order)==8 and {a[:3]for a in ans}==set(order)
    for s in order:
        for v in triples()[s]:
            assert ((3*energy(v)-1)//2)%37
    return sorted(ans,key=lambda v:order.index(v[:3]))


@cache
def trig():
    return '25846028\n'+' '.join(map(str,table()))+'\n'


def sources():
    weights,_=pure_list()
    qs=profiles()
    labels=''.join(' '.join(map(str,z))+'\n'for z in weights+qs)
    return trig()+labels


if __name__=='__main__':
    print(sources().splitlines()[2:])
