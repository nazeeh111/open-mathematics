"""A skew first word with primitive power fixed by the order-nine column group.

Enumerate projections, then actual patterns of signs on all mixed triples.
The determinant in degree 24 is the square of the absolute norm we need.
"""
from collections import Counter,defaultdict
from itertools import product
from math import prod,isqrt
from pathlib import Path
import json
from periods import det,valuation,char37,prime_table
from columns import corr
from cosines import table

if not __debug__:
    raise SystemExit("Run Python without -O.")
here=Path(__file__).resolve().parent
H = {pow(127,i,333) for i in range(9)}
orbit = [pow(16,i,37) for i in range(9)]
reps = [1,2,36,35]
orbits = [[j*u%37 for u in orbit] for j in reps]
assert sorted(sum(orbits,[]))==list(range(1,37))
assert {(u%9,u%37) for u in H}=={(1,j) for j in orbit}


def energy(a):
    return sum(x*x for x in a)


def profiles():
    odds = range(-23,24,2)
    def triples(s):
        return [a for a in product(odds,repeat=3) if sum(a)==s and energy(a)<=585]
    result = set()
    for d,totals in [(5,(15,-13,-1)),(11,(-9,-1,11))]:
        wants = defaultdict(list)
        for a,b,c in triples(d):
            if (a-b-2)%18 or (b-c)%18:
                continue
            for h in odds:
                if (h-1)%18 and (h+1)%18:
                    continue
                x = (1,a,-c,h,b,-b,-h,c,-a)
                if energy(x)<=585:
                    wants[594-energy(x)].append(x)
        u,v,w = map(triples,totals)
        choose = defaultdict(list)
        for t in w:
            choose[energy(t)].append(t)
        for r,s in product(u,v):
            if r[0]!=min(r):
                continue
            left = energy(r)+energy(s)
            for n,options in wants.items():
                for t in choose.get(n-left,()):
                    y = tuple(j for triple in zip(r,s,t) for j in triple)
                    if y!=min(y,y[3:]+y[:3],y[6:]+y[:6]):
                        continue
                    cy = corr(y)
                    for x in options:
                        if all(a+b==668*(i==0)-74 for i,(a,b) in enumerate(zip(corr(x),cy))):
                            result.add((x,y))
    assert len(result)==12
    assert {(x[3],x[1::3]) for x,y in result}==set(product([-1,1],[(3,1,1),(5,3,3)]))
    assert all(len({v%3 for v in y[::3]})==3 for x,y in result if x[3]==-1)
    assert all(0 in {v%3 for v in y} for x,y in result if x[3]==1)
    print('ninth profiles',Counter((x[3],sum(x[1::3]))for x,y in result),flush=True)
    return result


def enumerate_signs():
    # Signed triples in increasing order of row, with 0 for the
    # common image of the two constant triples at ninth roots.
    mixed = [t for t in product((-1,1),repeat=3) if abs(sum(t))==1]
    empty = (0,0,0)
    patterns = [empty]+mixed
    head = []
    for p,q in product(patterns,repeat=2):
        if p[1]+q[1]==p[2]+q[2]:
            head.append((p,q))
    for v in product(patterns,repeat=4):
        k = v.count(empty)
        if not k or k>3:
            continue
        # The nonconstant part of the second row of triples
        # must have all three totals equal.
        s = tuple(map(sum,zip(*v)))
        if s[0]!=s[1] or s[1]!=s[2]:
            continue
        if not any((d+1)//3 - 9*s[0] in range(-9*k,9*k+1,2) for d in (5,11)):
            continue
        for p,q in head:
            z = k+(p==empty)+(q==empty)
            if z>3:
                continue
            for h in (1,-1):
                a = [0]*333
                # Use cyclic indices throughout.
                for j,x in enumerate([1,1,1,h,-1,1,-h,-1,-1]):
                    a[37*j] = x
                for t,w in enumerate((p,q)+v):
                    for b in orbits[t if t<2 else t-2]:
                        for r,x in enumerate(w):
                            i=(37*(3*r+int(t>=2))+297*b)%333
                            assert i%9==3*r+int(t>=2) and i%37==b
                            a[i]=x
                            a[-i]=-x
                assert a.count(0)==54*z
                yield h,z,a,(p,q)+v


def screen(a,cs,freq):
    for k in freq:
        x = sum(v*cs[(i*k+111)%333] for i,v in enumerate(a))
        if abs(2*x+10**6)>44733500:
            return False
    return True


def absolute(a):
    # Assign the same arbitrary sign to every zero triple. This
    # makes the half-evaluation integral without changing its power.
    b = [int(u>=0) for u in a]
    t = [167*(s==0)-v for s,v in enumerate(corr(b))]
    assert all(t[i]==t[127*i%333] for i in range(333))
    def at(r,j):
        return t[(37*r+297*j)%333]
    # Eliminate z^0 and tau^6,tau^7,tau^8, with tau of order nine.
    def cell(r,j,v,orb):
        u = 6+r%3
        return sum(at(r-v,j-k)-at(r-v,-k)-at(u-v,j-k)+at(u-v,-k)
                   for k in orb)
    mat = [[cell(r,j,v,orb) for v in range(6) for orb in orbits]
           for r in range(6) for j in reps]
    q = det(mat)
    n = isqrt(q)
    assert n*n==q and n>0
    return n


def obstruction(n,w):
    if type(w) is int:
        p = w
        group = {pow(p,i,333) for i in range(36)}
        assert p not in (3,37) and 332 in group
        f = next(i for i in range(1,37) if pow(p,i,333) in H|{-j%333 for j in H})
        assert valuation(n,p)%(2*f)==f
        return 'parity'
    assert prod(p**e for p,e in w)==n and len(dict(w))==len(w)
    assert n%37
    moving = []
    for p,e in w:
        assert e>0
        if p==3:
            assert 10 in {pow(3,j,37) for j in range(36)}
            continue
        group = {pow(p,i,333) for i in range(36)}
        if 332 not in group and 10 not in group:
            moving.append((p,e))
    if not moving:
        return 'fixed'
    assert len(moving)==1
    p,e = moving[0]
    assert e==1 and p%333==1 and char37(p)
    good = [a for a in product((0,1),repeat=9)
            if sum(x*pow(16,31*i,37) for i,x in enumerate(a))%37==0]
    assert len(good)==8 and all(a==a[3:]+a[:3] for a in good)
    return 'split'


def run():
    profiles()
    proof = json.loads((here/'primitive.json').read_text())
    accept = prime_table(proof['primes'])
    book = dict(proof['witness'])
    for w in book.values():
        for p in ([w] if type(w) is int else [p for p,e in w]):
            accept(p)
    freq = [i for i in range(1,333) if i%3 and i%37
            and i==min(i*g*s%333 for g in H for s in (-1,1))]
    assert len(freq)==12
    cs = table()
    tally = Counter()
    counts = Counter()
    used = Counter()
    for h,z,a,words in enumerate_signs():
        tally[z] += 1
        if not screen(a,cs,freq):
            continue
        n = absolute(a)
        reason = obstruction(n,book[n])
        counts[z,h,reason] += 1
        used[n] += 1
        if reason!='parity' and h==1:
            assert z==3 and 55-18*z==1
    assert tally=={1:576,2:1056,3:336}
    assert set(used)==set(book) and len(used)==14 and set(used.values())=={4}
    assert counts=={(3,-1,'parity'):20,(3,1,'parity'):16,(2,-1,'parity'):4,
                    (3,-1,'split'):4,(3,-1,'fixed'):4,(2,-1,'split'):4,(3,1,'split'):4}
    print('order nine',sum(tally.values()),sum(counts.values()),len(used),dict(counts),flush=True)


if __name__=='__main__':
    run()
