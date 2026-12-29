"""Checks for compressed integer row profiles. No external package is needed."""
from collections import Counter
from itertools import groupby,product
from math import gcd
from random import Random

from one_hole_splits import spectrum
from row_totals import interval,_transport


def direct(F,a,b):
    """Determine all totals by enumerating pairs of starts each row."""
    size = max(a,b)
    states = {(0,)*size:1}
    for row in F:
        following = {}
        for active,mask in states.items():
            remaining = row-active[0]
            for c in range(remaining//b+1):
                d,t = divmod(remaining-c*b,a)
                if t:
                    continue
                new = tuple(v+c*b*(i<a)+d*a*(i<b)
                            for i,v in enumerate(active[1:]+(0,),1))
                following[new] = following.get(new,0) | (mask<<c)
        states = following
    mask = states.get((0,)*size,0)
    return [k for k in range(mask.bit_length()) if mask>>k&1]


def check(a,b,F,stats):
    totals = direct(F,a,b)
    runs = [(len(list(parts)),value) for value,parts in groupby(F)]
    got = interval(a,b,runs)
    stats['row lists'] += 1
    if not totals:
        assert got is None,(a,b,F,got)
        return
    assert got and got.step==a*b//gcd(a,b)**2
    assert totals==list(range(got.first,got.last+1,got.step)),(a,b,F,totals,got)
    reverse = interval(b,a,[(1,w) for w in F])
    assert reverse.first==got.total-got.last and reverse.last==got.total-got.first
    for k in totals:
        assert k in got
        starts = [got.starts(k,y) for y in range(len(F))]
        assert sum(c for c,d in starts)==k
        assert sum(d for c,d in starts)==got.total-k
        restored = [0]*(len(F)+max(a,b))
        for y,(c,d) in enumerate(starts):
            assert min(c,d)>=0
            for j in range(a):
                restored[y+j] += c*b
            for j in range(b):
                restored[y+j] += d*a
        assert restored==list(F)+[0]*max(a,b)
        assert got.starts(k,-1)==got.starts(k,len(F))==(0,0)
        stats['decoded'] += 1
        stats['interior totals'] += got.first<k<got.last


def finite():
    stats = Counter()
    rng = Random(9819)
    for a,b in [(1,1),(1,2),(2,1),(2,3),(3,2),(2,4),(3,3),(4,6),(6,4)]:
        for F in product(range(4), repeat=4):
            check(a,b,F,stats)
        for _ in range(30):
            H = rng.randrange(max(a,b),20)
            F = [0]*H
            for _ in range(5):
                u,v = rng.choice(((a,b),(b,a)))
                start = rng.randrange(H-v+1)
                for i in range(v):
                    F[start+i] += u
            check(a,b,F,stats)
    for _ in range(70):
        # Keep all rows divisible by ab so the transportation subproblem
        # can be infeasible even when both residue scans have succeeded.
        a,b = (2,3)
        F = [a*b*rng.randrange(4) for _ in range(10)]
        check(a,b,F,stats)
    print('Direct row comparisons',dict(stats),flush=True)


def transport():
    rng = Random(295)
    checked = 0
    for _ in range(150):
        source = [rng.randint(1,3) for _ in range(3)]
        demand = [1,1,1]
        for _ in range(sum(source)-3):
            demand[rng.randrange(3)] += 1
        nodes = tuple(enumerate(source+[-x for x in demand]))
        links = [(u,3+v,rng.randrange(12),rng.randrange(12))
                 for u,v in product(range(3),repeat=2) if rng.randrange(4)]
        values = {r[:2]:r for r in links}
        def optimum(i,remaining,cost):
            if i==3:
                return 0
            best = None
            for x,y in product(range(source[i]+1),repeat=2):
                z = source[i]-x-y
                if z<0:
                    continue
                parts = (x,y,z)
                if any(t>remaining[j] or (t and (i,j+3) not in values)
                       for j,t in enumerate(parts)):
                    continue
                later = optimum(i+1,tuple(u-v for u,v in zip(remaining,parts)),cost)
                if later is None:
                    continue
                value = later+sum(t*values[i,j+3][cost] for j,t in enumerate(parts) if t)
                best = value if best is None else min(best,value)
            return best
        for cost in (2,3):
            got = _transport(nodes,links,cost,12)
            objective = None if got is None else sum(
                p.amount*(p.first if cost==2 else p.second) for p in got)
            assert objective==optimum(0,tuple(demand),cost)
            checked += 1
    print('Direct transport comparisons',checked,flush=True)


def large():
    # Two overlapping rectangles start in distinct residue classes.
    # Their total occupied load has only three runs. The number of class
    # labels, number of rows and possible counts are all very large.
    g = 2**113+5
    A,B = 2**1000+1,2**1000+3
    a,b = A*g,B*g
    w = A*B*g
    u,v = 2**127+3,2**81+1
    H = 2*w
    F = [(1,w*u),(H-1,w*(u+v)),(1,w*v)]
    p = interval(a,b,F)
    assert p and p.first==0 and p.last==2*A*B*(u+v) and p.step==A*B
    changes = {0:w*u,1:w*v,H:-w*u,H+1:-w*v}
    count = 0
    for k in (0,p.step,p.step*2*u,p.step*(2*u+1),p.last-p.step,p.last):
        for t in (0,1,2,a,a+1,b,b+1,w,w+1,H-b,H-b+1,H-a,H-a+1,H,H+1,H+b):
            c,d = p.starts(k,t)
            assert min(c,d)>=0
            value = b*(c-p.starts(k,t-a)[0])+a*(d-p.starts(k,t-b)[1])
            assert value==changes.get(t,0)
            count += 1
    print('Large profile',p.height.bit_length(),'height bits,',count,'queried rows',flush=True)


def frames():
    cases = 0
    for a,b in ((2,3),(3,5),(5,7),(11,13)):
        P = a*b
        for M,N in ((3,3),(2,5),(19,11),(2**201+1,2**123+7)):
            W,H = M*P+1,N*P+1
            x,y = (M//2)*P,(N//2)*P
            true = spectrum(W,H,a,b,(x,y,1,1))
            row = interval(a,b,((y,W),(1,W-1),(H-y-1,W)))
            assert (row.first,row.last,row.step)==(true.first,true.last,true.step)
            cases += 1
    print('Profile and geometric endpoints',cases,'frames',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    finite()
    transport()
    large()
    frames()
