from other_side import *
from itertools import product,combinations
from collections import Counter
from math import gcd
stats=Counter()
def audit(a,b,t,p,q,alltiles=False):
    o=PartialPacking(a,b,t,p,q)
    assert (o.W%a,o.H%a,o.W%b,o.H%b)==(1,t,b-t,b-1)
    if t<=4 or p==0 and q>=1:
        assert o.n==o.optimum==o.floor-int(t>2 and min(p,q)==0)
    if o.n is None:
        assert o.optimum is None and o.kind is None
        assert o.decision is not True
        stats['no construction']+=1
        return
    if o.decision is None:
        assert o.n<o.floor and o.optimum is None
    else:
        assert o.n==o.optimum==o.floor-int(not o.decision)
    rectangles=[g[:4] for g in o.grids]
    if o.inner:
        x,y=o.left,o.bottom
        rectangles.append((x,y,x+o.inner.H,y+o.inner.W))
    elif o.n0:
        rectangles.append((0,0,(t+1)*o.C+1,(t+1)*o.N-1))
    for l,r in combinations(rectangles,2):
        assert l[2]<=r[0] or r[2]<=l[0] or l[3]<=r[1] or r[3]<=l[1],(a,b,t,p,q,l,r)
    stats[o.kind]+=1
    if alltiles:
        events={}
        for k in range(o.n):
            x,y,w,h=o.tile(k)
            assert 0<=x<x+w<=o.W and 0<=y<y+h<=o.H and {w,h}=={a,b}
            events.setdefault(x,[]).append((True,(y,y+h)))
            events.setdefault(x+w,[]).append((False,(y,y+h)))
        live=set()
        for x in sorted(events):
            for start,interval in sorted(events[x]):
                if start:
                    assert interval not in live
                    live.add(interval)
                else:live.remove(interval)
            top=0
            for y,z in sorted(live):
                assert y>=top
                top=z
        assert not live
        stats['physical boards']+=1
        stats['physical tiles']+=o.n
    else:
        for k in {0,o.n-1}:
            x,y,w,h=o.tile(k)
            assert 0<=x<x+w<=o.W and 0<=y<y+h<=o.H and {w,h}=={a,b}
for a,b in product(range(3,20),repeat=2):
    if gcd(a,b)!=1:continue
    for t in range(1,min(a,b)-1):
        try:negative(a,b,t,0,0)
        except ValueError:continue
        for p,q in [(0,0),(0,1),(1,0),(1,1),(2,2),(4,5)]:
            audit(a,b,t,p,q)
for args in [(7,5,2,0,0),(10,7,2,0,0),(9,7,4,1,1),(9,7,4,0,0),(11,9,5,0,1),(11,9,6,1,0),(13,11,7,3,3),(13,11,8,0,1),(15,13,10,1,1),(17,15,12,4,5),(17,15,12,0,1)]:
    try:
        negative(*args)
    except ValueError:
        print('outside',args)
        continue
    audit(*args,True)
for t,p,q in [(9,3,3),(10,3,3),(18,4,4),(20,4,4),(22,4,5),(24,5,4)]:
    a,b=2*(t+3)+1,2*(t+3)-1
    audit(a,b,t,p,q)
print('PASS',stats)
