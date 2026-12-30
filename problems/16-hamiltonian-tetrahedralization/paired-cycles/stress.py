"""Stress test using exact parabola lifts and direct H-hexagon search."""
from functools import lru_cache
from itertools import combinations, product
from nonagon import H

@lru_cache(None)
def hexagons(n):
    def gaps(rem,k):
        if k==1:
            yield (rem,)
            return
        for step in range(1,rem-k+2,3):
            for later in gaps(rem-step,k-1):
                yield (step,)+later
    result=[]
    for ds in gaps(n,6):
        for start in range(ds[-1]):
            vertices=tuple(start+sum(ds[:i]) for i in range(6))
            intervals=tuple(tuple((v+i)%n for i in range(g+1))
                        for v,g in zip(vertices,ds) if g>1)
            result.append((vertices,intervals))
    return result

def verify(h):
    n=len(h)
    def area(a,b,c):
        return (b-a)*(c-a)*(c-b)
    @lru_cache(None)
    def det(a,b,c,d):
        return h[a]*area(b,c,d)-h[b]*area(a,c,d)+h[c]*area(a,b,d)-h[d]*area(a,b,c)
    @lru_cache(None)
    def flat(t):
        return all(not det(*t[:3],x) for x in t[3:])
    def obstruction():
        for i in range(n):
            P=tuple((i+j)%n for j in range(n))
            if not flat(P[4:]):continue
            val=[(-1)**j*det(*P[4:7],x)for j,x in enumerate(P[:4])]
            if min(val)>=0 or max(val)<=0:return True
        for i,j in combinations(range(n),2):
            if (i-j)%3:continue
            rest=tuple(t for t in range(n) if t not in (i,j))
            if flat(rest) and det(*rest[:3],i)*det(*rest[:3],j)<0:
                return True
        return False
    # For each candidate distinguished hexagon, test the signs in H under
    # rotations and reversal, then require each outer pentagon region nonflat.
    def exists():
        for T,pieces in hexagons(n):
            if any(flat(f) for f in pieces):continue
            for d in (-1,1):
                for i in range(6):
                    a,b,c,f,g,j=(T[(i+x*d)%6] for x in range(6))
                    s=det(a,b,c,f)
                    if s*det(a,b,f,g)>0 and s*det(a,f,g,j)<0:
                        return True
        return False
    a,b=obstruction(),exists()
    assert a!=b,(h,a,b)
    return int(a)

def data(n):
    for choices in product((1,0,-1),repeat=3):
        yield (1,)+choices+(0,)*(n-4)
    for i in range(4,n-3):
        for s in (-1,1):
            yield tuple(int(j==0)+s*int(j==i)for j in range(n))
    for i in range(4,n-1):
        for s in (-1,1):
            yield tuple(int(j==0)-int(j==2)+s*int(j==i)for j in range(n))
    yield tuple((-1)**i for i in range(n))
    yield tuple(i**3 for i in range(n))

for n in [9,12,15,18,21]:
    cases=set(data(n))
    blocked=sum(verify(h)for h in cases)
    print(n,len(cases),blocked,flush=True)
