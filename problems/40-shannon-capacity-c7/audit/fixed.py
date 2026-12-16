from itertools import combinations
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")
n = 382
bad = {0,1,3,4,12,26,31,33,55,61,70,149,164,198,218,296,327,335,373,380}
ps = (40,123,40,123,40)
def related(x,y): return all((a-b)%7 in (6,0,1) for a,b in zip(x,y))
def build(h): return [tuple((7**(i+1)*v+t)//n%7 for i,t in enumerate(h)) for v in range(n)]
def conflicts(im): return tuple((a,b) for a,b in combinations(range(n),2) if related(im[a],im[b]))
@lru_cache(maxsize=None)
def maximum(E):
    if not E: return ()
    a,b=E[0]
    take=((a,b),)+ maximum(tuple(e for e in E if a not in e and b not in e))
    if all(a not in e for e in E[1:]) or all(b not in e for e in E[1:]): return take
    skip=maximum(E[1:])
    return max(take,skip,key=len)
@lru_cache(maxsize=None)
def cover(E):
    if not E: return ()
    return min(((x,)+cover(tuple(e for e in E if x not in e)) for x in E[0]),key=len)
assert all(2*i//109==(7*i+3)//382 for i in range(382))
for h in ((0,14,83,220,379),(0,0,0,0,0),tuple(7*t+3 for t in ps)):
    im=build(h)
    if h[0]==283:
        assert im==[tuple((7**i*v+t)%382*2//109 for i,t in enumerate(ps)) for v in range(n)]
    E=conflicts(im)
    M=maximum(E)
    C=cover(E)
    assert len(set(im))==n and len(set(sum(M,())))==2*len(M) and all(e in E for e in M)
    assert all(any(x in C for x in e) for e in E)
    # Matching and cover need not coincide. The zero-phase image has
    # a component on 13 vertices with matching 5 and minimum cover 7.
    expected={(0,14,83,220,379):(20,20), (0,0,0,0,0):(25,27),
              tuple(7*t+3 for t in ps):(25,25)}
    assert (len(M),len(C))==expected[h]
    if h[1]==14:
        assert len(bad)==20 and all(any(x in bad for x in e) for e in E)
        assert sum(1 for a,b in combinations(set(range(n))-bad,2) if not related(im[a],im[b]))==65341
    print(h,'distinct',len(set(im)),'edges',len(E),'isolates',n-len(set(sum(E,()))),'matching',len(M),'min deletion',len(C),'code',n-len(C))
    print('matched pairs',M)
    print('cover',C)
