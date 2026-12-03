"""Local join controls and a path-tuple replay beyond the former size bound."""
from itertools import combinations, permutations
from math import comb, isqrt


def orientations(n):
    pairs = list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        yield {(i,j) if mask>>b & 1 else (j,i) for b,(i,j) in enumerate(pairs)}


def directed_pair(edges,i,j):
    return (i,j) if (i,j) in edges else (j,i)


def mandatory_boxes(vertices,required,optional):
    return sum((-1)**s*comb(required,s)*(required+optional-s)**vertices
               for s in range(required+1))


def tuples(n,k,flipped):
    total = mandatory_boxes(n,k,1)
    if flipped:
        total += k*(mandatory_boxes(n-2,k-1,3)-mandatory_boxes(n-2,k-1,1))
    return total


if __name__ == "__main__":
    mixed = set()
    for edges in orientations(3):
        misses=0
        for s in range(3):
            u,v=directed_pair(edges,*sorted({0,1,2}-{s}))
            misses+=int((s,u) not in edges)+int((v,s) not in edges)
        mixed.add(misses)
    double=set()
    for edges in orientations(4):
        misses=0
        for j in (1,2,3):
            u,v=directed_pair(edges,0,j)
            a,b=directed_pair(edges,*sorted({0,1,2,3}-{0,j}))
            misses+=int((v,a) not in edges)+int((b,u) not in edges)
        double.add(misses)
    assert mixed=={0,4} and double=={1,3,5}
    print("three-vertex failure totals",sorted(mixed),"four-vertex totals",sorted(double))
    for n in range(3,8):
        for flipped in (False,True):
            for k in range(1,n+1):
                direct=0
                for s in range(k,n+1):
                    for word in permutations(range(n),s):
                        forced=sum((i>j) ^ (flipped and {i,j}=={0,n-1})
                                   for i,j in zip(word,word[1:]))
                        if forced<k:
                            direct+=comb(s-1-forced,k-1-forced)
                assert direct==tuples(n,k,flipped)
    print("direct path-tuple counts checked through seven vertices")
    for k in (18,24,48,96):
        n=isqrt(8*k*k)+1-k
        for flipped in (False,True):
            assert tuples(n,k,flipped)>tuples(n,k-1,flipped)
        print("k",k,"new sufficient size",n,"previous",2*k-2)
