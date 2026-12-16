"""Check weighted deletion and contraction against direct counts at each length."""
from functools import lru_cache
from itertools import combinations,permutations
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions")

@lru_cache(None)
def orders(V):
    # Root each order at the first label, chosen deterministically.
    return [(V[0],)+P for P in permutations(V[1:])]

def cycle(A,V):
    return sum(prod(A[x][y] for x,y in zip(P,P[1:]+P[:1])) for P in orders(V))

def test(n, sample=None):
    I=tuple(range(n))
    pairs=list(combinations(I,2))
    grids=[sample] if sample else range(1<<len(pairs))
    checked=0
    def graph(mask):
        A=[[0]*n for _ in I]
        for b,(x,y) in enumerate(pairs):
            A[x][y]=(mask>>b)&1
            A[y][x]=1-A[x][y]
        return A
    @lru_cache(None)
    def direct(mask):
        A=graph(mask)
        return [sum(cycle(A,V) for V in combinations(I,L)) for L in range(3,n+1)]
    for mask in grids:
        A=graph(mask)
        counts=direct(mask)
        # Clear n in D and z. Each formula is homogeneous of degree n before multiplying R.
        a=[i+2 for i in I]
        b=[(n-i)**2+1 for i in I]
        D=[[a[x]*b[y]*(int(x==y)+2*A[x][y]) for y in I] for x in I]
        z=[2*a[i]*b[i] for i in I]
        scale=prod(z)
        for L in range(3,n+1):
            assert counts[L-3]*scale==sum(cycle(D,V)*prod(z[i] for i in I if i not in V)
                                          for V in combinations(I,L))
        def forced(i,j):
            M=[row.copy() for row in D]
            for row in M:
                row[i],row[j]=row[j],row[i]
            rem=tuple(x for x in I if x!=i and x!=j)
            return [2*a[i]*b[j]*sum(cycle(M,(j,)+W)*prod(z[x] for x in rem if x not in W)
                                    for W in combinations(rem,L-2)) for L in range(3,n+1)]
        d=list(map(sum,A))
        for bit,(x,y) in enumerate(pairs):
            if not A[x][y]:
                x,y=y,x
            after=direct(mask ^ (1<<bit))
            assert counts[0]-after[0]==1+d[y]-d[x]
            plus,minus=forced(y,x),forced(x,y)
            assert all((f-c)*scale==p-q for c,f,p,q in zip(counts,after,plus,minus))
            # Confirm both individual forced counts using inspection of rooted cycles.
            for i,j,weighted in [(x,y,minus),(y,x,plus)]:
                for L in range(3,n+1):
                    reference=sum(prod(A[u][v] for u,v in zip((j,)+P,P+(i,)))
                                  for P in permutations([u for u in I if u not in (i,j)],L-2))
                    assert weighted[L-3]==reference*scale
            checked+=1
    print("order",n,"inputs",len(grids),"reversals",checked,"exact-length comparisons",checked*(n-2))

for n in (3,4,5):
    test(n)
Q=[102,76,88,49,35,70,24]
test(7,sum(((Q[x]>>y)&1)<<k for k,(x,y) in enumerate(combinations(range(7),2))))
