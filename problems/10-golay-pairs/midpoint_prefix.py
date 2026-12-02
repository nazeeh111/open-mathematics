"""Symbolic prefix and finite-field classification for midpoint four-tap filters."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from bisect import bisect_left

SYMBOLS = ((0, 0), (1, 1), (1, -1), (-1, 1), (-1, -1))


def refinement(root,h,ell):
    c=2*h
    b=ell*(1-root)
    direct=(1,c,b,0,root)
    reverse=direct[::-1]
    vals=[[(v*a-root*u*t)%5 for a,t in SYMBOLS] for u,v in zip(direct,reverse)]
    masks=[[0]*5 for _ in range(5)]
    i=0
    for letters in product(range(5),repeat=5):
        if sum(vals[k][j] for k,j in enumerate(letters))%5==0:
            for k,j in enumerate(letters):masks[k][j]|=1<<i
            i+=1
    unions=[[sum(mask for j,mask in enumerate(col) if d>>j&1) for d in range(32)] for col in masks]
    @lru_cache(None)
    def refine(ds):
        possible=(1<<i)-1
        for k,d in enumerate(ds):possible &= unions[k][d]
        if not possible:return None
        return tuple(sum(1<<j for j,m in enumerate(col) if m & possible) for col in masks)
    return refine


def possible(q,m,refine):
    r,s=q.numerator,q.denominator
    delays=(0,r,s,2*s-r,2*s)
    ks={i*r+j*s for i,j in product(range(-m,m+1),repeat=2) if i*r+j*s>=0}
    labels=sorted({k-d for k in ks for d in delays})
    indices={k:i for i,k in enumerate(labels)}
    rows=[tuple(indices[k-d] for d in delays) for k in sorted(ks)]
    adjacent=[set() for _ in labels]
    for i,row in enumerate(rows):
        for col in row:adjacent[col].add(i)
    def search(ds,pending):
        while pending:
            row=rows[pending.pop()]
            new=refine(tuple(ds[v] for v in row))
            if new is None:return False
            for v,mask in zip(row,new):
                if ds[v]!=mask:
                    ds[v]=mask
                    pending.update(adjacent[v])
        ambiguous=[(d.bit_count(),v) for v,d in enumerate(ds) if d.bit_count()>1]
        if not ambiguous:return True
        v=min(ambiguous)[1]
        for a in (2,4,8,16):
            if a & ds[v]:
                c=ds.copy()
                c[v]=a
                if search(c,adjacent[v].copy()):return True
        return False
    return search([1 if k<0 else 2 if k==0 else 30 for k in labels],set(range(len(rows))))


def cells(m):
    b=2*m+2
    cuts=sorted({Fraction(i,j) for j in range(1,b+1) for i in range(j+1)})
    return sorted(set(cuts[1:-1])|{Fraction(x.numerator+y.numerator,x.denominator+y.denominator)
                                  for x,y in zip(cuts,cuts[1:])})


def coarser_sample(q, breaks):
    i=bisect_left(breaks,q)
    if breaks[i]==q:
        return q
    a,b=breaks[i-1:i+1]
    return Fraction(a.numerator+b.numerator,a.denominator+b.denominator)


def classify():
    small, large = 8, 12
    cuts = sorted({Fraction(i,j) for j in range(1,2*small+3) for i in range(j+1)})
    small_cells, large_cells = cells(small), cells(large)
    total = 0
    cases = []
    for root,h,ell in product((2,3),(-1,1),(-2,-1,1,2)):
        refine=refinement(root,h,ell)
        surviving={q for q in small_cells if possible(q,small,refine)}
        refined=[]
        for q in large_cells:
            if coarser_sample(q,cuts) not in surviving:
                continue
            # An already isolated surviving point can be tested directly too.
            total += 1
            if possible(q,large,refine):
                refined.append(q)
                cases.append((root,h,ell,q))
        print(root,h,ell,'coarse',len(surviving),'final',list(map(str,refined)),flush=True)
    assert cases == [(3,-1,1,Fraction(3,4)),(3,1,1,Fraction(3,4))]
    print('coarse checks',len(small_cells)*16,'refined checks',total)

if __name__=='__main__':
    classify()
