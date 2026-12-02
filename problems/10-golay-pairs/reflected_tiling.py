"""Symbolic prefix tiling of the half-line for all reflected F5 mixed filters."""
from fractions import Fraction
from functools import lru_cache
from itertools import product

EXCEPTIONS = {Fraction(1,3),Fraction(2,3),Fraction(3),Fraction(4)}

def feasible(r,s,m):
    # Retain cover equations at all nonnegative target positions in this box.
    targets=sorted({a*r+b*s for a,b in product(range(-m,m+1),repeat=2) if a*r+b*s>=0})
    shapes=[(0,r,2*s,r+2*s,t) for t in (s,r+s)]
    # An overlap at any position rules out simultaneous placements.
    placements=sorted({tuple(sorted(j-u+v for v in tile))
                       for j in targets for tile in shapes if len(set(tile))==5
                       for u in tile if j>=u})
    points=sorted(set(targets).union(*(set(tile) for tile in placements)))
    ind={j:1<<i for i,j in enumerate(points)}
    covers={j:[] for j in targets}
    for tile in placements:
        mask=sum(ind[x] for x in tile)
        for x in tile:
            if x in covers: covers[x].append(mask)
    @lru_cache(maxsize=None)
    def solve(filled):
        best=None
        for j in targets:
            if filled & ind[j]:continue
            allowed=[t for t in covers[j] if not t & filled]
            if not allowed:return False
            if best is None or len(allowed)<len(best):best=allowed
            if len(best)==1:break
        return best is None or any(solve(filled|t) for t in best)
    return solve(0)

def earliest_hole(r, s, m):
    """Independent set-based DFS. Construct legal alternatives on demand."""
    shapes = [frozenset((0,r,2*s,r+2*s,t)) for t in (s,r+s)]
    targets = {i*r+j*s for i,j in product(range(-m,m+1),repeat=2)
               if i*r+j*s >= 0}
    def search(occupied):
        missing = targets - occupied
        if not missing:
            return True
        hole = min(missing)
        for shape in shapes:
            if len(shape) < 5:
                continue
            for offset in shape:
                start = hole-offset
                if start < 0:
                    continue
                sites = {start+z for z in shape}
                if occupied.isdisjoint(sites) and search(occupied | sites):
                    return True
        return False
    return search(set())


def check(m):
    # Each occupied site considered is a target minus a tile offset plus
    # a tile offset. Its bidegree lies in [-m-1,m+1] x [-m-2,m+2].
    cuts=sorted({Fraction(b,a) for a in range(1,2*m+3) for b in range(1,2*m+5)})
    samples=[(cuts[0]/2,False), (cuts[-1]+1,False)]
    samples += [(f,True) for f in cuts]
    samples += [(Fraction(a.numerator+b.numerator,a.denominator+b.denominator),False)
                for a,b in zip(cuts,cuts[1:])]
    yes=[]
    for q,point in samples:
        a=feasible(q.numerator,q.denominator,m)
        b=earliest_hole(q.numerator,q.denominator,m)
        assert a==b,(q,point)
        if a:yes.append((q,point))
    if m == 4:
        assert len(samples)==153 and set(yes)=={(q,True) for q in EXCEPTIONS}
    return len(samples),yes

if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('radius',type=int,default=4,nargs='?')
    m=cli.parse_args().radius
    count,yes=check(m)
    print(m,count,len(yes),[(str(q),point) for q,point in yes],flush=True)
