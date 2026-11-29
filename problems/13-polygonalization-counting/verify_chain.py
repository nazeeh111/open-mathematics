"""Check hull-chain interpolation on straight and strictly convex chains."""
from itertools import combinations, permutations, pairwise
from math import comb
from count import orientation, contains_other_point, is_simple


def chain(external, m, convex):
    # Horizontal displacement is less than 1/(2+2*max height).
    scale = (m+1)*(2+2*max(y for x,y in external))
    flat = [(j,0) for j in range(m)] + [(scale*x,scale*y) for x,y in external]
    if not convex:
        return flat
    width = max(x for x,y in flat)-min(x for x,y in flat)
    stretch = 1+4*(1+width)*m*m
    return [(x,stretch*y+(x*x if i<m else 0)) for i,(x,y) in enumerate(flat)]


def histogram(external, m, convex):
    points = chain(external,m,convex)
    if convex:
        assert all(orientation(*t) for t in combinations(points,3))
    forbidden = {edge for edge in combinations(range(len(points)),2)
                 if contains_other_point(points,edge)}
    counts = [0]*(m+1)
    for tail in permutations(range(1,len(points))):
        if tail[0] > tail[-1]:
            continue
        path = (0,)+tail+(0,)
        edges = list(pairwise(path))
        if any(tuple(sorted(e)) in forbidden for e in edges) or not is_simple(points,path):
            continue
        gaps_used = {min(a,b) for a,b in edges if max(a,b)<m}
        assert all(abs(a-b)==1 for a,b in edges if max(a,b)<m)
        counts[m-len(gaps_used)] += 1
    return counts


if __name__ == "__main__":
    for external in [[(-4,5),(1,2),(5,6)], [(1,10),(1,14),(8,4),(5,7)]]:
        coefficients = []
        for m in range(1,6):
            hist = histogram(external,m,False)
            assert hist == histogram(external,m,True)
            coefficients.append(hist[m])
            assert hist[1:] == [comb(m-1,r)*a for r,a in enumerate(coefficients)]
        print("off-chain points:",len(external),"coefficients:",coefficients)
