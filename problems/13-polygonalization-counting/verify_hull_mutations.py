"""Exact four-site test of the Boolean hull-edge generating polynomial."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, permutations
from count import count_by_residual_conflicts, crosses, orientation


def family(k):
    hull = [(i,i*i) for i in range(k+1)]
    sites = list(hull)
    for i in range(k):
        a,b = hull[i:i+2]
        for den in range(2,len(sites)**2+3):
            point = tuple(x+Fraction(y-x,den) for x,y in zip(a,b))
            if all(orientation(x,y,point) for x,y in combinations(sites,2)
                   if (x,y)!=(a,b)):
                sites.append(point)
                break
        else:
            raise AssertionError("no generic probe")
    expected = {(i,i+1,k+1+i) for i in range(k)}
    triples = tuple(combinations(range(len(sites)),3))
    old = {t:orientation(*(sites[i] for i in t)) for t in triples}
    step = Fraction(1)
    while True:
        variants = {}
        for mask in range(1<<k):
            points = tuple(hull) + tuple((x,y+(step if mask>>i & 1 else -step))
                                          for i,(x,y) in enumerate(sites[k+1:]))
            if not all((orientation(*(points[i] for i in t)) * old[t] > 0)
                       if t not in expected else
                       (orientation(*(points[i] for i in t)) *
                        (1 if mask>>t[0] & 1 else -1)>0) for t in triples):
                break
            variants[mask] = points
        if len(variants) == 1<<k:
            return variants
        step /= 2


def verify(k):
    variants = family(k)
    full = (1<<k)-1
    points = variants[full]
    # Precompute conflicts so enumerating canonical words uses integer operations.
    edges = tuple(combinations(range(len(points)),2))
    mask_for = {edge:1<<i for i,edge in enumerate(edges)}
    conflicts = [mask_for[e]|mask_for[f] for e,f in combinations(edges,2)
                 if crosses(points,e,f)]
    histogram = Counter()
    for tail in permutations(range(1,len(points))):
        if tail[0]>tail[-1]:
            continue
        cycle = (0,)+tail+(0,)
        used = sum(mask_for[tuple(sorted(e))] for e in pairwise(cycle))
        if all(used & c != c for c in conflicts):
            pattern = sum(1<<i for i in range(k) if used & mask_for[i,i+1])
            histogram[pattern] += 1
    assert len(histogram) == 1<<k
    for mask,configuration in variants.items():
        predicted = sum(n for t,n in histogram.items() if t & mask == t)
        assert predicted == count_by_residual_conflicts(configuration)
    print(f"{k} mutations: all {1<<k} queries agree. Highest coefficient {histogram[full]}.")


if __name__ == '__main__':
    for size in (2,3,4):
        verify(size)
