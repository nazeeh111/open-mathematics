"""Check projection bounds and missing-pair graphs for the extended RS parent."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def projection_bounds():
    # Degree <= 4 expectations agree with Binomial(8,1/7).
    for roots, upper, target in [((1, 2, 3, 4), True, 707), ((1, 2, 3, 8), False, 672)]:
        values = [prod(Fraction(r-x, r) for r in roots) for x in range(9)]
        assert values[0] == 1
        assert all(v >= 0 if upper else v <= 0 for v in values[1:])
        expectation = sum(comb(8,x) * 6**(8-x) * v for x,v in enumerate(values)) / 7**8
        assert expectation * 2401 == target
    assert 2*6**4 - 7**4 == 191


def components(edges):
    graph = {i: set() for i in range(14)}
    for x, y in edges:
        graph[x].add(7+y)
        graph[7+y].add(x)
    unseen = set(graph)
    count = 0
    while unseen:
        stack = [unseen.pop()]
        count += 1
        while stack:
            fresh = graph[stack.pop()] & unseen
            unseen -= fresh
            stack.extend(fresh)
    return count


def rs_slices():
    # Evaluation at 0,...,6 and leading coefficient at infinity.
    sites = set(range(8))
    words = [tuple((a+x*(b+x*(c+x*d))) % 7 for x in range(7)) + (d,)
             for a,b,c,d in product(range(7), repeat=4)]
    profiles = Counter()
    for aligned in combinations(sorted(sites), 4):
        best = 0
        for fixed in combinations(aligned, 2):
            i,j = sorted(set(aligned)-set(fixed))
            shortened = [w for w in words if all(w[s] == 0 for s in fixed)]
            assert len(shortened) == 49
            for x,y in combinations(sorted(sites-set(aligned)), 2):
                missing = {(w[x],w[y]) for w in shortened if w[i] == 0 or w[j] == 0}
                assert len(missing) == 13
                best = max(best, components(missing))
        profiles[best] += 1
    assert profiles == {4:70}
    return profiles


if __name__ == '__main__':
    projection_bounds()
    print('672 <= 2401 p <= 707; at least 191 maximal eigenvalues on each cut')
    print('Best missing-graph component counts over the 70 alignment patterns:', rs_slices())
