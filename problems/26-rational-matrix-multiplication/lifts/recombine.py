"""Enumerate five-term binary recombinations of the exceptional residuals."""
from itertools import combinations
from collections import Counter

from specialization import HERE, NAMES, audit, dyad, rank


def span(vectors):
    points = [0]
    for x in vectors:
        points += [z^x for z in points]
    return set(points)


def schemes(terms):
    first,second,third = map(list,zip(*terms))
    original = [dyad(v,w) for v,w in zip(second,third)]
    slices = []
    for bit in range(16):
        x = 0
        for u,m in zip(first,original):
            if u>>bit & 1:
                x ^= m
        slices.append(x)
    # L is the space of 4-dimensional slices in the ambient paired matrix space.
    basis = []
    for x in slices:
        if rank(basis+[x]) > len(basis):
            basis.append(x)
    space = span(basis)
    assert len(space) == 16
    pairs = {dyad(v,w):(v,w) for v in span(second)-{0} for w in span(third)-{0}}
    assert rank(space & pairs.keys()) < 4
    found = set()
    for coset in {min(x^y for y in space) for x in pairs if x not in space}:
        candidates = (space | {x^coset for x in space}) & pairs.keys()
        for matrices in combinations(sorted(candidates),5):
            if rank(matrices) != 5:
                continue
            coordinates = {0:0}
            for j,m in enumerate(matrices):
                coordinates.update({x^m:mask|(1<<j) for x,mask in coordinates.items()})
            factors = [sum(1<<i for i,x in enumerate(slices) if coordinates[x]>>j & 1)
                       for j in range(5)]
            assert all(factors)
            found.add(tuple(sorted((u,*pairs[m]) for u,m in zip(factors,matrices))))
    assert tuple(sorted(map(tuple,terms))) in found
    return found


if __name__ == '__main__':
    table = [[int(x,16) for x in line.split()] for line in (HERE/'binary.txt').read_text().splitlines()]
    for s,name in enumerate(NAMES):
        terms = [row[3*s:3*s+3] for row in table]
        _,failures = audit(terms,5)
        hist = Counter()
        for f in failures:
            results = schemes([terms[i] for i in f])
            hist[len(results)] += 1
            if len(results)>1:
                from mod4 import contradiction,linear_system
                for alt in results:
                    full = [t for i,t in enumerate(terms) if i not in f]+list(alt)
                    rows,rhs = linear_system(full)
                    if contradiction(rows,rhs) is None:
                        raise RuntimeError((name, f, alt, 'liftable recombination'))
        print(name,sorted(hist.items()))
