"""Certify good reduction for rational decompositions of small residual tensors."""
from itertools import combinations
from collections import defaultdict

from mod4 import HERE, NAMES, indices


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            p = x.bit_length()-1
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def dependencies(forms, bound):
    # Over F2 each nonzero coefficient is 1; split each zero sum into two
    # equal disjoint halves of sizes at most ceil(bound/2).
    by_sum = defaultdict(list)
    masks = set()
    for size in range((bound+1)//2+1):
        for subset in combinations(range(len(forms)),size):
            value = mask = 0
            for i in subset:
                value ^= forms[i]
                mask |= 1<<i
            for other in by_sum[value]:
                if not mask & other and (mask|other).bit_count() <= bound:
                    masks.add(mask|other)
            by_sum[value].append(mask)
    return masks


def dyad(b,c):
    return sum(c << (16*i) for i in indices(b))


def retract(v, line):
    pivot = line.bit_length()-1
    return v ^ line if v>>pivot & 1 else v


def separates(a,b,c):
    k = len(a)
    if rank(a) != k:
        return False
    matrices = [dyad(x,y) for x,y in zip(b,c)]
    if rank(matrices) != k:
        return False
    sums = [0]
    for matrix in matrices:
        sums += [x^matrix for x in sums]
    for mask,matrix in enumerate(sums):
        if mask.bit_count() >= 2:
            if rank((matrix>>(16*i))&65535 for i in range(16)) < 2:
                return False
    for x,y in zip(b,c):
        projected = [dyad(retract(v,x),retract(w,y)) for v,w in zip(b,c)]
        if rank(projected) != k-1:
            return False
    return True


def audit(terms,k):
    axes = list(zip(*terms))
    assert all(len(set(axis))==47 and min(axis)>0 for axis in axes)
    circuits = [dependencies(axis,k) for axis in axes]
    exceptions = set()
    for left,right in combinations(circuits,2):
        for a in left:
            for b in right:
                mask = a|b
                if mask.bit_count() > k:
                    continue
                missing = [i for i in range(47) if not mask>>i & 1]
                for tail in combinations(missing,k-mask.bit_count()):
                    exceptions.add(mask | sum(1<<i for i in tail))
    failures = []
    for mask in exceptions:
        lists = [[axis[i] for i in indices(mask)] for axis in axes]
        if not any(separates(*lists[a:],*lists[:a]) for a in range(3)):
            failures.append(list(indices(mask)))
    return len(exceptions),sorted(failures)


if __name__ == '__main__':
    table = [[int(x,16) for x in l.split()] for l in (HERE/'binary.txt').read_text().splitlines()]
    for s,name in enumerate(NAMES):
        for k in (4,5):
            count,failures = audit([row[3*s:3*s+3] for row in table],k)
            print(name,k,count,len(failures),failures[:2],flush=True)
