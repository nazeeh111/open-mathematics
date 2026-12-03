"""Counting formula on edge partitions, five-color boundary words and cube cuts."""
from collections import Counter
from itertools import product
from math import perm
from pilot import accepts_constraints, direct_accepts, named_constraints
from petersen_pole import EDGES as PETERSEN
from heawood_pole import EDGES as HEAWOOD


def partition_counts(edges):
    """Coefficient of each falling factorial for named multigraph edges."""
    incident,windows = named_constraints(edges)
    checks = [[] for _ in edges]
    for i,j in incident:
        checks[max(i,j)].append(((i,j),))
    for u,v in windows:
        checks[max(*u,*v)].append((u,v))
    counts = Counter()
    word = []

    def extend(classes):
        if len(word)==len(edges):
            counts[classes] += 1
            return
        constraints = checks[len(word)]
        for label in range(classes+1):
            word.append(label)
            if all(any(word[i]!=word[j] for i,j in clause) for clause in constraints):
                extend(max(classes,label+1))
            word.pop()
    extend(0)
    return counts


def replay():
    k33 = list(product(range(3), range(3,6)))
    counts = partition_counts(k33)
    assert counts == {6:24,7:60,8:18,9:1}
    assert sum(perm(6,k)*v for k,v in counts.items() if k<=6)==17280
    assert partition_counts([(0,1)]*3)=={3:1}
    for edges,words in [
        (PETERSEN,('401401401232434','401401402231434','401402403141243')),
        (HEAWOOD,('401401401122342403043','401401402132141044332','401402403123141143023')),
    ]:
        for suffix,word in zip(('111','112','123'),words,strict=True):
            colors = tuple(map(int,word))
            assert set(colors)==set(range(5))
            for i,b in enumerate(map(int,suffix)):
                assert colors[3*i]==4 and set(colors[3*i+1:3*i+3])=={0,b}
            assert accepts_constraints(named_constraints(edges),colors) and direct_accepts(edges,colors)
    cube = [(i,i^(1<<j)) for i in range(8) for j in range(3) if not i & (1<<j)]
    cuts = [mask.bit_count() for mask in range(1,255)
            if sum(((mask>>u)^(mask>>v))&1 for u,v in cube)<=3]
    assert Counter(cuts)=={1:8,7:8}
    print('K3,3 coefficients:',dict(sorted(counts.items())))
    print('Six five-color witnesses checked; cube cuts of size at most three:',Counter(cuts))


if __name__ == '__main__':
    replay()
