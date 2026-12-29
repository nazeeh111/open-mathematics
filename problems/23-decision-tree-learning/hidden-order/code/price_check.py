"""Exhaustive two-bit product tasks, allowing arbitrary interleaving."""
from itertools import product
from functools import lru_cache
from math import prod


def check_width(k):
    widths = tuple(range(2*k))

    @lru_cache(None)
    def cherries(P, D, positions):
        if not P or not D:
            return 0
        def split(i):
            remaining = tuple(j for j in positions if j != i)
            costs = 0
            for b in (0, 1):
                costs += cherries(tuple(x for x in P if (x >> i)&1 == b),
                                  tuple(x for x in D if (x >> i)&1 == b), remaining)
            return max(1, costs)
        return min(split(i) for i in positions)

    def one_cost(P, D, positions):
        if not P:
            return 0
        if not D:
            return 1
        return min(sum(one_cost([x for x in P if (x >> i)&1 == b],
                                [x for x in D if (x >> i)&1 == b], positions-{i})
                       for b in (0,1)) for i in positions)

    tasks = []
    for labels in product((-1,0,1), repeat=4):
        P = tuple(i for i,v in enumerate(labels) if v==1)
        D = tuple(i for i,v in enumerate(labels) if v==0)
        if not P or not D:
            continue
        m = one_cost(P, D, {0,1})
        if k == 2 or m > 1:
            tasks.append((P,D,m))
    tested = tight = 0
    def join(parts):
        return tuple(sorted(sum(a << (2*j) for j,a in enumerate(letters)) for letters in product(*parts)))
    for rows in product(tasks, repeat=k):
        P,D,m = zip(*rows)
        pos = join(P)
        neg = tuple(sorted(a for j in range(k) for a in join(P[:j]+(D[j],)+P[j+1:])))
        c = cherries(pos,neg,widths)
        price = prod(m)//max(m)
        assert price <= c
        tested += 1
        tight += int(c==price)
    return tested,tight


if __name__=='__main__':
    if not __debug__:
        raise ValueError('Run without -O')
    for k in (2,3):
        print(k,check_width(k))
