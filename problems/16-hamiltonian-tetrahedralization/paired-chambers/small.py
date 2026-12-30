"""Exhaustive layouts with root 0bc. The complementary diagonal choice is retained."""
from regions import Layout, eligible, sides
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def matchings(Y,n):
    possible = [(i,j) for i,j in combinations(range(len(Y)),2) if eligible(Y,n,i,j)]
    def extend(k, used, pairs):
        yield pairs
        for s in range(k,len(possible)):
            i,j = possible[s]
            if i not in used and j not in used:
                yield from extend(s+1,used|{i,j},pairs+[(i,j)])
    return extend(0,set(),[])


def instances(n, groupings=matchings):
    for b, c in combinations(range(1, n), 2):
        chains = [set(range(b+1)), set(range(b, c+1)), set(range(c, n)) | {0}]

        @lru_cache(None)
        def triangulate(i, j, outer):
            if j == i+1:
                return [()]
            if outer and (i, j) != (0, n-1) and any({i,j} <= s for s in chains):
                return []
            return [((i, k, j % n),) + p + q for k in range(i+1, j)
                    for p in triangulate(i, k, outer)
                    for q in triangulate(k, j, outer)]

        for Y in triangulate(0, n-1, True):
            mark0 = {i for i in range(n) if sum(i in t for t in Y) >= 3}
            masks = [(P, mark0 | {v for pair in P for j in pair for v in Y[j]})
                     for P in groupings(Y, n) if P]
            for p,q,r in product(triangulate(0,b,False), triangulate(b,c,False),
                                 triangulate(c,n,False)):
                X = ((0,b,c),) + p + q + r
                need = {i for i in range(n) if i not in X[0] and sum(i in t for t in X) == 1}
                for pairs, marked in masks:
                    if need <= marked:
                        yield X, Y, pairs


def small(limit=9):
    for n in range(4, limit+1):
        counts, types = Counter(), Counter()
        for X, Y, pairs in instances(n):
            t = Layout(X,Y,pairs)
            counts[len(t.ends)] += 1
            for s in X[0]:
                try:
                    c,k,loop,pick = t.solve(s)
                except Exception:
                    print("failed",X,Y,pairs,s,flush=True)
                    raise
                types[k] += 1
                counts['hosts'] += len(pick)
                counts['four ports'] += sum(sum(i == f for f,_,_ in loop) == 2 for i in t.patches)
        print(n, counts[2], counts[3], sum(types.values()), counts['hosts'],
              counts['four ports'], dict(sorted(types.items())), flush=True)

if __name__ == '__main__':
    assert __debug__
    small()
