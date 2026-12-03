"""Decide exact exhaustion of every four-couple residual partner graph."""
from functools import cache
from itertools import permutations
from pathlib import Path

n = 4
edges = [(i,j) for i in range(n) for j in range(n) if i != j]
index = {e:k for k,e in enumerate(edges)}
cycles = [c for length in range(2,n+1) for c in permutations(range(n),length) if c[0]==min(c)]


@cache
def exhaust(mask):
    if not mask:
        return True
    for c in cycles:
        owner = list(range(n))
        for i,j in zip(c,c[1:]+c[:1]):
            owner[i] = j
        if any(not mask & (1<<index[i,owner[i]]) for i in c):
            continue
        nxt = sum(1<<k for k,(i,j) in enumerate(edges)
                  if (i,owner[j]) in index and mask & (1<<index[i,owner[j]]))
        assert nxt.bit_count() == mask.bit_count()-len(c)
        if exhaust(nxt):
            return True
    return False


if __name__ == '__main__':
    print(''.join('1' if exhaust(mask) else '0' for mask in range(1<<len(edges))))
