#!/usr/bin/env python3
"""Two independent finite checks of the signed example. No packages required."""
from functools import lru_cache
from itertools import combinations, product
from collections import Counter


def require(value, what):
    if not value:
        raise ValueError(what)


def paths():
    # Use 0,...,4 and 5,...,9, and the edge order in PairBase.lean.
    edges = ([(i,(i+1)%5) for i in range(5)] +
             [(i+5,5+(i+2)%5) for i in range(5)] +
             [(i,i+5) for i in range(5)]*2)
    w = [int(i == 0 or i >= 15) for i in range(20)]
    adj = [[] for _ in range(10)]
    for e,(i,j) in enumerate(edges):
        require(i != j, "loop")
        adj[i].append((e,j))
        adj[j].append((e,i))
    require(all(len(a) == 4 for a in adj) and sum(w) == 6, "degree or parity")
    require(min(sum(((s >> i) ^ (s >> j)) & 1 for i,j in edges)
                for s in range(1,512)) == 4, "cut size")
    for i,j,k in combinations(range(10),3):
        require(not all(any(t == b for _,t in adj[a])
                        for a,b in [(i,j),(j,k),(k,i)]), "triangle")
    cycles = {}

    def visit(start, v, seen, used, parity):
        for e,u in adj[v]:
            if u < start or (used >> e) & 1:
                continue
            more = used | (1 << e)
            q = parity ^ w[e]
            if u == start:
                cycles[more] = q
            elif u not in seen:
                visit(start,u,seen | {u},more,q)

    for start in range(10):
        visit(start,start,{start},0,0)
    filtered = [[c for c in cycles if not cycles[c] and c & (1 << i)] for i in range(20)]

    @lru_cache(None)
    def cover(left):
        if not left:
            return True
        pivot = (left & -left).bit_length() - 1
        return any(cover(left ^ c) for c in filtered[pivot] if c & left == c)

    require(not cover((1 << 20)-1), "found cover")
    print("DFS cycles",len(cycles),"balanced",sum(q == 0 for q in cycles.values()),
          "exact cover states",cover.cache_info().currsize)
    return cycles


def slot_check():
    # Construct solely from the incident slots, using (row,column) labels.
    slots = {}
    for i in range(5):
        slots[0,i] = [(i+4)%5,i,10+i,15+i]
        slots[1,i] = [5+(i+3)%5,5+i,10+i,15+i]
    weights = {0,15,16,17,18,19}
    require(Counter(e for a in slots.values() for e in a) == Counter({e:2 for e in range(20)}),
            "slot multiplicity")
    masks = [sum(1 << e for e in a) for a in slots.values()]
    cycles = {}
    for s in range(1,1 << 20):
        if not all((s & b).bit_count() in (0,2) for b in masks):
            continue
        reached = s & -s
        prev = 0
        while prev != reached:
            prev = reached
            for b in masks:
                if b & reached:
                    reached |= b & s
        if reached == s:
            cycles[s] = sum((s >> e) & 1 for e in weights) % 2
    print("tested all 1048576 edge subsets including empty")
    pairs = [[(0,1,2,3),(0,2,1,3),(0,3,1,2)][i] for i in range(3)]
    count = 0
    for transitions in product(pairs,repeat=10):
        count += 1
        # Two slots pairs at each site specify components on the edge labels.
        parent = list(range(20))

        def root(t):
            while parent[t] != t:
                t = parent[t]
            return t

        for a,(b,c,d,e) in zip(slots.values(),transitions):
            parent[root(a[b])] = root(a[c])
            parent[root(a[d])] = root(a[e])
        groups = {}
        for e in range(20):
            k = root(e)
            groups[k] = groups.get(k,0) | (1 << e)
        require(any(cycles.get(t) != 0 for t in groups.values()), "found transition solution")
    require(count == 59049, "transition count")
    print("transition systems",count,"solutions 0")
    return cycles


if __name__ == "__main__":
    require(paths() == slot_check(), "cycle lists differ")
    print("all labelled cycles and weights agree")
