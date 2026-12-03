"""Check the packing exponent and Hamilton-support criterion on contracted cores."""
from itertools import combinations, permutations, product


def reaches_all(rows):
    seen = active = 1
    while active:
        first = active & -active
        active -= first
        new = rows[first.bit_length()-1] & ~seen
        seen |= new
        active |= new
    return seen == (1<<len(rows))-1


def matching(rows, labels):
    sinks = [i for i,x in enumerate(labels) if x==1]
    sources = [i for i,x in enumerate(labels) if x==2]
    for size in range(min(len(sinks),len(sources)),0,-1):
        for us in combinations(sinks,size):
            for vs in permutations(sources,size):
                if all(rows[u] >> v & 1 for u,v in zip(us,vs)):
                    return size
    return 0


for n in range(1,5):
    pairs = list(combinations(range(n),2))
    strong = 0
    for graph in range(1<<len(pairs)):
        rows = [0]*n
        for bit,(i,j) in enumerate(pairs):
            u,v=(i,j) if graph>>bit & 1 else (j,i)
            rows[u] |= 1<<v
        words = [word for size in range(1,n+1) for word in permutations(range(n),size)
                 if all(rows[u]>>v & 1 for u,v in zip(word,word[1:]))]
        for labels in product((1,2,3),repeat=n):
            contracted = [sum(1<<i for i,x in enumerate(labels) if x&1)<<1]
            contracted += [(r<<1)|int(bool(x&2)) for r,x in zip(rows,labels)]
            converse = [sum(1<<j for j,r in enumerate(contracted) if r>>i&1)
                        for i in range(n+1)]
            connected = reaches_all(contracted) and reaches_all(converse)
            feasible = {sum(1<<v for v in word) for word in words
                        if labels[word[0]]&1 and labels[word[-1]]&2}
            best = [-n-1]*(1<<n)
            best[0] = 0
            for mask in range(1,1<<n):
                for used in feasible:
                    if mask&used==used:
                        best[mask] = max(best[mask],best[mask^used]+1)
            assert max(best)==labels.count(3)+matching(rows,labels)
            if connected:
                assert best[-1]==max(best)
                strong += 1
    print(n,"patterns",3**n*(1<<len(pairs)),"strong",strong)
