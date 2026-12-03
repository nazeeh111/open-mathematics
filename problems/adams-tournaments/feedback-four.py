"""Exact route preserving a specified four-vertex deletion set."""
from itertools import combinations
from triangle_drift import cycle_counts

n=7
rows=[sum(1<<j for j in range(n) if (j-i)%n in (1,2,4)) for i in range(n)]
chain=[0,1,2]
assert all(rows[i]>>j&1 for i,j in combinations(chain,2))
# All ordered arcs, including those going backwards in the numerical labels.
assert all(any(rows[i]>>x&1 and rows[x]>>j&1 for x in range(n))
           for i in range(n) for j in range(n) if rows[i]>>j&1)
assert all(any(all(rows[u]>>v&1 for u,v in zip(t,t[1:]+t[:1]))
               for a,b,c in combinations(s,3) for t in ((a,b,c),(a,c,b)))
           for s in combinations(range(n),4))
score=sum(cycle_counts(rows))
while score:
    best=None
    for i,j in combinations(range(n),2):
        trial=rows.copy()
        trial[i]^=1<<j
        trial[j]^=1<<i
        if len({sum(trial[v]>>w&1 for w in chain) for v in chain})!=len(chain):
            continue
        value=sum(cycle_counts(trial))
        if best is None or value<best[0]:
            best=(value,i,j,trial)
    value,i,j,trial=best
    assert value<score
    print(i,j,score,value)
    rows,score=trial,value
