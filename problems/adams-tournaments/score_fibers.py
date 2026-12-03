"""Direct score-fiber check on all five-vertex labeled tournaments."""
from collections import defaultdict
from itertools import combinations
from triangle_drift import cycle_counts

n=5
pairs=list(combinations(range(n),2))
graphs=[]
for mask in range(1<<len(pairs)):
    rows=[0]*n
    for bit,(i,j) in enumerate(pairs):
        a,b=(i,j) if (mask>>bit)&1 else (j,i)
        rows[a]|=1<<b
    graphs.append((tuple(r.bit_count() for r in rows),cycle_counts(rows)))
groups=defaultdict(list)
for mask,(scores,counts) in enumerate(graphs):
    for bit,(i,j) in enumerate(pairs):
        if scores[i]==scores[j]:
            after=graphs[mask^(1<<bit)][1]
            groups[scores,bit].append(tuple(a-b for a,b in zip(after,counts)))
for changes in groups.values():
    assert all(sum(column)<=0 for column in zip(*changes))
    totals=list(map(sum,changes))
    assert sum(totals)<=-len(totals)
    assert 2*(n-2)*sum(d<0 for d in totals)>=(n-1)*len(totals)
print("score-vector/pair groups",len(groups),"pointed realizations",sum(map(len,groups.values())))
