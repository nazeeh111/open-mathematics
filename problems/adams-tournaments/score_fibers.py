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

from fractions import Fraction
from math import comb

by_degree = defaultdict(list)
for (scores, bit), changes in groups.items():
    first, second = pairs[bit]
    by_degree[scores, scores[first]].extend(sum(change) < 0 for change in changes)

for (scores, degree), descents in by_degree.items():
    size = scores.count(degree)
    low, extra = divmod(comb(size, 2), size)
    transitive_min = (size - extra) * comb(low, 2) + extra * comb(low + 1, 2)
    cyclic_max = comb(size, 3) - transitive_min
    disagreements = (n - size) * (size * size // 4) + comb(size, 3) + 2 * cyclic_max
    reciprocal_bound = Fraction(comb(size, 2), disagreements)
    if size == n and degree % 2 == 0:
        reciprocal_bound = Fraction(degree, degree * degree - 1)
    assert Fraction(sum(descents), len(descents)) >= (1 + reciprocal_bound) / 2
print("score-vector/degree groups", len(by_degree))
