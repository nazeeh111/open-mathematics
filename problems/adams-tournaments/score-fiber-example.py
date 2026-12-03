"""Census of the labeled score class containing a failure of equal-score selection."""
from itertools import combinations
from collections import Counter
from triangle_drift import cycle_counts

fixture = [8, 73, 3, 132, 111, 143, 45, 87]
degrees = tuple(row.bit_count() for row in fixture)
pairs = [(i,j) for i,j in combinations(range(len(fixture)),2) if degrees[i]==degrees[j]]


def realizations(rows, i=0):
    n=len(rows)
    if i==n:
        yield rows
        return
    need=degrees[i]-rows[i].bit_count()
    if need<0 or need>n-i-1:
        return
    for picked in combinations(range(i+1,n),need):
        new=rows.copy()
        for j in range(i+1,n):
            if j in picked:
                new[i]|=1<<j
            else:
                new[j]|=1<<i
        yield from realizations(new,i+1)


def diffs(rows, test_pairs):
    total=sum(cycle_counts(rows))
    for i,j in test_pairs:
        flipped=rows.copy()
        flipped[i]^=1<<j
        flipped[j]^=1<<i
        yield sum(cycle_counts(flipped))-total


all_deltas=list(diffs(fixture,combinations(range(8),2)))
print("fixture total, equal-score changes, decreasing edges, best change",
      sum(cycle_counts(fixture)),*diffs(fixture,pairs),sum(d<0 for d in all_deltas),min(all_deltas))
class_size=0
joint=Counter()
sums=[0]*len(pairs)
for graph in realizations([0]*8):
    changes=list(diffs(graph,pairs))
    class_size+=1
    joint[tuple(d<0 for d in changes)]+=1
    for i,d in enumerate(changes):
        sums[i]+=d
print("class size",class_size,"equal-score pairs",pairs,"sums of changes",sums)
for flags,num in sorted(joint.items()):
    print("decrease at the two pairs",*map(int,flags),"realizations",num)
