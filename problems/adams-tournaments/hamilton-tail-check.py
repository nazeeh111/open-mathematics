"""Direct cycle recount of the two-choice family, independent of path enumeration."""
from itertools import combinations
from triangle_drift import cycle_counts


def triple(a,b):
    groups = [0]+[1]*a+[2]*b
    rows = [0]*len(groups)
    for i,j in combinations(range(len(groups)),2):
        u,v=(j,i) if (groups[i],groups[j])==(0,2) else (i,j)
        rows[u] |= 1<<v
    return rows


for a,b in [(2,2),(2,4),(3,4)]:
    rows = triple(a,b)
    before = cycle_counts(rows)
    assert before[-1]==1 and sum(before)==(2**a-1)*(2**b-1)
    hamilton, tails = [], []
    for i,j in combinations(range(len(rows)),2):
        new = rows.copy()
        new[i] ^= 1<<j
        new[j] ^= 1<<i
        after = cycle_counts(new)
        if after[-1]<before[-1]:
            hamilton.append((i,j))
        if all(sum(after[k:])<sum(before[k:]) for k in range(3,len(rows)+1)):
            tails.append((i,j))
    assert hamilton==tails==[(0,1),(0,a+b)]
    print(a,b,sum(before),hamilton)
