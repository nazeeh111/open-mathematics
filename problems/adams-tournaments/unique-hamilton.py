"""Direct per-length certificate for every uniquely Hamiltonian labeled fixture."""
from itertools import combinations
from triangle_drift import cycle_counts


for n in range(3,7):
    pairs = list(combinations(range(n),2))
    totals = []
    for mask in range(1<<len(pairs)):
        rows = [0]*n
        for bit,(i,j) in enumerate(pairs):
            u,v = (i,j) if mask>>bit & 1 else (j,i)
            rows[u] |= 1<<v
        totals.append(cycle_counts(rows))
    unique = marked = 0
    minimum = len(pairs)
    for mask, before in enumerate(totals):
        if before[n] != 1:
            continue
        choices = 0
        for bit,(i,j) in enumerate(pairs):
            after = totals[mask^(1<<bit)]
            if after[n] == 0:
                assert all(after[k]<before[k] for k in range(3,n+1))
                choices += 1
        assert choices >= 2
        unique += 1
        marked += choices
        minimum = min(minimum,choices)
    print(n,unique,marked,minimum)
