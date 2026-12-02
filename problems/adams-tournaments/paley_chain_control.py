"""Compare compressed boundary differences with uncompressed cycle totals."""
from itertools import product
from paley_chain_search import Q, STEPS, delta_table
from triangle_drift import cycle_counts


def explicit(sizes):
    labels = [(i,j) for i,s in enumerate(sizes) for j in range(s)]
    rows = []
    for a,j in labels:
        rows.append(sum(1<<k for k,(b,h) in enumerate(labels)
                        if (a==b and j<h) or (b-a)%Q in STEPS))
    return labels, rows


table = delta_table(2)
checked = 0
for sizes in product((1,2),repeat=Q):
    if sum(sizes)>9:
        continue
    labels, rows = explicit(sizes)
    before = sum(cycle_counts(rows))
    for i in range(Q):
        for d in STEPS:
            u = labels.index((i,sizes[i]-1))
            v = labels.index(((i+d)%Q,0))
            changed = rows.copy()
            changed[u] ^= 1<<v
            changed[v] ^= 1<<u
            index = sum((sizes[(i+k*d)%Q] - int(k<2))*3**k for k in range(Q))
            assert sum(cycle_counts(changed))-before == table[index]
            checked += 1
print("independent boundary comparisons",checked)
