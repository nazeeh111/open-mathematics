"""Independent order and cycle enumeration, including the Paley seven example."""
from itertools import combinations,permutations
from triangle_drift import cycle_counts


def rows_for(n,pairs,mask):
    rows=[0]*n
    for k,(i,j) in enumerate(pairs):
        u,v=(j,i) if mask>>k&1 else (i,j)
        rows[u]|=1<<v
    return rows


for n in (3,4,5):
    pairs=list(combinations(range(n),2))
    total=[sum(cycle_counts(rows_for(n,pairs,m))) for m in range(1<<len(pairs))]
    orders=[sum(1<<k for k,(i,j) in enumerate(pairs) if w.index(j)<w.index(i))
            for w in permutations(range(n))]
    checked=0
    for m,c in enumerate(total):
        if not c:continue
        dis=[(m^order).bit_count() for order in orders]
        optimum=min(dis)
        for order,d in zip(orders,dis):
            if d!=optimum:continue
            assert any((m^order)>>k&1 and total[m^(1<<k)]<c for k in range(len(pairs)))
            checked+=1
    print(n,"optimal orders of labeled cyclic tournaments",checked)

n=7
rows=[sum(1<<j for j in range(n) if (j-i)%n in (1,2,4)) for i in range(n)]
assert [t for t in combinations(range(n),3) if all(rows[j]>>i&1 for i,j in combinations(t,2))]==[(0,3,6)]
assert all(any(rows[i]>>k&1 and rows[k]>>j&1 for k in range(n))
           for i in range(n) for j in range(n) if rows[i]>>j&1)
before=cycle_counts(rows)
for i,j in combinations(range(n),2):
    flipped=rows.copy()
    flipped[i]^=1<<j
    flipped[j]^=1<<i
    assert all(a<b for a,b in zip(cycle_counts(flipped)[3:],before[3:]))
print("Paley 7: one backward triangle, all 21 arcs have shortcuts and strict descent at each length")
