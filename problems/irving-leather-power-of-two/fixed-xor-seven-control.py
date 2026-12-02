"""Independent exhaustive three-by-three control of the one-free-man path normalization."""
from collections import Counter
from itertools import permutations, product

n=3
ids=range(n)
orders=list(permutations(ids))


def direct(fixed):
    peak=0
    for free in orders:
        men=(free,)+fixed
        for women in product(orders,repeat=n):
            count=sum(all(women[w].index(i)>women[w].index(p.index(w))
                          for i in ids for w in men[i][:men[i].index(p[i])]) for p in orders)
            peak=max(peak,count)
    return peak


def path_bound(fixed):
    # Two different permutations on three labels always differ by exactly one cycle.
    rank=[[0]*n]+[[r.index(w) for w in ids] for r in fixed]
    peak=0

    def explore(p, visited, supports):
        nonlocal peak
        # Brute-force event subsets, avoiding the mask recurrence used at size eight.
        count=0
        for bits in range(1<<len(supports)):
            if all(not (supports[j]&supports[i]) or (bits>>i&1) or not (bits>>j&1)
                   for j in range(len(supports)) for i in range(j)):
                count+=1
        peak=max(peak,count)
        for q in orders:
            if q==p or (q[0]!=p[0] and q[0] in visited):
                continue
            if any(q[i]!=p[i] and rank[i][q[i]]<=rank[i][p[i]] for i in (1,2)):
                continue
            support={i for i in ids if q[i]!=p[i]}
            explore(q,visited|{q[0]},supports+[support])
    for p in orders:
        explore(p,{p[0]},[])
    return peak


histogram=Counter()
for fixed in product(orders,repeat=2):
    exact=direct(fixed)
    assert path_bound(fixed)==exact
    histogram[exact]+=1
print('three-by-three fixed-pair counts by maximum',sorted(histogram.items()))
