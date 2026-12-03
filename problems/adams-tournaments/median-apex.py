"""Compare the one-apex median-order formula with all permutations."""
from itertools import permutations


def targets(n,mask):
    chain = tuple(range(n))
    w = n
    costs = [sum(1 for i in chain if (i<k) == bool(mask>>i&1)) for k in range(n+1)]
    # Bit i means w beats i, so a prefix vertex contributes exactly when bit i is set.
    minimum = min(costs)
    result = {chain[:k]+(w,)+chain[k:] for k in range(n+1) if costs[k]==minimum}
    for a in range(n-1):
        if mask>>a&1 and not mask>>(a+1)&1 and costs[a]==costs[a+2]==minimum:
            result.add(chain[:a]+(a+1,w,a)+chain[a+2:])
    return minimum,result


for n in range(1,7):
    orders = []
    for order in permutations(range(n+1)):
        pos = {v:i for i,v in enumerate(order)}
        inv = sum(pos[i]>pos[j] for i in range(n) for j in range(i+1,n))
        prefix = sum(1<<i for i in range(n) if pos[i]<pos[n])
        orders.append((order,inv,prefix))
    total=0
    for mask in range(1<<n):
        minimum,claimed = targets(n,mask)
        costs = [(w,inv+(prefix&mask).bit_count()+
                  (((1<<n)-1)&~prefix&~mask).bit_count())
                 for w,inv,prefix in orders]
        best = min(d for _,d in costs)
        actual = {w for w,d in costs if d==best}
        assert minimum==best and claimed==actual
        total+=len(actual)
    print(n,"apex incidences",1<<n,"optimal orders",total)
