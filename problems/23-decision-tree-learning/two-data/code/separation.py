"""Check the two exceptional layers of the selector without enumerating its tree.

Represent each address by the full bit vector of its values on all data
assignments. In particular the monotonicity check includes the exceptional
upper addresses, not just a sample of uniform words.
"""
from itertools import combinations, permutations
import json
from math import comb


def demand(h, why):
    if not h:
        raise ValueError(why)


def select(u, m, role):
    n = 2*u
    controls = (1 << n)-1
    cube = (1 << (n+m))-1
    c = tuple(1 << i for i in range(n))
    data = tuple(1 << (i+n) for i in range(m))
    rows = {j: sum(1 << z for z in range(1 << m) if z & (j >> n)) for j in data}
    high = (1 << (1 << m))-1
    upper = tuple(sum(p) for p in combinations(c,u+1))
    middle = tuple(sum(p) for p in combinations(c,u))
    tab = [high if x.bit_count() > u else 0 for x in range(1 << n)]
    special, banned, witness = set(), set(), {}
    for k in c:
        for j in data:
            r = next(y for y in upper if y & k and
                     all(y ^ i not in banned for i in c if y & i))
            special.add(r)
            witness[k,j] = r
            banned.update(r ^ i for i in c if r & i)
            tab[r] = tab[r ^ k] = rows[j]
    demand(len(banned) == len(special)*(u+1), 'shared lower subset')

    used = set(banned)
    for k in c:
        for j in data:
            x = next(y for y in middle if y & k and y not in used)
            used.add(x)
            tab[x] = rows[j]
    spare = [x for x in middle if x not in used]
    triples = list(combinations(data,3))
    if role == 'partner':
        triples = [t for t in triples if data[0] in t]
    demand(len(triples) <= len(spare), 'no room')
    for x, t in zip(spare, triples):
        a,b,d = (rows[j] for j in t)
        tab[x] = (a & b) | (a & d) | (b & d)
    for x in spare[len(triples):]:
        tab[x] = rows[data[0]]

    for x in range(1 << n):
        for i in c:
            demand(not tab[x] & ~tab[x | i], 'address order')
    for t in set(tab):
        for i in range(m):
            for z in range(1 << m):
                demand((t >> z & 1) <= (t >> (z | (1 << i)) & 1), 'data order')

    def forcing(p, sign):
        x = p if sign else (cube ^ p)
        return (tab[x & controls] >> (x >> n) & 1) == sign

    ordinary = set(upper)-special
    for a in ordinary:
        demand(forcing(a,1) and all(not forcing(a ^ i,1) for i in c if a & i),
               'missing pure control prime')
    # Uniformly witnesses exclusion of all modules meeting at least two
    # controls and omitting one. The two primes have nested traces.
    for a,b,d in permutations(c,3):
        demand(any(x & a and not x & (b|d) and (x|b) in ordinary and (x|d) in ordinary
                   for x in middle), 'no separating trace')
    exchanges = 0
    for (k,j),r in witness.items():
        p, q = (r ^ k) | j, (controls ^ r) | j
        demand(p & q == j and not (p | q) & k, 'incorrect pivot')
        for sign, row in enumerate((q,p)):
            demand(forcing(row,sign), 'not forcing')
            for x in c+data:
                if row & x:
                    demand(not forcing(row ^ x,sign), 'not prime')
                    for i in (k,)+data:
                        if i != j:
                            demand(not forcing((row ^ x) | i, sign), 'exchange possible')
                            exchanges += 1
    return dict(u=u, data=m, role=role, words=1 << (n+m), exceptional=len(special),
                regular=len(ordinary), triples=len(triples), exchanges=exchanges,
                trace_witnesses=n*(n-1)*(n-2))


def size_checks(t):
    # Endpoints of the estimates in the partner example, using exact integers.
    w = t*t
    arms = 1 << (t//2)
    lower = (comb(2*w,w+1)-2*w*(1 << (w//2)))//(w+1)
    upper = 4**t*(t*t+t+1)**2*2*4**w
    eligible = w//((t-1).bit_length())
    demand(t**eligible <= lower and arms >= eligible, 'price count')
    demand(lower*lower > upper, 'not an exceptional child')
    return dict(t=t, w=w, arm_count=arms, price_subset_size=eligible,
                log2_price_subsets=comb(arms,eligible).bit_length()-1,
                log2_leaf_bound=upper.bit_length()-1,
                log2_giant_lower=lower.bit_length()-1)


if __name__ == '__main__':
    print(json.dumps(dict(selectors=[select(8,6,z) for z in ('dense','partner')],
                          sizes=[size_checks(t) for t in (16,24,32,48)]),
                     sort_keys=True, indent=2))
