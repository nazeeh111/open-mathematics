"""Small-instance checks of the three full-list conventions.

These sizes test counting identities. The all-orders lower bound uses
asymptotic comparisons that are not asserted at these parameters.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, prod

import incidence
import pair_votes as pv
from trees import bits, demand
from verify_gates import direct_primes
from verify_pair_votes import emit


def polynomial(c):
    """Newton's identities, independent of the split routine."""
    vals = tuple(c.values())
    moments = [sum(x**j for x in vals) for j in range(1, len(vals)+1)]
    ans = [1]
    for k in range(1, len(vals)+1):
        val = sum((-1)**j*moments[j]*ans[k-1-j] for j in range(k))
        demand(val % k == 0, 'Newton coefficient')
        ans.append(val//k)
    return ans


def check(m, B, a, w):
    R = a*B
    Z = comb(B, 2)**a
    U = 2*Z//B
    width = R+w
    n = m*width
    full = (1 << n)-1
    switches = tuple(((1 << R)-1) << (j*width) for j in range(m))
    data = tuple(((1 << w)-1) << (j*width+R) for j in range(m))
    blocks = tuple(tuple(((1 << B)-1) << (j*width+t*B) for t in range(a))
                   for j in range(m))

    def f(x):
        live = [j for j in range(m) if any((x & u).bit_count() >= B-1 for u in blocks[j])]
        if len(live) == 1:
            return int((data[live[0]] & x).bit_count() > w//2)
        return int(len(live) >= 2)

    vals = tuple(f(x) for x in range(1 << n))
    rows = tuple(tuple(sorted(direct_primes(vals, b))) for b in (0, 1))
    records = pv.pairs(rows)
    choose = comb(w, w//2)
    demand(len(rows[1]) == m*R*choose + comb(m, 2)*R**2, 'positive count')
    demand(len(rows[0]) == Z**m + m*Z**(m-1)*choose, 'negative count')
    swcount = U*(choose*Z**(m-1)+(m-1)*choose*(choose+R)*Z**(m-2))
    dcount = R*Z**(m-1)*comb(w-1, w//2)
    demand(pv.counts(records) == Counter({i: (swcount if i & sum(switches) else dcount)
                                          for i in bits(full)}), 'initial counts')
    oracle = pv.Oracle(n, 1 << n, vals.__getitem__)
    totals = Counter()
    for pattern in ('', '0', '1', '00', '11', '01', '10', '001', '011'):
        if len(pattern) > w:
            continue
        zero = one = 0
        raw = filtered = records
        for i, answer in zip(bits(data[0]), pattern):
            b = int(answer)
            if b:
                one |= i
            else:
                zero |= i
            raw = pv.survive(raw, i, b)
            filtered = pv.prime_records(pv.survive(filtered, i, b), one,
                                        full ^ zero, oracle)
        free = full ^ zero ^ one
        current = pv.pairs((incidence.project(rows[0], one, zero),
                            incidence.project(rows[1], zero, one)))
        lifted = {(i, q & free, p & free) for i, q, p in filtered}
        demand(lifted == set(current), 'incomplete lifted support')
        totals['prefixes'] += 1
        for active in (raw, filtered, current):
            totals['records'] += len(active)
            c = pv.counts(active)
            demand(set(c) == set(pv.counts(current)), 'spurious direction')
            for j, switch in enumerate(switches):
                demand(len({c[x] for x in bits(switch)}) == 1, 'symmetry')
                for block in blocks[j]:
                    x = block & -block
                    for b in range(2):
                        child = pv.counts(pv.survive(active, x, b))
                        for i in c:
                            if i != x:
                                demand(B*child[i] >= (1 if i & block else B-2)*c[i],
                                       'survival fraction')
                            else:
                                demand(not child[i], 'lost pivot')
                            totals['ratios'] += 1
            e = polynomial(c)
            for order in range(1, len(c)+1):
                demand(e[order] == pv.elementary(c, order), 'parent coefficient')
            for x, b in product((switches[0] & -switches[0], data[-1] & -data[-1]), (0, 1)):
                if not x & free:
                    continue
                child = pv.counts(pv.survive(active, x, b))
                v = polynomial(child)
                without = {}
                for i in c:
                    t = c.copy()
                    del t[i]
                    without[i] = polynomial(t)
                for k in range(1, len(c)+1):
                    now = v[k] if k < len(v) else 0
                    total = k*e[k]
                    killed = sum((c[i]-child[i])*without[i][k-1] for i in c)
                    demand(0 <= killed <= total and now*total**k <= e[k]*(total-killed)**k,
                           'member-law deletion inequality')
                    demand(now == pv.elementary(child, k), 'child coefficient')
                    totals['orders'] += 1
        if pattern == '':
            # Independent check for the first two orders by explicit choice of directions.
            c = pv.counts(records)
            for k in (1, 2):
                direct = sum(prod(c[i] for i in key) for key in combinations(c, k))
                demand(pv.elementary(c, k) == direct, 'tuple interpretation')
    emit(switches=m, block=B, repeats=a, majority=w, words=len(vals),
         positive=len(rows[1]), negative=len(rows[0]), initial=len(records), **totals)


if __name__ == '__main__':
    check(3, 3, 1, 3)
    check(2, 3, 2, 3)
