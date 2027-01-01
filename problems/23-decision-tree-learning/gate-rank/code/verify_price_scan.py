"""Paid prefixes. The witnesses are lifted zero answers, including
ones that the scan did not ask for. The tests here use logical slots.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import comb
from types import SimpleNamespace

import paired
from trees import bits, demand
from verify_pair_votes import emit


def exhaustive():
    # A term can lose on the first bit, but a zero path of a different
    # comparison need only see some zero. Check every subsequent choice.
    counts = Counter()
    for n in range(1,5):
        row = (1 << n)-1
        for columns in product(((16,1),(17,1),(33,1),(25,2),(40,2),(53,4)), repeat=n):
            slots = {i:SimpleNamespace(fee=v[0]) for i,v in zip(bits(row),columns)}
            weights = {i:v[1] for i,v in zip(bits(row),columns)}
            order = paired.payment_order(row,slots,weights)
            costs = sorted((d,i,slots[i].fee) for i,d in weights.items())
            valid = all(sum(k for _,_,k in costs[:a+1]) <= 32*d
                        for a,(d,_,_) in enumerate(costs))
            counts['tests'] += 1
            demand(valid == (order is not None), 'incorrect price threshold')
            if not valid:
                continue
            counts['accepted'] += 1
            demand(order == [i for _,i,_ in costs],'unexpected order')
            for first,j in enumerate(order):
                paid = sum(slots[i].fee for i in order[:first+1])
                for witness in order[first:]:
                    demand(paid <= 32*weights[witness] and
                           slots[witness].fee <= 32*weights[witness], 'uncovered witness')
                    counts['witnesses'] += 1
                    counts['later'] += int(j != witness)
    demand(counts['later'] and counts['tests']>counts['accepted'],'weak example')
    emit(**counts)


def overlap():
    # Spending 20 on X may be paid by Y retained in YZ. At X=Y=0
    # a comparison can rule out both rows by testing just Y.
    # Both XY and YZ are active. After X=0, YZ still needs testing.
    slots = {i:SimpleNamespace(fee=k) for i,k in ((1,20),(2,34),(4,85))}
    weights = {1:1,2:2,4:2}
    for x in range(8):
        def read(i):
            demand(i not in trace, 'reused answer')
            trace.append(i)
            return int(bool(i & x))
        trace = []
        events = []
        data = Counter()
        y = paired.finish((3,6), slots, read, 2, data, weights, 5, events, priced=True)
        demand(events[0] == ('priced',3) and trace[0] == 1,'priced prefix missing')
        demand(y==bool((x & 3)==3 or (x & 6)==6),'wrong logical label')
        if not x & 1:
            demand(events[1][0]=='game' and events[1][1]==6, 'lost remaining YZ')
        emit(word=x, answer=y, order=trace, events=events)
    # Longer than the short limit, but every prefix meets its price.
    slots = {1<<j:SimpleNamespace(fee=18) for j in range(17)}
    d = {1<<j:1+j for j in range(17)}
    area = sum(d)
    counts = Counter()
    steps = []
    remaining = paired.strip((area,), slots, lambda i: i != 1 << 14,
                             counts, steps, weights=d)
    demand(not remaining and steps == [('priced',area)] and counts['early_tests']==15,
           'failed to stop at first zero in a long term')
    emit(slots=17, asked=counts['early_tests'], largest_fee=18, selected='priced')


def graph():
    for v in (6,8,9):
        # The threshold here is a separate parameter. These modest
        # graphs can have large half-edge fees without an enormous v.
        for u in (8,19,60):
            n = v*v
            originals = [0]*n
            halves = []
            weight, slots = {}, {}
            def edge(endpoints, kind):
                i = 1 << len(weight)
                weight[i] = 1 if kind=='direct' else u-1
                # The upper endpoints of the certified majority bounds.
                slots[i] = SimpleNamespace(fee=12 if kind=='direct' else 4*(2*u-1))
                for a in endpoints:
                    originals[a] |= i
                return i
            for a in range(n):
                for b in range(a+1,n):
                    if a//v == b//v:
                        halves.append(edge([a],'half') | edge([b],'half'))
                    else:
                        edge([a,b],'direct')
            rows = originals + halves
            data = Counter()
            def deny(i):
                raise AssertionError('fixed test should ask no questions')
            # The original rows already form an antichain. On smaller
            # graphs test the exact basic-policy exit including minimization.
            if v==6:
                demand(set(paired.strip(rows,slots,deny,data)) == set(rows), 'fixed scan')
            else:
                demand(min(row.bit_count() for row in originals) > 16 and
                       min(slots[row & -row].fee for row in halves)>16,'fixed fee')
            # Force each group's final vertex to survive. In increasing
            # slot order each failed first edge leaves its partner unread.
            trace = []
            def read(i):
                demand(not i & used[0], 'repeat')
                used[0] |= i
                return False
            used = [0]
            reduced = paired.strip(rows,slots,read,data,trace,weights=weight)
            J = 2*len(halves)+v*(n-1)
            demand(len(reduced)==v and len(trace)==len(halves), 'number of remaining stars')
            demand(all(name=='priced' for name,_ in trace), 'fixed test intermixed')
            h = len(weight)
            remain = paired.sn.union(reduced).bit_count()
            demand(remain+used[0].bit_count() <= J,'logical call bound')
            emit(v=v,u=u,slots=h,midpoints=len(halves),after=remain,asked=len(trace),
                 half_fee=4*(2*u-1),positions=J)
    # A large parameter check using integer arithmetic, no truth table.
    v = 1 << 20
    n = v*v
    b = v*comb(v,2)
    direct = comb(n,2)-b
    J = 2*b+v*(n-1)
    L = 39*J
    t = 1 << (L-1).bit_length()
    demand(2*direct > 9*L and L <= t < 2*L < direct, 'large gap')
    emit(v=v, u=20, L=L, trial=t, direct=direct, quotient=direct//L,
         minimum_fee=41, maximum_fee=156, prefix_cap=32*19)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=('prefixes','overlap','graph'))
    {'prefixes':exhaustive, 'overlap':overlap, 'graph':graph}[cli.parse_args().mode]()
