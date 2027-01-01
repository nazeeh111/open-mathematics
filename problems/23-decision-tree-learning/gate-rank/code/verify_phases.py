"""Independent exhaustive checks of the weighted search. No sampling."""
from argparse import ArgumentParser
from collections import Counter
from random import Random

import stages
from trees import bits, demand
from verify import functions
from verify_gates import direct_primes
from verify_pair_votes import emit
from verify_weighted_play import reference


def value(rows, x):
    return int(any(x & p == p for p in rows))


def walk(sol, rows, fees, price, room, cheap, x):
    node = sol[1]
    used = q = charged = spent = previous = paid = 0
    steps = []
    while isinstance(node, stages.Move):
        mask = node.group
        cost = sum(fees[i] for i in bits(mask))
        size = sum(price[i] for i in bits(mask))
        demand(mask and not used & mask and mask & cheap in (0, mask), 'group')
        used |= mask
        charged += cost
        if node.extra:
            demand(mask & ~cheap == 0 and node.extra == 1 << (q.bit_length()-1),
                   'scan scale')
            demand(node.extra > previous, 'scan repeated after ordinary move')
            paid += cost
        else:
            previous = 1 << (q.bit_length()-1) if q else 0
            spent += size
            q += size if mask & cheap else 0
        ok = (x & mask) == mask
        steps.append((mask, node.extra, int(ok)))
        node = node.high if ok else node.low
    demand(spent <= room and node == value(rows, x), 'outside allowance or wrong')
    seen = []
    def read(i):
        demand(i not in seen, 'reused original variable')
        seen.append(i)
        return int(bool(x & i))
    demand(stages.follow(sol[1], read) == node and sum(seen) & ~used == 0, 'replay')
    demand(sum(fees[i] for i in seen) <= charged, 'shorter real branch')
    return charged, q, paid, steps


def check(n, rows, fees, price, room, cap, cheap, counts, compare=True):
    table = tuple(value(rows, x) for x in range(1 << n))
    optimum = reference(table, fees, price, room) if compare else None
    degree = max([1]+[sum(bool(v & i) for v in rows) for i in fees])
    scale = max([1]+[(fees[i]+price[i]-1)//price[i] for i in fees if i & cheap])
    A = 1+degree+4*degree**7
    extra = {i: v + (2*A*scale*price[i] if i & cheap else 0)
             for i,v in fees.items()}
    upper = reference(table, extra, price, room) if optimum is not None else None
    info = Counter()
    sol = stages.search(rows, fees, price, room, cap, cheap, stats=info)
    counts['trials'] += 1
    counts['states'] += info['stage_states']
    counts['scan_states'] += info['scan_moves']
    counts['regroups'] += info['regrouped']
    if upper is not None:
        demand(sol is not None and sol[0] <= upper, 'comparison failed')
        counts['references'] += 1
    if sol is None:
        counts['infeasible'] += 1
        return None
    worst = 0
    for x in range(1 << n):
        bill, q, paid, path = walk(sol, rows, fees, price, room, cheap, x)
        demand(paid <= 2*A*scale*q, 'overdraft')
        counts['paths'] += 1
        counts['paid_paths'] += int(paid > 0)
        counts['merged_paths'] += int(any(mask.bit_count()>1 for mask, _, _ in path))
        worst = max(bill, worst)
    demand(worst == sol[0], 'incorrect price of a completed game')
    return sol


def exhaustive():
    for n in range(5):
        names = tuple(bits((1 << n)-1))
        counts = Counter()
        for f in functions(n):
            table = tuple(f >> x & 1 for x in range(1 << n))
            rows = tuple(sorted(direct_primes(table, 1)))
            for seed in range(3):
                price = {i: 1+(k+seed) % (seed+1) for k,i in enumerate(names)}
                fee = {i: 1+(seed+5*k) % 11 for k,i in enumerate(names)}
                cap = 2+seed%2
                cheap = sum(i for i in names if price[i] < cap)
                for room in range(1, sum(price.values())+2):
                    check(n, rows, fee, price, room, cap, cheap, counts)
            counts['functions'] += 1
        emit(n=n, **counts)


def example():
    p = (1, 2, 12, 24, 48)
    cost = {1:8, 2:8, 4:5, 8:1, 16:1, 32:5}
    stats = Counter()
    sol = check(6, p, cost, cost, 27, 9, 63, stats)
    table = tuple(value(p, x) for x in range(64))
    demand(sol[0] == reference(table, cost, cost, 27) == 23, 'example')
    demand(stats['paid_paths'] == 16 and stats['merged_paths'] == 8, 'two branches')
    demand(walk(sol, p, cost, cost, 27, 63, 0)[3] ==
           [(1,0,0),(2,0,0),(8,16,0),(48,0,0)], 'group below first failure')
    emit(optimum=sol[0], **stats)
    for x in range(64):
        charged, ordinary, extra, path = walk(sol, p, cost, cost, 27, 63, x)
        emit(x=x, label=table[x], steps=path, charged=charged, ordinary=ordinary, extra=extra)


def interaction():
    # A common trigger and two or three overlapping terms. Deliberately
    # choose integer prices making the scale boundary a close decision.
    rng = Random(20270101)
    totals = Counter()
    for i in range(120):
        p = [(1,2,12,24,48), (1,2,12,24,48,36), (1,2,44,24,52)][i%3]
        price = {1:8,2:8,4:rng.randrange(5,10),8:1,16:1,32:rng.randrange(5,10)}
        fee = {j: price[j]*rng.randrange(1,5) for j in price}
        cap = 9
        cheap = sum(i for i in price if price[i] < cap)
        check(6,p,fee,price,27+i%4,cap,cheap,totals)
    demand(totals['scan_states'] and totals['paid_paths'] and totals['merged_paths'],
           'inactive tests')
    emit(**totals)


def erased():
    """Reproduce an absent column immediately after a scan and merge."""
    p = (1, 6, 58, 452)
    price = {1:16, **{1 << i: 1 for i in range(1,9)}}
    demand(stages.first(p[1:],0,0,lambda v: v.bit_count(),22,22**2,16**2)==6,
           'first test after x=0')
    groups = tuple(bits(510))
    demand(stages.partition((452,),groups,510)==(452,), 'disappearing columns')
    for cap, cheap in ((22,511),(9,510)):
        data = Counter()
        sol = check(9,p,price,price,22,cap,cheap,data)
        bill, _, _, path = walk(sol,p,price,price,22,cheap,0)
        if cap == 22:
            demand(path==[(1,0,0),(2,16,0),(452,0,0)], 'pruned groups missing')
        demand(sol[0] <= 21, 'known upper bound')
        emit(cap=cap, cheap=cheap, value=sol[0], path=path, charged=bill, **data)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=('exhaustive','example','interaction','erased'))
    {'exhaustive':exhaustive,'example':example,'interaction':interaction,'erased':erased}[cli.parse_args().mode]()
