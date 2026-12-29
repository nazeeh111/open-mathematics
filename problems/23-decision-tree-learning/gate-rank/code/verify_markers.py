"""Independent tests of membership learning by comparing small tables.

Use census --bits N --start L --stop H for the half-open range [L,H).
Use budgets to test promised and unpromised bounds on the same functions.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

import markers as mk
from trees import bits, demand, predict
from verify_addresses_exact import physical, switch
from verify_lookahead import tables
from verify_matroid import allpins, audit, emit, optimum


def exercise(f, n, size, bounds=None, required=True, *, ordered=False):
    requests = set()

    def oracle(x):
        demand(0 <= x < 1 << n and x not in requests, 'membership request')
        requests.add(x)
        return f(x)
    log = {}
    answer = mk.learn(n, size, oracle, log, bounds=bounds, ordered=ordered)
    demand(len(requests) == log['queries'] <= (n+1)*size, 'query bill')
    if answer is None:
        demand(not required and bounds is not None, 'failure on promised setting')
        return None, log
    count, depth, errors = audit(answer, n, f, '0')
    limit = log['price'] if bounds is None else bounds[0]+2*bounds[1]+bounds[2]
    demand(depth == log['depth'] <= limit, 'depth')
    demand(count == log['leaves'] <= 1 << limit, 'expanded leaves')
    demand(not errors, 'wrong labels')
    if n <= 16:
        demand(all(predict(answer, x) == f(x) for x in range(1 << n)), 'evaluation')
    return answer, log


def census(n, start, stop):
    words = tables(n)
    lo = start if start is not None else 0
    hi = stop if stop is not None else len(words)
    demand(0 <= lo < hi <= len(words), 'invalid range')
    counts = Counter()
    for table in words[lo:hi]:
        f = lambda x: table >> x & 1
        answer, log = exercise(f, n, optimum(n, table))
        for key in ('queries', 'leaves', 'trials', 'calls', 'failed', 'votes', 'markers'):
            counts[key] += log.get(key, 0)
        counts['predictions'] += 1 << n
        counts['below_dimension'] += log['price'] < n
    emit(bits=n, start=lo, stop=hi, functions=hi-lo, **counts)


def spread(supports, a):
    """Direct calculation of S(P) and V(P) using Python sets."""
    cloud = {}
    for data in supports:
        for p in combinations(bits(data), a+1):
            cloud.setdefault(p, set()).update(bits(data))
    sizes = [a]
    for group in cloud.values():
        nearby = set()
        for q, other in cloud.items():
            if len(group & other) > a:
                nearby.update(q)
        sizes.append(len(nearby))
    out = max(sizes)
    demand(all(d.bit_count() <= out for d in supports), 'width implication')
    return out


def all_controls(f, n):
    full = (1 << n)-1
    for controls in range(full+1):
        data = {physical(f, high, full ^ controls)[0] for high in allpins(controls)}
        for a in range(n+1):
            yield controls, a, spread(data, a)


def budgets(n):
    counts = Counter()
    for table in tables(n):
        f = lambda x: table >> x & 1
        optimum_size = optimum(n, table)
        by_overlap = {a: [] for a in range(n+1)}
        cheapest = 2*n
        for controls, a, width in all_controls(f, n):
            k = controls.bit_count()
            by_overlap[a].append((k, width))
            cheapest = min(cheapest, mk.price(k, width, a))
        _, auto = exercise(f, n, optimum_size)
        demand(auto['price'] <= cheapest, 'guaranteed price')
        for k in range(n+1):
            for w in range(n+1):
                for a in range(w+1):
                    promised = any(j <= k and v <= w for j, v in by_overlap[a])
                    answer, log = exercise(f, n, optimum_size, (k,w,a), promised)
                    counts['trials'] += 1
                    counts['promised'] += promised
                    counts['success'] += answer is not None
                    counts['failed_guesses'] += log.get('failed', 0)
                    counts['queries'] += log['queries']
    emit(bits=n, functions=len(tables(n)), **counts)


def pins(n):
    counts = Counter()
    full = (1 << n)-1
    for table in tables(n):
        f = lambda x: table >> x & 1
        for data in range(1, full+1):
            ext = full ^ data
            values = {y: tuple(f(y | z) for z in allpins(data)) for y in allpins(ext)}
            for high, row in values.items():
                if physical(f, high, data)[0] != data:
                    continue
                fixed = mk.shrink(f, 0, full, data, high)

                def holds(which):
                    return all(row == other for y, other in values.items()
                               if not ((y ^ high) & which))
                demand(fixed.ones == (fixed.fixed & high) and holds(fixed.fixed), 'bad key')
                demand(all(not holds(fixed.fixed ^ j) for j in bits(fixed.fixed)),
                       'redundant pin')
                for which in allpins(ext):
                    observed = mk.forces(f, 0, full, data, tuple(reversed(row)),
                                         which, high & which)
                    demand(holds(which) == observed, 'corner check')
                    counts['partial'] += 1
                counts['keys'] += 1
    emit(bits=n, functions=len(tables(n)), **counts)

def lamp(x):
    """Data bits 0,1,2 first. At a one-hot address, return its data bit."""
    z = x >> 3
    return int(bool(x & z)) if z.bit_count() == 1 else int(z != 0)


def slide(n):
    """A weight layer chooses an edge of a cycle. The last bit picks AND or OR."""
    level = n//2
    edges = list(map(sum, combinations((1 << i for i in range(n)), level)))
    m = len(edges)

    def f(x):
        addr = x & ((1 << n)-1)
        if addr.bit_count() != level:
            return int(addr.bit_count() > level)
        pos = edges.index(addr)
        pair = ((1 << pos) | (1 << ((pos+1) % m))) << n
        return int(bool(x & pair)) if x >> (n+m) else int((x & pair) == pair)

    return f, m


def examples():
    for ordered in [False, True]:
        for option in [None, (3,1,0)]:
            tree, row = exercise(lamp, 6, 11, option, ordered=ordered)
            if ordered and option is None:
                demand((tree.bit, row['leaves'], row['depth']) == (8,13,4), 'worked example')
            emit(test='six switches', ordered=ordered, supplied=option is not None, **row)
    for option in [None, (3,2,1)]:
        _, row = exercise(switch, 7, 26, option)
        emit(test='shared position', supplied=option is not None, **row)
    n = 5
    f, m = slide(n)
    dims = n+m+1
    demand(m == 10 and all(f(x) <= f(x | (1 << i))
                           for i in range(dims) for x in range(1 << dims)),
           'sliding words')
    support_list = [(1 << j) | (1 << ((j+1) % m)) for j in range(m)]
    demand(spread(support_list, 0) == 5 and spread(support_list, 1) == 2, 'cycle overlap')
    # Read five address bits, a switch and both bits in each selected pair.
    for w, a in [(5,0), (2,1)]:
        _, row = exercise(f, dims, (1 << n)+7*m, (n+1,w,a))
        emit(test='ten overlapping edges', **row)

    k = 18
    full = (1 << k)-1
    rare = lambda x: int((x & full) == full and bool(x >> k))
    tree, row = exercise(rare, k+2, k+3, (k,2,0))
    demand(row['depth'] == k+2 and all(predict(tree, full | (y << k)) == int(bool(y))
                                       for y in range(4)), 'lost rare word')
    emit(test='all controls high', address_mass=str(Fraction(1,1 << k)), **row)


def check_votes(items, controls, a):
    weights = mk.masses(items, a)
    order = sorted(weights, key=lambda j: (-weights[j], j))
    votes = sum(weight for i, weight in weights.items() if i & controls)
    length = 2*(5*a+3)
    demand(length*votes >= sum(weights.values()), 'insufficient votes')
    hits = sum(1 for _ in bits(controls))
    demand(any(sum(bool(j & controls) for j in order[:length*t]) >= t
               for t in range(1,hits+1)), 'missing prefix')
    demand(any(not group & ~controls for group in mk.batches(weights, hits, a)),
           'missing controller batch')
    return weights


def conflict_regression():
    """One shared data bit can itself be an opposing pin."""
    ctrl = 15 << 9
    pairs = [3 << (1+2*i) for i in range(4)]

    def f(x):
        addr = x >> 9
        if addr.bit_count() != 1:
            return int(addr != 0)
        i = addr.bit_length()-1
        z = x & pairs[i]
        return (int(z != 0) & x & 1) if i % 2 else (int(z == pairs[i]) | (x & 1))

    n = 13
    full = (1 << n)-1
    demand(all(f(x) <= f(x | j) for j in bits(full) for x in range(1 << n)),
           'shared pin monotonicity')
    items = []
    for i,p in enumerate(pairs):
        y = (1 << (9+i)) | (i % 2)
        demand(physical(f, y, p)[0] == p, 'missing private bit')
        key = mk.shrink(f, 0, full, p, y)
        demand(key == mk.Witness(p, ctrl | 1, y), 'lost a necessary pin')
        items.append(key)
    check_votes(items, ctrl, 1)
    hits = misses = 0
    for p in items:
        for q in items:
            if p == q:
                continue
            hits += bool(mk.candidate(p,q,1) & ctrl)
            misses += not (mk.candidate(p,q,0) & ctrl)
    demand((hits,misses) == (12,8), 'one versus two conflicting pins')
    emit(test='shared conflict', distinct_pairs=12, hits_two=hits, misses_one=misses)

    # Wrong guesses may leave too little budget at a child. The small
    # covering family can then skip lower names, but every edge is genuine.
    def rare(x):
        return int((x & 14) == 14 and bool(x & ~14))
    trial = mk.first_three(rare,0,(1 << 20)-1,0)
    demand([p.data for p in trial] == [2,4,8] and rare(14) != rare(15),
           'ordered probe outside the promise')
    demand(all(rare(p.ones) != rare(p.ones | p.data) for p in trial), 'false edge')
    emit(test='undersized ordered search', masks=[p.data for p in trial], skipped=1)


def votes():
    conflict_regression()
    for n in range(1,5):
        total = Counter()
        full = (1 << n)-1
        for table in tables(n):
            f = lambda x: table >> x & 1
            for ctrl, a, w in all_controls(f, n):
                plan, items = mk.pack(f, 0, full, w, a)
                if plan is not None:
                    continue
                check_votes(items, ctrl, a)
                total['voting'] += 1
                total['pairs'] += len(items)**2
        emit(test='promised root votes', n=n, **total)

    marked = mk.first_three(lamp, 0, 63, 3)
    demand(marked == [mk.Witness(i, 56, i << 3) for i in (1,2,4)], 'table key')
    weights = check_votes(marked, 56, 0)
    scores = [str(weights[1 << i]) for i in range(6)]
    demand(scores == ['7/3','7/3','7/3','4/3','2/3','0'], 'greedy scores')
    emit(test='ordered vote', scores=scores, keys=[w.ones for w in marked])

    # If the single conflicting pin were omitted, every proposed bit
    # could be a data bit. This persists all the way to a zero budget.
    pairs = tuple(map(sum, combinations(bits(31), 2)))
    def rule(x):
        addr = x >> 10
        if addr in pairs:
            return x >> pairs.index(addr) & 1
        return int(addr.bit_count() > 2)

    control = 31 << 10
    total, edges = 0, 0
    for subset in range(1 << len(pairs)):
        if subset.bit_count() > 5:
            continue
        left = [i for i in range(len(pairs)) if not subset >> i & 1]
        chosen = [mk.Witness(1 << i, control, pairs[i] << 10) for i in left[:3]]
        for i in left[:3]:
            # The only event on which the corresponding marker changes is
            # the two-hot word for i, independently of previously read data.
            z = pairs[i] << 10
            demand(rule(z) != rule(z | (1 << i)), 'inactive marker')
            demand(all(rule(z ^ j) == rule((z ^ j) | (1 << i)) for j in bits(control)),
                   'redundant controller')
            edges += 5
        check_votes(chosen, control, 0)
        # Distribute only over the two marker sets, dropping every conflict.
        broken = Counter()
        for p in chosen:
            for q in chosen:
                both = p.data | q.data
                for i in bits(both):
                    broken[i] += Fraction(1, both.bit_count())
        demand(not any(group & control for group in mk.batches(broken, 5, 0)),
               'negative control failed')
        total += 1
    demand(total == sum(comb(10,j) for j in range(6)), 'missed a set of pins')
    emit(test='omitting opposite pins', tested_sets=total, edges=edges, missed_all=total)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['census', 'budgets', 'pins', 'examples', 'votes'])
    parser.add_argument('--bits', type=int, choices=range(6))
    parser.add_argument('--start', type=int)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    if args.mode == 'census':
        if args.bits is None:
            demand(args.start is None and args.stop is None, 'missing dimension')
            for n in range(6):
                census(n, None, None)
        else:
            census(args.bits, args.start, args.stop)
    else:
        demand(args.bits is None and args.start is None and args.stop is None, 'unused flags')
        if args.mode in ('pins', 'budgets'):
            for n in range(5):
                (pins if args.mode == 'pins' else budgets)(n)
        elif args.mode == 'votes':
            votes()
        else:
            examples()
