"""Independent searches for least-cost controls using only Boolean tables."""
from collections import Counter
from itertools import product
import json

from learner import bits, controls, demand, lists, residual, submasks
from census import tables


def primes(n, t):
    pair = ([], [])
    full = (1 << n)-1
    for x in range(full+1):
        b = (t >> x) & 1
        favorable = x if b else full ^ x
        if all((t >> (x ^ i) & 1) != b for i in bits(favorable)):
            pair[b].append(favorable)
    return lists(pair)


def valid(n, t, mask, order=2):
    """Possible changes, independent of the restricted prime lists."""
    by_word = {}
    for x in range(1 << n):
        y = x & mask
        seen = by_word.get(y, 0)
        for i in bits(((1 << n)-1) ^ mask):
            if t >> x & 1 != t >> (x ^ i) & 1:
                seen |= i
        if seen.bit_count() > order:
            return False
        by_word[y] = seen
    return True


def exhaustive(n, start=0, stop=None, order=2):
    total = Counter()
    full = (1 << n)-1
    for t in tables(n)[start:stop]:
        pair = primes(n, t)
        if sum(set(i for row in pair[1] for i in bits(row))) != full:
            continue
        options = [c for c in range(1 << n) if valid(n, t, c, order)]
        total["tables"] += 1
        total["options"] += len(options)
        for weights in (dict.fromkeys(bits(full), 1),
                        {i: 1+(3*i.bit_length()+1) % 4 for i in bits(full)}):
            def cost(c):
                return sum(weights[i] for i in bits(c))
            floor = min(map(cost, options))
            for cap in range(max(floor-1, 0), floor+1):
                log = Counter()
                got, z = controls(pair, weights, cap, log, order)
                demand(z is None, "hole on total table")
                if cap < floor:
                    demand(got is None, "infeasible cover succeeded")
                else:
                    demand(got in options and cost(got) == floor, "wrong optimum")
                total['calls'] += 1
                total['cuts'] += log['cuts']
                total['clashes'] += log['clashes']
                total['wide_rows'] += log['wide_rows']
                total['nodes'] += log['trials']
    return dict(n=n, order=order, **total)


def gaps():
    # A partial problem with no admissible completion need not fail.
    # A false report of totality or an actual non-gap is never allowed.
    from itertools import combinations
    def families(rows):
        for k in range(1,len(rows)+1):
            for p in combinations(rows, k):
                if sum(set(i for r in p for i in bits(r))) == 15:
                    yield p
    stats = Counter()
    for t in tables(4):
        pair = primes(4, t)
        for neg, pos in product(*map(families, pair)):
            if any(not any(p & q == i for q in side) for side, other in
                   ((pos, neg), (neg, pos)) for p in other for i in bits(p)):
                continue
            partial = neg, pos
            holes = {x for x in range(16) if all(x & q for q in neg)
                     and all(p & ~x for p in pos)}
            floor = min(c.bit_count() for c in submasks(15) if valid(4, t, c))
            stats["problems"] += 1
            stats["incomplete" if holes else "complete"] += 1
            for cap in range(floor+1):
                log = Counter()
                c,z = controls(partial, dict.fromkeys(bits(15), 1), cap, log)
                stats["tests"] += 1
                if z is not None:
                    demand(z in holes, "reported covered point")
                if c is not None:
                    demand(not holes and valid(4, t, c), "missed gap")
                if cap == floor:
                    demand(z is not None or c is not None, "failed on true budget")
                stats["deletions"] += log["deletion_holes"]
                stats["tiny"] += log["tiny_holes"]
                stats["unavailable"] += z is None and c is None
    demand(stats["problems"] == 186 and stats["deletions"] > 0, "lost coverage")
    return dict(stats)


def tiny():
    # A witnessed eight-position pair with an empty slice of both lists.
    pair = ((99, 156, 207), (17, 18, 36, 40, 80, 160))
    demand(all(p & q for p in pair[0] for q in pair[1]), 'inconsistent pair')
    demand(all(any(p & q == i for q in other)
               for side, other in (pair, pair[::-1]) for p in side for i in bits(p)),
           'unwitnessed occurrence')
    demand(residual(pair, 252, 204) == ((), ()), 'nonempty slice')
    log = Counter()
    chosen, z = controls(pair, dict.fromkeys(bits(255), 1), 6, log)
    demand(chosen is None and z == 204 and log['tiny_holes'] == 1, 'missed empty slice')
    demand(all(q & z for q in pair[0]) and all(p & ~z for p in pair[1]), 'covered hole')
    return dict(word=z, **log)


def triangle():
    # There is no row of width three. The control requirement still fails.
    p = ((3, 5, 6),)*2
    log = Counter()
    demand(controls(p, {1: 2,2: 2,4: 1}, 0, log) == (None, None), "majority is not binary")
    demand(log["clashes"] and not log["wide_rows"], "missing clash")
    c, gap = controls(p, {1: 2,2: 2,4: 1}, 1, log)
    demand(c == 4 and gap is None, "wrong control")
    return dict(choice=c, **log)


if __name__ == "__main__":
    print(json.dumps(dict(triangle=triangle(), tiny=tiny(), partial=gaps(),
                          exact=[exhaustive(n, order=k) for k in (2, 3) for n in range(1, 6)]),
                     sort_keys=True, indent=2))
