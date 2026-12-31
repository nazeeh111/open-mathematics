"""An independent minimax query calculation and a pinned-row census.

Use --dimension and --start/--stop to resume one interval. Values are
derived from the truth table, never from a learner's chosen questions.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import islice, product

from trees import bits, demand
from verify import functions
from verify_gates import direct_primes
from verify_pair_votes import emit


def minimax(table, costs):
    full = len(table)-1

    @cache
    def best(zero, one):
        if table[one] == table[full ^ zero]:
            return 0
        return min(costs[i]+max(best(zero | i, one), best(zero, one | i))
                   for i in bits(full ^ zero ^ one))

    return best


def six():
    terms = (3, 6, 12, 17, 20, 48)
    table = tuple(int(any(p & x == p for p in terms)) for x in range(64))
    demand(direct_primes(table, 1) == set(terms), 'unexpected graph')
    for m in (2, 8, 100, 1000, 10**12):
        prices = dict(zip(bits(63), (1, 1, m, 2, m+5, 2)))
        costs = {p: sum(prices[i] for i in bits(p)) for p in terms}
        best = minimax(table, prices)
        splits = [(i, best(i, 0), best(0, i)) for i in prices]
        totals = [prices[i]+max(a, b) for i, a, b in splits]
        opt = best(0, 0)
        roots = sum(i for i, c in zip(prices, totals) if c == opt)
        demand(opt == 2*m+8 and roots == 20 and min(totals[:2]) == opt+1,
               'root comparison')
        demand(min(costs, key=costs.get) == 3 and not (roots & 3), 'cheapest term')
        emit(m=m, cheapest=2, best=opt, totals=totals, cofactors=splits,
             lightest_optimal_term=min(c for p, c in costs.items() if p & roots))


def schedules(rows, pinned, prices):
    """Maximize full weight over every tie and deletion position."""
    w = {p: sum(prices[i] for i in bits(p)) for p in rows}

    @cache
    def step(left):
        if not left:
            return 0, 1
        cost = min(w[p] for p in left)
        total = worst = 0
        for p in left:
            if w[p] == cost:
                for z in bits(p & ~pinned):
                    u, b = step(tuple(q for q in left if not z & q))
                    total += b
                    worst = max(worst, u)
        demand(total, 'no legal deletion')
        return cost+worst, total
    return step(tuple(sorted(rows)))


def census(n, start, stop):
    f = (1 << n)-1
    out = Counter()
    worst = Fraction()
    for v in islice(functions(n), start, stop):
        table = tuple(v >> x & 1 for x in range(f+1))
        if table[0] or not table[-1]:
            continue
        rows = direct_primes(table, 1)
        degree = max(sum(bool(i & p) for p in rows) for i in bits(f))
        out['functions'] += 1
        for values in product((0, 1, 3), repeat=n):
            prices = dict(zip(bits(f), values))
            best = minimax(table, prices)
            out['weights'] += 1
            for pinned in range(f+1):
                if table[pinned]:
                    continue
                spent, trials = schedules(rows, pinned, prices)
                cost = best(0, pinned)
                fixed = sum(prices[i] for i in bits(pinned))
                bound = 16*degree**3*cost + 4*degree**2*fixed
                demand(spent <= bound, (n, v, pinned, prices, spent, cost, fixed))
                out['pins'] += 1
                out['schedules'] += trials
                if spent > 16*degree**3*cost:
                    out['pin_correction'] += 1
                if not pinned and cost:
                    worst = max(worst, Fraction(spent, cost))
        # Free the last reference to the current recursion before moving on.
        best.cache_clear()
    emit(dimension=n, start=start, worst_unpinned=str(worst), **out)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('six', 'census'))
    parser.add_argument('--dimension', type=int, choices=range(1, 6))
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    if args.action == 'six':
        six()
    else:
        for n in (range(1, 5) if args.dimension is None else (args.dimension,)):
            census(n, args.start, args.stop)
