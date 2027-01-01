"""Finite checks for the exact learner and its charged set search."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, islice
from math import comb
from random import Random

from frequency import learn, offers
from trees import Node, demand, predict, summary
from verify import functions
from verify_pair_votes import emit


def inspect(tree, n):
    seen = set()
    todo = [(tree, 0)]
    while todo:
        t, used = todo.pop()
        if isinstance(t, int):
            demand(t in (0, 1), 'leaf')
            continue
        demand(isinstance(t, Node) and id(t) not in seen, 'shared output')
        seen.add(id(t))
        demand(t.bit.bit_count() == 1 and t.bit < (1 << n) and not used & t.bit, 'freshness')
        todo.extend((u, used | t.bit) for u in (t.low, t.high))
    size, depth = summary(tree)
    demand(size == len(seen)+1, 'lost a copy')
    return size, depth


def exhaustive(n, start, stop):
    totals = Counter()
    for j, f in enumerate(islice(functions(n), start, stop), start):
        def target(x):
            return f >> x & 1
        for mode in (False, True):
            asked = set()

            def ask(x):
                demand(0 <= x < 1 << n and x not in asked, 'query range or duplicate')
                asked.add(x)
                return target(x)

            stats = {}
            budget = max(0, n-2)
            tree = learn(n, budget, 1, ask, stats, rng=Random(j), prefixes=mode)
            demand(tree is not None, 'terminal on two bits missing')
            size, depth = inspect(tree, n)
            demand(size <= (n+1) << budget and depth <= n, 'size bound')
            demand(stats['calls'] <= 8**budget and stats['queries'] == len(asked), 'work bound')
            for x in range(1 << n):
                demand(predict(tree, x) == target(x), 'inaccurate tree')
            totals.update(words=1 << n, trees=1, leaves=size, queries=len(asked),
                          calls=stats['calls'])
        totals['functions'] += 1
    emit(n=n, start=start, **totals)


def charges():
    for n in range(1, 17):
        ground = tuple(range(1, n+1))
        amount, above, intervals = 0, 0, 0
        for budget in range(9):
            got = list(offers(ground, budget))
            expected = {}
            for j in range(1, min(n, budget)+1):
                for s in combinations(ground, j):
                    if s[-1]-s[0] == j-1:
                        c = j + (s[0]-1).bit_length()
                    else:
                        c = j + 1 + (comb(s[-1], j)-1).bit_length()
                    if c <= budget:
                        expected[s] = c
            demand(len(got) == len(expected) and dict((s,c) for c,s in got) == expected,
                   'set not offered exactly once')
            counts = Counter(c for c,_ in got)
            demand(all(counts[c] < 1 << c for c in counts), 'too many offers')
            demand(1+sum(2**len(s)*8**(budget-c) for c,s in got) <= 8**budget,
                   'recursive budget')
            amount += len(got)
            above += sum(s[-1] > len(s) for c,s in got)
            intervals += sum(s[-1]-s[0] == len(s)-1 and s[0] > 1 for _,s in got)
            width = Counter((c,len(s)) for c,s in got)
            demand(all(t <= (1 << (c-j)) for (c,j),t in width.items()), 'width charge')
        emit(n=n, trials=9, offers=amount, nonprefix=above, skipped=intervals)


def example():
    # Two outer bits. At a tie, one of two four-bit addresses selects
    # a disjunction or an individual data bit. Unused middle words give 0.
    middle = (3, 5, 6, 9, 10, 12)
    def payload(z, y, t):
        if z.bit_count() != 2:
            return z.bit_count() > 2
        index = middle.index(z)
        if not index:
            return bool(y)
        return index <= t and y >> (index-1) & 1

    def target(x):
        ab = x & 3
        if ab in (0, 3):
            return int(ab == 3)
        if ab == 1:
            return int(payload((x >> 2) & 15, (x >> 6) & 31, 5))
        return int(payload((x >> 11) & 15, (x >> 15) & 3, 2))

    # Count all true influences independently of the search.
    n = 17
    table = [target(x) for x in range(1 << n)]
    pivot = []
    for j in range(n):
        pairs = [(table[x], table[x | 1 << j]) for x in range(1 << n) if not x >> j & 1]
        demand(all(a <= b for a, b in pairs), 'decreasing edge')
        pivot.append(sum(a != b for a,b in pairs))
    demand(min(pivot) > 0, 'irrelevant bit')
    for seed in (0, 1, 7, 24):
        stats = {}
        tree = learn(n, 6, Fraction(1, 4), target, stats, rng=Random(seed))
        demand(tree is not None, 'no tree')
        size, depth = inspect(tree, n)
        errors = sum(predict(tree, x) != table[x] for x in range(1 << n))
        demand(errors == 0 and stats.get('sampled') and stats['queries'] < (1 << n), 'check run')
        emit(n=n, seed=seed, counts=pivot, words=1 << n, leaves=size, depth=depth,
             errors=errors, info=stats)

    # All secondary variables have the same influence. Their POSITIONS
    # in the total ordering still differ, and the prices use those positions.
    t = lambda x: int(x & 1 and (x >> 1).bit_count() >= 8)
    counts = [sum(t(x) != t(x | (1 << i)) for x in range(1 << 16)
                  if not x >> i & 1) for i in range(16)]
    demand(counts == [16384]+[3432]*15,'unexpected tie')
    batches = list(offers(tuple(range(1,17)),3))
    nonconsecutive = sum(len(s)==2 and s[1] > s[0]+1 for c,s in batches)
    demand(not nonconsecutive,'rank convention')
    emit(n=16, counts=counts, denominator=32768, available_pairs=105,
         noninterval_pairs_at_three=nonconsecutive)

    # This acceptance is not evidence of a gap between ranked coordinates.
    g = lambda x: int(x.bit_count() >= 7)
    stats = {}
    tree = learn(14, 12, 1, g, stats, rng=Random(24), prefixes=True)
    demand(tree is not None and all(predict(tree, x) == g(x) for x in range(1 << 14)),
           'off-promise exact answer')
    failure = learn(3, 0, 1, lambda x: int(x.bit_count() >= 2))
    demand(failure is None, 'no permitted split at zero budget')
    size, depth = inspect(tree, 14)
    emit(n=14, seed=24, off_promise=True, leaves=size, depth=depth, words=1 << 14,
         errors=0, info=stats, zero_budget_rejected=True)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=('tables','charges','example'))
    cli.add_argument('--dimension', type=int, choices=range(6))
    cli.add_argument('--start', type=int, default=0)
    cli.add_argument('--stop', type=int)
    args = cli.parse_args()
    if args.mode == 'tables':
        for n in (range(6) if args.dimension is None else (args.dimension,)):
            exhaustive(n, args.start, args.stop)
    elif args.mode == 'example':
        example()
    else:
        charges()
