"""Regression tests for provisional classes, count intervals and compression."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from json import dumps

import sandwich as sn
import selector_exact as se
import slot_search as ss
from count_classes import swap
from sections import subsets
from trees import bits, demand, leaves


def one(pair, x):
    return any(p & x == p for p in pair[1])


def zero(pair, x):
    return any(not p & x for p in pair[0])


def transient():
    n, full = 7, 127
    trial = ({6, 10, 18, 24, 66, 101, 108}, {11, 22, 50, 82, 92})
    actual = (trial[0] | {49, 81}, trial[1] | {106})
    for pair in (trial, actual):
        demand(all(not zero(pair, x) or not one(pair, x) for x in subsets(full)), 'overlap')
        for b, side in enumerate(pair):
            for p in side:
                for i in bits(p):
                    demand(any(p & q == i for q in pair[1-b]), 'missing witness')
                    for j in bits(full ^ p):
                        demand(swap(p, i, j) not in actual[b] - side, 'unclosed swap')
        blocks = sn.hierarchy(sn.lists(pair), full)
        demand(len(blocks) == n+1 and not blocks[full][1], 'unexpected rectangle')
    demand(all(one(actual, x) != zero(actual, x) for x in subsets(full)), 'nontotal')
    a, b = 106, swap(106, 4, 64)
    demand(b == 46 and one(actual, a) and not one(actual, b), 'swap witness')
    demand(all(swap(p, 4, 64) in side for side in trial for p in side), 'no early symmetry')
    rows = sn.lists(trial)
    groups = se.partition(rows)
    cost = {g.mask: len(g.levels).bit_length() for g in groups}
    chosen, budget = se.choose(rows, cost)
    missing = sorted(x for x in subsets(full) if not (one(trial, x) or zero(trial, x)))
    tests = {}
    for mask in sorted(subsets(full)):
        if any(g.mask & mask and g.mask & ~mask for g in groups):
            continue
        if any((p & ~mask).bit_count() > 1 for side in rows for p in side):
            continue
        stats = Counter()
        z = se.gap(rows, groups, mask, stats)
        demand(z in missing, 'missed gap')
        lifted = ss.expose(rows, full, tuple(bits(full)), z)
        demand(lifted == z, 'lifting')
        tests[mask] = [z, int(one(actual, z)), stats['categories']]
    demand(110 in tests and chosen in tests and len(tests) == 7, 'eligible covers')
    stats = {}
    tree = se.learn(n, 128, Fraction(1, 17), lambda x: int(one(actual, x)), stats)
    for pins, high, label in leaves(tree):
        demand(one(actual, high) == label == one(actual, high | (full ^ pins)), 'recovery')
    return dict(controls=chosen, price=budget, checks=tests, missed=missing,
                exchange=[a, b], oracle=stats, restart=restart())


def restart():
    """A permuted dual of the same puzzle, starting from no lists."""
    from unittest.mock import patch

    full = 127
    actual = ((14, 19, 38, 70, 92, 114), (6, 10, 18, 20, 37, 66, 69, 105, 120))
    before = ((14, 19, 38, 70, 92), (6, 10, 18, 20, 66, 105, 120))
    trace = []
    original = se.gap

    def observe(rows, groups, chosen, stats):
        result = original(rows, groups, chosen, stats)
        trace.append((rows, [g.mask for g in groups], chosen, result))
        return result

    def ask(x):
        return int(one(actual, x))

    stats = {}
    with patch.object(se, 'gap', observe):
        tree = se.learn(7, 128, Fraction(1, 17), ask, stats)
    demand(len(trace) == 2 and stats['gaps'] == 1, 'restart count')
    rows, groups, cover, z = trace[0]
    demand(rows == before and 72 in groups and (cover, z) == (122, 5), 'first gap')
    demand(not one(rows, z) and not zero(rows, z), 'covered gap')
    demand(all(swap(p, 8, 64) in side for side in rows for p in side), 'trial exchange')
    demand(swap(13, 8, 64) == 69 and ask(13) == 0 and ask(69) == 1, 'target exchange')
    demand(trace[1][0] == actual and 72 not in trace[1][1] and trace[1][-1] is None,
           'final quotient')
    for pins, high, label in leaves(tree):
        demand(ask(high) == label == ask(high | (full ^ pins)), 'resumed target')
    return dict(trace=trace, swap=[13, 69], oracle=stats)


def endpoints(lengths):
    """A genuine group with two thresholds at 1 and m.

    The middle counts all select one fresh child. Compare a few lengths
    with large OR and AND cells and their exchangeable repeated answers.
    """
    out = []
    for m in lengths:
        low = (1 << m)-1
        z = 1 << m

        def f(x):
            return int(bool((x & low) == low or ((x & z) and (x & low))))

        info = {}
        tree = se.learn(m+1, 2*m+2, Fraction(1, 8), f, info)
        for used, high, label in leaves(tree):
            demand(f(high) == label == f(high | ((2*z-1) ^ used)), 'missed interval')
        demand(info['width'] == 1 and info['chain_tests'] >= 2, 'endpoints')
        out.append(dict(length=m, **info))
    return out


def production(first, stop):
    """Check the actual optimizer on monotone arrays with weighted AND data."""
    from trees import unfold
    from verify_selector_exact import scalar

    left, right = 15, 496
    full = left | right
    blocks = tuple(se.Group(g, (1, g.bit_count())) for g in (left, right))

    def cat(x, g):
        return int(bool(x & g)) + int(x & g == g)

    totals = Counter()
    for seed in range(first, stop):
        for pattern in [(0, 1, 2), (0, 0, 1), (0, 0, 0)]:
            # Along the middle antichain, reuse or distinguish three names.
            active, data, done = full, [], {}
            for i in sorted(set(pattern)):
                length = 2 + (seed*(7+i)+11*i) % 31
                mask = ((1 << length)-1) << active.bit_length()
                active |= mask
                data.append(mask)
                done[mask] = length+1, se.chain(tuple(bits(mask)), 0, 0, 1)
            table = {}
            pos, neg = set(), set()
            for x in range(full+1):
                a, b = cat(x, left), cat(x, right)
                if a+b < 2:
                    table[x] = -1
                    neg.add(full ^ x)
                elif a+b > 2:
                    table[x] = 0
                    pos.add(x)
                else:
                    child = data[pattern[a]]
                    table[x] = child
                    pos.add(x | child)
                    neg.update((full ^ x) | i for i in bits(child))

            def value(x):
                child = table[x & full]
                return int(child >= 0 and child & x == child)

            # Drop nonminimal certificates by testing all immediate deletions.
            rows = sn.lists((p for p in side if all(value((p ^ i) ^ flip) != sign
                                                     for i in bits(p)))
                            for side, sign, flip in [(neg, 0, active), (pos, 1, 0)])
            states = Counter()
            children = tuple(bits(full))+tuple(data)
            billed, program = se.optimize(rows, children, blocks, done, states)
            costs = {child: pair[0] for child, pair in done.items()}
            demand(billed == scalar(table, full, {**costs, -1: 1}), 'raw optimum')
            demand(states['max_names'] == len(data), 'terminal identity')
            tree = unfold(program, lambda t: t if isinstance(t, int) else (t.bit, t.low, t.high))
            count = 0
            for used, high, label in leaves(tree):
                demand(not used & ~active, 'outside bit')
                demand(value(high) == label == value(high | (active ^ used)), 'direct answer')
                count += 1
            demand(count == billed, 'unfolded occurrences')
            totals.update(examples=1, states=states['states'], leaves=count,
                          scans=states['chain_tests'])
    return totals


def weighted(first=0, stop=81):
    """Arbitrary terminal costs on a 3x3 array of categories.

    Use a fully distinguished array and two arrays with repetitions,
    with arbitrary positive weights on the labels. Compare the compressed recurrences with a
    cofactor optimization on all raw positions.
    """
    # Distinct labels per pair make early termination impossible until
    # the categories are settled. Repeated adjacent labels below also
    # exercise early termination.
    m, n = 4, 5
    table = list(product(range(3), repeat=2))
    full = (1 << (m+n))-1
    p = (1 << m)-1
    groups = [tuple(bits(s)) for s in (p, full ^ p)]

    def category(x, mask):
        return 0 if not x & mask else 2 if x & mask == mask else 1

    cells = [(category(x, p), category(x, full ^ p)) for x in range(full+1)]
    stats = Counter()
    for seed in range(first, stop):
        weights = {i: 1+((seed+17)*(i+11)**3 + seed*137 + i*seed*23) % 113
                   for i in range(9)}
        for pattern in range(3):
            def label(a, b):
                if pattern == 1:
                    return int(1+a >= 2*b)
                if pattern == 2 and a == 1:
                    return 4
                return 3*a+b

            names = [label(*t) for t in table]
            targets = [label(*t) for t in cells]

            @lru_cache(None)
            def exact(free, x):
                y = targets[x]
                if all(targets[x | z] == y for z in subsets(free)):
                    return weights[y]
                return min(exact(free ^ i, x) + exact(free ^ i, x | i) for i in bits(free))

            @lru_cache(None)
            def packed(state):
                ys = {names[3*i+j] for i in state[0] for j in state[1]}
                if len(ys) == 1:
                    return weights[ys.pop()]
                choices = []
                for g, (options, block) in enumerate(zip(state, groups)):
                    def solve(new):
                        s = list(state)
                        s[g] = new
                        return packed(tuple(s))
                    if len(options) == 3:
                        choices.append(solve((0, 1))+solve((1, 2)))
                    elif len(options) == 2:
                        choices.append((len(block)-1)*solve((1,)) +
                                       solve((0 if 0 in options else 2,)))
                return min(choices)

            v = exact(full, 0)
            w = packed(((0, 1, 2),)*2)
            demand(w == v, (seed, pattern, v, w))
            stats.update(examples=1, raw_states=exact.cache_info().currsize,
                         grouped_states=packed.cache_info().currsize, cost=v)
    return stats


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('mode', choices=('transient', 'endpoints', 'weighted'))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int, default=12)
    a = p.parse_args()
    if a.mode == 'transient':
        value = transient()
    elif a.mode == 'endpoints':
        value = endpoints((4, 12, 32))
    else:
        value = dict(model=weighted(a.start, a.stop), production=production(a.start, a.stop))
    print(dumps(value, sort_keys=True))
