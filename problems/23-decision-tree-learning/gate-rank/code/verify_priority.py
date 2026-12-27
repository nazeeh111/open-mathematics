"""Independent checks of the threshold example and control-first rules.

The small instances build explicit trees. At larger sizes only integer
counts and rational bounds are used, with no random sampling.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from itertools import combinations
from json import dumps
from math import comb

import histories as hs
import sandwich
from sections import subsets
from trees import bits, demand, leaves, predict, summary, unfold


def layer(m, block, z):
    a, b, d = (bool(block & (1 << j)) for j in (m+1, m+2, m))
    threshold = (block & ((1 << (m+1))-1)).bit_count() >= m//2
    return int((a and b) or (a and d and z) or (b and threshold))


def evaluate(m, depth, word):
    result = word >> ((m+3)*depth)
    base = (1 << (m+3))-1
    for j in reversed(range(depth)):
        result = layer(m, (word >> (j*(m+3))) & base, result)
    return result


def support(table, fixed, live):
    return sum(i for i in bits(live) if any(
        table[fixed | x] != table[fixed | x | i] for x in subsets(live ^ i)))


def control_obstructions(m, cap):
    """All prefixes before a, b or d, and all possible control choices."""
    z = 1 << (m+3)
    full = 2*z-1
    x_bits = (1 << m)-1
    t = tuple(layer(m, u, bool(u & z)) for u in range(full+1))
    rows = hs.recover(m+4, 5+(1 << (m+1)), t.__getitem__, cap=cap)
    blocks = sandwich.hierarchy(rows, full)
    children, complete = blocks[full]
    demand(len(children) == m+4 and not complete, 'logical gate is not prime')

    @cache
    def live(fixed, present):
        return support(t, fixed, present)

    tests = valid = forced = 0
    for j in range(m//2):
        for prefix in combinations(bits(x_bits), j):
            mask = sum(prefix)
            for reply in subsets(mask):
                free = full ^ mask
                eligible = live(reply, free) & ~z
                for controls in subsets(eligible):
                    tests += 1
                    if all(live(reply | y, free ^ controls).bit_count() <= cap
                           for y in subsets(controls)):
                        valid += 1
                        demand((controls & x_bits).bit_count() >= m-j-cap, 'avoidable x')
                        if m-j > cap:
                            demand(controls and (controls & -controls) & x_bits, 'priority')
                            forced += 1
    demand(valid and forced, 'empty test')
    return dict(m=m, cap=cap, tests=tests, admissible=valid, forced=forced)


def costly(m, depth):
    """Select all currently relevant raw controls, prune, then take the least."""
    z = 1 << (m+3)
    t = tuple(layer(m, v, int(bool(v & z))) for v in range(2*z))

    @cache
    def move(mask, reply):
        live = support(t, reply, (2*z-1) ^ mask)
        if not live:
            return -1-t[reply]
        return live & -live

    def step(state):
        j, mask, reply = state
        while j < depth:
            i = move(mask, reply)
            if i < 0:
                return -1-i
            if i == z:
                j += 1
                mask = reply = 0
                continue
            return (i << ((m+3)*j), (j, mask | i, reply),
                    (j, mask | i, reply | i))
        return 1 << ((m+3)*depth), 0, 1

    return unfold((0, 0, 0), lambda state: state if isinstance(state, int) else step(state))


def compare(m, depth, test_learner):
    n = (m+3)*depth+1
    full = (1 << n)-1
    size = 2+depth*(3+(1 << (m+1)))
    eps = Fraction(1, 1 << (3*depth+3))

    def target(x):
        return evaluate(m, depth, x)

    greedy = costly(m, depth)
    count, horizon = summary(greedy)
    x_bits = sum(((1 << m)-1) << (j*(m+3)) for j in range(depth))
    continuation = 1 << (n-1)
    reached = fewest = 0
    for mask, x, label in leaves(greedy):
        demand(target(x) == target(x | (full ^ mask)) == label, 'wrong greedy leaf')
        if mask & continuation:
            probes = (mask & x_bits).bit_count()
            demand(probes >= depth*(m//2), 'greedy shortcut')
            fewest = min(fewest, probes) if reached else probes
            reached += 1
    demand(reached and count >= 1 << (depth*(m//2)), 'too few occurrences')
    report = dict(m=m, layers=depth, n=n, promise=size, eps=str(eps), leaves=count,
                  depth=horizon, paths_to_final=reached, min_x=fewest)
    if test_learner:
        stats = {}
        actual = hs.learn(n, size, eps, target, stats, cap=2)
        actual_size, actual_depth = summary(actual)
        demand(n <= 18, 'full census limit')
        for x in range(1 << n):
            demand(predict(greedy, x) == predict(actual, x) == target(x), 'comparison')
        report.update(learner_leaves=actual_size, learner_depth=actual_depth,
                      queries=stats['queries'], input_checks=1 << n)
    return report


def large(m, r):
    """Compare a sharper conditional product with the proof's union bound."""
    stages, l = m, m//256
    avoid = Fraction(1)
    for j in range(l):
        avoid *= Fraction(m-j-r, m-j-r+3)
    union = Fraction(3*l, m-l-r)
    demand(1-avoid <= union < Fraction(1, 32), 'bad layer probability')
    demand(8*union <= Fraction(1, 4), 'exception probability')
    threshold_primes = comb(m+1, m//2)
    promised = 2+stages*(3+(1 << (m+1)))
    demand(threshold_primes <= promised, 'leaf promise')
    return dict(m=m, r=r, layers=stages, n=1+stages*(m+3),
                log2_inverse_error=3*stages+3, log2_size_ceiling=(promised-1).bit_length(),
                bad_layer_bound=str(union), exceptional_bound=str(8*union),
                log2_random_lower=stages*l//2-1, log2_first_lower=stages*(m//2)-1)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--stage', choices=('controls', 'trees', 'large'))
    a = p.parse_args()

    def emit(report):
        print(dumps(report, sort_keys=True), flush=True)

    if a.stage in (None, 'controls'):
        for m, cap in ((4, 2), (6, 2), (6, 3)):
            emit(control_obstructions(m, cap))
    if a.stage in (None, 'trees'):
        emit(compare(4, 2, True))
        emit(compare(4, 3, False))
    if a.stage in (None, 'large'):
        for m in (256, 1024, 4096, 16384):
            emit(large(m, 3))
