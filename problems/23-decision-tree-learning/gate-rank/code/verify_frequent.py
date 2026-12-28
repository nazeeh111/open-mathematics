"""Finite checks of the frequent-interaction learner and its compiler."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, islice
from json import dumps
from math import prod
from random import Random

from frequent import (Precision, Program, assemble, compile_or, decreasing,
                      expand, interactions, learn, marginal, prepare)
from integrity import graph
from sections import subsets
from trees import bits, ceil_log, demand, leaves, predict, summary
from verify import functions, minimum
from verify_integrity import integrity, signgraph, tables


def cube_check(n, table, tally):
    """Every label, independent pair signs, optimal comparison size."""
    ask = []
    def test(x):
        ask.append(x)
        return table[x]
    q = min(integrity(signgraph(n, table, z)) for z in (0, 1))
    p = minimum(table)[0]
    eps = F(1, 5)
    info = Counter()
    hist, answers = prepare(n, range(1 << n), test)
    tree = assemble(Precision(n, p, ceil_log(100*n/eps)), hist, answers, q, info)
    demand(tree is not None and info['level'] <= q, 'decomposition')
    demand(ask == list(range(1 << n)), 'nonadaptive exact sample')
    count = sum(1 for _ in leaves(tree))
    demand(count == info['leaves'], 'all occurrences')
    err = sum(predict(tree, x) != y for x, y in enumerate(table))
    demand(err == 0, 'small graphs preserve all edges')
    tally.update(tables=1, words=len(table), dual=info['dual'], leaves=count,
                 duplicate_cost=int(count > p), controls=int(info['controls'] > 0))


def all_pairs(mask):
    return tuple(combinations(tuple(bits(mask)), 2))


def cut_check(n, report):
    """All partitions of every down-set. Edges counted once."""
    full = (1 << n)-1
    volume = 1 << n
    for truth in functions(n):
        zero = ((1 << volume)-1) ^ truth
        edges = []
        for z in range(volume):
            if zero >> z & 1:
                for i in bits(full ^ z):
                    if zero >> (z | i) & 1:
                        edges.append((z, z | i))
        for p in subsets(zero):
            a, b = p.bit_count(), (zero ^ p).bit_count()
            crossed = sum((p >> x ^ p >> y) & 1 for x, y in edges)
            demand(2*a*b <= volume*crossed, 'down-set cut')
            report['partitions'] += 1
            report['nontrivial'] += bool(a*b)
            report['tight'] += bool(a*b) and 2*a*b == volume*crossed


def sorted_check(rng, rep):
    """Off-grid data including errors on both sides of the threshold."""
    for n in range(1, 6):
        full = (1 << n)-1
        eta = F(1, 4)
        for _ in range(40):
            table = {x: F((full ^ x).bit_count(), n) for x in subsets(full)}
            noisy = {x: t+F(rng.randint(-9, 9), 12) for x, t in table.items()}
            def loss():
                return sum((noisy[x]-u)**2 for x, u in table.items())
            prior = loss()
            decreasing(full, noisy)
            demand(loss() <= prior, 'sorting squared loss')
            demand(all(noisy[x] >= noisy[x | i] for x in table for i in bits(full ^ x)),
                   'jointly sorted')
            changes = sum((a >= eta and table[x] < eta/2) or
                          (a < eta and table[x] >= 2*eta) for x, a in noisy.items())
            demand(changes*eta <= 2*sum(abs(noisy[x]-t) for x, t in table.items()),
                   'marginal correction')
            rep.update(sorts=1, assignments=full+1, changed=changes)


def estimates(rng, rep):
    """Compare complete conditional means and finite biased, distorted data."""
    for n in range(1, 6):
        full = (1 << n)-1
        for _ in range(10):
            row = rng.choice(list(functions(n)))
            table = tuple((row >> x) & 1 for x in range(full+1))
            sample = list(range(full+1))
            z = rng.randrange(full+1)
            for imperfect in (False, True):
                words = sample + ([z] if imperfect else [])
                hist, ans = prepare(n, words, table.__getitem__)
                negative = {x: c for x, c in hist.items() if not ans[x]}
                # Direct parity check of the stated bias.
                total = len(words)
                bias = F(int(imperfect), total)
                c = minimum(table)[0]*bias
                for m in range(1, full+1):
                    demand(abs(sum((-1)**((m & x).bit_count()) for x in words))
                           <= bias*total, 'bias')
                for mask in subsets(full):
                    info = marginal(mask, negative, total, c)
                    free = full ^ mask
                    ref = {x: F(sum(1-table[x | y] for y in subsets(free)),
                                1 << free.bit_count()) for x in subsets(mask)}
                    err = sum((info[x]-ref[x])**2 for x in ref)/len(ref)
                    demand(err <= 3*c*minimum(table)[0], 'marginal L2')
                    if not imperfect:
                        demand(ref == info, 'Walsh normalization')
                    rep.update(marginals=1, words=len(ref), imperfect=int(err > 0))
                if not imperfect:
                    for tau in (F(1, 8), F(1, 2**n)):
                        got = interactions(n, hist, ans, tau)
                        for sign in (0, 1):
                            edges = []
                            for i, j in all_pairs(full):
                                points = list(subsets(full ^ i ^ j))
                                active = sum((table[x], table[x | i], table[x | j],
                                              table[x | i | j]) == (0, sign, sign, 1)
                                             for x in points)
                                if active >= 2*tau*len(points):
                                    edges.append((i.bit_length()-1, j.bit_length()-1))
                            demand(got[sign] == graph(n, edges), 'threshold tie')
                            rep['sign_graphs'] += 1


def choose_interleaving(sets, masks, horizons, zeta, event):
    """Independent exhaustive Bellman search for the best adaptive scheduler.

    An active block tests a fresh variable or can be left unfinished.
    For an increasing event of failures, premature stopping cannot help.
    Return the minimum number of bad joint negative words.
    """
    @lru_cache(None)
    def search(pins, ones):
        options = []
        possible = 1
        failed = 0
        for j, (neg, mask, t) in enumerate(zip(sets, masks, horizons)):
            free = mask & ~pins
            count = sum(x & pins == ones & mask for x in neg)
            if not count:
                return 0
            possible *= count
            if count >= (1-zeta)*(1 << free.bit_count()):
                continue
            if (pins & mask).bit_count() >= t:
                failed |= 1 << j
            else:
                options.extend(bits(free))
        if not options:
            outcome = event(failed)
            demand(isinstance(outcome, bool), 'a failure event is Boolean')
            return possible*int(outcome)
        return min(search(pins | i, ones)+search(pins | i, ones | i) for i in options)
    return search(0, 0)


def probe_counts(policy, negative, mask, report):
    total = 0
    for word in subsets(mask):
        known = 0
        while True:
            i, answer = policy.step(known, word & known)
            if not i:
                break
            demand(not known & i and i & mask, 'repetition')
            known |= i
        report['local_words'] += 1
        if word in negative:
            demand(answer == 0, 'positive reply to a negative')
            total += known.bit_count()
        elif not answer:
            report['early_exit_errors'] += 1
        # The safety decision uses a standalone transcript. More pins
        # from earlier runs need not preserve its threshold.
    demand(total <= 8*policy.cost, 'expected cost comparison')
    report.update(physical_cost=total, minimum_cost=policy.cost)


def races(rng, rounds, rep):
    for trial in range(rounds):
        n = 2+trial % 2
        widths = [rng.randint(1, 3) for _ in range(n)]
        thresholds = [rng.randrange(m+1) for m in widths]
        zeta = rng.choice([F(0), F(1, 8), F(1, 4), F(1, 3)])
        masks = [((1 << w)-1) << sum(widths[:j]) for j, w in enumerate(widths)]
        sets, losses = [], []
        for m, t in zip(masks, thresholds):
            group = frozenset(x for x in subsets(m) if rng.randrange(3)) or frozenset([0])
            sets.append(group)
            policy = Program(m, group, zeta)
            probe_counts(policy, group, m, rep)
            lost = policy.plan(t)[0]
            losses.append(lost)
            rep['nonconstant_loss'] += 0 < lost < len(group)
        target = rng.randrange(1+sum(widths))
        def tail(z):
            return sum(t+1 for j, t in enumerate(thresholds) if z >> j & 1) > target
        def joint(z):
            return bool(z & 1 and z & 6)
        for event in (tail, joint):
            counts = sum(prod((a if z >> j & 1 else len(sets[j])-a)
                              for j, a in enumerate(losses))
                         for z in range(1 << n) if event(z))
            optimal = choose_interleaving(sets, masks, thresholds, zeta, event)
            # The lower bound is attained by independent optimal schedules.
            demand(counts == optimal, ('stochastic bound', trial, counts, optimal))
            rep.update(events=1, joint_negatives=prod(map(len, sets)),
                       intermediate=int(0 < counts < prod(map(len, sets))))


def product_estimate(table, n, mask, eta, report):
    """Check the two uses of the cut inequality by exact uniform counts."""
    full = (1 << n)-1
    other = full ^ mask
    pairs = 0
    for i in bits(mask):
        for j in bits(other):
            pairs += sum((table[x], table[x | i], table[x | j], table[x | i | j])
                         == (0, 0, 0, 1) for x in subsets(full ^ i ^ j))
    Q = F(pairs*4, 1 << n)
    local = []
    for block in (mask, other):
        outside = full ^ block
        local.append({x for x in subsets(block)
                      if sum(1-table[x | y] for y in subsets(outside))
                      >= (1 << outside.bit_count())*eta})
    product_zero = {x | y for x in local[0] for y in local[1]}
    good = sum(1-table[x] for x in product_zero)
    missed = table.count(0)-good
    false = len(product_zero)-good
    demand(missed <= 2*eta*(1 << n), 'small marginals')
    demand(4*eta*good*false <= Q*(1 << (2*n)), 'AND product approximation')
    report.update(partitions=1, genuine_loss=int(false > 0), exact=int(not missed and not false))


def products(n, start, stop, report):
    if n < 2:
        return
    for table in islice(tables(n), start, stop):
        for mask in range(1, 1 << (n-1)):
            for eta in (F(1, 4), F(1, 2)):
                product_estimate(table, n, mask, eta, report)


def fixtures(report):
    n = 12
    for inverted in (0, 1):
        def f(z):
            v = (4095 ^ z) if inverted else z
            return inverted ^ int(any(((v >> j) & 7) == 7 for j in (0, 3, 6, 9)))
        info = {}
        tree = learn(n, 121, F(1, 7), f, cap=3, stats=info)
        demand(info['dual'] == inverted and all(predict(tree, z) == f(z)
                                                for z in range(1 << n)), 'tribes')
        demand(summary(tree) == (121, 12), 'occurrences')
        report.update(orientations=1, actual_leaves=info['leaves'], calls=info['queries'])
    p = Precision(5, 32, ceil_log(5000))
    # Three negative blocks with a nonmonotone truth table in a block.
    blocks = ((3, frozenset([0, 3])), (12, frozenset([0, 4, 8])), (16, frozenset([0])))
    log = Counter()
    policy = compile_or(p, blocks, log)
    tree = expand(0, {0: policy}, False)
    demand(all(predict(tree, z) == int(any(z & m not in neg for m, neg in blocks))
               for z in range(32)), 'arbitrary OR compiler')
    report['nonmonotone_leaves'] = summary(tree)[0]
    for blocks in ((), None, ((1, frozenset()),)):
        policy = compile_or(p, blocks, log)
        demand(expand(0, {0: policy}, False) == (0 if blocks == () else 1), 'constant branch')
    scalar = learn(1, 2, F(1, 2), int)
    demand([predict(scalar, j) for j in (0, 1)] == [0, 1], 'full dimension')
    demand(learn(1, 2, F(1, 2), int, cap=0) is None, 'cap')
    report.update(states=log['states'])


def run():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('cut', 'product', 'learn', 'races', 'estimates', 'cases'))
    parser.add_argument('--only', type=int)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    parser.add_argument('--seed', type=int, default=13)
    parser.add_argument('--rounds', type=int, default=400)
    a = parser.parse_args()
    rng = Random(a.seed)
    if a.mode in ('races', 'cases', 'estimates'):
        stats = Counter()
        if a.mode == 'races':
            races(rng, a.rounds, stats)
        elif a.mode == 'estimates':
            estimates(rng, stats)
            sorted_check(rng, stats)
        else:
            fixtures(stats)
        print(dumps(dict(mode=a.mode, seed=a.seed, **stats), sort_keys=True), flush=True)
        return
    for n in ([a.only] if a.only is not None else range(1, 5)):
        stats = Counter()
        if a.mode == 'cut':
            cut_check(n, stats)
        elif a.mode == 'learn':
            for t in islice(tables(n), a.start, a.stop):
                cube_check(n, t, stats)
        else:
            products(n, a.start, a.stop, stats)
        print(dumps(dict(mode=a.mode, n=n, start=a.start, stop=a.stop, **stats),
                    sort_keys=True), flush=True)


if __name__ == '__main__':
    run()
