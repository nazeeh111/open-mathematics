"""Check the three figures and the rank-budget variant of BLQT pruning.

Run python3 -BO verify_figures.py. No TeX or plotting dependency is needed.
Use the whole small cube, and one seeded ordinary-example run.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from random import Random
from unittest.mock import patch
import json

import certificates
import cut
from by_rank import Limits, describe, predict
from prefix import conditional_from_examples, conditional_from_queries, examples, queries
from batch import batch, observe
from pruning import best
from sampling import check
from separator import value


def rank_check(n, yes):
    """Independently minimize rank of an exact function given its positive words."""
    @lru_cache(None)
    def visit(words):
        if not yes.intersection(words) or words <= yes:
            return 0
        low = n
        for j in range(n):
            a = frozenset(x for x in words if x >> j & 1)
            if a and a != words:
                u, v = visit(a), visit(words-a)
                low = min(low, max(u, v) + int(u == v))
        return low
    return visit(frozenset(range(1 << n)))


def first():
    def leaf(x):
        a, b, c = (x >> i & 1 for i in range(3))
        return (a, b) if a == b else (a, b, c)

    n, _, _, target = certificates.target('rare')
    counts = Counter()
    ends = set()
    for x in range(1 << n):
        path = leaf(x)
        ends.add(path)
        guesses = (0, 1-path[0], 0)
        check(sum(u != v for u, v in zip(path, guesses)) <= 2, 'rank in figure 1')
        if path[-1] != target(x):
            counts[''.join(map(str, path))] += 1
    check(len(ends) == 6 and counts == {'00': 2, '010': 1, '100': 1}, 'majority projection')
    return dict(words=1 << n, leaves=len(ends), errors=counts)


def second():
    def f(x):
        a, b, c, d, e, last = (x >> j & 1 for j in range(6))
        return bool(a*b*d or c*d or a*e or a*b*c*last)
    scores = [sum(f(x) != f(x ^ (1 << i)) for x in range(64) if x & 1)
              for i in range(1, 6)]
    check(scores == [6, 6, 10, 18, 2], 'conditional influences')
    ranks = {}
    for j, label in ((4, 'e'), (3, 'd')):
        for answer in (0, 1):
            positive = set()
            for word in range(16):
                bits = iter(word >> i & 1 for i in range(4))
                x = 1 | sum((answer if i == j else next(bits)) << i for i in range(1, 6))
                if f(x):
                    positive.add(word)
            ranks[label+str(answer)] = rank_check(4, positive)
    check(ranks == {'e0': 2, 'e1': 0, 'd0': 1, 'd1': 1}, 'residual ranks')
    rng = Random(23)

    def sample():
        x = rng.getrandbits(6)
        return x, f(x)
    args = (6, 1, 2, Q(1, 8), Q(1, 16))
    t, a = queries(*args, f, prune=True)
    h, b = examples(*args, sample, trial_size=16384, prune=True)
    check(a['queries'] == 64 and b['mode'] == 'validated', 'training')
    # The alternative pruner deliberately accepts small residual losses.
    # Check the precise exceptional word instead of imposing zero error.
    for tree in (t, h):
        check([x for x in range(64) if predict(tree, x) != f(x)] == [39],
              'six-bit approximation')
    original, _ = queries(*args, f)
    check(all(predict(original, x) == f(x) for x in range(64)), 'unpruned answers')
    return dict(ranks=ranks, original=describe(original), pruned=describe(t),
                sampled_pruned=describe(h), pruned_errors=[39], validation=b['mistakes'])


def third():
    rows, gaps = [], []
    fit = cut.Trial.fit

    def record(instance, pair, active):
        rows.append(pair)
        gaps.append([x for x in range(64) if value(pair, x) is None])
        return fit(instance, pair, active)

    with patch.object(cut.Trial, 'fit', record):
        obj = certificates.train('pairs')
    check(list(map(len, gaps)) == [7, 5, 3, 1] and gaps[-1] == [42], 'gap trajectory')
    check(not obj['wrong'] and obj['report']['queries'] == 49, 'pairs membership test')
    matrix = []
    for i in range(8):
        row = ''
        for j in range(8):
            x = sum(((i >> k & 1) + 2*(j >> k & 1)) << (2*k) for k in range(3))
            v = value(rows[-1], x)
            check((v is None) == (i == 0 and j == 7), 'missing negative prime')
            check(v is None or bool(v) == bool(i & j), 'grid label')
            check(predict(obj['tree'], x) == bool(i & j), 'completed label')
            row += '?' if v is None else str(int(v))
        matrix.append(row)
    check(''.join(matrix).count('0') == 26, 'number of known zeros')
    return dict(matrix=matrix, uncovered=gaps, queries=obj['report']['queries'])


def exercise():
    # Independently enumerate *all* possible comparison functions on 3 bits,
    # then compute the minimum Hamming distance to each nested rank class.
    universes = [set(x for x in range(8) if f >> x & 1) for f in range(256)]
    ranks = [rank_check(3, a) for a in universes]
    total = screened = 0
    for f, yes in enumerate(universes):
        labels = lambda x: x in yes
        ts, _ = observe(batch(3, 0, 0, direct=True), labels)
        view = conditional_from_queries(ts)

        def mass(p, x, b):
            return Q(sum(z & p == x and labels(z) == b for z in range(8)), 8)
        for r in range(1, 4):
            limits = Limits(3, r, Q(1, 8))
            opt = min((f ^ g).bit_count() for g in range(256) if ranks[g] <= r)
            for data in (view, conditional_from_examples(mass)):
                if data is not view and not all(labels(x) <= labels(x | 1 << i)
                                                for x in range(8) for i in range(3)):
                    continue
                loss, t = best(limits, data, 0, 0)
                check(describe(t)['rank'] <= r, 'rank violation')
                check(8*loss == sum(labels(x) != predict(t, x) for x in range(8))
                      == opt, 'suboptimal pruned fit on tiny cube')
                total += 1
    for b, r in ((0, 1), (15, 1), (1, 12)):
        t, _ = queries(9, r, b, Q(1, 4), Q(1, 2), lambda x: x == 511, prune=True)
        if r == 1:
            check(t is False, 'screening the rare conjunction')
            screened += 1
        else:
            # The larger rank bound lowers the screening threshold.
            check(all(predict(t, z) == (z == 511) for z in range(512)), 'rank clamp')
    return dict(optimum_checks=total, rare_screened=screened)


if __name__ == '__main__':
    report = dict(majority=first(), order=second(), certificates=third(), pruning=exercise())
    print(json.dumps(report, sort_keys=True, indent=2))
