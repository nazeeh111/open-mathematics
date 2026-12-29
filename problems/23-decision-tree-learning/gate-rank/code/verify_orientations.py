"""Truth-table and direct augmentation checks for the switching learner.

The n-bit census uses a half-open interval of the deterministic table order.
Time for verifying the returned trees is outside the learner's query count.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from json import dumps

import orientations as ot
from trees import bits, demand, predict
from verify_lookahead import tables
from verify_matroid import allpins, audit, optimum, valid


def emit(**row):
    print(dumps(row, sort_keys=True), flush=True)


def exhaustive(n, f):
    """Minimum controls for pure sections, allowing either sign in each.

    Only used at n <= 5. Each minimal mixed set fits in the first six
    positions there, so the surcharge is zero.
    """
    full = (1 << n)-1
    least = joint = n
    for k in sorted(range(full+1), key=int.bit_count):
        cost = k.bit_count()
        if cost >= joint:
            break
        same = 3
        rest = full ^ k
        for word in allpins(k):
            pos = valid(x for x in allpins(rest) if not f(word | x))
            neg = valid(x for x in allpins(rest) if f(word | (rest ^ x)))
            acceptable = int(pos)+2*int(neg)
            if not acceptable:
                break
            same &= acceptable
        else:
            least = min(least, cost)
            if same:
                joint = cost
    return least, joint


def exercise(learner, n, s, eps, f, *, shortcut=True, complete=True):
    """Check scope, fresh nodes, volume and errors. Compare each raw word."""
    seen = set()
    report = {}

    def ask(x):
        demand(0 <= x < 1 << n and x not in seen, 'oracle transcript')
        seen.add(x)
        return f(x)

    args = () if learner is ot.learn_flat else (eps,)
    tree = learner(n, s, *args, ask, report, shortcut=shortcut)
    expected = report.get('error', '0')
    count, depth, wrong = audit(tree, n, f, expected)
    demand(len(seen) == report['queries'], 'query count')
    demand(count == report['leaves'] and depth == report['depth'], 'output shape')
    demand(wrong <= eps*(1 << n), 'uniform bound')
    if complete:
        demand(wrong == sum(predict(tree, x) != f(x) for x in range(1 << n)),
               'pointwise error count')
    return report, wrong, tree


def census(n, start=None, stop=None):
    counts = Counter()
    lo = 0 if start is None else start
    hi = len(tables(n)) if stop is None else stop
    demand(0 <= lo < hi <= len(tables(n)), 'interval')
    eps = Fraction(1, 8)
    for table in tables(n)[lo:hi]:
        f = lambda x: table >> x & 1
        opt = optimum(n, table)
        best, common = exhaustive(n, f)
        counts['words'] += 1 << n
        counts['strict'] += int(best < common)
        counts['max_k'] = max(counts['max_k'], best)
        flat, wrong, _ = exercise(ot.learn_flat, n, opt, eps, f)
        demand(flat['used'] == best == flat['charge'] and wrong == 0, 'control minimum')
        counts['flat_leaves'] += flat['leaves']
        counts['flat_queries'] += flat['queries']
        for method, name in ((ot.learn, 'recursive'), (ot.learn_local, 'local')):
            data, wrong, _ = exercise(method, n, opt, eps, f)
            counts[name+'_leaves'] += data['leaves']
            counts[name+'_wrong'] += wrong
            counts[name+'_switches'] += data.get('switching_gates', 0)
    emit(bits=n, start=lo, stop=hi, tables=hi-lo, **counts)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--bits', type=int, choices=range(6))
    ap.add_argument('--start', type=int)
    ap.add_argument('--stop', type=int)
    args = ap.parse_args()
    if args.bits is None:
        demand(args.start is None and args.stop is None, 'name one dimension for a range')
        for n in range(6):
            census(n)
    else:
        census(args.bits, args.start, args.stop)
