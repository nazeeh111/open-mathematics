"""Independent checks of recovery, weighted charges and raw expansion."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import islice

import slot_search as ss
import guards
import sandwich as sn
from trees import Node, bits, demand, predict
from verify import functions, minimum
from verify_gates import direct_primes
from verify_pair_votes import emit


def audit(h, n, f, stat, eps):
    """Count actual occurrences, inspect every word, and reject any sharing."""
    root = (1 << n)-1
    stack, seen = [(h, 0, 0)], set()
    volume = leaves = depth = wrong = 0
    while stack:
        node, ones, zeros = stack.pop()
        remaining = root ^ (ones | zeros)
        if isinstance(node, Node):
            demand(id(node) not in seen, 'shared internal node')
            seen.add(id(node))
            i = node.bit
            demand(i.bit_count() == 1 and i & remaining, 'repeated or out-of-range bit')
            stack.extend(((node.low, ones, zeros | i), (node.high, ones | i, zeros)))
            continue
        demand(node in (0, 1), 'invalid terminal')
        leaves += 1
        depth = max(depth, n-remaining.bit_count())
        y = remaining
        while True:
            x = y | ones
            truth = f(x)
            demand(predict(h, x) == node and node <= truth, 'outside positive cone')
            volume += 1
            wrong += truth != node
            if not y:
                break
            y = (y-1) & remaining
    risk = Fraction(stat['error'])
    demand(volume == 1 << n and Fraction(wrong, volume) <= risk <= eps, 'risk')
    demand(leaves == stat['leaves'] == len(seen)+1 and depth == stat['depth']
           and depth <= stat['cutoff'] <= stat['horizon'] <= n, 'node counts')
    demand(leaves <= 1 << stat['cutoff'], 'leaf bound')
    return wrong


def replay(h, n, f, size, eps, info, totals):
    bad = audit(h, n, f, info, eps)
    totals.update(trees=1, mistakes=bad, words=1 << n, leaves=info['leaves'],
                  cuts=info['cutoffs'], calls=info['queries'])
    totals['maximum'] = max(totals['maximum'], info['leaves'])
    for k in ('priority_trials', 'dual', 'private_masks', 'gaps', 'orbit_trials',
              'symmetric_states', 'local_states'):
        totals[k] += info.get(k, 0)


def census(n, start, stop):
    counts = Counter()
    for j, v in enumerate(islice(functions(n), start, stop), start):
        table = tuple(v >> x & 1 for x in range(1 << n))
        size, rank = minimum(table)
        totals = [0]

        def ask(x):
            demand(0 <= x < len(table), 'membership domain')
            totals[0] += 1
            return table[x]

        try:
            info = {}
            pair = guards.recover(n, size, ask, info, shortcut=False)
            demand(totals[0] == info['queries'], 'unaccounted queries')
            for b, side in enumerate(pair):
                demand(set(side) == direct_primes(table, b), 'prime recovery')
                m = sum(p.bit_count() > 1 for p in side)
                degree = max([1]+[sum(bool(p & i) for p in side) for i in bits((1 << n)-1)])
                demand(m <= degree*(4*degree**2+1)*rank, 'pair rank lower bound')
            eps = Fraction(1, 2 << n)
            h = guards.compile_lists(pair, size, eps, info)
            replay(h, n, ask, size, eps, info, counts)
            totals[0] = 0
            info = {}
            eps = Fraction(1, 8)
            h = guards.learn(n, size, eps, ask, info)
            demand(totals[0] == info['queries'], 'full learner query accounting')
            replay(h, n, ask, size, eps, info, counts)
            counts['functions'] += 1
        except Exception as exc:
            raise ValueError((n, j, v)) from exc
    emit(n=n, start=start, **counts)


def check_slots(rows, n, eps, note):
    full = (1 << n)-1
    table = lambda x: int(any(x & r == r for r in rows))
    data = {}
    # A complete depth-n tree is an admissible size witness.
    h = guards.learn(n, 1 << n, eps, table, data)
    wrong = audit(h, n, table, data, eps)
    stats = {k: data.get(k, 0) for k in ('queries', 'fee', 'cutoff', 'leaves',
                                            'depth', 'cutoffs', 'private_max',
                                            'priority_trials', 'priority', 'dual')}
    emit(example=note, n=n, terms=list(rows), tolerance=str(eps),
         risk=data['error'], inputs=full+1, errors=wrong, **stats)


def expanded():
    """Force the guard branch and replay, independently of the default cap."""
    low = (1, 2, 4)
    parts = {1: 1, 2: 2, 4: 4, 8: 56}

    def base(x):
        return int((x & 7).bit_count() >= 2 or x & 1 and (x & 56).bit_count() >= 2)

    for dual in (0, 1):
        sign = 1-dual

        def f(x):
            return 1-base(63 ^ x) if dual else base(x)

        table = tuple(map(f, range(64)))
        raw = tuple(tuple(sorted(direct_primes(table, b))) for b in (0, 1))
        outer = sn.quotient(raw, tuple(parts.values()))
        slots = {i: ss.direct(((i, None),)) for i in low}
        child = guards.explicit(lambda read: int(sum(read(j, 0) for j in (8, 16, 32)) >= 2),
                                3, Counter())
        slots[8] = child
        trace = []
        plain = guards.strategy(outer[sign], slots, 8, sign, threshold=0, trace=trace)
        recorded = guards.explicit(plain, 6, Counter())
        demand(any(k == 'guard' for k, *_ in trace), 'guard was not exercised')
        choices = list(guards.priced(outer, raw, parts, slots, sign, 6, Counter(), threshold=0))
        demand([k for _, k, _ in choices] == ['rows', 'priority'], 'priority not exercised')
        demand(choices[0][0].fee == recorded.fee, 'unmatched strategy')
        for plan, kind, _ in choices:
            seen = Counter()
            tree = guards.write(plan, 63, 6, seen)
            seen['cutoff'] = seen['horizon'] = 6
            seen['error'] = '0'
            demand(not audit(tree, 6, f, seen, Fraction(0)), 'small table')
            emit(dual=dual, method=kind, inputs=64, fee=plan.fee,
                 leaves=seen['leaves'], depth=seen['depth'])


def examples():
    check_slots((3, 6, 12, 17, 20, 48), 6, Fraction(1, 128), 'six-bit graph')
    check_slots((3, 12, 48, 192), 8, Fraction(1, 64), 'four disjoint pairs')
    # A majority feeds just one of three products forming an outer path.
    # aH or ab or bc, H = two of u,v,w.
    layer = (11, 13, 14, 24, 48)
    check_slots(layer, 6, Fraction(1, 16), 'one private slot')
    for j in range(2, 5):
        x = 1 << (3*j)
        layer = tuple(x | r for r in layer)+(3*x, 6*x)
        check_slots(layer, 3*j+3, Fraction(1, 32), 'ladder '+str(j))
    # A high slot enabled on an actual subcube.
    check_slots((3, 5, 6, 24), 5, Fraction(1, 64), 'two gates')
    check_slots((3, 5, 6, 8), 4, Fraction(1, 64), 'priority')
    check_slots((11, 13, 14, 24, 112, 176, 208), 8,
                Fraction(1, 16), 'two private slots')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('action', choices=('census', 'examples', 'expanded'))
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    args = p.parse_args()
    if args.action == 'expanded':
        expanded()
    elif args.action == 'examples':
        examples()
    else:
        for dimension in (range(6) if args.dimension is None else [args.dimension]):
            census(dimension, args.start, args.stop)
