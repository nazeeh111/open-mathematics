"""Check substitution and independently compute the permitted packing budget."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from json import dumps

from separated import learn, trial
from trees import bits, demand, leaves, predict, summary
from verify import functions, minimum
from verify_combined import price_table
from verify_local import obstructions, packing, witness


def case(n, table, out, limit):
    size, _ = minimum(table)
    prices = price_table(table, n)
    obs = obstructions(n, table.__getitem__)
    def allowed(h):
        return [p for p in obs if all(prices[i.bit_length()-1][j.bit_length()-1] > h
                                      for i, j in combinations(bits(p), 2))]
    expectations = allowed(limit)
    def trace(free, ones, live, fixed, bad):
        demand(bad.free in expectations, 'incorrect separation')
        demand(not live & ~free and not live & fixed, 'invalid live restriction')
        demand(witness(table.__getitem__, ones | (bad.ones & free), bad.free), 'outside context')
        out['obstructions'] += 1
        out['nonzero'] += int(bool(fixed))
        out['proper'] += int(free != live)
    report = {}
    nu = packing(expectations)
    t = trial(n, size, Fraction(1, 4), table.__getitem__, limit, stats=report, trace=trace)
    demand(report['max_blocks'] <= nu and report['regions'] <= 16**nu, 'packing budget')
    demand(report['calls'] <= (16**(nu+1)-1)//15, 'too many calls')
    count, depth = summary(t)
    demand(all(predict(t, x) == b for x, b in enumerate(table)), 'substitution error')
    out.update(dict(trials=1, assignments=len(table)))
    for key in ('regions', 'outer', 'substitutions', 'failed_outer'):
        out[key] += report.get(key, 0)
    out['max_depth'] = max(out['max_depth'], depth)
    out['max_leaves'] = max(out['max_leaves'], count)
    if n <= 4:
        report = {}
        best = min(h-1+packing(allowed(h)) for h in range(1, max(n, 1)+1))
        other = learn(n, size, Fraction(1, 4), table.__getitem__, stats=report)
        demand(report['h']-1+report['budget'] <= best, 'parameter search')
        demand(all(predict(other, x) == b for x, b in enumerate(table)), 'trial accuracy')
        summary(other)


def extra(group):
    # A top gate with no four-bit obstructions and no single class.
    # Substitute a private majority, an OR or an AND for each input.
    slots = 5
    words = (1 << group)-1
    n = slots*group
    def ask(x):
        w = [(x >> (group*j) & words).bit_count() for j in range(slots)]
        z = [a >= t for a, t in zip(w, (group//2+1, group, 1, group, group//2+1))]
        return int((z[0] and any(z[1:])) or all(z[1:]))
    # The raw cube is an upper bound. Verify all conclusions on the original bits.
    report = {}
    t = trial(n, 1 << n, Fraction(1, 4), ask, 1, stats=report)
    count, depth = summary(t)
    demand(report.get('outer', 0) >= 1 and report.get('substitutions', 0) >= 1,
           'no actual substitution in mixed test')
    for used, ones, b in leaves(t):
        demand(ask(ones) == b == ask(ones | ((1 << n)-1 ^ used)), 'bad mixed leaf')
    print(dumps(dict(case='mixed', n=n, leaves=count, depth=depth, stats=report),
                sort_keys=True), flush=True)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--limit', type=int, default=1)
    p.add_argument('--extra', action='store_true')
    args = p.parse_args()
    if args.extra:
        for group in (2, 3):
            extra(group)
    else:
        for n in range(6) if args.dimension is None else [args.dimension]:
            out = Counter(n=n, h=args.limit)
            for ix, v in enumerate(functions(n)):
                if ix < args.start:
                    continue
                if args.stop is not None and ix >= args.stop:
                    break
                try:
                    case(n, tuple(v >> x & 1 for x in range(1 << n)), out, args.limit)
                except Exception as e:
                    raise ValueError((n, ix, v)) from e
            print(dumps(out, sort_keys=True), flush=True)
