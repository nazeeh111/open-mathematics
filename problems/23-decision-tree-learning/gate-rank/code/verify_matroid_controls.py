"""Control costs, module checks, both orientations, rare inputs and a large budget."""
from collections import Counter
from fractions import Fraction
from json import dumps

import matroid as mt
from trees import bits, demand, predict, leaves
from verify_matroid import allpins, audit, cycles, priced, switch, valid


def emit(**row):
    print(dumps(row, sort_keys=True), flush=True)


def modules(n, f):
    """All subsets where the nonconstant inner sections are identical."""
    full = (1 << n)-1
    out = []
    for chosen in range(1, full):
        if chosen.bit_count() < 2:
            continue
        outer = full ^ chosen
        key = None
        for x in allpins(outer):
            if f(x) == f(x | chosen):
                continue
            section = tuple(f(x | y) for y in allpins(chosen))
            if key is not None and key != section:
                break
            key = section
        else:
            out.append(chosen)
    return out


def enumerate_choices(n, f, costs, penalties):
    """Compute the support and augmentation axiom directly, for every cell."""
    full = (1 << n)-1
    out, mixed = {}, {}
    for chosen in range(full+1):
        signs = {0, 1}
        both = True
        total = 0
        free = full ^ chosen
        for x in allpins(chosen):
            words = allpins(free)
            ok = set()
            if valid(y for y in words if not f(x | y)):
                ok.add(0)
            if valid(y for y in words if f(x | (free ^ y))):
                ok.add(1)
            signs &= ok
            both &= bool(ok)
            total = max(total, sum(penalties[i.bit_length()-1] for i in bits(free)
                                  if any(f(x | y) != f(x | (y ^ i)) for y in words)))
        entry = total+sum(costs[i.bit_length()-1] for i in bits(chosen))
        if signs:
            out[chosen] = entry
        if both:
            mixed[chosen] = entry
    return out, mixed


def minimal(entries):
    return {j:v for j,v in entries.items() if not any(h != j and h & j == h for h in entries)}


def controls():
    raw = lambda x: int(x & 3 == 3 or x & 6 == 6 or x & 9 == 9)
    weights = [4, 5, 3, 3]
    costs, _ = enumerate_choices(4, raw, weights, [0,2,0,0])
    demand(minimal(costs) == {1:6, 2:5, 12:8}, 'weighted choices')
    demand(modules(4, raw) == [] and modules(5, switch) == [], 'prime gates')
    c, m = enumerate_choices(5, switch, [1]*5, [0]*5)
    demand((min(c.values()), min(m.values())) == (2,1), 'orientation dependence')
    p = mt.recover(15, 1 << 15, priced)
    b, pieces, plan = mt.setup(p, 1 << 15, Counter())
    full = (1 << 15)-1
    parts = (15, 31 << 4, 7 << 9, 7 << 12)
    demand(set(b[full][0]) == set(parts), 'weighted children')
    demand([len(pieces[z]) for z in parts] == weights, 'partition costs')
    demand([plan[z].cost for z in parts] == [0,2,0,0], 'descendant costs')
    demand(plan[full].cost == 5 and plan[full].controls == 16, 'wrong weighted result')
    emit(case='weighted', cheapest=min(costs.values()), costs=minimal(costs),
         signs_fixed=min(c.values()), signs_mixed=min(m.values()),
         full=plan[full].cost, prime_sizes=weights)

    n, graph = cycles(4)
    for target, dual in [(graph, 0), (lambda x: 1-graph(63 ^ x), 1)]:
        for flag in [False, True]:
            r = {}
            pair = mt.recover(n, 28, target, r, shortcut=flag)
            result = {}
            tree = mt.compile_lists(pair, 28, Fraction(1, 128), result)
            demand(result['dual_gates'] == dual, 'the desired orientation was not used')
            demand(audit(tree, n, target, 0)[0] == result['leaves'], 'dual exactness')
            demand(all(predict(tree, x) == target(x) for x in range(64)), 'dual labels')
            emit(case='dual', shortcut=flag, expected=dual, gates=result['dual_gates'],
                 queries=r['queries'], leaves=result['leaves'], words=64)

    # Call graph can either occur at the first or at the last raw block.
    # Count leaves from the logical calculation before inspecting the output.
    def independent_count(heavy_first):
        order = [0, 1, 2, 3, 4, 5] if heavy_first else [1, 2, 3, 4, 5, 0]

        def count(low, high, reverse):
            rule = (lambda y: 1-graph(63 ^ y)) if reverse else graph
            if rule(low) == rule(high):
                return [1-rule(low), rule(low)]
            word = low
            for j in order if reverse else range(6):
                i = 1 << j
                if not (low ^ high) & i:
                    continue
                word |= i
                if rule(word):
                    left = count(low, high ^ i, reverse)
                    right = count(low | i, high, reverse)
                    a, b = count(0, 63, False) if reverse and j == 0 else (1,1)
                    return [a*x+b*y for x, y in zip(left, right)]
            raise AssertionError('no decisive edge')
        return sum(count(0, 63, True))

    for heavy_first in (True, False):
        def nested(x):
            if heavy_first:
                first, rest = graph(x & 63), x >> 6
            else:
                first, rest = graph(x >> 5), x & 31
            return 1-graph(63 ^ (rest << 1 | first))
        expected = independent_count(heavy_first)
        for flag in (False, True):
            dstat = {}
            views = mt.recover(11, 1 << 11, nested, dstat, shortcut=flag)
            before = {k: dstat[k] for k in ('discovery_cells', 'discovery_trials',
                                            'discovery_triples')}
            tree = mt.compile_lists(views, 1 << 11, Fraction(1, 4096), dstat)
            demand(all(dstat[k] == v for k, v in before.items()), 'counters lost')
            demand(dstat['dual_gates'] == 1 and dstat['prime_gates'] == 2
                   and dstat['budget'] == 0 and dstat['leaves'] == expected, 'dual nesting')
            demand(flag or dstat['gaps'] >= 1 and dstat['discovery_trials'] >= 1,
                   'expected provisional gaps')
            demand(audit(tree, 11, nested, 0)[0] == expected, 'wrong nested result')
            emit(case='dual_nested', first=heavy_first, shortcut=flag, words=2048, **dstat)

    # The continuation fires on exactly four words. The low-error version
    # must preserve them all even when there are billions of words.
    for width in (8, 31):
        n = width+3
        def rare(x):
            return int((x & 7).bit_count() >= 2 and x >> 3 == (1 << width)-1)
        for eps in [Fraction(1, 100), Fraction(1, 2 << n)]:
            info = {}
            tree = mt.learn(n, width+6, eps, rare, info)
            total = 0
            for tested, ones, b in leaves(tree):
                if b == 1:
                    demand(rare(ones), 'false positive')
                    total += 1 << (n-tested.bit_count())
            err = Fraction(4-total, 1 << n)
            demand(str(err) == info['error'] and err <= eps, 'rare mass')
            if eps < Fraction(1, 1 << n):
                demand(info['max_pins'] == width and not err, 'missing subcube pins')
            emit(case='rare', width=width, numerator=4-total, denominator=1 << n,
                 epsilon=str(eps), leaves=info['leaves'], queries=info['queries'],
                 pins=info['max_pins'])


if __name__ == '__main__':
    controls()
