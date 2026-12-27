"""Independent verification of discounted histories and hidden levels."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import islice, product
from json import dumps
from unittest.mock import patch

import histories as sc
import slot_search as ss
from trees import bits, ceil_log, demand, leaves, predict, summary
from verify import functions, minimum
from verify_partial_gates import entry


def sweep(n, start, stop, cap):
    out = Counter(n=n, cap=cap)
    for j, raw in enumerate(islice(functions(n), start, stop), start):
        try:
            table, pair = entry(n, raw)
            s = minimum(table)[0]
            calls = set()

            def ask(x):
                demand(0 <= x < len(table) and x not in calls, 'oracle')
                calls.add(x)
                return table[x]

            first, second = {}, {}
            got = sc.recover(n, s, ask, first, cap=cap)
            demand(got == pair and first['queries'] == len(calls), 'exact recovery')
            h = sc.compile_lists(got, s, Fraction(1, 4), second, cap=cap)
            demand(second['fee'] <= 9*sc.top_scale(1, cap)*ceil_log(s), 'fee')
            demand(summary(h) == (second['leaves'], second['depth']), 'occurrences')
            demand(all(predict(h, x) == y for x, y in enumerate(table)), 'prediction')
            out.update(functions=1, inputs=len(table), **first)
            out.update(second)
            out['max_passes'] = max(out['max_passes'], first.get('passes', 0))
        except Exception as exc:
            raise ValueError(n, j, raw, cap) from exc
    print(dumps(out, sort_keys=True), flush=True)


def priced(n):
    out = Counter(n=n)
    edges = [x for x in range(1, 1 << n) if x.bit_count() <= 3]
    families = tuple(tuple(e for j, e in enumerate(edges) if q >> j & 1)
                     for q in range(1, 1 << len(edges)))
    worst = Fraction()
    for w in product((1, 4, 9), repeat=n):
        weights = {1 << k: v for k, v in enumerate(w)}
        costs = {x: sum(weights[i] for i in bits(x)) for x in range(1 << n)}
        order = sorted(costs, key=costs.get)
        for family in families:
            chosen = sc.select_hits(family, weights)
            best = next(t for t in order if all(e & t for e in family))
            demand(all(e & chosen for e in family), 'unhit support')
            demand(costs[chosen] <= max(e.bit_count() for e in family)*costs[best],
                   'excess weight')
            if costs[chosen]*worst.denominator > costs[best]*worst.numerator:
                worst = Fraction(costs[chosen], costs[best])
                witness = (w, family, chosen, best)
            out['trials'] += 1
    print(dumps(dict(out, worst=str(worst), witness=witness), sort_keys=True), flush=True)


def exhaustive(n):
    out = Counter(n=n)
    full = (1 << n)-1
    for raw in functions(n):
        table, pair = entry(n, raw)
        active = sc.sn.union(pair[1])
        if active != full:
            continue
        for cap in (2, 3):
            good = {}
            for c in range(full+1):
                cells = {}
                for a in range(full+1):
                    if a & ~c:
                        continue
                    words = [v for v in range(full+1) if v & c == a]
                    cells[a] = sum(i for i in bits(full ^ c)
                                   if any(table[v] != table[v ^ i] for v in words))
                if all(s.bit_count() <= cap for s in cells.values()):
                    good[c] = cells
            for low in range(full+1):
                want = min((c.bit_count() for c in good if not c & ~low), default=n+1)
                for budget in {max(0, want-1), min(want, n)}:
                    got = sc.select(pair, low, budget, cap, out)
                    demand((got is None) == (want > budget), 'budget')
                    if got is not None:
                        c, cells = got
                        demand(not c & ~low and c.bit_count() <= budget and
                               cells == good[c], 'support')
                    out.update(trials=1, infeasible=int(got is None))
        out['functions'] += 1
    print(dumps(out, sort_keys=True), flush=True)


def run(name, n, s, f, eps=Fraction(1, 4), cap=3, levels=1, quiet=False):
    """Independent call-stack observer for the selected programs."""
    seen, stats, labels, used = set(), {}, {}, set()
    write, schedule, histories = sc.write, sc.schedule, sc.histories
    masks = {}

    def trace(pair, picked, cells, high, programs, *args):
        keep = histories(pair, picked, cells, high, programs, *args)
        if keep is not None:
            masks[keep] = (high, picked)
        return keep

    def record(pair, parts, children, keep, *args):
        program = schedule(pair, parts, children, keep, *args)
        if program is not None and keep in masks:
            high, picked = masks[keep]
            labels[program] = (high, picked, {p: i & -i for p, i in zip(children, parts)})
        return program

    def emit(root, active, depth, data):
        h = write(root, active, depth, data)
        cuts = high_calls = control_calls = interrupted = 0
        for mask, x, y in leaves(h):
            steps, op, stack = 0, root.root, []
            errors, source = 0, root
            used.add(root)
            while True:
                demand(4*errors <= root.fee+steps.bit_count(), 'prefix charge')
                if isinstance(op, int):
                    if not stack:
                        demand(steps == mask and op == y, 'label')
                        break
                    call, source = stack.pop()
                    op = call.right if op else call.left
                elif steps.bit_count() == depth:
                    cuts += 1
                    interrupted += bool(stack)
                    demand(not y and steps == mask, 'cutoff')
                    break
                elif isinstance(op.source, ss.Plan):
                    if source in labels:
                        high, picked, names = labels[source]
                        i = names[op.source]
                        high_calls += bool(i & high)
                        control_calls += bool(i & picked)
                    stack.append((op, source))
                    used.add(op.source)
                    source = op.source
                    op = source.root
                else:
                    demand(op.source & mask and not op.source & steps, 'unpaid test')
                    steps |= op.source
                    errors += bool(op.source & x) != op.guess
                    op = op.right if op.source & x else op.left
        demand(data['cutoffs'] == cuts, 'cutoff count')
        data.update(interrupted=interrupted, selected=sum(p in labels for p in used),
                    selected_high=sum(bool(labels[p][0]) for p in used if p in labels),
                    high_on_paths=high_calls, whole_controls_on_paths=control_calls)
        return h

    def query(x):
        demand(0 <= x < 1 << n and x not in seen, 'membership')
        seen.add(x)
        return int(f(x))

    with patch.object(sc, 'schedule', record), patch.object(sc, 'write', emit), \
            patch.object(sc, 'histories', trace):
        tree = sc.learn(n, s, eps, query, stats, cap=cap, levels=levels)
    demand(stats['queries'] == len(seen), 'query count')
    demand(summary(tree) == (stats['leaves'], stats['depth']), 'occurrences')
    loose = 0
    for mask, low, y in leaves(tree):
        if not f(low) == f(low | (((1 << n)-1) ^ mask)) == y:
            demand(y == 0 and mask.bit_count() == stats['cutoff'], 'wrong label')
            loose += 1
    mass = Fraction(stats['cutoffs'], 1 << stats['cutoff'])
    demand(loose <= stats['cutoffs'] and mass <= eps, 'cutoff mass')
    if n <= 18:
        errors = sum(predict(tree, x) != f(x) for x in range(1 << n))
        demand(Fraction(errors, 1 << n) <= mass, 'uniform error')
        stats['errors'] = errors
    stats.update(case=name, n=n, size=s, cap=cap, levels=levels,
                 epsilon=str(eps), cutoff_mass=str(mass))
    if not quiet:
        print(dumps(stats, sort_keys=True), flush=True)
    return stats


def nested(k, second=False):
    def f(x):
        z = (x & 7).bit_count() >= 2
        for j in range(k):
            block = (x >> (3+4*j)) & 15
            a, b, u, v = (bool(block & i) for i in (1, 2, 4, 8))
            if a == b:
                z = a
            elif a:
                z = (z and u) or v
            elif second:
                z = (z and v) or u
            else:
                z = u and v
        return z
    return f


def examples():
    for k in (1, 2, 4):
        result = run('nested_'+str(k), 3+4*k, 6+7*k, nested(k))
        demand(result['selected_high'] >= k-1 and result['leaves'] == 6+7*k and
               result['compile_budget'] <= 2, 'successive calls')
    run('both', 11, 42, nested(2, True))
    # Replace one control by an OR of two ANDs.
    f = nested(1)

    def whole(x):
        a = (x & 3) == 3 or (x & 12) == 12
        return f(((x >> 4) & 7) | (int(a) << 3) | ((x >> 3) & 112))
    demand(run('whole', 10, 7*13, whole)['whole_controls_on_paths'], 'whole control')

    def weak(x):
        return (x & 3) == 3 and (x >> 2).bit_count() >= 2
    demand(run('weak', 5, 13, weak)['weak_blocks'], 'weak union')

    def mixed(x):
        def five(z):
            return ((z & 7).bit_count() >= 2) + (z & 24).bit_count() >= 2
        return five(x)+five(x >> 5)+five(x >> 10) >= 2
    for h in (1, 2):
        ans = run('three_children', 15, 14**3, mixed, levels=h)
        if h == 2:
            demand(ans['compile_level'] == 2 and not ans['compile_budget'], 'level change')

    # Both marked 5-bit children can remain simultaneously live.
    def pair(x):
        def five(z):
            return ((z & 7).bit_count() >= 2)+(z & 24).bit_count() >= 2
        return five(x)+five(x >> 5)+(x >> 10) >= 2
    # The third input of this gate is a literal, leaving AND or OR
    # of the high pair under its two settings.
    ans = run('high_pair', 11, 2*14**2, pair)
    demand(ans['selected_high'] and ans['max_high'] == 2 and
           not ans['compile_budget'], 'simultaneous high requests')

    def degree_zero(x):
        return 2*(x & 1)+(x >> 1).bit_count() >= 3
    ans = run('degree_zero', 4, 10, degree_zero, cap=4)
    demand(ans['selected'] and ans['compile_budget'] == 0, 'zero coefficient')


def rare():
    n = 39

    def f(x):
        return (x & 7).bit_count() >= 2 and x >> 3 == (1 << (n-3))-1
    cut = run('rare', n, n+3, f, Fraction(1, 2))
    demand(cut['cutoffs'] == 1 and cut['cutoff'] == 32, 'tail')
    interrupted = run('interrupted', n+1, n+4, lambda x: bool(x >> n) or f(x),
                      Fraction(1, 2))
    demand(interrupted['interrupted'] > 0, 'interrupted call')
    exact = run('rare_exact', n, n+3, f, Fraction(1, 1 << (n+1)))
    demand(not exact['cutoffs'], 'unexpected exact error')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--examples', action='store_true')
    mode.add_argument('--rare', action='store_true')
    mode.add_argument('--weights', action='store_true')
    mode.add_argument('--select', action='store_true')
    p.add_argument('--only', type=int)
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    a = p.parse_args()
    if a.examples:
        examples()
    elif a.rare:
        rare()
    elif a.weights:
        priced(a.only or 4)
    elif a.select:
        exhaustive(a.only or 4)
    else:
        for arity in ([a.only] if a.only is not None else range(6)):
            sweep(arity, a.start, a.stop, 3)
