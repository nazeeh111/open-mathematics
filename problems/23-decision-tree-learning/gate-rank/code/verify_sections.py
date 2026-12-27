"""Independent checks of the two-list learner with hidden control inputs."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import islice
from json import dumps
from unittest.mock import patch

import sections as sc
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
            demand(second['fee'] <= 9*sc.scale(cap)*ceil_log(s), 'fee')
            demand(summary(h) == (second['leaves'], second['depth']), 'occurrences')
            demand(all(predict(h, x) == y for x, y in enumerate(table)), 'prediction')
            out.update(functions=1, inputs=len(table), **first)
            out.update(second)
            out['max_passes'] = max(out['max_passes'], first.get('passes', 0))
        except Exception as exc:
            raise ValueError(n, j, raw, cap) from exc
    print(dumps(out, sort_keys=True), flush=True)


def direct(table, chosen, cap):
    """Test every section using all pairs of neighboring words."""
    cells = {}
    for a in range(len(table)):
        if a & ~chosen:
            continue
        words = [x for x in range(len(table)) if x & chosen == a]
        support = 0
        for x in words:
            for i in bits((len(table)-1) ^ chosen):
                if table[x] != table[x ^ i]:
                    support |= i
        if support.bit_count() > cap:
            return None
        if support and not (all(table[x] == bool(x & support) for x in words) or
                            all(table[x] == (x & support == support) for x in words)):
            return None
        cells[a] = support
    return cells


def weights(n, start, stop):
    out = Counter(n=n)
    for raw in islice(functions(n), start, stop):
        table, _ = entry(n, raw)
        for cap in (1, 2, 3):
            sets = {x: direct(table, x, cap) for x in range(len(table))}
            good = [c for c, cells in sets.items() if cells is not None]
            for mask in range(len(table)):
                bad, got = sc.obstruction(table.__getitem__, len(table)-1, mask, cap)
                demand(got == sets[mask], 'section support')
                if got is None:
                    demand(bad and not mask & bad and bad.bit_count() <= 2*cap+1,
                           'obstruction size')
                    demand(all(c & bad for c in good if c & mask == mask), 'missed witness')
                    out['obstructions'] += 1
                else:
                    want = {x for x in range(len(table)) if (x & ~mask).bit_count() < 2*cap
                            and any(not x & ~(mask | a | b)
                                    for a in got.values() for b in got.values())}
                    demand(sc.allowed(mask, got, cap) == want, 'allowed sets')
                    out['families'] += 1
            for w in ((1,)*n, tuple(range(1, n+1)), tuple(range(n, 0, -1))):
                costs = {1 << k: price for k, price in enumerate(w)}

                def weight(mask):
                    return sum(costs[i] for i in bits(mask))

                best = min(map(weight, good))
                for limit in range(max(0, best-1), best+2):
                    ans = sc.controls_for(table.__getitem__, costs, limit, cap, out)
                    demand((ans is None) == (limit < best), 'budget decision')
                    if ans is not None:
                        picked, cells = ans
                        demand(picked in good and weight(picked) <= limit, 'unpaid control')
                        demand(cells == sets[picked], 'support')
                    out.update(trials=1, infeasible=int(ans is None))
        out['functions'] += 1
    print(dumps(out, sort_keys=True), flush=True)


def run(name, n, s, f, eps=Fraction(1, 4), cap=2, previous=False):
    """Replay each emitted leaf through the chosen program, including interruptions."""
    seen, candidates, stats = set(), {}, {}
    build, write = sc.section_plan, ss.write

    def record(pair, area, outer, parts, *args, **options):
        with patch.object(ss, 'schedule', wraps=ss.schedule) as calls:
            program = build(pair, area, outer, parts, *args, **options)
        if program is not None:
            inputs = calls.call_args.args[1]
            candidates[program] = (len(inputs) > len(parts), options.get('mixed', False),
                                   options.get('sign') is not None)
        return program

    def emit(root, active, depth, data):
        h = write(root, active, depth, data)
        used = {root}
        cuts = 0
        for mask, x, y in leaves(h):
            steps, op, stack = 0, root.root, []
            while True:
                if isinstance(op, int):
                    if not stack:
                        demand(steps == mask and op == y, 'label')
                        break
                    call = stack.pop()
                    op = call.right if op else call.left
                elif steps.bit_count() == depth:
                    cuts += 1
                    demand(not y and steps == mask, 'cutoff')
                    break
                elif isinstance(op.source, ss.Plan):
                    stack.append(op)
                    used.add(op.source)
                    op = op.source.root
                else:
                    demand(op.source & mask and not op.source & steps, 'unpaid test')
                    steps |= op.source
                    op = op.right if op.source & x else op.left
        demand(data['cutoffs'] == cuts, 'cutoff count')
        data['executed_sections'] = sum(p in candidates for p in used)
        data['executed_refinements'] = sum(candidates[p][0] for p in used if p in candidates)
        data['executed_mixed'] = sum(candidates[p][1] for p in used if p in candidates)
        data['executed_one_sign'] = sum(candidates[p][2] for p in used if p in candidates)
        return h

    def query(x):
        demand(0 <= x < 1 << n and x not in seen, 'membership')
        seen.add(x)
        return int(f(x))

    with patch.object(sc, 'section_plan', record), patch.object(ss, 'write', emit):
        h = ss.learn(n, s, eps, query, stats) if previous else sc.learn(
            n, s, eps, query, stats, cap=cap)
    demand(stats['queries'] == len(seen), 'query count')
    demand(summary(h) == (stats['leaves'], stats['depth']), 'occurrences')
    # Monotonicity verifies even leaves covering too many words to enumerate.
    loose = 0
    for mask, low, y in leaves(h):
        if not f(low) == f(low | (((1 << n)-1) ^ mask)) == y:
            demand(y == 0 and mask.bit_count() == stats['cutoff'], 'wrong label')
            loose += 1
    mass = Fraction(stats['cutoffs'], 1 << stats['cutoff'])
    demand(loose <= stats['cutoffs'] and mass <= eps, 'mass')
    if n <= 18:
        errors = sum(predict(h, x) != f(x) for x in range(1 << n))
        demand(Fraction(errors, 1 << n) <= mass, 'uniform error')
        stats['errors'] = errors
    stats.update(case=name, n=n, size=s, cap=cap if not previous else 'cover',
                 epsilon=str(eps), cutoff_mass=str(mass))
    print(dumps(stats, sort_keys=True), flush=True)
    return stats


def single():
    def wide(x):
        c = x & 15
        if c.bit_count() != 2:
            return c.bit_count() > 2
        j = (3, 5, 6, 9, 10, 12).index(c)
        return all(x >> (4+(j+i) % 6) & 1 for i in range(4))

    for sign in (0, 1):
        f = wide if sign == 0 else lambda x: not wide(1023 ^ x)
        result = run('one_sign_'+str(sign), 10, 40, f)
        demand(result['executed_one_sign'] > 0, 'expected long section')


def examples():
    def paired(x):
        b = x & 15
        if b.bit_count() != 2:
            return b.bit_count() > 2
        k = (3, 5, 6, 9, 10, 12).index(b)
        pair = (x >> (4+2*min(k, 5-k))) & 3
        return pair == 3 if b & 1 else pair != 0

    old = run('paired', 10, 28, paired, previous=True)
    new = run('paired', 10, 28, paired)
    demand(new['recovery_width'] < old['recovery_width'] and
           new['compile_width'] < old['compile_width'], 'expected separation')
    demand(new['executed_sections'] == 1 and new['max_section'] == 2, 'paired section')

    def refined(x):
        b = ((x & 7).bit_count() >= 2) + ((x >> 2) & ~1)
        return paired(b)

    demand(run('refined', 12, 6*8*3, refined)['executed_refinements'] == 1, 'refinement')

    def nested(x):
        y = (x & 7).bit_count() >= 2
        for k in range(5):
            z = (x >> (3+4*k)) & 15
            a, b = z & 1, z & 2
            if a and b:
                y = True
            elif a:
                y = y and bool(z & 4)
            elif b:
                y = bool(z & 12)
            else:
                y = False
        return y

    truncated = run('nested', 23, 6+5*6, nested)
    exact = run('nested_exact', 23, 6+5*6, nested, Fraction(1, 1 << 24))
    demand(truncated['cutoffs'] > 0 and not exact['cutoffs'], 'interrupted expansion')
    demand(truncated['executed_sections'] >= 4 and exact['executed_sections'] >= 5,
           'lost successive sections')

    def rare(x):
        a, b = x & 1, x & 2
        if a and b:
            return True
        if a:
            return x & 4 != 0 and (x >> 3) == (1 << 14)-1
        if b:
            return bool(x & 12)
        return False

    demand(run('rare', 17, 21, rare, Fraction(1, 2))['errors'] == 1, 'rare error')
    fine = run('rare_exact', 17, 21, rare, Fraction(1, 1 << 18))
    demand(not fine['errors'] and not fine['cutoffs'], 'rare exact')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    options = p.add_mutually_exclusive_group()
    options.add_argument('--weights', action='store_true')
    options.add_argument('--examples', action='store_true')
    options.add_argument('--single', action='store_true')
    p.add_argument('--only', type=int)
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--cap', type=int, default=2)
    a = p.parse_args()
    if a.examples:
        examples()
    elif a.single:
        single()
    elif a.weights:
        weights(a.only if a.only is not None else 4, a.start, a.stop)
    else:
        for dim in ([a.only] if a.only is not None else range(6)):
            sweep(dim, a.start, a.stop, a.cap)
