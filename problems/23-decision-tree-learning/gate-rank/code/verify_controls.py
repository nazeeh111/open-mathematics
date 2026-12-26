"""Direct comparison of control sets, decompositions and actual learning.

All truth-table ranges follow verify.functions. The --only sweep can be
split into disjoint [start, stop) portions without a random seed.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, islice
from json import dumps
from math import comb
from unittest.mock import patch

import sandwich as sn
import slot_search as ss
from trees import bits, ceil_log, demand, leaves, predict, summary
from verify import functions, minimum
from verify_partial_gates import costs, entry, module
from verify_slot_search import run


def modules(word, support):
    """Enumerate all modules by sections. Keep those with one cherry."""
    cheap = []
    for group in range(1, support+1):
        if group & ~support or not module(group, word):
            continue
        inner = [u for u in range(group+1) if not u & ~group]
        for x in range(len(word)):
            if x & group:
                continue
            t = tuple(word[x | u] for u in inner)
            if min(t) != max(t):
                if costs(t)[0] == 1:
                    cheap.append(group)
                break
        else:
            raise ValueError('empty module')
    return cheap


def verify_parts(pair, active, word, stats):
    blocks = sn.hierarchy(pair, active)
    parts = ss.chain_partition(pair, blocks)
    valid = modules(word, active)
    opt = {0: 0}
    for area in range(1, active+1):
        if area & ~active:
            continue
        opt[area] = 1+min(opt[area ^ sub] for sub in valid if not sub & ~area)
    for group in blocks:
        got = parts[group]
        demand(len(got) == opt[group], 'minimum chain partition')
        demand(all(p in valid for p in got) and sn.union(got) == sum(got) == group,
               'overlap or invalid part')
        stats.update(groups=1, pieces=len(got),
                     weak_pieces=sum(p not in blocks for p in got))


def sweep(n, start, stop):
    stats = Counter(n=n)
    for j, raw in enumerate(islice(functions(n), start, stop), start):
        try:
            word, pair = entry(n, raw)
            s = minimum(word)[0]
            active = sn.union(pair[1])
            if active:
                verify_parts(pair, active, word, stats)
            calls = set()

            def query(x):
                demand(0 <= x < len(word) and x not in calls, 'oracle')
                calls.add(x)
                return word[x]

            data = {}
            found = ss.recover(n, s, query, data)
            demand(found == pair and data['queries'] == len(calls), 'lists')
            h = ss.compile_lists(found, s, Fraction(1, 4), data)
            demand(data['fee'] <= 18*ceil_log(s), 'fee')
            demand(summary(h) == (data['leaves'], data['depth']), 'occurrences')
            demand(all(word[lo] == word[lo | ((len(word)-1) ^ used)] == ans
                       for used, lo, ans in leaves(h)), 'leaf corners')
            demand(all(predict(h, x) == b for x, b in enumerate(word)), 'prediction')
            stats.update(functions=1, inputs=len(word), **data)
            stats['max_passes'] = max(stats['max_passes'], data.get('passes', 0))
        except Exception as exc:
            raise ValueError(n, j, raw) from exc
    print(dumps(stats, sort_keys=True), flush=True)


def weights():
    stats = Counter()
    for n in range(2, 6):
        pairs = [i+j for i, j in combinations(bits((1 << n)-1), 2)]
        for signature in range(1 << len(pairs)):
            rows = tuple(p for k, p in enumerate(pairs) if signature >> k & 1)
            tests = (rows[::2], rows[1::2])
            covers = [u for u in range(1 << n) if all(u & p for p in rows)]
            for values in ((1,)*n, tuple(range(1, n+1)), tuple(range(n, 0, -1))):
                costs0 = {1 << k: a for k, a in enumerate(values)}

                def cost(u):
                    return sum(costs0[i] for i in bits(u))
                best = min(map(cost, covers))
                for limit in range(max(0, best-1), best+2):
                    got = ss.control_set(tests, costs0, limit)
                    demand((got is None) == (limit < best), 'cover feasibility')
                    if got is not None:
                        demand(got in covers and cost(got) <= limit, 'cover budget')
                        keep = ss.covered_sets((1 << n)-1, got)
                        want = {u for u in range(1 << n) if (u & ~got).bit_count() <= 1}
                        demand(keep == want, 'allowed sets')
                    stats.update(trials=1, infeasible=int(got is None))
            stats['graphs'] += 1
    print(dumps(stats, sort_keys=True), flush=True)


def observe(example, n, f, size, eps):
    """Trace actual calls of the retained plan, independently of trial counters."""
    candidates = {}
    original, write = ss.controlled, ss.write

    def record(pair, area, outer, parts, *args):
        with patch.object(ss, 'schedule', wraps=ss.schedule) as schedule:
            candidate = original(pair, area, outer, parts, *args)
        if candidate is not None:
            actual_parts = schedule.call_args.args[1]
            candidates[candidate] = len(actual_parts) > len(parts)
        return candidate

    def check(program, active, depth, stats):
        tree = write(program, active, depth, stats)
        visited = {program}
        for mask, x, label in leaves(tree):
            op, stack, read = program.root, [], 0
            while True:
                if isinstance(op, int):
                    if not stack:
                        break
                    call = stack.pop()
                    op = call.right if op else call.left
                elif isinstance(op.source, ss.Plan):
                    visited.add(op.source)
                    stack.append(op)
                    op = op.source.root
                else:
                    read |= op.source
                    op = op.right if x & op.source else op.left
            demand(read == mask and op == label, 'program versus exact output leaf')
        stats['executed_covers'] = sum(p in candidates for p in visited)
        stats['executed_refinements'] = sum(candidates.get(p, False) for p in visited)
        return tree

    with patch.object(ss, 'controlled', record), patch.object(ss, 'write', check):
        return run(example, n, f, size, eps, ranked_only=False)


def examples():
    eps = Fraction(1, 4)

    # The highest three positions are simultaneously pivotal at address 00
    # when the selected data bit is zero. Numeric ranking keeps them last.
    def tiny(x):
        a = (x & 1)+((x >> 4) & 2)
        b = ((x >> 1) & 1)+((x >> 5) & 2)
        if not a or not b:
            return False
        if a == 3 or b == 3:
            return True
        d = (7, 2, 3, 4)[2*(a-1)+b-1]
        return bool(x & (1 << d))

    demand(not tiny(3) and all(tiny(3 | i) for i in (32, 64, 128)), 'pivotal triple')
    before = run('last_triple', 8, tiny, 20, eps)
    after = run('last_triple_cover', 8, tiny, 20, eps, ranked_only=False)
    demand(before['recovery_width'] >= comb(8, 3), 'fixed ranking lower bound')
    demand(after['recovery_width'] <= 16 and after['compile_width'] <= 16, 'cover budget')

    # Ten logical inputs. One control is a nonchain module on three
    # variables. This makes the weighted search refine a canonical child.
    def refined(x):
        c = 2*((x >> 3) & 7) + int((x & 7).bit_count() >= 2)
        if c.bit_count() != 2:
            return c.bit_count() > 2
        return bool(x >> (6+(3, 5, 6, 9, 10, 12).index(c)) & 1)

    data = observe('refined', 12, refined, 6*8*2, eps)
    demand(data['largest_arity'] == 10 and data['executed_refinements'] == 1, 'control refinement')

    # Four nested gates, each with two controls and two data positions.
    # Each gate needs two constant leaves plus one copy of each data tree.
    def nested(x):
        current = (x & 7).bit_count() >= 2
        for j in range(4):
            y = x >> (3+5*j)
            other = (y & 7).bit_count() >= 2
            a, b = bool(y & 8), bool(y & 16)
            current = (a and b) or (a and current) or (b and other)
        return current

    data = observe('nested_controls', 23, nested, 6+4*(2+6), eps)
    demand(data['executed_covers'] == 4 and data['cover_separations'] > 0, 'nested covers')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    gr = p.add_mutually_exclusive_group()
    gr.add_argument('--weights', action='store_true')
    gr.add_argument('--examples', action='store_true')
    p.add_argument('--through', type=int, default=4)
    p.add_argument('--only', type=int)
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    a = p.parse_args()
    if a.examples:
        examples()
    elif a.weights:
        weights()
    elif a.only is not None:
        sweep(a.only, a.start, a.stop)
    else:
        for dim in range(a.through+1):
            sweep(dim, 0, None)
