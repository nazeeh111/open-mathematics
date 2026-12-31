"""Exhaustive tests for grouped high calls. No randomized sampling."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import islice, product

import alternatives as alt
import guards
import sandwich as sn
import slot_search as ss
from trees import bits, demand
from verify import functions, minimum
from verify_gates import direct_primes
from verify_guards import audit
from verify_pair_votes import emit


def resolutions(groups, n):
    """All low assignments. Confirm all and only enabled groups survive."""
    high = sn.union(groups)
    rows = tuple(g | p for g, opts in groups.items() for p in opts)
    maximum = largest = 0
    for x in range(1 << n):
        one = zero = 0
        events = []

        def scan(p):
            nonlocal zero, one
            demand(not p & high, 'early high request')
            for i in bits(p):
                if i & x:
                    one |= i
                else:
                    zero |= i
                    return False
            return True

        actual = alt.finish(rows, high, lambda: (zero, one), scan, events)
        wanted = {g for g in groups if any(x & p == p for p in groups[g])}
        demand(len(set(actual)) == len(actual) and set(actual) == wanted, 'lost group')
        demand(len(events) <= max(map(len, groups.values())), 'too many rounds')
        maximum = max(maximum, len(events))
        largest = max(largest, (one | zero).bit_count())
    return maximum, largest


def coefficient(rows):
    """Top multilinear coefficient by alternating truth-table values."""
    positions = sn.union(rows)
    total = 0
    x = positions
    while True:
        if any(x & p == p for p in rows):
            total += (-1)**((positions ^ x).bit_count())
        if not x:
            return total
        x = (x-1) & positions


def covers():
    # S1 x, S2 x, S2 y. The first zero can refute both choices for the round.
    d, p = resolutions({4: (1,), 8: (1, 2)}, 2)
    demand((d, p) == (2, 2), 'second round never needed')
    emit(example='failed shared choice', words=4, maximum=d, probes=p)
    # All nonempty antichains on three low slots, including {empty}.
    n = 3
    pool = set()
    for v in functions(n):
        if v:
            table = tuple(v >> x & 1 for x in range(1 << n))
            pool.add(tuple(sorted(direct_primes(table, 1))))
    counts = Counter()
    # Three overlapping high sets. Their private slots are 8,16,32.
    for a, b, c in product(sorted(pool), repeat=3):
        groups = {8 | 64: a, 16 | 64 | 128: b, 32 | 128: c}
        V = alt.minimal(groups)
        kept = {g: [p for p in opts if not p & ~V] for g, opts in groups.items()}
        demand(all(kept.values()), 'initial choice')
        mandatory = [intersection(opts) for opts in kept.values()]
        demand(sn.union(mandatory) == V, 'minimality')
        terms = [g | u for g, opts in kept.items() for u in opts]
        demand(coefficient(terms) == 1, 'full monomial missing')
        rounds, probes = resolutions(groups, n)
        counts.update(covers=1, words=1 << n, positions=V.bit_count(),
                      coefficient_words=1 << sn.union(terms).bit_count())
        counts['rounds'] = max(counts['rounds'], rounds)
        counts['probes'] = max(counts['probes'], probes)
    emit(example='three overlapping groups', **counts)


def intersection(opts):
    mask = opts[0]
    for p in opts:
        mask &= p
    return mask


def private(rows, sel):
    """A slot column has to be exactly the set of rows of that trace."""
    for p in rows:
        trace = p & sel
        if trace and not any(all(bool(i & q) == (q & sel == trace) for q in rows)
                             for i in bits(trace)):
            return False
    return True


def markings():
    counts = Counter()
    for value in functions(4):
        rows = tuple(sorted(direct_primes(tuple(value >> x & 1 for x in range(16)), 1)))
        mask = sn.union(rows)
        if not mask:
            continue
        slots = tuple(bits(mask))
        degree = max(sum(bool(p & i) for p in rows) for i in slots)
        step = degree.bit_length()
        valid = []
        for sel in range(mask+1):
            if sel & ~mask:
                continue
            ok = private(rows, sel)
            demand(alt.anchored(rows, sel) == ok, 'private slot test')
            if ok:
                valid.append(sel)
        columns = {i: sum(1 << j for j, p in enumerate(rows) if i & p) for i in slots}
        for forced in range(mask+1):
            if forced & ~mask:
                continue
            completed = alt.complete(rows, columns, forced)
            feasible = any(not forced & ~m for m in valid)
            demand((completed is not None) == feasible, 'cover feasibility')
            if feasible:
                demand(completed in valid and not forced & ~completed, 'lost a forced slot')
            counts['thresholds'] += 1
        for values in product((0, 1, 2, 5), repeat=len(slots)):
            prices = {i: v for i, v in zip(slots, values) if v}
            bound, choice = alt.mark(rows, prices, degree)

            def bill(sel):
                return max([step]+[v + (0 if i & sel else step) for i, v in prices.items()])

            demand(choice in valid and bill(choice) == bound == min(map(bill, valid)),
                   'minimum index')
            counts.update(instances=1, subsets=len(valid))
            if any(sum(bool(p & i) for p in rows) > 1 for i in bits(choice)):
                counts['repeated'] += 1
            counts['helpers'] += bool(choice & ~sum(prices))
        counts['functions'] += 1
    emit(**counts)


def shared():
    # Force two overlapping high slots. Three marked chain helpers
    # uniquely witness the respective terms bX, zXY and cY.
    rows = (1 | 8, 2 | 8 | 64, 4 | 64)
    bound, chosen = alt.mark(rows, {8: 3, 64: 3}, 2)
    demand(bound == 3 and chosen == 79, 'missing chain helpers')
    for dual in (False, True):
        slots = {i: ss.direct(((i, None),)) for i in (1, 2, 4)}
        for i in (8, 64):
            slots[i] = guards.explicit(
                lambda read, j=i: int(sum(read(k, 0) for k in (j, 2*j, 4*j)) >= 2),
                3, Counter())

        def f(x):
            u = 511 ^ x if dual else x
            a = (u & 56).bit_count() >= 2
            b = (u & 448).bit_count() >= 2
            return int(bool((a and u & 1) or (a and b and u & 2) or (b and u & 4)) != dual)

        task = guards.strategy(rows, slots, chosen, 1-int(dual), 0, resolver=alt.finish)
        plan = guards.explicit(task, 9, Counter())
        data = Counter()
        tree = guards.write(plan, 511, 9, data)
        data.update(cutoff=9, horizon=9)
        data['error'] = '0'
        demand(audit(tree, 9, f, data, 0) == 0, 'shared children')
        emit(dual=dual, example='three private helpers', inputs=512, depth=data['depth'],
             leaves=data['leaves'], fee=plan.fee)


def choices():
    """Require a winning strategy on an actual membership-query run.

    X and Y are edge detectors on disjoint paths of five vertices.
    The outer rows are bX, zXY and cY. The 156-leaf size witness
    comes from the complete initial greedy tree recorded by recover.
    """
    n = 13
    eps = Fraction(15, 32)
    def path(v):
        return (v & 31) & ((v & 31) >> 1)

    def query(word):
        a, y = path(word >> 3), path(word >> 8)
        return int(bool(a and word & 1 or a and y and word & 2 or y and word & 4))

    data, decisions = {}, []
    tree = alt.learn(n, 156, eps, query, data, trace=decisions)
    demand(data['preliminary_success'] and data['preliminary_leaves'] == 156, 'size witness')
    where, support, kind, sign, high, labels, fees = decisions[-1]
    demand((where, support, kind, sign) == (4, 8191, 'rows', 1), 'winning root plan')
    demand(high == 271 and labels == {8: 2, 256: 2} and fees == (14, 22),
           'expected two repeated calls and three helpers')
    wrong = audit(tree, n, query, data, eps)
    stack, paths = [(tree, ())], []
    while stack:
        node, prefix = stack.pop()
        if isinstance(node, int):
            paths.append(prefix)
            continue
        for child in (node.high, node.low):
            stack.append((child, prefix+(node.bit,)))
    used = sn.union(i for prefix in paths for i in prefix)
    demand(used & 248 and used & 7936, 'emitted tree never enters one child')
    demand(wrong == 2455 and len(paths) == data['leaves'], 'actual predictions')
    emit(example='winner from queries', n=n, bound=156, tolerance=str(eps),
         calls=data['queries'], depth=data['depth'], leaves=len(paths), words=1 << n,
         errors=wrong, certified=data['error'], high=high, child_indices=sorted(labels.items()),
         fees=fees, paths=paths)

    # x must occur in the second cover even after it has returned one.
    # Two alternatives in the second group use xy or z.
    events = []
    one = zero = 0
    def scan(row):
        nonlocal one, zero
        for i in bits(row):
            if i & 3:
                one |= i
            else:
                zero |= i
                return False
        return True
    enabled = alt.finish((9, 19, 20), 24, lambda: (zero, one), scan, events)
    demand(tuple(enabled) == (8, 16) and events == [('cover', 5), ('cover', 3)],
           'original position disappeared after a known one')
    emit(example='carry known one', masks=[p for _, p in events], enabled=enabled)


def local():
    shared()
    # Two independent majorities with one common and one alternate low bit.
    # A x, B x, B y, no merger of the high calls is possible.
    for dual in (False, True):
        sign = 1-int(dual)
        slots = {i: ss.direct(((i, None),)) for i in (1, 2)}
        for i in (4, 32):
            where = (i, 2*i, 4*i)
            slots[i] = guards.explicit(
                lambda read, w=where: int(sum(read(j, 0) for j in w) >= 2), 3, Counter())

        def f(x):
            u = 255 ^ x if dual else x
            a = (u & 28).bit_count() >= 2
            b = (u & 224).bit_count() >= 2
            return int(bool((a and u & 1) or (b and u & 3)) != dual)

        trace = []
        task = guards.strategy((5, 33, 34), slots, 36, sign, 1024,
                               trace=trace, resolver=alt.finish)
        plan = guards.explicit(task, 8, Counter())
        demand({p for _, p in trace} == {1, 2}, 'round coverage')
        data = Counter()
        tree = guards.write(plan, 255, 8, data)
        data.update(cutoff=8, horizon=8)
        data['error'] = '0'
        demand(audit(tree, 8, f, data, 0) == 0, 'forced repeated calls')
        emit(dual=dual, inputs=256, depth=data['depth'], leaves=data['leaves'],
             fee=plan.fee)


def tables(n, start, stop):
    summary = Counter()
    for j, value in enumerate(islice(functions(n), start, stop), start):
        table = tuple(value >> x & 1 for x in range(1 << n))
        size, _ = minimum(table)
        for eps in (Fraction(1, 2 << n), Fraction(1, 8)):
            calls = 0

            def query(x):
                nonlocal calls
                demand(0 <= x < 1 << n, 'outside cube')
                calls += 1
                return table[x]

            info = {}
            try:
                tree = alt.learn(n, size, eps, query, info)
                demand(calls == info['queries'], 'query count')
                errors = audit(tree, n, table.__getitem__, info, eps)
            except Exception as e:
                raise ValueError((n, j, value, str(eps))) from e
            summary.update(trees=1, calls=calls, words=1 << n, errors=errors,
                           leaves=info['leaves'], repeated=info.get('repeated', 0))
        summary['functions'] += 1
    emit(n=n, start=start, **summary)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('covers', 'markings', 'local', 'choices', 'tables'))
    parser.add_argument('--dimension', type=int, choices=range(6))
    parser.add_argument('--stop', type=int)
    parser.add_argument('--start', type=int, default=0)
    args = parser.parse_args()
    if args.mode == 'tables':
        for dimension in (range(6) if args.dimension is None else [args.dimension]):
            tables(dimension, args.start, args.stop)
    else:
        {'covers': covers, 'markings': markings, 'local': local, 'choices': choices}[args.mode]()
