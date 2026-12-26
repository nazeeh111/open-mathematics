"""Replay the slot-search bounds with finite direct checks. Python 3.10+."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, islice, product
from json import dumps
from math import prod

import sandwich as sn
import slot_search as ss
from trees import bits, ceil_log, demand, leaves, predict, summary
from verify import functions, minimum
from verify_partial_gates import costs, entry, module


def direct_price(rows):
    best = Fraction(1)
    for side in rows:
        for k in {p.bit_count() for p in side}:
            group = [p for p in side if p.bit_count() == k]
            value = Fraction()
            for p in group:
                deg = [sum(q & (p ^ i) == p ^ i for q in group) for i in bits(p)]
                value += Fraction(1, max(deg))
            best = max(best, value)
    return -(-best.numerator // best.denominator)


def accessible(prices, b):
    def cost(word):
        return prod(prices[i] for i in bits(word))
    active = sum(prices)
    pool = set()
    for j in range(len(prices)+1):
        level = [sum(v) for v in combinations(bits(active), j)]
        pool.update(sorted(level, key=lambda u: (cost(u), u))[:b])
    out = set()
    for m in pool:
        u = m
        while u in pool and u:
            u = (u-1) & m
        if not u and u in pool:
            out.add(m)
    return out


def all_sets():
    out = Counter()
    for m in range(1, 7):
        for costs0 in product((1, 2, 4), repeat=m):
            weights = {1 << (2*i): v for i, v in enumerate(costs0)}
            for b in (1, 2, 3, 4, 7, 8, 16, 23):
                want = accessible(weights, b)
                got = ss.supports(weights, b)
                demand(got == want, 'subset enumeration mismatch')
                demand(len(got) <= (m+1)*b, 'budget overrun')
                demand(all(1 << q.bit_count() <= len(got) for q in got), 'closure')
                out.update(tables=1, sets=len(got))
    print(dumps(out, sort_keys=True), flush=True)


def full_checks(n, raw, out):
    word, pair = entry(n, raw)
    s = minimum(word)[0]
    past = set()

    def query(x):
        demand(0 <= x < len(word) and x not in past, 'query range or duplication')
        past.add(x)
        return word[x]

    data = {}
    found = ss.recover(n, s, query, data, ranked_only=True)
    demand(pair == found and len(past) == data['queries'], 'exact discovery')
    h = ss.compile_lists(found, s, Fraction(1, 4), data, ranked_only=True)
    demand(summary(h) == (data['leaves'], data['depth']), 'output occurrences')
    demand(all(predict(h, x) == y for x, y in enumerate(word)), 'wrong leaf')
    out.update(functions=1, inputs=len(word), **data)
    out['max_passes'] = max(out['max_passes'], data.get('passes', 0))
    out['max_table'] = max(out['max_table'], data.get('largest_family', 0))
    active = sn.union(pair[1])
    if not active:
        return
    w = ss.price(pair)
    demand(w == direct_price(pair) and w <= costs(word)[0], 'price bound')
    for mod in range(1, active+1):
        if mod & ~active or not module(mod, word):
            continue
        inner = sn.inside(pair, mod)
        inc = ss.price(inner)
        demand(inc == direct_price(inner) and inc <= w, 'module price')
        out['modules'] += 1
        out['nontrivial'] += int(mod != active and mod.bit_count() > 1)


def sweep(n, start, stop):
    out = Counter(n=n)
    for j, raw in enumerate(islice(functions(n), start, stop), start):
        try:
            full_checks(n, raw, out)
        except Exception as e:
            raise ValueError(n, j, raw) from e
    print(dumps(out, sort_keys=True), flush=True)


def min_product(table, weights):
    if 0 not in table or 1 not in table:
        return 1
    values = []
    for k, w in enumerate(weights):
        nxt = weights[:k]+weights[k+1:]
        a = min_product(tuple(t for x, t in enumerate(table) if not x >> k & 1), nxt)
        b = min_product(tuple(t for x, t in enumerate(table) if x >> k & 1), nxt)
        values.append(w*max(a, b))
    return min(values)


def partial():
    # Label 2 means unconstrained. No monotonicity of the logical relation
    # is assumed. Compare the exact optimization problems directly.
    out = Counter()
    for lengths in ((3, 3), (3, 1, 1)):
        blocks = [((1 << r)-1) << sum(lengths[:k]) for k, r in enumerate(lengths)]
        weights = tuple(costs(tuple(int(x.bit_count() > r//2)
                              for x in range(1 << r)))[0] for r in lengths)
        image = [sum(1 << k for k, m in enumerate(blocks)
                     if 2*(x & m).bit_count() > m.bit_count()) for x in range(1 << sum(lengths))]
        for lab in product(range(3), repeat=1 << len(lengths)):
            if 0 not in lab or 1 not in lab:
                continue
            raw = costs(tuple(lab[y] for y in image))[0]
            logical = min_product(lab, weights)
            demand(logical <= raw, 'separator comparison')
            out.update(tables=1, strict=int(logical < raw),
                       holes=int(2 in lab), cherry_sum=raw, price_sum=logical)
    print(dumps(out, sort_keys=True), flush=True)


def run(case, n, f, size, eps, pivots=(), *, ranked_only=True):
    calls = set()

    def ask(x):
        demand(0 <= x < (1 << n) and x not in calls, 'oracle')
        calls.add(x)
        return int(f(x))

    info = {}
    tree = ss.learn(n, size, eps, ask, info, ranked_only=ranked_only)
    demand(info['queries'] == len(calls), 'query accounting')
    frontier = Fraction()
    volume = Fraction()
    reached = set()
    for tested, ones, b in leaves(tree):
        top = ones | (((1 << n)-1) ^ tested)
        d = tested.bit_count()
        volume += Fraction(1, 1 << d)
        if not f(ones) == f(top) == b:
            demand(d == info['cutoff'] and b == 0, 'bad early label')
            frontier += Fraction(1, 1 << d)
        for x in pivots:
            if x & tested == ones:
                demand(d == info['cutoff'] and b == 0 and f(x) == 1,
                       'nested request did not meet the cutoff')
                demand(tested & ~15 and (tested >> 4).bit_count() < 13,
                       'expected a proper prefix of the conjunction')
                reached.add(x)
    demand(reached == set(pivots), 'missing deep path')
    demand(volume == 1 and frontier <= eps, 'leaf measure')
    demand(info['fee'] <= (9 if ranked_only else 18)*ceil_log(size), 'bad fee')
    if n <= 17:
        errors = sum(predict(tree, x) != f(x) for x in range(1 << n))
        demand(Fraction(errors, 1 << n) <= frontier, 'uniform error')
        info['errors'] = errors
    else:
        info['corner_mass'] = str(frontier)
    info.update(case=case, n=n, size=size, epsilon=str(eps))
    print(dumps(info, sort_keys=True), flush=True)
    return info


def fixtures():
    eps = Fraction(1, 4)
    # The subset budget ensuring discovery does not prove the presence of
    # every affordable set. Compilation uses a separate series of trials.
    edge = (3, 5, 12, 17, 34)
    gate = lambda x: any(x & p == p for p in edge)
    data = run('omitted', 6, gate, 11, eps)
    F = ss.supports({i: 1 for i in bits(63)}, data['recovery_width'])
    demand(len(F) == 49 and {m for m in range(64) if m.bit_count() == 3 and m not in F}
           == {49, 50, 52, 56}, 'omission example')

    # Two rows of two controls. A full row and no empty row force 1.
    # Exactly one per row chooses a single three-bit majority.
    def transversals(x):
        a, b = (x >> 12) & 3, (x >> 14) & 3
        if a == 0 or b == 0:
            return False
        if a == 3 or b == 3:
            return True
        k = 2*(a-1)+(b-1)
        return ((x >> (3*k)) & 7).bit_count() >= 2

    data = run('transversals', 16, transversals, 36, eps)
    demand(data['largest_arity'] == 8 and data['failed_splits'] > 0, 'selector trial')

    def nested(x):
        a = (x & 7).bit_count() >= 2
        b = bool(x & 8) and bool(x & 16 or x & 32)
        c = (x & 448).bit_count() >= 2
        h = (a+b+c >= 2)
        return ((h and x & 512) or (x & 1024 and (h or x & 512))) != 0

    run('mixed', 13, nested, 1 << 11, eps)

    # The branch x!=y, a!=b needs the entire conjunction. Confirm that
    # truncation may interrupt execution *inside* a nonchain child request.
    def interrupted(x):
        inner = (x & 12).bit_count() + int(x >> 4 == (1 << 13)-1) >= 2
        return (x & 3).bit_count() + inner >= 2

    pivots = tuple(((1 << 17)-16) | i | j for i in (1, 2) for j in (4, 8))
    data = run('interrupted', 17, interrupted, 62, Fraction(1, 2), pivots)
    demand(0 < data['cutoffs'] and data['depth'] <= 12, 'nested horizon')
    # One large nonchain slot. Its enabling condition is a single subcube.
    run('pinned', 7, lambda x: ((x & 31).bit_count() >= 3 and bool(x & 32))
        or bool(x & 64), 42, eps)
    # A positive answer has mass 2^-1201. Check every occurrence without
    # enumerating the cube or relying on recursion limits.
    n = 1201
    data = run('rare', n, lambda x: x.bit_count() == n, n+1, Fraction(1, 32))
    demand(data['cutoffs'] == 1 and data['leaves'] == 19, 'rare path')
    data = run('long', n, lambda x: x.bit_count() == n, n+1, Fraction(1, 1 << (n+1)))
    demand(data['cutoffs'] == 0 and data['leaves'] == n+1, 'long path')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    choices = p.add_mutually_exclusive_group()
    choices.add_argument('--fixtures', action='store_true')
    choices.add_argument('--tables', action='store_true')
    choices.add_argument('--partial', action='store_true')
    p.add_argument('--through', type=int, default=4)
    p.add_argument('--only', type=int)
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    a = p.parse_args()
    if a.fixtures:
        fixtures()
    elif a.tables:
        all_sets()
    elif a.partial:
        partial()
    elif a.only is not None:
        sweep(a.only, a.start, a.stop)
    else:
        for dim in range(a.through+1):
            sweep(dim, 0, None)
