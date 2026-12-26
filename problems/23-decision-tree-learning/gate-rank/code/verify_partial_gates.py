"""Independent checks of hidden partial gates and their cherry costs."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, islice
from json import dumps

import chain_cover as cc
import partial_gates as pg
import sandwich as sn
from trees import bits, ceil_log, demand, leaves, predict
from verify import functions, minimum
from verify_gates import direct_primes


def check_learner(table, size, eps, **trial):
    n = len(table).bit_length()-1
    seen = set()

    def query(x):
        demand(0 <= x < len(table) and x not in seen, 'membership')
        seen.add(x)
        return table[x]

    info = {}
    h = pg.learn(n, size, eps, query, stats=info, **trial)
    if h is None:
        return None
    errors = sum(y != predict(h, x) for x, y in enumerate(table))
    bad = 0
    for mask, word, b in leaves(h):
        if table[word] != table[word | ((len(table)-1) ^ mask)]:
            demand(info['cap'] == mask.bit_count() and b == 0, 'incorrect terminal')
            bad += 1
        else:
            demand(table[word] == b, 'incorrect pure terminal')
    demand(len(seen) == info['queries'] and bad == info.get('unresolved', 0), 'accounting')
    mass = bad*(len(table) >> info.get('cap', 0))
    demand(errors <= mass <= eps*len(table), 'wrong expansion')
    demand(info['leaves'] <= 1 << info['depth'], 'too many leaves')
    if 'level' in info:
        limit = (64*info['k'])**(2*info['level'])*ceil_log(2*size)
        demand(info['fee'] <= limit and info['cap'] <= n, 'fee bound')
    return dict(mistakes=errors, **info)


def entry(n, raw):
    t = tuple(raw >> i & 1 for i in range(1 << n))
    return t, sn.lists(direct_primes(t, b) for b in (0, 1))


def sweep(n, start, stop):
    out = Counter(n=n)
    for j, raw in enumerate(islice(functions(n), start, stop), start):
        table, pair = entry(n, raw)
        size = minimum(table)[0]
        for eps in (0, Fraction(1, 4)):
            try:
                r = check_learner(table, size, eps)
                demand(r is not None, 'no result')
                out.update(trials=1, words=len(table), **r)
                out['max_depth'] = max(out['max_depth'], r['depth'])
                out['max_height'] = max(out['max_height'], r.get('level', 0))
                demand(sum(r.get(name, 0) for name in ('negatives', 'positives'))
                       <= sum(map(len, pair)), 'excess certificates')
            except Exception as exc:
                raise ValueError(n, j, raw, eps) from exc
    print(dumps(out, sort_keys=True), flush=True)


def module(s, table):
    """Compare every nonconstant section of the given truth table."""
    shifts = [x for x in range(len(table)) if not x & s]
    group = [x for x in range(len(table)) if not x & ~s]
    sections = (tuple(table[a | u] for u in group) for a in shifts)
    return len({t for t in sections if len(set(t)) > 1}) == 1


def verify_blocks(pair, full, table, out):
    known = sn.hierarchy(pair, full)
    low = tuple(int(any(x & p == p for p in pair[1])) for x in range(full+1))
    high = tuple(int(all(x & p for p in pair[0])) for x in range(full+1))
    rect, real = [], []
    for m in range(1, full+1):
        both = module(m, low) and module(m, high)
        demand(both == (sn.missing_mix(pair, m) is None), 'section test')
        if both:
            rect.append(m)
        if module(m, table):
            real.append(m)
    want = {m for m in rect if not any(sn.overlap(m, v) for v in rect)}
    demand(set(known) == want, 'strong modules')
    for v, (kids, complete) in known.items():
        if len(kids) > 2:
            for i in range(2, len(kids)):
                for subset in combinations(kids, i):
                    demand((sum(subset) in rect) == complete, 'type')
    for seed, block in sn.closures(pair, full).items():
        demand(block in rect and not seed & ~block and
               all(seed & ~m or not block & ~m for m in rect), 'least')
    try:
        bound = sn.closures(pair, full, table.__getitem__)
    except sn.Missing as e:
        b, word = e.args
        p = word if b else word ^ full
        demand(table[word] == b and p in direct_primes(table, b) and p not in pair[b],
               'bad enlargement')
        out['learned'] += 1
    else:
        demand(set(real) <= set(rect), 'missed real module')
        for seed, block in bound.items():
            demand(block in rect and not seed & ~block and
                   all(seed & ~m or not block & ~m for m in real), 'enlargement')
    return rect


def signed(pair, full):
    # Unspecified points have value 2.
    return tuple(1 if any(x & p == p for p in pair[1]) else
                 0 if any(not x & p for p in pair[0]) else 2 for x in range(full+1))


@cache
def costs(table):
    """V, U0, U1 directly by restrictions, ignoring unspecified values."""
    if 1 not in table or 0 not in table:
        return (0, int(0 in table), int(1 in table))
    children = []
    for i in bits(len(table)-1):
        u = costs(tuple(y for x, y in enumerate(table) if not i & x))
        v = costs(tuple(y for x, y in enumerate(table) if i & x))
        children.append([a+b for a, b in zip(u, v)])
    cherries = max(1, min(p[0] for p in children))
    return (cherries, *(min(2*cherries, min(p[j] for p in children)) for j in (1, 2)))


def witnessed(pair):
    return all(any(r & q == i for q in pair[1-b])
               for b in (0, 1) for r in pair[b] for i in bits(r))


def check_partition(pair, full, blocks, out):
    v, *fees = costs(signed(pair, full))
    inner = {block: sn.inside(pair, block) for block in blocks}
    outer = sn.quotient(pair, blocks)
    demand(witnessed(outer), 'outer witness')
    for sub in (outer, *inner.values()):
        demand(witnessed(sub) and all(p & q for p in sub[0] for q in sub[1]), 'failed projection')
    for b in (0, 1):
        for p in outer[b]:
            bill = 1
            for m in blocks:
                if (m & -m) & p:
                    bill *= costs(signed(inner[m], full))[b+1]
            demand(bill <= fees[b], 'term price')
        redundancy, chains = cc.lift(pair, blocks, inner, b)
        demand(len(chains) <= 4*v*redundancy, 'cover price')
        cover = Counter()
        for chain in chains:
            prev = 0
            seen = set()
            for row, core in chain:
                demand(not prev & ~core and not core & ~row and row not in seen,
                       'not nested')
                demand((row ^ core).bit_count() <= 1, 'large gap')
                seen.add(row)
                cover[row] += 1
                prev = core
        demand(all(cover[p] >= redundancy for p in outer[b]), 'uncovered')
    out['partitions'] += 1


def partitions(full, rect):
    if not full:
        yield ()
        return
    i = full & -full
    for m in rect:
        if not m & i or m & ~full:
            continue
        for rest in partitions(full ^ m, rect):
            yield (m,)+rest


def incomplete(n):
    full = (1 << n)-1
    seen = set()
    out = Counter(n=n)
    for raw in functions(n):
        t, rows = entry(n, raw)
        if sn.union(rows[1]) != full:
            continue
        for start in range(1, 1 << len(rows[0])):
            neg = tuple(r for i, r in enumerate(rows[0]) if start >> i & 1)
            if sn.union(neg) != full:
                continue
            for end in range(1, 1 << len(rows[1])):
                pos = tuple(r for i, r in enumerate(rows[1]) if end >> i & 1)
                pair = (neg, pos)
                if sn.union(pos) != full or not witnessed(pair):
                    continue
                out.update(extensions=1, incomplete=int(pair != rows))
                rect = verify_blocks(pair, full, t, out)
                if pair in seen:
                    continue
                seen.add(pair)
                out.update(pairs=1, partial=int(2 in signed(pair, full)))
                for blocks in partitions(full, rect):
                    check_partition(pair, full, blocks, out)
    print(dumps(out, sort_keys=True), flush=True)

def fixtures():
    # Complete OR gates on disjoint ANDs, and an OR of three majorities.
    for clauses in ((3, 12, 48), (7, 56, 448), (3, 5, 6, 24, 40, 48, 192, 320, 384),
                    (31, 224, 16128)):
        n = sn.union(clauses).bit_length()
        table = tuple(int(any(x & p == p for p in clauses)) for x in range(1 << n))
        size = {(3, 12, 48): 15, (7, 56, 448): 40, (31, 224, 16128): 109}.get(clauses, 66)
        # Last three widths 5,3,6 can use order 3,5,6 for 1+3+15+90.
        # In a majority of three each outcome has three leaves.
        for eps in (Fraction(1, 4), 0):
            result = check_learner(table, size, eps, max_k=1)
            demand(result is not None, 'fixture')
            if len(clauses) == 9 and not eps:
                demand(result['level'] == 2 and result['paid'] > 0, 'second level')
            print(dumps(dict(case='blocks', n=n, eps=str(eps), size=size, **result),
                        sort_keys=True), flush=True)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--incomplete', action='store_true')
    p.add_argument('--fixtures', action='store_true')
    args = p.parse_args()
    if args.fixtures:
        fixtures()
    elif args.incomplete:
        for n in range(1, 5):
            incomplete(n)
    else:
        for n in (range(5) if args.dimension is None else (args.dimension,)):
            sweep(n, args.start, args.stop)
