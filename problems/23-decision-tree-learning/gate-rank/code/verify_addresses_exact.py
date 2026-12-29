"""Direct checks for learning from named rules, with resumable half-open ranges."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import comb

import addresses as ad
from trees import bits, demand, predict
from verify_lookahead import tables
from verify_matroid import allpins, audit, emit, optimum


def exercise(n, size, f):
    asked = set()

    def source(x):
        demand(0 <= x < 1 << n and x not in asked, 'query transcript')
        asked.add(x)
        return f(x)

    info = {}
    tree = ad.learn(n, size, source, info)
    count, depth, wrong = audit(tree, n, f, '0')
    demand(not wrong and all(predict(tree, x) == f(x) for x in range(1 << n)), 'wrong answer')
    demand(len(asked) == info['queries'] <= (n+1)*size, 'actual membership count')
    demand(count == info['leaves'] <= 1 << info['total'], 'expanded leaf budget')
    demand(depth == info['depth'] <= info['total'] <= n, 'depth budget')
    return tree, info


def census(n, start=None, stop=None):
    lo = 0 if start is None else start
    hi = len(tables(n)) if stop is None else stop
    demand(0 <= lo < hi <= len(tables(n)), 'table range')
    sums = Counter()
    for truth in tables(n)[lo:hi]:
        f = lambda x: truth >> x & 1
        _, info = exercise(n, optimum(n, truth), f)
        for key in ('queries', 'calls', 'validated', 'leaves', 'failed'):
            sums[key] += info.get(key, 0)
        sums['words'] += 1 << n
        sums['grouped'] += int(info['root_charge'] != 0)
        sums['smaller'] += int(info['total'] < n)
    emit(n=n, start=lo, stop=hi, tables=hi-lo, **sums)


def physical(f, base, free):
    """Directly compare all edges in the face, with no corner shortcut."""
    active = sum(i for i in bits(free)
                 if any(f(base | x) != f(base | x | i) for x in allpins(free ^ i)))
    return active, bytes(f(base | x) for x in reversed(allpins(active)))


def count_rules():
    for n in range(1, 5):
        full = (1 << n)-1
        total = Counter()
        for truth in tables(n):
            f = lambda x: truth >> x & 1
            # Record each named rule and the least number of positions
            # whose actual values suffice on at least one restriction.
            obtained = {}
            for pins in range(full+1):
                for high in allpins(pins):
                    rule = physical(f, high, full ^ pins)
                    obtained[rule] = min(obtained.get(rule, n+1), pins.bit_count())
            current = physical(f, 0, full)
            for rule, r in obtained.items():
                data, code = rule
                exterior = full ^ data

                def active(x):
                    return int(all(f(x | y) == z for y, z in zip(reversed(allpins(data)), code)))

                important = physical(active, 0, exterior)[0]
                for p in range(1, n+1):
                    seen = ad.activation(f, 0, full, rule, p)
                    if seen is not None:
                        demand(seen & ~important == 0, 'false relevant direction')
                    if important.bit_count() <= p:
                        demand(seen == important, 'missed small activation')
                if rule == current:
                    demand(not important and not r, 'initial rule')
                else:
                    fixed, value = ad.first_key(f, 0, full, rule, important)
                    demand(fixed.bit_count() == r and physical(f, value, full ^ fixed) == rule,
                           'shortest forcing assignment')
                    total['keys'] += 1
            for w in range(current[0].bit_count()):
                for p in range(1, n+1):
                    wanted = {rule for rule, r in obtained.items()
                              if rule[0].bit_count() <= w and r <= p}
                    found = set(ad.catalog(f, 0, full, w, p, Counter(), direct=True))
                    demand(found == wanted, 'restricted catalogue')
                    # An integer bound from 2e < 6 and Bernoulli pinning.
                    demand(len(found)*p**p <= (6*(w+p))**p, 'catalogue count')
                    total['comparisons'] += 1
                    total['named'] += len(found)
            total['functions'] += 1
        emit(test='catalogues', bits=n, **total)


def cover():
    # Force both the small-bias branch and the full-cube branch.
    for n, a in ((6, 2), (19, 2), (7, 7)):
        mask = sum(1 << (2*i+1) for i in range(n))
        words = tuple(ad.patterns(mask, a))
        demand(all(not x & ~mask for x in words), 'unnamed position')
        for group in combinations(bits(mask), a):
            area = sum(group)
            demand(len({u & area for u in words}) == 1 << a, 'missing word')
        emit(test='binary', bits=n, strength=a, words=len(words))
    for n in range(2, 5):
        full = (1 << n)-1
        checked = 0
        for w in range(n):
            for p in range(1, n-w+1):
                faces = tuple(ad.pins(full, w, p, direct=False))
                for mask in range(1, full+1):
                    if mask.bit_count() > p:
                        continue
                    for data in allpins(full ^ mask):
                        if data.bit_count() <= w:
                            hits = {x & mask for x, fixed in faces
                                    if fixed & mask == mask and not data & fixed}
                            demand(len(hits) == 1 << mask.bit_count(), 'missed partial word')
                            checked += len(hits)
        emit(test='ternary', bits=n, checked=checked)
    for w in range(51):
        for b in range(1, 51):
            last = 0
            for r in range(1, b+1):
                c = ad.cost(b, r, w)
                demand(c >= max(b, last) and (w+r)**r <= (1 << c)*r**r, 'charge')
                demand(c == b or (w+r)**r > (1 << (c-1))*r**r, 'rounding')
                last = c
    emit(test='integer prices', checked=51*50*51//2)


def switch(word):
    """Address bits 0,1,2. A shared bit at 3 and three private bits at 4,5,6."""
    u = word & 7
    weight = u.bit_count()
    if weight in (0, 3):
        return int(weight == 3)
    shared = int(bool(word & 8))
    index = u if weight == 1 else 7 ^ u
    private = int(bool(word & (index << 4)))
    return (shared & private) if weight == 1 else (shared | private)


def examples():
    for n, order in ((7, (0, 1, 2, 3, 4, 5, 6)), (8, (5, 0, 2, 7, 4, 1, 3))):
        def f(x):
            return switch(sum(((x >> pos) & 1) << i for i, pos in enumerate(order)))
        tree, log = exercise(n, 26, f)
        demand(log['root'] == sum(1 << i for i in order[:3]), 'role discovery')
        demand(log['total'] == 5 and log['root_charge'] == 3, 'example budget')
        emit(test='shared bit', n=n, order=order, **log)

    # Three independent selectors of the same named large rule.
    # The indicator depends on all three, one pin suffices to activate it.
    def choose(z):
        shared = int(bool(z & 8))
        if z & 7:
            return shared | int(bool(z & 48))
        return shared & int(z & 192 == 192)
    data = 56
    g = (data, bytes(int(x != 0) for x in reversed(allpins(data))))
    marked = ad.activation(choose, 0, 255, g, 3)
    fixed, high = ad.first_key(choose, 0, 255, g, marked)
    demand(marked == 7 and fixed.bit_count() == 1 and high == fixed, 'three versus one')
    plan = ad.trial(choose, 0, 255, 3, 3)
    demand(plan and plan.group == 7 and plan.key_size == 1, 'short key plan')
    explicit = ad.expand(plan, choose)
    count, depth, wrong = audit(explicit, 8, choose, '0')
    demand(not wrong and count == 64 and depth == 6, 'plan copied on all eight branches')
    emit(test='short key', support=marked, key=fixed, leaves=count, depth=depth)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['census', 'rules', 'cover', 'examples'])
    parser.add_argument('--bits', type=int, choices=range(6))
    parser.add_argument('--start', type=int)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    if args.mode == 'census':
        if args.bits is not None:
            census(args.bits, args.start, args.stop)
        else:
            demand(args.start is None and args.stop is None, 'name dimension for ranges')
            for n in range(6):
                census(n)
    else:
        demand(args.bits is None and args.start is None and args.stop is None, 'unused range')
        {'rules': count_rules, 'cover': cover, 'examples': examples}[args.mode]()
