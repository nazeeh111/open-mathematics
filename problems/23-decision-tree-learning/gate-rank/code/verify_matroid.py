"""Independent checks for matroid.py. Only the standard library is used."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from json import dumps

import matroid as mt
from trees import bits, demand, predict
from verify_lookahead import tables


def emit(**row):
    print(dumps(row, sort_keys=True), flush=True)


@cache
def optimum(n, f):
    """Exact leaf optimum by splitting all free coordinates."""
    if f in (0, (1 << (1 << n))-1):
        return 1
    def pin(i, b):
        lo = (1 << i)-1
        return sum(((f >> ((x & lo) | (b << i) | ((x & ~lo) << 1))) & 1) << x
                   for x in range(1 << (n-1)))
    return min(sum(optimum(n-1, pin(i, b)) for b in (0, 1)) for i in range(n))


def allpins(mask):
    return tuple(i for i in range(mask+1) if not i & ~mask)


def valid(words):
    """Check the independent-set augmentation axiom, independently of bases."""
    family = set(words)
    for a in family:
        for b in family:
            if a.bit_count() < b.bit_count():
                if not any((a | i) in family for i in bits(b & ~a)):
                    return False
    return True


def exact_cost(n, f):
    """Check both orientations and all control sets by exhaustive augmentation."""
    full = (1 << n)-1
    dual = lambda y: 1-f(full ^ y)
    def works(test, chosen):
        free = allpins(full ^ chosen)
        return all(valid(y for y in free if not test(x | y)) for x in allpins(chosen))
    return min(chosen.bit_count() for chosen in range(full+1)
               if works(f, chosen) or works(dual, chosen))


def audit(tree, n, f, predicted):
    """Verify serialized leaf regions are disjoint, complete and fresh."""
    count = depth = volume = wrong = 0
    full = (1 << n)-1
    pending = [(tree, 0, 0)]
    seen = set()
    while pending:
        node, ones, zeros = pending.pop()
        if isinstance(node, int):
            count += 1
            demand(node in (0, 1), 'bad label')
            d = (ones | zeros).bit_count()
            depth = max(depth, d)
            free = full ^ (ones | zeros)
            volume += 1 << (n-d)
            if f(ones) == f(ones | free):
                wrong += (node != f(ones)) << (n-d)
            else:
                sub = free
                while True:
                    wrong += int(f(ones | sub) != node)
                    if not sub:
                        break
                    sub = (sub-1) & free
            continue
        i = node.bit
        demand(id(node) not in seen and i.bit_count() == 1 and i & full
               and not i & (zeros | ones), 'shared or invalid internal node')
        seen.add(id(node))
        pending.extend(((node.low, ones, zeros | i), (node.high, ones | i, zeros)))
    demand(len(seen)+1 == count and volume == 1 << n, 'volume or tree')
    demand(Fraction(wrong, 1 << n) == Fraction(predicted), 'wrong error profile')
    return count, depth, wrong


def census(n, start, stop):
    """Run both public learners and verify every returned label on small cubes."""
    tol = Fraction(1, 10)
    lo = 0 if start is None else start
    hi = len(tables(n)) if stop is None else stop
    demand(0 <= lo < hi <= len(tables(n)), 'bad range')
    out = Counter()
    for table in tables(n)[lo:hi]:
        f = lambda x: (table >> x) & 1
        size = optimum(n, table)
        full = (1 << n)-1
        optimum_k = exact_cost(n, f)
        for dual in (0, 1):
            normalized = (lambda x: 1-f(full ^ x)) if dual else f
            result = mt.recognize(f, 0, full, dual, size)
            ok = valid(x for x in range(1 << n) if not normalized(x))
            demand(ok == (result is not None), 'recognition disagrees with augmentation')
            if ok:
                live = sum(i for i in bits(full)
                           if any(f(x) != f(x ^ i) for x in range(1 << n)))
                demand(result == live, 'support mismatch')
                out['valid_orientations'] += 1
            else:
                pin, tri = mt.witness(f, 0, full, dual, size)
                demand(tri.bit_count() == 3 and not pin & tri, 'bad triple')
                words = allpins(tri)
                test = lambda x: 1-f(pin | (tri ^ x)) if dual else f(pin | x)
                demand(any(all(test(x) == int(bool(x & i and x & (tri ^ i)))
                               for x in words) for i in bits(tri)), 'wrong obstruction')
                out['witnesses'] += 1
        stats = {}
        direct = mt.learn_flat(n, size, f, stats)
        demand(stats['k'] == optimum_k, 'wrong flat minimum')
        demand(all(predict(direct, x) == f(x) for x in range(1 << n)), 'flat labels')
        demand(audit(direct, n, f, 0)[0] == stats['leaves'], 'flat leaves')
        out['flat_leaves'] += stats['leaves']
        measured = []
        def ask(x):
            demand(0 <= x <= full, 'oracle range')
            measured.append(x)
            return f(x)
        stats = {}
        tree = mt.learn(n, size, tol, ask, stats)
        demand(len(set(measured)) == len(measured) == stats['queries'], 'query record')
        count, depth, err = audit(tree, n, f, stats['error'])
        demand(err == sum(predict(tree, x) != f(x) for x in range(1 << n)), 'labels')
        demand(err*10 <= 1 << n and count == stats['leaves'] and depth == stats['depth'],
               'advertised nested result')
        # Check the slower gap recovery independently. The front-end trial
        # normally covers such small cubes in full.
        base = mt.recover(n, size, f, shortcut=False)
        rows = tuple(tuple(sorted(x for x in range(full+1)
                      if f(x if b else full ^ x) == b
                      and all(f((x if b else full ^ x) ^ i) != b for i in bits(x))))
                     for b in (0, 1))
        demand(base == rows == mt.recover(n, size, f), 'recovery mismatch')
        out['wrong_words'] += err
        out['cutoffs'] += stats['cutoffs']
        out['tree_leaves'] += count
        out['queries'] += stats['queries']
        out['words'] += 1 << n
        out['max_k'] = max(out['max_k'], optimum_k)
        out['max_q'] = max(out['max_q'], stats['budget'])
        out['max_depth'] = max(out['max_depth'], depth)
        out['max_floor_1000_leaves_per_optimum'] = max(out['max_floor_1000_leaves_per_optimum'],
                                              (count*1000)//size)
    emit(bits=n, start=lo, stop=hi, tables=hi-lo, **out)


def cycles(r):
    """Detect a cycle in the chosen edges of the complete graph on r vertices."""
    edges = tuple(combinations(range(r), 2))
    def f(x):
        comp = list(range(r))
        for j, (a, b) in enumerate(edges):
            if x >> j & 1:
                u, v = comp[a], comp[b]
                if u == v:
                    return 1
                comp = [u if c == v else c for c in comp]
        return 0
    return len(edges), f


def at_least(x, start, width, k):
    return int(((x >> start) & ((1 << width)-1)).bit_count() >= k)


def switch(x):
    a, b, c, d, e = (x >> k & 1 for k in range(5))
    return a & b & c & (d | e) | d & e & (a | b | c)


def priced(x):
    a, b = at_least(x, 0, 4, 2), switch((x >> 4) & 31)
    c, d = at_least(x, 9, 3, 2), at_least(x, 12, 3, 2)
    return (a & b) | (b & c) | (a & d)


def example(name, n, f, size, tolerances, want=None):
    stats = {}
    pair = mt.recover(n, size, f, stats)
    full = (1 << n)-1
    # Check every returned certificate at its extreme and at each deletion.
    for b in (0, 1):
        for p in pair[b]:
            x = p if b else full ^ p
            demand(f(x) == b and all(f(x ^ i) != b for i in bits(p)), 'wrong prime')
    # Recompute the two boundaries from scratch. No claims rest on sampling.
    labels = tuple(f(x) for x in range(1 << n))
    for b in (0, 1):
        expected = set()
        for x, label in enumerate(labels):
            if label == b:
                p = x if b else full ^ x
                if all(labels[x ^ i] != b for i in bits(p)):
                    expected.add(p)
        demand(expected == set(pair[b]), 'a certificate was missed')
    for eps in tolerances:
        log = {}
        tree = mt.compile_lists(pair, size, eps, log)
        count, depth, err = audit(tree, n, f, log['error'])
        demand(count == log['leaves'] and depth == log['depth'], 'shape')
        demand(err <= eps*(1 << n), 'too many errors')
        if want is not None:
            demand(log['budget'] == want, 'wrong recursive budget')
        emit(example=name, n=n, size=size, epsilon=str(eps), wrong=err,
             queries=stats['queries'], primes=sum(map(len, pair)), **log)


def examples():
    for r in (4, 5, 6):
        n, f = cycles(r)
        example('cycle'+str(r), n, f, (n+1)*r**(r-2),
                (Fraction(1, 8), Fraction(1, 1 << (n+1))), 0)
    n, f = cycles(4)
    def nested(x):
        y = 0
        for i in range(n):
            y |= at_least(x, 3*i, 3, 2) << i
        return f(y)
    example('cycle4_of_majorities', 18, nested, 6**6,
            (Fraction(1, 8), Fraction(1, 32)), 0)
    example('mixed_sign', 5, switch, 32, (Fraction(1, 40),), 2)
    example('price', 15, priced, 1 << 15, (Fraction(1, 20),), 5)
    example('chain_gate', 12, lambda x: at_least(x, 0, 3, 2) & int(x >> 3 == 511),
            6+3*9, (Fraction(1, 4), Fraction(1, 10000)), 0)
    example('opposite', 12, lambda x: at_least(x, 0, 3, 2) | int(x >> 3 != 0),
            6+3*9, (Fraction(1, 4), Fraction(1, 10000)), 0)
    example('control', 14, lambda x: int(bool(
        (x & 3 == 3) or (x & 6 == 6) or ((x & 1) and x >> 3 == 2047))),
        1 << 14, (Fraction(1, 8), Fraction(1, 1 << 15)))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['census', 'examples'])
    parser.add_argument('--bits', type=int, choices=range(6))
    parser.add_argument('--start', type=int)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    if args.mode == 'census':
        for n in range(6) if args.bits is None else (args.bits,):
            census(n, args.start, args.stop)
    else:
        examples()
