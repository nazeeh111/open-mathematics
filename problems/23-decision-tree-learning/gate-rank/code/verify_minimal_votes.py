"""Test reverse pin removal, cumulative deletions and the minimality variant."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import islice, product

import pair_votes as pv
from trees import bits, demand, leaves, predict, summary
from verify import functions, minimum
from verify_gates import direct_primes
from verify_pair_votes import check, emit
from verify_tribe_votes import blocks


def lift_all(n):
    full = (1 << n)-1
    stats = Counter()
    witness = None
    for v in functions(n):
        table = tuple((v >> x) & 1 for x in range(full+1))
        oracle = pv.Oracle(n, 1 << n, table.__getitem__)
        primes = [direct_primes(table, b) for b in (0,1)]
        for word, b in enumerate(table):
            for mask in range(full+1):
                path = tuple(bits(mask))
                if word & 1:
                    path = path[::-1]
                row = pv.lift(word, b, path, full ^ mask, oracle)
                demand(row in primes[b], 'global')
                keep = full
                for depth in range(len(path)+1):
                    pinned = (full ^ keep) & word
                    base = pinned if b else pinned | keep
                    shown = row & keep
                    demand(table[base ^ shown] == b, 'not forcing')
                    demand(all(table[base ^ shown ^ i] != b for i in bits(shown)), 'ancestor')
                    stats['checks'] += 1
                    if depth < len(path):
                        keep ^= path[depth]
                stats['lifts'] += 1
                # An unrestricted prime cache can legitimately supply a
                # covering prime that becomes redundant on this face.
                if witness is None:
                    for other in sorted(primes[b]):
                        if other & (word if b else full ^ word) != other:
                            continue
                        projected = other & keep
                        if any(table[base ^ projected ^ i] == b for i in bits(projected)):
                            witness = dict(table=v, endpoint=word, sign=b, path=path,
                                           cached=other, lifted=row)
    demand(witness is not None, 'missing distinction')
    emit(dimension=n, example=witness, **stats)


def census(n, start, stop):
    totals = Counter()
    for j, v in enumerate(islice(functions(n), start, stop), start):
        table = tuple((v >> i) & 1 for i in range(1 << n))
        size, _ = minimum(table)
        for eps in (Fraction(0), Fraction(1, 4)):
            try:
                info, errors = check(n, table, size, eps, n <= 3, minimal=True)
            except Exception as exc:
                raise RuntimeError(n, j, v, eps) from exc
            totals.update(trials=1, inputs=len(table), errors=errors, queries=info['queries'],
                          restarts=info['restarts'], leaves=info['leaves'], nodes=info['nodes'],
                          removed=info.get('removed', 0))
    emit(n=n, begin=start, **totals)


def disjoint(w, m):
    n = w*m
    full = (1 << n)-1
    parts = blocks(w, m)
    positive = lambda x: int(any(p & x == p for p in parts))
    for dual in (False, True):
        def ask(x):
            return 1-positive(x ^ full) if dual else positive(x)

        oracle = pv.Oracle(n, (w+1)**m, ask)
        sides = (list(map(sum, product(*(bits(p) for p in parts)))), list(parts))
        oracle.rows = sides[::-1] if dual else sides
        for clean in (False, True):
            report = Counter()
            tree, risk = pv.attempt(oracle, 1, n, report, minimal=clean)
            size, depth = summary(tree)
            demand(not risk and all(predict(tree, x) == ask(x) for x in range(full+1)),
                   'expanded tree')
            codes, waste = set(), 0
            for tested, ones, y in leaves(tree):
                x = ones ^ (tested if dual else 0)
                zeros = tested ^ x
                waste += sum(max(0, (zeros & p).bit_count()-1) for p in parts)
                codes.add(zeros)
            if clean:
                demand(not waste and len(codes) == size <= (w+1)**m, 'irrelevant test')
            emit(width=w, groups=m, dual=dual, minimal=clean, leaves=size, depth=depth,
                 extra_zeros=waste, discarded=report['removed'])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--dimension', type=int, choices=range(6))
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    parser.add_argument('--structure', action='store_true')
    opts = parser.parse_args()
    if opts.structure:
        lift_all(4)
        disjoint(3, 3)
        disjoint(2, 5)
    else:
        for n in (range(6) if opts.dimension is None else (opts.dimension,)):
            census(n, opts.start, opts.stop)
