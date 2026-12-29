"""Examples for the changing-orientation learner, including the figures."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

import orientations as ot
from trees import bits, demand, leaves, predict
from verify_orientations import emit, exercise
from verify_matroid import allpins, valid


def board(m, last=False):
    """One switch. Test a full row at zero or a mark in every column at one."""
    offset = int(not last)
    switch = 1 if not last else 1 << (m*m)
    rows = tuple(((1 << m)-1) << (offset+i*m) for i in range(m))
    cols = tuple(sum(1 << (offset+i*m+j) for i in range(m)) for j in range(m))
    def label(word):
        if word & switch:
            return int(all(word & c for c in cols))
        return int(any(word & r == r for r in rows))
    return switch, label


def corners(m):
    """The layouts are row-major. Re-evaluate directly with a Boolean matrix."""
    switch, f = board(m)
    counts = Counter()
    for x in range(1 << (m*m)):
        grid = [[(x >> (m*i+j)) & 1 for j in range(m)] for i in range(m)]
        row = int(any(map(all, grid)))
        column = int(all(map(any, zip(*grid))))
        demand(f(2*x) == row <= column == f(2*x+switch), 'board labels')
        counts[row, column] += 1
    demand(counts[1, 1] == counts[0, 0] == (1 << (m*m))-((1 << m)-1)**m,
           'board count')
    emit(m=m, yes=counts[1, 1], changes=counts[0, 1], no=counts[0, 0])


def boards():
    for m in (2, 3, 4):
        corners(m)
        n = 1+m*m
        size = 2*sum(m**i for i in range(m+1))
        exact = Fraction(1, 2 << n)
        for last in (False, True):
            switch, f = board(m, last)
            for method in (ot.learn_flat, ot.learn, ot.learn_local):
                if m == 4 and (last or method is ot.learn_local):
                    continue
                for eps in ((exact,) if method is ot.learn_flat else (exact, Fraction(1, 8))):
                    log, wrong, tree = exercise(method, n, size, eps, f)
                    if method is ot.learn_flat:
                        demand(log['used'] == 1, 'control count')
                        if m >= 3:
                            demand(log['controls'] == switch, 'switch not identified')
                    if m == 3 and method is ot.learn:
                        demand(log['budget'] == 1 and log['switching_gates'] == 1,
                               'orientation change')
                    emit(m=m, bits=n, last=last, learner=method.__name__, eps=str(eps),
                         bound=size, wrong=wrong, root=tree.bit if hasattr(tree, 'bit') else 0, **log)

    # Shut off the preliminary greedy pass and require gaps in an incomplete
    # list. Compare the two placements of the switch.
    for last in (True, False):
        switch, f = board(3, last)
        for method in (ot.learn_flat, ot.learn_local):
            log, wrong, _ = exercise(method, 10, 80, Fraction(1, 2048), f, shortcut=False)
            demand(not wrong and log.get('gaps', 0) > 0, 'incomplete-list recovery')
            emit(m=3, last=last, shortcut=False, learner=method.__name__, **log)


def shapes():
    # A rotated center and a rotated exceptional middle word. Verify every
    # one-bit restriction via augmentation on its independent sets.
    for n in (7, 8, 9):
        full = (1 << n)-1
        data = Counter()
        for kind, choices in (('center', tuple(bits(full))),
                              ('middle', tuple(sum(c) for c in combinations(bits(full), n//2))
                               if n % 2 else ())):
            for u in choices:
                if kind == 'center':
                    rim = full ^ u
                    f = lambda x: int((x & u and x & rim) != 0 or x & rim == rim)
                else:
                    f = lambda x: int(x == u or (x != full ^ u and x.bit_count() > n//2))
                demand(not valid(z for z in allpins(full) if not f(z)), 'expected failure D')
                demand(not valid(z for z in allpins(full) if f(full ^ z)), 'expected failure L')
                tag, order = ot.ordered(f, 0, full, 1 << n)
                demand(kind == tag and sum(order) == full and len(set(order)) == n, 'shape')
                if kind == 'center':
                    demand(order[0] == u, 'center rank')
                else:
                    demand(sum(order[1::2]) == u, 'interleaving')
                    primes = sum(f(x) and all(not f(x ^ i) for i in bits(x))
                                 for x in range(1 << n))
                    demand(primes == comb(n, n//2)-n//2-1, 'exceptional primes')
                for i in bits(full):
                    rest = full ^ i
                    for pin in (0, i):
                        demand(valid(z for z in allpins(rest) if not f(z | pin))
                               or valid(z for z in allpins(rest) if f((rest ^ z) | pin)),
                               'mixed proper restriction')
                        data['pins'] += 1
                data[kind] += 1
        emit(bits=n, **data)

    for n in (7, 8, 9, 11, 17):
        full = (1 << n)-1
        for mode in ('center', 'middle'):
            if mode == 'middle' and (not n % 2 or n > 11):
                continue
            if mode == 'center':
                c = 1 << (n-2)
                rim = full ^ c
                f = lambda x: int((x & c and x & rim) != 0 or x & rim == rim)
            else:
                b = (1 << (n//2))-1
                f = lambda x: int(x == b or (x != full ^ b and x.bit_count() > n//2))
            log, wrong, _ = exercise(ot.learn_flat, n, 1 << n, Fraction(1, 2 << n), f)
            demand(not wrong and log['charge'] == 1 and log[mode+'_minors'], 'full learner')
            emit(case=mode, bits=n, **log)


def late_case(n):
    """Column zero is an extra bit. The last position is the only one-bit control."""
    q = 1 << (n-1)
    center = 2
    rim = ((1 << n)-1) ^ center ^ 1

    def f(x):
        win = (x & center and x & rim) or x & rim == rim
        return int(bool(win or (x & 1 and x & q)))
    return q, f


def long_fractions():
    """The numerator and denominator can exceed the int-to-text digit limit."""
    from decimal import Decimal

    for n in (1, 10, 15000):
        eps = Fraction(1, 2)
        for learn in (ot.learn, ot.learn_local):
            log = {}
            tree = learn(n, n+1, eps, lambda x: int(bool(x)), log)
            a, _, b = log['error'].partition('/')
            count, depth = (1, 0) if n == 1 else (2, 1)
            expected = Fraction(1, 2) if n == 1 else Fraction((1 << (n-1))-1, 1 << n)
            demand(int(Decimal(a)) == expected.numerator and
                   int(Decimal(b or '1')) == expected.denominator, 'fraction')
            demand(log['leaves'] == count and log['cutoff'] == depth, 'long prefix')
            demand(len(list(leaves(tree))) == count and not predict(tree, 0)
                   and predict(tree, 1) == int(n != 1), 'long list labels')
            emit(bits=n, learner=learn.__name__, leaves=count, depth=depth,
                 queries=log['queries'], numerator_digits=len(a), denominator_digits=len(b))


def costs():
    for n in (8, 9, 11):
        q, f = late_case(n)
        full = (1 << n)-1
        size = 1 << n
        fixed, remaining = ot.minimal(f, 0, full, size)
        mode, order = ot.ordered(f, fixed, remaining, size)
        demand(mode == 'center' and order[-1] == q and fixed == 0 and remaining == full ^ 1,
               'late coordinate')
        possible = [i for i in bits(full) if all(ot.recognize(f, x, full ^ i, size)
                                                is not None for x in (0, i))]
        demand(possible == [q], 'unexpected single controls')
        price = {i: 1 if i == q else 3 for i in bits(full)}
        chosen = ot.choose(f, size, price, dict.fromkeys(price, 0), Counter())
        demand(chosen.controls == q and chosen.cost == 2, 'extra charge')
        report, wrong, _ = exercise(ot.learn_flat, n, size, Fraction(1, 2 << n), f)
        demand(not wrong and report['charge'] == 2, 'ordinary control cost')
        emit(case='late', bits=n, unique=q, late=len(order), weighted=chosen.cost, **report)

    for first in (1, 6, 7, 12, 13, 24, 25, 128, 1024, 65536):
        kraft = sum(Fraction(1, 8**(1+ot.surcharge(i))) for i in range(1, first+1))
        demand(kraft < Fraction(7, 8), 'charges')
        emit(case='charge', positions=first, last=1+ot.surcharge(first), mass=str(kraft))


def depth_profile():
    # Count completed leaves and lost positive volume directly on all
    # expanded paths, with one copy per destination.
    _, f = board(3)
    data, wrong, tree = exercise(ot.learn, 10, 80, Fraction(1, 2048), f)
    demand(data['leaves'] == 80 and wrong == 0 and tree.bit == 1, 'exact board')
    rows = list(leaves(tree))
    for depth in range(11):
        done = sum(t.bit_count() <= depth for t, _, _ in rows)
        missed = sum(1 << (10-t.bit_count()) for t, _, b in rows if b and t.bit_count()>depth)
        continuations = sum(1 << (10-t.bit_count()) for t, _, _ in rows if t.bit_count()>depth)
        stopped = continuations >> (10-depth)
        demand(continuations == stopped << (10-depth), 'unfinished pieces')
        emit(depth=depth, leaves=done+stopped, unfinished=stopped, wrong=missed)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('mode', choices=['boards', 'shapes', 'costs', 'profile', 'long'])
    args = ap.parse_args()
    {'boards': boards, 'shapes': shapes, 'costs': costs, 'profile': depth_profile,
     'long': long_fractions}[args.mode]()
