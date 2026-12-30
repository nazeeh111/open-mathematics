"""Full-list split checks on ORs of disjoint ANDs. No probability sampling."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

from pair_votes import counts, elementary, pairs, split, survive
from trees import bits, demand, leaves, predict, summary, unfold
from verify_pair_votes import emit


def blocks(w, m):
    return tuple(((1 << w)-1) << (w*j) for j in range(m))


def complete(w, m):
    positive = blocks(w, m)
    negative = tuple(sum(choice) for choice in product(*(bits(p) for p in positive)))
    return pairs((negative, positive))


def histogram(parts, zero, one):
    """Compute by the product formula only, independently of any record lists."""
    if any(one & p == p for p in parts):
        return {}
    sizes = [(p & ~one).bit_count() for p in parts]
    rows = prod(sizes)
    return {i: rows//r for p, r in zip(parts, sizes) if not p & zero for i in bits(p & ~one)}


def small(w, m):
    n = w*m
    parts = blocks(w, m)
    records = complete(w, m)
    cells = comparisons = 0
    for word in product((0, 1, 2), repeat=n):
        zero, one = (sum(1 << j for j, c in enumerate(word) if c == b) for b in (0, 1))
        active = records
        for b, mask in enumerate((zero, one)):
            for i in bits(mask):
                active = survive(active, i, b)
        demand(counts(active) == histogram(parts, zero, one), 'restriction')
        cells += 1
        comparisons += len(active)
    emit(width=w, groups=m, cells=cells, records_checked=comparisons)


def explicit(w, m):
    n = w*m
    parts = blocks(w, m)
    full = (1 << n)-1
    records = complete(w, m)
    table = tuple(int(any(p & x == p for p in parts)) for x in range(1 << n))

    for order in range(1, n+2):
        def step(state):
            rows, free, lo, terminal = state
            if terminal is None:
                c = counts(rows)
                if len(c) < order:
                    terminal = sum(c)
                else:
                    _, i, _ = split(rows, free, order)
                    return (i, (survive(rows, i, 0), free ^ i, lo, None),
                            (survive(rows, i, 1), free ^ i, lo | i, None))
            if not terminal:
                demand(table[lo] == table[lo | free], 'impure terminal')
                return table[lo]
            i = terminal & -terminal
            return (i, ((), free ^ i, lo, terminal ^ i),
                    ((), free ^ i, lo | i, terminal ^ i))

        tree = unfold((records, full, 0, None), step)
        demand(all(predict(tree, x) == y for x, y in enumerate(table)), 'wrong result')
        size, depth = summary(tree)
        cells = list(leaves(tree))
        probes = sum(Q(mask.bit_count(), 1 << mask.bit_count()) for mask, _, _ in cells)
        emit(width=w, groups=m, order=order, leaves=size, depth=depth, avg=str(probes))


def dead():
    # First block has shown a 1, then a 0. Its third position is irrelevant.
    w, m = 3, 5
    rows = survive(survive(complete(w, m), 1, 1), 2, 0)
    demand(counts(rows) == histogram(blocks(w, m), 2, 1), 'demo')
    for order in range(1, 13):
        c = counts(rows)
        i = 4
        s = split(rows, (1 << 15)-4, order)
        ratios = {name: [elementary(counts(survive(rows, bit, b)), order) for b in (0, 1)]
                  for name, bit in (('dead', 4), ('fresh', 8))}
        if order < 3:
            demand(s[1:] == (i, 1), 'strict preference')
        emit(order=order, total=elementary(c, order), choice=s, **ratios)


def stress():
    # Compare a partially read block to either answer on a fresh one.
    # Compute coefficients for the single distinguished group and the fresh
    # population, without generating the exponentially many negative rows.
    def coefficient(pop, common, rest, special, order):
        return sum(comb(pop, order-q)*common**(order-q)*comb(rest, q)*special**q
                   for q in range(min(rest, order)+1))

    count = total = 0
    for w in range(2, 20):
        for fresh in (w+1, w+2, 2*w+3):
            n = fresh*w
            for order in sorted({1, 2, w-1, n-w*w-1, (n-w*w)//2}):
                if not 1 <= order < n-w*w:
                    continue
                for seen in range(1, w):
                    r = w-seen
                    for alive in (0, 1):
                        # D = r*w² is sufficient for exact integer ratios
                        # of all potentials, since each is homogeneous.
                        old = coefficient(n, r*w, r*alive, w*w, order)
                        earlier = coefficient(n, (r-1)*w, (r-1)*alive, w*w, order)
                        low = coefficient(n-w, r*w, r*alive, w*w, order)
                        high = sum(comb(w-1, q)*(r*w)**q *
                                   coefficient(n-w, r*(w-1), r*alive,
                                               w*(w-1), order-q)
                                   for q in range(min(w-1, order)+1))
                        ceil = Q(w-2, w-1)**order
                        demand(Q(earlier, old) <= ceil < min(Q(high, old), Q(low, old)),
                               'comparison')
                        total += int(earlier == 0)
                        count += 1
    emit(signed_comparisons=count, zero_after_one=total)


if __name__ == '__main__':
    for width, size in ((2, 4), (3, 2)):
        small(width, size)
    explicit(3, 3)
    dead()
    stress()
