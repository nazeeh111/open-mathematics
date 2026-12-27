"""Checks of observable records, including active gap tests and high deletions."""
from collections import Counter
from itertools import product
from json import dumps

import histories as hs
from trees import bits, demand


def run_gate(both):
    # Three high symbols, two low data. On the middle layer of the low
    # bits this gate can give OR of all three high symbols.
    high, low = 28, 3

    def gate(x):
        i, j = bool(x & 1), bool(x & 2)
        return int((i and j) or bool(x & high) and (i or j)) if both else int(
            i and j and bool(x & high))

    pair = hs.recover(5, 32, gate, cap=5)
    s = hs.next_scale(4, 5)
    results = []
    for absent in (0, *bits(high)):
        rec = hs.menus(pair, {0: 31}, high, absent)
        demand(rec is not None, 'pure gate')
        weights = {i: 6+4*s for i in bits(high ^ absent)}
        stats = Counter()
        masks, targets = hs.enumerate_hits(rec, 0, {1: 4, 2: 4},
                                           weights, 4, 2, 5, stats)
        want = (7 if both else 5) if not absent else 1
        demand(stats['preliminary'] == want, 'gap records')
        demand(masks == {0, 1, 3} and targets == {0, high ^ absent}, 'record union')
        values = {t: sum(weights[i] for i in bits(t[0])) for t in rec[0][1].values()}
        threshold = hs.edges_at(rec, lambda t: values[t] >= 9*s, 0, 0)
        demand(threshold == {0: 0 if absent else 3}, 'low support')
        if both and not absent:
            # Both equal corners have price 1, yet each bit is relevant.
            row = rec[0][1]
            demand(values[row[0]] == values[row[3]] < 9*s and
                   values[row[2]] > 9*s and values[row[1]] > 9*s, 'equal corners')
        results.append(want)
    print(dumps(dict(gate='middle' if both else 'and', preliminary=results,
                     masks=sorted(masks)), sort_keys=True), flush=True)


def weak_root():
    """Inspect the partition used by the actual root, excluding trial programs."""
    from unittest.mock import patch
    from fractions import Fraction
    from trees import predict, summary

    def f(x):
        return int(x & 3 == 3 and (x >> 2).bit_count() >= 2)

    pair = hs.recover(5, 8, f, cap=4)
    blocks = hs.sn.hierarchy(pair, 31)
    demand(3 not in blocks and blocks[31][1], 'expected a weak union')
    schedule, write = hs.schedule, hs.write
    selected, partition = [], {}

    def observe(logical, parts, *rest):
        plan = schedule(logical, parts, *rest)
        if plan is not None:
            partition[plan] = tuple(sorted(parts))
        return plan

    def emit(program, *args):
        selected.append(partition[program])
        return write(program, *args)

    with patch.object(hs, 'schedule', observe), patch.object(hs, 'write', emit):
        for cap in (3, 4):
            tree = hs.compile_lists(pair, 8, Fraction(1, 4), cap=cap)
            demand(summary(tree)[0] == 8, 'weak example count')
            demand(all(predict(tree, x) == f(x) for x in range(32)), 'weak root label')
    demand(selected == [(3, 28), (3, 4, 8, 16)], 'accepted root partition')
    print(dumps(dict(selected=selected), sort_keys=True), flush=True)


def encodings():
    # Independent ternary enumeration. Test both lower and upper limits
    # without requiring a gate with millions of actual control variables.
    count = 0
    for m in range(8):
        controls = (1 << m)-1
        for limit in range(m+2):
            got = list(hs.cubes(controls, limit))
            want = set()
            for vals in product((-1, 0, 1), repeat=m):
                fixed = sum(1 << i for i, z in enumerate(vals) if z != -1)
                ones = sum(1 << i for i, z in enumerate(vals) if z == 1)
                if fixed.bit_count() <= limit:
                    want.add((fixed, ones))
            demand(set(got) == want and len(got) == len(want), 'subcube')
            count += len(got)
    print(dumps(dict(records=count), sort_keys=True), flush=True)


def boundaries():
    # Exact thresholds and a charge just above the first stage's cap.
    cap, base = 2, 4
    scale = hs.next_scale(base, cap)
    allowed = 9*cap*base*hs.experiment(cap)
    records = {0: (1, {0: (0, 0), 1: (2, 1)})}
    outcomes = []
    for charge in (allowed, allowed+1):
        for slope in (-1, 0, 1):
            stats = Counter()
            masks, _ = hs.enumerate_hits(records, 0, {1: charge},
                                          {2: 9*scale+slope}, base, 2, cap, stats)
            n = 3 if (slope >= 0 and charge == allowed) else 1
            demand(stats['preliminary'] == n and masks == {0, 1}, 'integer threshold')
            if charge > allowed and slope >= 0:
                demand(stats['over_budget_hits'], 'missed cutoff')
            outcomes.append(n)
    print(dumps(dict(thresholds=outcomes, first_cap=allowed), sort_keys=True), flush=True)


if __name__ == '__main__':
    run_gate(False)
    run_gate(True)
    weak_root()
    encodings()
    boundaries()
