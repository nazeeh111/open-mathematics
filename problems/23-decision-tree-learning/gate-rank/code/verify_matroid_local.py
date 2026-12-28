"""Independent checks for the local control comparison."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from json import dumps

import matroid as mt
import matroid_local as ml
import sandwich as sn
import slot_search as ss
from trees import bits, demand, leaves, predict
from verify_lookahead import tables
from verify_matroid import audit, optimum, priced, switch, cycles


def emit(**row):
    print(dumps(row, sort_keys=True), flush=True)


def census(n, start, end):
    lo = 0 if start is None else start
    hi = len(tables(n)) if end is None else end
    demand(0 <= lo < hi <= len(tables(n)), 'invalid interval')
    data = Counter()
    for table in tables(n)[lo:hi]:
        target = lambda x: table >> x & 1
        record = {}
        size = optimum(n, table)
        tree = ml.learn(n, size, Fraction(1, 10), target, record)
        count, depth, err = audit(tree, n, target, record['error'])
        demand(count == record['leaves'] and depth == record['depth'], 'shape')
        demand(err*10 <= 1 << n, 'tolerance')
        demand(err == sum(predict(tree, x) != target(x) for x in range(1 << n)), 'labels')
        data['words'] += 1 << n
        data['wrong'] += err
        data['calls'] += record['queries']
        data['leaves'] += count
        data['width'] = max(data['width'], record['width'])
        data['guards'] += record.get('whole_guards', 0)
        data['controls'] += int(record['width'] != 0)
    emit(bits=n, start=lo, stop=hi, counted=hi-lo, **data)


def tower(t):
    """A_i B_i + B_i C_i + A_i D_i with C_i the next layer."""
    def f(x):
        y = x >> (3*t) & 1
        for k in reversed(range(t)):
            a,b,d = (x >> (3*k+j) & 1 for j in range(3))
            y = (a & b) | (b & y) | (a & d)
        return y
    return f


def all_witnesses(t, f):
    seen = 0
    for level in range(t):
        tri = 7 << (3*level)
        demand(seen & tri == 0, 'overlap')
        seen |= tri
        above = sum(2 << (3*j) for j in range(level))
        below = ((1 << (3*t+1))-1) ^ ((1 << (3*level+3))-1)
        for row in range(8):
            a, b, d = (row >> j & 1 for j in range(3))
            z = above | row << (3*level)
            demand(f(z) == a & (b | d) and f(z | below) == b | (a & d), 'witness')
    return seen.bit_count()


def hierarchy():
    for height in (1, 2, 3, 5, 8, 12):
        f = tower(height)
        n = 3*height+1
        size = 2+4*height
        log = {}
        pair = mt.recover(n, size, f, log)
        full = (1 << n)-1
        blocks, pieces, choices = mt.setup(pair, size, Counter())
        chain = [full ^ ((1 << (3*j))-1) for j in range(height)]
        demand({i for i, (kids, _) in blocks.items() if kids} == set(chain), 'canonical')
        demand(len(pieces[full]) == n and choices[full].cost == height, 'height budget')
        demand(all_witnesses(height, f) == 3*height, 'flat lower bound')
        # Certify each leaf at both extremes even at n = 37.
        output = {}
        tree = ml.compile_lists(pair, size, Fraction(1, 2 << n), output)
        mass = count = 0
        for used, ones, label in leaves(tree):
            demand(f(ones) == label == f(ones | (full ^ used)), 'exactness')
            mass += 1 << (n-used.bit_count())
            count += 1
        demand(mass == 1 << n and count == output['leaves'] and output['width'] == 1, 'width')
        emit(height=height, bits=n, bound=size, q=choices[full].cost, words=mass,
             exact=count, depth=output['depth'], queries=log['queries'],
             width=output['width'], guards=output.get('whole_guards', 0),
             chosen=output.get('selected_guards', 0), fee=output['fee'])


def decisive():
    """The active majority requires a preliminary check in a minimum-fee plan."""
    def target(word):
        a, b, d, e, p, q = (word >> i & 1 for i in range(6))
        c = int((word >> 6).bit_count() >= 7)
        return (b & d & c) | (a & ((b & d) | (b & e & (p | q)) | (d & (e | (p & q)))))

    log = {}
    tree = ml.learn(19, 1 << 19, Fraction(1, 1 << 20), target, log)
    demand(log['width'] == 3 and log['fee'] == 7 and log['selected_guards'] == 1,
           ('expected a full-node check before control tests', log))
    count, height, wrong = audit(tree, 19, target, 0)
    demand(count == log['leaves'] and not wrong and height == log['depth'], 'guard output')
    demand(all(predict(tree,x) == target(x) for x in range(1 << 19)), 'guard labels')
    emit(case='decisive', words=1 << 19, **log)


def guarded():
    # A=a1 OR a2, B=b, C=majority of five, D=d. If b=0, d=1
    # and a1=0 a failed test of b still leaves a2 decisive.
    def f(x):
        a = int(bool(x & 3))
        b, c, d = x >> 2 & 1, int((x & 248).bit_count() >= 3), x >> 8 & 1
        return (a & b) | (b & c) | (a & d)

    demand(f(256) == 0 and f(258) == 1, 'guard counterexample')
    pair = mt.recover(9, 512, f)
    full = 511
    blocks = sn.hierarchy(pair, full)
    pieces = ss.chain_partition(pair, blocks)
    children, _ = blocks[full]
    parts = {p & -p: p for p in children}
    programs = {c: ml.scan(sn.inside(pair, c), pieces[c]) for c in children}
    for c in children:
        if len(pieces[c]) == 1:
            raw = sn.inside(pair, c)
            programs[c] = ss.direct(ss.as_chain(c, lambda x: mt.covered(raw, x)))
    outer = sn.quotient(pair, children)
    demand(mt.pins(outer, pair, parts, 8) == (1, 4), 'wrong enabling region')
    got = list(ml.options(outer, pair, parts, programs, 1, Counter()))
    demand(len(got) == 2, 'both plans expected')
    for plan, guard in got:
        report = Counter()
        tree = ss.write(plan, full, 9, report)
        count, depth, _ = audit(tree, 9, f, 0)
        demand(count == sum(mt.profile(plan).values()), 'unfolding disagrees with program')
        emit(case='sensitive_guard', guarded=guard, fee=plan.fee, leaves=count,
             max_mistakes=report['max_mistakes'], depth=depth, words=512)

    for n, target in ((15, priced), (5, switch), (6, cycles(4)[1])):
        record = {}
        tree = ml.learn(n, 1 << n, Fraction(1, 2 << n), target, record)
        demand(audit(tree, n, target, 0)[0] == record['leaves'], 'full target')
        emit(case='additional', bits=n, **record)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('mode', choices=['small', 'hierarchy', 'guards', 'decisive'])
    ap.add_argument('--bits', type=int, choices=range(6))
    ap.add_argument('--start', type=int)
    ap.add_argument('--stop', type=int)
    args = ap.parse_args()
    if args.mode == 'small':
        for n in range(6) if args.bits is None else (args.bits,):
            census(n, args.start, args.stop)
    elif args.mode == 'hierarchy':
        hierarchy()
    elif args.mode == 'decisive':
        decisive()
    else:
        guarded()
