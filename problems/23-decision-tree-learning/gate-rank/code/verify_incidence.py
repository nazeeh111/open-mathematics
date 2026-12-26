"""Independent checks of the small-pattern and chordal incidence learners."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, islice
from json import dumps

import incidence as inc
from trees import bits, demand, leaves, predict, summary
from verify import functions, minimum
from verify_gates import direct_primes


def no_long_cycle(n, rows):
    # Exhaustive induced-cycle witness: two neighbors in each part and
    # one connected component. Only used on small inputs.
    for length in range(3, min(n, len(rows))+1):
        for cols in combinations(bits((1 << n)-1), length):
            fixed = sum(cols)
            candidates = [u & fixed for u in rows if (u & fixed).bit_count() == 2]
            for subset in combinations(candidates, length):
                if any(sum(int(bool(i & u)) for u in subset) != 2 for i in cols):
                    continue
                connected = cols[0]
                old = 0
                while connected != old:
                    old = connected
                    for u in subset:
                        if u & connected:
                            connected |= u
                if connected == fixed:
                    return False
    return True


def pattern_free(rows):
    # Check all row triples, using only intersections with the center.
    for p in rows:
        nbr = [r & p for r in rows if r & ~p]
        if any(a & ~b and b & ~a for a, b in combinations(nbr, 2)):
            return False
    return True


def check_one(n, t, out):
    size, _ = minimum(t)
    for dual in (False, True):
        pos = direct_primes(t, int(not dual))
        neg = direct_primes(t, int(dual))
        rows = tuple(sorted(pos))
        pure = no_long_cycle(n, rows)
        good = pattern_free(rows)
        demand(inc.chordal(rows) == pure, 'induced-cycle test')
        demand((inc.obstruction(rows) is None) == good, 'obstruction')
        r = {}
        h = inc.learn(n, size, None, t.__getitem__, dual=dual, stats=r)
        demand(all(predict(h, x) == y for x, y in enumerate(t)), 'truth table')
        count, depth = summary(h)
        demand(r['primes'] == len(pos) and r['rounds'] == 1+len(pos), 'missing prime')
        demand(count <= (1 << r['cost'])*(n*size+1), 'exact leaf bound')
        demand(depth <= n, 'excess depth')
        zero_limit = inc.learn(n, size, None, t.__getitem__, limit=0, dual=dual)
        demand((zero_limit is not None) == (pure or good), 'zero limit')
        if pure or good:
            answers = [ones if dual else m ^ ones for m, ones, y in leaves(h) if y == dual]
            demand(set(answers) == neg and len(answers) == len(neg), 'one leaf per opposite')
            demand(count <= n*len(neg)+1 and r['cost'] == 0, 'specialization')
        a = {}
        approx = inc.learn(n, size, Fraction(1, 8), t.__getitem__, dual=dual, stats=a)
        demand(all(predict(approx, x) == y for x, y in enumerate(t)), 'short cube')
        bound = a['columns']+3*(a['exceptions']+3)
        demand(summary(approx)[0] <= (1 << bound)*(n*size+1), 'approximate leaf bound')
        out.update(oriented=1, inputs=len(t), pure=int(pure), good=int(good),
                   rounds=r['rounds'], witnesses=r['primes'], queries=r['queries'],
                   chordal_shortcuts=r.get('chordal', 0), exact_leaves=count)
        out['max_cost'] = max(out['max_cost'], r['cost'])
        out['max_expansion'] = max(out['max_expansion'], count-size)


def census(n, start, stop):
    out = Counter(n=n)
    for j, v in enumerate(islice(functions(n), start, stop), start):
        t = tuple((v >> x) & 1 for x in range(1 << n))
        try:
            check_one(n, t, out)
        except Exception as exc:
            raise ValueError(n, j, v) from exc
    print(dumps(out, sort_keys=True), flush=True)


def large():
    # One long exceptional conjunction. Each of its two final positions
    # participates in a short term with an outside variable. This gives
    # an induced six-cycle in the incidence graph.
    for width in (12, 210, 1100):
        n = width+1
        p = (1 << width)-1
        left = 1 << (width-1)
        right = 1 << (width-2)
        side = 1 << width
        rows = (p, side | left, side | right)
        calls = 0
        def ask(x):
            nonlocal calls
            demand(0 <= x < 1 << n, 'invalid word')
            calls += 1
            return int(any(x & a == a for a in rows))
        full = (1 << n)-1
        # Testing side, then OR of two coordinates or the long conjunction.
        size = width+4
        for eps in (None, Fraction(1, 16)):
            calls = 0
            report = {}
            tree = inc.learn(n, size, eps, ask, stats=report)
            demand(calls == report['queries'], 'membership log')
            count, depth = summary(tree)
            loss = errors = 0
            for m, o, v in leaves(tree):
                if ask(o) == ask(o | (full ^ m)) == v:
                    continue
                # Count positive completions at an impure zero leaf by
                # inclusion-exclusion over its three explicit data terms.
                errors += 1
                demand(v == 0, 'one-sidedness')
                for j in (1, 2, 3):
                    for terms in combinations(rows, j):
                        req = 0
                        for t in terms:
                            req |= t
                        if not (m ^ o) & req:
                            loss += (-1)**(j+1) * (1 << (n-(m | req).bit_count()))
            demand(0 <= Fraction(loss, 1 << n) <= (eps or 0), 'bound on wrong completions')
            if eps is None:
                demand(report['primes'] == 3 and report['cost'] == 1, 'exact recovery')
            print(dumps(dict(case='long', n=n, eps=str(eps), errors=errors,
                             wrong=hex(loss), **report), sort_keys=True), flush=True)
    # Projected rows can coincide even if their original terms differ.
    for m in (4, 7):
        block = (1 << m)-1
        a, b, c = (1 << m), (2 << m), (4 << m)
        rows = [a | b, b | c, c | a, block, a | 1, c | 2]
        ask = lambda x: int(any(x & t == t for t in rows))
        t = tuple(map(ask, range(1 << (m+3))))
        size = minimum(t)[0]
        info = {}
        h = inc.learn(m+3, size, None, ask, stats=info)
        demand(all(predict(h, x) == y for x, y in enumerate(t)), 'projected list')
        print(dumps(dict(case='overlap', n=m+3, size=size, **info), sort_keys=True), flush=True)


def stress():
    # Pattern search can miss a cheaper chordal deletion.
    rows = (3, 5, 10, 48, 80, 96)
    projected = tuple(u & ~16 for u in rows)
    demand(not no_long_cycle(7, rows) and no_long_cycle(7, projected), 'chordal gap')
    for mode in ({}, {'exact': True}, {'only_columns': True}):
        demand(inc.decompose(rows, limit=1, **mode) is None, 'gap at one')
        demand(inc.decompose(rows, limit=2, **mode) is not None, 'gap at two')
    print(dumps(dict(case='budget', deletion=16, chordal=1, trial=2), sort_keys=True))

    # A conjunction on n-3 common bits followed by majority on three.
    # The truth table has exactly four positive words regardless of n.
    for n in (8, 1100):
        full = (1 << n)-1
        rows = (full ^ 4, full ^ 2, full ^ 1)
        ask = lambda x: int(any(x & p == p for p in rows))
        for eps in (None, Fraction(1, 2)):
            report = {}
            tree = inc.learn(n, n+3, eps, ask, stats=report)
            for m, o, b in leaves(tree):
                demand(not b or ask(o), 'false positive')
            wrong = [full ^ x for x in (4, 2, 1, 0) if not predict(tree, full ^ x)]
            if eps is None:
                demand(not wrong, 'missed exact leaf')
            else:
                demand(report['cutoffs'] > 0 and 0 < len(wrong) <= eps*(1 << n), 'live cutoff')
                if n == 8:
                    demand(wrong == [253, 255], 'particular cutoff')
            print(dumps(dict(case='cutoff', n=n, eps=str(eps), wrong=len(wrong),
                             **report), sort_keys=True), flush=True)

    # The known sublist has 2^m maximal negatives. The real target has
    # a small tree: stop at the second selected x, else check one y.
    m = 100
    rows = tuple((1 << i) | (1 << (i+m)) for i in range(m))
    block = (1 << m)-1
    def ask(x):
        return int((x & block).bit_count() >= 2 or bool(x & (x >> m)))
    bound = 1+2*m+m*(m-1)//2
    report = Counter()
    try:
        inc.write(2*m, rows, ask, 0, (), None, report)
    except inc.Miss as error:
        witness = inc.shrink(error.args[0], ask)
        demand(witness not in rows and witness.bit_count() == 2 and witness <= block, 'witness')
    else:
        raise ValueError('unverified proposal')
    demand(report['visited'] <= 2*(2*m)*(report['verified']+1)+1, 'interrupted DFS')
    print(dumps(dict(case='aborted', m=m, comparator=bound,
                     witness=[i.bit_length()-1 for i in bits(witness)], **report),
                sort_keys=True), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--dimension', type=int, choices=range(6))
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--stress', action='store_true')
    args = parser.parse_args()
    if args.stress:
        stress()
    elif args.large:
        large()
    else:
        for n in (range(6) if args.dimension is None else (args.dimension,)):
            census(n, args.start, args.stop)
