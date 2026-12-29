"""End-to-end membership tests and unit tests on unfinished certificate lists."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json
import sys

from cut import Missing, Trial, learn
from by_rank import describe
from sampling import check, positions
from separator import signed, value
from core import predict, substitute
from sandwich import lists


def target(name):
    if name == 'rare':
        return 13, 36, Fraction(1, 4), lambda x: (x & 7).bit_count() >= 2 or x >> 3 == 1023
    if name == 'pairs':
        return 6, 15, Fraction(1, 8), lambda x: any(x & a == a for a in (3, 12, 48))

    def base(x):
        data = any((x & i) and (x & (1 << ((j+1) % 5)))
                   for j, i in enumerate((1, 2, 4, 8, 16)))
        return int(data)+(x >> 5).bit_count() >= 2

    check(name in ('cycle', 'dual'), 'unexpected case')
    return 8, 100, Fraction(1, 8), base if name == 'cycle' else lambda x: not base(x ^ 255)


def train(name):
    n, size, eps, f = target(name)
    queries = set()

    def ask(x):
        check(type(x) is int and 0 <= x < 1 << n, 'invalid query')
        queries.add(x)
        return f(x)

    t, log = learn(n, size, eps, ask, arity=3, width_limit=2, initial=5 if n == 13 else 9)
    check(len(queries) == log['queries'], 'query recount')
    wrong = [x for x in range(1 << n) if f(x) != predict(t, x)]
    check(len(wrong) <= eps*(1 << n), 'accuracy')
    return dict(case=name, wrong=wrong, tree=t, report=log)


def justified(pair, f, n):
    for b, side in enumerate(pair):
        for term in side:
            word = term if b else term ^ ((1 << n)-1)
            check(f(word) == b, 'incorrect certificate')
            for i in positions(term):
                check(f(word ^ i) != b, 'not minimal')
                check(any(term & other == i for other in pair[1-b]), 'no witness')


def cases():
    """An actual partial-product test, with one family of negative rows absent."""
    pos = tuple(1 << j | 1 << ((j+1) % 5) for j in range(5))
    neg = tuple(31 ^ ((1 << j) | (1 << ((j+2) % 5))) for j in range(5))
    gate = tuple(tuple(sum(1 << i for i in team)
                       for team in combinations(range(4), k)) for k in (3, 2))
    literals = {1 << j: ((True, 1 << (j+4)), (False, 1 << (j+4))) for j in range(1, 4)}
    n, size, eps, f = target('cycle')
    results = []
    for lost in neg:
        part = tuple(p for p in neg if p != lost), pos
        rows = tuple(substitute(signed(gate), {1: signed(part)} | literals))
        pair = lists([m for s, m in rows if s == b] for b in (0, 1))
        justified(pair, f, n)
        unknown = [x for x in range(256) if value(pair, x) is None]
        check(len(unknown) == 3, 'one live data word per pivotal assignment')
        trial = Trial(n, size, eps, f, 3, 2, 1, 9, Counter())
        try:
            tree, info = trial.fit(pair, 255)
            check(all(predict(tree, x) == f(x) for x in range(256)), 'premature acceptance')
            result = dict(leaves=info['leaves'], errors=0, calls=trial.log['gates'])
        except Missing as e:
            b, x = e.args
            check(x in unknown and b == f(x), 'gap did not lift')
            result = dict(query=x, answer=bool(b), corner=bool(trial.log['corner_gaps']))
        results.append(dict(omitted=lost, gaps=unknown, **result))
    check([row['omitted'] for row in results if 'errors' in row] == [11], 'cycle passes')
    return results


def pinned():
    """A tail fixing opens a gap, before the global sample check."""
    pos = (3, 12, 48, 32704)
    neg = tuple(sum(p) for p in product((1, 2), (4, 8), (16, 32)))
    pair = tuple(p | 1 << j for p in neg[1:] for j in range(6, 15)), pos
    f = lambda x: any(x & p == p for p in pos)
    justified(pair, f, 15)
    trial = Trial(15, 87, Fraction(1, 2), f, 3, 2, 1, 9, Counter())
    try:
        trial.terminal(pair, 32767)
    except Missing as e:
        b, x = e.args
        check(trial.log['pin_gaps'] == 1 and x == 42 and value(pair, x) is None and
              b == f(x), 'projection witness')
        return dict(query=x, answer=bool(b), **trial.log)
    raise ValueError('an unchecked fixing was accepted')


def check_saved():
    cases_on_disk = json.loads(Path(__file__).with_suffix('.json').read_text())
    rows = cases_on_disk['membership']
    check([u['case'] for u in rows] == ['pairs', 'cycle', 'dual', 'rare'], 'missing example')
    for u in rows:
        n, size, eps, f = target(u['case'])
        t = u['tree']
        stats = describe(t)
        for p in ('leaves', 'depth'):
            check(stats[p] == u['report'][p], p)
        # Do not use the trainer's prediction function.
        bad = []
        for x in range(1 << n):
            node = t
            while type(node) is not bool:
                check(node[0] < 1 << n, 'test beyond domain')
                node = node[1+int(bool(x & node[0]))]
            if f(x) != node:
                bad.append(x)
        check(bad == u['wrong'] and len(bad) <= eps*(1 << n), 'saved mistakes')
        print(u['case'], u['report']['queries'], stats, bad)


if __name__ == '__main__':
    if sys.argv[1:] == ['check']:
        check_saved()
    elif len(sys.argv) == 1:
        result = dict(membership=[train(q) for q in ('pairs', 'cycle', 'dual', 'rare')],
                      products=cases(), pin=pinned())
        print(json.dumps(result, separators=(',', ':'), sort_keys=True))
    else:
        raise SystemExit('use no arguments to reproduce, check to audit')
