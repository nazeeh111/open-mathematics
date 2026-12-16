"""Hardness with two agreeing folds on all but a constant number of columns.

Every emitted instance carries four physical orders. The partial orders
are folds of the two intervals [0,n-30) and [30,n). They agree on the
whole intersection. A legal fold of the original may have a different
order there. No satisfying assignment is required to produce the input.

Use --emit on a nonempty JSON list of signed triples, with optional
--force '[...]' for names required true. Without --emit run the tests.
"""

import argparse
from itertools import product
import json
import sys

from blocks import BLOCKS, JOINT, TEMPLATES
from promises import finite_window, last_exception, replay, reverse_cut
from reduce_map import Formula, Map, Strip
from verify import check_map, check_strip

# x,a,f, reversed clause bank, h, variable bank, g0,g1,g2,g3,b,y.
X, A, F = 0, 1, 2
DROP = 30
FORCED = (0, 3, 2, 1, 4, 9, 8, 7, 6, 5)


def common_cells():
    """Check the comparison of two copies at all surviving cells.

    The ordinary passes have temporary type X. The two end passes are
    either both X or both Y. Compare one ordinary copy with these two.
    A pair (j, v) is occurrence j at local cell v of the test block.
    """
    def projected(cut):
        out = []
        for w in JOINT:
            group, v = divmod(w, 42)
            passes = list(range(cut, 3) if group else range(cut))
            r, c = divmod(v, 14)
            if (r+c+1) % 2:
                passes.reverse()
            for j in passes:
                if j == 0 or not 1 <= c <= 8:
                    out.append((j, v))
        return out

    assert projected(1) == projected(3)
    assert len(projected(1)) == 3*42-2*24
    for x, y in zip(BLOCKS['X'], BLOCKS['Y']):
        assert all(a == b for j, (a, b) in enumerate(zip(x, y)) if not 1 <= j <= 6)
    assert sum((int(a) ^ int(b)).bit_count()
               for x, y in zip(BLOCKS['X'], BLOCKS['Y']) for a, b in zip(x, y)) == 16


class Ends:
    def __init__(self, formula, forced=()):
        self.formula = f = formula
        self.forced = frozenset(forced)
        if not self.forced <= f.base.keys():
            raise ValueError('unknown forced name')
        t, l = len(f.variables), len(f.clauses)
        self.h = h = 3 + 14*l
        self.first = v = h + 1
        self.g = g = v + 10*t
        self.b = b = g + 4
        self.y = y = b + 1
        assert y % 2 == 1

        # i is the original index with z between the banks.
        def relabel(i):
            assert i != f.z
            return v + i if i < f.z else h - (i - f.z)

        self.relabel = relabel
        base = f.reduce(reserve=True)
        signs = list(base.forward)
        for name in self.forced:
            i = f.base[name]
            signs[i+6:i+8] = [False, False]
        pre = ([True]*3 + [not z for z in reversed(signs[f.z+1:])] +
               [False, True] + signs[:f.z-1] + [True, True, False, True, True, False])
        assert len(pre) == y
        tests = [({X}, {y}), ({X, y}, {A, b})]
        for j, (u, w) in enumerate(base.tests):
            left, right = {relabel(i) for i in u}, {relabel(i) for i in w}
            if j == t+l:
                tests.extend(((left, {g+3}), ({A}, right)))
            else:
                tests.append((left, right))
        # Reverse all directions and comparisons. Now the order with a
        # failed first test has the unique X pass in its last position.
        self.strip = Strip(tuple(not z for z in pre), tuple((w, u) for u, w in tests))

    def orders(self, true=None, choices=None):
        f, g, h, y, b = self.formula, self.g, self.h, self.y, self.b
        if true is not None and not self.forced <= true:
            raise ValueError('a forced variable is false')
        if choices is None:
            choices = [1] * (len(f.variables) + len(f.clauses))
        signals = iter(choices)
        vl, vh, cl, ch = [], [], [], []
        for name, i in f.base.items():
            s = next(signals) if true is None else 5 if name in true else 1
            seq = FORCED if name in self.forced else TEMPLATES[2][s]
            word = [self.relabel(i+j) for j in seq]
            vl.extend(word[:-4])
            vh[:0] = word[-4:]
        for clause, i in zip(f.clauses, f.starts):
            if true is None:
                s = next(signals)
            else:
                s = next(1+4*j for j, x in enumerate(clause) if (abs(x) in true) == (x > 0))
            word = [self.relabel(i+j) for j in reversed(TEMPLATES[3][s])]
            cl.extend(word[:4])
            ch[:0] = word[4:]
        bad = [y, X, A, g+2, h] + vl + [g, g+1] + vh + [F] + cl + ch + [g+3, b]
        flip = [X, y, b, A, g+2, h] + vl + [g, g+1] + vh + [F] + cl + ch + [g+3]
        good = [h] + vl + [X, g, y] + cl + [g+2, g+3, b, g+1, A] + vh + [F] + ch
        return bad[::-1], flip[::-1], good[::-1]

    def neighbor(self):
        signs = list(self.strip.forward)
        signs[self.b-1] = not signs[self.b-1]
        return Strip(tuple(signs), self.strip.tests)

    def check_solution(self, true):
        order = self.orders(true=true)[2]
        check_strip(self.strip, order)
        grid = Map(self.strip)
        stack = grid.lift(order)
        check_map(grid.labels(), stack)
        assert grid.read(stack) == order
        return stack

    def certificates(self):
        grid = Map(self.strip)
        n, word = grid.n, grid.labels()
        bad, flip, _ = self.orders()
        assert bad[-2:] == [X, self.y]
        order, hinge = last_exception(grid, bad, 0)
        alt = self.neighbor()
        check_strip(alt, flip)
        cut = grid.bases[self.b]
        assert reverse_cut(word, n, cut) == Map(alt).labels()
        alternate = grid.lift(flip)

        def repair(first, i):
            test = Strip(self.strip.forward, (first,) + self.strip.tests[1:])
            check_strip(test, bad)
            fixed = Map(test)
            assert fixed.widths == grid.widths
            repaired = fixed.labels()
            assert sum(u != v for u, v in zip(word, repaired)) == 16
            stack = fixed.lift(bad)
            check_map(repaired, stack)
            assert fixed.read(stack) == bad and i in (X, self.y)
            return stack

        # y is the rightmost physical pass. Its first aligned test
        # is reflected, so changing y repairs the prefix.
        ends = {X, self.y}
        pre = repair((set(), ends), self.y)
        post = repair((ends, set()), X)
        def shared(stack):
            return [i for i in stack if not 22 <= min(i % n, n-1-i % n) <= 29]
        assert shared(pre) == shared(post)
        assert grid.cell(X, 1, 7) in pre and 30 <= grid.cell(X, 1, 35) % n < n-30
        left = [i for i in pre if i % n < n-DROP]
        right = [i for i in post if i % n >= DROP]
        return dict(n=n, labels=word, exceptional=hinge, order=order, cut=cut,
                    alternate=alternate, overlap=[DROP, n-DROP], prefix=left, suffix=right)

    def verify(self, data):
        assert data['labels'] == Map(self.strip).labels()
        n = data['n']
        assert data['overlap'] == [DROP, n-DROP]
        assert n >= 60**2
        hits = replay(data, 2)
        assert hits == 2*self.strip.size
        # The copies at aligned column 35 in row B are even, so read
        # the order x before y, contradicting the required y before x.
        grid = Map(self.strip)
        cells = [grid.cell(i, 1, 35) for i in (X, self.y)]
        assert all(DROP <= i % n < n-DROP for i in cells)
        for k in ('prefix', 'suffix'):
            assert data[k].index(cells[0]) < data[k].index(cells[1])
        return hits


def regress():
    cases = 0
    for t, l in product(range(1, 4), repeat=2):
        f = Formula([tuple(1+(3*j+i)%t for i in range(3)) for j in range(l)])
        for mask in range(1 << t):
            forced = {i+1 for i in range(t) if mask >> i & 1}
            task = Ends(f, forced)
            for choice in product(*([[1, 5]]*t + [[1, 5, 9]]*l)):
                bad, flip, good = task.orders(choices=choice)
                check_strip(Strip(task.strip.forward, task.strip.tests[1:]), bad)
                check_strip(task.neighbor(), flip)
                # All ordinary links to clause occurrences are omitted
                # for this structural test of arbitrary choices.
                check_strip(Strip(task.strip.forward, task.strip.tests[:4+t+l]), good)
                cases += 1
    print('Checked', cases, 'strip template selections for the three orders.', flush=True)
    for clauses, forced, true in [
            ([(1, 1, 1)], (), {1}),
            ([(1, 1, 1), (-1, -1, -1)], (), None),
            ([(-1, -1, -1)], (), set()),
            ([(-1, -1, -1)], (1,), None),
            ([(1, -2, 3), (-1, 2, 3), (-3, 1, 2)], (1,), {1, 2, 3})]:
        task = Ends(Formula(clauses), forced)
        data = task.certificates()
        hits = task.verify(data)
        if true is not None:
            task.check_solution(true)
        print('Width', data['n'], 'overlap', data['n']-2*DROP, 'crossings', hits,
              'verified solution' if true is not None else 'negative formula', flush=True)


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true')
    parser.add_argument('--force', type=json.loads, default=[])
    args = parser.parse_args()
    common_cells()
    finite_window()
    if args.emit:
        task = Ends(Formula(json.load(sys.stdin)), args.force)
        data = task.certificates()
        task.verify(data)
        print(json.dumps(data))
    else:
        regress()


if __name__ == '__main__':
    main()
