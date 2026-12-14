"""Reduction from SAT-UNSAT to minimal nonfoldability.

The full map folds iff both formulas are satisfiable. Its two maximal
proper column intervals both fold iff the first formula is satisfiable.
In that case every proper subrectangle folds. No assignments or orders
are inputs to the map problem. With --emit read two nonempty lists of
signed triples, as one JSON pair, and print the physical labels only.
"""

import argparse
from itertools import product
import json
import sys

from corners import CornerMap, GOOD, verify
from ends import Ends, F, FORCED
from blocks import TEMPLATES
from reduce_map import Formula, Strip
from verify import check_map, check_strip, raw_edges


class Inner:
    """Variable bank, three increasing stamps, reversed clause bank."""

    def __init__(self, formula, forced=()):
        self.formula = f = formula
        self.forced = frozenset(forced)
        if not self.forced <= f.base.keys():
            raise ValueError('unknown forced name')
        base = f.reduce(reserve=True)
        signs = list(base.forward)
        for v in self.forced:
            j = f.base[v]
            signs[j+6:j+8] = [False, False]
        z = f.z
        n = base.size + 2
        assert n % 2 == 1

        def relabel(i):
            assert i != z
            return i if i < z else n-1-(i-z-1)

        self.relabel = relabel
        tests = [({relabel(i) for i in p}, {relabel(j) for j in q}) for p, q in base.tests]
        # Four connecting edges at z-1 through z+2, both ends included.
        path = signs[:z-1] + [True]*4 + [not s for s in reversed(signs[z+1:])]
        self.strip = Strip(tuple(path), tuple(tests))
        assert self.strip.size == n

    def order(self, true=None, choices=None):
        f = self.formula
        if true is not None and not self.forced <= true:
            raise ValueError('a forced variable is false')
        it = iter(choices or ())
        vl, vh, cl, ch = [], [], [], []
        for v, b in f.base.items():
            k = next(it) if true is None else (5 if v in true else 1)
            seq = FORCED if v in self.forced else TEMPLATES[2][k]
            row = [b+i for i in seq]
            vl.extend(row[:-4])
            vh[:0] = row[-4:]
        for b, clause in zip(f.starts, f.clauses, strict=True):
            if true is None:
                k = next(it)
            else:
                k = next(1+4*j for j, x in enumerate(clause) if (abs(x) in true) == (x > 0))
            row = [self.relabel(b+i) for i in reversed(TEMPLATES[3][k])]
            cl.extend(row[:4])
            ch[:0] = row[4:]
        order = vl + [f.z] + cl + [f.z+1] + vh + [f.z+2] + ch
        assert order[0] == 0 and order[-1] == self.strip.size-1
        return order


class Nested:
    """Substitute the odd strip for f, at index two of the outer path."""

    def __init__(self, inner, outer):
        self.inner = inner
        self.outer = outer
        u, v = inner.strip, outer.strip
        self.extra = e = u.size-1
        assert e % 2 == 0 and F == 2
        self.g, self.b, self.y = outer.g+e, outer.b+e, outer.y+e

        def move(s):
            assert F not in s
            return {i if i < F else i+e for i in s}

        outer_tests = [(move(a), move(b)) for a, b in v.tests]
        # The outer strip is already reversed. Reverse the insert too.
        inner_tests = [({i+F for i in b}, {i+F for i in a}) for a, b in u.tests]
        self.strip = Strip(v.forward[:F] + tuple(not d for d in u.forward) + v.forward[F:],
                           tuple(outer_tests + inner_tests))
        self.solution = None

    def neighbor(self):
        return Ends.neighbor(self)

    def orders(self, true=None, choices=None):
        if self.solution is None:
            raise ValueError('provide a solution of the inner formula to construct orders')
        interior = self.inner.order(true=self.solution)
        check_strip(self.inner.strip, interior)
        ans = []
        for word in self.outer.orders(true=true, choices=choices):
            seq = []
            for i in word:
                if i == F:
                    seq.extend(F+j for j in reversed(interior))
                else:
                    seq.append(i if i < F else i+self.extra)
            ans.append(seq)
        return tuple(ans)


def construct(pair, forced=((), ())):
    u, v = (Formula(c) for c in pair)
    task = Nested(Inner(u, forced[0]), Ends(v, forced[1]))
    grid = CornerMap(task)
    t = len(u.variables)+len(v.variables)
    l = len(u.clauses)+len(v.clauses)
    assert grid.n == (10*t + 14*l + 12)*(26 + 30*(3*t+l+4))-26*t-36*l-16
    return grid


def check_interval(grid):
    """Map all incidences of the interior rectangle to the smaller strip.

    In addition to the inner tests, this rectangle has all-neutral
    test slots for the outer formula. It has only D heads.
    """
    task = grid.task
    w = task.inner.strip
    num = len(task.outer.strip.tests)-1
    bounds = (grid.starts[F], grid.starts[F+w.size])
    assert bounds[0] > 0 and bounds[1] < grid.n
    assert grid.strip.forward[F:F+w.size-1] == tuple(not x for x in w.forward)
    for i in range(w.size):
        assert grid.heads[F+i] == 'D'
        assert grid.old.words[F+i] == 'GgG' + 'ZgG'*num + ''.join(
            ('Y' if i in a else 'X' if i in b else 'Z')+'gG' for a,b in w.tests) + 'g'
    # Read the actual induced physical labels independently of the outer
    # edges, checking the dimensions and parity after translation.
    left, right = bounds
    width = right-left
    assert left % 2 == width % 2 == 0
    chosen = [(a, b, p) for a,b,p in raw_edges(grid.labels())
              if left <= a % grid.n < right and left <= b % grid.n < right]
    assert len(chosen) == 5*width-3
    def shift(u):
        return u//grid.n*width + u%grid.n-left
    got = {(shift(a),shift(b),p) for a,b,p in chosen}
    from blocks import masks
    from corners import HEAD
    expected = set()
    for i in range(w.size):
        word = grid.old.words[F+i]
        east, south = masks(word[1:])
        h,v = HEAD['D']
        def cell(r,c):
            return shift(grid.cell(F+i,r,c))
        for j, d in enumerate(h+'7'+east):
            for r in range(3):
                a,b = cell(r,j), cell(r,j+1)
                expected.add((a,b,j%2) if int(d)>>r & 1 else (b,a,j%2))
        for j, d in enumerate(v+south):
            for r in range(2):
                a,b = cell(r,j), cell(r+1,j)
                expected.add((a,b,2+r) if int(d)>>r & 1 else (b,a,2+r))
        if i+1 < w.size:
            c = 0 if i%2 else len(v+south)-1
            for r in range(3):
                a,b = cell(r,c), shift(grid.cell(F+i+1,r,0 if i%2 else
                                            grid.starts[F+i+2]-grid.starts[F+i+1]-1))
                expected.add((a,b,1) if w.forward[i] == bool((r+c)%2) else (b,a,1))
    assert expected == got
    return width


def check_templates():
    tested = 0
    for t,l in product(range(1,4), repeat=2):
        f = Formula([tuple(1+(3*j+i)%t for i in range(3)) for j in range(l)])
        for mask in range(1 << t):
            inner = Inner(f, [i+1 for i in range(t) if mask >> i & 1])
            # Drop the occurrence tests when trying arbitrary templates.
            template = Strip(inner.strip.forward, inner.strip.tests[:t+l+1])
            for choice in product(*([[1,5]]*t+[[1,5,9]]*l)):
                check_strip(template, inner.order(choices=choice))
                tested += 1
    print(tested, 'insert orders verified', flush=True)


def examples():
    sat = [(1,1,1)]
    unsat = sat+[(-1,-1,-1)]
    for (a,x),(b,y) in product([(sat,{1}),(unsat,None)],repeat=2):
        grid = construct((a,b))
        w = check_interval(grid)
        if x is not None:
            grid.task.solution = x
            verify(grid.certificates())
            if y is not None:
                check_map(grid.labels(), grid.lift(grid.task.orders(true=y)[2], GOOD))
        print('Inner and outer satisfiability', x is not None, y is not None,
              'width', grid.n, 'interior width', w, flush=True)


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true')
    if parser.parse_args().emit:
        print(construct(json.load(sys.stdin)).labels())
    else:
        check_templates()
        examples()


if __name__ == '__main__':
    main()
