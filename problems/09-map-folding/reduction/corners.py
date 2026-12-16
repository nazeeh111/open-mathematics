"""Two bottom corners carry the only crossing pairs.

Each emitted instance includes the input, an order respecting every
label, and an order for the bottom two rows. Removing either bottom corner
from the first order gives a fold. The other three choices of the two
corner orientations are folded by the moves in repair(). All numbers
for cells are zero-based row-major indices of the entire physical grid.
The field cut is the column on the right, one past the paper's cut.
"""

import argparse
from bisect import bisect_right
from pathlib import Path
import json
import sys

from blocks import masks
from ends import Ends
from reduce_map import Formula, Map, Strip
from verify import check_map, check_order, check_strip, raw_edges


# Internal longitudinal and transverse arrow masks. The alignment
# parity at the first column of every block is even.
HEAD = {
    'D': ('4550', '10003'),
    'I': ('10', '203'),
    'J': ('40', '103'),
}

# Row-major numbers within each block, concatenated by block.
# I is the head of y. J is the head of x.
GOOD = (
    4,17,28,41,52,57,44,33,20,9,14,23,38,47,62,34,45,58,59,60,61,
    46,35,36,37,22,10,11,12,13,8,7,6,1,0,5,2,19,32,31,30,43,56,55,
    54,49,50,51,40,25,24,39,48,53,42,29,18,15,26,27,16,3,21,
)
NEAR = (
    4,17,26,29,20,9,14,23,32,21,31,22,10,11,12,13,8,7,6,1,0,5,2,
    19,28,27,24,25,16,15,18,3,30,
)
LOWER = (
    4,17,26,29,20,9,14,10,11,12,13,8,7,6,1,0,2,3,5,23,21,22,19,
    16,15,18,32,31,28,27,24,25,30,
)
FLIP = (
    4,17,26,29,20,9,14,23,32,30,31,22,10,11,12,13,8,7,6,1,0,5,2,
    19,28,25,24,27,18,15,16,3,21,
)


def repair(order, a, b, left, right):
    """Reverse both arrows at each selected corner, moving only it."""
    out = list(order)
    i, j = out.index(a), out.index(b)
    assert i < j
    if left and right:
        out[i], out[j] = b, a
    elif left:
        out.insert(j, a)
        del out[i]
    elif right:
        del out[j]
        out.insert(i+1, b)
    return out


def check_edges(n, order, edges, left, right, ends=()):
    """The only crossings are the horizontal and vertical corner pairs."""
    check_order(n, order, [e for e in edges if left not in e[:2]])
    check_order(n, order, [e for e in edges if right not in e[:2]])
    pos = {x: j for j, x in enumerate(order)}
    assert all(pos[a] < pos[b] for a, b, _ in edges)
    x = [(a, b, p) for a, b, p in edges if left in (a, b)]
    y = [(a, b, p) for a, b, p in edges if right in (a, b)]
    assert {p for _, _, p in x} == {p for _, _, p in y} == {0, 3}
    assert len(x) == len(y) == 2
    for a, b, p in x:
        for c, d, q in y:
            if p == q:
                assert pos[a] < pos[c] < pos[b] < pos[d]
    for l, r in [(True, False), (False, True), (True, True)]:
        changed = [(b, a, p) if (l and left in (a,b)) or (r and right in (a,b))
                   else (a, b, p) for a, b, p in edges]
        seq = repair(order, left, right, l, r)
        check_order(n, seq, changed)
        if ends:
            ranks = {v: k for k, v in enumerate(seq)}
            assert sorted(ends, key=ranks.__getitem__) == ends
            assert all(not ranks[a] < ranks[i] < ranks[b]
                       for a, b, p in changed if p == 0 for i in ends)


def small_heads():
    """Check the four lists independently of the long passes."""
    for word, seq in [('DIDJD', GOOD), ('DJI', NEAR), ('DJI', LOWER), ('DIJ', FLIP)]:
        edges, groups, initial = [], [], []
        base = 0
        for name in word:
            h, v = HEAD[name]
            m = len(v)
            def edge(a, b, page, d):
                edges.append((a, b, page) if d else (b, a, page))
            for j, digit in enumerate(h):
                for r in range(3):
                    a = base + r*m+j
                    edge(a, a+1, j % 2, int(digit) & (1 << r))
            for j, digit in enumerate(v):
                for r in range(2):
                    a = base + r*m+j
                    edge(a, a+m, r+2, int(digit) & (1 << r))
            groups.append([base+r*m+m-1 for r in range(3)])
            initial.append([base+r*m for r in range(3)])
            base += 3*m
        if seq == GOOD:
            for r in range(3):
                edge(initial[2][r], initial[4][r], 1, r != 1)
        ranks = {v: k for k, v in enumerate(seq)}
        ends = [g[r] for r in range(3) for g in groups[::(-1)**r]]
        assert sorted(ends, key=ranks.__getitem__) == ends
        assert all(not ranks[a] < ranks[i] < ranks[b]
                   for a, b, p in edges if p == 0 for i in ends)
        if seq == NEAR:
            check_edges(base, seq, edges, 21, 30, ends)
        elif seq == LOWER:
            top = {i for g, k in zip(initial, word) for i in range(g[0], g[0]+len(HEAD[k][1]))}
            check_order(base, seq, [e for e in edges if top.isdisjoint(e[:2])])
        else:
            check_order(base, seq, edges)


class CornerMap:
    def __init__(self, task, alternate=False):
        self.task = task
        src = task.neighbor() if alternate else task.strip
        self.strip = Strip(src.forward, src.tests[1:])
        self.old = Map(self.strip)
        self.heads, self.starts = [], []
        self.n = 0
        for i, w in enumerate(self.old.widths):
            head = 'J' if i == 0 else 'I' if i == task.y else 'D'
            self.heads.append(head)
            self.starts.append(self.n)
            self.n += w-7+len(HEAD[head][1])
        self.starts.append(self.n)
        incidences = sum(len(s)+len(w) for s, w in self.strip.tests)
        assert self.n == self.strip.size * (26 + 30*len(self.strip.tests)) - 2*incidences - 4

    def cell(self, i, r, c):
        return r*self.n + (self.starts[i+1]-1-c if i % 2 else self.starts[i]+c)

    def labels(self):
        east, south = [], []
        for i, name in enumerate(self.heads):
            h, v = HEAD[name]
            a, b = masks(self.old.words[i][1:])
            h, v = h+'7'+a, v+b
            assert len(v) % 2 == 0
            if i % 2:
                east.extend(7-int(d) for d in reversed(h))
                south.extend(map(int, reversed(v)))
            else:
                east.extend(map(int, h))
                south.extend(map(int, v))
            if i < self.task.y:
                # The join is homogeneous in physical MV coordinates.
                east.append(2 if self.strip.forward[i] == (i%2 == 0) else 5)
        assert len(east)+1 == len(south) == self.n
        word = []
        for r in range(3):
            for c in range(self.n):
                for bit in ([east[c]] if c+1 < self.n else []) + ([south[c]] if r < 2 else []):
                    word.append(str(((r+c)%2) ^ 1 ^ ((bit >> r) & 1)))
        return ''.join(word)

    def lift(self, order, seq):
        """Use the standard lift after the heads and a packet per D."""
        check_strip(self.strip, order)
        y = self.task.y
        if seq == GOOD:
            i = order.index(y)
            assert order[i:i+3] == [y,self.task.g,0]
            assert self.task.g-1 in order[i+3:]
            parts = [order[:i], [y], [self.task.g], [0], order[i+3:]]
            heads = 'DIDJD'
        else:
            assert order[-2:] == ([y,0] if seq == FLIP else [0,y])
            parts = [order[:-2], order[-2:-1], order[-1:]]
            heads = 'DIJ' if seq == FLIP else 'DJI'

        cells = []
        for part, head in zip(parts, heads, strict=True):
            w = len(HEAD[head][1])
            for r in range(3):
                for c in range(w):
                    group = []
                    for i in (part if (r+c)%2 == 0 else reversed(part)):
                        assert self.heads[i] == head
                        group.append(self.cell(i, r, c))
                    cells.append(group)
        out = [i for j in seq for i in cells[j]]
        for u in self.old.lift(order)[21*self.strip.size:]:
            r, k = divmod(u, self.old.n)
            i = bisect_right(self.old.bases, k)-1
            c = k-self.old.bases[i]
            if i%2 == 0:
                c += len(HEAD[self.heads[i]][1])-7
            out.append(r*self.n+self.starts[i]+c)
        return out

    def certificates(self):
        bad, flip, _ = self.task.orders()
        alt = CornerMap(self.task, True)
        return dict(n=self.n, labels=self.labels(), order=self.lift(bad, NEAR),
                    lower=[i for i in self.lift(bad, LOWER) if i >= self.n],
                    cut=self.starts[self.task.b], alternate=alt.lift(flip, FLIP))


def check_alternate(n, edges, cut, order):
    """Flip all three hinges joining columns cut-1 and cut."""
    if type(cut) is not int or not 0 < cut < n:
        raise ValueError('cut must be the right column of an internal boundary')
    changed = []
    rows = []
    for a, b, p in edges:
        if {a%n, b%n} == {cut-1, cut}:
            assert a//n == b//n and p == (cut-1)%2
            rows.append(a//n)
            a, b = b, a
        changed.append((a,b,p))
    assert sorted(rows) == [0,1,2]
    check_order(3*n, order, changed)


def verify(data):
    n, word, seq = data['n'], data['labels'], data['order']
    assert type(n) is int and n >= 4 and len(word) == 5*n-3
    assert all(type(i) is int for key in ('order', 'lower', 'alternate') for i in data[key])
    edges = list(raw_edges(word))
    check_alternate(n, edges, data['cut'], data['alternate'])
    a, b = 2*n, 3*n-1
    check_edges(3*n, seq, edges, a, b)
    # The first g begins at aligned column 3 on the two end passes.
    assert seq.index(n+3) < seq.index(2*n-4)
    lower = data['lower']
    assert sorted(lower) == list(range(n,3*n))
    check_order(2*n, [x-n for x in lower],
                [(u-n,v-n,p) for u,v,p in edges if min(u,v)>=n])


def examples():
    for clauses, forced, true in [
            ([(1,1,1)], (), {1}),
            ([(1,1,1),(-1,-1,-1)], (), None),
            ([(-1,-1,-1)], (1,), None),
            ([(1,-2,3),(-1,2,3),(-3,1,2)], (1,), {1,2,3})]:
        task = Ends(Formula(clauses), forced)
        grid = CornerMap(task)
        t, l = len(task.formula.variables), len(task.formula.clauses)
        assert grid.n == (10*t + 14*l + 10)*(26 + 30*(3*t+l+3))-26*t-36*l-16
        data = grid.certificates()
        verify(data)
        if true is not None:
            stack = grid.lift(task.orders(true=true)[2], GOOD)
            check_map(data['labels'], stack)
            assert stack.index(grid.n+3) > stack.index(2*grid.n-4)
            if clauses == [(1,1,1)]:
                for invalid in (0, grid.n):
                    try:
                        verify({**data, 'cut': invalid, 'alternate': stack})
                    except ValueError as err:
                        assert 'internal boundary' in str(err)
                    else:
                        raise AssertionError('accepted a nonexistent cut')
                for k, wrong in [(data['cut'], stack), (data['cut']+1, data['alternate'])]:
                    try:
                        check_alternate(grid.n, list(raw_edges(data['labels'])), k, wrong)
                    except ValueError as err:
                        assert 'arrow or nesting' in str(err)
                    else:
                        raise AssertionError('accepted the wrong alternate order')
                print('Rejected both nonexistent boundaries and both mismatched orders.', flush=True)
        print(grid.n, 'columns, two crossing pairs, three corner repairs,',
              'lower rows and cut verified,', 'full solution' if true is not None
              else 'negative formula', flush=True)


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tex', type=Path, help='compare constants to the LaTeX')
    parser.add_argument('--emit', action='store_true')
    parser.add_argument('--force', type=json.loads, default=[])
    args = parser.parse_args()
    small_heads()
    if args.tex:
        from audit_print import read_heads
        assert read_heads(args.tex) == (HEAD, (GOOD, NEAR, LOWER, FLIP))
    if args.emit:
        data = CornerMap(Ends(Formula(json.load(sys.stdin)), args.force)).certificates()
        verify(data)
        print(json.dumps(data))
    else:
        examples()


if __name__ == '__main__':
    main()
