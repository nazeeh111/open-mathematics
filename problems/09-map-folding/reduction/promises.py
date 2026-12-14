"""Physical witnesses for the strengthened reduction.

The default regressions use short runs to exercise the construction.
With --emit, read signed triples as JSON from stdin and write the
instance, one order with a designated hinge, two agreeing orders of
overlapping submaps and a fold after reversing one column cut.
Use --require-power K to enforce the quantitative width bound.
See padding.py and long_replay.cpp for full power-padded examples.
"""

import argparse
from itertools import combinations
import json
import sys

from blocks import TEMPLATES
from local import Case
from reduce_map import Formula, Map, Strip
from verify import check_map, check_order, check_strip, raw_edges


# Row-major in AXa, followed by row-major in AYa, offset by 48.
WINDOW = (
    48, 0, 16, 64, 80, 32, 33, 81, 65, 17, 20, 19, 18, 66, 69, 23,
    24, 72, 71, 70, 86, 54, 55, 56, 8, 7, 53, 50, 2, 3, 4, 5,
    51, 52, 6, 9, 57, 87, 73, 25, 26, 74, 90, 42, 41, 89, 88, 40,
    45, 93, 77, 29, 13, 61, 60, 12, 28, 76, 92, 44, 43, 91, 75, 27,
    11, 59, 62, 14, 30, 78, 94, 46, 47, 95, 79, 31, 15, 63, 58, 10,
    22, 68, 67, 21, 1, 49, 37, 83, 84, 38, 39, 85, 82, 34, 35, 36,
)


def finite_window():
    trial = Case('one hinge')
    trial.copy('AXa')
    trial.copy('AYa')
    word = WINDOW
    assert sorted(word) == list(range(96))
    assert word[:6] == (48, 0, 16, 64, 80, 32)
    end = word.index(47)
    assert word[end:end + 6] == (47, 95, 79, 31, 15, 63)
    rank = {v: j for j, v in enumerate(word)}
    hits = set()
    for a, b, _ in trial.edges:
        assert rank[a] < rank[b]
    for (a, b, p), (u, v, q) in combinations(trial.edges, 2):
        if p == q and ((rank[a] < rank[u] < rank[b]) != (rank[a] < rank[v] < rank[b])):
            hits.add(tuple(sorted([min(a, b), min(u, v)])))
    assert hits == {(1, 39), (9, 39), (39, 49), (39, 57)}


def last_exception(grid, order, index):
    """The only X pass of this test is last, all other passes precede it."""
    strip = grid.strip
    assert strip.tests[index][0] == {order[-1]}
    old = strip.tests
    u, w = old[index]
    # For all other slots, get the standard order via an auxiliary
    # comparison with X,Y interchanged. This keeps every width fixed.
    reversed_test = Strip(strip.forward, old[:index] + ((w, u),) + old[index+1:])
    check_strip(reversed_test, order)
    aux = Map(reversed_test)
    assert aux.widths == grid.widths
    stack = aux.lift(order)
    slot = 3 * (index + 1)
    before = 3 * sum(starts[slot] for starts in grid.starts)
    after = 3 * sum(starts[slot+1] for starts in grid.starts)
    groups = ([order[-1]], order[:-1])

    def expand(seq):
        for a in seq:
            arm, b = divmod(a, 48)
            r, c = divmod(b, 16)
            assert 0 < c < 15
            group = groups[arm]
            for i in (group if (r + c) % 2 == 0 else reversed(group)):
                base = grid.starts[i][slot]
                col = c - 1
                if grid.words[i][slot] != 'Z':
                    cols = [col]
                elif col == 1:
                    assert arm == 1
                    cols = (3, 2, 1) if r == 1 else (1, 2, 3)
                else:
                    cols = [col + 2 * (col > 1)]
                for j in cols:
                    yield grid.cell(i, r, base + j)

    end = WINDOW.index(47)
    a = grid.starts[order[-1]][slot] + 6
    hinge = sorted(grid.cell(order[-1], 2, c) for c in [a, a+1])
    changed = (stack[:before] + list(expand(WINDOW[6:end])) +
               stack[after:] + list(expand(WINDOW[end+6:])))
    return changed, hinge


class Construction:
    def __init__(self, formula, gap=1, forced=frozenset()):
        if gap < 1 or gap % 2 != 1:
            raise ValueError('the inserted run must have odd positive length')
        if not set(forced) <= formula.base.keys():
            raise ValueError("a forced variable does not occur")
        self.forced = frozenset(forced)
        self.formula = formula
        z = formula.z
        self.run = list(range(z, z + gap))
        self.x = x = z + gap
        self.first_clause = x + 4
        self.starts = [b + gap + 3 for b in formula.starts]
        original = formula.reduce()
        t = len(formula.variables) + len(formula.clauses)
        self.test = t + 1

        def move(g):
            assert z not in g
            return {i if i < z else i + gap + 3 for i in g}

        tests = [(move(u), move(w)) for u, w in original.tests]
        lower, upper = tests[t]
        tests[t:t+1] = [(lower, {x+1}), ({x}, upper)]
        edges = (original.forward[:z-1] + (True,) * (gap + 1) +
                 (False, False, True, True) + original.forward[z+1:])
        edges = list(edges)
        for name in self.forced:
            i = formula.base[name]
            assert edges[i+6:i+8] == [True, True]
            edges[i+6:i+8] = [False, False]
        self.strip = Strip(tuple(edges), tuple(tests))

    def parts(self, true=None):
        """Without an assignment use fixed choices in all blocks."""
        if true is not None and not self.forced <= true:
            raise ValueError('a selected variable must be true')
        vl, vh, cl, ch = [], [], [], []
        for v, b in self.formula.base.items():
            sig = 5 if true is not None and v in true else 1
            order = (0, 3, 2, 1, 4, 9, 8, 7, 6, 5) if v in self.forced else TEMPLATES[2][sig]
            part = [b + i for i in order]
            vl.extend(part[:-4])
            vh[0:0] = part[-4:]
        for b, clause in zip(self.starts, self.formula.clauses):
            if true is None:
                sig = 1
            else:
                sig = next(4*j + 1 for j, a in enumerate(clause) if (abs(a) in true) == (a > 0))
            part = [b + i for i in reversed(TEMPLATES[3][sig])]
            cl.extend(part[:4])
            ch[0:0] = part[4:]
        return vl, vh, cl, ch

    def standard(self, true=None):
        vl, vh, cl, ch = self.parts(true)
        x = self.x
        return vl + self.run + cl + [x+2, x+1, x] + vh + [x+3] + ch

    def relaxed(self):
        vl, vh, cl, ch = self.parts()
        x = self.x
        assert ch[-1] == self.first_clause
        return vl + vh + self.run + cl + ch[:-1] + [x+2, x+3, ch[-1], x+1, x]

    def neighbor(self, grid):
        """Reverse only the strip arrow between x and x+1."""
        x = self.x
        vl, vh, cl, ch = self.parts()
        order = vl + self.run + [x] + vh + [x+2, x+3] + cl + ch + [x+1]
        e = self.strip.forward
        assert not e[x]
        other = Strip(e[:x] + (True,) + e[x+1:], self.strip.tests)
        check_strip(other, order)
        cut = grid.bases[x+1]
        assert reverse_cut(grid.labels(), grid.n, cut) == Map(other).labels()
        return cut, grid.lift(order)

    def defect(self, grid):
        return last_exception(grid, self.relaxed(), self.test)

    def overlap(self, grid):
        order = self.standard()
        # Share each cut that is feasible in the whole order. At occurrence
        # tests keep all stamps of the prefix in the X part. In the suffix
        # the run precedes the first clause stamp, so it too is in X.
        rank = {a: j for j, a in enumerate(order)}
        stacks = []
        for part in ([v for v in order if v < self.x],
                     [v for v in order if v >= self.formula.z]):
            cuts = {}
            for k in range(self.test + 1):
                w = self.strip.tests[k][1]
                cut = min(rank[i] for i in w)
                cuts[k] = sum(rank[i] < cut for i in part)
            stacks.append(grid.lift_passes(part, cuts))
        first = grid.bases[self.formula.z]
        end = grid.bases[self.x]
        return first, end, *stacks

    def certificates(self):
        grid = Map(self.strip)
        word = grid.labels()
        order, hinge = self.defect(grid)
        first, end, left, right = self.overlap(grid)
        cut, alternate = self.neighbor(grid)
        return dict(n=grid.n, labels=word, exceptional=hinge, order=order,
                    overlap=[first, end], prefix=left, suffix=right,
                    cut=cut, alternate=alternate)


def reverse_cut(word, n, k):
    """Complement just the bits joining columns k-1 and k."""
    assert 0 < k < n
    bits = list(word)
    for r in range(3):
        j = r * (2*n-1) + (k-1) * (2 if r < 2 else 1)
        bits[j] = '1' if bits[j] == '0' else '0'
    return ''.join(bits)


def check_overlap(n, first, end, k):
    if type(k) != int or k < 2 or not (0 < first < end < n):
        raise ValueError('invalid overlap or exponent')
    if (first + n - end) ** k > n:
        raise ValueError('overlap is too short for the requested exponent')


def replay(data, power=None):
    """Check the physical orders, including the width promise if requested."""
    n, bits = data['n'], data['labels']
    first, end = data['overlap']
    if power is not None:
        check_overlap(n, first, end, power)
    assert len(bits) == 5*n - 3
    check_map(reverse_cut(bits, n, data['cut']), data['alternate'])
    exceptional = data['exceptional']
    small, big = exceptional
    assert 2*n <= small < big < 3*n and big == small + 1
    edges = list(raw_edges(bits))
    drop = [(a, b, p) for a, b, p in edges if sorted((a, b)) == exceptional]
    (a, b, p), = drop
    assert p == 1
    order = data['order']
    check_order(3*n, order, (e for e in edges if e not in drop))
    rank = {x: j for j, x in enumerate(order)}
    assert rank[a] < rank[b]
    hits = [(u, v) for u, v, q in edges if q == p and (u, v) != (a, b) and
            (rank[a] < rank[u] < rank[b]) != (rank[a] < rank[v] < rank[b])]
    assert hits and all(u < n and v < n for u, v in hits)

    def restriction(word, keep):
        ids = {v: j for j, v in enumerate(x for x in range(3*n) if keep(x))}
        check_order(len(ids), [ids[v] for v in word],
                    ((ids[a], ids[b], p) for a, b, p in edges if a in ids and b in ids))

    for miss in [0, 2]:
        restriction([x for x in order if x // n != miss], lambda x: x // n != miss)
    assert 0 < first < end < n
    left, right = data['prefix'], data['suffix']
    restriction(left, lambda x: x % n < end)
    restriction(right, lambda x: x % n >= first)
    assert [x for x in left if x % n >= first] == [x for x in right if x % n < end]
    return len(hits)


def regression():
    for clauses, d, true in [
            ([(1, 1, 1)], 1, {1}),
            ([(1, 1, 1), (-1, -1, -1)], 7, None),
            ([(1, -2, 3), (-1, 2, 3), (-3, 1, 2)], 5, {1, 2, 3})]:
        task = Construction(Formula(clauses), d)
        data = task.certificates()
        hits = replay(data)
        assert hits == 2 * task.strip.size
        try:
            replay(data, power=2)
        except ValueError as error:
            assert 'too short' in str(error)
        else:
            raise AssertionError('short example passed a full width promise')
        if true is not None:
            order = task.standard(true)
            check_strip(task.strip, order)
            check_map(data['labels'], Map(task.strip).lift(order))
        print('Short example, width', data['n'], 'overlap', data['overlap'],
              'crossings at the designated edge', hits, flush=True)


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true')
    parser.add_argument('--gap', type=int, default=1)
    parser.add_argument('--require-power', type=int, metavar='K')
    args = parser.parse_args()
    if not args.emit and (args.gap != 1 or args.require_power is not None):
        parser.error('use --emit to supply a formula and request a gap or exponent')
    finite_window()
    if args.emit:
        data = Construction(Formula(json.load(sys.stdin)), args.gap).certificates()
        replay(data, args.require_power)
        data['verifiedExponent'] = args.require_power
        print(json.dumps(data))
    else:
        regression()


if __name__ == '__main__':
    main()
