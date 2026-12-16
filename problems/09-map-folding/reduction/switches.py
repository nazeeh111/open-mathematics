"""Fixed seam assignments. Switch a clause by exchanging two parallel cuts.

The layout is independent of the set of enabled clauses. With --emit
read a nonempty list of signed triples and number the distinct variable
names in sorted order. The default catalogue drops tautologies and uses
one representative per permutation class. --emit --ordered uses all
(2t)^3 ordered triples as in the theorem and Lean. The Family constructor
itself expects a nonempty list using precisely the names 1 through t.
"""

from itertools import combinations_with_replacement, product
import argparse
import json
import sys

from reduce_map import Formula, Map, Strip
from verify import check_map, check_strip


def all_triples(t):
    if t < 1:
        raise ValueError('at least one variable is needed')
    alphabet = [x for k in range(1, t+1) for x in (-k, k)]
    return [c for c in combinations_with_replacement(alphabet, 3)
            if not any(-x in c for x in c)]


def test(c, values):
    return any((abs(x) in values) == (x > 0) for x in c)


class Family:
    def __init__(self, t, clauses):
        m = len(clauses)
        self.t, self.clauses, self.m = t, clauses, m
        if not m or sorted({abs(x) for c in clauses for x in c}) != list(range(1, t+1)):
            raise ValueError('use consecutive variable names starting at 1')

        def name(x):
            return x + m if x > 0 else x - m

        fixed = []
        for j, (a, b, c) in enumerate(clauses, 1):
            helper = m + t + j
            fixed.append((-j, name(a), helper))
            fixed.append((-helper, name(b), name(c)))
        self.formula = Formula(fixed)
        self.base = self.formula.reduce(reserve=True)
        self.p = 10*t + 48*m + 1
        self.T = 3*t + 8*m + 1
        self.width = 28 + 30*self.T
        self.n = self.p*self.width - 2*(13*(t+2*m)+36*m)
        assert self.base.size == self.p and len(self.base.tests) == self.T

    def program(self, mask):
        if not 0 <= mask < 1 << self.m:
            raise ValueError('mask outside family')
        forward = list(self.base.forward)
        for j in range(self.m):
            if mask >> j & 1:
                assert forward[10*j+6] and forward[10*j+7]
                forward[10*j+6] = forward[10*j+7] = False
        return Strip(tuple(forward), self.base.tests)

    def witness(self, mask, values):
        # Variables 1,...,m enable the clauses. The next t are ordinary,
        # then one helper per clause.
        active = {i+1 for i in range(self.m) if mask >> i & 1}
        true = {x+self.m for x in values} | active
        for j in active:
            c = self.clauses[j-1]
            if not test(c, values):
                raise ValueError('an enabled clause is false')
            if not test(c[:1], values):
                true.add(self.m+self.t+j)
        original = self.formula.witness(true)
        changed = {}
        for j in active:
            i = 10*(j-1)
            changed[i+6], changed[i+8] = i+8, i+6
        return [changed.get(k, k) for k in original]

    def cuts(self, j):
        # Physical cut index is the column to the left of the cut.
        start = j*(10*self.width-26)
        left = start + 7*self.width - 18 - 1
        return left, left+self.width-4

    def six(self, j):
        return [r*(2*self.n-1) + (1 if r == 2 else 2)*c
                for r in range(3) for c in self.cuts(j)]

    def labels(self, mask):
        """Write a pass at a time, in physical row-major order."""
        from blocks import masks
        strip = self.program(mask)
        for r in range(3):
            for i in range(strip.size):
                word = 'GgG' + ''.join(('X' if i in x else 'Y' if i in y else 'Z') + 'gG'
                                         for x, y in strip.tests) + 'g'
                east, south = masks(word)
                bits = []
                for c in range(len(south)):
                    even = (c + r) % 2 == 0
                    col = len(south) - 1 - c if i % 2 else c
                    if c+1 < len(south):
                        digit = 7 - int(east[col-1]) if i % 2 else int(east[col])
                        bits.append('0' if bool(digit & (1 << r)) == even else '1')
                    elif i+1 < strip.size:
                        bits.append('0' if strip.forward[i] == (i % 2 == 0) else '1')
                    if r < 2:
                        bits.append('0' if bool(int(south[col]) & (1 << r)) == even else '1')
                yield ''.join(bits)

    def base_word(self):
        grid = Map(self.base)
        assert grid.n == self.n
        for j in range(self.m):
            assert self.cuts(j) == tuple(grid.bases[10*j+k]-1 for k in (7, 8))
        return grid.labels()

    def exchange(self, base, mask):
        w = list(base)
        for j in range(self.m):
            indices = self.six(j)
            assert ''.join(w[i] for i in indices) == '010101'
            if mask >> j & 1:
                for i in indices:
                    w[i] = '1' if w[i] == '0' else '0'
        return ''.join(w)


def check(t, physical):
    data = Family(t, all_triples(t))
    if physical:
        base = data.base_word()
    yes = certificates = 0
    for mask in range(1 << data.m):
        strip = data.program(mask)
        if physical:
            grid = Map(strip)
            word = grid.labels()
            assert word == data.exchange(base, mask)
            assert word == ''.join(data.labels(mask))
            assert sum(a != b for a, b in zip(base, word)) == 6*mask.bit_count()
        solved = False
        for choice in product((False, True), repeat=t):
            values = {i+1 for i, b in enumerate(choice) if b}
            if not all(test(c, values) for j, c in enumerate(data.clauses) if mask >> j & 1):
                continue
            order = data.witness(mask, values)
            check_strip(strip, order)
            if physical:
                stack = grid.lift(order)
                check_map(word, stack)
                assert grid.read(stack) == order
            solved = True
            certificates += 1
        yes += solved
    print('t =', t, 'with', data.m, 'switches,', data.n, 'columns,',
          1 << data.m, 'inputs,', yes, 'satisfiable,', certificates,
          'assignments, physical replay', physical, flush=True)
    return yes, certificates


def combined():
    # The mask changes neither the suffix order nor the position of
    # either exceptional feature. Small runs test these identities only.
    from promises import Construction, replay, reverse_cut
    f = Formula([(-1, -1, -1)])
    off = Construction(f, 3)
    on = Construction(f, 3, {1})
    a, b = off.certificates(), on.certificates()
    assert replay(a) == replay(b) == 2*off.strip.size
    assert all(a[key] == b[key] for key in ('n', 'overlap', 'suffix', 'cut', 'exceptional'))
    grid = Map(off.strip)
    word = a['labels']
    for k in (7, 8):
        word = reverse_cut(word, grid.n, grid.bases[k])
    assert word == b['labels']
    assert grid.bases[8] < a['overlap'][0]
    check_map(a['labels'], grid.lift(off.standard(set())))
    print('Checked the two cuts, fixed suffix, and all auxiliary orders on the switched pair.')


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true', help='read a JSON formula and write the MV word')
    parser.add_argument('--ordered', action='store_true', help='use all ordered triples as in Lean')
    args = parser.parse_args()
    if args.ordered and not args.emit:
        parser.error('--ordered requires --emit')
    if args.emit:
        f = Formula(json.load(sys.stdin))
        ids = {x: i+1 for i, x in enumerate(f.variables)}
        if args.ordered:
            alphabet = [x for k in range(1, len(ids)+1) for x in (-k, k)]
            possible = list(product(alphabet, repeat=3))
        else:
            possible = all_triples(len(ids))
        data = Family(len(ids), possible)
        patterns = set()
        for c in f.clauses:
            row = tuple(ids[abs(x)] if x > 0 else -ids[abs(x)] for x in c)
            patterns.add(row if args.ordered else tuple(sorted(row, key=lambda x: (abs(x), x))))
        mask = sum(1 << j for j, c in enumerate(possible) if c in patterns)
        for digits in data.labels(mask):
            sys.stdout.write(digits)
        sys.stdout.write('\n')
        return
    assert check(1, True) == (3, 4)
    assert check(2, False) == (879, 1024)
    combined()


if __name__ == '__main__':
    main()
