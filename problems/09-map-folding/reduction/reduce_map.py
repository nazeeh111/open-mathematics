"""3-CNF -> stamp strip with comparisons -> MV labels of a three-row map.

Run with a JSON list of signed triples on stdin. By default, stdout is
just the row-major label word (east, then south at each cell, 0 = M).
With --reserve, keep the two slots for every variable as in the Lean reduction.
With --true '[...]' also construct and check a fold for the given assignment.
"""

import argparse
from collections import defaultdict
from dataclasses import dataclass
import json
import sys

from blocks import GUARD, JOINT, TEMPLATES, masks, offsets


@dataclass(frozen=True)
class Strip:
    forward: tuple  # entry i says whether i precedes i+1
    tests: tuple    # pairs (X,Y) of disjoint sets, requiring X below Y

    @property
    def size(self):
        return len(self.forward) + 1

    def __post_init__(self):
        for x, y in self.tests:
            if x & y or any(i < 0 or i >= self.size for i in x | y):
                raise ValueError('invalid stamp comparison')


class Formula:
    def __init__(self, clauses):
        if not clauses or any(len(c) != 3 or any(type(x) != int or x == 0 for x in c)
                              for c in clauses):
            raise ValueError('expected a nonempty list of three-literal clauses')
        self.clauses = clauses
        self.variables = sorted({abs(x) for c in clauses for x in c})
        self.base = {v: 10 * i for i, v in enumerate(self.variables)}
        self.z = 10 * len(self.variables)
        self.starts = [self.z + 1 + 14 * j for j in range(len(clauses))]

    def signal(self, literal):
        return self.base[abs(literal)] + (1 if literal > 0 else 5)

    def reduce(self, reserve=False):
        tests = []
        signs = []
        for b in self.base.values():
            signs.extend('+--++-++-')
            signs.append('+' if b + 10 < self.z else '-')  # toward next, or from z
            tests.append(({b}, set(range(b + 1, b + 10))))
        occurrences = defaultdict(set)
        for b, clause in zip(self.starts, self.clauses):
            signs.append('+' if b == self.z + 1 else '-')  # from z, or toward previous
            signs.extend('-++--++--+--+')
            tests.append((set(range(b + 1, b + 14)), {b}))
            for j, lit in enumerate(clause):
                occurrences[lit].add(b + 1 + 4 * j)
        tests.append(({b + 11 for b in self.starts}, {b + 7 for b in self.base.values()}))
        # Empty right sides are vacuous. Lean uses the order negative, positive.
        names = ([x for v in self.variables for x in (-v, v)] if reserve else occurrences)
        tests.extend(({self.signal(lit)}, occurrences[lit]) for lit in names)
        return Strip(tuple(d == '+' for d in signs), tuple(tests))

    def witness(self, true):
        """Return the stamp order for a satisfying set of true variable names."""
        lo_v, hi_v, lo_c, hi_c = [], [], [], []
        for v, b in self.base.items():
            w = [b + i for i in TEMPLATES[2][5 if v in true else 1]]
            lo_v.append(w[:-4])
            hi_v.append(w[-4:])
        for b, clause in zip(self.starts, self.clauses):
            good = [j for j, x in enumerate(clause) if (abs(x) in true) == (x > 0)]
            if not good:
                raise ValueError('the assignment fails a clause')
            w = [b + i for i in reversed(TEMPLATES[3][1 + 4 * good[0]])]
            lo_c.append(w[:4])
            hi_c.append(w[4:])
        parts = lo_v + lo_c + hi_v[::-1] + hi_c[::-1]
        return [self.z] + [i for part in parts for i in part]

    def decode(self, order):
        """Decode an ordinary strip, defaulting unused choices to false.

        For a strip with designated variables use projection.decode.
        """
        rank = {x: i for i, x in enumerate(order)}
        return {v for v, b in self.base.items() if rank[b + 1] < rank[b + 7]}


class Map:
    def __init__(self, strip):
        self.strip = strip
        self.words, self.starts, self.bases, self.widths = [], [], [], []
        self.n = 0
        for i in range(strip.size):
            word = 'GgG' + ''.join(('X' if i in x else 'Y' if i in y else 'Z') + 'gG'
                                  for x, y in strip.tests) + 'g'
            self.words.append(word)
            self.starts.append(list(offsets(word)))
            self.bases.append(self.n)
            width = len(masks(word)[1])
            self.widths.append(width)
            self.n += width

    def cell(self, i, r, c):
        if i % 2:
            c = self.widths[i] - 1 - c
        return r * self.n + self.bases[i] + c

    def labels(self):
        east, south = [], []
        for i, word in enumerate(self.words):
            h, v = masks(word)
            if i % 2:  # reverse columns and transport the arrows
                east.extend(7 - int(d) for d in reversed(h))
                south.extend(map(int, reversed(v)))
            else:
                east.extend(map(int, h))
                south.extend(map(int, v))
            if i + 1 < self.strip.size:
                # End of the first arm of the join, in aligned coordinates.
                c = 0 if i % 2 else self.widths[i] - 1
                forward = self.strip.forward[i]
                east.append(sum(1 << r for r in range(3)
                                if forward == ((r + c) % 2 == 0)))
        assert len(east) + 1 == len(south) == self.n
        bits = []
        for r in range(3):
            for c in range(self.n):
                mountain = (r + c) % 2 == 0  # when the arrow points east/south
                if c + 1 < self.n:
                    bits.append('0' if bool(east[c] & (1 << r)) == mountain else '1')
                if r < 2:
                    bits.append('0' if bool(south[c] & (1 << r)) == mountain else '1')
        return ''.join(bits)

    def lift(self, order):
        """Lift a valid stamp order, using only the two finite positive words."""
        return self.lift_passes(order, {})

    def lift_passes(self, order, cuts):
        """Lift the listed passes, allowing specified valid cuts in that submap."""
        out = []
        rank = {x: j for j, x in enumerate(order)}

        def append_group(ids, r, c, slot, triple=None):
            if not ids:
                return
            start = self.starts[ids[0]][slot]
            for i in (ids if (r + c + start) % 2 == 0 else reversed(ids)):
                base = self.starts[i][slot]
                if self.words[i][slot] != 'Z':
                    cols = [c]
                elif c == triple:
                    cols = range(c, c + 3) if r != 1 else range(c + 2, c - 1, -1)
                else:
                    cols = [c + 2 * (c > triple)]
                out.extend(self.cell(i, r, base + j) for j in cols)

        for slot, kind in enumerate(self.words[0]):
            if kind in 'Gg':
                for a in GUARD:
                    r, c = divmod(a, 7)
                    append_group(order, 2 - r if kind == 'g' else r, c, slot)
            else:
                test = slot // 3 - 1
                x, y = self.strip.tests[test]
                limit = min((rank[i] for i in y if i in rank), default=len(order))
                cut = cuts.get(test, limit)
                if not 0 <= cut <= limit or any(rank[i] >= cut for i in x if i in rank):
                    raise ValueError('violated comparison')
                groups = (order[:cut], order[cut:])
                for a in JOINT:
                    side, b = divmod(a, 42)
                    r, c = divmod(b, 14)
                    append_group(groups[side], r, c, slot, (7, 1)[side])
        return out

    def read(self, stack):
        """The B cell at aligned column 7 is even in every pass."""
        rank = {x: j for j, x in enumerate(stack)}
        return sorted(range(self.strip.size), key=lambda i: rank[self.cell(i, 1, 7)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--true', type=json.loads, help='JSON list of true variable names')
    parser.add_argument('--reserve', action='store_true', help='keep both signs of every variable')
    args = parser.parse_args()
    formula = Formula(json.load(sys.stdin))
    grid = Map(formula.reduce(reserve=args.reserve))
    word = grid.labels()
    if args.true is None:
        print(word)
    else:
        from verify import check_map, check_strip
        order = formula.witness(set(args.true))
        check_strip(grid.strip, order)
        stack = grid.lift(order)
        check_map(word, stack)
        if grid.read(stack) != order:
            raise ValueError('stamp readout disagrees with witness')
        print(json.dumps(dict(n=grid.n, labels=word, stack=stack)))


if __name__ == '__main__':
    main()
