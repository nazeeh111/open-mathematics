"""Fixed three-literal formulas routing a list of occurrences.

Run without options to verify the construction. Use --instance with a
JSON list of signed triples on stdin to write the fixed clauses and
their control bits. Pad by repeating the first clause. The map compiler
in projection.py can be used on the result, with large output sizes.
"""

import argparse
from itertools import permutations, product
import json
import sys

from projection import project, sat, witness
from reduce_map import Formula
from verify import check_strip


def settings(perm):
    """Return straight (0) or exchanged (1) for a fixed order of switches.

    Input wire i must reach output wire perm[i]. Color the permutation
    edges red and blue around the alternating cycles of pairs of inputs
    and pairs of outputs. Parallel edges are permitted.
    """
    n = len(perm)
    if n < 2 or n & (n-1) or sorted(perm) != list(range(n)):
        raise ValueError('expected a permutation of a power of two of size at least two')
    if n == 2:
        return [perm[0]]
    inv = [0]*n
    for i, j in enumerate(perm):
        inv[j] = i
    color = [None]*n
    for i in range(n):
        if color[i] is not None:
            continue
        color[i] = 0
        stack = [i]
        while stack:
            a = stack.pop()
            for b in (a ^ 1, inv[perm[a] ^ 1]):
                if color[b] is None:
                    color[b] = 1-color[a]
                    stack.append(b)
                assert color[b] != color[a]
    middle = [[None]*(n//2) for _ in range(2)]
    for i, j in enumerate(perm):
        middle[color[i]][i//2] = j//2
    return (color[::2] + settings(middle[0]) + settings(middle[1])
            + [color[inv[i]] for i in range(0, n, 2)])


def network(inputs, switch):
    n = len(inputs)
    if n == 2:
        return list(switch(*inputs))
    first = [switch(inputs[i], inputs[i+1]) for i in range(0, n, 2)]
    children = [network([p[j] for p in first], switch) for j in range(2)]
    return [x for pair in zip(*children) for x in switch(*pair)]


def simulate(n, control):
    choices = iter(control)
    exits = network(range(n), lambda x, y: (y, x) if next(choices) else (x, y))
    assert next(choices, None) is None
    return exits


def eq_if(key, x, y):
    """Literal key implies x = y."""
    return [(-key, -x, y), (-key, x, -y)]


def gates(key, x, y, u, v):
    return (eq_if(-key, x, u) + eq_if(-key, y, v) +
            eq_if(key, y, u) + eq_if(key, x, v))


def exclusive(key, x, y):
    """y is the exclusive or of x and key."""
    return [(-key, -x, -y), (-key, x, y), (key, -x, y), (key, x, -y)]


class Network:
    def __init__(self, m):
        if m <= 0 or m & (m-1):
            raise ValueError('clause count must be a positive power of two')
        self.m = m
        n = self.n = 4*m
        self.k = n*(n.bit_length()-1)-n//2
        self.last = 0
        self.eq = self.reserve(n-1)
        self.control = self.reserve(self.k)
        self.negative = self.reserve(3*m)
        self.inputs = self.reserve(n)
        self.clauses = []
        self.moves = []
        for key, x, y in zip(self.eq, self.inputs, self.inputs[1:]):
            self.clauses.extend(eq_if(key, x, y))

        def add_switch(x, y):
            u, v = self.reserve(2)
            key = self.control[len(self.moves)]
            self.moves.append((key, x, y, u, v))
            self.clauses.extend(gates(key, x, y, u, v))
            return u, v

        self.exit = network(self.inputs, add_switch)
        self.test = self.reserve(3*m)
        for key, x, y in zip(self.negative, self.exit, self.test):
            self.clauses.extend(exclusive(key, x, y))
        for i in range(0, 3*m, 3):
            self.clauses.append(tuple(self.test[i:i+3]))
        assert len(self.moves) == self.k
        assert self.last == 2*n-1+3*self.k+6*m
        assert len(self.clauses) == 2*n-2+8*self.k+13*m

    def reserve(self, count):
        self.last += count
        return list(range(self.last-count+1, self.last+1))

    def width(self):
        t, l = self.last, len(self.clauses)
        return (10*t+1+14*l)*(28+30*(3*t+l+1))-26*t-36*l

    def encode(self, clauses):
        if len(clauses) != self.m:
            raise ValueError('clause count should match the network')
        if any(len(clause) != 3 or any(type(x) is not int or x == 0 for x in clause)
               for clause in clauses):
            raise ValueError('expected nonzero signed names in triples')
        seq = [x for c in clauses for x in c]
        perm = sorted(range(len(seq)), key=lambda i: abs(seq[i]))
        group = [abs(seq[i]) for i in perm] + [None]*self.m
        perm.extend(range(3*self.m, self.n))
        same = [int(a == b and a is not None) for a, b in zip(group, group[1:])]
        bits = same + settings(perm) + [int(x < 0) for x in seq]
        pins = dict(zip(self.eq + self.control + self.negative, bits, strict=True))
        return group, pins

    def assign(self, pins, values):
        """The deterministic extension to all signal variables."""
        data = dict(pins)
        data.update(zip(self.inputs, values, strict=True))
        for key, x, y, u, v in self.moves:
            data[u], data[v] = (data[y], data[x]) if data[key] else (data[x], data[y])
        for key, x, y in zip(self.negative, self.exit, self.test):
            data[y] = data[x] ^ data[key]
        assert len(data) == self.last
        return {i for i, bit in data.items() if bit}


def unit_checks():
    for b, x, y, u, v in product(range(2), repeat=5):
        true = {i+1 for i, z in enumerate((b, x, y, u, v)) if z}
        assert sat(gates(1, 2, 3, 4, 5), true) == ((u, v) == ((y, x) if b else (x, y)))
        assert sat(exclusive(1, 2, 3), true) == (y == (b ^ x))
        assert sat(eq_if(1, 2, 3), true) == (not b or x == y)
    tested = 0
    for n in (2, 4, 8):
        for p in permutations(range(n)):
            exits = simulate(n, settings(p))
            assert all(exits[p[i]] == i for i in range(n))
            tested += 1
    print('Verified the gate truth tables and', tested, 'permutations')


def exhaustive():
    n = Network(2)
    good = hits = 0
    for seq in product((-2, -1, 1, 2), repeat=6):
        clauses = [seq[:3], seq[3:]]
        group, pins = n.encode(clauses)
        solved = False
        for a in (set(), {1}, {2}, {1, 2}):
            true = n.assign(pins, [int(x in a) for x in group])
            assert sat(n.clauses, true) == sat(clauses, a)
            if sat(clauses, a):
                solved = True
                hits += 1
        good += solved
    print('4096 ordered formulas,', good, 'satisfiable,', hits, 'satisfying assignments')


def integrated():
    for m in (1, 2, 4, 8):
        n = Network(m)
        f = Formula(n.clauses)
        zero = dict.fromkeys(n.eq + n.control + n.negative, 0)
        true = n.assign(zero, [1]*n.n)
        assert sat(n.clauses, true)
        check_strip(project(f, zero), witness(f, zero, true))
        data = [[i+1, -1, i+2] for i in range(m)]
        group, pins = n.encode(data)
        x = set(range(1, m+2, 2))
        true = n.assign(pins, [int(j in x) for j in group])
        assert sat(n.clauses, true)
        check_strip(project(f, pins), witness(f, pins, true))
        print(m, 'clauses,', len(pins), 'bits,', f.z+1+14*len(n.clauses),
              'stamps, predicted width', n.width())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', action='store_true')
    args = parser.parse_args()
    if args.instance:
        data = json.load(sys.stdin)
        if not data:
            data = [[1, -1, 1]]
        n = Network(1 << (len(data)-1).bit_length())
        _, pins = n.encode(data + [data[0]]*(n.m-len(data)))
        print(json.dumps(dict(clauses=n.clauses, pins=pins, width=n.width())))
    else:
        unit_checks()
        exhaustive()
        integrated()


if __name__ == '__main__':
    main()
