"""Generate sorting-suffix formulas, independently of the SAT solver.

Internally wires are 0-based. Bit i of a word is on wire i. A positive
DIMACS literal 1 is a reserved true constant, -1 is false. Every prefix
calculation uses only the networks in this directory.
"""
from itertools import combinations
from pathlib import Path

from check import read_network
from projections import free, require

ROOT = Path(__file__).resolve().parent
CASES = {"B4": (18, 4, 10), "G506": (18, 4, 10),
         "C456": (18, 4, 10), "C488": (18, 4, 10), "C488c": (18, 4, 10)}


def case(name):
    n, k, d = CASES[name]
    return n, read_network(ROOT / f"networks/{name}.txt", n, k), d


def outputs(n, prefix):
    """Enumerate the ternary choices 00, 01, 11 on each first pair."""
    state = {0}
    for a, b in prefix[0]:
        state = {x | y for x in state for y in (0, 1 << b, (1 << a) | (1 << b))}
    for i in free(prefix[0], n):
        state |= {x | (1 << i) for x in state}
    for row in prefix[1:]:
        for i, j in row:
            a, b = 1 << i, 1 << j
            state = {x ^ (a | b) if x & a and not x & b else x for x in state}
    return state


def chain(words, n):
    """Choose a relabeling with many fixed leading zeros and trailing ones.

    Each path from 0 to all-ones goes through words of increasing weight,
    adding one bit at a time. A path through x earns one point per word
    contained in x and per word containing x. The optimum affects speed
    only. The caller checks the required chain directly.
    """
    dp = {0: (0, ())}
    for x in sorted(words - {0}, key=lambda x: (x.bit_count(), x)):
        gain = sum(int(x & y == y) + int(x & y == x) for y in words)
        best = max(((dp[x ^ (1 << i)][0] + gain, (i,) + dp[x ^ (1 << i)][1])
                    for i in range(n) if (x >> i) & 1 and x ^ (1 << i) in dp),
                   default=None)
        if best:
            dp[x] = best
    return dp[(1 << n)-1][1]


def relabel(words, order):
    n = len(order)
    require(sorted(order) == list(range(n)), "not a permutation")
    permuted = {sum(((x >> i) & 1) << j for j, i in enumerate(order)) for x in words}
    require(all((1 << n) - (1 << j) in permuted for j in range(n+1)),
            "missing sorted word after relabeling")
    return permuted


def window(x, n):
    """Return the half-open interval from the first one through the last zero."""
    l = (x & -x).bit_length()-1
    r = (x ^ ((1 << n)-1)).bit_length()
    return (l, r) if 0 <= l < r else (0, 0)


class Formula:
    def var(self):
        self.variables += 1
        return self.variables

    def add(self, *args):
        if 1 not in args:
            self.clauses.append(tuple(dict.fromkeys(a for a in args if a != -1)))

    def edge(self, t, i, j):
        return self.gates.get((t, min(i, j), max(i, j)), -1)

    def __init__(self, n, d):
        require(d >= 2, "need at least two suffix layers")
        self.n, self.d = n, d
        self.variables = 1
        self.clauses = [(1,)]
        self.gates = {}
        self.incident = {}
        for t in range(d):
            width = 1 if t == d-1 else 3 if t == d-2 else n
            for i, j in combinations(range(n), 2):
                if j-i <= width:
                    self.gates[t, i, j] = self.var()
        for t in range(d):
            for i in range(n):
                row = [self.edge(t, i, j) for j in range(n) if self.edge(t, i, j) != -1]
                self.incident[t, i] = row
                for a, b in combinations(row, 2):
                    self.add(-a, -b)
        for (t, i, j), g in self.gates.items():
            if t == d-1:
                # No two adjacent final idles.
                self.add(*self.incident[t, i], *self.incident[t, j])
                continue
            self.add(-g, -self.edge(t+1, i, j))
            if t == d-2:
                if j-i == 3:
                    self.add(-g, self.edge(t+1, i, i+1))
                    self.add(-g, self.edge(t+1, j-1, j))
                if j-i == 2:
                    self.add(-g, self.edge(t+1, i, i+1), self.edge(t+1, j-1, j))

    def route(self, t, i, partners):
        return [self.edge(t, i, j) for j in partners]

    def intermediate(self, t, l, r, b):
        if t == self.d-2:
            # Only the two positions at the 0/1 boundary can be transposed.
            z = self.var()
            self.add(-z, self.gates[t+1, b-1, b])
            return {i: z if i == b-1 else -z if i == b else -1 if i < b else 1
                    for i in range(l, r)}
        return {i: self.var() for i in range(l, r)}

    def add_word(self, x):
        l, r = window(x, self.n)
        if l == r:
            return
        b = self.n - x.bit_count()
        old = {i: 1 if x >> i & 1 else -1 for i in range(l, r)}
        for t in range(self.d-1):
            new = self.intermediate(t, l, r, b)
            for i in range(l, r):
                # A changed bit needs an appropriate partner inside the window.
                self.add(-old[i], new[i], *self.route(t, i, range(i+1, r)))
                self.add(old[i], -new[i], *self.route(t, i, range(l, i)))
            for i, j in combinations(range(l, r), 2):
                g = self.edge(t, i, j)
                if g == -1:
                    continue
                a, c, u, v = old[i], old[j], new[i], new[j]
                self.add(-g, -u, a)
                self.add(-g, -u, c)
                self.add(-g, u, -a, -c)
                self.add(-g, v, -a)
                self.add(-g, v, -c)
                self.add(-g, -v, a, c)
                self.add(-g, -u, v)
            old = new

    def dump(self, stream):
        print("p cnf", self.variables, len(self.clauses), file=stream)
        for c in self.clauses:
            print(*c, 0, file=stream)


def instance(n, prefix, depth, order=None):
    words = outputs(n, prefix)
    if order is None:
        order = chain(words, n)
    states = relabel(words, order)

    def key(x):
        a, b = window(x, n)
        return b-a, x

    f = Formula(n, depth-len(prefix))
    for x in sorted(states, key=key):
        f.add_word(x)
    return f, order, len(states)


if __name__ == "__main__":
    import sys
    if len(sys.argv) != 2 or sys.argv[1] not in CASES:
        sys.exit("usage: python3 suffix.py CASE > case.cnf, with CASE in " + " ".join(CASES))
    formula, _, _ = instance(*case(sys.argv[1]))
    formula.dump(sys.stdout)
