"""Local comparison of any two incomparable words in a cut image.

The two formulas seek a counterexample when two or three layers remain.
Wire indices are zero based. No SAT solver is used for verification.
"""
from itertools import combinations
from suffix import Formula
from projections import require, sorts, read, apply
from transfer import network
from intervals import mirror_merge

CASES = {"Distance2": 2, "Distance3": 3}


def at_least(f, bits, quota):
    """One-way counters. Output t implies at least t true inputs so far."""
    prev = [1] + [-1]*quota
    for k, bit in enumerate(bits, 1):
        for t in reversed(range(1, min(quota, k)+1)):
            g = f.var()
            f.counters.append((g, prev[t], bit, prev[t-1]))
            f.add(-g, prev[t], bit)
            f.add(-g, prev[t], prev[t-1])
            prev[t] = g
    return prev[quota]


class Bound(Formula):
    def __init__(self, depth, excess=1):
        self.paths = {}
        self.counters = []
        self.variables = 1
        self.clauses = [(1,)]
        self.d = depth
        k = (1 << depth) - 1
        self.n = n = 2*k
        self.gates = {(t, i, j): self.var() for t in range(depth)
                      for i, j in combinations(range(n), 2) if j-i < 1 << (depth-t)}
        for t in range(depth):
            for i in range(n):
                edges = [self.edge(t, i, j) for j in range(n) if j != i]
                for a, b in combinations((v for v in edges if v != -1), 2):
                    self.add(-a, -b)
        for (t, i, j), g in self.gates.items():
            if t+1 < depth:
                self.add(-g, -self.edge(t+1, i, j))
            if t == depth-2 and j-i == 2:
                self.add(-g, self.edge(t+1, i, i+1), self.edge(t+1, j-1, j))
            if t == depth-2 and j-i == 3:
                self.add(-g, self.edge(t+1, i, i+1))
                self.add(-g, self.edge(t+1, j-1, j))
        self.bits = [[self.var() for _ in range(n)] for _ in range(depth)]
        self.bits.append([-1]*k + [1]*k)
        left = right = None
        for t in reversed(range(depth)):
            left = self.track(False, left, t+1)
            right = self.track(True, right, t+1)
            x, y = self.bits[t:t+2]
            size = 1 << (depth-t)
            for i in range(n):
                if i <= k-size:
                    self.add(-x[i])
                if i >= k+size-1:
                    self.add(x[i])
                self.add(-x[i], y[i], *self.route(t, i, range(i+1, n)))
                self.add(x[i], -y[i], *self.route(t, i, range(i)))
            for i, j in combinations(range(n), 2):
                g = self.edge(t, i, j)
                if g == -1:
                    continue
                self.add(-g, -y[i], x[i])
                self.add(-g, -y[i], x[j])
                self.add(-g, y[i], -x[i], -x[j])
                self.add(-g, y[j], -x[i])
                self.add(-g, y[j], -x[j])
                self.add(-g, -y[j], x[i], x[j])
                # Only require path certificates for comparisons swapping this word.
                for s in range(i+1, j):
                    self.add(-g, -x[i], x[j], right(i, s), left(j, s))
        flags = []
        for p in range(1, k+1):
            gap = max(0, (1 << depth)+excess-2*p)
            if k+gap+p <= n:
                flags.append(at_least(self, [-a for a in self.bits[0][k+gap:]], p))
        self.add(*flags)

    def track(self, high, later, t):
        """A true variable certifies that one extreme path reaches the threshold."""
        n = self.n
        size = 1 << (self.d-t)
        data = {}

        def get(i, s):
            if high:
                return 1 if s <= i else -1 if s >= i+size else data[i, s]
            return 1 if s >= i else -1 if s <= i-size else data[i, s]

        for i in range(n):
            partners = range(i+1, min(n, i+size)) if high else range(max(0, i+1-size), i)
            for s in partners:
                g = data[i, s] = self.var()
                self.paths[g] = t, high, i, s
                self.add(-g, later(i, s), *self.route(t, i, partners))
                for j in partners:
                    self.add(-g, -self.edge(t, i, j), later(j, s))
        return get


def instance(name):
    f = Bound(CASES[name])
    return f, tuple(range(f.n)), 1


def diameter(words):
    words = sorted(words)
    return max(((x ^ y).bit_count() for x, y in combinations(words, 2) if x & ~y),
               default=0)


def sharp(h):
    """Set every variable from an actual equality example, without a solver."""
    f = Bound(h, excess=0)
    m = 1 << h
    offset = (f.n-m)//2
    full = mirror_merge(h)
    require(sorts(m, full), "bad mirror merge")
    net = tuple(tuple((i+offset, j+offset) for i, j in row) for row in full[-h:])
    values = {1: True}
    word = [0]*offset + [1]*(m//2) + [0]*(m//2) + [1]*offset
    for (t, i, j), g in f.gates.items():
        values[g] = (i, j) in net[t]
    for row, data in zip(net, f.bits):
        values.update(zip(data, map(bool, word)))
        word = apply([row], word)
    require(word == sorted(word), "bad suffix")
    for g, (t, high, pos, s) in f.paths.items():
        for row in net[t:]:
            for i, j in row:
                if pos in (i, j):
                    pos = j if high else i
                    break
        values[g] = pos >= s if high else pos <= s

    def truth(v):
        return values[abs(v)] == (v > 0)

    for g, old, bit, prev in f.counters:
        values[g] = truth(old) or (truth(bit) and truth(prev))
    require(set(values) == set(range(1, f.variables+1)), "incomplete assignment")
    require(all(any(map(truth, c)) for c in f.clauses), "equality example rejected")


def audit():
    from suffix import outputs
    for h in (2, 3):
        sharp(h)
    for n in range(3, 19):
        p = read(n)
        for h in range(1, n.bit_length()):
            require(diameter(outputs(n, p[:-h])) <= 1 << h, "distance control")
    p = network("merge18", 18, 11)
    require(sorts(18, p) and diameter(outputs(18, p[:-4])) == 16, "sharp distance")
    print("Incomparable-word distances checked on solved widths and 18-input witnesses")


if __name__ == "__main__":
    audit()
