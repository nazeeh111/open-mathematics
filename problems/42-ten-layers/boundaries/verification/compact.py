"""Independent prefix formula for testing the four-position ending reduction.

This generator uses the full set of matchings before the final two rows.
Its only prescribed row is the completed, labelled first matching.
"""
from itertools import combinations


def require(test, why):
    if not test:
        raise ValueError(why)


class Ending:
    def __init__(self, n, depth):
        require(3 <= n <= 18 and 3 <= depth <= 11, "instance size")
        self.n = n
        self.variables = 1
        self.rows = [(1,)]
        self.layers = []
        self.final = {k: self.new() for k in range(1, n)}
        self.pairing = {k: self.new() for k in range(1, n)}
        self.role = {i: self.new() for i in range(1, n-1)}
        self.role[0], self.role[n-1] = 1, -1
        for k in range(1, n-1):
            self.add(-self.final[k], -self.final[k+1])
        for _ in range(depth-3):
            g = {}
            for i in range(n):
                for j in range(i, n):
                    g[i, j] = g[j, i] = self.new()
            for i in range(n):
                row = [g[i, j] for j in range(n)]
                self.add(*row)
                for a, b in combinations(row, 2):
                    self.add(-a, -b)
            self.layers.append(g)

    def new(self):
        self.variables += 1
        return self.variables

    def add(self, *literals):
        if 1 in literals:
            return
        row = dict.fromkeys(v for v in literals if v != -1)
        if not any(-a in row for a in row):
            self.rows.append(tuple(row))

    def word(self, x):
        n = self.n
        bits = [1 if x & (1 << i) else -1 for i in range(n)]
        require(0 <= x < 1 << n, "width")
        require(all(bits[i] <= bits[i+1] for i in range(0, n-1, 2)), "outside first image")
        k = n-x.bit_count()
        require(bits != sorted(bits), "already sorted")
        active = range(bits.index(1), n-bits[::-1].index(-1))
        for layer in self.layers:
            after = bits[:]
            for i in active:
                after[i] = self.new()
            for i in active:
                a, y = bits[i], after[i]
                # An idle or a partner outside the active window leaves the bit fixed.
                for j in range(n):
                    b, g = bits[j], layer[i, j]
                    if i == j or j not in active:
                        self.add(-g, -a, y)
                        self.add(-g, a, -y)
                    elif i < j:
                        self.add(-g, -y, a)
                        self.add(-g, -y, b)
                        self.add(-g, y, -a, -b)
                    else:
                        self.add(-g, y, -a)
                        self.add(-g, y, -b)
                        self.add(-g, -y, a, b)
                # A rising bit uses a lower wire, and a falling bit a higher wire.
                self.add(a, -y, *(layer[i, j] for j in active if j < i))
                self.add(-a, y, *(layer[i, j] for j in active if j > i))
            bits = after
        f, t = self.final[k], self.pairing[k]
        for i, y in enumerate(bits):
            ok = -y if i < k else y
            if not k-2 <= i <= k+1:
                self.add(f, ok)
            else:
                self.add(f, ok, self.role[i] if i < k else -self.role[i])
                if i == k-2:
                    self.add(f, ok, self.final[k-1])
                if i == k+1:
                    self.add(f, ok, self.final[k+1])
        left = (bits[k-1], bits[k-2] if k > 1 else -1)
        right = (bits[k], bits[k+1] if k+1 < n else 1)
        for selector, order in ((t, right), (-t, right[::-1])):
            for a, b in zip(left, order):
                self.add(f, selector, a, b)
                self.add(f, selector, -a, -b)

    def dimacs(self):
        body = ["p cnf %d %d" % (self.variables, len(self.rows))]
        body += [" ".join(map(str, (*row, 0))) for row in self.rows]
        return ("\n".join(body)+"\n").encode("ascii")


def build(width, depth, words):
    formula = Ending(width, depth)
    require(len(set(words)) == len(words), "repeated input")
    for word in words:
        formula.word(word)
    return formula
