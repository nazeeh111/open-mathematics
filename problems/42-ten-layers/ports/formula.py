"""Regenerate the SAT instances with both opening rows free."""
from itertools import combinations


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def ordered(n, x):
    return x == (1 << n) - (1 << (n-x.bit_count()))


class Formula:
    def __init__(self, n, d):
        require(n >= 4 and d >= 4, "instance size")
        self.n, self.d = n, d
        self.nv = 1
        self.clauses = [(1,)]
        m = n//2
        self.rows = []
        for t in range(d-1):
            g = {}
            for i in range(n):
                for j in range(i, n):
                    if t == 0 and not (i < m and j >= n-m or i == j == m and n % 2):
                        continue
                    if t == d-2 and j-i > 3:
                        continue
                    g[i, j] = g[j, i] = self.new()
            self.rows.append(g)
            for i in range(n):
                choices = [g[i, j] for j in range(n) if (i, j) in g]
                self.add(*choices)
                for a, b in combinations(choices, 2):
                    self.add(-a, -b)
        # The second copy of an opening pair can be erased.
        p, q = self.rows[:2]
        for (i, j), a in p.items():
            if i < j:
                self.add(-a, -q[i, j])
        self.final = f = {k: self.new() for k in range(1, n)}
        for k in range(1, n-1):
            self.add(-f[k], -f[k+1])
        # Exactly distance minus one of the two inward block links.
        for (i, j), a in self.rows[-1].items():
            if j == i+1:
                self.add(-a, -f[j])
            elif j == i+2:
                self.add(-a, f[i+1], f[j])
            elif j == i+3:
                self.add(-a, f[i+1])
                self.add(-a, f[j])

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        if 1 in lits:
            return
        clause = dict.fromkeys(a for a in lits if a != -1)
        if not any(-x in clause for x in clause):
            self.clauses.append(tuple(clause))

    def absent(self, x):
        n, m = self.n, self.n//2
        p, q = self.rows[:2]
        miss = self.new()
        bad = [((x >> i) & 1) != int(i >= n-m) for i in range(n)]
        inverted = [(i, j) for i in range(n) for j in range(i+1, n)
                    if (x >> i) & 1 and not (x >> j) & 1]
        second = [q[e] for e in inverted]
        first = [p[e] for e in inverted if e in p]
        # A word ordered in both layers is its own preimage.
        self.add(-miss, *first, *second)
        if not first:
            return miss
        inside = [self.new() for _ in range(n)]
        if n % 2:
            self.add(-inside[m])
        for i in range(m):
            for j in range(n-m, n):
                self.add(-p[i, j], -inside[i], inside[j])
                self.add(-p[i, j], inside[i], -inside[j])
        forced = []
        for i in range(n):
            other = [j for j in range(n) if (i < n-m) == (j < n-m) and bad[i] != bad[j]]
            if bad[i]:
                w = self.new()
                forced.append(w)
                self.add(-w, inside[i])
                for j in other:
                    self.add(-w, -q[i, j])
            else:
                self.add(-inside[i], *(q[i, j] for j in other))
            for j in other:
                self.add(-q[i, j], -inside[i], inside[j])
        self.add(-miss, *second, *forced)
        return miss

    def item(self, x):
        n = self.n
        require(0 <= x < 1 << n and not ordered(n, x), "cut word")
        skip = self.absent(x)
        k = n-x.bit_count()
        before = [1 if x >> i & 1 else -1 for i in range(n)]
        active = range(before.index(1), n-before[::-1].index(-1))
        for g in self.rows[2:]:
            after = before[:]
            for i in active:
                u, v = before[i], self.new()
                after[i] = v
                for j, w in enumerate(before):
                    if (i, j) not in g:
                        continue
                    a = g[i, j]
                    if i == j or j not in active:
                        self.add(-a, -u, v)
                        self.add(-a, u, -v)
                    elif i < j:
                        self.add(-a, -v, u)
                        self.add(-a, -v, w)
                        self.add(-a, v, -u, -w)
                    else:
                        self.add(-a, v, -u)
                        self.add(-a, v, -w)
                        self.add(-a, -v, u, w)
                self.add(u, -v, *(g[i, j] for j in active if j < i and (i, j) in g))
                self.add(-u, v, *(g[i, j] for j in active if j > i and (i, j) in g))
            before = after
        for i, u in enumerate(before):
            self.add(skip, self.final[k] if i in (k-1, k) else -1, -u if i < k else u)

    def decode(self, assignment):
        n = self.n
        return [tuple((i, j) for i in range(n) for j in range(i+1, n)
                      if g.get((i, j), 0) in assignment) for g in self.rows] + [
            tuple((k-1, k) for k, var in self.final.items() if var in assignment)]

    def dimacs(self):
        rows = ["p cnf %d %d" % (self.nv, len(self.clauses))]
        rows.extend(" ".join(map(str, (*c, 0))) for c in self.clauses)
        return ("\n".join(rows)+"\n").encode("ascii")


def generate(n, d, words):
    require(len(words) == len(set(words)), "duplicate")
    f = Formula(n, d)
    for word in words:
        f.item(word)
    return f
