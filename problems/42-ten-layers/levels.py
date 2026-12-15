"""Sorting on all but a specified number of Hamming levels."""
from itertools import combinations, product
from pathlib import Path

from check import read_network
from controls import run, transpose
from projections import apply, errors, masks, matchings, read, require, sorts
from suffix import Formula, chain, outputs, relabel, window


class Levels(Formula):
    def __init__(self, n, d, holes):
        self.variables = 1
        self.clauses = [(1,)]
        self.gates = {}
        self.n, self.d = n, d
        self.skip = [None] + [self.var() for _ in range(n-1)]
        for subset in combinations(self.skip[1:], holes+1):
            self.add(*(-v for v in subset))
        for t in range(d):
            blocks = 1 << (d-t)
            for i, j in combinations(range(n), 2):
                if j-i >= blocks + holes:
                    continue
                g = self.gates[t, i, j] = self.var()
                between = self.skip[i+1:j+1]
                for group in combinations(between, blocks):
                    self.add(-g, *group)
                if t+1 == d:
                    self.add(-g, *(-v for v in between))
        for t in range(d):
            for i in range(n):
                neighbors = [self.edge(t, i, j) for j in range(n)
                             if self.edge(t, i, j) != -1]
                for a, b in combinations(neighbors, 2):
                    self.add(-a, -b)
        for (t, i, j), g in self.gates.items():
            self.add(-g, -self.edge(t+1, i, j))

    def constrain(self, x):
        lo, hi = window(x, self.n)
        if lo == hi:
            return
        boundary = self.n - x.bit_count()
        y = {i: 1 if x >> i & 1 else -1 for i in range(lo, hi)}
        for t in range(self.d):
            z = {i: self.var() for i in y}
            for i in y:
                self.add(-y[i], z[i], *self.route(t, i, range(i+1, hi)))
                self.add(y[i], -z[i], *self.route(t, i, range(lo, i)))
            for i, j in combinations(y, 2):
                g = self.edge(t, i, j)
                if g == -1:
                    continue
                self.add(-g, -z[i], y[i])
                self.add(-g, -z[i], y[j])
                self.add(-g, z[i], -y[i], -y[j])
                self.add(-g, z[j], -y[i])
                self.add(-g, z[j], -y[j])
                self.add(-g, -z[j], y[i], y[j])
                self.add(-g, -z[i], z[j])
            y = z
        for i in y:
            self.add(self.skip[boundary], -y[i] if i < boundary else y[i])


def generate(n, prefix, d, holes):
    require(0 <= holes < n and len(prefix) < d, "invalid missing-level budget")
    domain = outputs(n, prefix)
    order = chain(domain, n)
    X = relabel(domain, order)
    f = Levels(n, d-len(prefix), holes)
    for x in sorted(X, key=lambda x: (window(x, n)[1]-window(x, n)[0], x)):
        f.constrain(x)
    return f, order, len(X)

ROOT = Path(__file__).resolve().parent
CASES = {"Levels5": ("four18", 5, 3), "Levels6": ("four18", 6, 3)}


def instance(name):
    file, prefix, skipped = CASES[name]
    net = read_network(ROOT / f"networks/{file}.txt", 18, 11)
    return generate(18, net[:prefix], 10, skipped)


def failures(n, domain, tail):
    for row in tail:
        domain = {run(row, x) for x in domain}
    return {n - x.bit_count() for x in domain if window(x, n) != (0, 0)}


def verify_model(n, domain, tail, skipped):
    """Prune, simulate and test a positive assignment without a SAT solver."""
    order = chain(domain, n)
    X = relabel(domain, order)
    states = X
    clean = []
    for step, row in enumerate(transpose(tail, order), 1):
        keep = tuple((a, b) for a, b in row
                     if any(x >> a & 1 and not x >> b & 1 for x in states)
                     and (step < len(tail) or any(k not in skipped for k in range(a+1, b+1))))
        states = {run(keep, x) for x in states}
        clean.append(keep)
    require(failures(n, states, ()) <= skipped, "projection lost a required level")

    f = Levels(n, len(clean), len(skipped))
    values = [False, True] + [k in skipped for k in range(1, n)]
    for (t, i, j), var in f.gates.items():
        require(var == len(values), "level gate index")
        values.append((i, j) in clean[t])
    require(sum(values[n+1:]) == sum(map(len, clean)), "level gate missed")
    for x in sorted(X):
        i, j = window(x, n)
        if i == j:
            continue
        f.constrain(x)
        for row in clean:
            x = run(row, x)
            values.extend(bool(x >> h & 1) for h in range(i, j))
        require(f.variables+1 == len(values), "level signal index")
    for clause in f.clauses:
        require(any(values[abs(v)] == (v > 0) for v in clause), "level model failed")


def controls():
    count = 0
    for t in (1, 2):
        prefix = read(4)[:t]
        X = outputs(4, prefix)
        for tail in product(matchings(range(4)), repeat=2):
            required = failures(4, X, tail)
            for bits in range(8):
                skipped = {i+1 for i in range(3) if bits >> i & 1}
                if required <= skipped:
                    verify_model(4, X, tail, skipped)
                    count += 1
    for n in (6, 8, 10, 12, 16, 17):
        net = read(n)
        for h in (2, 3):
            X = outputs(n, net[:-h])
            verify_model(n, X, net[-h:], set())
            verify_model(n, X, net[-h:-1], failures(n, X, net[-h:-1]))
    print(f"Missing levels: {count} four-wire controls and 24 wider assignments.", flush=True)


def audit():
    controls()
    net = read_network(ROOT / "networks/four18.txt", 18, 11)
    require(sorts(18, net) and sum(map(len, net)) == 87, "four-level witness")
    sizes = tuple(len(outputs(18, net[:k])) for k in range(3, 12))
    require(sizes == (1220, 590, 334, 183, 93, 57, 34, 23, 19), "cut cardinalities")
    required = {6: 21, 8: 146, 10: 286, 12: 66}
    X = outputs(18, net[:10])
    require(failures(18, X, ()) == set(required), "wrong exceptional levels")
    require(set(net[-1]) == {(k-1, k) for k in required}, "wrong final layer")
    y = apply(net[:10], masks(18))
    require(errors(y).bit_count() == 519 and
            all((y[k-1] & ~y[k]).bit_count() == v for k, v in required.items()),
            "wrong input counts")
    for first in {v[1] for v in CASES.values()}:
        verify_model(18, outputs(18, net[:first]), net[first:10], set(required))
    print("At ten layers, 23 distinct outputs and four exceptional levels. "
          "The final four comparisons correct all 519 unsorted inputs.", flush=True)


if __name__ == "__main__":
    audit()
