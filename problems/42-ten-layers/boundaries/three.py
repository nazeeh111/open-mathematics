"""Generate an exact three-layer CNF from a prefix. No solver is needed to emit it."""
import argparse
from itertools import combinations
from pathlib import Path
import sys

from tails import check, image, read, squares


def forest(n, words):
    """Keep enough squares to connect the middle words on each level."""
    parent = {w: w for w in words}

    def root(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    links = []
    for k, base, i, j in squares(n, words):
        a, b = root(base | (1 << i)), root(base | (1 << j))
        if a != b:
            parent[a] = b
            links.append((k, base, i, j))
    check(len(links) == len(words)-n-1, "level graph disconnected")
    return links


def follow(i, a, base):
    if a == i:
        return i
    return min(i, a) if (base >> a) & 1 else max(i, a)


class Formula:
    """U chooses the first matching, V the second and F the final boundaries."""

    def __init__(self, n, eliminate=False):
        self.eliminate = eliminate
        self.n = n
        self.names, self.rules = [], []

        def new(tag, i, j):
            self.names.append((tag, i, j))
            return len(self.names)

        wires = range(n)
        self.u, self.v = {}, {}
        for i in wires:
            self.u[i, i] = new("U", i, i)
            for j in range(i+1, n):
                self.u[i, j] = self.u[j, i] = new("U", i, j)
                if not eliminate:
                    self.v[i, j] = self.v[j, i] = new("V", i, j)
        self.f = {k: new("F", k-1, k) for k in range(1, n)}
        for i in wires:
            first = tuple(self.u[i, a] for a in wires)
            second = tuple(self.v[i, a] for a in wires if i != a and not eliminate)
            self.rules.append(first)
            for pool in (first, second):
                self.rules.extend((-a, -b) for a, b in combinations(pool, 2))
        self.rules.extend((-self.f[k], -self.f[k+1]) for k in range(1, n-1))

    def columns(self, words):
        """One table per output port and its possible mate in U."""
        n = self.n
        data = [sorted(x for x in words if n-x.bit_count() == k) for k in range(n)]
        full = [(1 << len(row))-1 for row in data]
        cols = [[sum(((x >> i) & 1) << j for j, x in enumerate(row))
                 for row in data] for i in range(n)]
        result = {}
        for i, a in self.u:
            result[i, a] = [(x & y) if i < a else (x | y)
                            for x, y in zip(cols[i], cols[a])]
        return result, full

    def conditions(self, words):
        result = set()
        if self.eliminate:
            rows, full = self.columns(words)
            for gate, column in rows.items():
                vary = [k for k in self.f if column[k] not in (0, full[k])]
                for k, l in combinations(vary, 2):
                    result.add((-self.u[gate], self.f[k], self.f[l]))
        for k, base, i, j in forest(self.n, words):
            for a in range(self.n):
                if a == j:
                    continue
                x = follow(i, a, base)
                for b in range(self.n):
                    if b == i or b == a:
                        continue
                    y = follow(j, b, base)
                    premise = (-self.u[i, a], -self.u[j, b], self.f[k])
                    if self.eliminate:
                        first = rows[x, a if x == i else i][k]
                        second = rows[y, b if y == j else j][k]
                        if (first ^ second) != full[k]:
                            result.add(premise)
                    else:
                        result.add(premise + (self.v[x, y],))
        return sorted(result)

    def emit(self, words, out):
        for z, (tag, i, j) in enumerate(self.names, 1):
            print("c", z, tag, i+1, j+1, file=out)
        extra = self.conditions(words)
        print("p cnf", len(self.names), len(self.rules)+len(extra), file=out)
        for pool in (self.rules, extra):
            for row in pool:
                print(*row, 0, file=out)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("width", type=int)
    cli.add_argument("prefix", type=Path)
    cli.add_argument("--eliminate", action="store_true",
                     help="omit V variables and use level complements")
    args = cli.parse_args()
    states = image(args.width, read(args.prefix, args.width))
    Formula(args.width, args.eliminate).emit(states, sys.stdout)
