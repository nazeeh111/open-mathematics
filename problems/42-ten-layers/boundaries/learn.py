"""Learn two finishing layers from counterexamples, without an image table."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

from tails import Level, analyze, chain, check, ports, read, run


class Learner:
    """point(x) evaluates a prefix. separate(pair) returns a bad raw input or None."""

    def __init__(self, n, point, separate):
        check(n >= 2, "width")
        self.n, self.point, self.separate = n, point, separate
        self.mask = (1 << n)-1
        self.table = {}
        self.raw = {}
        self.observations = {}
        self.levels = [Level() for _ in range(n)]
        self.edges = {}
        self.calls = self.steps = 0
        self.reason = ""

    def value(self, x):
        if x not in self.table:
            check(0 <= x <= self.mask, "invalid input")
            y = self.point(x)
            check(0 <= y <= self.mask and x.bit_count() == y.bit_count(), "weight changed")
            self.table[x] = y
        return self.table[x]

    def sorted(self, x):
        return chain(self.n, self.n-x.bit_count())

    def shift(self, x, k):
        """Move to zero count k by changing bits in a single direction."""
        q = self.n-x.bit_count()
        free = x if q < k else self.mask ^ x
        for _ in range(abs(q-k)):
            step = free & -free
            x ^= step
            free ^= step
        return x

    def locate(self, a, b, color):
        """Bisect a shortest sequence of input exchanges with different end colors."""
        x = self.value(a)
        check(a.bit_count() == b.bit_count() and color(x) != color(self.value(b)), "endpoints")
        while (a ^ b).bit_count() > 2:
            moves = (a ^ b).bit_count() // 4
            mid, left, right = a, a & ~b, b & ~a
            for _ in range(moves):
                mid ^= (left & -left) | (right & -right)
                left &= left-1
                right &= right-1
            if color(self.value(mid)) == color(x):
                a = mid
            else:
                b = mid
        lo, hi = a & b, a | b
        u, v, w, y = map(self.value, (lo, a, b, hi))
        check((v ^ w).bit_count() == 2 and v & w == u and v | w == y, "cut square")
        i, j = ports(v ^ w)
        if not v & (1 << i):
            a, b = b, a
        square = (u, i, j)
        k = self.n-v.bit_count()
        self.steps += 1
        if square not in self.raw:
            self.raw[square] = (lo, a, b, hi)
            for r in self.raw[square]:
                self.observations[self.value(r)] = r
            item = self.levels[k]
            item.insert(square)
            item.value |= (1 << i) | (1 << j)
            self.edges.setdefault((i, j), {})[k] = square
        return square

    def demands(self):
        """Every observed deviation persists to the corresponding sorted boundary."""
        rows = [{} for _ in range(self.n)]
        for w, x in self.observations.items():
            k = self.n-w.bit_count()
            for i in ports(w ^ self.sorted(w)):
                # Positions are zero-based, levels count zeroes.
                for l in (range(i+1, k+1) if i < k else range(k, i+1)):
                    rows[i][l] = x
        return rows

    def touch(self, i, k, x):
        if i in self.levels[k].incident:
            return self.levels[k].incident[i]
        a = self.shift(x, k)
        return self.locate(a, chain(self.n, k), lambda w: w & (1 << i))

    def conflict(self, edge, other):
        """The same changing pair occurs at a different level."""
        u, i, j = edge
        k = self.n-1-u.bit_count()
        l = self.n-1-other[0].bit_count()
        check(k != l and edge[1:] == other[1:], "different pairs")
        r = self.raw[other][3 if l > k else 0]
        return self.break_pair(edge, self.shift(r, k))

    def break_pair(self, edge, x):
        _, i, j = edge
        mask = (1 << i) | (1 << j)
        return self.locate(x, self.raw[edge][1], lambda w: (w & mask).bit_count())

    def long_interval(self, i, demand):
        """Four consecutive variations contradict two layers on at most six squares."""
        left = min(demand)
        rows = [self.touch(i, k, demand[k]) for k in range(left, left+4)]
        more = {}
        for a, b in combinations(range(4), 2):
            if rows[a][1:] == rows[b][1:]:
                more[a], more[b] = rows[b], rows[a]
        indices = range(4)
        for a in range(3):
            if a in more and a+1 in more:
                indices = (a, a+1)
                break
        tests = [rows[q] for q in indices]
        tests += [self.conflict(rows[q], more[q]) for q in indices if q in more]
        check(len(tests) <= 6, "four-level bound")
        return tests

    def refine(self):
        """Supply any missing linear constraints by new, directly evaluated squares."""
        while True:
            before = sum(len(a.incident)+bool(a.conflict) for a in self.levels)
            demand = self.demands()
            for i, row in enumerate(demand):
                if len(row) >= 4:
                    return self.long_interval(i, row)
            missing = next(((i, k, x) for i, row in enumerate(demand)
                            for k, x in row.items() if i not in self.levels[k].incident), None)
            if missing:
                self.touch(*missing)
            elif not self.repair_edge():
                return None
            after = sum(len(a.incident)+bool(a.conflict) for a in self.levels)
            check(before < after, "no progress")

    def repair_edge(self):
        for (i, j), group in self.edges.items():
            if len(group) > 1:
                for k, edge in group.items():
                    if not self.levels[k].conflict:
                        self.conflict(edge, next(e for l, e in group.items() if l != k))
                        return True
        for k in range(1, self.n):
            level = self.levels[k]
            if level.conflict:
                continue
            for edge in level.retained():
                _, i, j = edge
                mask = (1 << i) | (1 << j)
                anchor = chain(self.n, k)
                if (anchor & mask).bit_count() != 1:
                    self.break_pair(edge, anchor)
                    return True
                for w, x in self.observations.items():
                    if self.n-w.bit_count() == k and (w & mask).bit_count() != 1:
                        self.break_pair(edge, x)
                        return True
        return False

    def learn(self, x, pair):
        first, last = pair
        def color(w):
            return run(w, first)
        w = self.value(x)
        check(run(color(w), last) != self.sorted(w), "false counterexample")
        k = self.n-x.bit_count()
        if (k-1, k) in last:
            # Squeezing by any two comparable neighbours would suffice.
            for q in (k-1, k+1):
                y = self.shift(x, q)
                if color(self.value(y)) != self.sorted(y):
                    x, k = y, q
                    break
        check((k-1, k) not in last, "uncovered neighbour")
        level = self.levels[k]
        check(not level.conflict, "a conflict was uncovered")
        old = len(level.incident)
        self.locate(x, chain(self.n, k), color)
        check(level.conflict or len(level.incident) == old+2, "repeated demand")

    def refutation(self, proof, reason):
        self.reason = reason
        tests = [list(self.raw[square]) for square in proof]
        core = {self.value(x) for t in tests for x in t if self.value(x) != self.sorted(x)}
        check(len(proof) <= self.n+3 and len(core) <= self.n+21, "certificate limit")
        return {"n": self.n, "squares": tests}

    def solve(self):
        while True:
            long = self.refine()
            if long:
                return self.refutation(long, "four consecutive levels")
            pair, certificate = analyze(self.levels)
            if pair is None:
                return self.refutation(certificate, "path")
            self.calls += 1
            check(self.calls <= 2*self.n+1, "separation bound")
            x = self.separate(pair)
            if x is None:
                self.reason = "completion"
                return {"n": self.n, "rows": [[[a+1, b+1] for a, b in row] for row in pair]}
            self.learn(x, pair)

def binary_oracle(n, rows):
    """A reference implementation of separate() using 2^n-bit columns."""
    size = 1 << n
    ones = (1 << size)-1

    def apply(wires, layers):
        wires = wires[:]
        for row in layers:
            for i, j in row:
                a, b = wires[i], wires[j]
                wires[i], wires[j] = a & b, a | b
        return wires

    raw = [(ones // ((1 << (2 << i))-1)) * (((1 << (1 << i))-1) << (1 << i))
           for i in range(n)]
    column = apply(raw, rows)

    def separate(pair):
        out = apply(column, pair)
        bad = 0
        for a, b in zip(out, out[1:]):
            bad |= a & ~b
        return (bad & -bad).bit_length()-1 if bad else None

    def point(x):
        for row in rows:
            x = run(x, row)
        return x
    return Learner(n, point, separate)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("width", type=int)
    cli.add_argument("prefix", type=Path)
    args = cli.parse_args()
    learner = binary_oracle(args.width, read(args.prefix, args.width))
    print(json.dumps(learner.solve(), indent=2))
    print(learner.reason, learner.calls, "queries,", len(learner.table),
          "point evaluations,", learner.steps, "bisections", file=sys.stderr)
