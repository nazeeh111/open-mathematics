"""Selecting a rank in a closed interval, with the output wire unspecified."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path

import band
from check import parse_rows
from filters import network, representatives
from projections import apply, dual, matchings, require
from selection import Selection
from sparse import FIRST, choices
from suffix import chain, outputs, relabel, window

HERE = Path(__file__).resolve().parent
SUCCESS = (2, 5, 7, 9, 10, 11)
CASES = {f"Loose3-{i}": (3, i) for i in range(1, 21)}
CASES.update({f"Loose4-{i}": (4, i) for i in range(1, 13) if i not in SUCCESS})


class Interval(Selection):
    """One common output must take the required values on both boundary levels."""
    def __init__(self, n, depth, lo, hi):
        super().__init__(n, depth, paired=False)
        self.lo, self.hi = lo, hi
        self.choice = {i: self.var() for i in range(lo-1, hi)}
        self.add(*self.choice.values())

    def test(self, x):
        left, right = window(x, self.n)
        if left == right:
            return
        zeros = self.n-x.bit_count()
        require(zeros in (self.lo-1, self.hi), "wrong weight level")
        answer = 1 if zeros < self.lo else -1
        ports = range(left, right)
        before = {i: 1 if x >> i & 1 else -1 for i in ports}
        for t in range(self.d):
            after = {i: self.var() for i in ports}
            for i in ports:
                self.add(-before[i], after[i], *self.route(t, i, range(i+1, right)))
                self.add(before[i], -after[i], *self.route(t, i, range(left, i)))
            for i, j in combinations(ports, 2):
                gate = self.edge(t, i, j)
                a, b = before[i], before[j]
                low, high = after[i], after[j]
                self.add(-gate, -low, a)
                self.add(-gate, -low, b)
                self.add(-gate, low, -a, -b)
                self.add(-gate, high, -a)
                self.add(-gate, high, -b)
                self.add(-gate, -high, a, b)
                self.add(-gate, -low, high)
            before = after
        for i, flag in self.choice.items():
            if i in before:
                self.add(-flag, answer*before[i])


def build(n, positions, depth, lo, hi):
    words = [x for x in positions if n-x.bit_count() in (lo-1, hi)]
    words.sort(key=lambda x: (window(x, n)[1]-window(x, n)[0], x))
    f = Interval(n, depth, lo, hi)
    for x in words:
        f.test(x)
    return f, words


def instance(name):
    gates, i = CASES[name]
    rows = band.samples() if gates == 3 else choices(reflect=False)
    domain = outputs(9, (FIRST, rows[i-1]))
    order = chain(domain, 9)
    f, words = build(9, relabel(domain, order), 4, 4, 5)
    return f, order, len(words)


def possible(n, net, lo, hi):
    ok = set(range(n))
    for x in range(1 << n):
        zeros = n-x.bit_count()
        if lo <= zeros < hi:
            continue
        y = apply(net, [(x >> j) & 1 for j in range(n)])
        ok &= {j for j, bit in enumerate(y) if bit == int(zeros < lo)}
    return ok


def assignment(f, words, tail, dest):
    bits = [False, True]
    for (t, i, j), var in f.gates.items():
        require(var == len(bits), "gate numbering")
        bits.append((i, j) in tail[t])
    for i, var in f.choice.items():
        require(var == len(bits), "output numbering")
        bits.append(dest == i)
    for x in words:
        l, r = window(x, f.n)
        if l == r:
            continue
        y = [(x >> i) & 1 for i in range(f.n)]
        for layer in tail:
            y = apply([layer], y)
            bits.extend(y[l:r])
    require(len(bits) == f.variables+1, "missing signal")
    valid = True
    for clause in f.clauses:
        valid &= any(bits[abs(k)] == (k > 0) for k in clause)
    return valid


def controls():
    count = 0
    for n in (3, 4, 5):
        domains = list(matchings(range(n)))
        for a in range(1, n):
            f, words = build(n, range(1 << n), 2, a, a+1)
            for tail in product(domains, repeat=2):
                if set(tail[0]) & set(tail[1]):
                    continue
                ok = possible(n, tail, a, a+1)
                require(ok <= set(f.choice), "output outside the interval")
                for i in f.choice:
                    require(assignment(f, words, tail, i) == (i in ok), "small interval test")
                    count += 1
    print("Interval controls", count, "complete assignments", flush=True)


def live_sets(n, q):
    """Use exactly two live maximum ports and the raw port at odd width."""
    first, second = q
    for high in combinations(range(len(first)), 2):
        level = [0]*n
        for i, (a, b) in enumerate(first):
            if i in high:
                level[a] = -1
            else:
                level[b] = 1
        active = 0
        for a, b in second:
            active += level[a] == level[b] == 0
            level[a], level[b] = sorted((level[a], level[b]))
        if active < 2:
            yield None
            return
        if active == 2:
            free = sum(1 << j for j, x in enumerate(level) if not x)
            require(free.bit_count() == 9, "bad restriction")
            yield free


def transfer():
    for n, wanted in ((17, (1130, 87, 1)), (18, (777, 45, 0))):
        tally = Counter()
        for i, key in enumerate(representatives(n)[1], 1):
            prefix = network(key)
            for q in (prefix, dual(prefix, n)):
                sets = set(live_sets(n, q))
                if None in sets:
                    tally["direct"] += 1
                elif band.best(n, sets, q[1]) < 4*len(sets):
                    tally["weight"] += 1
                else:
                    require((n, i) == (17, 311), "uncovered restriction")
                    band.exception(q)
                    tally["extra"] += 1
        require(tuple(tally[k] for k in ("direct", "weight", "extra")) == wanted,
                "wrong profile")
        print(n, "two low pins and nine live keys", dict(tally),
              flush=True)


def audit():
    controls()
    rows = choices(reflect=False)
    require(len(band.samples()) == 20 and len(rows) == 12, "profile list")
    lines = (HERE/"networks/loose-nine.txt").read_text().splitlines()
    require(len(lines) == len(SUCCESS), "number of interval witnesses")
    for i, line in zip(SUCCESS, lines):
        net = tuple(map(tuple, parse_rows(line.split("|"), 9, 6)))
        require(net[:2] == (FIRST, rows[i-1]) and possible(9, net, 4, 5),
                "wrong interval selector")
    transfer()


if __name__ == "__main__":
    audit()
